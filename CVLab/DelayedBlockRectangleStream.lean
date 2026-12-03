import CVLab.DelayedBlockRectangleCanonical
import CVLab.DelayedBlockRectangleRuleScene
import CVLab.DelayedBlockRectangleOverlap
import CVLab.DelayedBlockRectangleUnion
import CVLab.OnlineUnionFold
import CVLab.SharedProgramSimulation

namespace CVLab.DelayedBlocks.Dense.Named.LifeHistory.RectangleCover.Stream

open SharedProgram
open CausalColumnSeam.ExteriorCut.BlankWestRuns (Piece)

structure Axis (n : Nat) where
  val : Slice n
  separated : val.runs.Pairwise Piece.Before
  clipped : ∀ p ∈ val.runs, 0 ≤ p.lo ∧ p.hi < (n : Int)

def Axis.prepare (a : Slice n) : Axis n :=
  ⟨normalize a,(normalize_correct a).1,normalize_bounds a⟩

def Axis.empty (n : Nat) : Axis n := ⟨⟨[]⟩,.nil,by simp⟩

def Axis.merge (a b : Axis n) : Axis n :=
  ⟨unionRuns a.val b.val,unionRuns_separated _ _ a.separated b.separated,
    unionRuns_clipped _ _ a.clipped b.clipped⟩

def Axis.meets (a b : Axis n) := scanOverlap a.val b.val

theorem Axis.merge_read (a b : Axis n) (i : Fin n) :
    member (a.merge b).val i = (member a.val i || member b.val i) :=
  unionRuns_member _ _ a.separated b.separated i

theorem Axis.meets_exact (a b : Axis n) :
    a.meets b = true ↔ ∃ i, member a.val i = true ∧ member b.val i = true := by
  rw [Axis.meets,scanOverlap_eq _ _ a.separated b.separated,overlap_exact]

structure Tile (l r : Nat) where
  left : Axis l
  right : Axis r

def Tile.raw (t : Tile l r) : Box l r := ⟨t.left.val,t.right.val⟩

def rawCover (ts : List (Tile l r)) := ts.map Tile.raw

def prepareCover (c : Cover l r) : List (Tile l r) :=
  c.map fun b => ⟨Axis.prepare b.left,Axis.prepare b.right⟩

theorem prepareCover_entry (c : Cover l r) (u : Fin l) (v : Fin r) :
    entry (rawCover (prepareCover c)) u v = entry c u v := by
  simp [rawCover,prepareCover,entry,Tile.raw,Axis.prepare,List.any_map,Function.comp_def,(normalize_correct _).2]

def Tile.selection (input : Axis l) (t : Tile l r) : Option (Axis r) :=
  if input.meets t.left then some t.right else none

def acceptTile (input : Axis l) (s : OnlineUnionFold.Stack (Axis r)) (t : Tile l r) :=
  OnlineUnionFold.pushSelection Axis.merge (Tile.selection input) s t

/-- A matching tile submits its already normalized right axis by reference.
    No stage assembles a list of all the matching interval occurrences. -/
def project (input : Axis l) (tiles : List (Tile l r)) : Axis r :=
  OnlineUnionFold.finish Axis.merge (Axis.empty r) (tiles.foldl (acceptTile input) [])

private theorem collected (input : Axis l) (tiles : List (Tile l r)) (s : OnlineUnionFold.Stack (Axis r))
    (v : Fin r) :
    OnlineUnionFold.read (fun a => member a.val v) (tiles.foldl (acceptTile input) s) =
      (OnlineUnionFold.read (fun a => member a.val v) s ||
        tiles.any fun t => input.meets t.left && member t.right.val v) := by
  induction tiles generalizing s with
  | nil => simp
  | cons t ts ih =>
    rw [List.foldl_cons,ih]
    cases h : input.meets t.left with
    | false => simp [acceptTile,OnlineUnionFold.pushSelection,Tile.selection,h]
    | true =>
      simp only [acceptTile,OnlineUnionFold.pushSelection,Tile.selection,h,ite_true,List.any_cons,Bool.true_and]
      rw [OnlineUnionFold.push_read Axis.merge (fun a => member a.val v) (fun a b => a.merge_read b v)]
      simp [Bool.or_assoc]

theorem project_read (input : Axis l) (tiles : List (Tile l r)) (v : Fin r) :
    member (project input tiles).val v = member (RectangleCover.project input.val (rawCover tiles)) v := by
  unfold project
  rw [OnlineUnionFold.finish_read Axis.merge (Axis.empty r) (fun a => member a.val v) (fun a b => a.merge_read b v) rfl,
    collected]
  change (false || _) = _
  simp only [Bool.false_or]
  apply Bool.eq_iff_iff.mpr
  rw [member_project]
  simp only [List.any_eq_true,Bool.and_eq_true,Axis.meets_exact,rawCover,entry,List.mem_map]
  constructor
  · rintro ⟨t,ht,⟨u,left,inside⟩,right⟩
    exact ⟨u,left,t.raw,⟨t,ht,rfl⟩,inside,right⟩
  · rintro ⟨u,left,_,⟨t,ht,rfl⟩,inside,right⟩
    exact ⟨t,ht,⟨u,left,inside⟩,right⟩

theorem project_canonical (input : Axis l) (tiles : List (Tile l r)) :
    (project input tiles).val = normalize (RectangleCover.project input.val (rawCover tiles)) := by
  apply canonical_ext _ _ (project input tiles).separated (normalize_correct _).1
    (project input tiles).clipped (normalize_bounds _)
  exact fun i => (project_read ..).trans ((normalize_correct _).2 i).symm

def compose (c : List (Tile l m)) (d : List (Tile m r)) : List (Tile l r) :=
  c.map fun b => ⟨b.left,project b.right d⟩

/-- Equality includes every right-axis endpoint in its original tile slot. -/
theorem compose_canonical (c : List (Tile l m)) (d : List (Tile m r)) :
    rawCover (compose c d) = composeReduced (rawCover c) (rawCover d) := by
  simp [rawCover,compose,composeReduced,RectangleCover.compose,List.map_map,Function.comp_def,Tile.raw,project_canonical]

def Packed : Kind → Type
  | .axis n => Axis n
  | .relation l r => List (Tile l r)
  | .bit => Bool

def evaluate : Interpreter Op Packed
  | _,_,.constant a,.nil => Axis.prepare a
  | _,_,.literal c,.nil => prepareCover c
  | _,_,.join,.cons a (.cons b .nil) => a.merge b
  | _,_,.mul,.cons a (.cons c .nil) => project a c
  | _,_,.chain,.cons a (.cons b .nil) => compose a b
  | _,_,.disjoint,.cons a (.cons b .nil) => !(a.meets b)

def Agree : (k : Kind) → Packed k → Value k → Prop
  | .axis _,a,b => ∀ i, member a.val i = member b i
  | .relation _ _,a,b => ∀ u v, entry (rawCover a) u v = entry b u v
  | .bit,a,b => a = b

private theorem project_agree (a : Axis l) (ts : List (Tile l r)) (b : Slice l) (c : Cover l r)
    (axes : ∀ i, member a.val i = member b i) (relations : ∀ u v, entry (rawCover ts) u v = entry c u v) :
    ∀ v, member (project a ts).val v = member (RectangleCover.project b c) v := by
  intro v
  rw [project_read]
  apply Bool.eq_iff_iff.mpr
  simp only [member_project,axes,relations]

private theorem compose_agree (a : List (Tile l m)) (b : List (Tile m r)) (c : Cover l m) (d : Cover m r)
    (first : ∀ u j, entry (rawCover a) u j = entry c u j)
    (second : ∀ j v, entry (rawCover b) j v = entry d j v) :
    ∀ u v, entry (rawCover (compose a b)) u v = entry (RectangleCover.compose c d) u v := by
  intro u v
  rw [compose_canonical,composeReduced_read]
  apply Bool.eq_iff_iff.mpr
  simp only [compose_exact,first,second]

private theorem disjoint_agree (a b : Axis n) (c d : Slice n)
    (left : ∀ i, member a.val i = member c i) (right : ∀ i, member b.val i = member d i) :
    (!(a.meets b)) = !(overlap c d) := by
  apply congrArg Bool.not
  apply Bool.eq_iff_iff.mpr
  simp only [Axis.meets_exact,overlap_exact,left,right]

private theorem instruction_agree (op : Op ks k) (as : Args Packed ks) (bs : Args Value ks)
    (h : Args.Related Agree as bs) : Agree k (evaluate op as) (interpret op bs) := by
  cases op with
  | constant a => cases as; cases bs; exact (normalize_correct a).2
  | literal c => cases as; cases bs; exact prepareCover_entry c
  | join =>
    cases as with | cons a rest =>
      cases rest with | cons b none =>
        cases none
        cases bs with | cons c rest =>
          cases rest with | cons d none =>
            cases none
            intro i
            change member (a.merge b).val i = member (append c d) i
            rw [a.merge_read,member_append,h.1 i,h.2.1 i]
  | mul =>
    cases as with | cons a rest => cases rest with | cons ts none =>
      cases none
      cases bs with | cons c rest => cases rest with | cons ds none =>
        cases none; exact project_agree a ts c ds h.1 h.2.1
  | chain =>
    cases as with | cons a rest => cases rest with | cons b none =>
      cases none
      cases bs with | cons c rest => cases rest with | cons d none =>
        cases none; exact compose_agree a b c d h.1 h.2.1
  | disjoint =>
    cases as with | cons a rest => cases rest with | cons b none =>
      cases none
      cases bs with | cons c rest => cases rest with | cons d none =>
        cases none; exact disjoint_agree a b c d h.1 h.2.1

theorem eval_agree (p : Expr Γ k) (a : Env Packed Γ) (b : Env Value Γ)
    (inputs : ∀ {j} (r : Ref Γ j), Agree j (a.lookup r) (b.lookup r)) :
    Agree k (p.eval evaluate a) (p.eval interpret b) :=
  p.eval_related Agree evaluate interpret instruction_agree a b inputs

def evalAxis (e : Expr [] (.axis n)) : Axis n := e.eval (Value := Packed) evaluate .nil

def evalBit (e : Expr [] .bit) : Bool := e.eval (Value := Packed) evaluate .nil

theorem evalAxis_canonical (e : Expr [] (.axis n)) :
    (evalAxis e).val = normalize (e.eval (Value := Value) interpret .nil) := by
  apply canonical_ext _ _ (evalAxis e).separated (normalize_correct _).1 (evalAxis e).clipped (normalize_bounds _)
  have same := eval_agree e .nil .nil (fun r => nomatch r)
  exact fun i => (same i).trans ((normalize_correct _).2 i).symm

theorem evalBit_exact (e : Expr [] .bit) : evalBit e = e.eval (Value := Value) interpret .nil :=
  eval_agree e .nil .nil (fun r => nomatch r)

def windowFor {high : Bool} (atlas : Atlas high) (s : Scene n) (points : List Point) : List Bool :=
  windowRuleAxis atlas (evalAxis s.expr).val s.time points

theorem windowFor_exact {high : Bool} (atlas : Atlas high) (s : Scene n) (points : List Point) :
    windowFor atlas s points = points.map (evolve (rule high) s.time ((Scene.mk s.expr 0).decodeRule atlas)) := by
  rw [windowFor,windowRuleAxis_exact,evalAxis_canonical,renderRule_normalize]
  have dyn := Scene.advance_rule atlas (Scene.mk s.expr 0) s.time
  simpa [Scene.advance,Scene.decodeRule] using congrArg (fun f => points.map f) dyn

theorem windowFor_marker {high : Bool} (atlas : Atlas high) (s : Scene n) (i : Fin n) :
    windowFor atlas s [markerSite high s.time i] = [trace s.expr i] := by
  simp [windowFor,windowRuleAxis_exact,renderRule_marker,evalAxis_canonical,(normalize_correct _).2,trace]

/-- Keep the evaluated axis outside the compiled per-site loop. A retained
    axis can also serve multiple windows at different clocks. -/
@[noinline] def Axis.window (high : Bool) (a : Axis n) (time : Nat) (points : List Point) : List Bool :=
  points.map (readLane high a.val time)

/-- A complete decoder for this particular output layout, without an orbit table. -/
def windowDirect (high : Bool) (s : Scene n) (points : List Point) : List Bool :=
  (evalAxis s.expr).window high s.time points

theorem windowDirect_eq {high : Bool} (atlas : Atlas high) (s : Scene n) (points : List Point) :
    windowDirect high s points = windowFor atlas s points := by
  rw [windowDirect,Axis.window,readLane_exact atlas,windowFor,windowRuleAxis_exact]

theorem windowDirect_exact {high : Bool} (atlas : Atlas high) (s : Scene n) (points : List Point) :
    windowDirect high s points = points.map (evolve (rule high) s.time ((Scene.mk s.expr 0).decodeRule atlas)) :=
  (windowDirect_eq atlas s points).trans (windowFor_exact atlas s points)

def window (atlas : Atlas false) (s : Scene n) (points : List Point) := windowFor atlas s points

theorem window_exact (atlas : Atlas false) (s : Scene n) (points : List Point) :
    window atlas s points = points.map (evolve (rule false) s.time ((Scene.mk s.expr 0).decode atlas)) :=
  windowFor_exact atlas s points

end CVLab.DelayedBlocks.Dense.Named.LifeHistory.RectangleCover.Stream
