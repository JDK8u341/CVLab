import CVLab.DelayedBlockLifeBooleanMatrix
import CVLab.OneColumnRunFrames

namespace CVLab.DelayedBlocks.Dense.Named.LifeHistory.RectangleCover

open CausalColumnSeam.ExteriorCut.BlankWestRuns (Piece interval)
open BooleanMatrix (Arcs)

variable {l m r s : Nat}

/-- Inclusive endpoints are clipped by the named axis. Empty clipped
    intervals and empty lists are both allowed. -/
structure Slice (n : Nat) where
  runs : List Piece

def member (a : Slice n) (i : Fin n) := a.runs.any fun p => p.seed i.val

private theorem member_exact (a : Slice n) (i : Fin n) :
    member a i = true ↔ ∃ p ∈ a.runs, p.lo ≤ (i.val : Int) ∧ (i.val : Int) ≤ p.hi := by
  simp [member,List.any_eq_true,Piece.seed,interval]

private def touch (n : Nat) (a b : Piece) :=
  let low := max 0 (max a.lo b.lo)
  decide (low ≤ min a.hi b.hi ∧ low < (n : Int))

private theorem touch_exact (n : Nat) (a b : Piece) :
    touch n a b = true ↔ ∃ i : Fin n, a.lo ≤ (i.val : Int) ∧ (i.val : Int) ≤ a.hi ∧
      b.lo ≤ (i.val : Int) ∧ (i.val : Int) ≤ b.hi := by
  unfold touch
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨fits,below⟩
    let low := max 0 (max a.lo b.lo)
    refine ⟨⟨low.toNat,by dsimp [low]; omega⟩,?_⟩
    dsimp [low]; omega
  · rintro ⟨i,h⟩
    have bound := i.isLt
    omega

def overlap (a b : Slice n) := a.runs.any fun x => b.runs.any (touch n x)

theorem overlap_exact (a b : Slice n) :
    overlap a b = true ↔ ∃ i : Fin n, member a i = true ∧ member b i = true := by
  simp only [overlap,List.any_eq_true,touch_exact,member_exact]
  constructor
  · rintro ⟨x,hx,y,hy,i,xa,xb,ya,yb⟩
    exact ⟨i,⟨x,hx,xa,xb⟩,⟨y,hy,ya,yb⟩⟩
  · rintro ⟨i,⟨x,hx,xa,xb⟩,⟨y,hy,ya,yb⟩⟩
    exact ⟨x,hx,y,hy,i,xa,xb,ya,yb⟩

structure Box (l r : Nat) where
  left : Slice l
  right : Slice r

abbrev Cover (l r : Nat) := List (Box l r)

def entry (c : Cover l r) (u : Fin l) (v : Fin r) :=
  c.any fun b => member b.left u && member b.right v

/-- Materializing this relation is an optional reference operation. -/
def arcs (c : Cover l r) : Arcs l r :=
  (List.finRange l).flatMap fun u => ((List.finRange r).filter (entry c u)).map (u,·)

theorem arcs_exact (c : Cover l r) (u : Fin l) (v : Fin r) :
    (u,v) ∈ arcs c ↔ entry c u v = true := by
  simp [arcs,List.mem_flatMap,List.mem_map,mem_finRange,List.mem_filter]

def Certified (c : Cover l r) (graph : Arcs l r) := ∀ u v, (u,v) ∈ graph ↔ entry c u v = true

/-- Return only the right axes reached by at least one selected row.
    The saved axes can serve many subsequent membership queries. -/
def project (left : Slice l) (c : Cover l r) : Slice r :=
  ⟨c.flatMap fun b => if overlap left b.left then b.right.runs else []⟩

theorem member_project (left : Slice l) (c : Cover l r) (v : Fin r) :
    member (project left c) v = true ↔ ∃ u : Fin l, member left u = true ∧ entry c u v = true := by
  simp only [member_exact,entry,List.any_eq_true,Bool.and_eq_true,project,List.mem_flatMap]
  constructor
  · rintro ⟨p,⟨b,listed,hp⟩,lo,hi⟩
    split at hp
    · rename_i h
      obtain ⟨u,hu,hb⟩ := (overlap_exact ..).mp h
      exact ⟨u,(member_exact ..).mp hu,b,listed,(member_exact ..).mp hb,⟨p,hp,lo,hi⟩⟩
    · cases hp
  · rintro ⟨u,hu,b,listed,hb,p,hp,lo,hi⟩
    have hit := (overlap_exact ..).mpr ⟨u,(member_exact ..).mpr hu,(member_exact ..).mpr hb⟩
    exact ⟨p,⟨b,listed,by simp [hit,hp]⟩,lo,hi⟩

def clear (left : Slice l) (right : Slice r) (c : Cover l r) :=
  !(c.any fun b => overlap left b.left && overlap right b.right)

theorem clear_exact (left : Slice l) (right : Slice r) (c : Cover l r) :
    clear left right c = true ↔ ∀ u, member left u = true → ∀ v, member right v = true → entry c u v = false := by
  simp only [clear,Bool.not_eq_true',entry]
  constructor
  · intro clear u hu v hv
    cases query : c.any (fun b => member b.left u && member b.right v) with
    | false => rfl
    | true =>
      obtain ⟨b,hb,both⟩ := List.any_eq_true.mp query
      obtain ⟨uIn,vIn⟩ := Bool.and_eq_true_iff.mp both
      have contradiction := (List.any_eq_true (p := fun b : Box l r => overlap left b.left && overlap right b.right)).mpr
        ⟨b,hb,Bool.and_eq_true_iff.mpr ⟨(overlap_exact ..).mpr ⟨u,hu,uIn⟩,(overlap_exact ..).mpr ⟨v,hv,vIn⟩⟩⟩
      simp [clear] at contradiction
  · intro all
    cases h : c.any (fun b => overlap left b.left && overlap right b.right) with
    | false => rfl
    | true =>
      obtain ⟨b,hb,ok⟩ := List.any_eq_true.mp h
      obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨u,hu,hbu⟩ := (overlap_exact ..).mp x
      obtain ⟨v,hv,hbv⟩ := (overlap_exact ..).mp y
      have conflict := (List.any_eq_true (p := fun b : Box l r => member b.left u && member b.right v)).mpr
        ⟨b,hb,Bool.and_eq_true_iff.mpr ⟨hbu,hbv⟩⟩
      simp [all u hu v hv] at conflict

def names (a : Slice n) := (List.finRange n).filter (member a)

theorem clear_physical (c : Cover l r) (graph : Arcs l r) (ok : Certified c graph)
    (left : Slice l) (right : Slice r) :
    clear left right c = true ↔ Feasible (BooleanMatrix.layout graph) (BooleanMatrix.history graph (names left) (names right)) := by
  unfold Certified at ok
  rw [clear_exact,BooleanMatrix.feasible_iff]
  simp [names,mem_finRange,ok]

/-- One output box per left factor. Its right axis is the union of all
    reachable right axes of the other cover. -/
def compose (c : Cover l m) (d : Cover m r) : Cover l r :=
  c.map fun a => ⟨a.left,project a.right d⟩

theorem compose_exact (c : Cover l m) (d : Cover m r) (u : Fin l) (v : Fin r) :
    entry (compose c d) u v = true ↔ ∃ j : Fin m, entry c u j = true ∧ entry d j v = true := by
  simp only [compose,entry,List.any_eq_true,List.mem_map,Bool.and_eq_true]
  constructor
  · rintro ⟨_,⟨a,ha,rfl⟩,yes,hit⟩
    obtain ⟨j,mid,next⟩ := (member_project ..).mp hit
    exact ⟨j,⟨a,ha,yes,mid⟩,List.any_eq_true.mp next |>.imp (fun b h => ⟨h.1,Bool.and_eq_true_iff.mp h.2⟩)⟩
  · rintro ⟨j,⟨a,ha,yes,hj⟩,next⟩
    refine ⟨_,⟨a,ha,rfl⟩,yes,(member_project ..).mpr ⟨j,hj,?_⟩⟩
    exact List.any_eq_true.mpr (next.imp (fun b h => ⟨h.1,Bool.and_eq_true_iff.mpr h.2⟩))

theorem compose_assoc (a : Cover l m) (b : Cover m r) (c : Cover r s) (u : Fin l) (v : Fin s) :
    entry (compose (compose a b) c) u v = entry (compose a (compose b c)) u v := by
  apply Bool.eq_iff_iff.mpr
  simp only [compose_exact]
  exact ⟨fun ⟨k,⟨j,x,y⟩,z⟩ => ⟨j,x,k,y,z⟩,fun ⟨j,x,k,y,z⟩ => ⟨k,⟨j,x,y⟩,z⟩⟩

def append (a b : Slice n) : Slice n := ⟨a.runs ++ b.runs⟩

theorem member_append (a b : Slice n) (i : Fin n) :
    member (append a b) i = (member a i || member b i) := by simp [member,append]

theorem project_compose (a : Slice l) (c : Cover l m) (d : Cover m r) (v : Fin r) :
    member (project (project a c) d) v = member (project a (compose c d)) v := by
  apply Bool.eq_iff_iff.mpr
  simp only [member_project,compose_exact]
  exact ⟨fun ⟨j,⟨u,hu,hj⟩,hv⟩ => ⟨u,hu,j,hj,hv⟩,fun ⟨u,hu,j,hj,hv⟩ => ⟨j,⟨u,hu,hj⟩,hv⟩⟩

theorem project_product (c : Cover l r) (graph : Arcs l r) (ok : Certified c graph) (a : Slice l) (v : Fin r) :
    member (project a c) v = BooleanMatrix.productBit graph (names a) v := by
  apply Bool.eq_iff_iff.mpr
  rw [member_project]
  simp only [BooleanMatrix.productBit,List.any_eq_true,Bool.and_eq_true,List.contains_iff_mem,
    names,List.mem_filter,mem_finRange,true_and,beq_iff_eq]
  constructor
  · rintro ⟨u,hu,edge⟩; exact ⟨(u,v),(ok u v).mpr edge,hu,rfl⟩
  · rintro ⟨⟨u,j⟩,h,hu,rfl⟩; exact ⟨u,hu,(ok ..).mp h⟩

def singleton (i : Fin n) : Slice n := ⟨[⟨i.val,i.val,Int.le_refl _⟩]⟩

theorem member_singleton (i j : Fin n) : member (singleton i) j = true ↔ i = j := by
  rw [member_exact]
  simp [singleton,Fin.ext_iff]
  omega

/-- Every finite support on these names can be expressed with one box per
    input arc. Overlaps and repetitions are allowed. -/
def ofArcs (graph : Arcs l r) : Cover l r :=
  graph.map fun (u,v) => ⟨singleton u,singleton v⟩

theorem ofArcs_certified (graph : Arcs l r) : Certified (ofArcs graph) graph := by
  intro u v
  simp only [entry,List.any_eq_true,ofArcs,List.mem_map,Bool.and_eq_true]
  constructor
  · intro h; exact ⟨_,⟨(u,v),h,rfl⟩,(member_singleton ..).mpr rfl,(member_singleton ..).mpr rfl⟩
  · rintro ⟨_,⟨⟨x,y⟩,h,rfl⟩,a,b⟩
    have ex : x = u := (member_singleton x u).mp a
    have ey : y = v := (member_singleton y v).mp b
    simpa [ex,ey] using h

/-- A box covering two different diagonal pairs also covers a forbidden
    cross pair. The count applies even to axes with arbitrarily many runs. -/
theorem diagonal_lower (c : Cover n n)
    (correct : ∀ u v, entry c u v = true ↔ u = v) : n ≤ c.length := by
  classical
  have owner (i : Fin n) : ∃ j : Fin c.length,
      member c[j.val].left i = true ∧ member c[j.val].right i = true := by
    obtain ⟨b,h,yes⟩ := List.any_eq_true.mp ((correct i i).mpr rfl)
    obtain ⟨pos,lt,eq⟩ := List.mem_iff_getElem.mp h
    exact ⟨⟨pos,lt⟩,eq ▸ Bool.and_eq_true_iff.mp yes⟩
  apply finCode_card_le (fun i => (owner i).choose)
  intro i j equal
  apply (correct i j).mp
  let key := (owner i).choose
  have hi := (owner i).choose_spec.1
  have hj := (owner j).choose_spec.2
  rw [← equal] at hj
  exact List.any_eq_true.mpr ⟨c[key.val],List.getElem_mem key.isLt,Bool.and_eq_true_iff.mpr ⟨hi,hj⟩⟩

theorem diagonal_bound_attained (n : Nat) :
    ∃ c : Cover n n, c.length = n ∧ ∀ u v, entry c u v = true ↔ u = v := by
  let graph := (List.finRange n).map fun i => (i,i)
  refine ⟨ofArcs graph,by simp [ofArcs,graph],?_⟩
  intro u v
  rw [← ofArcs_certified graph u v]
  simp [graph,List.mem_map,mem_finRange,eq_comm]

private def zeroRun : Piece := ⟨0,0,by decide⟩

private def repeated (k : Nat) : Slice 1 := ⟨List.replicate k zeroRun⟩

/-- A fixed two-box relation can double the number of stored runs at each
    self-composition, while the single observable relation bit stays true. -/
def duplicateSquare : Nat → Cover 1 1
  | 0 => List.replicate 2 ⟨repeated 1,repeated 1⟩
  | t+1 => let old := duplicateSquare t; compose old old

private theorem repeated_overlap (k : Nat) (pos : 0 < k) :
    overlap (repeated k) (repeated 1) = true := by
  apply (overlap_exact ..).mpr
  refine ⟨0,?_,?_⟩
  all_goals rw [member_exact]; exact ⟨zeroRun,by simp [repeated,List.mem_replicate] <;> omega,by decide,by decide⟩

private theorem double_project (k : Nat) (pos : 0 < k) :
    project (repeated k) (List.replicate 2 (⟨repeated 1,repeated k⟩ : Box 1 1)) = repeated (k+k) := by
  have cat (a : Nat) : List.replicate a zeroRun ++ List.replicate k zeroRun = List.replicate (a+k) zeroRun := by
    induction a with
    | zero => simp
    | succ a ih => simp [List.replicate_succ,Nat.succ_add,ih]
  change (⟨(if overlap (repeated k) (repeated 1) then (repeated k).runs else []) ++
      ((if overlap (repeated k) (repeated 1) then (repeated k).runs else []) ++ [])⟩ : Slice 1) = _
  simp only [repeated_overlap k pos,if_true,List.append_nil]
  exact congrArg Slice.mk (cat k)

theorem duplicateSquare_shape (t : Nat) :
    duplicateSquare t = List.replicate 2 ⟨repeated 1,repeated (2^t)⟩ := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [duplicateSquare,ih]
    have h := double_project (2^t) (Nat.two_pow_pos t)
    simp only [compose,List.map_replicate,h,Nat.pow_succ,Nat.mul_two]

theorem duplicateSquare_cost (t : Nat) :
    ((duplicateSquare t).map (fun b => b.right.runs.length)).sum = 2^(t+1) ∧
      entry (duplicateSquare t) 0 0 = true := by
  rw [duplicateSquare_shape]
  constructor
  · simp [repeated,List.replicate_succ,Nat.pow_succ,Nat.mul_two]
  · have present (k : Nat) (pos : 0 < k) : member (repeated k) 0 = true :=
      (member_exact ..).mpr ⟨zeroRun,by simp [repeated,List.mem_replicate] <;> omega,by decide,by decide⟩
    simp [entry,List.replicate_succ,present 1 (by decide),present _ (Nat.two_pow_pos t)]

private def pairGraph : LifeIndependent.Edges 2 := #[(0,1),(0,1)]

/-- Inserting duplicate boxes preserves vertex support, while retaining the
    two edges in a physical graph can change a joint auxiliary observation. -/
theorem parallel_auxiliary_boundary :
    let g := pairGraph
    Feasible g [probe g (.inr ⟨0,by decide⟩) false,probe g (.inr ⟨1,by decide⟩) true] ∧
      ¬ Feasible g [probe g (.inr ⟨0,by decide⟩) false,probe g (.inr ⟨0,by decide⟩) true] := by
  dsimp only
  let g := pairGraph
  let word : NamedDownwardFactors.Name 2 g.size → Bool := Sum.elim (fun _ => false) (fun j => j.val == 1)
  have valid (j : Fin g.size) : sideRule (word (.inl g[j.val].1)) (word (.inl g[j.val].2)) (word (.inr j)) = true := by
    simp [sideRule,word]
  let p := realize g word valid
  have reads : reading p = word := reading_realize ..
  constructor
  · refine ⟨p,?_⟩
    intro o h
    rcases List.mem_cons.mp h with rfl|tail
    · apply (probe_exact p _ _).mpr; rw [reads]; rfl
    · obtain rfl := List.mem_singleton.mp tail
      apply (probe_exact p _ _).mpr; rw [reads]; rfl
  · rintro ⟨p,h⟩
    have no := (probe_exact p (.inr ⟨0,by decide⟩) false).mp (h _ List.mem_cons_self)
    have yes := (probe_exact p (.inr ⟨0,by decide⟩) true).mp (h _ (List.mem_cons_of_mem _ List.mem_cons_self))
    exact Bool.noConfusion (no.symm.trans yes)

end CVLab.DelayedBlocks.Dense.Named.LifeHistory.RectangleCover
