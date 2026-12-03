import CVLab.ThresholdProbeTransport

namespace CVLab.ThresholdSeamClosure

open EndpointSignatures
open Fiber (Bounds Geometry Matches Observation)
open Projection (Range)
open IndependentChainConditionalBudget (Port)
open IndependentGliderQueries (Thresholds)

variable {m : Nat} {widths : Fin m → Nat} {seams : List (Seam widths)}

/-- One first marker, either fixed or allowed to move within a feasible piece. -/
inductive ProbeAxis (seams : List (Seam widths)) where
  | fixed (p : Port widths)
  | internal (lane : Fin m) (r : Range) (valid : r ∈ supported seams [] lane) (live : r.lo+1 < r.hi)

namespace ProbeAxis

def span : ProbeAxis seams → Nat
  | .fixed _ => 0
  | .internal _ r _ _ => r.hi-2-r.lo

def first (a : ProbeAxis seams) : Fin (a.span+1) := ⟨0,Nat.zero_lt_succ _⟩

def inside (r : Range) (live : r.lo+1 < r.hi) (d : Fin (r.hi-2-r.lo+1)) :
    EndpointSignatures.Range.Internal r (r.lo+d.val) :=
  ⟨Nat.le_add_right ..,by
    have within := d.isLt
    omega⟩

def port : (a : ProbeAxis seams) → Fin (a.span+1) → Port widths
  | .fixed p, _ => p
  | .internal lane r valid live, d => SingleProbe.interiorPort lane r valid (r.lo+d.val) (inside r live d)

def Separated : ProbeAxis seams → ProbeAxis seams → Prop
  | .fixed _, .fixed _ => True
  | .internal lane r _ _, .fixed p
  | .fixed p, .internal lane r _ _ => p.1 ≠ lane ∨ p.2.val < r.lo ∨ r.hi ≤ p.2.val+1
  | .internal lane r _ _, .internal other s _ _ => lane ≠ other ∨ r.hi ≤ s.lo ∨ s.hi ≤ r.lo

instance (a b : ProbeAxis seams) : Decidable (a.Separated b) := by
  cases a <;> cases b <;> unfold Separated <;> infer_instance

theorem separated_symm (a b : ProbeAxis seams) (apart : a.Separated b) : b.Separated a := by
  cases a <;> cases b <;> simp only [Separated] at *
  · exact apart
  · exact apart
  · rcases apart with different | before | after
    · exact .inl (Ne.symm different)
    · exact .inr (.inr before)
    · exact .inr (.inl after)

theorem outside (lane : Fin m) (r : Range) (valid : r ∈ supported seams [] lane) (live : r.lo+1 < r.hi)
    (b : ProbeAxis seams) (apart : (internal lane r valid live).Separated b)
    (d : Fin (b.span+1)) (equal : (b.port d).1 = lane) :
    ¬ EndpointSignatures.Range.Internal r (b.port d).2.val := by
  intro inR
  obtain ⟨lo,hi⟩ := inR
  cases b with
  | fixed p =>
    rcases apart with different | before | after
    · exact different equal
    · change r.lo ≤ p.2.val at lo
      omega
    · change p.2.val+1 < r.hi at hi
      omega
  | internal other s checked openS =>
    change other = lane at equal
    rcases apart with different | before | after
    · exact different equal.symm
    · change s.lo+d.val+1 < r.hi at hi
      omega
    · change r.lo ≤ s.lo+d.val at lo
      have target := (inside s openS d).2
      omega

private def limitTo (box : Bounds widths) (lane : Fin m) (r : Range) : Bounds widths :=
  Bounds.ofFn
    (fun i => if i = lane then max (box.lower i) r.lo else box.lower i)
    (fun i => if i = lane then min (box.upper i) (r.hi-1) else box.upper i)
    (fun i => by
      dsimp only
      split
      · exact Nat.le_trans (Nat.min_le_left ..) (box.bounded i)
      · exact box.bounded i)

private theorem limitTo_exact (box : Bounds widths) (lane : Fin m) (r : Range)
    (live : r.lo+1 < r.hi) (t : Thresholds widths) :
    (limitTo box lane r).Contains t ↔ box.Contains t ∧ r.Has (t lane).val := by
  have atLane :
      (limitTo box lane r).lower lane ≤ (t lane).val ∧ (t lane).val ≤ (limitTo box lane r).upper lane ↔
        (box.lower lane ≤ (t lane).val ∧ (t lane).val ≤ box.upper lane) ∧ r.Has (t lane).val := by
    simp only [limitTo,Bounds.lower_ofFn,Bounds.upper_ofFn,if_true,Nat.max_le,Nat.le_min,Range.Has]
    omega
  constructor
  · intro inside
    have held := atLane.mp (inside lane)
    refine ⟨fun i => ?_,held.2⟩
    by_cases equal : i = lane
    · subst i
      exact held.1
    · simpa [limitTo,equal] using inside i
  · rintro ⟨base,here⟩ i
    by_cases equal : i = lane
    · subst i
      exact atLane.mpr ⟨base lane,here⟩
    · simpa [limitTo,equal] using base i

def InPiece : ProbeAxis seams → Thresholds widths → Prop
  | .fixed _, _ => False
  | .internal lane r _ _, t => r.Has (t lane).val

/-- Test the joint transcript and a lane range by a bounded closure. -/
def touches : ProbeAxis seams → List (Fiber.Observation widths) → Bool
  | .fixed _, _ => false
  | .internal lane r _ _, observations =>
    (Fiber.complete seams (limitTo (Fiber.observationsBounds observations) lane r)).isSome

theorem touches_exact (a : ProbeAxis seams) (observations : List (Fiber.Observation widths)) :
    a.touches observations = true ↔ ∃ t, Legal seams t ∧ Matches observations t ∧ a.InPiece t := by
  cases a with
  | fixed p => simp [touches,InPiece]
  | internal lane r valid live =>
    let box := limitTo (Fiber.observationsBounds observations) lane r
    change (Fiber.complete seams box).isSome = true ↔ ∃ t, Legal seams t ∧ Matches observations t ∧ r.Has (t lane).val
    have inside (t : Thresholds widths) : box.Contains t ↔ Matches observations t ∧ r.Has (t lane).val := by
      rw [limitTo_exact _ _ _ live,Fiber.observationsBounds_exact]
    constructor
    · intro existsFit
      obtain ⟨t,found⟩ := Option.isSome_iff_exists.mp existsFit
      have fits := Fiber.complete_fits seams box found
      exact ⟨t,fits.1,(inside t).mp fits.2⟩
    · rintro ⟨t,legal,matched,piece⟩
      rw [Fiber.complete_some seams box ⟨legal,(inside t).mpr ⟨matched,piece⟩⟩]
      rfl

/-- Costs are absent precisely on inconsistent transcripts. -/
def charge (g : Geometry seams) (observations : List (Fiber.Observation widths)) : Option Int :=
  (g.compile observations).map (fun plan => (Fiber.count plan.runs : Int))

theorem charge_cons_swap (g : Geometry seams) (p q : Fiber.Observation widths)
    (rest : List (Fiber.Observation widths)) :
    charge g (p::q::rest) = charge g (q::p::rest) := by
  unfold charge
  rw [g.compile_congr (p::q::rest) (q::p::rest) (by
    intro t _
    simp [Matches,List.mem_cons,forall_eq_or_imp,and_left_comm])]

theorem touches_invariant (a b : ProbeAxis seams) (apart : a.Separated b) (answer : Bool)
    (d : Fin (b.span+1)) :
    a.touches [(b.port d,answer)] = a.touches [(b.port b.first,answer)] := by
  cases a with
  | fixed p => rfl
  | internal lane r valid live =>
    cases b with
    | fixed p => rfl
    | internal other s checked liveS =>
      let b : ProbeAxis seams := .internal other s checked liveS
      have separate (equal : lane = other) (val : Nat) (inS : s.Has val) : ¬ r.Has val := by
        intro inR
        have ⟨_,_⟩ := inR
        have ⟨_,_⟩ := inS
        rcases apart with different | before | after
        · exact different equal
        · omega
        · omega
      apply Bool.eq_iff_iff.mpr
      rw [touches_exact,touches_exact]
      have move := ProbeTransport.support_move other lane checked separate [] (by simp)
        (inside s liveS d) (inside s liveS b.first) answer
      have empty (t : Thresholds widths) : Matches [] t := by simp [Matches]
      simpa only [InPiece,SingleProbe.matches_one,SingleProbe.bit,port,portName,SingleProbe.interiorPort,
        empty,true_and] using move

/-- The response cost changes at unit rate if the other answers permit that piece.
    A response that is impossible, or cannot meet the piece, is constant. -/
theorem charge_shift (g : Geometry seams) (a b : ProbeAxis seams) (apart : a.Separated b)
    (x : Fin (a.span+1)) (y : Fin (b.span+1)) (u v : Bool) :
    charge g [(a.port x,u),(b.port y,v)] =
      (charge g [(a.port a.first,u),(b.port y,v)]).map
        (fun k => k + (if a.touches [(b.port y,v)] then (if u then 1 else -1) else 0 : Int) * x.val) := by
  cases a with
  | fixed p => simp [port,touches]
  | internal lane r valid live =>
    let a : ProbeAxis seams := .internal lane r valid live
    let rest := [(b.port y,v)]
    let start := inside r live a.first
    let target := inside r live x
    change (g.compile ((SingleProbe.interiorPort lane r valid _ target,u)::rest)).map _ =
      ((g.compile ((SingleProbe.interiorPort lane r valid _ start,u)::rest)).map _).map
        (fun k : Int => k + (if a.touches rest then (if u then 1 else -1) else 0) * (x.val : Int))
    have separated : ∀ o ∈ rest, o.1.1 = lane → ¬ EndpointSignatures.Range.Internal r o.1.2.val := by
      intro o listed
      have eq : o = (b.port y,v) := by simpa [rest] using listed
      subst o
      exact outside lane r valid live b apart y
    by_cases touching : a.touches rest = true
    · obtain ⟨t0,legal0,fit0,room⟩ := (touches_exact ..).mp touching
      have meets : ∃ t, Legal seams t ∧ Matches rest t ∧ r.Has (t lane).val := ⟨t0,legal0,fit0,room⟩
      obtain ⟨base,compiledBase⟩ := Option.isSome_iff_exists.mp ((g.compile_some rest).mpr ⟨t0,legal0,fit0⟩)
      have build (z : Nat) (inR : EndpointSignatures.Range.Internal r z) :
          ∃ plan, g.compile ((SingleProbe.interiorPort lane r valid z inR,u)::rest) = some plan := by
        apply Option.isSome_iff_exists.mp
        apply (g.compile_some _).mpr
        let k := if u then z else z+1
        have loc : r.Has k := by
          obtain ⟨_,_⟩ := inR
          cases u <;> simp [k,Range.Has] <;> omega
        obtain ⟨t,legal,matched,atK⟩ := ProbeTransport.witness_at lane valid rest separated meets k loc
        refine ⟨t,legal,(ProbeTransport.matches_cons ..).mpr ⟨?_,matched⟩⟩
        change decide ((t lane).val ≤ z) = u
        rw [atK]
        cases u <;> simp [k]
      obtain ⟨atFirst,fstPlan⟩ := build _ start
      obtain ⟨atX,herePlan⟩ := build _ target
      rw [fstPlan,herePlan]
      simp only [touching,if_true]
      have z : (r.lo+x.val)-(r.lo+a.first.val) = x.val := by
        change r.lo+x.val-(r.lo+0) = x.val
        omega
      have order : r.lo+a.first.val ≤ r.lo+x.val := Nat.add_le_add_left (Nat.zero_le _) _
      cases u
      · have delta := ProbeTransport.false_count_difference g lane valid rest separated meets start target order
          compiledBase fstPlan herePlan
        rw [z] at delta
        change some (Fiber.count atX.runs : Int) = some ((Fiber.count atFirst.runs : Int) + (-1)*(x.val : Int))
        apply congrArg some
        have casted : (Fiber.count atFirst.runs : Int) = ((Fiber.count atX.runs+x.val : Nat) : Int) :=
          congrArg Int.ofNat delta
        rw [Int.natCast_add] at casted
        omega
      · have delta := ProbeTransport.true_count_difference g lane valid rest separated meets start target order
          compiledBase fstPlan herePlan
        rw [z] at delta
        change some (Fiber.count atX.runs : Int) = some ((Fiber.count atFirst.runs : Int) + 1*(x.val : Int))
        apply congrArg some
        have casted : (Fiber.count atX.runs : Int) = ((Fiber.count atFirst.runs+x.val : Nat) : Int) :=
          congrArg Int.ofNat delta
        rwa [Int.natCast_add,← Int.one_mul (x.val : Int)] at casted
    · have avoids (t : Thresholds widths) (legal : Legal seams t) (matched : Matches rest t) :
          ¬ r.Has (t lane).val := fun here => touching ((touches_exact ..).mpr ⟨t,legal,matched,here⟩)
      rw [ProbeTransport.compile_disjoint g lane rest avoids valid target start u]
      simp [touching,Function.comp_def]

end ProbeAxis
end CVLab.ThresholdSeamClosure
