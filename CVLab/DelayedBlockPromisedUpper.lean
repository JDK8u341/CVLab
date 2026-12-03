import CVLab.CellQueryPlan
import CVLab.DelayedBlockThreeProbeSearch

namespace CVLab.DelayedBlocks.Dense.Named.LifeHistory.RectangleCover.PromisedUpper

open CellQueryPlan

private abbrev Cache := List Bool × Option (Fin 3)


private def record (s : Cache) (x y : Bool) : Cache :=
  ((x || y) :: s.1, s.2.orElse fun _ =>
    if x || y then some (if y then (if x then 0 else 1) else 2) else none)

/-- Two physical reads per prefix name. Store one bit per name and retain the
    phase of the first live name. -/
private def measure (high : Bool) : List (Fin n) → Cache → Plan Cache
  | [],s => .done s
  | i :: rest,s => .ask (lanePoint high i (0,2)) fun x =>
      .ask (lanePoint high i (1,2)) fun y => measure high rest (record s x y)

private theorem measure_depth (high : Bool) (names : List (Fin n)) (s : Cache) :
    depth (measure high names s) = 2*names.length := by
  induction names generalizing s with
  | nil => rfl
  | cons i is ih => simp [measure,depth,ih]; omega

private theorem record_correct (s : Cache) (on : Bool) (t : Nat) :
    record s (phasePair on t).1 (phasePair on t).2 =
      (on :: s.1,s.2.orElse fun _ => if on then some (ThreeProbe.phase t) else none) := by
  cases on <;> rcases t with _ | (_ | t)
  all_goals first | rfl | simp [record,phasePair,ThreeProbe.phase,Nat.min_eq_right (show 2 ≤ t+2 by omega)]

private theorem measure_correct {high : Bool} (atlas : Atlas high) (a : Slice n) (t : Nat)
    (names : List (Fin n)) (s : Cache) :
    run (renderRule atlas a t) (measure high names s) =
      ((names.map (member a)).reverse ++ s.1,
        s.2.orElse fun _ => if names.any (member a) then some (ThreeProbe.phase t) else none) := by
  induction names generalizing s with
  | nil => cases s with | mk bs clock => cases clock <;> rfl
  | cons i rest ih =>
    simp only [measure,run]
    change run _ (measure high rest (record s (probePair high i (renderRule atlas a t)).1 (probePair high i (renderRule atlas a t)).2)) = _
    rw [probePair_exact,record_correct,ih]
    apply Prod.ext
    · simp [List.append_assoc]
    · cases s.2 <;> cases h : member a i <;> cases ht : rest.any (member a) <;> simp [List.any_cons,h,ht,Option.orElse]

private def front (k : Nat) : List (Fin (k+3)) := (List.finRange k).map (Fin.castAdd 3)

private def fullBits (k : Nat) (stored : Array Bool) (suffix : Fin 3 → Bool) : Fin (k+3) → Bool :=
  Fin.addCases (motive := fun _ => Bool) (fun i : Fin k => stored[i.val]?.getD false) suffix

private theorem fullBits_exact (bits : Fin (k+3) → Bool) :
    fullBits k ((front k).map bits).toArray (fun j => bits (Fin.natAdd k j)) = bits := by
  funext i
  refine Fin.addCases (motive := fun i =>
    fullBits k ((front k).map bits).toArray (fun j => bits (Fin.natAdd k j)) i = bits i) ?_ ?_ i
  · intro j
    simp [fullBits,front,List.getElem?_eq_getElem,j.isLt]
  · intro j
    simp [fullBits]

private theorem suffix_nonempty (bits : Fin (k+3) → Bool)
    (dark : (front k).any bits = false) (live : ∃ i, bits i = true) :
    ∃ j, bits (Fin.natAdd k j) = true := by
  obtain ⟨i,hi⟩ := live
  refine Fin.addCases (motive := fun i => bits i = true → ∃ j, bits (Fin.natAdd k j) = true) ?_ ?_ i hi
  · intro j hj
    have visited : (front k).any bits = true := List.any_eq_true.mpr
      ⟨Fin.castAdd 3 j,List.mem_map.mpr ⟨j,mem_finRange j,rfl⟩,hj⟩
    simp [dark] at visited
  · exact fun j hj => ⟨j,hj⟩

private theorem read_capped (high : Bool) (bits : Fin n → Bool) (t : Nat) :
    readNamed high bits (ThreeProbe.phase t).val = readNamed high bits t := by
  rcases t with _ | (_ | t)
  · rfl
  · rfl
  · change readNamed high bits (min (t+2) 2) = _
    rw [Nat.min_eq_right (show 2 ≤ t+2 by omega)]
    rfl

private def finish (high : Bool) (k : Nat) (s : Cache) : Plan Config :=
  let stored := s.1.reverse.toArray
  let plane (suffix : Fin 3 → Bool) (clock : Fin 3) :=
    readNamed high (fullBits k stored suffix) clock.val
  match s.2 with
  | none => bind (ThreeProbe.three high (Fin.natAdd k)) fun result => .done (plane result.1 result.2)
  | some clock => bind (ThreeProbe.known high (Fin.natAdd k) clock) fun bits => .done (plane bits clock)

private theorem finish_depth (high : Bool) (k : Nat) (s : Cache) :
    depth (finish high k s) ≤ 5 := by
  unfold finish
  dsimp only
  cases s.2 with
  | none =>
    exact Nat.le_trans (depth_bind_le _ _ 0 (fun _ => Nat.le_refl 0)) (ThreeProbe.three_depth ..)
  | some clock =>
    have h := ThreeProbe.known_depth high (Fin.natAdd k) clock
    refine Nat.le_trans (depth_bind_le _ _ 0 (fun _ => Nat.le_refl 0)) ?_
    change depth (ThreeProbe.known _ _ _) + 0 ≤ 5
    exact Nat.le_trans (Nat.le_of_eq h) (by decide)

/-- Identify a nonempty plane with unknown clock on k+3 named lanes.
    The first k bits are cached. The last three use either their known phase
    or the local nonempty promise inherited from an entirely dark prefix. -/
def plan (high : Bool) (k : Nat) : Plan Config :=
  bind (measure high (front k) ([],none)) (finish high k)

theorem plan_depth (high : Bool) (k : Nat) : depth (plan high k) ≤ 2*k+5 := by
  have bound := depth_bind_le (measure high (front k) ([],none)) (finish high k) 5 (finish_depth high k)
  simpa [plan,measure_depth,front] using bound

theorem plan_exact {high : Bool} (atlas : Atlas high) (a : Slice (k+3)) (t : Nat)
    (on : ∃ i, member a i = true) :
    run (renderRule atlas a t) (plan high k) = renderRule atlas a t := by
  simp only [plan,run_bind,measure_correct,List.append_nil,Option.orElse,finish,List.reverse_reverse]
  cases active : (front k).any (member a) with
  | false =>
    have lastOn := suffix_nonempty (member a) active on
    simp only [Bool.false_eq_true,if_false,run_bind,ThreeProbe.three_exact atlas a t _ lastOn,run]
    rw [fullBits_exact,read_capped]
    exact readLane_exact atlas a t
  | true =>
    simp only [if_true,run_bind,ThreeProbe.known_exact atlas a t,run]
    rw [fullBits_exact,read_capped]
    exact readLane_exact atlas a t

end CVLab.DelayedBlocks.Dense.Named.LifeHistory.RectangleCover.PromisedUpper
