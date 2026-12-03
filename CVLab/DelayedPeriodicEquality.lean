import CVLab.DelayedBlockExpressions
import CVLab.PeriodicWordCompare

namespace CVLab.DelayedBlocks

open CVLab.CausalColumnSeam.ExteriorCut.MovingBand

namespace LatePeriodic

/-- The isolated patterns that survive the verified transient.
    The joint payload disappears in Life and becomes a block in HighLife. -/
def image (high : Bool) (time : Nat) (g : Glyph) : Fin 5 :=
  if g.below then
    if g.above then (if high then 4 else 0) else (if time%2 = 0 then 1 else 2)
  else if g.above then 3 else 0

def cells (id : Fin 5) : List Point :=
  if id = 0 then [] else if id = 1 then DelayedProbe.lower else
  if id = 2 then DelayedProbe.lowerNext else if id = 3 then DelayedProbe.upperFixed
  else jointFixed true

theorem image_inj (a b : Fin 5) (same : finitePattern (cells a) = finitePattern (cells b)) : a=b := by
  have check : ∀ u v : Fin 5,
      ([((0,-2) : Point),(1,-3),(0,2),(-2,4)].map (finitePattern (cells u))) =
      ([((0,-2) : Point),(1,-3),(0,2),(-2,4)].map (finitePattern (cells v))) → u=v := by decide +kernel
  exact check a b (congrArg (fun config => [((0,-2) : Point),(1,-3),(0,2),(-2,4)].map config) same)

private theorem from_fixed (r : Rule) (p : Config) (fixed : step r p = p) (age : Nat) :
    evolve r age p = p := by
  induction age with
  | zero => rfl
  | succ k ih => rw [evolve,ih,fixed]

private theorem lower_at (high : Bool) (t : Nat) :
    evolve (rule high) t (finitePattern DelayedProbe.lower) =
      finitePattern (if t%2=0 then DelayedProbe.lower else DelayedProbe.lowerNext) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [evolve,ih]
    have orbit := DelayedProbe.small_orbits high
    by_cases even : t%2=0
    · rw [if_pos even,if_neg (by omega)]; exact orbit.1
    · rw [if_neg even,if_pos (by omega)]; exact orbit.2.1

theorem image_exact (high : Bool) (time : Nat) (g : Glyph) (ready : settles high ≤ time) :
    evolve (rule high) time g.seed = finitePattern (cells (image high time g)) := by
  obtain ⟨lo,hi⟩ := g
  cases lo <;> cases hi
  · exact from_fixed _ _ (step_empty _ (quiescent high)) time
  · have two : 2 ≤ time := by cases high <;> simp [settles] at ready <;> omega
    have clock : time = 2+(time-2) := by omega
    have orbit := DelayedProbe.small_orbits high
    change evolve (rule high) time (finitePattern DelayedProbe.upper) = finitePattern DelayedProbe.upperFixed
    rw [clock,evolve_add]
    change evolve (rule high) (time-2) (step (rule high) (step (rule high) (finitePattern DelayedProbe.upper))) = _
    have first : step (rule high) (finitePattern DelayedProbe.upper) = finitePattern DelayedProbe.upperNext :=
      orbit.2.2.1
    have next : step (rule high) (finitePattern DelayedProbe.upperNext) = finitePattern DelayedProbe.upperFixed :=
      orbit.2.2.2.1
    rw [first,next]
    exact from_fixed _ _ orbit.2.2.2.2 _
  · change evolve (rule high) time (finitePattern DelayedProbe.lower) =
      finitePattern (cells (if time%2=0 then 1 else 2))
    rw [lower_at]
    split <;> rfl
  · have fixed : step (rule high) (finitePattern (jointFixed high)) = finitePattern (jointFixed high) := by
      rw [← sparsePlaneStep_exact _ (quiescent high)]
      have check : ∀ flag : Bool, ((sparsePlaneStep (rule flag) (jointFixed flag)).all (jointFixed flag).contains &&
        (jointFixed flag).all (sparsePlaneStep (rule flag) (jointFixed flag)).contains) = true := by decide +kernel
      have ⟨left,right⟩ := Bool.and_eq_true_iff.mp (check high)
      funext p
      apply Bool.eq_iff_iff.mpr
      exact ⟨fun yes => List.all_eq_true.mp left p (List.contains_iff_mem.mp yes),
        fun yes => List.all_eq_true.mp right p (List.contains_iff_mem.mp yes)⟩
    have clock : time = settles high+(time-settles high) := by omega
    change evolve (rule high) time (Glyph.mk true true).seed = _
    have settled : evolve (rule high) (settles high) (Glyph.mk true true).seed = finitePattern (jointFixed high) :=
      joint_settles high
    rw [clock,evolve_add,settled,from_fixed _ _ fixed]
    cases high <;> rfl

/-- A bi-infinite strip of glyphs with a nonempty period. -/
structure Period where
  word : Array Glyph
  nonempty : 0 < word.size

def Period.get (p : Period) (i : Int) : Glyph := IndexedArray.periodicAt p.word p.nonempty i

def Period.seed (p : Period) (high : Bool) : Config :=
  IndexedStrips.view (bandWidth high) (leftAt high 0) (fun i => (p.get i).seed)

private theorem Period.physical_iff (a b : Period) (high : Bool) (s t : Nat)
    (hs : settles high ≤ s) (ht : settles high ≤ t) :
    evolve (rule high) s (a.seed high) = evolve (rule high) t (b.seed high) ↔
      ∀ i : Int, image high s (a.get i) = image high t (b.get i) := by
  have left (time : Nat) (ready : settles high ≤ time) : leftAt high time = leftAt high (settles high) := by
    simp [leftAt,phase,Nat.min_eq_right ready]
  constructor
  · intro eq i
    apply image_inj
    rw [← image_exact high s _ hs,← image_exact high t _ ht]
    funext point
    by_cases inside : IndexedStrips.InStrip (bandWidth high) (leftAt high (settles high)) point
    · let src := IndexedStrips.stride (bandWidth high)*i
      let site := add point (src,0)
      have localEq : IndexedStrips.localPoint (bandWidth high) i site = point := by
        apply Prod.ext <;> simp [site,src,IndexedStrips.localPoint,add,sub]
      have asRead := congrFun eq site
      rw [Period.seed,Period.seed,evolve_layout,evolve_layout,left s hs,left t ht,
        IndexedStrips.view_at _ _ i _ _ (localEq ▸ inside),
        IndexedStrips.view_at _ _ i _ _ (localEq ▸ inside),localEq] at asRead
      exact asRead
    · have dark (time : Nat) (ready : settles high ≤ time) (g : Glyph) :
          evolve (rule high) time g.seed point = false := by
        apply Bool.eq_false_iff.mpr
        intro yes
        have fits := live_in_strip high g time point yes
        rw [left time ready] at fits
        exact inside fits
      rw [dark s hs,dark t ht]
  · intro same
    rw [Period.seed,Period.seed,evolve_layout,evolve_layout,left s hs,left t ht]
    apply congrArg (IndexedStrips.view (bandWidth high) (leftAt high (settles high)))
    funext i
    rw [image_exact high s _ hs,image_exact high t _ ht,same]

private def Period.sameAfter (a b : Period) (high : Bool) (s t : Nat) : Bool :=
  (List.range (a.word.size+b.word.size)).all fun i =>
    image high s (a.get i) == image high t (b.get i)

private theorem get_add (p : Period) (i k : Int) :
    p.get (i+k*(p.word.size : Int)) = p.get i := by
  simp [Period.get,IndexedArray.periodicAt,Int.add_emod,Int.mul_emod]

private theorem Period.sameAfter_exact (a b : Period) (high : Bool) (s t : Nat)
    (hs : settles high ≤ s) (ht : settles high ≤ t) :
    a.sameAfter b high s t = true ↔ evolve (rule high) s (a.seed high) = evolve (rule high) t (b.seed high) := by
  rw [physical_iff a b high s t hs ht]
  simp only [Period.sameAfter,List.all_eq_true,List.mem_range,beq_iff_eq]
  constructor
  · intro initial i
    have onNat := PeriodicWordCompare.periodic_agree
      (fun n => image high s (a.get n)) (fun n => image high t (b.get n)) a.word.size b.word.size
      a.nonempty b.nonempty (fun j => by simpa using congrArg (image high s) (get_add a j 1))
      (fun j => by simpa using congrArg (image high t) (get_add b j 1)) initial
    let k : Int := (-i).toNat
    let p : Int := a.word.size
    let q : Int := b.word.size
    have pa : 0 < p := Int.ofNat_lt.mpr a.nonempty
    have qb : 0 < q := Int.ofNat_lt.mpr b.nonempty
    have kpos : 0 ≤ k := by dsimp [k]; omega
    have pq : 1 ≤ p*q := by have := Int.mul_pos pa qb; omega
    have large : k ≤ k*(p*q) := by
      simpa using Int.mul_le_mul_of_nonneg_left pq kpos
    let j := i+k*(p*q)
    have nn : 0 ≤ j := by dsimp [j,k] at *; omega
    have agree := onNat j.toNat
    change image high s (a.get (j.toNat : Int)) = image high t (b.get (j.toNat : Int)) at agree
    rw [Int.toNat_of_nonneg nn] at agree
    have ea : j = i+(k*q)*p := by simp [j,Int.mul_assoc,Int.mul_comm p q]
    have eb : j = i+(k*p)*q := by simp [j,Int.mul_assoc]
    have aShift : a.get j = a.get i := by rw [ea]; exact get_add a i (k*q)
    have bShift : b.get j = b.get i := by rw [eb]; exact get_add b i (k*p)
    simpa only [aShift,bShift] using agree
  · exact fun same i _ => same i

/-- Admit only observations in the verified late-time range. A successful
    result decides physical equality of the two infinite evolved planes. -/
def Period.compare (a b : Period) (high : Bool) (s t : Nat) : Option Bool :=
  if settles high ≤ s ∧ settles high ≤ t then some (a.sameAfter b high s t) else none

theorem Period.compare_true (a b : Period) (high : Bool) (s t : Nat) :
    a.compare b high s t = some true ↔
      settles high ≤ s ∧ settles high ≤ t ∧
        evolve (rule high) s (a.seed high) = evolve (rule high) t (b.seed high) := by
  unfold Period.compare
  split
  next ready => simp [Period.sameAfter_exact a b high s t ready.1 ready.2,ready.1,ready.2]
  next early => simp [show ¬(settles high ≤ s ∧ settles high ≤ t ∧ _) from fun h => early ⟨h.1,h.2.1⟩]

theorem Period.compare_none (a b : Period) (high : Bool) (s t : Nat) :
    a.compare b high s t = none ↔ s < settles high ∨ t < settles high := by
  unfold Period.compare
  split <;> simp_all <;> omega

end LatePeriodic
end CVLab.DelayedBlocks
