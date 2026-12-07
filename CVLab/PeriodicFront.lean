import CVLab.IndexedRectangles
import CVLab.PlanarFrontDegree
import CVLab.PeriodicColumnDegree
import CVLab.InteractionExamples
import CVLab.OddSupportLinearLower

namespace CVLab.PeriodicColumns

/-- A row of periodic seeds on a single horizontal line. -/
def rowSeed (origin : Int) (values : Int → Bool) : Config :=
  fun site => (site.2 == origin) && values site.1

theorem rowSeed_front (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (origin : Int) (row : Int → Bool) (t : Nat) (x : Int) :
    evolve rule t (rowSeed origin row) (x,origin-t) = true ↔
      ∀ z : Int, x-t ≤ z → z ≤ x+t → row z = true := by
  change evolve rule t (columnSeed origin row ∘ IndexedStrips.swapAxes) (x,origin-t) = true ↔ _
  rw [IndexedStrips.swap_evolve]
  exact evolve_column_front_iff rule supported origin row t x

/-- At earliest arrival, the initial line is the only part of the
nonblank half-plane that can affect the requested output. -/
theorem frontOfHalfPlane (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (origin : Int) (initial : Config) (blank : ∀ site, site.2 < origin → initial site = false)
    (t : Nat) (x : Int) :
    evolve rule t initial (x,origin-t) = true ↔
      ∀ z : Int, x-t ≤ z → z ≤ x+t → initial (z,origin) = true := by
  have same : agreeWithin t (x,origin-t) initial (rowSeed origin (fun z => initial (z,origin))) := by
    rintro ⟨i,j⟩ near
    have noLater : j ≤ origin := by omega
    by_cases onLine : j = origin
    · subst j
      simp [rowSeed]
    · have quiet := blank (i,j) (by change j < origin; omega)
      simp [rowSeed,onLine,quiet]
  rw [evolve_local rule t same]
  exact rowSeed_front rule supported origin _ t x

theorem beforeFront (rule : Rule) (quiet : rule false 0 = false)
    (origin : Int) (initial : Config) (blank : ∀ site, site.2 < origin → initial site = false)
    (t : Nat) (site : Point) (ahead : site.2 < origin-t) : evolve rule t initial site = false := by
  have same : agreeWithin t site initial emptyConfig := by
    intro q close
    exact blank q (by omega)
  have vacuum (n : Nat) : evolve rule n emptyConfig = emptyConfig := by
    induction n with
    | zero => rfl
    | succ n ih => rw [evolve,ih,step_empty rule quiet]
  rw [evolve_local rule t same,vacuum]
  rfl

private def flipVertical (p : Point) : Point := (p.1,-p.2)

theorem rowSeed_evolve_reflect (rule : Rule) (origin : Int) (row : Int → Bool) (t : Nat) (site : Point) :
    evolve rule t (rowSeed origin row) site =
      evolve rule t (rowSeed (-origin) row) (site.1,-site.2) := by
  have reflected : rowSeed (-origin) row ∘ flipVertical = rowSeed origin row := by
    funext ⟨x,y⟩
    by_cases same : y = origin
    · simp [Function.comp_def,flipVertical,rowSeed,same]
    · have different : -y ≠ -origin := by omega
      simp [Function.comp_def,flipVertical,rowSeed,beq_eq_false_iff_ne.mpr same,beq_eq_false_iff_ne.mpr different]
  rw [← reflected,evolve_reindex rule flipVertical (by intro a b; simp [flipVertical,add,Int.neg_add])
    (by decide +kernel)]
  rfl

private theorem residue_add_mod (p : Nat) (start : Int) (i : Nat) :
    residue p (start+((i%(p+1) : Nat) : Int)) = residue p (start+i) := by
  apply Fin.ext
  have a := residue_value p (start+((i%(p+1) : Nat) : Int))
  have b := residue_value p (start+i)
  rw [Int.ofNat_emod,Int.add_emod_emod] at a
  exact Int.ofNat.inj (a.trans b.symm)

private theorem residue_block_injective (p : Nat) (start : Int) (a b : Nat)
    (aFits : a < p+1) (bFits : b < p+1)
    (same : residue p (start+a) = residue p (start+b)) : a = b := by
  have equal := congrArg (fun i : Fin (p+1) => (i.val : Int)) same
  simp only [residue_value] at equal
  have rem := (Int.emod_sub_cancel_right start).mpr equal
  rw [show start+(a : Int)-start = a by omega,show start+(b : Int)-start = b by omega] at rem
  rw [Int.emod_eq_of_lt (by omega : 0 ≤ (a : Int)) (by omega),Int.emod_eq_of_lt (by omega : 0 ≤ (b : Int)) (by omega)] at rem
  omega

/-- The distinct residues seen by a consecutive integer interval. -/
def intervalResidues (p : Nat) (start : Int) (width : Nat) : List (Fin (p+1)) :=
  (List.finRange (min (p+1) width)).map fun i => residue p (start+i.val)

theorem mem_intervalResidues (p : Nat) (start : Int) (width : Nat) (i : Fin (p+1)) :
    i ∈ intervalResidues p start width ↔
      ∃ z : Int, start ≤ z ∧ z < start+(width : Int) ∧ residue p z = i := by
  constructor
  · intro listed
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp listed
    have within := j.isLt
    exact ⟨start+(j.val : Int),by omega,by omega,rfl⟩
  · rintro ⟨z,lo,hi,rfl⟩
    let d := (z-start).toNat
    have atZ : start+(d : Int) = z := by
      dsimp only [d]
      rw [Int.toNat_of_nonneg (by omega)]
      omega
    have dFits : d < width := by omega
    let j : Fin (min (p+1) width) := ⟨d%(p+1),Nat.lt_min.mpr
      ⟨Nat.mod_lt _ (by omega),Nat.lt_of_le_of_lt (Nat.mod_le ..) dFits⟩⟩
    apply List.mem_map.mpr
    exact ⟨j,by simp [List.finRange],(residue_add_mod p start d).trans (congrArg (residue p) atZ)⟩

@[simp] theorem intervalResidues_length (p : Nat) (start : Int) (width : Nat) :
    (intervalResidues p start width).length = min (p+1) width := by simp [intervalResidues]

theorem intervalResidues_nodup (p : Nat) (start : Int) (width : Nat) :
    (intervalResidues p start width).Nodup := by
  apply List.pairwise_map.mpr
  apply (finRange_distinct (min (p+1) width)).imp
  intro a b different equal
  have av := a.isLt
  have bv := b.isLt
  exact different (Fin.ext (residue_block_injective p start a.val b.val (by omega) (by omega) equal))

/-- A reference expression for the row seen at earliest arrival. -/
def leadingRow {p : Nat} (row : Row p) (t : Nat) (x : Int) : Bool :=
  (intervalResidues p (x-t) (2*t+1)).all row

theorem leadingRow_iff {p : Nat} (row : Row p) (t : Nat) (x : Int) :
    leadingRow row t x = true ↔ ∀ z : Int, x-t ≤ z → z ≤ x+t → row (residue p z) = true := by
  rw [leadingRow,List.all_eq_true]
  constructor
  · intro all z lo hi
    exact all _ ((mem_intervalResidues _ _ _ _).mpr ⟨z,lo,by omega,rfl⟩)
  · intro all i listed
    obtain ⟨z,lo,hi,rfl⟩ := (mem_intervalResidues _ _ _ _).mp listed
    exact all z lo (by omega)

theorem leadingRow_exact (rule : Rule) (supported : rule = life ∨ rule = highLife)
    {p : Nat} (row : Row p) (origin : Int) (t : Nat) (x : Int) :
    leadingRow row t x = evolve rule t (rowSeed origin (fun z => row (residue p z))) (x,origin-t) :=
  Bool.eq_iff_iff.mpr ((leadingRow_iff row t x).trans (rowSeed_front rule supported origin _ t x).symm)

theorem leadingRow_above_exact (rule : Rule) (supported : rule = life ∨ rule = highLife)
    {p : Nat} (row : Row p) (origin : Int) (t : Nat) (x : Int) :
    leadingRow row t x = evolve rule t (rowSeed origin (fun z => row (residue p z))) (x,origin+t) := by
  rw [rowSeed_evolve_reflect rule origin _ t (x,origin+t)]
  change _ = evolve rule t (rowSeed (-origin) _) (x,-(origin+(t : Int)))
  rw [show -(origin+(t : Int)) = -origin-(t : Int) by omega]
  exact leadingRow_exact rule supported row (-origin) t x

/-- Repeated offsets on a short period identify the same Boolean variable. -/
theorem leadingRow_degree (p : Nat) (t : Nat) (x : Int) :
    BooleanInteraction.ExactDegree (min (p+1) (2*t+1)) (fun row : Row p => leadingRow row t x) := by
  let slots := intervalResidues p (x-t) (2*t+1)
  have length := intervalResidues_length p (x-t) (2*t+1)
  change BooleanInteraction.ExactDegree _ (fun row : Row p => slots.all row)
  rw [← length]
  refine ⟨slotDegree_of_support ?_,fun d small => slotDegree_all_lower slots (intervalResidues_nodup _ _ _) d small⟩
  intro a b same
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true]
  exact ⟨fun all i listed => (same i listed) ▸ all i listed,fun all i listed => (same i listed).symm ▸ all i listed⟩

theorem intervalResidues_full (p : Nat) (start : Int) (width : Nat) (full : p+1 ≤ width)
    (i : Fin (p+1)) : i ∈ intervalResidues p start width := by
  let j := residue p ((i.val : Int)-start)
  have room : j.val < min (p+1) width :=
    Nat.lt_min.mpr ⟨j.isLt,Nat.lt_of_lt_of_le j.isLt full⟩
  have address : residue p (start+(j.val : Int)) = i := by
    rw [Int.add_comm]
    change translate p (residue p ((i.val : Int)-start)) start = i
    rw [translate_residue,Int.sub_add_cancel,residue_repr]
  exact List.mem_map.mpr ⟨⟨j.val,room⟩,by simp [List.finRange],address⟩

theorem leadingRow_saturated {p : Nat} (row : Row p) (t : Nat) (x : Int) (full : p+1 ≤ 2*t+1) :
    leadingRow row t x = (List.finRange (p+1)).all row := by
  apply Bool.eq_iff_iff.mpr
  simp only [leadingRow,List.all_eq_true]
  exact ⟨fun each i _ => each i (intervalResidues_full _ _ _ full i),
    fun each i _ => each i (mem_finRange i)⟩

/-- All columns of the leading layer are live exactly for the all-live seed,
even when the prediction time has not yet covered a whole period. -/
theorem allLeading_iff {p : Nat} (row : Row p) (t : Nat) :
    (∀ i : Fin (p+1), leadingRow row t i.val = true) ↔ ∀ i, row i = true := by
  constructor
  · intro all i
    have own := (leadingRow_iff row t i.val).mp (all i) i.val (by omega) (by omega)
    simpa only [residue_repr] using own
  · intro every i
    exact (leadingRow_iff row t i.val).mpr (fun z _ _ => every (residue p z))

/-- A joint reading of the leading row needs the full period in an affine
encoding, even when the decoder and its spatial dependence are arbitrary. -/
theorem allLeading_affine_lower (p t bits : Nat) (encode : BitVec (p+1) → BitVec bits)
    (affine : ∀ a b, encode (a ^^^ b) = encode a ^^^ encode b ^^^ encode 0)
    (keeps : ∀ a b, encode a = encode b → ∀ i : Fin (p+1),
      leadingRow (p := p) (fun j => a.getLsbD j.val) t i.val =
        leadingRow (p := p) (fun j => b.getLsbD j.val) t i.val) :
    p+1 ≤ bits := by
  let full : BitVec (p+1) := BitVec.allOnes _
  let predicate (a : BitVec (p+1)) := a == full
  have onlyFull (a : BitVec (p+1)) :
      (∀ i : Fin (p+1), leadingRow (p := p) (fun j => a.getLsbD j.val) t i.val = true) ↔ a = full := by
    rw [allLeading_iff]
    constructor
    · intro each
      apply BitVec.eq_of_getLsbD_eq
      intro k fits
      have bit := each ⟨k,fits⟩
      simpa [full,BitVec.getLsbD_allOnes,fits] using bit
    · rintro rfl i
      simp [full,BitVec.getLsbD_allOnes,i.isLt]
  have rigid : NoXorPeriod predicate := by
    intro delta same
    have only : full ^^^ delta = full := by simpa [predicate] using same full
    exact (BitVec.xor_right_inj full).mp (only.trans BitVec.xor_zero.symm)
  let decode (code : BitVec bits) := code == encode full
  have reads (a : BitVec (p+1)) : decode (encode a) = predicate a := by
    apply Bool.eq_iff_iff.mpr
    simp only [decode,predicate,beq_iff_eq]
    exact ⟨fun same => (onlyFull a).mp (fun i => (keeps a full same i).trans ((onlyFull full).mpr rfl i)),
      fun same => congrArg encode same⟩
  exact no_period_affine_readout_lower predicate rigid encode affine decode reads

/-- For a fixed saturated time, an unrestricted encoding of the entire
leading layer needs one bit. A single dead site distinguishes the all-live row. -/
theorem saturated_boolean_code (p t : Nat) (full : p+1 ≤ 2*t+1) :
    (∃ encode : Row p → Bool, ∀ row x, encode row = leadingRow row t x) ∧
      ¬ (∃ encode : Row p → Unit, ∀ a b, encode a = encode b →
        ∀ x, leadingRow a t x = leadingRow b t x) := by
  constructor
  · exact ⟨fun row => (List.finRange (p+1)).all row,fun row x => (leadingRow_saturated row t x full).symm⟩
  · rintro ⟨encode,keeps⟩
    let lit : Row p := fun _ => true
    let dark : Row p := fun i => i != 0
    have same : encode lit = encode dark := Subsingleton.elim _ _
    have litFront : leadingRow lit t 0 = true :=
      (leadingRow_iff lit t 0).mpr (fun _ _ _ => rfl)
    have darkFront : leadingRow dark t 0 = false := by
      apply Bool.eq_false_iff.mpr
      intro seen
      have atZero := (leadingRow_iff dark t 0).mp seen 0 (by omega) (by omega)
      have sameZero : residue p 0 = (0 : Fin (p+1)) := by
        have zeroNat : ((0 : Fin (p+1)).val : Int) = 0 := rfl
        rw [← zeroNat]
        exact residue_repr p _
      simp [sameZero,dark] at atZero
    have equal := keeps lit dark same 0
    rw [litFront,darkFront] at equal
    contradiction

private theorem bitVec_width_le_of_injective {n m : Nat} (encode : BitVec n → BitVec m)
    (injective : ∀ x y, encode x = encode y → x = y) : n ≤ m := by
  let embed (i : Fin (2^n)) : Fin (2^m) := (encode (BitVec.ofFin i)).toFin
  have unique : ((List.finRange (2^n)).map embed).Nodup := by
    apply List.pairwise_map.mpr
    exact (finRange_distinct _).imp fun no eq => no (congrArg BitVec.toFin
      (injective _ _ (congrArg (fun i : Fin (2^m) => BitVec.ofFin i) eq)))
  have bound := nodup_length_of_subset _ (List.finRange (2^m)) unique (fun i _ => mem_finRange i)
  simp only [List.length_map,List.length_finRange] at bound
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp bound

/-- An arbitrary decoder which answers all times, including zero, still
needs to distinguish every independent periodic input bit. -/
theorem allTimes_bits_lower (p bits : Nat) (encode : BitVec (p+1) → BitVec bits)
    (keeps : ∀ a b, encode a = encode b → ∀ (t : Nat) (i : Fin (p+1)),
      leadingRow (p := p) (fun j => a.getLsbD j.val) t i.val =
        leadingRow (p := p) (fun j => b.getLsbD j.val) t i.val) : p+1 ≤ bits := by
  have injective (a b : BitVec (p+1)) (same : encode a = encode b) : a = b := by
    apply BitVec.eq_of_getLsbD_eq
    intro k bound
    let i : Fin (p+1) := ⟨k,bound⟩
    have readZero (row : Row p) : leadingRow row 0 i.val = row i := by
      apply Bool.eq_iff_iff.mpr
      rw [leadingRow_iff]
      constructor
      · intro all
        simpa only [residue_repr] using all (i.val : Int) (by omega) (by omega)
      · intro live z lo hi
        have same : z = (i.val : Int) := by omega
        rwa [same,residue_repr]
    have hits := keeps a b same 0 i
    rw [readZero,readZero] at hits
    exact hits
  exact bitVec_width_le_of_injective encode injective

/-- Bounded interaction degree cannot describe every periodic frontier
uniformly in both the period and the requested time. -/
theorem no_uniform_front_degree (degree : Nat) :
    ¬ ∀ p t x, SlotDegree (State := fun _ : Fin (p+1) => Bool) degree
      (fun row : Row p => leadingRow row t x) := by
  intro bounded
  exact (leadingRow_degree degree degree 0).2 degree (by omega) (bounded degree degree 0)

end CVLab.PeriodicColumns
