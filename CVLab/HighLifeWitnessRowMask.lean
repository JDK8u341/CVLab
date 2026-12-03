import CVLab.HighLifeWitnessFibers

namespace CVLab.HighLifeRowBlocks.Clause

variable {k : Nat}

abbrev WitnessRowMask := List (Option Bool)

def WitnessRowMask.Fits (mask : WitnessRowMask) (values : List Bool) : Prop :=
  ∀ (i : Nat) (bit : Bool), mask[i]? = some (some bit) → values[i]? = some bit

@[simp] theorem WitnessRowMask.empty_fits (values : List Bool) : WitnessRowMask.Fits [] values := by
  simp [Fits]

private def keepBit (old : Bool) (bounds : Bool × Bool) : Option Bool :=
  if old == bounds.1 && old == bounds.2 then some old else none

/-- Retain exactly the old rows whose value agrees at both ends of the legal fiber. -/
@[nospecialize] def ProjectedWitness.keepRows (plan : ProjectedWitness k) (s : Summary k)
    (oldKey : List (Fin k)) (v : Fin k → Bool) (old : List Bool) : WitnessRowMask :=
  let (low, high) := s.keyBounds oldKey v
  old.zipWith keepBit ((plan.read (plan.input low)).zip (plan.read (plan.input high)))

private theorem keepBit_some (old lo hi bit : Bool) : keepBit old (lo,hi) = some bit ↔ old = bit ∧ lo = bit ∧ hi = bit := by
  simp only [keepBit, beq_iff_eq, Bool.and_eq_true_iff]
  split
  · rename_i agrees
    rw [← agrees.1, ← agrees.2]
    simp
  · rename_i differs
    constructor
    · intro impossible; contradiction
    · rintro ⟨rfl,rfl,rfl⟩; exact (differs ⟨rfl,rfl⟩).elim

private theorem ProjectedWitness.keepRows_at (plan : ProjectedWitness k) (s : Summary k)
    (oldKey : List (Fin k)) (v : Fin k → Bool) (old : List Bool) (i : Nat) (bit : Bool) :
    (plan.keepRows s oldKey v old)[i]? = some (some bit) ↔
      old[i]? = some bit ∧ (plan.read (plan.input (s.keyBounds oldKey v).1))[i]? = some bit ∧
        (plan.read (plan.input (s.keyBounds oldKey v).2))[i]? = some bit := by
  simp only [keepRows, List.getElem?_zipWith_eq_some, List.getElem?_zip_eq_some]
  constructor
  · rintro ⟨oldBit, ⟨lo,hi⟩, oldAt, ⟨atLo,atHi⟩, eq⟩
    obtain ⟨oldEq,loEq,hiEq⟩ := (keepBit_some oldBit lo hi bit).mp eq
    exact ⟨oldAt.trans (congrArg some oldEq), atLo.trans (congrArg some loEq), atHi.trans (congrArg some hiEq)⟩
  · rintro ⟨oldAt, atLo, atHi⟩
    exact ⟨bit,(bit,bit),oldAt,⟨atLo,atHi⟩,(keepBit_some bit bit bit bit).mpr ⟨rfl,rfl,rfl⟩⟩

/-- Position is part of the certificate, so repeated output names retain their positions. -/
theorem ProjectedWitness.keepRows_exact (plan : ProjectedWitness k) (s : Summary k) (closed : s.Closed)
    (oldKey : List (Fin k)) (v : Fin k → Bool) (legal : s.Accepts v) (old : List Bool) (i : Nat) (bit : Bool) :
    (plan.keepRows s oldKey v old)[i]? = some (some bit) ↔
      old[i]? = some bit ∧ ∀ w, s.Accepts w → oldKey.map w = oldKey.map v →
        (plan.read (plan.input w))[i]? = some bit := by
  rw [plan.keepRows_at]
  obtain ⟨low, high, bounded⟩ := s.keyBounds_exact closed oldKey v legal
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨atLow,atHigh⟩ w good same
    have bounds := bounded w good same
    simp only [ProjectedWitness.read, List.getElem?_map] at atLow atHigh ⊢
    cases rowAt : plan.rows[i]? with
    | none => simp [rowAt] at atLow
    | some row =>
      obtain ⟨fixed,slots⟩ := row
      simp [rowAt] at atLow atHigh ⊢
      apply Bool.eq_iff_iff.mpr
      exact ⟨fun on => atHigh.symm ▸ plan.row_monotone bounds.2 (fixed,slots) on,
        fun on => plan.row_monotone bounds.1 (fixed,slots) (atLow.symm ▸ on)⟩
  · intro exactOnFiber
    exact ⟨exactOnFiber _ low.1 low.2, exactOnFiber _ high.1 high.2⟩

theorem ProjectedWitness.keepRows_congr (plan : ProjectedWitness k) (s : Summary k) (closed : s.Closed)
    (oldKey : List (Fin k)) (v w : Fin k → Bool) (validV : s.Accepts v) (validW : s.Accepts w)
    (same : oldKey.map w = oldKey.map v) (old : List Bool) :
    plan.keepRows s oldKey v old = plan.keepRows s oldKey w old := by
  have size (u : Fin k → Bool) : (plan.keepRows s oldKey u old).length = min old.length plan.rows.length := by
    simp [keepRows, ProjectedWitness.read]
  apply List.ext_getElem
  · rw [size, size]
  · intro i hv hw
    have exactV := fun bit => plan.keepRows_exact s closed oldKey v validV old i bit
    have exactW := fun bit => plan.keepRows_exact s closed oldKey w validW old i bit
    simp only [List.getElem?_eq_getElem hv, List.getElem?_eq_getElem hw, Option.some.injEq] at exactV exactW
    have before : ∀ bit, (plan.keepRows s oldKey v old)[i] = some bit ↔ (plan.keepRows s oldKey w old)[i] = some bit := by
      intro bit
      rw [exactV, exactW]
      constructor
      · exact fun h => ⟨h.1, fun u good eq => h.2 u good (eq.trans same)⟩
      · exact fun h => ⟨h.1, fun u good eq => h.2 u good (eq.trans same.symm)⟩
    cases value : (plan.keepRows s oldKey v old)[i] with
    | some bit => exact ((before bit).mp value).symm
    | none =>
      cases other : (plan.keepRows s oldKey w old)[i] with
      | none => rfl
      | some bit => have impossible := (before bit).mpr other; rw [value] at impossible; contradiction

/-- A missing position is evaluated, and a retained position is copied without reading its row. -/
private def fillRows {p : Nat} (bits : Vector Bool p) : List (Bool × List (Fin p)) → WitnessRowMask → List Bool × Nat
  | [], _ => ([],0)
  | row :: tail, mask =>
    let rest := fillRows bits tail mask.tail
    match mask.head?.join with
    | some bit => (bit :: rest.1, rest.2)
    | none => ((row.1 || row.2.any bits.get) :: rest.1, rest.2+1)

def WitnessRowMask.missing : Nat → WitnessRowMask → Nat
  | 0, _ => 0
  | count+1, mask => missing count mask.tail + (if mask.head?.join.isSome then 0 else 1)

theorem WitnessRowMask.missing_le (mask : WitnessRowMask) (count : Nat) : mask.missing count ≤ count := by
  induction count generalizing mask with
  | zero => exact Nat.le_refl _
  | succ count ih =>
    have tail := ih mask.tail
    simp only [missing]
    split <;> omega

private theorem fits_tail (mask : WitnessRowMask) (bit : Bool) (tail : List Bool) (sound : mask.Fits (bit :: tail)) : WitnessRowMask.Fits mask.tail tail := by
  intro i value found
  apply sound (i+1) value
  cases mask with
  | nil => contradiction
  | cons _ _ => exact found

private theorem fillRows_exact {p : Nat} (bits : Vector Bool p) (rows : List (Bool × List (Fin p)))
    (mask : WitnessRowMask) (sound : mask.Fits (rows.map fun (fixed,slots) => fixed || slots.any bits.get)) :
    (fillRows bits rows mask).1 = rows.map fun (fixed,slots) => fixed || slots.any bits.get := by
  induction rows generalizing mask with
  | nil => rfl
  | cons row tail ih =>
    have tailExact := ih mask.tail (fits_tail mask _ _ sound)
    simp only [fillRows]
    split
    · rename_i bit eq
      have first : mask[0]? = some (some bit) := by
        cases mask <;> simp [Option.join] at eq ⊢ <;> exact eq
      have kept := sound 0 bit first
      rw [tailExact]
      simp only [List.map_cons, List.getElem?_cons_zero, Option.some.injEq] at kept
      simp [kept]
    · simp [tailExact, List.map_cons, Prod.eta]

private theorem fillRows_count {p : Nat} (bits : Vector Bool p) (rows : List (Bool × List (Fin p))) (mask : WitnessRowMask) :
    (fillRows bits rows mask).2 = mask.missing rows.length := by
  induction rows generalizing mask with
  | nil => rfl
  | cons row tail ih =>
    simp only [fillRows, List.length_cons, WitnessRowMask.missing]
    split <;> rename_i eq <;> rw [ih, eq] <;> simp

/-- One pass over the requested rows, using a tail-recursive output buffer. -/
private def fillRowsInto {p : Nat} (bits : Vector Bool p) :
    List (Bool × List (Fin p)) → WitnessRowMask → List Bool → Nat → List Bool × Nat
  | [], _, reversed, count => (reversed.reverse, count)
  | row :: tail, mask, reversed, count =>
    match mask.head?.join with
    | some bit => fillRowsInto bits tail mask.tail (bit :: reversed) count
    | none => fillRowsInto bits tail mask.tail ((row.1 || row.2.any bits.get) :: reversed) (count+1)

private theorem fillRowsInto_exact {p : Nat} (bits : Vector Bool p) (rows : List (Bool × List (Fin p)))
    (mask : WitnessRowMask) (reversed : List Bool) (count : Nat) :
    fillRowsInto bits rows mask reversed count = (reversed.reverse ++ (fillRows bits rows mask).1,
      count + (fillRows bits rows mask).2) := by
  induction rows generalizing mask reversed count with
  | nil => simp [fillRowsInto, fillRows]
  | cons row tail ih =>
    simp only [fillRowsInto, fillRows]
    split <;> rename_i mark <;> simp [mark, ih, List.reverse_cons, List.append_assoc, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]

def ProjectedWitness.readMasked (plan : ProjectedWitness k) (bits : Vector Bool plan.key.length) (mask : WitnessRowMask) :
    List Bool × Nat := fillRowsInto bits plan.rows mask [] 0

theorem ProjectedWitness.readMasked_exact (plan : ProjectedWitness k) (bits : Vector Bool plan.key.length) (mask : WitnessRowMask)
    (sound : mask.Fits (plan.read bits)) :
    (plan.readMasked bits mask).1 = plan.read bits ∧ (plan.readMasked bits mask).2 = mask.missing plan.rows.length := by
  simpa [readMasked, fillRowsInto_exact] using ⟨fillRows_exact bits plan.rows mask sound, fillRows_count bits plan.rows mask⟩

theorem WitnessRowMask.full_fits {old values : List Bool} (sound : WitnessRowMask.Fits (old.map some) values)
    (length : old.length = values.length) : old = values := by
  apply List.ext_getElem length
  intro i first second
  have marked : (old.map some)[i]? = some (some old[i]) := by simp [List.getElem?_eq_getElem first]
  simpa only [List.getElem?_eq_getElem second, Option.some.injEq] using (sound i old[i] marked).symm

theorem ProjectedWitness.keepRows_fits (plan : ProjectedWitness k) (s : Summary k) (closed : s.Closed)
    (oldKey : List (Fin k)) (v : Fin k → Bool) (legal : s.Accepts v) (old : List Bool) :
    (plan.keepRows s oldKey v old).Fits (plan.read (plan.input v)) := by
  intro i bit kept
  exact ((plan.keepRows_exact s closed oldKey v legal old i bit).mp kept).2 v legal rfl

theorem ProjectedWitness.keepRows_length (plan : ProjectedWitness k) (s : Summary k)
    (oldKey : List (Fin k)) (v : Fin k → Bool) (old : List Bool) :
    (plan.keepRows s oldKey v old).length = min old.length plan.rows.length := by
  simp [keepRows, ProjectedWitness.read]

end CVLab.HighLifeRowBlocks.Clause
