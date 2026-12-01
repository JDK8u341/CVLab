import CVLab.DelayedBlockTreePrograms

namespace CVLab.DelayedBlocks.Dense.Named.GraphEncoding

open IndependentEncoding.Path (bitOf symbolOf bit_symbol symbol_bit)
open TreeEncoding (weight weight_positive)

variable {n : Nat} {es : LifeIndependent.Edges n}

/-- Edge positions, including parallel edges, retain their own tickets. -/
structure State (full : Bool) (es : LifeIndependent.Edges n) where
  states : Fin n → Fin 2
  marks : Fin es.size → Nat
  allowed : ∀ i, marks i < weight full (states (es[i.val]).1) (states (es[i.val]).2)

theorem State.extensional (a b : State full es) (states : a.states = b.states)
    (marks : a.marks = b.marks) : a = b := by
  cases a
  cases b
  cases states
  cases marks
  rfl

def State.bits (a : State full es) : Fin n → Bool := fun i => bitOf (a.states i)

private theorem independent_exact (bits : Fin n → Bool) :
    IndependentEncoding.Independent es.toList bits ↔
      ∀ i : Fin es.size, (bits es[i.val].1 && bits es[i.val].2) = false := by
  constructor
  · intro h i
    exact h _ (Array.getElem_mem_toList i.isLt)
  · intro h e listed
    obtain ⟨i,bound,rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList.mp listed)
    exact h ⟨i,bound⟩

theorem State.independent (a : State full es) : IndependentEncoding.Independent es.toList a.bits :=
  (independent_exact a.bits).mpr fun i =>
    (weight_positive ..).mp (Nat.zero_lt_of_lt (a.allowed i))

private theorem localWeight (full parent child : Bool) :
    weight full (symbolOf parent) (symbolOf child) =
      if parent && child then 0 else if full && !parent && !child then 2 else 1 := by
  simp only [weight,bit_symbol]

private def ofBits (full : Bool) (bits : Fin n → Bool) (marks : Fin es.size → Nat)
    (valid : ∀ i, marks i < weight full (symbolOf (bits es[i.val].1)) (symbolOf (bits es[i.val].2))) :
    State full es :=
  ⟨fun i => symbolOf (bits i),marks,valid⟩

@[simp] private theorem ofBits_read (full : Bool) (bits : Fin n → Bool)
    (marks : Fin es.size → Nat) (valid) : (ofBits full bits marks valid).bits = bits := by
  funext i
  exact bit_symbol _

private theorem reconstruct (a b : State full es) (bits : a.bits = b.bits) (marks : a.marks = b.marks) : a = b := by
  apply State.extensional _ _ _ marks
  funext i
  have read := congrFun bits i
  change bitOf (a.states i) = bitOf (b.states i) at read
  simpa only [symbol_bit] using congrArg symbolOf read

abbrev HighProgram (es : LifeIndependent.Edges n) := Program (IndependentEncoding.embed es.toList) true

def highProgram (a : State false es) : HighProgram es :=
  IndependentEncoding.chosenProgram es.toList a.bits a.independent

def highState (p : HighProgram es) : State false es :=
  let bits := IndependentEncoding.selectedOf p
  let okay := (independent_exact bits).mp (IndependentEncoding.selectedOf_exact p)
  ofBits false bits (fun _ => 0) fun i =>
    (weight_positive ..).mpr (by simpa only [bit_symbol] using okay i)

theorem highState_program (a : State false es) : highState (highProgram a) = a := by
  apply reconstruct
  · rw [highState,ofBits_read,highProgram,IndependentEncoding.selected_chosen]
  · funext i
    change 0 = a.marks i
    have bound := a.allowed i
    unfold weight at bound
    simp only [Bool.false_and,Bool.false_eq_true,↓reduceIte] at bound
    split at bound <;> omega

theorem highProgram_state (p : HighProgram es) : highProgram (highState p) = p := by
  apply IndependentEncoding.selected_injective
  rw [highProgram,IndependentEncoding.selected_chosen,highState,ofBits_read]

def lifeBits (p : LifeIndependent.LifeProgram es) : Fin n → Bool :=
  fun i => IndependentEncoding.isSelected (p.values.get (LifeIndependent.vertex es.size i))

private theorem lifeBits_glyph (p : LifeIndependent.LifeProgram es) (i : Fin n) :
    p.values.get (LifeIndependent.vertex es.size i) = IndependentEncoding.glyphOf (lifeBits p i) := by
  rcases ((LifeIndependent.pins_exact _ _).mp p.pins).1 i with h|h <;> simp only [lifeBits,h] <;> rfl

private theorem lifeBits_valid (p : LifeIndependent.LifeProgram es) :
    IndependentEncoding.Independent es.toList (lifeBits p) :=
  (LifeIndependent.projected_exact _ _).mp ⟨p.values.get,p.pins,p.legal,lifeBits_glyph p⟩

private def freeMark (es : LifeIndependent.Edges n) (bits : Fin n → Bool)
    (values : LifeIndependent.Values es) (j : Fin es.size) : Nat :=
  if free : LifeIndependent.Free es bits j then
    if LifeIndependent.decodeFree es bits values ⟨j,free⟩ then 1 else 0
  else 0

def lifeProgram (a : State true es) : LifeIndependent.LifeProgram es :=
  LifeIndependent.program es a.bits (fun j => a.marks j.val == 1) a.independent

theorem lifeProgram_vertex (a : State true es) (i : Fin n) :
    (lifeProgram a).values.get (LifeIndependent.vertex es.size i) = IndependentEncoding.glyphOf (a.bits i) := by
  rw [lifeProgram,LifeIndependent.program_values,LifeIndependent.extend_vertex]

theorem lifeProgram_auxiliary (a : State true es) (i : Fin es.size) :
    (lifeProgram a).values.get (LifeIndependent.auxiliary n i) =
      LifeIndependent.auxiliaryGlyph (a.bits es[i.val].1) (a.bits es[i.val].2) (a.marks i == 1) := by
  rw [lifeProgram,LifeIndependent.program_values,
    LifeIndependent.extend_auxiliaryGlyph es a.bits (fun j => a.marks j == 1) i]

private theorem lifeProgram_bits (bits : Fin n → Bool) (side : LifeIndependent.FreeName es bits → Bool)
    (ok : IndependentEncoding.Independent es.toList bits) :
    lifeBits (LifeIndependent.program es bits side ok) = bits := by
  funext i
  unfold lifeBits
  rw [LifeIndependent.program_values,LifeIndependent.extend_vertex]
  cases bits i <;> rfl

def lifeState (p : LifeIndependent.LifeProgram es) : State true es :=
  let bits := lifeBits p
  let okay := (independent_exact bits).mp (lifeBits_valid p)
  ofBits true bits (fun i => freeMark es bits p.values.get i) fun i => by
    change freeMark _ bits _ _ < weight true (symbolOf (bits es[i.val].1)) (symbolOf (bits es[i.val].2))
    unfold freeMark
    split
    · rename_i free
      have ⟨a,b⟩ := free
      have two : weight true (symbolOf (bits es[i.val].1)) (symbolOf (bits es[i.val].2)) = 2 := by
        rw [localWeight,a,b]
        rfl
      rw [two]
      split <;> decide
    · exact (weight_positive ..).mpr (by simpa only [bit_symbol] using okay i)

private theorem lifeMarks_program (a : State true es) (i : Fin es.size) :
    (lifeState (lifeProgram a)).marks i = a.marks i := by
  change freeMark es (lifeBits (lifeProgram a)) (lifeProgram a).values.get i = _
  rw [lifeProgram,lifeProgram_bits,LifeIndependent.program_values]
  unfold freeMark
  have bound := a.allowed i
  have byBits (j : Fin n) : a.states j = symbolOf (a.bits j) := (symbol_bit _).symm
  rw [byBits es[i.val].1,byBits es[i.val].2,localWeight] at bound
  split
  · rename_i free
    rw [LifeIndependent.decodeFree_extend]
    have ⟨left,right⟩ := free
    simp only [left,right] at bound
    change a.marks i < 2 at bound
    simp only [beq_iff_eq]
    split <;> omega
  · rename_i forced
    cases x : a.bits es[i.val].1 <;> cases y : a.bits es[i.val].2 <;> simp [x,y] at bound
    · exact False.elim (forced ⟨x,y⟩)
    · omega
    · omega

theorem lifeState_program (a : State true es) : lifeState (lifeProgram a) = a := by
  apply reconstruct
  · rw [lifeState,ofBits_read,lifeProgram,lifeProgram_bits]
  · exact funext (lifeMarks_program a)

private theorem program_ext (p q : Program problem high) (values : p.values.get = q.values.get) : p = q := by
  rcases p with ⟨a,_,_⟩
  rcases q with ⟨b,_,_⟩
  have eq : a = b := by
    apply Vector.ext
    intro i inside
    exact congrFun values ⟨i,inside⟩
  cases eq
  rfl

theorem lifeProgram_state (p : LifeIndependent.LifeProgram es) : lifeProgram (lifeState p) = p := by
  apply program_ext
  rw [lifeProgram,LifeIndependent.program_values]
  have getBits : (lifeState p).bits = lifeBits p := ofBits_read ..
  have normalize (bits : Fin n → Bool) (h : (lifeState p).bits = bits) :
      LifeIndependent.extend es (lifeState p).bits (fun j => (lifeState p).marks j.val == 1) =
        LifeIndependent.extend es bits (fun j => (lifeState p).marks j.val == 1) := by
    cases h
    rfl
  rw [normalize _ getBits]
  have sides (j : LifeIndependent.FreeName es (lifeBits p)) :
      ((lifeState p).marks j.val == 1) = LifeIndependent.decodeFree es (lifeBits p) p.values.get j := by
    change (freeMark _ _ _ j.val == 1) = _
    simp only [freeMark,dif_pos j.property]
    cases LifeIndependent.decodeFree es (lifeBits p) p.values.get j <;> rfl
  rw [funext sides]
  exact LifeIndependent.extend_decodeFree _ _ _ p.pins p.legal (lifeBits_glyph p)

end CVLab.DelayedBlocks.Dense.Named.GraphEncoding
