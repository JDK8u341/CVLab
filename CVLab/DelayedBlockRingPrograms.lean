import CVLab.NamedRingCounts
import CVLab.DelayedBlockTreePrograms

namespace CVLab.DelayedBlocks.Dense.Named.RingEncoding

open IndependentEncoding.Path (bitOf symbolOf bit_symbol symbol_bit)
open TreeEncoding (weight weight_positive image_capacity)
open NamedBoundaryChain (Table)
open NamedBoundaryChain.Ring (next)
open NamedTreeCounts (Counted)

/-- Each ring edge has an independent identity, including the closing edge. -/
def edges (n : Nat) : LifeIndependent.Edges (n+1) :=
  Array.ofFn fun i : Fin (n+1) => (i,next i)

theorem edges_size (n : Nat) : (edges n).size = n+1 := Array.size_ofFn

def edgeIndex (n : Nat) (i : Fin (n+1)) : Fin (edges n).size :=
  Fin.cast (edges_size n).symm i

theorem edge_read (n : Nat) (i : Fin (n+1)) :
    (edges n)[(edgeIndex n i).val] = (i,next i) :=
  Array.getElem_ofFn _

private theorem independent_exact (n : Nat) (bits : Fin (n+1) → Bool) :
    IndependentEncoding.Independent (edges n).toList bits ↔
      ∀ i, (bits i && bits (next i)) = false := by
  constructor
  · intro valid i
    have h := valid _ (Array.getElem_mem_toList (edgeIndex n i).isLt)
    rw [edge_read] at h
    exact h
  · intro each e listed
    obtain ⟨j,h,read⟩ := Array.mem_iff_getElem.mp (Array.mem_toList.mp listed)
    let i : Fin (n+1) := Fin.cast (edges_size n) ⟨j,h⟩
    have same : (edges n)[j] = (i,next i) := edge_read n i
    rw [← read,same]
    exact each i

abbrev State (full : Bool) (n : Nat) :=
  NamedBoundaryChain.Ring.Assignment (fun _ : Fin (n+1) => weight full)

def State.bits (a : State full n) : Fin (n+1) → Bool :=
  fun i => bitOf (a.states i)

theorem State.independent (a : State full n) : IndependentEncoding.Independent (edges n).toList a.bits :=
  (independent_exact n a.bits).mpr fun i =>
    (weight_positive full (a.states i) (a.states (next i))).mp (Nat.zero_lt_of_lt (a.allowed i))

private theorem localWeight (full parent child : Bool) :
    weight full (symbolOf parent) (symbolOf child) =
      if parent && child then 0 else if full && !parent && !child then 2 else 1 := by
  simp only [weight,bit_symbol]

private def ofBits (full : Bool) (bits : Fin (n+1) → Bool) (marks : Fin (n+1) → Nat)
    (valid : ∀ i, marks i < weight full (symbolOf (bits i)) (symbolOf (bits (next i)))) : State full n :=
  ⟨fun i => symbolOf (bits i),marks,valid⟩

@[simp] private theorem ofBits_read (full : Bool) (bits : Fin (n+1) → Bool)
    (marks : Fin (n+1) → Nat) (valid) : (ofBits full bits marks valid).bits = bits := by
  funext i
  exact bit_symbol _

private theorem reconstruct (a : State full n) (b : State full n)
    (bits : a.bits = b.bits) (marks : a.marks = b.marks) : a = b := by
  apply NamedBoundaryChain.Ring.Assignment.extensional _ _ _ marks
  funext i
  have read := congrFun bits i
  change bitOf (a.states i) = bitOf (b.states i) at read
  simpa only [symbol_bit] using congrArg symbolOf read

abbrev HighProgram (n : Nat) := Program (IndependentEncoding.embed (edges n).toList) true
abbrev LifeProgram (n : Nat) := LifeIndependent.LifeProgram (edges n)

def highProgram (a : State false n) : HighProgram n :=
  IndependentEncoding.chosenProgram (edges n).toList a.bits a.independent

def highState (p : HighProgram n) : State false n :=
  let bits := IndependentEncoding.selectedOf p
  let okay := (independent_exact n bits).mp (IndependentEncoding.selectedOf_exact p)
  ofBits false bits (fun _ => 0) fun i => (weight_positive ..).mpr (by simpa only [bit_symbol] using okay i)

theorem highState_program (a : State false n) : highState (highProgram a) = a := by
  apply reconstruct
  · rw [highState,ofBits_read,highProgram,IndependentEncoding.selected_chosen]
  · funext i
    change 0 = a.marks i
    have bound := a.allowed i
    change a.marks i < weight false (a.states i) (a.states (next i)) at bound
    unfold weight at bound
    simp only [Bool.false_and,Bool.false_eq_true,↓reduceIte] at bound
    split at bound <;> omega

theorem highProgram_state (p : HighProgram n) : highProgram (highState p) = p := by
  apply IndependentEncoding.selected_injective
  rw [highProgram,IndependentEncoding.selected_chosen,highState,ofBits_read]

private def stateCatalog (full : Bool) (n : Nat) : Counted (State full n) :=
  NamedBoundaryChain.Ring.catalog (fun _ : Fin (n+1) => weight full)

def highCatalog (n : Nat) : Counted (HighProgram n) :=
  (stateCatalog false n).transport highProgram highState highState_program highProgram_state

def lifeBits (p : LifeProgram n) : Fin (n+1) → Bool :=
  fun i => IndependentEncoding.isSelected (p.values.get (LifeIndependent.vertex (edges n).size i))

private theorem lifeBits_glyph (p : LifeProgram n) (i : Fin (n+1)) :
    p.values.get (LifeIndependent.vertex (edges n).size i) = IndependentEncoding.glyphOf (lifeBits p i) := by
  rcases ((LifeIndependent.pins_exact _ _).mp p.pins).1 i with h|h <;> simp only [lifeBits,h] <;> rfl

private theorem lifeBits_valid (p : LifeProgram n) :
    IndependentEncoding.Independent (edges n).toList (lifeBits p) :=
  (LifeIndependent.projected_exact _ _).mp ⟨p.values.get,p.pins,p.legal,lifeBits_glyph p⟩

private theorem free_exact (bits : Fin (n+1) → Bool) (i : Fin (n+1)) :
    LifeIndependent.Free (edges n) bits (edgeIndex n i) ↔ bits i = false ∧ bits (next i) = false := by
  unfold LifeIndependent.Free
  rw [edge_read]

private def freeMark (es : LifeIndependent.Edges m) (bits : Fin m → Bool)
    (values : LifeIndependent.Values es) (j : Fin es.size) : Nat :=
  if free : LifeIndependent.Free es bits j then
    if LifeIndependent.decodeFree es bits values ⟨j,free⟩ then 1 else 0
  else 0

private def payload (a : State true n) (j : LifeIndependent.FreeName (edges n) a.bits) : Bool :=
  a.marks (Fin.cast (edges_size n) j.val) == 1

def lifeProgram (a : State true n) : LifeProgram n :=
  LifeIndependent.program (edges n) a.bits (payload a) a.independent

private theorem lifeProgram_bits (bits : Fin (n+1) → Bool)
    (side : LifeIndependent.FreeName (edges n) bits → Bool)
    (ok : IndependentEncoding.Independent (edges n).toList bits) :
    lifeBits (LifeIndependent.program (edges n) bits side ok) = bits := by
  funext i
  unfold lifeBits
  rw [LifeIndependent.program_values,LifeIndependent.extend_vertex]
  cases bits i <;> rfl

def lifeState (p : LifeProgram n) : State true n :=
  let bits := lifeBits p
  let okay := (independent_exact n bits).mp (lifeBits_valid p)
  ofBits true bits (fun i => freeMark (edges n) bits p.values.get (edgeIndex n i)) fun i => by
    change freeMark _ bits _ _ < weight true (symbolOf (bits i)) (symbolOf (bits (next i)))
    unfold freeMark
    split
    · rename_i free
      have ⟨a,b⟩ := (free_exact bits i).mp free
      rw [localWeight,a,b]
      split <;> decide
    · exact (weight_positive ..).mpr (by simpa only [bit_symbol] using okay i)

private theorem lifeMarks_program (a : State true n) (i : Fin (n+1)) :
    (lifeState (lifeProgram a)).marks i = a.marks i := by
  let es := edges n
  change freeMark es (lifeBits (lifeProgram a)) (lifeProgram a).values.get (edgeIndex n i) = _
  rw [lifeProgram,lifeProgram_bits,LifeIndependent.program_values]
  unfold freeMark
  have bound := a.allowed i
  change a.marks i < weight true (a.states i) (a.states (next i)) at bound
  have byBits (j : Fin (n+1)) : a.states j = symbolOf (a.bits j) := (symbol_bit _).symm
  rw [byBits i,byBits (next i),localWeight] at bound
  split
  · rename_i free
    rw [LifeIndependent.decodeFree_extend]
    have ⟨left,right⟩ := (free_exact a.bits i).mp free
    simp only [left,right] at bound
    change a.marks i < 2 at bound
    simp only [payload,show Fin.cast (edges_size n) (edgeIndex n i) = i from Fin.ext rfl,beq_iff_eq]
    split <;> omega
  · rename_i forced
    cases x : a.bits i <;> cases y : a.bits (next i) <;> simp [x,y] at bound
    · exact False.elim (forced ((free_exact a.bits i).mpr ⟨x,y⟩))
    · omega
    · omega

theorem lifeState_program (a : State true n) : lifeState (lifeProgram a) = a := by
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

theorem lifeProgram_state (p : LifeProgram n) : lifeProgram (lifeState p) = p := by
  apply program_ext
  rw [lifeProgram,LifeIndependent.program_values]
  have getBits : (lifeState p).bits = lifeBits p := ofBits_read ..
  have normalize (bits : Fin (n+1) → Bool) (h : (lifeState p).bits = bits) :
      LifeIndependent.extend (edges n) (lifeState p).bits (payload (lifeState p)) =
        LifeIndependent.extend (edges n) bits
          (fun j => (lifeState p).marks (Fin.cast (edges_size n) j.val) == 1) := by
    cases h
    rfl
  rw [normalize _ getBits]
  have sides (j : LifeIndependent.FreeName (edges n) (lifeBits p)) :
      ((lifeState p).marks (Fin.cast (edges_size n) j.val) == 1) =
        LifeIndependent.decodeFree (edges n) (lifeBits p) p.values.get j := by
    change (freeMark _ _ _ (edgeIndex n (Fin.cast (edges_size n) j.val)) == 1) = _
    rw [show edgeIndex n (Fin.cast (edges_size n) j.val) = j.val from Fin.ext rfl]
    simp only [freeMark,dif_pos j.property]
    cases LifeIndependent.decodeFree (edges n) (lifeBits p) p.values.get j <;> rfl
  rw [funext sides]
  exact LifeIndependent.extend_decodeFree _ _ _ p.pins p.legal (lifeBits_glyph p)

def lifeCatalog (n : Nat) : Counted (LifeProgram n) :=
  (stateCatalog true n).transport lifeProgram lifeState lifeState_program lifeProgram_state

/-- The physical ring count does not need to construct any layout, filter table or witness. -/
def count (full : Bool) (n : Nat) : Nat :=
  ((Table.tabulate (weight full)).fastPow (n+1)).trace

theorem highCatalog_count (n : Nat) : (highCatalog n).count = count false n :=
  NamedBoundaryChain.Ring.catalog_homogeneous_count (weight false) n

theorem lifeCatalog_count (n : Nat) : (lifeCatalog n).count = count true n :=
  NamedBoundaryChain.Ring.catalog_homogeneous_count (weight true) n

theorem high_capacity (n labels : Nat) :
    (∃ (encode : HighProgram n → Fin labels) (decode : Fin labels → Config),
      ∀ p, decode (encode p) = p.decode) ↔ count false n ≤ labels := by
  rw [← highCatalog_count]
  exact image_capacity (highCatalog n).code Program.decode emptyConfig
    (fun a b => IndependentEncoding.program_decode_injective a b) labels

theorem life_capacity (n labels : Nat) :
    (∃ (encode : LifeProgram n → Fin labels) (decode : Fin labels → Config),
      ∀ p, decode (encode p) = p.decode) ↔ count true n ≤ labels := by
  rw [← lifeCatalog_count]
  exact image_capacity (lifeCatalog n).code Program.decode emptyConfig
    (fun a b => LifeIndependent.decode_injective (edges n) a b) labels

end CVLab.DelayedBlocks.Dense.Named.RingEncoding
