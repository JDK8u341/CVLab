import CVLab.DelayedBlockTreeShapes
import CVLab.DelayedBlockLifeIndependent

namespace CVLab.DelayedBlocks.Dense.Named.TreeEncoding

open NamedTreeCounts (Code)
open IndependentEncoding.Path (bitOf symbolOf bit_symbol)

abbrev HighProgram (f : Shape) := Program (IndependentEncoding.embed f.edges.toList) true
abbrev LifeProgram (f : Shape) := LifeIndependent.LifeProgram f.edges

private theorem symbol_weight (allLife a b : Bool) :
    weight allLife (symbolOf a) (symbolOf b) =
      if a && b then 0 else if allLife && !a && !b then 2 else 1 := by
  simp only [weight,bit_symbol]

private theorem mark_zero (a : State false f) : a.2.marks = fun _ => 0 := by
  funext j
  have bound := a.2.fits j
  unfold weight at bound
  simp only [Bool.false_and,Bool.false_eq_true,↓reduceIte] at bound
  split at bound <;> omega

def highProgram (a : State false f) : HighProgram f :=
  IndependentEncoding.chosenProgram f.edges.toList a.bits a.independent

def visibleState (f : Shape) (bits : Fin (f.size+1) → Bool)
    (valid : IndependentEncoding.Independent f.edges.toList bits) : State false f :=
  fromBits false f bits (fun _ => 0) fun j =>
    (weight_positive ..).mpr (by simpa only [bit_symbol] using independent_edge f bits valid j)

def highState (p : HighProgram f) : State false f :=
  visibleState f (IndependentEncoding.selectedOf p) (IndependentEncoding.selectedOf_exact p)

theorem highState_program (a : State false f) : highState (highProgram a) = a := by
  unfold highState highProgram
  have read := IndependentEncoding.selected_chosen f.edges.toList a.bits a.independent
  simp only [read,visibleState]
  exact reconstruct a _ _ (mark_zero a).symm

theorem highProgram_state (p : HighProgram f) : highProgram (highState p) = p := by
  apply IndependentEncoding.selected_injective
  rw [highProgram,IndependentEncoding.selected_chosen]
  simp [highState,visibleState]

def highCode (f : Shape) (cache : f.Cache false := f.prepare false) :
    Code (HighProgram f) (f.tree false).card :=
  (f.code false cache).transport highProgram highState highState_program highProgram_state

def Shape.edgeIndex (f : Shape) (j : Fin f.size) : Fin f.edges.size := Fin.cast f.edges_size.symm j

def Shape.indexOfEdge (f : Shape) (j : Fin f.edges.size) : Fin f.size := Fin.cast f.edges_size j

@[simp] theorem Shape.indexOfEdge_edgeIndex (f : Shape) (j : Fin f.size) :
    f.indexOfEdge (f.edgeIndex j) = j := Fin.ext rfl

@[simp] theorem Shape.edgeIndex_indexOfEdge (f : Shape) (j : Fin f.edges.size) :
    f.edgeIndex (f.indexOfEdge j) = j := Fin.ext rfl

theorem free_at (f : Shape) (bits : Fin (f.size+1) → Bool) (j : Fin f.size) :
    LifeIndependent.Free f.edges bits (f.edgeIndex j) ↔
      bits (f.edgeSource j) = false ∧ bits j.succ = false := by
  unfold LifeIndependent.Free
  rw [show (f.edges[(f.edgeIndex j).val]) = (f.edgeSource j,j.succ) from f.edge_read j]

private theorem free_weight (a : State true f) (j : Fin f.size) :
    LifeIndependent.Free f.edges a.bits (f.edgeIndex j) ↔
      weight true (parentRead f a.1 a.2.values j) (a.2.values j) = 2 := by
  rw [free_at,bits_read_parent,bits_read_child]
  unfold weight
  cases bitOf (parentRead f a.1 a.2.values j) <;> cases bitOf (a.2.values j) <;> decide

def lifePayload (a : State true f) (j : LifeIndependent.FreeName f.edges a.bits) : Bool :=
  a.2.marks (f.indexOfEdge j.val) == 1

def lifeProgram (a : State true f) : LifeProgram f :=
  LifeIndependent.program f.edges a.bits (lifePayload a) a.independent

def lifeBits (p : LifeProgram f) (i : Fin (f.size+1)) : Bool :=
  IndependentEncoding.isSelected (p.values.get (LifeIndependent.vertex f.edges.size i))

private theorem life_glyph (p : LifeProgram f) (i : Fin (f.size+1)) :
    IndependentEncoding.glyphOf (lifeBits p i) = p.values.get (LifeIndependent.vertex f.edges.size i) := by
  rcases ((LifeIndependent.pins_exact _ _).mp p.pins).1 i with h|h <;> simp only [lifeBits,h] <;> rfl

theorem lifeBits_valid (p : LifeProgram f) :
    IndependentEncoding.Independent f.edges.toList (lifeBits p) :=
  (LifeIndependent.projected_exact _ _).mp ⟨p.values.get,p.pins,p.legal,fun i => (life_glyph p i).symm⟩

@[simp] theorem lifeBits_program (a : State true f) : lifeBits (lifeProgram a) = a.bits := by
  funext i
  unfold lifeBits lifeProgram
  rw [LifeIndependent.program_values,LifeIndependent.extend_vertex]
  cases a.bits i <;> rfl

private def readMark (es : LifeIndependent.Edges n) (bits : Fin n → Bool)
    (values : LifeIndependent.Values es) (j : Fin es.size) : Nat :=
  if free : LifeIndependent.Free es bits j then
    if LifeIndependent.decodeFree es bits values ⟨j,free⟩ then 1 else 0
  else 0

private def lifeMarks (p : LifeProgram f) : Vector Nat f.size :=
  let es := f.edges
  Vector.ofFn fun j : Fin f.size => readMark es (lifeBits p) p.values.get (f.edgeIndex j)

@[simp] private theorem lifeMarks_at (p : LifeProgram f) (j : Fin f.size) :
    (lifeMarks p).get j = readMark f.edges (lifeBits p) p.values.get (f.edgeIndex j) := Vector.getElem_ofFn j.isLt

def lifeState (p : LifeProgram f) : State true f :=
  fromBits true f (lifeBits p) (lifeMarks p).get (by
    intro j
    rw [lifeMarks_at]
    unfold readMark
    split
    · rename_i free
      have ⟨left,right⟩ := (free_at f _ j).mp free
      rw [symbol_weight,left,right]
      split <;> decide
    · exact (weight_positive ..).mpr (by simpa only [bit_symbol] using independent_edge f _ (lifeBits_valid p) j))

private theorem lifeMarks_program (a : State true f) : (lifeMarks (lifeProgram a)).get = a.2.marks := by
  funext j
  have sameBits := lifeBits_program a
  have normalize (bits : Fin (f.size+1) → Bool) (same : lifeBits (lifeProgram a) = bits) :
      (lifeMarks (lifeProgram a)).get j =
        if free : LifeIndependent.Free f.edges bits (f.edgeIndex j) then
          if LifeIndependent.decodeFree _ _ (lifeProgram a).values.get ⟨f.edgeIndex j,free⟩
            then 1 else 0
        else 0 := by cases same; rw [lifeMarks_at]; rfl
  rw [normalize _ sameBits]
  split
  · rename_i free
    unfold lifeProgram
    rw [LifeIndependent.program_values,LifeIndependent.decodeFree_extend]
    have bound := a.2.fits j
    rw [(free_weight a j).mp free] at bound
    simp only [lifePayload,Shape.indexOfEdge_edgeIndex,beq_iff_eq]
    split <;> omega
  · rename_i forced
    have bound := a.2.fits j
    have le := weight_le true (parentRead f a.1 a.2.values j) (a.2.values j)
    have notTwo : weight true (parentRead f a.1 a.2.values j) (a.2.values j) ≠ 2 :=
      fun two => forced ((free_weight a j).mpr two)
    omega

theorem lifeState_program (a : State true f) : lifeState (lifeProgram a) = a := by
  unfold lifeState
  simp only [lifeBits_program]
  exact reconstruct a _ _ (lifeMarks_program a)

private theorem payload_state (p : LifeProgram f) :
    ∀ (j : LifeIndependent.FreeName f.edges (lifeBits p)),
      ((lifeState p).2.marks (f.indexOfEdge j.val) ==
        1) = LifeIndependent.decodeFree f.edges (lifeBits p) p.values.get j := by
  intro j
  simp only [lifeState,fromBits,lifeMarks_at,readMark,Shape.edgeIndex_indexOfEdge,dif_pos j.property]
  cases LifeIndependent.decodeFree f.edges (lifeBits p) p.values.get j <;> decide

private theorem same_life_program (p q : LifeProgram f) (same : p.values.get = q.values.get) : p = q := by
  rcases p with ⟨a,_,_⟩
  rcases q with ⟨b,_,_⟩
  have eq : a = b := by apply Vector.ext; intro i bound; exact congrFun same ⟨i,bound⟩
  cases eq
  rfl

theorem lifeProgram_state (p : LifeProgram f) : lifeProgram (lifeState p) = p := by
  apply same_life_program
  rw [lifeProgram,LifeIndependent.program_values]
  have bits : (lifeState p).bits = lifeBits p := fromBits_read ..
  have normalize (b : Fin (f.size+1) → Bool) (same : (lifeState p).bits = b) :
      LifeIndependent.extend f.edges (lifeState p).bits (lifePayload (lifeState p)) =
        LifeIndependent.extend f.edges b (fun j => (lifeState p).2.marks (f.indexOfEdge j.val) == 1) := by
    cases same
    rfl
  rw [normalize _ bits,funext (payload_state p)]
  exact LifeIndependent.extend_decodeFree _ _ _ p.pins p.legal (fun i => (life_glyph p i).symm)

def lifeCode (f : Shape) (cache : f.Cache true := f.prepare true) :
    Code (LifeProgram f) (f.tree true).card :=
  (f.code true cache).transport lifeProgram lifeState lifeState_program lifeProgram_state


/-- Fix the free auxiliary glyphs to the same convention as the Life
    admission function. The independent sets then count these programs. -/
def CanonicalProgram (f : Shape) :=
  {p : LifeProgram f // ∀ j, LifeIndependent.decodeFree f.edges (lifeBits p) p.values.get j = true}

private theorem lifeProgram_bits (f : Shape) (a : Fin (f.size+1) → Bool)
    (payload : LifeIndependent.FreeName f.edges a → Bool)
    (ok : IndependentEncoding.Independent f.edges.toList a) :
    lifeBits (LifeIndependent.program f.edges a payload ok) = a := by
  funext i
  unfold lifeBits
  rw [LifeIndependent.program_values,LifeIndependent.extend_vertex]
  cases a i <;> rfl

def canonicalProgram (p : HighProgram f) : CanonicalProgram f :=
  let a := IndependentEncoding.selectedOf p
  let ok := IndependentEncoding.selectedOf_exact p
  let q := LifeIndependent.program f.edges a (fun _ => true) ok
  have read : lifeBits q = a := lifeProgram_bits f a _ ok
  ⟨q,by rw [read]; rw [LifeIndependent.program_values,LifeIndependent.decodeFree_extend]; intro; rfl⟩

theorem canonical_bits (p : HighProgram f) :
    lifeBits (canonicalProgram p).val = IndependentEncoding.selectedOf p :=
  lifeProgram_bits f (IndependentEncoding.selectedOf p) (fun _ => true)
    (IndependentEncoding.selectedOf_exact p)

private def canonicalHigh (q : CanonicalProgram f) : HighProgram f :=
  IndependentEncoding.chosenProgram f.edges.toList (lifeBits q.val) (lifeBits_valid q.val)

private theorem canonicalHigh_program (p : HighProgram f) : canonicalHigh (canonicalProgram p) = p := by
  apply IndependentEncoding.selected_injective
  rw [canonicalHigh,IndependentEncoding.selected_chosen,canonical_bits]

private theorem canonicalProgram_high (p : CanonicalProgram f) : canonicalProgram (canonicalHigh p) = p := by
  apply Subtype.ext
  apply same_life_program
  change (LifeIndependent.program f.edges (IndependentEncoding.selectedOf (canonicalHigh p)) (fun _ => true)
      (IndependentEncoding.selectedOf_exact (canonicalHigh p))).values.get = p.val.values.get
  rw [LifeIndependent.program_values,canonicalHigh,IndependentEncoding.selected_chosen]
  have payload : (fun _ : LifeIndependent.FreeName f.edges (lifeBits p.val) => true) =
      LifeIndependent.decodeFree f.edges (lifeBits p.val) p.val.values.get := funext (fun j => (p.property j).symm)
  rw [payload]
  exact LifeIndependent.extend_decodeFree _ _ _ p.val.pins p.val.legal (fun i => (life_glyph p.val i).symm)

def canonicalCode (f : Shape) (cache : f.Cache false := f.prepare false) :
    Code (CanonicalProgram f) (f.tree false).card :=
  (highCode f cache).transport canonicalProgram canonicalHigh canonicalHigh_program canonicalProgram_high

theorem high_root_read (f : Shape) (cache : f.Cache false) (i : Fin (f.tree false).card) :
    rootBit cache i = evolve (rule true) 2 ((highCode f cache).unrank i).decode
      (outputSite true (IndependentEncoding.address f.edges.toList 0)) := by
  rw [IndependentEncoding.program_read,rootBit_exact]
  simp only [highCode,Code.transport,highProgram,IndependentEncoding.selected_chosen,State.bits,Fin.cases_zero]

theorem life_root_read (f : Shape) (cache : f.Cache true) (i : Fin (f.tree true).card) :
    rootBit cache i = evolve (rule false) 2 ((lifeCode f cache).unrank i).decode
      (outputSite false (LifeIndependent.address f.edges 0)) := by
  rw [LifeIndependent.read_vertex,rootBit_exact]
  change _ = lifeBits (lifeProgram ((f.code true cache).unrank i)) 0
  simp only [lifeBits_program,State.bits,Fin.cases_zero]

theorem canonical_root_read (f : Shape) (cache : f.Cache false) (i : Fin (f.tree false).card) :
    rootBit cache i = evolve (rule false) 2 ((canonicalCode f cache).unrank i).val.decode
      (outputSite false (LifeIndependent.address f.edges 0)) := by
  rw [LifeIndependent.read_vertex,rootBit_exact]
  change _ = lifeBits (canonicalProgram ((highCode f cache).unrank i)).val 0
  simp only [canonical_bits,highCode,Code.transport,highProgram,IndependentEncoding.selected_chosen,State.bits,
    Fin.cases_zero]

private theorem image_capacity (code : Code α n) (image : α → β) (default : β)
    (distinct : ∀ a b, image a = image b → a = b) (labels : Nat) :
    (∃ (encode : α → Fin labels) (decode : Fin labels → β), ∀ a, decode (encode a) = image a) ↔
      n ≤ labels := by
  constructor
  · rintro ⟨encode,decode,faithful⟩
    let entry := fun key => encode (code.unrank key)
    have injective : ∀ a b, entry a = entry b → a = b := by
      intro a b equal
      have observed := congrArg decode equal
      change decode (encode (code.unrank a)) = decode (encode (code.unrank b)) at observed
      rw [faithful,faithful] at observed
      have same := congrArg code.rank (distinct _ _ observed)
      simpa only [code.right_inv] using same
    let occurrences := (List.finRange n).map entry
    have once : occurrences.Nodup := List.pairwise_map.mpr
      ((finRange_distinct _).imp (fun different same => different (injective _ _ same)))
    simpa only [occurrences,List.length_map,List.length_finRange] using
      nodup_length_of_subset occurrences (List.finRange labels) once (fun key _ => mem_finRange key)
  · intro room
    let encode := fun p => Fin.castLE room (code.rank p)
    let decode := fun i : Fin labels => if inside : i.val < n then image (code.unrank ⟨i.val,inside⟩) else default
    refine ⟨encode,decode,fun p => ?_⟩
    have fits : (encode p).val < n := (code.rank p).isLt
    change (if inside : (encode p).val < n then image (code.unrank ⟨(encode p).val,inside⟩) else default) = _
    rw [dif_pos fits]
    change image (code.unrank (code.rank p)) = _
    rw [code.left_inv]

theorem high_capacity (f : Shape) (labels : Nat) :
    (∃ (encode : HighProgram f → Fin labels) (decode : Fin labels → Config),
      ∀ p, decode (encode p) = p.decode) ↔ (f.tree false).card ≤ labels :=
  image_capacity (highCode f) Program.decode emptyConfig IndependentEncoding.program_decode_injective labels

theorem life_capacity (f : Shape) (labels : Nat) :
    (∃ (encode : LifeProgram f → Fin labels) (decode : Fin labels → Config),
      ∀ p, decode (encode p) = p.decode) ↔ (f.tree true).card ≤ labels :=
  image_capacity (lifeCode f) Program.decode emptyConfig (LifeIndependent.decode_injective _) labels

theorem canonical_capacity (f : Shape) (labels : Nat) :
    (∃ (encode : CanonicalProgram f → Fin labels) (decode : Fin labels → Config),
      ∀ p, decode (encode p) = p.val.decode) ↔ (f.tree false).card ≤ labels :=
  image_capacity (canonicalCode f) (fun p => p.val.decode) emptyConfig
    (fun _ _ h => Subtype.ext (LifeIndependent.decode_injective _ _ _ h)) labels

end CVLab.DelayedBlocks.Dense.Named.TreeEncoding
