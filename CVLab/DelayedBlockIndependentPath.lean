import CVLab.DelayedBlockIndependentGraphs
import CVLab.LocalDfaCountCache

namespace CVLab.DelayedBlocks.Dense.Named.IndependentEncoding.Path

open LocalDfaCode

def edges (n : Nat) : List (Fin n × Fin n) :=
  (List.finRange n).filterMap fun i => if h : i.val+1 < n then some (i,⟨i.val+1,h⟩) else none

def Adjacent (bits : Fin n → Bool) : Prop :=
  ∀ (i : Fin n) (h : i.val+1 < n), (bits i && bits ⟨i.val+1,h⟩) = false

theorem independent_iff (bits : Fin n → Bool) : Independent (edges n) bits ↔ Adjacent bits := by
  constructor
  · intro ok i h
    exact ok (i,⟨i.val+1,h⟩) (List.mem_filterMap.mpr ⟨i,mem_finRange i,by simp [h]⟩)
  · intro ok e present
    obtain ⟨i,_,returned⟩ := List.mem_filterMap.mp present
    by_cases fits : i.val+1 < n
    · rw [dif_pos fits,Option.some.injEq] at returned
      rw [← returned]
      exact ok i fits
    · simp [fits] at returned

/-- The previous bit governs whether the first bit may be live. -/
def AllowedFrom : Bool → List Bool → Prop
  | _, [] => True
  | p, b::tail => (p && b) = false ∧ AllowedFrom b tail

private def HeadOK (p : Bool) (bits : Fin n → Bool) : Prop :=
  ∀ h : 0 < n, (p && bits ⟨0,h⟩) = false

private theorem ofFn_allowed (n : Nat) (p : Bool) (bits : Fin n → Bool) :
    AllowedFrom p (List.ofFn bits) ↔ HeadOK p bits ∧ Adjacent bits := by
  induction n generalizing p with
  | zero =>
    constructor
    · intro _
      exact ⟨fun h => (Nat.lt_irrefl _ h).elim,fun i => i.elim0⟩
    · intro _
      simp [AllowedFrom]
  | succ n prior =>
    rw [List.ofFn_succ,AllowedFrom,prior]
    constructor
    · rintro ⟨head,tailHead,rest⟩
      refine ⟨fun _ => head,?_⟩
      intro i fits
      cases i using Fin.cases with
      | zero =>
        have nonempty : 0 < n := by dsimp at fits; omega
        exact tailHead nonempty
      | succ j =>
        have shorter : j.val+1 < n := by change j.val+1+1 < n+1 at fits; omega
        exact rest j shorter
    · rintro ⟨head,rest⟩
      refine ⟨head (by omega),?_,?_⟩
      · intro nonempty
        exact rest 0 (by change (0 : Nat)+1 < n+1; omega)
      · intro j shorter
        exact rest j.succ (by change j.val+1+1 < n+1; omega)

def bitOf (symbol : Fin 2) : Bool := symbol.val == 1

def symbolOf (bit : Bool) : Fin 2 := if bit then 1 else 0

@[simp] theorem bit_symbol (bit : Bool) : bitOf (symbolOf bit) = bit := by cases bit <;> rfl

theorem symbol_bit (symbol : Fin 2) : symbolOf (bitOf symbol) = symbol :=
  (by decide : ∀ s : Fin 2, symbolOf (bitOf s) = s) symbol

def clear : Fin 3 := 0
def occupied : Fin 3 := 1
def rejected : Fin 3 := 2

def machine : Machine 3 2 where
  next := fun state bit =>
    if state = rejected ∨ (state = occupied ∧ bitOf bit = true) then rejected
    else if bitOf bit then occupied else clear
  final := fun state => state != rejected

private theorem map_word (f : α → β) (n : Nat) (word : Fin n → α) :
    (List.ofFn word).map f = List.ofFn (fun i => f (word i)) := by
  induction n with
  | zero => rfl
  | succ n prior => simp [List.ofFn_succ,prior]

private theorem scan_exact (letters : List (Fin 2)) (entry : Fin 3) :
    machine.final (machine.scan entry letters) = true ↔
      entry ≠ rejected ∧ AllowedFrom (entry == occupied) (letters.map bitOf) := by
  induction letters generalizing entry with
  | nil => simp [Machine.scan,machine,AllowedFrom]
  | cons bit rest prior =>
    change machine.final (machine.scan (machine.next entry bit) rest) = true ↔ _
    rw [prior]
    have entries : entry = clear ∨ entry = occupied ∨ entry = rejected :=
      (by decide : ∀ i : Fin 3, i = clear ∨ i = occupied ∨ i = rejected) entry
    have symbols : bit = 0 ∨ bit = 1 := (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) bit
    rcases entries with rfl|rfl|rfl <;> rcases symbols with rfl|rfl <;>
      simp [machine,clear,occupied,rejected,AllowedFrom,bitOf,Fin.ext_iff]

theorem accepts_exact (n : Nat) (word : Word 2 n) :
    machine.accepts n clear word = true ↔ Independent (edges n) (fun i => bitOf (word i)) := by
  rw [Machine.accepts_ofFn,scan_exact]
  have openState : clear ≠ rejected := by decide
  have start : (clear == occupied) = false := by decide
  rw [start]
  rw [map_word,ofFn_allowed]
  have header : HeadOK false (fun i => bitOf (word i)) := fun _ => rfl
  simp only [openState,header,true_and,independent_iff]
  exact ⟨fun valid => valid.2,fun valid => ⟨openState,valid⟩⟩

/-- The sequence starts 1, 2, 3, 5 and counts independent sets of each path. -/
def counts : Nat → Nat × Nat
  | 0 => (1,1)
  | n+1 => let c := counts n; (c.1+c.2,c.1)

def capacity (n : Nat) : Nat := (counts n).1

private theorem count_step (n : Nat) (state : Fin 3) :
    machine.count (n+1) state =
      machine.count n (machine.next state 0) + machine.count n (machine.next state 1) := by
  rw [Machine.count_succ]
  simp [WeightedChoiceCode.total,Nat.add_assoc]

theorem counts_exact (n : Nat) :
    machine.count n clear = (counts n).1 ∧
    machine.count n occupied = (counts n).2 ∧ machine.count n rejected = 0 := by
  induction n with
  | zero => decide
  | succ n prior =>
    have c₀ : machine.next clear 0 = clear := rfl
    have c₁ : machine.next clear 1 = occupied := rfl
    have o₀ : machine.next occupied 0 = clear := rfl
    have o₁ : machine.next occupied 1 = rejected := rfl
    have r₀ : machine.next rejected 0 = rejected := rfl
    have r₁ : machine.next rejected 1 = rejected := rfl
    simp only [count_step,c₀,c₁,o₀,o₁,r₀,r₁,counts,prior.1,prior.2.1,prior.2.2,Nat.add_zero,and_self]

theorem capacity_exact (n : Nat) : capacity n = machine.count n clear := (counts_exact n).1.symm

theorem capacity_two (n : Nat) : capacity (n+2) = capacity (n+1)+capacity n := by
  change (counts (n+2)).1 = (counts (n+1)).1+(counts n).1
  rfl

def load (word : List Bool) : Nat := (word.filter id).length

theorem logicalLoad_eq (bits : Fin n → Bool) : logicalLoad bits = load (List.ofFn bits) := by
  unfold logicalLoad load
  rw [show List.ofFn bits = (List.finRange n).map bits from (map_word bits n id).symm,
    List.filter_map,List.length_map]
  rfl

theorem load_le (word : List Bool) (previous : Bool) (fits : AllowedFrom previous word) :
    load word ≤ (word.length+(if previous then 0 else 1))/2 := by
  induction word generalizing previous with
  | nil => simp [load]
  | cons b rest prior =>
    obtain ⟨first,restOK⟩ := fits
    have tail := prior b restOK
    cases previous <;> cases b <;>
      simp [load] at first tail ⊢ <;> omega

def alternating : Bool → Nat → List Bool
  | _,0 => []
  | previous,n+1 => (!previous) :: alternating (!previous) n

theorem alternating_length (p : Bool) (n : Nat) : (alternating p n).length = n := by
  induction n generalizing p with
  | zero => rfl
  | succ n prior => simp [alternating,prior]

theorem alternating_valid (p : Bool) (n : Nat) : AllowedFrom p (alternating p n) := by
  induction n generalizing p with
  | zero => trivial
  | succ n prior =>
    exact ⟨by cases p <;> rfl,prior (!p)⟩

theorem alternating_load (p : Bool) (n : Nat) :
    load (alternating p n) = (n+(if p then 0 else 1))/2 := by
  induction n generalizing p with
  | zero => cases p <;> decide
  | succ n prior =>
    cases p
    · have count := prior true
      change load (true::alternating true n) = _
      simp [load] at count ⊢
      omega
    · have count := prior false
      change load (false::alternating false n) = _
      simp [load] at count ⊢
      omega

private theorem alternating_read (p : Bool) (n i : Nat) (inside : i < (alternating p n).length) :
    (alternating p n)[i] = if i%2 = 0 then !p else p := by
  induction n generalizing p i with
  | zero => simp [alternating] at inside
  | succ n prior =>
    cases i with
    | zero => rfl
    | succ i =>
      have fits : i < (alternating (!p) n).length := by
        rw [alternating_length]
        have bound := inside
        rw [alternating_length] at bound
        omega
      simp only [alternating,List.getElem_cons_succ]
      rw [prior (!p) i fits]
      by_cases even : i%2 = 0
      · simp [even,show (i+1)%2 ≠ 0 by omega]
      · simp [even,show (i+1)%2 = 0 by omega]

def maximumBits (n : Nat) (i : Fin n) : Bool := i.val%2 == 0

private theorem maximum_word (n : Nat) : List.ofFn (maximumBits n) = alternating false n := by
  apply List.ext_getElem
  · simp [alternating_length]
  · intro i bound _
    rw [List.getElem_ofFn,alternating_read]
    by_cases even : i%2 = 0 <;> simp [maximumBits,even]

theorem maximumBits_independent (n : Nat) : Independent (edges n) (maximumBits n) := by
  apply (independent_iff _).mpr
  apply ((ofFn_allowed n false _).mp ?_).2
  rw [maximum_word]
  exact alternating_valid false n

theorem maximumBits_load (n : Nat) : logicalLoad (maximumBits n) = (n+1)/2 := by
  rw [logicalLoad_eq,maximum_word]
  exact alternating_load false n

theorem path_load_bound (n : Nat) (bits : Fin n → Bool) (valid : Independent (edges n) bits) :
    logicalLoad bits ≤ (n+1)/2 := by
  have head : HeadOK false bits := fun _ => rfl
  have allowed := (ofFn_allowed n false bits).mpr ⟨head,(independent_iff _).mp valid⟩
  rw [logicalLoad_eq]
  simpa using load_le (List.ofFn bits) false allowed

abbrev PathProgram (n : Nat) := Program (embed (edges n)) true

def maximumProgram (n : Nat) : PathProgram n :=
  chosenProgram (edges n) (maximumBits n) (maximumBits_independent n)

theorem maximum_load (n : Nat) :
    physicalLoad (maximumProgram n) = (n+1)/2 ∧ ∀ p : PathProgram n, physicalLoad p ≤ (n+1)/2 := by
  refine ⟨?_,?_⟩
  · rw [physicalLoad_exact,maximumProgram,selected_chosen]
    exact maximumBits_load n
  · intro p
    rw [physicalLoad_exact]
    exact path_load_bound n _ (selectedOf_exact p)

abbrev Cache (n : Nat) := machine.CountCache n

def prepare (n : Nat) : Cache n := machine.prepareCounts n

private def programWord (p : PathProgram n) : Accepted machine n clear :=
  ⟨fun i => symbolOf (selectedOf p i),
    (accepts_exact n _).mpr (by simpa only [bit_symbol] using selectedOf_exact p)⟩

def rank (cache : Cache n) (p : PathProgram n) : Fin (capacity n) :=
  Fin.cast (capacity_exact n).symm (cache.encode n (Nat.le_refl _) clear (programWord p))

private def codeWord (code : Fin (capacity n)) : Accepted machine n clear :=
  machine.decode n clear (Fin.cast (capacity_exact n) code)

/-- The executable decoder emits a list in one pass, then turns it into
    an array so generating a named program uses constant-position reads. -/
private def codeBits (cache : Cache n) (code : Fin (capacity n)) : Vector Bool n :=
  let symbols := cache.decodeList n (Nat.le_refl _) clear (Fin.cast (capacity_exact n) code)
  ⟨(symbols.map bitOf).toArray,by simp [symbols,cache.decodeList_exact]⟩

private theorem codeBits_exact (cache : Cache n) (code : Fin (capacity n)) (i : Fin n) :
    (codeBits cache code).get i = bitOf ((codeWord code).val i) := by
  simp [codeBits,cache.decodeList_exact,codeWord,Vector.get]

def unrank (cache : Cache n) (code : Fin (capacity n)) : PathProgram n :=
  let bits := codeBits cache code
  chosenProgram (edges n) bits.get (by
    have correct := (accepts_exact n _).mp (codeWord code).property
    have read : bits.get = fun i => bitOf ((codeWord code).val i) :=
      funext (codeBits_exact cache code)
    rw [read]
    exact correct)

private theorem unrank_select (cache : Cache n) (code : Fin (capacity n)) (i : Fin n) :
    selectedOf (unrank cache code) i = bitOf ((codeWord code).val i) := by
  unfold unrank
  rw [selected_chosen]
  exact codeBits_exact cache code i

private theorem unrank_word (cache : Cache n) (code : Fin (capacity n)) :
    programWord (unrank cache code) = codeWord code := by
  apply Subtype.ext
  funext i
  change symbolOf (selectedOf (unrank cache code) i) = (codeWord code).val i
  rw [unrank_select,symbol_bit]

theorem rank_unrank (cache : Cache n) (code : Fin (capacity n)) : rank cache (unrank cache code) = code := by
  unfold rank
  rw [cache.encode_exact,unrank_word]
  unfold codeWord
  rw [machine.encode_decode]
  apply Fin.ext
  rfl

private theorem rank_word (cache : Cache n) (p : PathProgram n) : codeWord (rank cache p) = programWord p := by
  unfold rank codeWord
  rw [cache.encode_exact]
  have same : Fin.cast (capacity_exact n) (Fin.cast (capacity_exact n).symm
      (machine.encode n clear (programWord p))) = machine.encode n clear (programWord p) :=
    Fin.ext rfl
  rw [same,machine.decode_encode]

theorem unrank_rank (cache : Cache n) (p : PathProgram n) : unrank cache (rank cache p) = p := by
  apply selected_injective
  funext i
  rw [unrank_select,rank_word]
  exact bit_symbol _

/-- Exact information capacity with arbitrary decoding algorithms. The
    rank realizes the lower bound for this fixed layout. -/
theorem code_capacity (n labels : Nat) :
    (∃ (encode : PathProgram n → Fin labels) (decode : Fin labels → Config),
      ∀ p, decode (encode p) = p.decode) ↔ capacity n ≤ labels := by
  let cache := prepare n
  constructor
  · rintro ⟨encode,decode,faithful⟩
    let name := fun key => encode (unrank cache key)
    have injective : ∀ a b, name a = name b → a = b := by
      intro a b same
      have decoded := congrArg decode same
      change decode (encode (unrank cache a)) = decode (encode (unrank cache b)) at decoded
      rw [faithful,faithful] at decoded
      have programs := program_decode_injective _ _ decoded
      have keys := congrArg (rank cache) programs
      simpa only [rank_unrank] using keys
    let names := (List.finRange (capacity n)).map name
    have once : names.Nodup := List.pairwise_map.mpr
      ((finRange_distinct _).imp (fun different same => different (injective _ _ same)))
    simpa only [names,List.length_map,List.length_finRange] using
      nodup_length_of_subset names (List.finRange labels) once (fun key _ => mem_finRange key)
  · intro room
    let encode := fun p => Fin.castLE room (rank cache p)
    let decode := fun id : Fin labels =>
      if h : id.val < capacity n then (unrank cache ⟨id.val,h⟩).decode else emptyConfig
    refine ⟨encode,decode,fun p => ?_⟩
    have inside : (encode p).val < capacity n := (rank cache p).isLt
    change (if h : (encode p).val < capacity n then (unrank cache ⟨(encode p).val,h⟩).decode else emptyConfig) = _
    rw [dif_pos inside]
    change (unrank cache (rank cache p)).decode = p.decode
    rw [unrank_rank]

end CVLab.DelayedBlocks.Dense.Named.IndependentEncoding.Path
