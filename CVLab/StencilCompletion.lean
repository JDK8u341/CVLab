import CVLab.FinitePatterns
import CVLab.InteractionExamples

namespace CVLab.StencilCompletion

abbrev Mask := Fin 512

def join (a b : Mask) : Mask :=
  ⟨a.val ||| b.val, Nat.or_lt_two_pow (n := 9) a.isLt b.isLt⟩

theorem join_assoc (a b c : Mask) : join (join a b) c = join a (join b c) :=
  Fin.ext (Nat.or_assoc a.val b.val c.val)

theorem join_comm (a b : Mask) : join a b = join b a :=
  Fin.ext (Nat.or_comm a.val b.val)

theorem join_self (a : Mask) : join a a = a := Fin.ext (Nat.or_self a.val)

theorem join_zero (a : Mask) : join a 0 = a := Fin.ext (Nat.or_zero a.val)

def neighborBits (mask : Mask) : Nat :=
  (List.range 8).countP mask.val.testBit

def update (high : Bool) (mask : Mask) : Bool :=
  (if high then highLife else life) (mask.val.testBit 8) (neighborBits mask)

def Equivalent (high : Bool) (a b : Mask) : Prop :=
  ∀ extra, update high (join a extra) = update high (join b extra)

theorem equivalent_join {high : Bool} {a b c d : Mask}
    (left : Equivalent high a b) (right : Equivalent high c d) :
    Equivalent high (join a c) (join b d) := by
  intro extra
  simp only [join_assoc]
  rw [left (join c extra), ← join_assoc,join_comm b c,join_assoc,right (join b extra),
    ← join_assoc,join_comm d b,join_assoc]

def contextSetoid (high : Bool) : Setoid Mask where
  r := Equivalent high
  iseqv := ⟨fun _ _ => rfl,fun same extra => (same extra).symm,fun ab bc extra => (ab extra).trans (bc extra)⟩

abbrev Context (high : Bool) := Quotient (contextSetoid high)

def Context.ofMask (high : Bool) (mask : Mask) : Context high := Quotient.mk _ mask

def Context.combine {high : Bool} (a b : Context high) : Context high :=
  Quotient.liftOn₂ a b (fun x y => Context.ofMask high (join x y))
    (fun _ _ _ _ hx hy => Quotient.sound (equivalent_join hx hy))

def Context.read {high : Bool} (value : Context high) : Bool :=
  Quotient.liftOn value (update high) (fun a b equivalent => by
    have same := equivalent 0
    simpa only [join_zero] using same)

theorem Context.combine_assoc {high : Bool} (a b c : Context high) :
    (a.combine b).combine c = a.combine (b.combine c) := by
  refine Quotient.inductionOn₃ a b c fun x y z => ?_
  change Context.ofMask high (join (join x y) z) = Context.ofMask high (join x (join y z))
  rw [join_assoc]

theorem Context.combine_comm {high : Bool} (a b : Context high) : a.combine b = b.combine a := by
  refine Quotient.inductionOn₂ a b fun x y => ?_
  change Context.ofMask high (join x y) = Context.ofMask high (join y x)
  rw [join_comm]

theorem Context.combine_self {high : Bool} (a : Context high) : a.combine a = a := by
  refine Quotient.inductionOn a fun x => ?_
  change Context.ofMask high (join x x) = Context.ofMask high x
  rw [join_self]

theorem Context.combine_zero {high : Bool} (a : Context high) :
    a.combine (Context.ofMask high 0) = a := by
  refine Quotient.inductionOn a fun x => ?_
  change Context.ofMask high (join x 0) = Context.ofMask high x
  rw [join_zero]

private def pack (f : Mask → Bool) : BitVec 512 :=
  let values := (List.finRange 512).map f
  (BitVec.ofBoolListLE values).cast (by simp [values])

private theorem pack_bit (f : Mask → Bool) (mask : Mask) : (pack f).getLsbD mask.val = f mask := by
  simp only [pack,BitVec.getLsbD_cast,BitVec.getLsb_ofBoolListLE,List.getD_eq_getElem?_getD,
    List.getElem?_map]
  rw [List.getElem?_eq_getElem (by simpa only [List.length_finRange] using mask.isLt),List.getElem_finRange]
  rfl

private def singleton (i : Fin 9) : Mask := ⟨2^i.val,Nat.pow_lt_pow_of_lt (by decide) i.isLt⟩

private def oneIndices (i : Fin 9) : BitVec 512 :=
  let block := 2^(2^i.val)
  BitVec.ofNat 512 (((2^512-1)/(block*block-1))*((block-1)*block))

set_option maxRecDepth 16000 in
private theorem oneIndices_correct (i : Fin 9) (mask : Mask) :
    (oneIndices i).getLsbD mask.val = mask.val.testBit i.val := by
  exact (by decide +kernel : ∀ (i : Fin 9) (mask : Mask),
    (oneIndices i).getLsbD mask.val = mask.val.testBit i.val) i mask

set_option maxRecDepth 16000 in
private theorem join_singleton (i : Fin 9) (mask : Mask) :
    (join (singleton i) mask).val =
      if mask.val.testBit i.val then mask.val else 2^i.val+mask.val := by
  exact (by decide +kernel : ∀ (i : Fin 9) (mask : Mask),
    (join (singleton i) mask).val =
      if mask.val.testBit i.val then mask.val else 2^i.val+mask.val) i mask

/-- Force one input of the packed truth table to one. Read the half with
    that bit set and copy it into the corresponding zero positions. -/
private def forceOne (i : Fin 9) (table : BitVec 512) : BitVec 512 :=
  let ones := table &&& oneIndices i
  ones ||| (ones >>> (2^i.val : Nat))

private theorem forceOne_exact (i : Fin 9) (table : BitVec 512) (mask : Mask) :
    (forceOne i table).getLsbD mask.val = table.getLsbD (join (singleton i) mask).val := by
  rw [join_singleton]
  simp only [forceOne,BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_ushiftRight,oneIndices_correct]
  have toggled := Nat.testBit_two_pow_add_eq mask.val i.val
  cases atMask : mask.val.testBit i.val
  · have inside : 2^i.val+mask.val < 512 := by
      have h := (join (singleton i) mask).isLt
      rw [join_singleton,atMask] at h
      exact h
    have added := oneIndices_correct i ⟨2^i.val+mask.val,inside⟩
    change (oneIndices i).getLsbD (2^i.val+mask.val) = _ at added
    rw [added,toggled,atMask]
    simp
  · by_cases inside : 2^i.val+mask.val < 512
    · have added := oneIndices_correct i ⟨2^i.val+mask.val,inside⟩
      change (oneIndices i).getLsbD (2^i.val+mask.val) = _ at added
      rw [added,toggled,atMask]
      simp
    · rw [BitVec.getLsbD_ge (oneIndices i) _ (by omega)]
      simp [atMask]

private def activeBits (mask : Mask) : List (Fin 9) :=
  (List.finRange 9).filter fun i => mask.val.testBit i.val

private def bitJoin (bits : List (Fin 9)) : Mask :=
  bits.foldr (fun i rest => join (singleton i) rest) 0

set_option maxRecDepth 16000 in
private theorem bitJoin_active (mask : Mask) : bitJoin (activeBits mask) = mask :=
  (by decide +kernel : ∀ mask : Mask, bitJoin (activeBits mask) = mask) mask

private theorem forceBits_exact (bits : List (Fin 9)) (table : BitVec 512) (extra : Mask) :
    (bits.foldr forceOne table).getLsbD extra.val = table.getLsbD (join (bitJoin bits) extra).val := by
  induction bits generalizing extra with
  | nil =>
    change table.getLsbD extra.val = table.getLsbD (join 0 extra).val
    rw [join_comm,join_zero]
  | cons i rest ih =>
    change (forceOne i (rest.foldr forceOne table)).getLsbD extra.val =
      table.getLsbD (join (join (singleton i) (bitJoin rest)) extra).val
    rw [forceOne_exact,ih,← join_assoc,join_comm (bitJoin rest)]

private def base (high : Bool) : BitVec 512 := pack (update high)

def signature (high : Bool) (mask : Mask) : BitVec 512 :=
  (activeBits mask).foldr forceOne (base high)

theorem signature_exact (high : Bool) (mask extra : Mask) :
    (signature high mask).getLsbD extra.val = update high (join mask extra) := by
  rw [signature,forceBits_exact,bitJoin_active,base,pack_bit]

theorem signature_eq_iff (high : Bool) (a b : Mask) :
    signature high a = signature high b ↔ Equivalent high a b := by
  constructor
  · intro same extra
    rw [← signature_exact,← signature_exact,same]
  · intro equivalent
    apply BitVec.eq_of_getLsbD_eq
    intro index bound
    exact (signature_exact high a ⟨index,bound⟩).trans
      ((equivalent ⟨index,bound⟩).trans (signature_exact high b ⟨index,bound⟩).symm)

/-- Keep the occupied neighbor positions and the center whenever their
    effect can be distinguished by some completion. The saturated class
    uses the full stencil as its representative. -/
def representative (high : Bool) (mask : Mask) : Mask :=
  let count := neighborBits mask
  if high then
    if count ≤ (if mask.val.testBit 8 then 3 else 6) then mask else 511
  else if count < 3 then mask
  else if count = 3 then ⟨mask.val % 256, Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide : 256 < 512)⟩
  else 511

private def sameRepresentatives (high : Bool) : Bool :=
  (List.finRange 512).all fun mask => signature high (representative high mask) == signature high mask

set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
theorem representative_sound (high : Bool) (mask : Mask) :
    Equivalent high (representative high mask) mask := by
  have checked : sameRepresentatives high = true := by cases high <;> decide +kernel
  exact (signature_eq_iff _ _ _).mp (beq_iff_eq.mp (List.all_eq_true.mp checked mask (mem_finRange mask)))

set_option maxRecDepth 16000 in
theorem representative_idempotent (high : Bool) (mask : Mask) :
    representative high (representative high mask) = representative high mask := by
  exact (by decide +kernel :
    ∀ (high : Bool) (mask : Mask), representative high (representative high mask) = representative high mask) high mask

def representatives (high : Bool) : List Mask :=
  (List.finRange 512).filter fun mask => representative high mask == mask

theorem mem_representatives (high : Bool) (mask : Mask) :
    mask ∈ representatives high ↔ representative high mask = mask := by
  simp only [representatives,List.mem_filter,beq_iff_eq,mem_finRange,true_and]

private def checkDistinct {α : Type} [BEq α] : List α → Bool
  | [] => true
  | a::tail => !tail.contains a && checkDistinct tail

private theorem checkDistinct_iff {α : Type} [BEq α] [LawfulBEq α] (values : List α) :
    checkDistinct values = true ↔ values.Nodup := by
  induction values with
  | nil => simp [checkDistinct]
  | cons a tail ih =>
    simp only [checkDistinct,Bool.and_eq_true_iff,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,
      List.contains_iff_mem,List.nodup_cons,ih]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 50000000 in
private theorem distinct_representative_signatures (high : Bool) :
    ((representatives high).map (signature high)).Nodup := by
  apply (checkDistinct_iff _).mp
  cases high <;> decide +kernel

private theorem distinct_indices {α : Type} {values : List α} (distinct : values.Nodup)
    {i j : Nat} (left : i < values.length) (right : j < values.length) (same : values[i] = values[j]) :
    i = j := by
  have separates := List.pairwise_iff_getElem.mp distinct
  rcases Nat.lt_trichotomy i j with early | equal | late
  · exact (separates i j left right early same).elim
  · exact equal
  · exact (separates j i right left late same.symm).elim

set_option maxRecDepth 8000 in
/-- Equality of the compressed masks is exactly indistinguishability
    under every completion. -/
theorem representative_exact (high : Bool) (a b : Mask) :
    representative high a = representative high b ↔ Equivalent high a b := by
  have sa := representative_sound high a
  have sb := representative_sound high b
  constructor
  · intro same extra
    rw [← sa extra,same,sb extra]
  · intro equivalence
    let states := representatives high
    have am : representative high a ∈ states := (mem_representatives ..).mpr (representative_idempotent ..)
    have bm : representative high b ∈ states := (mem_representatives ..).mpr (representative_idempotent ..)
    obtain ⟨i,il,atI⟩ := List.mem_iff_getElem.mp am
    obtain ⟨j,jl,atJ⟩ := List.mem_iff_getElem.mp bm
    have sameSig : signature high (representative high a) = signature high (representative high b) :=
      (signature_eq_iff ..).mpr (fun extra => (sa extra).trans ((equivalence extra).trans (sb extra).symm))
    have il' : i < (states.map (signature high)).length := by simpa only [List.length_map] using il
    have jl' : j < (states.map (signature high)).length := by simpa only [List.length_map] using jl
    have atSig : (states.map (signature high))[i] = (states.map (signature high))[j] := by
      rw [List.getElem_map,List.getElem_map,atI,atJ]
      exact sameSig
    have sameIndex := distinct_indices (distinct_representative_signatures high) il' jl' atSig
    subst j
    exact atI.symm.trans atJ

set_option maxRecDepth 16000 in
theorem representative_count (high : Bool) :
    (representatives high).length = if high then 341 else 131 := by
  cases high <;> decide +kernel

/-- Every sound scheme must use a different code for each representative. -/
theorem completion_code_lower {high : Bool} {size : Nat} (encode : Mask → Fin size)
    (sound : ∀ a b, encode a = encode b → Equivalent high a b) :
    (if high then 341 else 131) ≤ size := by
  rw [← representative_count high]
  let states := representatives high
  have separates (a : Mask) (am : a ∈ states) (b : Mask) (bm : b ∈ states) (same : encode a = encode b) :
      a = b := by
    have eq := (representative_exact high a b).mpr (sound a b same)
    rwa [(mem_representatives high a).mp am,(mem_representatives high b).mp bm] at eq
  have unique : (states.map encode).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem (R := (· ≠ ·))
    · intro a b am bm distinct same
      exact distinct (separates a am b bm same)
    · exact (finRange_distinct 512).filter _
  have bound := nodup_length_of_subset (states.map encode) (List.finRange size) unique (fun p _ => mem_finRange p)
  simpa only [List.length_map,List.length_finRange,states] using bound

theorem representative_join (high : Bool) (a b : Mask) :
    representative high (join (representative high a) (representative high b)) =
      representative high (join a b) :=
  (representative_exact ..).mpr (equivalent_join (representative_sound high a) (representative_sound high b))

def encode (high : Bool) (mask : Mask) : Fin (representatives high).length :=
  let included := (mem_representatives high _).mpr (representative_idempotent high mask)
  ⟨(representatives high).idxOf (representative high mask),List.idxOf_lt_length included⟩

private theorem find_representative {rows : List Mask} {mask : Mask} (present : mask ∈ rows) :
    rows[rows.idxOf mask]? = some mask := by
  induction rows with
  | nil => cases present
  | cons head rest ih =>
    by_cases eq : head = mask
    · subst head
      simp
    · have remaining := (List.mem_cons.mp present).resolve_left (Ne.symm eq)
      simp only [List.idxOf_cons,show (head == mask) = false from Bool.eq_false_iff.mpr (eq ∘ beq_iff_eq.mp),
        Bool.cond_false,List.getElem?_cons_succ]
      exact ih remaining

set_option maxRecDepth 8000 in
theorem encode_exact (high : Bool) (a b : Mask) :
    encode high a = encode high b ↔ Equivalent high a b := by
  rw [← representative_exact]
  constructor
  · intro same
    have index := congrArg Fin.val same
    change (representatives high).idxOf (representative high a) =
      (representatives high).idxOf (representative high b) at index
    have lookupA := find_representative ((mem_representatives high _).mpr (representative_idempotent high a))
    have lookupB := find_representative ((mem_representatives high _).mpr (representative_idempotent high b))
    rw [index,lookupB] at lookupA
    exact (Option.some.inj lookupA).symm
  · intro same
    exact Fin.ext (congrArg ((representatives high).idxOf ·) same)

def offsets : Vector Point 9 := #v[(-1,-1),(0,-1),(1,-1),(-1,0),(1,0),(-1,1),(0,1),(1,1),(0,0)]

def maskOfBits (get : Fin 9 → Bool) : Mask :=
  let values := (List.finRange 9).map get
  let bits := (BitVec.ofBoolListLE values).cast (by simp [values] : values.length = 9)
  bits.toFin

theorem maskOfBits_get (get : Fin 9 → Bool) (i : Fin 9) :
    (maskOfBits get).val.testBit i.val = get i := by
  change ((BitVec.ofBoolListLE _).cast _ : BitVec 9).getLsbD i.val = _
  simp only [BitVec.getLsbD_cast,BitVec.getLsb_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_map]
  rw [List.getElem?_eq_getElem (by simpa only [List.length_finRange] using i.isLt),List.getElem_finRange]
  rfl

def readMask (center : Point) (state : Config) : Mask :=
  maskOfBits fun i => state (add center offsets[i])

theorem readMask_bit (center : Point) (state : Config) (i : Fin 9) :
    (readMask center state).val.testBit i.val = state (add center offsets[i]) :=
  maskOfBits_get _ i

theorem mask_bit_outside (mask : Mask) {i : Nat} (outside : 9 ≤ i) : mask.val.testBit i = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le mask.isLt (Nat.pow_le_pow_right (by decide : 0 < 2) outside))

private theorem offsets_moore : (List.finRange 8).map (fun i => offsets[i.val]) = moore := by decide

theorem update_readMask (high : Bool) (center : Point) (state : Config) :
    update high (readMask center state) = step (if high then highLife else life) state center := by
  have middle : (readMask center state).val.testBit 8 = state center := by
    have actual := readMask_bit center state ⟨8,by decide⟩
    change (readMask center state).val.testBit 8 = state (add center (0,0)) at actual
    simpa [add] using actual
  have count : neighborBits (readMask center state) = neighborCount state center := by
    have indexList : (List.finRange 8).map Fin.val = List.range 8 := by decide
    rw [neighborBits,← indexList,List.countP_map,neighborCount,← offsets_moore,
      ← List.countP_eq_length_filter,List.countP_map]
    apply congrArg (fun test : Fin 8 → Bool => (List.finRange 8).countP test)
    funext i
    exact readMask_bit center state ⟨i.val,by have := i.isLt; omega⟩
  rw [update,middle,count]
  rfl

theorem readMask_or (center : Point) (left right : Config) :
    readMask center (fun point => left point || right point) = join (readMask center left) (readMask center right) := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases inside : i < 9
  · simp only [join,Nat.testBit_or]
    rw [readMask_bit center _ ⟨i,inside⟩,readMask_bit center left ⟨i,inside⟩,readMask_bit center right ⟨i,inside⟩]
  · rw [mask_bit_outside _ (by omega : 9 ≤ i),mask_bit_outside _ (by omega : 9 ≤ i)]

theorem replace_stencil (high : Bool) (center : Point) (before after outside : Config)
    (same : representative high (readMask center before) = representative high (readMask center after)) :
    step (if high then highLife else life) (fun point => before point || outside point) center =
      step (if high then highLife else life) (fun point => after point || outside point) center := by
  rw [← update_readMask,← update_readMask,readMask_or,readMask_or]
  exact (representative_exact ..).mp same (readMask center outside)

def realizeMask (center : Point) (mask : Mask) : Config := fun site =>
  (List.finRange 9).any fun i => (add center offsets[i] == site) && mask.val.testBit i.val

theorem realizeMask_exact (center : Point) (mask : Mask) : readMask center (realizeMask center mask) = mask := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases inside : j < 9
  · let k : Fin 9 := ⟨j,inside⟩
    rw [readMask_bit center _ k]
    apply Bool.eq_iff_iff.mpr
    simp only [realizeMask,List.any_eq_true,Bool.and_eq_true_iff,beq_iff_eq]
    constructor
    · rintro ⟨i,_,same,present⟩
      have equal : offsets[i] = offsets[k] := by
        have first := congrArg Prod.fst same
        have second := congrArg Prod.snd same
        simp only [add,Prod.fst,Prod.snd] at first second
        exact Prod.ext (by omega) (by omega)
      have index := (by decide : ∀ a b : Fin 9, offsets[a] = offsets[b] → a = b) i k equal
      simpa only [index] using present
    · intro live
      exact ⟨k,mem_finRange _,rfl,live⟩
  · rw [mask_bit_outside _ (by omega : 9 ≤ j),mask_bit_outside _ (by omega : 9 ≤ j)]

/-- The physical completion can range over finite patterns supported on
    the stencil. Equal codes are therefore necessary as well as sufficient. -/
theorem stencil_context_exact (high : Bool) (center : Point) (before after : Config) :
    encode high (readMask center before) = encode high (readMask center after) ↔
      ∀ outside : Config,
        step (if high then highLife else life) (fun point => before point || outside point) center =
        step (if high then highLife else life) (fun point => after point || outside point) center := by
  rw [encode_exact]
  constructor
  · intro eq outside
    rw [← update_readMask,← update_readMask,readMask_or,readMask_or]
    exact eq (readMask center outside)
  · intro contexts extra
    have witnessed := contexts (realizeMask center extra)
    rw [← update_readMask,← update_readMask,readMask_or,readMask_or,realizeMask_exact] at witnessed
    exact witnessed

end CVLab.StencilCompletion
