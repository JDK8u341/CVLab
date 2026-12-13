import CVLab.FrontSixthMaskPhysical

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.ExactOne.Chain.Loss

open Diagram.Bucket.Sliding (gap gap_row gap_physical row)
open Universal (RightZero locate)
open ContiguousSeam.CountTransfer (Pair edgeBits)

variable {z n b : Nat} {m u v : List Bool}

/-- A common domain for testing the actual raw-input relation.
    Only the first m.length+2 positions are consulted. -/
def Admits (z : Nat) (m : List Bool) (y : Nat → Input) : Prop :=
  Joint ((clauses m).map Clause.request) (fun _ => z) (fun i => y i.val)

/-- The length-independent version of Sliding.gap. This assignment
    violates exactly the triple beginning at t. -/
def probe (t i : Nat) : Bool :=
  if i ≤ t then decide (i%3 = (t+2)%3) else decide (i%3 = t%3)

def physicalProbe (z t : Nat) : Nat → Input := replay z (probe t)

private theorem single (t : Fin m.length) (test : Clause (m.length+2) → Prop)
    (atRow : ∀ j, test (row j) ↔ j ≠ t) :
    (∀ c ∈ clauses m, test c) ↔ m[t.val] = false := by
  constructor
  · intro all
    exact Bool.eq_false_iff.mpr fun kept => (atRow t).mp (all _ (row_mem t kept)) rfl
  · intro dropped c mem
    obtain ⟨j,kept,rfl⟩ := (mem_clauses ..).mp mem
    exact (atRow j).mpr (by intro h; subst j; simp [kept] at dropped)

theorem probe_iff (m : List Bool) (i : Nat) (hi : i < m.length) :
    Valid m (probe i) ↔ m[i] = false := by
  rw [valid_satisfies]
  exact single (m := m) ⟨i,hi⟩ (fun c => c.TrueAt (gap ⟨i,hi⟩)) (gap_row _)

theorem physicalProbe_iff (zero : RightZero z) (len : locate z = 8)
    (m : List Bool) (i : Nat) (hi : i < m.length) :
    Admits z m (physicalProbe z i) ↔ m[i] = false := by
  let t : Fin m.length := ⟨i,hi⟩
  have code : ∀ j : Fin (m.length+2), Universal.compile (physicalProbe z i j.val) = z :=
    fun j => replay_code _ _ _
  rw [Admits,Joint,and_iff_right code,List.forall_mem_map]
  have same : (fun j : Fin (m.length+2) => physicalProbe z i j.val) = inputs z (gap t) :=
    replay_eq z (probe i)
  rw [same]
  exact single t (fun c => c.request.holds (inputs z (gap t))) (gap_physical zero len t)

private theorem false_ext {a b : Bool} (h : a = false ↔ b = false) : a = b := by
  cases a <;> cases b <;> simp_all

theorem valid_eq_iff (size : u.length = v.length) :
    (∀ x, Valid u x ↔ Valid v x) ↔ u = v := by
  constructor
  · intro same
    apply List.ext_getElem size
    intro i hu hv
    exact false_ext ((probe_iff u i hu).symm.trans ((same _).trans (probe_iff v i hv)))
  · rintro rfl _
    rfl

theorem joint_eq_iff (zero : RightZero z) (len : locate z = 8) (size : u.length = v.length) :
    (∀ y, Admits z u y ↔ Admits z v y) ↔ u = v := by
  constructor
  · intro same
    apply List.ext_getElem size
    intro i hu hv
    exact false_ext ((physicalProbe_iff zero len u i hu).symm.trans
      ((same _).trans (physicalProbe_iff zero len v i hv)))
  · rintro rfl _
    rfl

def unpack (word : BitVec n) : List Bool :=
  List.ofFn fun i : Fin n => word.getLsbD i.val

@[simp] theorem unpack_length (word : BitVec n) : (unpack word).length = n := by
  simp [unpack]

@[simp] theorem unpack_bit (word : BitVec n) (i : Nat) (hi : i < (unpack word).length) :
    (unpack word)[i] = word.getLsbD i := List.getElem_ofFn hi

theorem unpack_pack (m : List Bool) : unpack (BitVec.ofBoolListLE m) = m := by
  apply List.ext_getElem (unpack_length _)
  intro i _ hi
  rw [unpack_bit,BitVec.getLsb_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
  rfl

theorem unpack_injective {a d : BitVec n} (same : unpack a = unpack d) : a = d := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [← unpack_bit a i (by simpa using hi),← unpack_bit d i (by simpa using hi)]
  simp [same]

/-- Stores every answer with a fixed b-bit representation of a mask of
    known length n. The decoder may be any predicate on code and query. -/
def Stores {α : Type} (n b : Nat) (answer : List Bool → α → Prop) :=
  ∃ encode : List Bool → BitVec b, ∃ decode : BitVec b → α → Prop,
    ∀ m : List Bool, m.length = n → ∀ x, decode (encode m) x ↔ answer m x

theorem stores_iff {α : Type} (n b : Nat) (answer : List Bool → α → Prop)
    (separates : ∀ u v : List Bool, u.length = v.length →
      (∀ x, answer u x ↔ answer v x) → u = v) :
    Stores n b answer ↔ n ≤ b := by
  constructor
  · rintro ⟨encode,decode,correct⟩
    apply (Nat.pow_le_pow_iff_right (a := 2) (by decide)).mp
    apply finCode_card_le (fun w : Fin (2^n) => (encode (unpack (BitVec.ofFin w))).toFin)
    intro a d same
    have eq := BitVec.toFin_inj.mp same
    have words : unpack (BitVec.ofFin a) = unpack (BitVec.ofFin d) := by
      apply separates _ _ (by simp)
      intro x
      rw [← correct _ (unpack_length _) x,← correct _ (unpack_length _) x,eq]
    exact congrArg BitVec.toFin (unpack_injective words)
  · intro fits
    refine ⟨fun m => (BitVec.ofBoolListLE m).setWidth b,
      fun code => answer (unpack (code.setWidth n)),?_⟩
    intro m size x
    subst n
    dsimp only
    rw [BitVec.setWidth_setWidth_of_le _ fits,BitVec.setWidth_eq,unpack_pack]

theorem stores_valid (n b : Nat) : Stores n b Valid ↔ n ≤ b :=
  stores_iff n b _ (fun _ _ size => (valid_eq_iff size).mp)

theorem stores_joint (zero : RightZero z) (len : locate z = 8) (n b : Nat) :
    Stores n b (Admits z) ↔ n ≤ b :=
  stores_iff n b _ (fun _ _ size => (joint_eq_iff zero len size).mp)

/-- Search only the n positions of the supplied words. A hit t is
    a compact description of a separating raw input physicalProbe z t. -/
def difference? (a d : BitVec n) : Option (Fin n) :=
  (List.finRange n).find? fun i => a.getLsbD i.val != d.getLsbD i.val

theorem difference_none (a d : BitVec n) : difference? a d = none ↔ a = d := by
  rw [difference?,List.find?_eq_none]
  constructor
  · intro all
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simpa using all ⟨i,hi⟩ (mem_finRange _)
  · rintro rfl i _
    simp

theorem difference_joint (zero : RightZero z) (len : locate z = 8)
    {a d : BitVec n} {t : Fin n} (hit : difference? a d = some t) :
    ¬(Admits z (unpack a) (physicalProbe z t.val) ↔
      Admits z (unpack d) (physicalProbe z t.val)) := by
  rw [physicalProbe_iff zero len _ _ (by simp),
    physicalProbe_iff zero len _ _ (by simp),unpack_bit,unpack_bit]
  intro same
  have diff := List.find?_some hit
  rw [false_ext same] at diff
  simp at diff

/-- The two disabled triples on the left insulate the left edge.
    The disabled triple on the right leaves only one bit to match. -/
def wrap (m : List Bool) := [false,false] ++ m ++ [false]

@[simp] theorem wrap_length (m : List Bool) : (wrap m).length = m.length + 3 := by
  simp [wrap]

theorem wrap_injective (eq : wrap u = wrap v) : u = v :=
  List.append_cancel_left (List.append_cancel_right eq)

private theorem all_pairs (l r : Pair) : entry (table [false,false]) l r = true := by
  rw [show [false,false] = [false] ++ [false] by rfl,table_append,table_single,entry,
    ContiguousSeam.CountTransfer.read_join]
  exact ⟨(l.2,r.1),by simp [ContiguousSeam.CountTransfer.one,test],
    by simp [ContiguousSeam.CountTransfer.one,test]⟩

/-- A phase of the periodic chain matches any single chosen input. -/
private theorem phase_at (m : List Bool) (k : Nat) (bit : Bool) :
    ∃ x, Valid m x ∧ x k = bit := by
  let p : Fin 3 := if bit then ⟨k%3,by omega⟩ else ⟨(k+1)%3,by omega⟩
  refine ⟨fun i => decide (i%3 = p.val), (valid_iff ..).mpr
    (fun j _ _ => Diagram.Bucket.Sliding.unit_sum j p),?_⟩
  cases h : bit <;> simp [p,h]
  omega

theorem wrap_full (m : List Bool) (l r : Pair) : entry (table (wrap m)) l r = true := by
  obtain ⟨x,good,last⟩ := phase_at m (m.length+1) r.1
  have mid := (table_iff m (edgeBits x 0) (edgeBits x m.length)).mpr ⟨x,rfl,rfl,good⟩
  rw [wrap,table_append,table_append,entry,ContiguousSeam.CountTransfer.read_join]
  refine ⟨edgeBits x m.length,?_,?_⟩
  · exact (ContiguousSeam.CountTransfer.read_join ..).mpr ⟨_,all_pairs l _,mid⟩
  · rw [table_single]
    simp [ContiguousSeam.CountTransfer.one,test,edgeBits,last]

theorem wrap_table (m : List Bool) : table (wrap m) = table [false,false] :=
  table_ext _ _ fun l r => (wrap_full m l r).trans (all_pairs l r).symm

/-- The shortest possible length for this failure is four, by
    short_exact below. The second mask alone checks the triple at 2. -/
theorem same_table_counterexample (zero : RightZero z) (len : locate z = 8) :
    table [false,false,false,false] = table [false,false,true,false] ∧
    Admits z [false,false,false,false] (physicalProbe z 2) ∧
    ¬Admits z [false,false,true,false] (physicalProbe z 2) := by
  refine ⟨(wrap_table [false]).trans (wrap_table [true]).symm,?_⟩
  rw [physicalProbe_iff zero len _ _ (by decide),physicalProbe_iff zero len _ _ (by decide)]
  decide +kernel

/-- Supply the *entire* endpoint table to the decoder for free, plus
    b additional bits. The known length is fixed, as for Stores. -/
def WithTable {α : Type} (n b : Nat) (answer : List Bool → α → Prop) :=
  ∃ encode : List Bool → BitVec b,
    ∃ decode : ContiguousSeam.CountTransfer.Transfer → BitVec b → α → Prop,
    ∀ m : List Bool, m.length = n → ∀ x, decode (table m) (encode m) x ↔ answer m x

open ContiguousSeam.CountTransfer (Transfer searchPair searchPair_exact read_join one)

theorem mirror_full (m : List Bool) : table ([false] ++ m ++ [false,false]) = table [false,false] := by
  apply table_ext
  intro l r
  obtain ⟨x,good,first⟩ := phase_at m 0 l.2
  have mid := (table_iff m (edgeBits x 0) (edgeBits x m.length)).mpr ⟨x,rfl,rfl,good⟩
  rw [all_pairs,table_append,table_append,entry,read_join]
  refine ⟨edgeBits x m.length,(read_join ..).mpr ⟨_,?_,mid⟩,all_pairs _ _⟩
  rw [table_single]
  simp [one,test,edgeBits,first]

/-- A pair of leading ones is impossible exactly when the first
    constraint is enabled. The trailing pair tests the last bit. -/
def firstBit (t : Transfer) : Bool := !searchPair fun r => entry t (true,true) r

def lastBit (t : Transfer) : Bool := !searchPair fun l => entry t l (true,true)

theorem first_bit (a : Bool) (m : List Bool) : firstBit (table (a::m)) = a := by
  apply false_ext
  rw [firstBit,Bool.not_eq_false',searchPair_exact,table_cons]
  constructor
  · rintro ⟨r,hit⟩
    obtain ⟨p,left,_⟩ := (read_join ..).mp hit
    cases a
    · rfl
    · cases h : p.2 <;> simp [one,test,h,tripleCount,
        bit] at left
  · rintro rfl
    obtain ⟨x,ok,first⟩ := phase_at m 0 true
    refine ⟨edgeBits x m.length,(read_join ..).mpr ⟨edgeBits x 0,?_,(table_iff ..).mpr ⟨x,rfl,rfl,ok⟩⟩⟩
    simp [one,test,edgeBits,first]

theorem last_bit (a : Bool) (m : List Bool) : lastBit (table (m ++ [a])) = a := by
  apply false_ext
  rw [lastBit,Bool.not_eq_false',searchPair_exact,table_append,table_single]
  constructor
  · rintro ⟨l,hit⟩
    obtain ⟨p,_,right⟩ := (read_join ..).mp hit
    cases a
    · rfl
    · rcases p with ⟨u,v⟩
      cases u <;> cases v <;> simp [one,test,tripleCount,
        bit] at right
  · rintro rfl
    obtain ⟨x,ok,last⟩ := phase_at m (m.length+1) true
    refine ⟨edgeBits x 0,(read_join ..).mpr ⟨edgeBits x m.length,(table_iff ..).mpr
      ⟨x,rfl,rfl,ok⟩,?_⟩⟩
    simp [one,test,edgeBits,last]

def restore (t : Transfer) (middle : BitVec n) : List Bool :=
  firstBit t :: (unpack middle ++ [lastBit t])

theorem restore_middle (a d : Bool) (m : List Bool) :
    restore (table (a::(m ++ [d]))) (BitVec.ofBoolListLE m) = a::(m ++ [d]) := by
  rw [restore,first_bit,unpack_pack]
  rw [show a::(m ++ [d]) = (a::m) ++ [d] from rfl,last_bit]
  rfl

def middleBits (b : Nat) (m : List Bool) : BitVec b :=
  (BitVec.ofBoolListLE m.tail.dropLast).setWidth b

theorem restore_padded (m : List Bool) (length : m.length = n+2) (fits : n ≤ b) :
    restore (table m) ((middleBits b m).setWidth n) = m := by
  cases m with
  | nil => simp at length
  | cons a t =>
    have nonempty : t ≠ [] := by intro h; simp [h] at length
    have size : t.dropLast.length = n := by simp; simp at length; omega
    subst n
    dsimp only [middleBits,List.tail_cons]
    rw [BitVec.setWidth_setWidth_of_le _ fits,BitVec.setWidth_eq]
    have eq := restore_middle a (t.getLast nonempty) t.dropLast
    rwa [List.dropLast_concat_getLast nonempty] at eq

theorem with_table_upper {α : Type} (answer : List Bool → α → Prop) (fits : n ≤ b) :
    WithTable (n+2) b answer :=
  ⟨middleBits b,fun t code => answer (restore t (code.setWidth n)), by
    intro m size x
    dsimp only
    rw [restore_padded _ size fits]⟩

/-- Three disjoint families with the same full table. The two bits
    adjacent to the outer zeros are 00, 10 or 01. All k inner bits are
    independent. Selection uses division by three, without a mask list. -/
def family (k : Nat) (i : Fin (3*2^k)) : List Bool :=
  let w : Fin (2^k) := ⟨i.val/3,by omega⟩
  false :: decide (i.val%3 = 1) :: (unpack (BitVec.ofFin w) ++ [decide (i.val%3 = 2),false])

theorem family_size (k : Nat) (i : Fin (3*2^k)) : (family k i).length = k+4 := by
  simp [family]

theorem family_table (k : Nat) (i : Fin (3*2^k)) : table (family k i) = table [false,false] := by
  let w : Fin (2^k) := ⟨i.val/3,by omega⟩
  by_cases h : i.val%3 = 1
  · have other : i.val%3 ≠ 2 := by omega
    simpa only [family,w,other,decide_false,List.cons_append,List.nil_append] using
      mirror_full (decide (i.val%3 = 1) :: unpack (BitVec.ofFin w))
  · simpa only [family,w,h,decide_false,wrap,List.cons_append,List.nil_append,List.append_assoc] using
      wrap_table (unpack (BitVec.ofFin w) ++ [decide (i.val%3 = 2)])

theorem family_injective (k : Nat) {i j : Fin (3*2^k)} (eq : family k i = family k j) : i = j := by
  simp only [family,List.cons.injEq,true_and] at eq
  obtain ⟨first,middle⟩ := eq
  obtain ⟨words,last⟩ := List.append_inj middle (by simp)
  have div : i.val/3 = j.val/3 :=
    congrArg (fun w : BitVec k => w.toFin.val) (unpack_injective words)
  simp only [List.cons.injEq,and_true,decide_eq_decide] at last
  have lo := decide_eq_decide.mp first
  omega

theorem with_table_sharp {α : Type} (n b : Nat) (answer : List Bool → α → Prop)
    (separates : ∀ u v : List Bool, u.length = v.length →
      (∀ x, answer u x ↔ answer v x) → u = v) :
    WithTable (n+4) b answer ↔ n+2 ≤ b := by
  constructor
  · rintro ⟨encode,decode,correct⟩
    have bound : 3*2^n ≤ 2^b := by
      apply finCode_card_le (fun i => (encode (family n i)).toFin)
      intro i j eq
      apply family_injective n
      apply separates _ _ (by rw [family_size,family_size])
      intro x
      rw [← correct _ (family_size n i) x,← correct _ (family_size n j) x,
        family_table,family_table,BitVec.toFin_inj.mp eq]
    by_cases tooSmall : b ≤ n+1
    · have low := Nat.pow_le_pow_right (n := 2) (by decide) tooSmall
      rw [Nat.pow_succ] at low
      have pos : 0 < (2:Nat)^n := Nat.pow_pos (by decide)
      omega
    · omega
  · exact with_table_upper answer

theorem with_table_valid_iff (n b : Nat) : WithTable (n+4) b Valid ↔ n+2 ≤ b :=
  with_table_sharp n b _ (fun _ _ size => (valid_eq_iff size).mp)

theorem with_table_joint_iff (zero : RightZero z) (len : locate z = 8) (n b : Nat) :
    WithTable (n+4) b (Admits z) ↔ n+2 ≤ b :=
  with_table_sharp n b _ (fun _ _ size => (joint_eq_iff zero len size).mp)

/-- With exactly three windows, endpoint bits 01 and 10 force two
    ones in the middle triple. When that test is off, 01010 works. -/
theorem middle_bit (a c d : Bool) :
    (!entry (table [a,c,d]) (false,true) (true,false)) = c := by
  apply false_ext
  rw [Bool.not_eq_false',table_iff]
  constructor
  · rintro ⟨x,left,right,ok⟩
    have lo : x 1 = true := congrArg Prod.snd left
    have hi : x 3 = true := congrArg Prod.fst right
    apply Bool.eq_false_iff.mpr
    intro kept
    have hit := (valid_iff _ _).mp ok 1 (by simp) kept
    change (x 1).toNat + (x 2).toNat + (x 3).toNat = 1 at hit
    simp [lo,hi] at hit
  · rintro rfl
    refine ⟨fun i => decide (i%2 = 1),rfl,by simp [edgeBits],(valid_iff ..).mpr ?_⟩
    intro i hi kept
    simp at hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
    · rfl
    · contradiction
    · rfl

def short (n : Nat) (t : Transfer) : List Bool :=
  match n with
  | 0 => []
  | 1 => [firstBit t]
  | 2 => [firstBit t,lastBit t]
  | _ => [firstBit t,!entry t (false,true) (true,false),lastBit t]

theorem short_exact (m : List Bool) (small : m.length ≤ 3) : short m.length (table m) = m := by
  match m with
  | [] => rfl
  | [a] => exact congrArg (fun bit => [bit]) (first_bit a [])
  | [a,d] =>
    change [firstBit (table (a::[d])),lastBit (table ([a] ++ [d]))] = [a,d]
    rw [first_bit,last_bit]
  | [a,c,d] =>
    change [firstBit (table (a::[c,d])),!entry (table [a,c,d]) (false,true) (true,false),
      lastBit (table ([a,c] ++ [d]))] = [a,c,d]
    rw [first_bit,middle_bit,last_bit]
  | a::c::d::e::rest => simp at small

def extraBits (n : Nat) := if n ≤ 3 then 0 else n-2

/-- Total for arbitrary bit strings and tables. Only matching encodings
    have to reproduce the source mask. -/
def reconstruct (n : Nat) (t : Transfer) (code : BitVec b) : List Bool :=
  if n ≤ 3 then short n t else restore t (code.setWidth (n-2))

theorem reconstruct_exact (m : List Bool) (fits : extraBits m.length ≤ b) :
    reconstruct m.length (table m) (middleBits b m) = m := by
  unfold reconstruct
  split
  · exact short_exact m ‹_›
  · rename_i h
    rw [extraBits,if_neg h] at fits
    exact restore_padded m (by omega) fits

theorem with_table_exact {α : Type} (n b : Nat) (answer : List Bool → α → Prop)
    (separates : ∀ u v : List Bool, u.length = v.length →
      (∀ x, answer u x ↔ answer v x) → u = v) :
    WithTable n b answer ↔ extraBits n ≤ b := by
  by_cases small : n ≤ 3
  · rw [extraBits,if_pos small,iff_true_intro (Nat.zero_le _),iff_true]
    refine ⟨fun _ => 0,fun t _ => answer (short n t),?_⟩
    intro m size x
    subst n
    dsimp only
    rw [short_exact _ small]
  · obtain ⟨k,rfl⟩ : ∃ k, n = k+4 := ⟨n-4,by omega⟩
    rw [with_table_sharp _ _ _ separates,extraBits,if_neg small]
    omega

theorem valid_exact (n b : Nat) : WithTable n b Valid ↔ extraBits n ≤ b :=
  with_table_exact n b _ (fun _ _ size => (valid_eq_iff size).mp)

theorem joint_exact (zero : RightZero z) (len : locate z = 8) (n b : Nat) :
    WithTable n b (Admits z) ↔ extraBits n ≤ b :=
  with_table_exact n b _ (fun _ _ size => (joint_eq_iff zero len size).mp)

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.ExactOne.Chain.Loss
