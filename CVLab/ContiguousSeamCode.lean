import CVLab.SeamObservation
import CVLab.CutContextCode
import CVLab.GridSeparator
import CVLab.OddSupportDegree
import CVLab.TwoStripFeedback

namespace CVLab.ContiguousSeam

/-- An interface for `height` observations contains the two outer halo rows. -/
abbrev Port (height : Nat) := BitVec (height+2)

def signal {height : Nat} (port : Port height) (y : Int) : Bool :=
  if -1 ≤ y then port.getLsbD (y+1).toNat else false

def signature {height : Nat} (port : Port height) (i : Fin height) : Nat :=
  tripleCount (port.getLsbD i.val) (port.getLsbD (i.val+1)) (port.getLsbD (i.val+2))

private theorem signature_small {height : Nat} (port : Port height) (i : Fin height) :
    signature port i < 4 := by
  unfold signature tripleCount
  generalize port.getLsbD i.val = a
  generalize port.getLsbD (i.val+1) = b
  generalize port.getLsbD (i.val+2) = c
  cases a <;> cases b <;> cases c <;> decide

structure Query (height : Nat) where
  row : Fin height
  inside : Config
  value : Bool

def accepts (rule : Rule) {height : Nat} (query : Query height) (port : Port height) : Prop :=
  seamReadout rule (signal (height := height) port) query.inside query.row.val = query.value

private theorem signed_count (rule : Rule) {height : Nat} (p : Port height) (q : Query height) :
    accepts rule q p ↔ rule (q.inside (0,q.row.val))
      (signature p q.row + maskedNeighborCount (fun a => !decide (a.1 < 0)) q.inside (0,q.row.val)) = q.value := by
  unfold accepts
  rw [seamReadout_formula]
  have low : (-1 : Int) ≤ (q.row.val : Int)-1 := by omega
  have center : (-1 : Int) ≤ (q.row.val : Int) := by omega
  have high : (-1 : Int) ≤ (q.row.val : Int)+1 := by omega
  simp only [signature,signal,if_pos low,if_pos center,if_pos high]
  rw [show (q.row.val : Int)-1+1 = (q.row.val : Int) by omega,
    show (q.row.val : Int)+1+1 = ((q.row.val+2 : Nat) : Int) by omega]
  simp only [Int.toNat_ofNat,Int.toNat_ofNat_add_one]

private def countProbe (y : Int) (want : Fin 4) : Config := fun point =>
  (decide (want.val = 0) && decide (point = (0,y))) ||
    (decide (0 < 3-want.val) && decide (point = (1,y-1))) ||
    (decide (1 < 3-want.val) && decide (point = (1,y))) ||
    (decide (2 < 3-want.val) && decide (point = (1,y+1)))

private theorem countProbe_inside (y : Int) (want : Fin 4) :
    maskedNeighborCount (fun p => !decide (p.1 < 0)) (countProbe y want) (0,y) = 3-want.val := by
  have before : y+(-1) = y-1 := by omega
  have diff₁ : y-1 ≠ y := by omega
  have diff₂ : y-1 ≠ y+1 := by omega
  have diff₃ : y ≠ y+1 := by omega
  have near : want.val = 0 ∨ want.val = 1 ∨ want.val = 2 ∨ want.val = 3 := by
    have h := want.isLt
    omega
  rcases near with value | value | value | value <;>
    simp [maskedNeighborCount,moore,add,countProbe,value,
      before,diff₁,diff₂,diff₃,Ne.symm diff₁,Ne.symm diff₂,Ne.symm diff₃]

def isolate {height : Nat} (row : Fin height) (want : Fin 4) : Query height :=
  ⟨row,countProbe row.val want,true⟩

theorem isolate_exact (rule : Rule) (supported : rule = life ∨ rule = highLife) {height : Nat}
    (row : Fin height) (want : Fin 4) (p : Port height) :
    accepts rule (isolate row want) p ↔ signature p row = want.val := by
  rw [signed_count]
  change rule (countProbe row.val want (0,row.val))
    (signature p row + maskedNeighborCount _ (countProbe row.val want) (0,row.val)) = true ↔ _
  rw [countProbe_inside]
  have center : countProbe row.val want (0,row.val) = decide (want.val = 0) := by simp [countProbe]
  rw [center]
  let count : Fin 4 := ⟨signature p row,signature_small p row⟩
  rcases supported with rfl | rfl
  · exact (by decide +kernel : ∀ want count : Fin 4,
      life (decide (want.val = 0)) (count.val+ (3-want.val)) = true ↔ count.val = want.val) want count
  · exact (by decide +kernel : ∀ want count : Fin 4,
      highLife (decide (want.val = 0)) (count.val+(3-want.val)) = true ↔ count.val = want.val) want count

/-- All possible exterior tests, with the right and left banks viewed
    in inward-facing coordinates, impose exactly the count-vector
    equivalence on an exact common-code join. -/
theorem exact_code_iff (rule : Rule) (supported : rule = life ∨ rule = highLife)
    {height : Nat} {Code : Type} (encode : Port height → Code) :
    ExactCutCode (accepts rule) (accepts rule) encode ↔
      ∀ a b, encode a = encode b → ∀ i, signature a i = signature b i := by
  constructor
  · intro exact a b same i
    let valueA : Fin 4 := ⟨signature a i,signature_small a i⟩
    let valueB : Fin 4 := ⟨signature b i,signature_small b i⟩
    obtain ⟨p,left,right⟩ := (exact (isolate i valueA) (isolate i valueB)).mp
      ⟨a,b,(isolate_exact rule supported i valueA a).mpr rfl,
        (isolate_exact rule supported i valueB b).mpr rfl,same⟩
    exact ((isolate_exact rule supported i valueA p).mp left).symm.trans
      ((isolate_exact rule supported i valueB p).mp right)
  · intro adequate left right
    constructor
    · rintro ⟨a,b,yesA,yesB,same⟩
      refine ⟨a,yesA,(signed_count rule a right).mpr ?_⟩
      rw [adequate a b same right.row]
      exact (signed_count rule b right).mp yesB
    · rintro ⟨p,left,right⟩
      exact ⟨p,p,left,right,rfl⟩

def toCode {height : Nat} (p : Port height) : Fin (2^(height+2)) := p.toFin

theorem exact_physical_code (rule : Rule) (supported : rule = life ∨ rule = highLife) (height : Nat) :
    ExactCutCode (accepts rule (height := height)) (accepts rule) toCode := by
  apply (exact_code_iff rule supported _).mpr
  intro a b same i
  exact congrArg (fun p : Port height => signature p i) (congrArg BitVec.ofFin same)

private def prefixRepresentatives : Vector (Fin 16) 10 := #v[0,1,2,3,6,7,8,10,14,15]

private theorem prefix_representatives_valid :
    ∀ a b : Fin 10,
      signature (BitVec.ofFin (prefixRepresentatives.get a) : Port 2) 0 =
        signature (BitVec.ofFin (prefixRepresentatives.get b) : Port 2) 0 →
      signature (BitVec.ofFin (prefixRepresentatives.get a) : Port 2) 1 =
        signature (BitVec.ofFin (prefixRepresentatives.get b) : Port 2) 1 → a = b := by
  decide +kernel

private def extend (extra : Nat) (head : Fin 10) (tail : Fin (2^extra)) : Port (extra+2) :=
  BitVec.ofFin ⟨tail.val*16+(prefixRepresentatives.get head).val,by
    have bound := tail.isLt
    have boundedHead := (prefixRepresentatives.get head).isLt
    rw [show extra+2+2 = extra+4 by omega,Nat.pow_add]
    change tail.val*16+(prefixRepresentatives.get head).val < 2^extra*16
    omega⟩

private theorem extend_prefix (extra : Nat) (head : Fin 10) (tail : Fin (2^extra)) (j : Nat) (small : j < 4) :
    (extend extra head tail).getLsbD j = (BitVec.ofFin (prefixRepresentatives.get head) : BitVec 4).getLsbD j := by
  simp only [extend,BitVec.getLsbD_ofFin]
  rw [Nat.mul_comm tail.val 16]
  have good := Nat.testBit_two_pow_mul_add (i := 4) tail.val (prefixRepresentatives.get head).isLt j
  change (16*tail.val+_).testBit j = _ at good
  simp only [if_pos small] at good
  exact good

private theorem extend_signatures (extra : Nat) (head : Fin 10) (tail : Fin (2^extra)) (i : Fin 2) :
    signature (extend extra head tail) ⟨i.val,by have bound := i.isLt; omega⟩ =
      signature (BitVec.ofFin (prefixRepresentatives.get head) : Port 2) i := by
  have bound := i.isLt
  simp only [signature,Fin.val_mk,extend_prefix extra head tail i.val (by omega),
    extend_prefix extra head tail (i.val+1) (by omega),
    extend_prefix extra head tail (i.val+2) (by omega)]

private theorem determined {height : Nat} (p q : Port height)
    (same : ∀ i, signature p i = signature q i)
    (low : p.getLsbD 0 = q.getLsbD 0) (next : p.getLsbD 1 = q.getLsbD 1) : p = q := by
  apply BitVec.eq_of_getLsbD_eq
  intro index small
  induction index using Nat.strongRecOn with
  | ind j ih =>
    by_cases enough : 2 ≤ j
    · let i : Fin height := ⟨j-2,by omega⟩
      have old := ih (j-2) (by omega) (by omega)
      have prev := ih (j-1) (by omega) (by omega)
      have count := same i
      simp only [signature,tripleCount,i,Fin.val_mk,show j-2+1 = j-1 by omega,show j-2+2 = j by omega,
        old,prev] at count
      cases a : p.getLsbD j <;> cases b : q.getLsbD j <;> simp [a,b,bit] at count ⊢
    · have small : j = 0 ∨ j = 1 := by omega
      rcases small with rfl | rfl
      · exact low
      · exact next

private theorem extend_separated (extra : Nat) (a b : Fin 10 × Fin (2^extra))
    (same : ∀ i, signature (extend extra a.1 a.2) i = signature (extend extra b.1 b.2) i) : a = b := by
  have matchPrefix (i : Fin 2) :
      signature (BitVec.ofFin (prefixRepresentatives.get a.1) : Port 2) i =
        signature (BitVec.ofFin (prefixRepresentatives.get b.1) : Port 2) i := by
    rw [← extend_signatures extra a.1 a.2 i,← extend_signatures extra b.1 b.2 i]
    exact same _
  have head : a.1 = b.1 := prefix_representatives_valid a.1 b.1 (matchPrefix 0) (matchPrefix 1)
  have p : extend extra a.1 a.2 = extend extra b.1 b.2 := by
    apply determined _ _ same <;> rw [extend_prefix,extend_prefix,head] <;> decide
  have digits := congrArg BitVec.toNat p
  change a.2.val*16+(prefixRepresentatives.get a.1).val =
    b.2.val*16+(prefixRepresentatives.get b.1).val at digits
  rw [head] at digits
  exact Prod.ext head (Fin.ext (by omega))

/-- Once two adjacent observations are available, no one-bit reduction
    of the full physical port preserves every local join. -/
private theorem extended_bits_lower (rule : Rule) (supported : rule = life ∨ rule = highLife) (extra bits : Nat)
    (encode : Port (extra+2) → Fin (2^bits))
    (valid : ExactCutCode (accepts rule) (accepts rule) encode) : extra+4 ≤ bits := by
  let ids := GridSeparator.product (List.finRange 10) (List.finRange (2^extra))
  let codes := ids.map (fun pair => encode (extend extra pair.1 pair.2))
  have proof := (exact_code_iff rule supported encode).mp valid
  have distinct : codes.Nodup := by
    apply List.pairwise_map.mpr
    exact (GridSeparator.product_distinct _ _ (finRange_distinct _) (finRange_distinct _)).imp
      (fun separate collision => separate (extend_separated extra _ _ (proof _ _ collision)))
  have count := nodup_length_of_subset codes (List.finRange (2^bits)) distinct (fun b _ => mem_finRange b)
  simp only [codes,ids,List.length_map,GridSeparator.product_length,List.length_finRange] at count
  apply Classical.byContradiction
  intro smaller
  have bound : bits ≤ extra+3 := by omega
  have bad := Nat.le_trans count (Nat.pow_le_pow_right (by decide : 0 < 2) bound)
  have positive := Nat.two_pow_pos extra
  rw [Nat.pow_add] at bad
  change 10*2^extra ≤ 2^extra*8 at bad
  omega

theorem contiguous_bits_lower (rule : Rule) (supported : rule = life ∨ rule = highLife) (height bits : Nat)
    (enough : 2 ≤ height) (encode : Port height → Fin (2^bits))
    (valid : ExactCutCode (accepts rule) (accepts rule) encode) : height+2 ≤ bits := by
  have shape : ∃ extra, height = extra+2 := ⟨height-2,by omega⟩
  obtain ⟨extra,rfl⟩ := shape
  exact extended_bits_lower rule supported extra bits encode valid

def oneRowCode (p : Port 1) : Fin 4 := ⟨signature p 0,signature_small p 0⟩

theorem one_row_exact (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    ExactCutCode (accepts rule) (accepts rule) oneRowCode := by
  apply (exact_code_iff rule supported _).mpr
  intro a b equal i
  have zero : i = 0 := Fin.ext (by have bound := i.isLt; omega)
  subst i
  exact congrArg Fin.val equal

private def singleRepresentatives : Vector (Port 1) 4 := #v[0,1,3,7]

theorem one_row_bits_lower (rule : Rule) (supported : rule = life ∨ rule = highLife) (bits : Nat)
    (encode : Port 1 → Fin (2^bits)) (valid : ExactCutCode (accepts rule) (accepts rule) encode) :
    2 ≤ bits := by
  have each : ∀ i : Fin 4, signature (singleRepresentatives.get i) 0 = i.val := by decide +kernel
  have large := exactCutCode_clique_lower (accepts rule) (accepts rule) encode singleRepresentatives.get valid
    (fun a b apart => Or.inl ⟨isolate 0 a,isolate 0 b,
      (isolate_exact rule supported _ _ _).mpr (each a),(isolate_exact rule supported _ _ _).mpr (each b),
      fun ⟨p,l,r⟩ => apart (Fin.ext (((isolate_exact rule supported _ _ _).mp l).symm.trans
        ((isolate_exact rule supported _ _ _).mp r)))⟩)
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp large

theorem exact_query_list_iff (rule : Rule) (supported : rule = life ∨ rule = highLife)
    {height : Nat} {Code : Type} (encode : Port height → Code) :
    ExactCutCode (fun (qs : List (Query height)) p => ∀ q ∈ qs, accepts rule q p)
      (fun (qs : List (Query height)) p => ∀ q ∈ qs, accepts rule q p) encode ↔
      ∀ a b, encode a = encode b → ∀ i, signature a i = signature b i := by
  constructor
  · intro valid
    apply (exact_code_iff rule supported _).mp
    intro left right
    have h := valid [left] [right]
    simpa only [SharedCode,SharedPort,List.forall_mem_singleton] using h
  · intro adequate left right
    constructor
    · rintro ⟨a,b,yesA,yesB,same⟩
      refine ⟨a,yesA,fun q listed => (signed_count rule a q).mpr ?_⟩
      rw [adequate a b same q.row]
      exact (signed_count rule b q).mp (yesB q listed)
    · rintro ⟨p,l,r⟩
      exact ⟨p,p,l,r,rfl⟩

def paste (line : Int → Bool) (west east : Config) : Config := fun p =>
  if p.1 < 0 then west (-p.1-1,p.2)
  else if 0 < p.1 then east (p.1-1,p.2)
  else line p.2

private theorem east_exact (rule : Rule) (line : Int → Bool) (west east : Config) (y : Int) :
    step rule (paste line west east) (1,y) = seamReadout rule line east y := by
  let base : Config := selectSites (fun p => decide (p.1 < 0)) (fun p => line p.2) east
  have shifted := congrFun (step_shift rule base (1,0)) (1,y)
  have point : sub (1,y) (1,0) = (0,y) := by simp [sub]
  change step rule (shift (1,0) base) (1,y) = step rule base (sub (1,y) (1,0)) at shifted
  rw [point] at shifted
  change step rule (shift (1,0) base) (1,y) = seamReadout rule line east y at shifted
  rw [← shifted]
  apply step_local rule
  intro q nearby
  have nonneg : ¬ q.1 < 0 := by omega
  by_cases positive : 0 < q.1
  · have next : ¬ q.1-1 < 0 := by omega
    simp [paste,base,shift,sub,selectSites,nonneg,positive,next]
  · have zero : q.1 = 0 := by omega
    simp [paste,base,shift,sub,selectSites,zero]

private theorem paste_reflect (line : Int → Bool) (west east : Config) :
    paste line west east ∘ mirrorX 0 = paste line east west := by
  funext p
  rcases p with ⟨x,y⟩
  by_cases neg : x < 0
  · have pos : 0 < -x := by omega
    simp [paste,mirrorX,neg,pos,show ¬ -x < 0 by omega]
  · by_cases pos : 0 < x
    · have neg' : -x < 0 := by omega
      simp [paste,mirrorX,neg,pos,neg']
    · have zero : x = 0 := by omega
      simp [paste,mirrorX,zero]

theorem west_exact (rule : Rule) (line : Int → Bool) (west east : Config) (y : Int) :
    step rule (paste line west east) (-1,y) = seamReadout rule line west y := by
  have moved := step_mirrorX rule 0 (paste line west east) (1,y)
  rw [paste_reflect] at moved
  change step rule (paste line east west) (1,y) = step rule (paste line west east) (-1,y) at moved
  exact moved.symm.trans (east_exact rule line east west y)

private theorem right_local (rule : Rule) (line other : Int → Bool) (bank : Config) (y : Int)
    (same : ∀ j, y-1 ≤ j → j ≤ y+1 → line j = other j) :
    seamReadout rule line bank y = seamReadout rule other bank y := by
  apply step_local rule
  intro q near
  by_cases fromSeam : q.1 < 0
  · simp only [selectSites,decide_eq_true_eq,if_pos fromSeam]
    exact same q.2 (by omega) (by omega)
  · simp [selectSites,fromSeam]

def readPort (height : Nat) (line : Int → Bool) : Port height :=
  OddSupport.writeBits fun i => line ((i.val : Int)-1)

theorem readPort_agrees (height : Nat) (line : Int → Bool) (y : Int)
    (lo : -1 ≤ y) (hi : y ≤ (height : Int)) : signal (readPort height line) y = line y := by
  have up := Int.toNat_of_nonneg (show 0 ≤ y+1 by omega)
  have fits : (y+1).toNat < height+2 := by omega
  have bit := OddSupport.readBits_writeBits
    (fun (i : Fin (height+2)) => line ((i.val : Int)-1)) ⟨(y+1).toNat,fits⟩
  rw [signal,if_pos lo]
  exact bit.trans (congrArg line (by change ((y+1).toNat : Int)-1 = y; omega))

theorem readout_of_full_line (rule : Rule) (height : Nat) (line : Int → Bool) (q : Query height) :
    seamReadout rule (signal (readPort height line)) q.inside q.row.val =
      seamReadout rule line q.inside q.row.val := by
  apply right_local
  intro j lo hi
  have fits := q.row.isLt
  exact readPort_agrees height line j (by omega) (by omega)

/-- The factored local join is exactly simultaneous replay on one plane
    with fixed exterior configurations. -/
theorem planar_join_exact (rule : Rule) {height : Nat} (l r : Query height) :
    SharedPort (accepts rule) (accepts rule) l r ↔
      ∃ line : Int → Bool, step rule (paste line l.inside r.inside) (-1,l.row.val) = l.value ∧
        step rule (paste line l.inside r.inside) (1,r.row.val) = r.value := by
  constructor
  · rintro ⟨p,yesL,yesR⟩
    exact ⟨signal p,(west_exact ..).trans yesL,(east_exact ..).trans yesR⟩
  · rintro ⟨line,yesL,yesR⟩
    rw [west_exact] at yesL
    rw [east_exact] at yesR
    exact ⟨readPort height line,(readout_of_full_line rule height line l).trans yesL,
      (readout_of_full_line rule height line r).trans yesR⟩

structure Bank (height : Nat) where
  exterior : Config
  observations : List (Fin height × Bool)

def bankAccepts (rule : Rule) {height : Nat} (bank : Bank height) (p : Port height) : Prop :=
  ∀ q ∈ bank.observations, accepts rule ⟨q.1,bank.exterior,q.2⟩ p

/-- Multiple observations on one bank use the same full exterior field. -/
theorem planar_banks_exact (rule : Rule) {height : Nat} (l r : Bank height) :
    SharedPort (bankAccepts rule) (bankAccepts rule) l r ↔ ∃ line : Int → Bool,
      (∀ q ∈ l.observations, step rule (paste line l.exterior r.exterior) (-1,q.1.val) = q.2) ∧
      (∀ q ∈ r.observations, step rule (paste line l.exterior r.exterior) (1,q.1.val) = q.2) := by
  constructor
  · rintro ⟨p,left,right⟩
    exact ⟨signal p,fun q listed => (west_exact ..).trans (left q listed),
      fun q listed => (east_exact ..).trans (right q listed)⟩
  · rintro ⟨line,left,right⟩
    refine ⟨readPort height line,?_,?_⟩
    · intro q listed
      have yes := left q listed
      rw [west_exact] at yes
      exact (readout_of_full_line rule height line ⟨q.1,l.exterior,q.2⟩).trans yes
    · intro q listed
      have yes := right q listed
      rw [east_exact] at yes
      exact (readout_of_full_line rule height line ⟨q.1,r.exterior,q.2⟩).trans yes

theorem exact_bank_code_iff (rule : Rule) (supported : rule = life ∨ rule = highLife)
    {height : Nat} {Code : Type} (encode : Port height → Code) :
    ExactCutCode (bankAccepts rule) (bankAccepts rule) encode ↔
      ∀ a b, encode a = encode b → ∀ i, signature a i = signature b i := by
  constructor
  · intro valid
    apply (exact_code_iff rule supported _).mp
    intro a b
    have yes := valid ⟨a.inside,[(a.row,a.value)]⟩ ⟨b.inside,[(b.row,b.value)]⟩
    cases a
    cases b
    simpa only [SharedCode,SharedPort,bankAccepts,List.forall_mem_singleton] using yes
  · intro adeq left right
    constructor
    · rintro ⟨a,b,yesA,yesB,same⟩
      refine ⟨a,yesA,fun q listed => (signed_count rule a ⟨q.1,right.exterior,q.2⟩).mpr ?_⟩
      rw [adeq a b same q.1]
      exact (signed_count rule b _).mp (yesB q listed)
    · rintro ⟨p,a,b⟩
      exact ⟨p,p,a,b,rfl⟩

theorem exact_bank_bits_lower (rule : Rule) (supported : rule = life ∨ rule = highLife) (height bits : Nat)
    (enough : 2 ≤ height) (encode : Port height → Fin (2^bits))
    (valid : ExactCutCode (bankAccepts rule) (bankAccepts rule) encode) : height+2 ≤ bits :=
  contiguous_bits_lower rule supported height bits enough encode
    ((exact_code_iff rule supported _).mpr ((exact_bank_code_iff rule supported _).mp valid))

def difference {height : Nat} (a b : Port height) (i : Nat) : Int :=
  (bit (a.getLsbD i) : Int)-(bit (b.getLsbD i) : Int)

theorem signature_period_three {height : Nat} (positive : 0 < height) (a b : Port height) :
    (∀ i, signature a i = signature b i) ↔
      difference a b 0+difference a b 1+difference a b 2 = 0 ∧
        ∀ i, i+1 < height → difference a b i = difference a b (i+3) := by
  have row (i : Nat) (valid : i < height) :
      signature a ⟨i,valid⟩ = signature b ⟨i,valid⟩ ↔
        difference a b i+difference a b (i+1)+difference a b (i+2) = 0 := by
    simp only [signature,tripleCount,Fin.val_mk,difference]
    omega
  constructor
  · intro same
    have base := (row 0 positive).mp (same ⟨0,positive⟩)
    refine ⟨base,?_⟩
    intro i valid
    have one := (row i (by omega)).mp (same ⟨i,by omega⟩)
    have two := (row (i+1) valid).mp (same ⟨i+1,valid⟩)
    rw [show i+1+2 = i+3 by omega,show i+1+1 = i+2 by omega] at two
    omega
  · rintro ⟨base,period⟩ i
    apply (row i.val i.isLt).mpr
    have vanish (j : Nat) (fits : j < height) :
        difference a b j+difference a b (j+1)+difference a b (j+2) = 0 := by
      induction j with
      | zero => exact base
      | succ j ih =>
        have previous := ih (by omega)
        have next := period j fits
        rw [show j+1+2 = j+3 by omega,show j+1+1 = j+2 by omega]
        omega
    exact vanish i.val i.isLt

private theorem zero_signature {height : Nat} (positive : 0 < height) (p : Port height)
    (same : ∀ i, signature p i = signature 0 i) : p = 0 := by
  have first := same ⟨0,positive⟩
  have low : p.getLsbD 0 = false := by
    simp only [signature,Fin.val_mk,tripleCount,BitVec.getLsbD_zero,bit] at first
    cases live : p.getLsbD 0 <;> simp [live] at first ⊢
  have next : p.getLsbD 1 = false := by
    simp only [signature,Fin.val_mk,tripleCount,BitVec.getLsbD_zero,bit,low] at first
    cases live : p.getLsbD 1 <;> simp [live] at first ⊢
  exact determined p 0 same (by simpa using low) (by simpa using next)

/-- The two-bit code for a single row requires a nonlinear encoding.
    The same lower bound holds for any number of consecutive rows. -/
theorem affine_bank_bits_lower (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (height k : Nat) (positive : 0 < height) (encode : Port height → BitVec k)
    (affine : ∀ a b, encode (a ^^^ b) = encode a ^^^ encode b ^^^ encode 0)
    (valid : ExactCutCode (bankAccepts rule) (bankAccepts rule) encode) : height+2 ≤ k := by
  let predicate (p : Port height) := p == 0
  have rigid : NoXorPeriod predicate := by
    intro delta constant
    have first := constant 0
    simpa [predicate] using first
  let decode (c : BitVec k) := c == encode 0
  have reads (p : Port height) : decode (encode p) = predicate p := by
    apply Bool.eq_iff_iff.mpr
    simp only [decode,predicate,beq_iff_eq]
    constructor
    · exact fun same => zero_signature positive p
        ((exact_bank_code_iff rule supported _).mp valid p 0 same)
    · exact fun same => congrArg encode same
  exact no_period_affine_readout_lower predicate rigid encode affine decode reads

theorem exact_projection_keeps_all (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (height : Nat) (positive : 0 < height) (retained : List (Fin (height+2)))
    (valid : ExactCutCode (bankAccepts rule (height := height)) (bankAccepts rule)
      (fun p => retained.map fun i => p.getLsbD i.val)) :
    ∀ i, i ∈ retained := by
  intro i
  apply Classical.byContradiction
  intro missing
  let pulse := BitVec.ofNat (height+2) (2^i.val)
  have zeroBits (j : Nat) : (0 : Port height).getLsbD j = false := by simp
  have picked (j : Fin (height+2)) : pulse.getLsbD j.val = decide (i.val = j.val) := by
    simp only [pulse,BitVec.getLsbD_ofNat,Nat.testBit_two_pow,j.isLt,decide_true,Bool.true_and]
  have empty : retained.map (fun j => pulse.getLsbD j.val) =
      retained.map (fun j => (0 : Port height).getLsbD j.val) := by
    apply List.map_congr_left
    intro j listed
    rw [picked,zeroBits]
    exact decide_eq_false (fun eq => missing ((Fin.ext eq).symm ▸ listed))
  have contradiction' := zero_signature positive pulse
    ((exact_bank_code_iff rule supported _).mp valid pulse 0 empty)
  have read := congrArg (fun p : Port height => p.getLsbD i.val) contradiction'
  change pulse.getLsbD i.val = (0 : Port height).getLsbD i.val at read
  simp only [picked,decide_true,zeroBits] at read
  contradiction

/-- The geometric footprint common to the two lists of possible updates
    is precisely the column whose bits form the port. -/
theorem physical_contact (height : Nat) (positive : 0 < height) (p : Point) :
    ((∃ i : Fin height, within 1 (-1,(i.val : Int)) p) ∧
      (∃ i : Fin height, within 1 (1,(i.val : Int)) p)) ↔
        p.1 = 0 ∧ -1 ≤ p.2 ∧ p.2 ≤ (height : Int) := by
  constructor
  · rintro ⟨⟨i,left⟩,⟨j,right⟩⟩
    have row := i.isLt
    omega
  · rintro ⟨same,lo,hi⟩
    let y := RectangularCausalCut.clamp height p.2
    have inside := RectangularCausalCut.clamp_near height positive 1 p.2 (by omega) (by omega)
    change 0 ≤ y ∧ y < (height : Int) ∧ y-1 ≤ p.2 ∧ p.2 ≤ y+1 at inside
    let i : Fin height := ⟨y.toNat,(Int.toNat_lt inside.1).mpr inside.2.1⟩
    have center : (i.val : Int) = y := Int.toNat_of_nonneg inside.1
    exact ⟨⟨i,by omega⟩,⟨i,by omega⟩⟩

end CVLab.ContiguousSeam
