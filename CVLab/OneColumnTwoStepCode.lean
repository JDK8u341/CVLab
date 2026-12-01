import CVLab.OneColumnTwoStepDfa

namespace CVLab.CausalColumnSeam.ExteriorCut.OneColumnTwoStep

abbrev Port (height : Nat) := Fin (height+4) → Bool

def joinColumn (tail : Tail) (fresh : Fin height → Bool) : Port height :=
  fun i => if initial : i.val < 4 then tail.val.testBit i.val
    else fresh ⟨i.val-4,by have := i.isLt; omega⟩

theorem joinColumn_surjective (port : Port height) :
    ∃ tail fresh, joinColumn tail fresh = port := by
  let prefixBits := fun i : Fin 4 => port ⟨i.val,by have := i.isLt; omega⟩
  let packed := pack prefixBits
  let tail : Tail := packed.toFin
  let fresh := fun i : Fin height => port ⟨i.val+4,by have := i.isLt; omega⟩
  refine ⟨tail,fresh,funext ?_⟩
  intro i
  unfold joinColumn
  split
  · rename_i first
    exact congrFun (bits_pack prefixBits) ⟨i.val,first⟩
  · rename_i later
    have index : (⟨i.val-4+4,by have := i.isLt; omega⟩ : Fin (height+4)) = i := Fin.ext (by simp only; omega)
    exact congrArg port index

def slice (port : Port height) (row : Fin height) : Window :=
  pack (fun j : Fin 5 => port ⟨row.val+j.val,by have := row.isLt; have := j.isLt; omega⟩)

def profile (port : Port height) : LocalDfaCode.Word 22 height := fun i => label (slice port i)

private theorem extend_low (tail : Tail) (b : Bool) (i : Fin 4) :
    (extend tail b).getLsbD i.val = tail.val.testBit i.val := by
  revert tail b i
  decide +kernel

private theorem extend_high (tail : Tail) (b : Bool) : (extend tail b).getLsbD 4 = b := by
  revert tail b
  decide +kernel

private theorem target_shift (word : Window) (i : Fin 4) :
    (target word).val.testBit i.val = word.getLsbD (i.val+1) := by
  revert word i
  decide +kernel

theorem slice_head (tail : Tail) (fresh : Fin (height+1) → Bool) :
    slice (joinColumn tail fresh) 0 = extend tail (fresh 0) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i inside
  let j : Fin 5 := ⟨i,inside⟩
  have read := congrFun (bits_pack (fun k : Fin 5 =>
    joinColumn tail fresh ⟨0+k.val,by have := k.isLt; omega⟩)) j
  change (slice (joinColumn tail fresh) 0).getLsbD i = _ at read
  rw [read]
  by_cases before : i < 4
  · simp only [joinColumn,j,Nat.zero_add,dif_pos before]
    exact (extend_low tail (fresh 0) ⟨i,before⟩).symm
  · have last : i = 4 := by omega
    subst i
    simpa only [joinColumn,j,Nat.zero_add,show ¬ 4 < 4 by decide,dif_neg] using (extend_high tail (fresh 0)).symm

private theorem joinColumn_shift (tail : Tail) (fresh : Fin (height+1) → Bool) (i : Fin (height+4)) :
    joinColumn (target (extend tail (fresh 0))) (fun j => fresh j.succ) i =
      joinColumn tail fresh ⟨i.val+1,by have := i.isLt; omega⟩ := by
  by_cases first : i.val < 4
  · have shifted := target_shift (extend tail (fresh 0)) ⟨i.val,first⟩
    simp only [joinColumn,dif_pos first]
    rw [shifted]
    by_cases early : i.val+1 < 4
    · rw [dif_pos early]
      exact extend_low tail _ ⟨i.val+1,early⟩
    · have last : i.val+1 = 4 := by omega
      rw [dif_neg early]
      have top : (extend tail (fresh 0)).getLsbD (i.val+1) = fresh 0 := by rw [last,extend_high]
      rw [top]
      congr 1
      apply Fin.ext
      change 0 = i.val+1-4
      omega
  · simp only [joinColumn,dif_neg first,dif_neg (show ¬ i.val+1 < 4 by omega)]
    congr 1
    apply Fin.ext
    simp only [Fin.val_succ]
    omega

theorem slice_succ (tail : Tail) (fresh : Fin (height+1) → Bool) (row : Fin height) :
    slice (joinColumn tail fresh) row.succ =
      slice (joinColumn (target (extend tail (fresh 0))) (fun j => fresh j.succ)) row := by
  unfold slice
  congr 1
  funext j
  rw [joinColumn_shift]
  congr 1
  apply Fin.ext
  simp only [Fin.val_succ]
  omega

theorem profile_joinColumn (tail : Tail) (fresh : Fin height → Bool) :
    profile (joinColumn tail fresh) = trace height tail fresh := by
  induction height generalizing tail with
  | zero => funext i; exact Fin.elim0 i
  | succ height prior =>
    funext i
    cases i using Fin.cases with
    | zero =>
      change label (slice (joinColumn tail fresh) 0) = label (extend tail (fresh 0))
      rw [slice_head]
    | succ i =>
      let shifted := fun j : Fin height => fresh j.succ
      change label (slice (joinColumn tail fresh) i.succ) =
        trace height (target (extend tail (fresh 0))) shifted i
      rw [← prior (target (extend tail (fresh 0))) shifted]
      exact congrArg label (slice_succ tail fresh i)

theorem profile_image (tags : LocalDfaCode.Word 22 height) :
    (∃ port : Port height, profile port = tags) ↔ machine.accepts height start tags = true := by
  rw [accepts_iff_history]
  constructor
  · rintro ⟨port,rfl⟩
    obtain ⟨tail,fresh,rfl⟩ := joinColumn_surjective port
    exact ⟨tail,fresh,start_full _,(profile_joinColumn _ _).symm⟩
  · rintro ⟨tail,fresh,_,rfl⟩
    exact ⟨joinColumn tail fresh,profile_joinColumn _ _⟩

def measured (high : Bool) (port : Port height) (east : Int → Row 1) (row : Fin height) : Bool :=
  evolve (probeRule high) 2 (seed (ColumnProfile.stretch port (-2)) east) (2,(row.val : Int))

def eastSlice (east : Int → Row 1) (row : Fin height) : Window :=
  pack (fun j : Fin 5 => (window 2 east (row.val : Int) j).val.testBit 0)

theorem measured_exact (high : Bool) (port : Port height) (east : Int → Row 1) (row : Fin height) :
    measured high port east row = read high (slice port row) (eastSlice east row) := by
  have left : window 2 (ColumnProfile.stretch port (-2)) (row.val : Int) = bits (slice port row) := by
    rw [slice,bits_pack]
    funext j
    let index : Fin (height+4) := ⟨row.val+j.val,by have := row.isLt; have := j.isLt; omega⟩
    have address : (row.val : Int)-2+(j.val : Int) = -2+(index.val : Int) := by dsimp [index]; omega
    change ColumnProfile.stretch port (-2) ((row.val : Int)-2+(j.val : Int)) = port index
    rw [address]
    exact ColumnProfile.stretch_at port (-2) index
  have right : window 2 east (row.val : Int) = fun j => oneRow (bits (eastSlice east row) j) := by
    funext j
    rw [eastSlice,bits_pack,oneRow_bit]
  unfold measured read
  have checked := evaluate_exact (probeRule high) 2 (ColumnProfile.stretch port (-2)) east (row.val : Int) (0 : Fin 2)
  rw [left,right] at checked
  exact checked.symm

def eastWitness (row : Fin height) (word : Window) : Int → Row 1 :=
  fun y => oneRow (ColumnProfile.stretch (bits word) ((row.val : Int)-2) y)

theorem eastWitness_slice (row : Fin height) (word : Window) : eastSlice (eastWitness row word) row = word := by
  apply BitVec.eq_of_getLsbD_eq
  intro i inside
  have localBit := congrFun (bits_pack (fun j : Fin 5 =>
    (window 2 (eastWitness row word) (row.val : Int) j).val.testBit 0)) ⟨i,inside⟩
  change (eastSlice (eastWitness row word) row).getLsbD i = _ at localBit
  rw [localBit]
  have atRow := ColumnProfile.stretch_at (bits word) ((row.val : Int)-2) (⟨i,inside⟩ : Fin 5)
  change (oneRow (ColumnProfile.stretch (bits word) ((row.val : Int)-2) ((row.val : Int)-2+(i : Int)))).val.testBit 0 =
    word.getLsbD i
  rw [atRow]
  change (oneRow (bits word ⟨i,inside⟩)).val.testBit 0 = bits word ⟨i,inside⟩
  cases bits word ⟨i,inside⟩ <;> rfl

def finiteEast (east : Port height) : Int → Row 1 :=
  fun y => oneRow (ColumnProfile.stretch east (-2) y)

theorem finiteEast_slice (east : Port height) (row : Fin height) :
    eastSlice (finiteEast east) row = slice east row := by
  unfold eastSlice slice
  apply congrArg pack
  funext j
  let index : Fin (height+4) := ⟨row.val+j.val,by have := row.isLt; have := j.isLt; omega⟩
  have address : (row.val : Int)-2+(j.val : Int) = -2+(index.val : Int) := by dsimp [index]; omega
  change (oneRow (ColumnProfile.stretch east (-2) ((row.val : Int)-2+(j.val : Int)))).val.testBit 0 = east index
  rw [address,ColumnProfile.stretch_at]
  cases east index <;> decide

def sampleEast (height : Nat) (east : Int → Row 1) : Port height :=
  fun j => (east (-2+(j.val : Int))).val.testBit 0

theorem sampleEast_slice (east : Int → Row 1) (row : Fin height) :
    eastSlice east row = slice (sampleEast height east) row := by
  unfold eastSlice slice
  apply congrArg pack
  funext j
  have address : (row.val : Int)-2+(j.val : Int) = -2+((row.val+j.val : Nat) : Int) := by omega
  change (east ((row.val : Int)-2+(j.val : Int))).val.testBit 0 =
      (east (-2+((row.val+j.val : Nat) : Int))).val.testBit 0
  rw [address]

theorem profile_iff_observations (high : Bool) (a b : Port height) :
    profile a = profile b ↔ ∀ east row, measured high a east row = measured high b east row := by
  constructor
  · intro same east row
    rw [measured_exact,measured_exact]
    exact (local_code_iff high _ _).mpr (congrFun same row) _
  · intro same
    funext row
    apply (local_code_iff high _ _).mp
    intro word
    have tested := same (eastWitness row word) row
    rw [measured_exact,measured_exact,eastWitness_slice] at tested
    exact tested

def size (height : Nat) : Nat := machine.count height start

def encode (port : Port height) : Fin (size height) :=
  machine.encode height start ⟨profile port,(profile_image _).mp ⟨port,rfl⟩⟩

def decode (code : Fin (size height)) : LocalDfaCode.Word 22 height :=
  (machine.decode height start code).val

theorem decode_encode (port : Port height) : decode (encode port) = profile port :=
  congrArg Subtype.val (machine.decode_encode height start _)

theorem decode_image (code : Fin (size height)) : ∃ port : Port height, profile port = decode code :=
  (profile_image _).mpr (machine.decode height start code).property

theorem encode_eq_iff (a b : Port height) : encode a = encode b ↔ profile a = profile b := by
  constructor
  · intro same
    rw [← decode_encode a,← decode_encode b,same]
  · intro same
    unfold encode
    congr

/-- Finite row requests specify a common eastern continuation and one bit. -/
abbrev Request (height : Nat) := Fin height × Window × Bool

def acceptsRequest (high : Bool) (request : Request height) (port : Port height) : Prop :=
  read high (slice port request.1) request.2.1 = request.2.2

theorem request_exact (high : Bool) (request : Request height) (port : Port height) :
    acceptsRequest high request port ↔ measured high port (eastWitness request.1 request.2.1) request.1 =
      request.2.2 := by
  rw [measured_exact,eastWitness_slice]
  rfl

theorem exact_iff (high : Bool) {Code : Type} (code : Port height → Code) :
    ExactCutCode (acceptsRequest high) (acceptsRequest high) code ↔
      ∀ a b, code a = code b → profile a = profile b := by
  constructor
  · intro exact a b matching
    funext i
    apply (local_code_iff high _ _).mp
    intro word
    let l : Request height := (i,word,read high (slice a i) word)
    let r : Request height := (i,word,read high (slice b i) word)
    obtain ⟨port,first,last⟩ := (exact l r).mp ⟨a,b,rfl,rfl,matching⟩
    exact first.symm.trans last
  · intro keeps l r
    constructor
    · rintro ⟨a,b,left,right,same⟩
      have agree := (local_code_iff high _ _).mpr (congrFun (keeps a b same) r.1) r.2.1
      exact ⟨a,left,agree.trans right⟩
    · rintro ⟨port,left,right⟩
      exact ⟨port,port,left,right,rfl⟩

/-- The DFA count is the exact number of codes required for joins. -/
theorem exact_code_size (high : Bool) (height classes : Nat) :
    (∃ code : Port height → Fin classes, ExactCutCode (acceptsRequest high) (acceptsRequest high) code) ↔
      size height ≤ classes := by
  constructor
  · rintro ⟨code,valid⟩
    let witness (i : Fin (size height)) := Classical.choose (decode_image i)
    have witness_profile (i : Fin (size height)) : profile (witness i) = decode i :=
      Classical.choose_spec (decode_image i)
    apply exactCutCode_clique_lower _ _ code witness valid
    intro a b distinct
    have different : profile (witness a) ≠ profile (witness b) := by
      rw [witness_profile,witness_profile]
      intro same
      have dec : machine.decode height start a = machine.decode height start b := Subtype.ext same
      apply distinct
      rw [← machine.encode_decode height start a,← machine.encode_decode height start b,dec]
    obtain ⟨i,apart⟩ := Classical.not_forall.mp (fun agree => different (funext agree))
    obtain ⟨word,split⟩ := Classical.not_forall.mp (fun agree => apart ((local_code_iff high _ _).mp agree))
    apply Or.inl
    refine ⟨(i,word,read high (slice (witness a) i) word),
      (i,word,read high (slice (witness b) i) word),rfl,rfl,?_⟩
    rintro ⟨_,left,right⟩
    exact split (left.symm.trans right)
  · intro fits
    refine ⟨fun port => (encode port).castLE fits,(exact_iff high _).mpr ?_⟩
    intro a b same
    apply (encode_eq_iff a b).mp
    exact Fin.ext (congrArg (fun i : Fin classes => i.val) same)

end CVLab.CausalColumnSeam.ExteriorCut.OneColumnTwoStep
