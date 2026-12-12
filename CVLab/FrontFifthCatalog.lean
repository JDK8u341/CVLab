import CVLab.FrontFifthHistory
import CVLab.PeriodicPackedInterval
import CVLab.FrontLocalQuotient
import CVLab.QuietVerticalSignatureCount

namespace CVLab.FrontFifth.History

open PeriodicColumns PeriodicColumns.PackedFifthStrip

abbrev ShortCode := Σ count : Fin 7, EarlyRun count

/-- Keep the suffix count, since the outer line distinguishes different counts. -/
abbrev Signature := Fin 7 × Vector Response 7

def phaseOf (t : Nat) : Fin 4 := ⟨(t-28)%4,Nat.mod_lt _ (by decide)⟩

def baseAge (phase : Fin 4) : Nat := 28+phase.val

private def candidates : List ShortCode :=
  (List.finRange 7).flatMap fun count =>
    ⟨count,none⟩ :: (List.finRange (7-count.val)).flatMap fun right =>
      (List.finRange 15).map fun left => ⟨count,some (left,right)⟩

private theorem candidates_complete (code : ShortCode) : code ∈ candidates := by
  obtain ⟨count,run⟩ := code
  apply List.mem_flatMap.mpr
  refine ⟨count,mem_finRange count,?_⟩
  cases run with
  | none => exact List.mem_cons_self
  | some pair =>
    obtain ⟨left,right⟩ := pair
    apply List.mem_cons_of_mem
    exact List.mem_flatMap.mpr ⟨right,mem_finRange right,List.mem_map.mpr ⟨left,mem_finRange left,rfl⟩⟩

private def key (high : Bool) (t : Nat) (code : ShortCode) : Signature :=
  let values := code.2.signature high t
  (code.1,Vector.ofFn fun i => if h : i.val < 7-code.1.val then values[i.val] else blank)

private theorem key_at (high : Bool) (t : Nat) (code : ShortCode) (i : Nat) (within : i < 7-code.1.val) :
    (key high t code).2[i]'(by omega) = readRun high t i code.2 := by
  simp only [key,Vector.getElem_ofFn,EarlyRun.signature,dif_pos within]

private theorem key_reduce (high : Bool) {t : Nat} (late : 28 ≤ t) (code : ShortCode) :
    key high t code = key high (baseAge (phaseOf t)) code := by
  unfold key
  rw [code.2.signature_reduce high late]
  rfl

private abbrev PackedRows := Vector (PackedSixth 64) 21

private def replayWidth (high : Bool) (phase : Fin 4) (width : Fin 21) : PackedSixth 64 :=
  let age := baseAge phase
  packedIntervalReplay high 64 (2*age-21+width.val) age

/-- The 105 possible endpoint pairs reuse the 21 possible widths. -/
private def rows (high : Bool) (phase : Fin 4) : PackedRows :=
  Vector.ofFn (replayWidth high phase)

private def widthIndex {count : Fin 7} (left : Fin 15) (right : Fin (7-count.val)) : Fin 21 :=
  ⟨14+right.val-left.val,by have := left.isLt; have := right.isLt; omega⟩

private def packedKey (phase : Fin 4) (lookup : Fin 21 → PackedSixth 64) : ShortCode → Signature
  | ⟨count,none⟩ => (count,Vector.replicate 7 blank)
  | ⟨count,some (left,right)⟩ =>
    let board := lookup (widthIndex left right)
    (count,Vector.ofFn fun i => if i.val < 7-count.val then
      readColumn (board.read (baseAge phase+i.val-left.val)).outer else blank)

private theorem packedKey_exact (high : Bool) (phase : Fin 4) (lookup : Fin 21 → PackedSixth 64)
    (correct : ∀ w, lookup w = replayWidth high phase w) (code : ShortCode) :
    packedKey phase lookup code = key high (baseAge phase) code := by
  obtain ⟨count,run⟩ := code
  cases run with
  | none =>
    refine Prod.ext rfl ?_
    apply Vector.ext
    intro i within
    simp [packedKey,key,EarlyRun.signature,readRun]
  | some pair =>
    obtain ⟨left,right⟩ := pair
    let age := baseAge phase
    let width := 2*age-21+(widthIndex left right).val
    let lo := (left.val : Int)-2*(age : Int)
    let hi := (right.val : Int)-8
    have ageBound : 28 ≤ age ∧ age ≤ 31 := by
      have := phase.isLt
      dsimp [age,baseAge]
      omega
    have leftBound := left.isLt
    have rightBound := right.isLt
    have bound : width ≤ 64 := by dsimp [width,widthIndex]; omega
    have last : lo+(width : Int)-1 = hi := by dsimp [lo,hi,width,widthIndex]; omega
    refine Prod.ext rfl ?_
    apply Vector.ext
    intro i within
    by_cases active : i < 7-count.val
    · let j : Fin 64 := ⟨age+i-left.val,by omega⟩
      let x : Int := (i : Int)-age
      have coordinate : lo+(j.val : Int) = x := by dsimp [lo,j,x]; omega
      have inside : lo ≤ x ∧ x ≤ hi := by dsimp [lo,hi,x]; omega
      have replay := packedIntervalReplay_exact high lo 64 width age bound j
      rw [last,coordinate] at replay
      have physical : readColumn ((fifthReplay (planarRule high) (liveInterval lo hi) age).column x) =
          Obs high age x (liveInterval lo hi) := by
        rw [← fifthCone_exact,readColumn_exact]
      have same := (congrArg readColumn replay).trans
        (physical.trans (isolated_read high age lo hi x inside (by omega)))
      rw [key_at high (baseAge phase) ⟨count,some (left,right)⟩ i active]
      simp only [packedKey,correct,replayWidth,Vector.getElem_ofFn,if_pos active,readRun]
      change readColumn ((packedIntervalReplay high 64 width age).read j.val).outer =
        if lo ≤ x ∧ x ≤ hi then _ else blank
      rw [if_pos inside]
      exact same
    · simp only [packedKey,key,Vector.getElem_ofFn,if_neg active,dif_neg active]

/-- These are the only finite tables used by the large-age quotient. -/
def catalog (high : Bool) (phase : Fin 4) : List Signature :=
  let packed := rows high phase
  (candidates.map (packedKey phase (fun w => packed[w.val]))).eraseDups

private theorem catalog_member (high : Bool) (phase : Fin 4) (name : Signature) :
    name ∈ catalog high phase ↔ ∃ c : ShortCode, key high (baseAge phase) c = name := by
  have lookupExact (w : Fin 21) : (rows high phase)[w.val] = replayWidth high phase w := by
    simp only [rows,Vector.getElem_ofFn]
  simp only [catalog,List.eraseDups,eraseDupsLoop_member,List.not_mem_nil,or_false,List.mem_map,
    packedKey_exact high phase _ lookupExact]
  exact ⟨fun ⟨c,_,eq⟩ => ⟨c,eq⟩,fun ⟨c,eq⟩ => ⟨c,candidates_complete c,eq⟩⟩

private theorem catalog_distinct (high : Bool) (phase : Fin 4) : (catalog high phase).Nodup :=
  eraseDupsLoop_distinct _ [] List.Pairwise.nil

def correction (high : Bool) (phase : Fin 4) : Nat :=
  if high then (#v[30,38,22,29] : Vector Nat 4)[phase.val]
  else (#v[33,43,56,54] : Vector Nat 4)[phase.val]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem catalog_size (high : Bool) (phase : Fin 4) :
    (catalog high phase).length = 6+correction high phase := by
  have val := phase.isLt
  have options : phase.val = 0 ∨ phase.val = 1 ∨ phase.val = 2 ∨ phase.val = 3 := by omega
  rcases options with h | h | h | h
  · have eq : phase = 0 := Fin.ext h
    subst phase
    cases high <;> decide +kernel
  · have eq : phase = 1 := Fin.ext h
    subst phase
    cases high <;> decide +kernel
  · have eq : phase = 2 := Fin.ext h
    subst phase
    cases high <;> decide +kernel
  · have eq : phase = 3 := Fin.ext h
    subst phase
    cases high <;> decide +kernel

/-- Compile the finite catalog once. Encoders and decoders reuse the
    vector in this certificate. -/
structure Compiled (high : Bool) (phase : Fin 4) where
  entries : Vector Signature (6+correction high phase)
  contents : entries.toList = catalog high phase

def Compiled.prepare (high : Bool) (phase : Fin 4) : Compiled high phase :=
  let keys := catalog high phase
  ⟨⟨keys.toArray,by simpa only [List.size_toArray] using catalog_size high phase⟩,
    List.toList_toArray⟩

abbrev CompactCode (high : Bool) (t : Nat) :=
  Sum (Fin (2*t-6)) (Fin (6+correction high (phaseOf t)))

private def Compiled.entry (compiled : Compiled high phase) (i : Fin (6+correction high phase)) : Signature :=
  compiled.entries[i.val]

private theorem Compiled.entry_injective (compiled : Compiled high phase) {a b : Fin (6+correction high phase)}
    (same : compiled.entry a = compiled.entry b) : a = b := by
  have distinct : compiled.entries.toList.Nodup := compiled.contents.symm ▸ catalog_distinct high phase
  have earlier (i j : Fin (6+correction high phase)) (lt : i.val < j.val) :
      compiled.entry i ≠ compiled.entry j := by
    have notEq := List.pairwise_iff_getElem.mp distinct i.val j.val
      (by simpa only [Vector.length_toList] using i.isLt)
      (by simpa only [Vector.length_toList] using j.isLt) lt
    simpa only [Compiled.entry,Vector.getElem_toList] using notEq
  apply Fin.ext
  by_cases lt : a.val < b.val
  · exact False.elim (earlier a b lt same)
  · by_cases gt : b.val < a.val
    · exact False.elim (earlier b a gt same.symm)
    · omega

/-- Each rule and phase uses one of eight fixed replay tables. -/
private def cachedRows (high : Bool) (phase : Fin 4) : PackedRows :=
  if high then (#v[rows true 0, rows true 1, rows true 2, rows true 3])[phase.val]
  else (#v[rows false 0, rows false 1, rows false 2, rows false 3])[phase.val]

private theorem cachedRows_at (high : Bool) (phase : Fin 4) (w : Fin 21) :
    (cachedRows high phase)[w.val] = replayWidth high phase w := by
  have same : cachedRows high phase = rows high phase := by
    have phases : phase = 0 ∨ phase = 1 ∨ phase = 2 ∨ phase = 3 := by revert phase; decide
    rcases phases with rfl | rfl | rfl | rfl <;> cases high <;> rfl
  rw [same]
  exact Vector.getElem_ofFn ..

private def cachedKey (high : Bool) (phase : Fin 4) (code : ShortCode) : Signature :=
  let table := cachedRows high phase
  packedKey phase (fun w => table[w.val]) code

private theorem cachedKey_exact (high : Bool) (phase : Fin 4) (code : ShortCode) :
    cachedKey high phase code = key high (baseAge phase) code :=
  packedKey_exact high phase _ (cachedRows_at high phase) code

private theorem Compiled.listed (compiled : Compiled high phase) (c : ShortCode) :
    cachedKey high phase c ∈ compiled.entries.toList := by
  rw [cachedKey_exact,compiled.contents,catalog_member]
  exact ⟨c,rfl⟩

def Compiled.index (compiled : Compiled high phase) (short : ShortCode) :
    Fin (6+correction high phase) :=
  ⟨compiled.entries.toList.idxOf (cachedKey high phase short),by
    simpa only [Vector.length_toList] using List.idxOf_lt_length (compiled.listed short)⟩

def Compiled.compress (compiled : Compiled high (phaseOf t)) : Code t → CompactCode high t
  | .inl long => .inl long
  | .inr short => .inr (compiled.index short)

private theorem Compiled.entry_index (compiled : Compiled high phase) (short : ShortCode) :
    compiled.entry (compiled.index short) = key high (baseAge phase) short := by
  have found := FiniteContextQuotient.getElem_idxOf compiled.entries.toList _ (compiled.listed short)
  simpa only [Compiled.entry,Compiled.index,Vector.getElem_toList,cachedKey_exact]
    using found

def Compiled.encode (compiled : Compiled high (phaseOf t)) (past : Int → Bool) : CompactCode high t :=
  compiled.compress (History.encode t past)

private def decodeEntry (high : Bool) (t : Nat) (name : Signature)
    (future : Int → Bool) (offset : Nat) : Response :=
  if h : offset < 7-name.1.val then name.2[offset]'(by omega)
  else History.decode high t (.inr ⟨name.1,none⟩) future offset

def Compiled.decode (compiled : Compiled high (phaseOf t)) (code : CompactCode high t)
    (future : Int → Bool) (offset : Nat) : Response :=
  match code with
  | .inl long => History.decode high t (.inl long) future offset
  | .inr label => decodeEntry high t (compiled.entry label) future offset

theorem Compiled.decode_compress (compiled : Compiled high (phaseOf t)) (late : 28 ≤ t)
    (c : Code t) (future : Int → Bool) (offset : Nat) :
    compiled.decode (compiled.compress c) future offset = History.decode high t c future offset := by
  cases c with
  | inl a => rfl
  | inr a =>
    change decodeEntry high t (compiled.entry (compiled.index a)) future offset =
        History.decode high t (.inr a) future offset
    rw [compiled.entry_index,← key_reduce high late a]
    obtain ⟨count,run⟩ := a
    by_cases active : offset < 7-count.val
    · simp only [decodeEntry,dif_pos (show offset < 7-(key high t ⟨count,run⟩).1.val from active),
        key_at high t ⟨count,run⟩ offset active,History.decode,if_pos active]
    · simp only [decodeEntry,key,History.decode,dif_neg active,if_neg active]

theorem Compiled.exact (compiled : Compiled high (phaseOf t)) (late : 28 ≤ t) :
    Correct high t compiled.encode compiled.decode := by
  intro past future offset
  exact (compiled.decode_compress late _ future offset).trans
    (scheme_exact high (by omega) past future offset)

private theorem Compiled.entry_has_source (compiled : Compiled high phase)
    (i : Fin (6+correction high phase)) :
    ∃ c : ShortCode, key high (baseAge phase) c = compiled.entry i := by
  apply (catalog_member high phase _).mp
  rw [← compiled.contents]
  exact List.mem_iff_getElem.mpr ⟨i.val,by simpa only [Vector.length_toList] using i.isLt,
    by simp only [Compiled.entry,Vector.getElem_toList]⟩

private def Compiled.findSource (compiled : Compiled high phase)
    (i : Fin (6+correction high phase)) : Option ShortCode :=
  let packed := rows high phase
  candidates.find? fun c => packedKey phase (fun w => packed[w.val]) c == compiled.entry i

private theorem Compiled.findSource_exact (compiled : Compiled high phase)
    (i : Fin (6+correction high phase)) :
    compiled.findSource i = candidates.find? fun c => key high (baseAge phase) c == compiled.entry i := by
  have rowExact (w : Fin 21) : (rows high phase)[w.val] = replayWidth high phase w := by
    simp only [rows,Vector.getElem_ofFn]
  simp only [Compiled.findSource,packedKey_exact high phase _ rowExact]

private theorem Compiled.findSource_present (compiled : Compiled high phase)
    (i : Fin (6+correction high phase)) : (compiled.findSource i).isSome := by
  obtain ⟨c,exactKey⟩ := compiled.entry_has_source i
  rw [compiled.findSource_exact,List.find?_isSome]
  exact ⟨c,candidates_complete c,beq_iff_eq.mpr exactKey⟩

private def Compiled.source (compiled : Compiled high phase)
    (i : Fin (6+correction high phase)) : ShortCode :=
  (compiled.findSource i).get (compiled.findSource_present i)

private theorem Compiled.source_exact (compiled : Compiled high phase)
    (i : Fin (6+correction high phase)) :
    key high (baseAge phase) (compiled.source i) = compiled.entry i := by
  have found : compiled.findSource i = some (compiled.source i) :=
    (Option.some_get (compiled.findSource_present i)).symm
  rw [compiled.findSource_exact] at found
  have hit := List.find?_some (p := fun c => key high (baseAge phase) c == compiled.entry i) found
  exact beq_iff_eq.mp hit

/-- Recover a sparse physical witness with at most two live intervals. -/
def Compiled.expand (compiled : Compiled high (phaseOf t)) :
    CompactCode high t → Code t
  | .inl long => .inl long
  | .inr i => .inr (compiled.source i)

theorem Compiled.compress_expand (compiled : Compiled high (phaseOf t)) (c : CompactCode high t) :
    compiled.compress (compiled.expand c) = c := by
  cases c with
  | inl a => rfl
  | inr i =>
    apply congrArg Sum.inr
    apply compiled.entry_injective
    change compiled.entry (compiled.index (compiled.source i)) = compiled.entry i
    rw [compiled.entry_index,compiled.source_exact]

theorem Compiled.expand_exact (compiled : Compiled high (phaseOf t)) (late : 28 ≤ t)
    (c : CompactCode high t) (future : Int → Bool) (offset : Nat) :
    compiled.decode c future offset =
      Obs high t ((offset : Int)-t) (FrontPair.join ((compiled.expand c).representative t) future) := by
  have answer := compiled.decode_compress late (compiled.expand c) future offset
  rw [compiled.compress_expand c] at answer
  exact answer.trans ((compiled.expand c).representative_exact (by omega) high future offset)

private theorem Compiled.source_count (compiled : Compiled high phase)
    (i : Fin (6+correction high phase)) : (compiled.source i).1 = (compiled.entry i).1 :=
  congrArg Prod.fst (compiled.source_exact i)

theorem Compiled.observational_injective (compiled : Compiled high (phaseOf t)) (late : 28 ≤ t)
    {a b : CompactCode high t}
    (same : Equivalent high t ((compiled.expand a).representative t) ((compiled.expand b).representative t)) :
    a = b := by
  have late' : 12 ≤ t := by omega
  have aFit := (compiled.expand a).representative_fits late'
  have bFit := (compiled.expand b).representative_fits late'
  have count := congrArg Fin.val ((equivalent_iff high late' aFit bFit).mp same).1
  have answers (i : Nat) : compiled.decode a blankFuture i = compiled.decode b blankFuture i :=
    (compiled.expand_exact late a blankFuture i).trans
      ((same blankFuture i).trans (compiled.expand_exact late b blankFuture i).symm)
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      change a.val+7 = b.val+7 at count
      exact congrArg Sum.inl (Fin.ext (by omega))
    | inr b =>
      change a.val+7 = (compiled.source b).1.val at count
      have fit := (compiled.source b).1.isLt
      omega
  | inr a =>
    cases b with
    | inl b =>
      change (compiled.source a).1.val = b.val+7 at count
      have fit := (compiled.source a).1.isLt
      omega
    | inr b =>
      change (compiled.source a).1.val = (compiled.source b).1.val at count
      rw [compiled.source_count,compiled.source_count] at count
      apply congrArg Sum.inr
      apply compiled.entry_injective
      apply Prod.ext (Fin.ext count)
      apply Vector.ext
      intro i fit
      by_cases active : i < 7-(compiled.entry a).1.val
      · have active' : i < 7-(compiled.entry b).1.val := by omega
        simpa only [Compiled.decode,decodeEntry,dif_pos active,dif_pos active'] using answers i
      · have padding (label : Fin (6+correction high (phaseOf t)))
            (beyond : ¬ i < 7-(compiled.entry label).1.val) : (compiled.entry label).2[i] = blank := by
          have needed : ¬ i < 7-(compiled.source label).1.val := by rwa [compiled.source_count]
          rw [← compiled.source_exact]
          simp only [key,Vector.getElem_ofFn,dif_neg needed]
        rw [padding a active,padding b (by omega)]

theorem Compiled.equivalent_encode (compiled : Compiled high (phaseOf t)) (late : 28 ≤ t)
    (past : Int → Bool) : Equivalent high t ((compiled.expand (compiled.encode past)).representative t) past := by
  intro future offset
  exact (compiled.expand_exact late _ future offset).symm.trans (compiled.exact late past future offset)

theorem Compiled.encode_eq_iff (compiled : Compiled high (phaseOf t)) (late : 28 ≤ t)
    (a b : Int → Bool) : compiled.encode a = compiled.encode b ↔ Equivalent high t a b := by
  constructor
  · intro eq future offset
    rw [← compiled.exact late a future offset,← compiled.exact late b future offset,eq]
  · intro same
    apply compiled.observational_injective late
    intro future offset
    exact (compiled.equivalent_encode late a future offset).trans
      ((same future offset).trans (compiled.equivalent_encode late b future offset).symm)

theorem Compiled.lower (compiled : Compiled high (phaseOf t)) (late : 28 ≤ t)
    (encode : (Int → Bool) → α) (decode : α → (Int → Bool) → Nat → Response)
    (valid : Correct high t encode decode) :
    ∃ embed : CompactCode high t → α, ∀ a b, embed a = embed b → a = b := by
  let rep := fun c => (compiled.expand c).representative t
  refine ⟨fun c => encode (rep c),?_⟩
  intro a b same
  change encode (rep a) = encode (rep b) at same
  apply compiled.observational_injective late
  intro future offset
  rw [← valid (rep a) future offset,← valid (rep b) future offset,same]

def minimumCount (high : Bool) (t : Nat) : Nat := 2*t+correction high (phaseOf t)

private theorem count_sum (high : Bool) {t : Nat} (late : 28 ≤ t) :
    (2*t-6)+(6+correction high (phaseOf t)) = minimumCount high t := by
  unfold minimumCount
  omega

def number (high : Bool) {t : Nat} (late : 28 ≤ t) : CompactCode high t → Fin (minimumCount high t)
  | .inl long => Fin.cast (count_sum high late) (Fin.castAdd _ long)
  | .inr short => Fin.cast (count_sum high late) (Fin.natAdd _ short)

def fromNumber (high : Bool) {t : Nat} (late : 28 ≤ t) (i : Fin (minimumCount high t)) :
    CompactCode high t :=
  Fin.addCases Sum.inl Sum.inr (Fin.cast (count_sum high late).symm i)

theorem fromNumber_number (high : Bool) {t : Nat} (late : 28 ≤ t) (c : CompactCode high t) :
    fromNumber high late (number high late c) = c := by
  cases c <;> simp only [number,fromNumber,Fin.cast_trans,Fin.cast_refl,id_eq,Fin.addCases_left,Fin.addCases_right]

theorem number_fromNumber (high : Bool) {t : Nat} (late : 28 ≤ t) (i : Fin (minimumCount high t)) :
    number high late (fromNumber high late i) = i := by
  have cases (p : Fin ((2*t-6)+(6+correction high (phaseOf t)))) :
      number high late (Fin.addCases Sum.inl Sum.inr p) = Fin.cast (count_sum high late) p := by
    induction p using Fin.addCases
    · simp only [Fin.addCases_left,number]
    · simp only [Fin.addCases_right,number]
  unfold fromNumber
  rw [cases,Fin.cast_trans]
  rfl

/-- Exact number of reachable continuation classes for both rules at
    every age at least 28. -/
theorem minimum (high : Bool) {t : Nat} (late : 28 ≤ t) :
    FrontLocalQuotient.Minimum high true t (minimumCount high t) := by
  let compiled := Compiled.prepare high (phaseOf t)
  constructor
  · refine ⟨fun row => number high late (compiled.encode row),
      fun i future offset => compiled.decode (fromNumber high late i) future offset,?_⟩
    intro past future offset
    change compiled.decode (fromNumber high late (number high late (compiled.encode past))) future offset = _
    rw [fromNumber_number]
    exact compiled.exact late past future offset
  · intro α encode decode valid
    obtain ⟨embed,inj⟩ := compiled.lower late encode decode (fun past future i => valid past future i)
    refine ⟨fun i => embed (fromNumber high late i),?_⟩
    intro a b same
    have eq := congrArg (number high late) (inj _ _ same)
    simpa only [number_fromNumber] using eq

end CVLab.FrontFifth.History
