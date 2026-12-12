import CVLab.FrontSixthCatalogData

namespace CVLab.FrontSixth.History

open FrontFifth.History (ShortCode phaseOf baseAge blankFuture)

abbrev Correct (high : Bool) (t : Nat) (encode : (Int → Bool) → α)
    (decode : α → (Int → Bool) → Nat → Response) : Prop :=
  ∀ past future offset, decode (encode past) future offset =
    Obs high t ((offset : Int)-t) (FrontPair.join past future)

/-- Compile the finite catalog once. Encoders and decoders reuse the
    vector in this certificate. -/
structure Compiled (high : Bool) (phase : Fin 4) where
  entries : Vector Signature (shortCount high phase)
  contents : entries.toList = catalog high phase

def Compiled.prepare (high : Bool) (phase : Fin 4) : Compiled high phase :=
  let keys := catalog high phase
  ⟨⟨keys.toArray,by simpa only [List.size_toArray] using catalog_size high phase⟩,
    List.toList_toArray⟩

abbrev CompactCode (high : Bool) (t : Nat) :=
  Sum (Fin (2*t-6)) (Fin (shortCount high (phaseOf t)))

theorem Compiled.unique (a b : Compiled high phase) : a = b := by
  have entries : a.entries = b.entries := Vector.toList_inj.mp (a.contents.trans b.contents.symm)
  cases a
  cases b
  cases entries
  rfl

def Compiled.entry (compiled : Compiled high phase) (i : Fin (shortCount high phase)) : Signature :=
  compiled.entries[i.val]

theorem Compiled.entry_injective (compiled : Compiled high phase) {a b : Fin (shortCount high phase)}
    (same : compiled.entry a = compiled.entry b) : a = b := by
  have distinct : compiled.entries.toList.Nodup := compiled.contents.symm ▸ catalog_distinct high phase
  have earlier (i j : Fin (shortCount high phase)) (lt : i.val < j.val) :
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
private def cachedRows (high : Bool) (phase : Fin 4) : Vector (PeriodicColumns.PackedSixth 96) 21 :=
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
    Fin (shortCount high phase) :=
  ⟨compiled.entries.toList.idxOf (cachedKey high phase short),by
    simpa only [Vector.length_toList] using List.idxOf_lt_length (compiled.listed short)⟩

def Compiled.compress (compiled : Compiled high (phaseOf t)) : Code t → CompactCode high t
  | .inl long => .inl long
  | .inr short => .inr (compiled.index short)

theorem Compiled.entry_index (compiled : Compiled high phase) (short : ShortCode) :
    compiled.entry (compiled.index short) = key high (baseAge phase) short := by
  have found := FiniteContextQuotient.getElem_idxOf compiled.entries.toList _ (compiled.listed short)
  simpa only [Compiled.entry,Compiled.index,Vector.getElem_toList,cachedKey_exact]
    using found

def Compiled.encode (compiled : Compiled high (phaseOf t)) (past : Int → Bool) : CompactCode high t :=
  compiled.compress (History.encode t past)

private def decodeEntry (high : Bool) (t : Nat) (late : 60 ≤ t) (name : Signature)
    (future : Int → Bool) (offset : Nat) : Response :=
  if h : offset < 7-name.1.val then name.2[offset]'(by omega)
  else History.decode high t late (.inr ⟨name.1,none⟩) future offset

def Compiled.decode (compiled : Compiled high (phaseOf t)) (late : 60 ≤ t) (code : CompactCode high t)
    (future : Int → Bool) (offset : Nat) : Response :=
  match code with
  | .inl long => History.decode high t late (.inl long) future offset
  | .inr label => decodeEntry high t late (compiled.entry label) future offset

theorem Compiled.decode_compress (compiled : Compiled high (phaseOf t)) (late : 60 ≤ t)
    (c : Code t) (future : Int → Bool) (offset : Nat) :
    compiled.decode late (compiled.compress c) future offset = History.decode high t late c future offset := by
  cases c with
  | inl a => rfl
  | inr a =>
    change decodeEntry high t late (compiled.entry (compiled.index a)) future offset = _
    rw [compiled.entry_index,← key_reduce high (by omega) a]
    obtain ⟨count,run⟩ := a
    by_cases active : offset < 7-count.val
    · simp only [decodeEntry,dif_pos (show offset < 7-(key high t ⟨count,run⟩).1.val from active),
        key_at high t ⟨count,run⟩ offset active,History.decode,FrontFifth.History.decode,if_pos active,
        signature,Vector.getElem_ofFn]
    · simp only [decodeEntry,key,History.decode,FrontFifth.History.decode,dif_neg active,if_neg active]

theorem Compiled.exact (compiled : Compiled high (phaseOf t)) (late : 60 ≤ t) :
    Correct high t compiled.encode (compiled.decode late) := by
  intro past future offset
  exact (compiled.decode_compress late _ future offset).trans
    (exact_decode high late past future offset)

private theorem Compiled.entry_has_source (compiled : Compiled high phase)
    (i : Fin (shortCount high phase)) :
    ∃ c : ShortCode, key high (baseAge phase) c = compiled.entry i := by
  apply (catalog_member high phase _).mp
  rw [← compiled.contents]
  exact List.mem_iff_getElem.mpr ⟨i.val,by simpa only [Vector.length_toList] using i.isLt,
    by simp only [Compiled.entry,Vector.getElem_toList]⟩

private def Compiled.findSource (compiled : Compiled high phase) (lookup : Fin 21 → PeriodicColumns.PackedSixth 96)
    (i : Fin (shortCount high phase)) : Option ShortCode :=
  candidates.find? fun c => packedKey phase lookup c == compiled.entry i

private theorem Compiled.findSource_exact (compiled : Compiled high phase)
    (lookup : Fin 21 → PeriodicColumns.PackedSixth 96) (correct : ∀ w, lookup w = replayWidth high phase w)
    (i : Fin (shortCount high phase)) :
    compiled.findSource lookup i = candidates.find? fun c => key high (baseAge phase) c == compiled.entry i := by
  simp only [Compiled.findSource,packedKey_exact high phase lookup correct]

private theorem Compiled.findSource_present (compiled : Compiled high phase)
    (lookup : Fin 21 → PeriodicColumns.PackedSixth 96) (correct : ∀ w, lookup w = replayWidth high phase w)
    (i : Fin (shortCount high phase)) : (compiled.findSource lookup i).isSome := by
  obtain ⟨c,exactKey⟩ := compiled.entry_has_source i
  rw [compiled.findSource_exact lookup correct,List.find?_isSome]
  exact ⟨c,candidates_complete c,beq_iff_eq.mpr exactKey⟩

private def Compiled.sourceWith (compiled : Compiled high phase)
    (lookup : Fin 21 → PeriodicColumns.PackedSixth 96) (correct : ∀ w, lookup w = replayWidth high phase w)
    (i : Fin (shortCount high phase)) : ShortCode :=
  (compiled.findSource lookup i).get (compiled.findSource_present lookup correct i)

private def Compiled.source (compiled : Compiled high phase)
    (i : Fin (shortCount high phase)) : ShortCode :=
  let packed := cachedRows high phase
  compiled.sourceWith (fun w => packed[w.val]) (cachedRows_at high phase) i

private theorem Compiled.source_exact (compiled : Compiled high phase)
    (i : Fin (shortCount high phase)) :
    key high (baseAge phase) (compiled.source i) = compiled.entry i := by
  let lookup := fun w : Fin 21 => (cachedRows high phase)[w.val]
  have found : compiled.findSource lookup i = some (compiled.source i) :=
    (Option.some_get (compiled.findSource_present lookup (cachedRows_at high phase) i)).symm
  rw [compiled.findSource_exact lookup (cachedRows_at high phase)] at found
  have hit := List.find?_some (p := fun c => key high (baseAge phase) c == compiled.entry i) found
  exact beq_iff_eq.mp hit

/-- Recover a sparse physical witness with at most two live intervals. -/
def Compiled.expand (compiled : Compiled high (phaseOf t)) :
    CompactCode high t → Code t
  | .inl long => .inl long
  | .inr i => .inr (compiled.source i)

/-- The raw representative of a short name depends only on the catalog phase. -/
def Compiled.shortWitness (compiled : Compiled high phase) (i : Fin (shortCount high phase)) : ShortCode :=
  compiled.source i

theorem Compiled.expand_short (compiled : Compiled high (phaseOf t))
    (i : Fin (shortCount high (phaseOf t))) :
    (compiled.expand (.inr i) : Code t) = .inr (compiled.shortWitness i) :=
  rfl

/-- Prepare witnesses with one shared width replay per catalog. -/
def Compiled.witnesses (compiled : Compiled high (phaseOf t)) :
    Vector (Code t) (shortCount high (phaseOf t)) :=
  let packed := cachedRows high (phaseOf t)
  Vector.ofFn fun i => .inr (compiled.sourceWith (fun w => packed[w.val]) (cachedRows_at high (phaseOf t)) i)

theorem Compiled.witnesses_exact (compiled : Compiled high (phaseOf t))
    (i : Fin (shortCount high (phaseOf t))) : compiled.witnesses[i.val] = compiled.expand (.inr i) := by
  simp only [Compiled.witnesses,Vector.getElem_ofFn]
  rfl

theorem Compiled.compress_expand (compiled : Compiled high (phaseOf t)) (c : CompactCode high t) :
    compiled.compress (compiled.expand c) = c := by
  cases c with
  | inl a => rfl
  | inr i =>
    apply congrArg Sum.inr
    apply compiled.entry_injective
    change compiled.entry (compiled.index (compiled.source i)) = compiled.entry i
    rw [compiled.entry_index,compiled.source_exact]

theorem Compiled.expand_exact (compiled : Compiled high (phaseOf t)) (late : 60 ≤ t)
    (c : CompactCode high t) (future : Int → Bool) (offset : Nat) :
    compiled.decode late c future offset =
      Obs high t ((offset : Int)-t) (FrontPair.join ((compiled.expand c).representative t) future) := by
  have answer := compiled.decode_compress late (compiled.expand c) future offset
  rw [compiled.compress_expand c] at answer
  exact answer.trans (representative_exact high late (compiled.expand c) future offset)

private theorem Compiled.source_count (compiled : Compiled high phase)
    (i : Fin (shortCount high phase)) : (compiled.source i).1 = (compiled.entry i).1 :=
  congrArg Prod.fst (compiled.source_exact i)

theorem Compiled.observational_injective (compiled : Compiled high (phaseOf t)) (late : 60 ≤ t)
    {a b : CompactCode high t}
    (same : Equivalent high t ((compiled.expand a).representative t) ((compiled.expand b).representative t)) :
    a = b := by
  have late' : 12 ≤ t := by omega
  have aFit := (compiled.expand a).representative_fits late'
  have bFit := (compiled.expand b).representative_fits late'
  have count := congrArg Fin.val ((equivalent_iff high late aFit bFit).mp same).1
  have answers (i : Nat) : compiled.decode late a blankFuture i = compiled.decode late b blankFuture i :=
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
      · have padding (label : Fin (shortCount high (phaseOf t)))
            (beyond : ¬ i < 7-(compiled.entry label).1.val) : (compiled.entry label).2[i] = blank := by
          have needed : ¬ i < 7-(compiled.source label).1.val := by rwa [compiled.source_count]
          rw [← compiled.source_exact]
          simp only [key,Vector.getElem_ofFn,dif_neg needed]
        rw [padding a active,padding b (by omega)]

theorem Compiled.equivalent_encode (compiled : Compiled high (phaseOf t)) (late : 60 ≤ t)
    (past : Int → Bool) : Equivalent high t ((compiled.expand (compiled.encode past)).representative t) past := by
  intro future offset
  exact (compiled.expand_exact late _ future offset).symm.trans (compiled.exact late past future offset)

theorem Compiled.encode_eq_iff (compiled : Compiled high (phaseOf t)) (late : 60 ≤ t)
    (a b : Int → Bool) : compiled.encode a = compiled.encode b ↔ Equivalent high t a b := by
  constructor
  · intro eq future offset
    rw [← compiled.exact late a future offset,← compiled.exact late b future offset,eq]
  · intro same
    apply compiled.observational_injective late
    intro future offset
    exact (compiled.equivalent_encode late a future offset).trans
      ((same future offset).trans (compiled.equivalent_encode late b future offset).symm)

theorem Compiled.lower (compiled : Compiled high (phaseOf t)) (late : 60 ≤ t)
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

/-- Forget the sixth line by projecting the sparse witness into the
    previously verified five-line catalog. -/
def Compiled.forget (compiled : Compiled high (phaseOf t))
    (five : FrontFifth.History.Compiled high (phaseOf t)) (code : CompactCode high t) :
    FrontFifth.History.CompactCode high t :=
  five.compress (compiled.expand code)

theorem Compiled.forget_decode (compiled : Compiled high (phaseOf t))
    (five : FrontFifth.History.Compiled high (phaseOf t)) (late : 60 ≤ t) (code : CompactCode high t)
    (future : Int → Bool) (offset : Nat) :
    five.decode (compiled.forget five code) future offset = (compiled.decode late code future offset).1 := by
  have projection := congrArg Prod.fst
    (compiled.decode_compress late (compiled.expand code) future offset)
  rw [compiled.compress_expand] at projection
  exact (five.decode_compress (by omega) _ future offset).trans projection.symm

theorem Compiled.forget_encode (compiled : Compiled high (phaseOf t))
    (five : FrontFifth.History.Compiled high (phaseOf t)) (late : 60 ≤ t) (past : Int → Bool) :
    compiled.forget five (compiled.encode past) = five.encode past := by
  apply five.observational_injective (by omega)
  intro future offset
  rw [← five.expand_exact (by omega),← five.expand_exact (by omega),compiled.forget_decode five late]
  exact (congrArg Prod.fst (compiled.exact late past future offset)).trans
    (five.exact (by omega) past future offset).symm

theorem Compiled.forget_surjective (compiled : Compiled high (phaseOf t))
    (five : FrontFifth.History.Compiled high (phaseOf t)) (late : 60 ≤ t)
    (code : FrontFifth.History.CompactCode high t) : ∃ c, compiled.forget five c = code := by
  let row := (five.expand code).representative t
  refine ⟨compiled.encode row,?_⟩
  rw [compiled.forget_encode five late]
  apply five.observational_injective (by omega)
  exact five.equivalent_encode (by omega) row

def minimumCount (high : Bool) (t : Nat) : Nat := (2*t-6)+shortCount high (phaseOf t)

def correction (high : Bool) (phase : Fin 4) : Nat :=
  if high then (#v[57,70,60,48] : Vector Nat 4)[phase.val]
  else (#v[60,78,92,80] : Vector Nat 4)[phase.val]

theorem minimumCount_phase (high : Bool) {t : Nat} (late : 60 ≤ t) :
    minimumCount high t = 2*t+correction high ⟨t%4,Nat.mod_lt _ (by decide)⟩ := by
  have phase : phaseOf t = (⟨t%4,Nat.mod_lt _ (by decide)⟩ : Fin 4) := by
    apply Fin.ext
    change (t-28)%4 = t%4
    omega
  have counts (p : Fin 4) : shortCount high p = correction high p+6 := by
    revert high p
    decide
  unfold minimumCount
  rw [counts,phase]
  omega

def number (high : Bool) {t : Nat} : CompactCode high t → Fin (minimumCount high t)
  | .inl long => Fin.castAdd _ long
  | .inr short => Fin.natAdd _ short

def fromNumber (high : Bool) {t : Nat} (i : Fin (minimumCount high t)) : CompactCode high t :=
  Fin.addCases Sum.inl Sum.inr i

theorem fromNumber_number (high : Bool) {t : Nat} (c : CompactCode high t) :
    fromNumber high (number high c) = c := by
  cases c <;> simp only [number,fromNumber,Fin.addCases_left,Fin.addCases_right]

theorem number_fromNumber (high : Bool) {t : Nat} (i : Fin (minimumCount high t)) :
    number high (fromNumber high i) = i := by
  induction i using Fin.addCases <;> simp only [number,fromNumber,Fin.addCases_left,Fin.addCases_right]

/-- The consecutive code is attainable and any correct encoder must
    distinguish every one of its values. -/
theorem minimum (high : Bool) {t : Nat} (late : 60 ≤ t) :
    (∃ (encode : (Int → Bool) → Fin (minimumCount high t))
       (decode : Fin (minimumCount high t) → (Int → Bool) → Nat → Response), Correct high t encode decode) ∧
    (∀ {α : Sort u} (encode : (Int → Bool) → α) (decode : α → (Int → Bool) → Nat → Response),
      Correct high t encode decode →
      ∃ embed : Fin (minimumCount high t) → α, ∀ a b, embed a = embed b → a = b) := by
  let compiled := Compiled.prepare high (phaseOf t)
  constructor
  · refine ⟨fun past => number high (compiled.encode past),
      fun i => compiled.decode late (fromNumber high i),?_⟩
    intro past future offset
    change compiled.decode late (fromNumber high (number high (compiled.encode past))) future offset = _
    rw [fromNumber_number]
    exact compiled.exact late past future offset
  · intro α encode decode valid
    obtain ⟨embed,injective⟩ := compiled.lower late encode decode valid
    refine ⟨fun i => embed (fromNumber high i),fun a b eq => ?_⟩
    have same := congrArg (number high) (injective _ _ eq)
    simpa only [number_fromNumber] using same

end CVLab.FrontSixth.History
