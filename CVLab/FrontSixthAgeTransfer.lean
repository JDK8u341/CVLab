import CVLab.FrontSixthActionPower
import CVLab.FrontActionSaturated
import CVLab.FrontActionFutureProbe

namespace CVLab.FrontSixth.History.ActionRank.AgeTransfer

open FrontFifth.History.OrdinalAction (uniform_run)

abbrev Budget (t u width : Nat) := min width (2*u) - 2*t + 1

/-- A last live run of the indicated length, capped at the current age. -/
def label (program : BlockProgram high t) (late : 60 ≤ t) (n : Nat) : Fin (count program late) :=
  constantRank program late (.inl ⟨min (2*t) n-7,by omega⟩)

def testWord (width : Nat) (i : Fin (Budget t u width)) : Input :=
  let length := 2*t+i.val
  [⟨false,width-length⟩,⟨true,length⟩]

/-- A single scan of the block lengths suffices. The saved interval
    residual has exactly the alphabet size required by the lower bound. -/
def save (t u width : Nat) (input : Input) : Fin (Budget t u width) :=
  ⟨min width (min (2*u) (finalLive input)) - 2*t, by unfold Budget; omega⟩

/-- Restore a rank directly at the requested age. The original word
    is absent. A shorter horizon can reuse the same saved value. -/
def restore (program : BlockProgram high v) (age : 60 ≤ v) (t u width : Nat)
    (i : Fin (Budget t u width)) : Fin (count program age) :=
  let n := 2*t+i.val
  if n = width then shiftRank program age n else label program age n

private theorem fits (early : 60 ≤ t) (n : Nat) : min (2*t) n-7 < 2*t-6 := by omega

variable {p : BlockProgram high t} {q : BlockProgram high u}
  {early : 60 ≤ t} {late : 60 ≤ u}

theorem length_bound (later : t ≤ u) (wide : 2*t ≤ width) (i : Fin (Budget t u width)) : 2*t+i.val ≤ min width (2*u) := by
  have bound := i.isLt
  unfold Budget at bound
  omega

theorem testWord_span (later : t ≤ u) (wide : 2*t ≤ width) (i : Fin (Budget t u width)) :
    FrontStream.span (testWord width i) = width := by
  have := length_bound later wide i
  simp only [testWord,FrontStream.span,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  omega

theorem encode_label_iff (dir : Directory p early) (input : Input) (n : Nat) :
    dir.encode input = label p early n ↔
      ∀ code, p.advance early code input = .inl ⟨min (2*t) n-7,fits early n⟩ := by
  constructor
  · intro same code
    rw [← dir.encode_exact,same,label,dir.get_exact,keyAt_constant,uniform_run]
  · intro same
    apply dir.extensional
    intro code
    rw [dir.encode_exact,same,label,dir.get_exact,keyAt_constant,uniform_run]

theorem testWord_end (i : Fin (Budget t u width)) :
    finalLive (testWord width i) = 2*t+i.val := by
  simp only [testWord,finalLive,List.foldl_cons,List.foldl_nil,Bool.false_eq_true,if_false,if_true,
    ite_self,Nat.zero_add]

theorem full_iff (dir : Directory p early) (input : Input) :
    dir.encode input = label p early (2*t) ↔ 2*t ≤ finalLive input := by
  rw [encode_label_iff,← saturated_iff p early input]
  simp only [Nat.min_self]

theorem testWord_early (dir : Directory p early) (i : Fin (Budget t u width)) :
    dir.encode (testWord width i) = label p early (2*t) := by
  rw [full_iff,testWord_end]
  omega

/-- On a blank suffix, even a completely live word reveals its capped
    length independently of which representation supplied it. -/
theorem liveLength_final (dir : Directory q late) (input : Input) (long : 7 ≤ finalLive input) :
    q.liveLength late (dir.get (dir.encode input)).run = min (2*u) (finalLive input) := by
  have run := funext (dir.encode_exact input)
  rw [run]
  by_cases live : finalLive input = FrontStream.span input
  · have shift : (fun code => q.advance late code input) =
        (fun code => q.appendBlock late code true (finalLive input)) := by
      funext code
      rw [advance_finalLive q late input long,if_pos live]
    rw [shift,q.liveLength_capped]
  · unfold BlockProgram.liveLength
    dsimp only
    rw [advance_finalLive q late input long,if_neg live]
    change min (2*u) (finalLive input)-7+7 = _
    omega

theorem testWord_late (dir : Directory q late) (start : 60 ≤ t) (later : t ≤ u)
    (wide : 2*t ≤ width) {i j : Fin (Budget t u width)}
    (same : dir.encode (testWord width i) = dir.encode (testWord width j)) : i = j := by
  have eq := congrArg (fun k => q.liveLength late (dir.get k).run) same
  dsimp only at eq
  rw [liveLength_final dir _ (by rw [testWord_end]; omega),
    liveLength_final dir _ (by rw [testWord_end]; omega),testWord_end,testWord_end] at eq
  have := length_bound later wide i
  have := length_bound later wide j
  apply Fin.ext
  omega

/-- A common physical past and a single all-live continuation provide
    threshold queries for the whole family. -/
def probePast (q : BlockProgram high u) : Int → Bool :=
  (q.witness (q.catalog.compress (.inr ⟨0,none⟩))).representative u

theorem testWord_probe (dir : Directory q late) (start : 60 ≤ t) (later : t ≤ u)
    (wide : 2*t ≤ width) (i : Fin (Budget t u width)) (offset : Nat) :
    (read high u (testWord width i) (probePast q) (fun _ => true) offset).1.1.1.1.1 =
      decide (2*u ≤ 2*t+i.val+offset) := by
  rw [← dir.correct,Directory.decode,probePast,q.encode_witness late,outer_live]
  have hit := liveLength_final dir (testWord width i) (by rw [testWord_end]; omega)
  rw [testWord_end] at hit
  unfold BlockProgram.liveLength at hit
  dsimp only at hit
  have := length_bound later wide i
  rw [hit,Nat.min_eq_right (by omega : 2*t+i.val ≤ 2*u)]

/-- All words in this family have the same length and the same early
    action. A decoder may receive both as additional free arguments. -/
def Full (dir : Directory p early) (width : Nat) (input : Input) : Prop :=
  FrontStream.span input = width ∧ dir.encode input = label p early (2*t)

def Correct (dir : Directory p early) (width u : Nat) (save : Input → α)
    (decode : Fin (count p early) → Nat → α → (Int → Bool) → (Int → Bool) → Nat → Response) : Prop :=
  ∀ input, Full dir width input → ∀ past future offset,
    decode (dir.encode input) (FrontStream.span input) (save input) past future offset =
      read high u input past future offset

theorem testWord_full (dir : Directory p early) (later : t ≤ u)
    (wide : 2*t ≤ width) (i : Fin (Budget t u width)) :
    Full dir width (testWord width i) :=
  ⟨testWord_span later wide i,testWord_early dir i⟩

/-- Any side information sufficient for the later physical response
    must separate this entire interval of live suffix lengths. -/
theorem lower (before : Directory p early) (after : Directory q late)
    (later : t ≤ u) (wide : 2*t ≤ width) {α : Sort z} (save : Input → α)
    (decode : Fin (count p early) → Nat → α → (Int → Bool) → (Int → Bool) → Nat → Response)
    (valid : Correct before width u save decode) :
    ∃ embed : Fin (Budget t u width) → α, ∀ i j, embed i = embed j → i = j := by
  refine ⟨fun i => save (testWord width i),?_⟩
  intro i j same
  change save (testWord width i) = save (testWord width j) at same
  apply testWord_late after early later wide
  apply (after.encode_eq_iff _ _).mpr
  intro past future offset
  rw [← valid _ (testWord_full before later wide i),← valid _ (testWord_full before later wide j),
    testWord_early before,testWord_early before,
    testWord_span later wide,testWord_span later wide,same]

theorem finite_lower (before : Directory p early) (after : Directory q late)
    (later : t ≤ u) (wide : 2*t ≤ width) (save : Input → Fin k)
    (decode : Fin (count p early) → Nat → Fin k → (Int → Bool) → (Int → Bool) → Nat → Response)
    (valid : Correct before width u save decode) : Budget t u width ≤ k := by
  obtain ⟨embed,distinct⟩ := lower before after later wide save decode valid
  have unique : ((List.finRange _).map embed).Nodup := by
    apply List.pairwise_map.mpr
    exact (finRange_distinct _).imp (fun away same => away (distinct _ _ same))
  simpa only [List.length_map,List.length_finRange] using
    nodup_length_of_subset _ (List.finRange k) unique (fun i _ => mem_finRange i)

/-- Even with a fixed common span and a known target age, no deterministic
    operation on the old rank alone can transfer all words forward. -/
theorem no_transfer (before : Directory p early) (after : Directory q late)
    (later : t < u) (wide : 2*t < width)
    (transfer : Fin (count p early) → Nat → Fin (count q late)) :
    ¬ ∀ input, Full before width input →
      transfer (before.encode input) (FrontStream.span input) = after.encode input := by
  intro works
  have bound := finite_lower before after (Nat.le_of_lt later) (Nat.le_of_lt wide) (fun _ => (0 : Fin 1))
    (fun old span _ => after.decode (transfer old span)) (by
      intro input full past future offset
      dsimp only
      rw [works input full]
      exact after.correct input past future offset)
  unfold Budget at bound
  omega

theorem save_exact (dir : Directory p early) (later : t ≤ u)
    (full : Full dir width input) :
    2*t + (save t u width input).val = min (2*u) (finalLive input) := by
  have bound := (full_iff dir input).mp full.2
  have fit := finalLive_le input
  rw [full.1] at fit
  simp only [save]
  omega

/-- A single optimal code for the last requested age also handles all
    the intervening ages. The suffix argument applies across rules. -/
theorem restore_exact (before : Directory p early)
    {other : BlockProgram rule v} {age : 60 ≤ v} (target : Directory other age)
    (later : t ≤ u) (within : v ≤ u) (full : Full before width input) :
    restore other age t u width (save t u width input) = target.encode input := by
  have bound := (full_iff before input).mp full.2
  have fit := finalLive_le input
  have span := full.1
  have long : 7 ≤ finalLive input := by omega
  unfold restore
  dsimp only
  rw [save_exact before later full]
  split
  · rename_i atEnd
    have same : finalLive input = FrontStream.span input := by omega
    apply target.extensional
    intro code
    rw [target.shift_exact,target.encode_exact,advance_finalLive other age input long,if_pos same,
      Nat.min_eq_right (by omega : finalLive input ≤ 2*u)]
  · rename_i inside
    symm
    apply (encode_label_iff target _ _).mpr
    intro code
    rw [advance_finalLive other age input long]
    split
    · rw [other.full_live_constant age _ (by omega)]
      exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
    · exact congrArg Sum.inl (Fin.ext (by dsimp; omega))

theorem save_testWord (later : t ≤ u) (wide : 2*t ≤ width) (i : Fin (Budget t u width)) :
    save t u width (testWord width i) = i := by
  have := length_bound later wide i
  apply Fin.ext
  simp only [save,testWord_end]
  omega

/-- Within this early action class, the saved value is exactly the
    quotient by all physical observations at the target age. -/
theorem save_eq_iff (before : Directory p early) (after : Directory q late) (later : t ≤ u)
    (a : Full before width left) (b : Full before width right) :
    save t u width left = save t u width right ↔
      ∀ past future offset, read high u left past future offset = read high u right past future offset := by
  rw [← after.encode_eq_iff]
  constructor
  · intro same
    rw [← restore_exact before after later (Nat.le_refl u) a,
      ← restore_exact before after later (Nat.le_refl u) b,same]
  · intro same
    have leftBound := (full_iff before _).mp a.2
    have rightBound := (full_iff before _).mp b.2
    have eq := congrArg (fun k => q.liveLength late (after.get k).run) same
    dsimp only at eq
    rw [liveLength_final after left (by omega),liveLength_final after right (by omega)] at eq
    simp only [save,eq]

theorem optimal (before : Directory p early) (after : Directory q late)
    (later : t ≤ u) (wide : 2*t ≤ width) (k : Nat) :
    (∃ (store : Input → Fin k)
       (decode : Fin (count p early) → Nat → Fin k → (Int → Bool) → (Int → Bool) → Nat → Response),
       Correct before width u store decode) ↔ Budget t u width ≤ k := by
  constructor
  · rintro ⟨store,decode,valid⟩
    exact finite_lower before after later wide store decode valid
  · intro fits
    let widen : Fin (Budget t u width) → Fin k := Fin.castLE fits
    let narrow := fun j : Fin k => (⟨min j.val (Budget t u width-1),by unfold Budget; omega⟩ : Fin (Budget t u width))
    have retract (i : Fin (Budget t u width)) : narrow (widen i) = i := by
      apply Fin.ext
      change min i.val (Budget t u width-1) = i.val
      have := i.isLt
      omega
    refine ⟨fun word => widen (save t u width word),
      fun _ _ j => after.decode (restore q late t u width (narrow j)),?_⟩
    intro input full past future offset
    dsimp only
    rw [retract,restore_exact before after later (Nat.le_refl _) full]
    exact after.correct input past future offset

/-- No fixed finite supplement works at all widths and horizons, even
    when both are given to the encoder and decoder before coding. -/
theorem no_uniform_budget (before : Directory p early) (k : Nat) :
    ∃ u width, t < u ∧ 2*t < width ∧
      ¬ ∃ (store : Input → Fin k)
           (decode : Fin (count p early) → Nat → Fin k → (Int → Bool) → (Int → Bool) → Nat → Response),
           Correct before width u store decode := by
  let u := t+k+1
  have later : t < u := by dsimp [u]; omega
  let program := BlockProgram.prepare (t := u) (Compiled.prepare high (FrontFifth.History.phaseOf u))
  let after := Directory.prepare program (by omega)
  refine ⟨u,2*u,later,by omega,?_⟩
  rw [optimal before after (by omega) (by omega)]
  unfold Budget
  dsimp [u]
  omega

/-- The span is used by the caller to place a word and is not charged
    to the fixed-span tag. Every tag is realizable when t ≤ u. -/
structure Saved (t u : Nat) where
  width : Nat
  wide : 2*t ≤ width
  tag : Fin (Budget t u width)

namespace Saved

def record (t u : Nat) (input : Input) (long : 2*t ≤ finalLive input) : Saved t u :=
  ⟨FrontStream.span input,Nat.le_trans long (finalLive_le input),save t u _ input⟩

def check? (t u : Nat) (input : Input) : Option (Saved t u) :=
  if long : 2*t ≤ finalLive input then some (record t u input long) else none

theorem check_iff (dir : Directory p early) (input : Input) (u : Nat) :
    (check? t u input).isSome = true ↔ dir.encode input = label p early (2*t) := by
  rw [full_iff,check?]
  split <;> simp [*]

def capped (entry : Saved t u) : Nat := 2*t + entry.tag.val

/-- Reconstruct a canonical two-block representative for proofs or export. -/
def word (entry : Saved t u) : Input := testWord entry.width entry.tag

theorem word_long (entry : Saved t u) : 2*t ≤ finalLive entry.word := by
  rw [word,testWord_end]
  omega

private theorem ext {a b : Saved t u} (span : a.width = b.width) (same : a.capped = b.capped) :
    a = b := by
  cases a
  cases b
  dsimp only at span
  subst_vars
  simp only [capped] at same
  congr 1
  apply Fin.ext
  omega

theorem capped_record (later : t ≤ u) (input : Input) (long : 2*t ≤ finalLive input) :
    (record t u input long).capped = min (2*u) (finalLive input) := by
  have := finalLive_le input
  simp only [capped,record,save]
  omega

theorem record_word (entry : Saved t u) (later : t ≤ u) :
    record t u entry.word entry.word_long = entry := by
  apply ext (testWord_span later entry.wide entry.tag)
  rw [capped_record later,word,testWord_end]
  have := length_bound later entry.wide entry.tag
  exact Nat.min_eq_right (by omega)

/-- Concatenation uses only the two widths and tags. The right span
    can be passed through precisely when its entire length is live
    and still inside the saved horizon. -/
def append (a b : Saved t u) : Saved t u :=
  let n := if b.capped = b.width then a.capped + b.width else b.capped
  ⟨a.width+b.width,by have := a.wide; omega,
   ⟨min (a.width+b.width) (min (2*u) n) - 2*t, by unfold Budget; omega⟩⟩

theorem append_long {b : Input} (hb : 2*t ≤ finalLive b) (a : Input) :
    2*t ≤ finalLive (a ++ b) := by
  rw [finalLive_append]
  split <;> omega

theorem record_append (later : t ≤ u) (a b : Input)
    (ha : 2*t ≤ finalLive a) (hb : 2*t ≤ finalLive b) :
    (record t u a ha).append (record t u b hb) = record t u (a ++ b) (append_long hb a) := by
  apply ext (span_append a b).symm
  rw [capped_record later]
  have := finalLive_le a
  have := finalLive_le b
  change 2*t + (min (FrontStream.span a + FrontStream.span b) (min (2*u)
    (if (record t u b hb).capped = FrontStream.span b then
      (record t u a ha).capped + FrontStream.span b else (record t u b hb).capped)) - 2*t) = _
  rw [capped_record later,capped_record later,finalLive_append]
  split <;> split <;> omega

theorem append_assoc (a b c : Saved t u) (later : t ≤ u) :
    (a.append b).append c = a.append (b.append c) := by
  rw [← a.record_word later,← b.record_word later,← c.record_word later,
    record_append later,record_append later,record_append later,record_append later]
  simp only [List.append_assoc]

def atAge (entry : Saved t u) (target : BlockProgram rule v) (age : 60 ≤ v) :
    Fin (count target age) :=
  restore target age t u entry.width entry.tag

theorem record_atAge (before : Directory p early) {other : BlockProgram rule v} {age : 60 ≤ v}
    (target : Directory other age) (later : t ≤ u) (within : v ≤ u)
    (input : Input) (long : 2*t ≤ finalLive input) :
    (record t u input long).atAge other age = target.encode input :=
  restore_exact before target later within ⟨rfl,(full_iff before input).mpr long⟩

theorem append_atAge (a b : Saved t u) (before : Directory p early)
    {other : BlockProgram rule v} {age : 60 ≤ v} (target : Directory other age)
    (later : t ≤ u) (within : v ≤ u) :
    (a.append b).atAge other age = target.compose (a.atAge other age) (b.atAge other age) := by
  rw [← a.record_word later,← b.record_word later,record_append later,
    record_atAge before target later within,record_atAge before target later within,
    record_atAge before target later within,target.encode_append]

end Saved
end CVLab.FrontSixth.History.ActionRank.AgeTransfer
