import CVLab.FrontSixthDenseEquiv

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Dense.Probes

open FrontFifth.History (phaseOf)
open FrontFifth.History.ShortTail (Profile output)

/-- Exactly eleven calls to a single-cell reader. No other columns or
    layers of the seven-response signatures are requested. -/
def gather (cell : Bool → Fin 4 → Fin 7 → Bool) : Nat :=
  let bit := fun rule r i => (cell rule r i).toNat
  bit true 0 0 + 2*bit true 0 1 + 4*bit true 0 2 + 8*bit true 0 3 +
  16*bit true 1 0 + 32*bit true 1 1 + 64*bit false 2 0 + 128*bit false 2 1 +
  256*bit true 2 0 + 512*bit false 3 0 + 1024*bit false 0 2

theorem gather_sample (w : Bool → Fin 4 → Vector Response 7) :
    gather (fun rule r i => (w rule r)[i.val].2) = Reset.sample w := rfl

def age (b : Nat) (r : Fin 4) := 60+4*b+r.val

theorem late (b : Nat) (r : Fin 4) : 60 ≤ age b r := by unfold age; omega

abbrev Programs (b : Nat) := ∀ rule r, BlockProgram rule (age b r)
abbrev Histories (b : Nat) := ∀ rule r, CompactCode rule (age b r)

/-- One incoming compact history for each rule and age. The proof of
    correctness imposes no relation among these incoming codes. -/
def compact (width m : Nat) (s : Profile) (b : Nat) (q : Programs b) (prior : Histories b)
    (future : Int → Bool) : Nat :=
  gather fun rule r i =>
    let prog := q rule r
    let out := (Form.reset m s).effect prog (late b r) width (prior rule r)
    (prog.catalog.decode (late b r) out future i.val).2

/-- Direct physical queries on a row with arbitrary external streams. -/
def physical (input : Input) (b : Nat) (past future : Int → Bool) : Nat :=
  gather fun rule r i => (read rule (age b r) input past future i.val).2

theorem compact_exact (width m : Nat) (s : Profile) (b : Nat) (q : Programs b)
    (prior : Histories b) (future : Int → Bool) :
    compact width m s b q prior future = Reset.measurement s.1 m b := by
  rw [compact,Reset.measurement,← gather_sample]
  apply congrArg gather
  funext rule r i
  dsimp only [Form.effect]
  rw [key_read]
  have eq := Reset.trace_window m s rule b r
  exact congrArg (fun v : Vector Response 7 => v[i.val].2) eq

theorem physical_exact (a : Word) (reset : a.form = Form.reset m s)
    (b : Nat) (past future : Int → Bool) :
    physical a.replay b past future = Reset.measurement s.1 m b := by
  let q : Programs b := fun rule r =>
    BlockProgram.prepare (t := age b r) (Compiled.prepare rule (phaseOf (age b r)))
  let prior : Histories b := fun rule r => (q rule r).catalog.encode past
  rw [← compact_exact a.width m s b q prior future]
  apply congrArg gather
  funext rule r i
  rw [← a.decode_replay (q rule r) (late b r),Word.decode,Word.apply,reset]

theorem physical_input (input : Input) (reset : analyze input = Form.reset m s)
    (b : Nat) (past future : Int → Bool) :
    physical input b past future = Reset.measurement s.1 m b := by
  have shape : (encode input).form = Form.reset m s := (form_encode input).trans reset
  rw [← physical_exact (encode input) shape b past future]
  apply congrArg gather
  funext rule r i
  let q := BlockProgram.prepare (t := age b r) (Compiled.prepare rule (phaseOf (age b r)))
  rw [← decode_encode q (late b r),← (encode input).decode_replay q (late b r)]

theorem stamp_measurement_iff (h j : Fin 7) (m n : Nat) :
    Reset.stamp h m = Reset.stamp j n ↔
      Reset.measurement h m (Reset.batch h j m n) = Reset.measurement j n (Reset.batch h j m n) := by
  refine ⟨fun same => ?_,Reset.stamp_of_sample _ _ _ _⟩
  exact congrArg Reset.sample (funext fun rule => funext ((Reset.stamp_iff h j m n).mp same _ rule))

/-- For two reset forms, the suffix count and one adaptive eleven-bit
    test decide equality of the actions at every supported age. -/
theorem compact_iff (width m n : Nat) (s u : Profile)
    (q : Programs (Reset.batch s.1 u.1 m n)) (prior : Histories (Reset.batch s.1 u.1 m n))
    (future : Int → Bool) :
    (∀ rule t, EqualAt width (.reset m s) (.reset n u) rule t) ↔
      s.2.val = u.2.val ∧
      compact width m s (Reset.batch s.1 u.1 m n) q prior future =
        compact width n u (Reset.batch s.1 u.1 m n) q prior future := by
  rw [compact_exact,compact_exact,← stamp_measurement_iff,← Reset.trace_iff]
  exact ⟨fun eq rule t ok => (reset_at ok).mp (eq rule t),
    fun eq rule t q ok => (reset_at ok).mpr (eq rule t ok) q ok⟩

/-- The same test can be performed directly on the two equal-span
    physical representatives. The suffix lengths are known separately. -/
theorem physical_iff (a b : Word) (eq : a.width = b.width)
    (left : a.form = Form.reset m s) (right : b.form = Form.reset n u)
    (past future : Int → Bool) :
    a.Eqv b ↔ s.2.val = u.2.val ∧
      physical a.replay (Reset.batch s.1 u.1 m n) past future =
        physical b.replay (Reset.batch s.1 u.1 m n) past future := by
  rw [physical_exact a left,physical_exact b right,← stamp_measurement_iff,
    eqv_slot,left,right,reset_slot,and_iff_right eq]

/-- No representative need be constructed when the original sparse
    words are available. Their raw lengths may use arbitrary partitions. -/
theorem input_iff (a b : Input) (eq : FrontStream.span a = FrontStream.span b)
    (left : analyze a = Form.reset m s) (right : analyze b = Form.reset n u)
    (past future : Int → Bool) :
    (encode a).Eqv (encode b) ↔ s.2.val = u.2.val ∧
      physical a (Reset.batch s.1 u.1 m n) past future =
        physical b (Reset.batch s.1 u.1 m n) past future := by
  have width : (encode a).width = (encode b).width := eq
  rw [physical_input a left,physical_input b right,← stamp_measurement_iff,
    eqv_slot,form_encode,form_encode,left,right,reset_slot,and_iff_right width]

/-- The eleven selected sixth-line cells in one fixed exterior context,
    together with the terminal live count, decide equality of all six
    physical lines in every exterior context. -/
theorem reads_iff (a b : Input) (eq : FrontStream.span a = FrontStream.span b)
    (left : analyze a = Form.reset m s) (right : analyze b = Form.reset n u)
    (past future : Int → Bool) :
    (∀ rule t, 60 ≤ t → ∀ p f j, read rule t a p f j = read rule t b p f j) ↔
      s.2.val = u.2.val ∧
      physical a (Reset.batch s.1 u.1 m n) past future =
        physical b (Reset.batch s.1 u.1 m n) past future := by
  rw [← input_iff a b eq left right past future,Word.eqv_iff]
  constructor
  · intro same
    refine ⟨eq,?_⟩
    intro rule t q ok p f j
    rw [decode_encode,decode_encode,same rule t ok]
  · rintro ⟨_,same⟩ rule t ok p f j
    let q := BlockProgram.prepare (t := t) (Compiled.prepare rule (phaseOf t))
    rw [← decode_encode q ok,← decode_encode q ok,same rule t q ok]

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Dense.Probes
