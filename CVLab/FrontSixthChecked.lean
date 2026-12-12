import CVLab.FrontSixthSide

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Universal.Checked

open FrontStream (span)

/-- When the upper bound is not a promise, every overflow must be detected. -/
def check (M w : Nat) : Option Nat := if w ≤ M then some w else none

def Service (M : Nat) (α : Type) :=
  ∃ save : Input → α, ∃ recover : Nat → α → Option Nat,
    ∀ a, recover (compile a) (save a) = check M (span a)

/-- A detector at M also recovers all lengths up to M+1. -/
theorem necessary (service : Service M (Fin k)) : Side.count (M+1) ≤ k := by
  obtain ⟨save,recover,ok⟩ := service
  apply Side.necessary
  refine ⟨save,fun z i => (recover z i).getD (M+1),?_⟩
  intro a small
  dsimp only
  rw [ok,check]
  split
  · rfl
  · simp only [Option.getD_none]; omega

def cap (M : Nat) := M+1-8

/-- Excess length over the shortest representative, with saturation. -/
def clip (M s : Nat) : Fin (Side.count (M+1)) :=
  ⟨min (cap M) s,Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩

abbrev Node (M : Nat) := Nat × Fin (Side.count (M+1))

def pack (M x : Nat) : Node M :=
  (forget x,clip M (distance x - locate (forget x)))

def read (p : Node M) := check M (locate p.1 + p.2.val)

private theorem check_clip (lo : d ≤ w) (large : 8 ≤ d) :
    check M (d + min (cap M) (w-d)) = check M w := by
  unfold cap check
  by_cases small : w ≤ M
  · rw [show d + min (M+1-8) (w-d) = w by omega]
  · rw [if_neg small,if_neg (by omega)]

theorem read_pack (M x : Nat) : read (pack M x) = check M (distance x) := by
  have lo := locate_le x
  have fit : (lift? (forget x) (distance x)).isSome := by
    rw [(lift_some _ _ x).mpr ⟨rfl,rfl⟩]; rfl
  rw [lift_iff] at fit
  dsimp only [read,pack,clip]
  by_cases right : RightZero (forget x)
  · exact check_clip lo (rightZero_min right)
  · rw [if_neg right] at fit
    simp [fit]

def compileNode (M : Nat) (a : Input) : Node M :=
  (compile a, clip M (span a - locate (compile a)))

theorem compile_eq (M : Nat) (a : Input) :
    compileNode M a = pack M (Dense.Layout.compile a) := by
  unfold pack distance
  rw [forget_compile,Dense.Layout.compile_span]
  rfl

theorem read_compile (M : Nat) (a : Input) : read (compileNode M a) = check M (span a) := by
  rw [compile_eq,read_pack]
  exact congrArg (check M) (Dense.Layout.compile_span a)

theorem alphabet_iff (M k : Nat) : Service M (Fin k) ↔ Side.count (M+1) ≤ k := by
  refine ⟨necessary,fun fits => ?_⟩
  refine ⟨fun a => ⟨(compileNode M a).2.val,Nat.lt_of_lt_of_le (compileNode M a).2.isLt fits⟩,
    fun z i => check M (locate z + i.val),fun a => read_compile M a⟩

theorem bits_iff (M b : Nat) : Service M (BitVec b) ↔ Side.count (M+1) ≤ 2^b := by
  rw [← alphabet_iff]
  constructor
  · rintro ⟨save,recover,ok⟩
    exact ⟨fun a => (save a).toFin,fun z i => recover z (BitVec.ofFin i),ok⟩
  · rintro ⟨save,recover,ok⟩
    exact ⟨fun a => BitVec.ofFin (save a),fun z i => recover z i.toFin,ok⟩

/-- Extra length lost when the two minimum representatives are joined. -/
def loss (x y : Nat) := locate x + locate y - locate (append x y)

theorem loss_assoc (x y z : Nat) :
    loss x y + loss (append x y) z = loss y z + loss x (append y z) := by
  have a := locate_append x y
  have b := locate_append y z
  have c := locate_append (append x y) z
  have d := locate_append x (append y z)
  unfold loss
  rw [append_assoc] at c ⊢
  omega

def join (p q : Node M) : Node M :=
  (append p.1 q.1,clip M (p.2.val + q.2.val + loss p.1 q.1))

theorem join_assoc (p q r : Node M) : join (join p q) r = join p (join q r) := by
  have h := loss_assoc p.1 q.1 r.1
  apply Prod.ext
  · exact append_assoc _ _ _
  · apply Fin.ext
    dsimp only [join,clip]
    omega

theorem join_pack (M x y : Nat) :
    join (pack M x) (pack M y) = pack M (Dense.Layout.append x y) := by
  have h := locate_append (forget x) (forget y)
  have hx := locate_le x
  have hy := locate_le y
  apply Prod.ext
  · exact (forget_append _ _).symm
  · apply Fin.ext
    dsimp only [join,pack,clip,loss]
    rw [forget_append,distance_append]
    omega

theorem compile_join (M : Nat) (a b : Input) :
    compileNode M (a++b) = join (compileNode M a) (compileNode M b) := by
  simp only [compile_eq,Dense.Layout.compile_append,join_pack]

def repeatNode (p : Node M) (n : Nat) : Node M :=
  (power p.1 n,clip M (n * p.2.val + (n * locate p.1 - locate (power p.1 n))))

theorem repeat_pack (M x n : Nat) :
    repeatNode (pack M x) n = pack M (Dense.Layout.power x n) := by
  have h := locate_le (Dense.Layout.power (minimalLayout (forget x)) n)
  rw [forget_power,forget_minimal,distance_power,distance_minimal] at h
  have le := Nat.mul_le_mul_left n (locate_le x)
  apply Prod.ext
  · exact (forget_power _ _).symm
  · apply Fin.ext
    dsimp only [repeatNode,pack,clip]
    rw [forget_power,distance_power,← Nat.mul_min_mul_left,Nat.mul_sub]
    cases n with
    | zero => simp
    | succ m =>
      have large : cap M ≤ (m+1) * cap M := Nat.le_mul_of_pos_left (cap M) (Nat.succ_pos m)
      omega

theorem compile_repeat (M : Nat) (a : Input) (n : Nat) :
    compileNode M (copies a n) = repeatNode (compileNode M a) n := by
  simp only [compile_eq,Dense.Layout.compile_power,repeat_pack]

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Universal.Checked
