import CVLab.StencilPreimageClauses
import CVLab.PackedPlanarReplay

namespace CVLab.StencilCompletion

def coneBox (time : Nat) : PlanarRaster :=
  ⟨(-((time+1 : Nat) : Int),-((time+1 : Nat) : Int)),2*time+3,2*time+3⟩

theorem coneBox_contains (time : Nat) (p : Point) :
    (coneBox time).contains p ↔ within (time+1) (0,0) p := by
  change inRect (coneBox time).origin (coneBox time).width (coneBox time).height p ↔ _
  simp only [coneBox,inRect,Prod.fst,Prod.snd]
  omega

def runWords (box : PlanarRaster) (high : Bool) : Nat → BitVec box.capacity → BitVec box.capacity
  | 0, word => word
  | age+1, word => box.stepWord high (runWords box high age word)

theorem runWords_inset (box : PlanarRaster) (high : Bool)
    (start : BitVec box.capacity) (time : Nat) (site : Point) (inside : box.inset time site) :
    box.read (runWords box high time start) site = evolve (rule high) time (box.read start) site := by
  induction time generalizing site with
  | zero => rfl
  | succ t ih =>
    change box.read (box.stepWord high (runWords box high t start)) site = _
    have inFrame : box.contains site := by
      unfold PlanarRaster.inset at inside
      change inRect box.origin box.width box.height site
      omega
    have reads (d : Point) (h : d ∈ moore) : box.contains (add site d) := by
      have b := moore_bounds h
      unfold PlanarRaster.inset at inside
      change inRect box.origin box.width box.height (add site d)
      simp only [add,Prod.fst,Prod.snd]
      omega
    rw [box.stepWord_inside high _ _ inFrame reads,evolve]
    have sameRule : PlanarRaster.rasterRule high = rule high := rfl
    rw [sameRule]
    apply step_local
    intro p near
    apply ih p
    unfold PlanarRaster.inset at inside ⊢
    omega

def packedConeCode (high : Bool) (time : Nat) (start : BitVec (coneBox time).capacity) : Mask :=
  representative high (readMask (0,0) ((coneBox time).read (runWords (coneBox time) high time start)))

theorem packedConeCode_exact (high : Bool) (time : Nat) (start : BitVec (coneBox time).capacity) :
    packedConeCode high time start = timedCode high time (0,0) ((coneBox time).read start) := by
  apply congrArg (representative high)
  apply readMask_congr
  intro i
  apply runWords_inset
  have bounds : ∀ i : Fin 9,
      -1 ≤ (offsets[i]).1 ∧ (offsets[i]).1 ≤ 1 ∧ -1 ≤ (offsets[i]).2 ∧ (offsets[i]).2 ≤ 1 := by decide
  obtain ⟨_,_,_,_⟩ := bounds i
  simp only [PlanarRaster.inset,coneBox,add,Prod.fst,Prod.snd]
  omega

def flipWord (time : Nat) (i : Fin (coneBox time).capacity) (word : BitVec (coneBox time).capacity) :
    BitVec (coneBox time).capacity :=
  word ^^^ BitVec.ofNat _ (2^i.val)

theorem flipWord_agrees (time : Nat) (p : Point) (i : Fin (coneBox time).capacity)
    (atIndex : (coneBox time).index p = i.val) (near : within (time+1) (0,0) p)
    (word : BitVec (coneBox time).capacity) :
    ∀ q, q ≠ p → (coneBox time).read word q = (coneBox time).read (flipWord time i word) q := by
  intro q different
  by_cases fits : (coneBox time).contains q
  · have distinct : (coneBox time).index q ≠ i.val := by
      intro equal
      exact different (PlanarRaster.index_injective fits ((coneBox_contains ..).mpr near)
        (equal.trans atIndex.symm))
    simp [PlanarRaster.read,fits,flipWord,BitVec.getLsbD_xor,BitVec.getLsbD_ofNat,Nat.testBit_two_pow,
      Ne.symm distinct]
  · simp [PlanarRaster.read,fits]

def wordDistinguishes (high : Bool) (time : Nat) (code : Mask) (i : Fin (coneBox time).capacity)
    (seed : Nat) : Bool :=
  let start := BitVec.ofNat (coneBox time).capacity seed
  (packedConeCode high time start == code) != (packedConeCode high time (flipWord time i start) == code)

def labelQuery (time : Nat) (code : Mask) : List TimedRequest := [(time,((0,0),code))]

theorem labelQuery_exact (high : Bool) (time : Nat) (code : Mask) (seed : Config) :
    FitsTimed high (labelQuery time code) seed ↔ timedCode high time (0,0) seed = code := by
  constructor
  · intro fit
    exact fit (time,((0,0),code)) List.mem_cons_self
  · intro wanted query listed
    rw [List.mem_singleton.mp listed]
    exact wanted

/-- A table of coordinate perturbations yields a sharp necessity theorem
    on the plane, while only the backwards cone is used by the verifier. -/
theorem projection_of_words (high : Bool) (time : Nat) (code : Mask) (kept : Point → Prop)
    (witnesses : ∀ i : Fin (coneBox time).capacity, ∃ seed, wordDistinguishes high time code i seed = true) :
    ExactProjection high (labelQuery time code) kept ↔ ∀ p, within (time+1) (0,0) p → kept p := by
  constructor
  · intro supposed p near
    apply Classical.byContradiction
    intro miss
    let i : Fin (coneBox time).capacity :=
      ⟨(coneBox time).index p,PlanarRaster.index_lt ((coneBox_contains time p).mpr near)⟩
    obtain ⟨seed,good⟩ := witnesses i
    let word := BitVec.ofNat (coneBox time).capacity seed
    have equal := supposed _ _ (fun q present =>
      flipWord_agrees time p i rfl near word q (fun same => miss (same ▸ present)))
    rw [labelQuery_exact,labelQuery_exact,← packedConeCode_exact,← packedConeCode_exact] at equal
    have bools := Bool.eq_iff_iff.mpr (by simpa only [beq_iff_eq] using equal :
      ((packedConeCode high time word == code) = true ↔
        (packedConeCode high time (flipWord time i word) == code) = true))
    exact (bne_iff_ne.mp good) bools
  · intro includes a b same
    rw [labelQuery_exact,labelQuery_exact]
    rw [timedCode_square high time (0,0) a b (fun p near => same p (includes p near))]

def checkWordRange (high : Bool) (time : Nat) (code : Mask) : Nat → List Nat → Bool
  | _, [] => true
  | i, seed::tail =>
    if h : i < (coneBox time).capacity then
      wordDistinguishes high time code ⟨i,h⟩ seed && checkWordRange high time code (i+1) tail
    else false

theorem checkWordRange_witness {high : Bool} {time : Nat} {code : Mask} {start : Nat} {words : List Nat}
    (passes : checkWordRange high time code start words = true)
    (i : Fin (coneBox time).capacity) (lo : start ≤ i.val) (hi : i.val < start+words.length) :
    ∃ seed, wordDistinguishes high time code i seed = true := by
  induction words generalizing start with
  | nil => simp at hi; omega
  | cons head tail ih =>
    rw [checkWordRange] at passes
    split at passes
    · rename_i inside
      obtain ⟨good,more⟩ := Bool.and_eq_true_iff.mp passes
      by_cases eq : i.val = start
      · have same : i = (⟨start,inside⟩ : Fin (coneBox time).capacity) := Fin.ext eq
        exact ⟨head,same ▸ good⟩
      · exact ih more (by omega) (by simp only [List.length_cons] at hi; omega)
    · cases passes

end CVLab.StencilCompletion
