import CVLab.SpatialTemporal

namespace CVLab

abbrev SeamLetter := Fin 4 × Fin 6

/-- The first eastbound message is zero. Each subsequent letter has 24 choices. -/
abbrev QuietPort (later : Nat) := Fin (6 * 24 ^ later)

def quietPrefix {later : Nat} (port : QuietPort (later + 1)) : QuietPort later :=
  ⟨port.val / 24, by
    apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 24)).mpr
    simpa only [Nat.pow_succ, Nat.mul_assoc] using port.isLt⟩

def quietLast {later : Nat} (port : QuietPort (later + 1)) : SeamLetter :=
  (⟨port.val / 6 % 4, Nat.mod_lt _ (by decide)⟩, ⟨port.val % 6, Nat.mod_lt _ (by decide)⟩)

def quietAppend {later : Nat} (earlier : QuietPort later) (letter : SeamLetter) : QuietPort (later + 1) :=
  ⟨24 * earlier.val + 6 * letter.1.val + letter.2.val, by
    have bound := earlier.isLt
    have east := letter.1.isLt
    have west := letter.2.isLt
    rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm _ 24]
    omega⟩

theorem quietPrefix_append {later : Nat} (earlier : QuietPort later) (letter : SeamLetter) :
    quietPrefix (quietAppend earlier letter) = earlier := by
  apply Fin.ext
  change (24 * earlier.val + 6 * letter.1.val + letter.2.val) / 24 = earlier.val
  have east := letter.1.isLt
  have west := letter.2.isLt
  omega

theorem quietLast_append {later : Nat} (earlier : QuietPort later) (letter : SeamLetter) :
    quietLast (quietAppend earlier letter) = letter := by
  have west := letter.2.isLt
  have east := letter.1.isLt
  apply Prod.ext <;> apply Fin.ext
  · change (24 * earlier.val + 6 * letter.1.val + letter.2.val) / 6 % 4 = letter.1.val
    omega
  · change (24 * earlier.val + 6 * letter.1.val + letter.2.val) % 6 = letter.2.val
    omega

theorem quietAppend_parts {later : Nat} (port : QuietPort (later + 1)) :
    quietAppend (quietPrefix port) (quietLast port) = port := by
  apply Fin.ext
  change 24 * (port.val / 24) + 6 * (port.val / 6 % 4) + port.val % 6 = port.val
  omega

def quietHistory : (later : Nat) → QuietPort later → SpatialSeamHistory (later + 1)
  | 0, p => fun _ => (0, p)
  | n + 1, p => fun t =>
    if earlier : t.val < n + 1 then quietHistory n (quietPrefix p) ⟨t.val,earlier⟩ else quietLast p

@[simp] theorem quietHistory_last {later : Nat} (port : QuietPort (later + 1)) :
    quietHistory (later + 1) port (Fin.last (later + 1)) = quietLast port := by
  change (if earlier : later + 1 < later + 1 then
    quietHistory later (quietPrefix port) ⟨later + 1,earlier⟩ else quietLast port) = quietLast port
  rw [dif_neg (Nat.lt_irrefl _)]

@[simp] theorem quietHistory_prefix {later : Nat} (port : QuietPort (later + 1)) (t : Fin (later + 1)) :
    quietHistory (later + 1) port t.castSucc = quietHistory later (quietPrefix port) t := by
  change (if earlier : t.val < later + 1 then
    quietHistory later (quietPrefix port) ⟨t.val,earlier⟩ else quietLast port) = _
  rw [dif_pos t.isLt]

theorem quietHistory_silent (later : Nat) (port : QuietPort later) : (quietHistory later port 0).1 = 0 := by
  induction later with
  | zero => rfl
  | succ n ih =>
    change (quietHistory (n + 1) port (0 : Fin (n + 1)).castSucc).1 = 0
    rw [quietHistory_prefix]
    exact ih _

def quietCode : (later : Nat) → SpatialSeamHistory (later + 1) → QuietPort later
  | 0, history => (history 0).2
  | n + 1, history => quietAppend (quietCode n (fun i => history i.castSucc)) (history (Fin.last (n + 1)))

theorem quietCode_exact (later : Nat) (history : SpatialSeamHistory (later + 1))
    (silent : (history 0).1 = 0) : quietHistory later (quietCode later history) = history := by
  induction later with
  | zero =>
    funext i
    have equal : i = 0 := Fin.ext (by have := i.isLt; omega)
    subst i
    exact Prod.ext silent.symm rfl
  | succ n ih =>
    funext i
    refine Fin.lastCases ?_ (fun t => ?_) i
    · simp [quietCode, quietLast_append]
    · simp only [quietHistory_prefix, quietCode, quietPrefix_append]
      exact congrFun (ih (fun i => history i.castSucc) silent) t

def quietLeftBoundary {later : Nat} (port : QuietPort later) : Bool :=
  (List.finRange (later + 1)).all fun t => (quietHistory later port t).1 == 0

def quietRightBoundary {later : Nat} (port : QuietPort later) : Bool :=
  (List.finRange (later + 1)).all fun t => (quietHistory later port t).2 == 0

theorem quietLeftBoundary_exact {later : Nat} (port : QuietPort later) :
    quietLeftBoundary port = true ↔ ∀ t, (quietHistory later port t).1 = 0 := by
  simp only [quietLeftBoundary, List.all_eq_true, mem_finRange, forall_const, beq_iff_eq]

theorem quietRightBoundary_exact {later : Nat} (port : QuietPort later) :
    quietRightBoundary port = true ↔ ∀ t, (quietHistory later port t).2 = 0 := by
  simp only [quietRightBoundary, List.all_eq_true, mem_finRange, forall_const, beq_iff_eq]

def QuietPlanarRight (rule : Rule) (later : Nat) (word : List (Fin 128)) : Prop :=
  PlanarEndpointAt (steps := later + 1) rule (fun _ s => s ∈ fourSlotSeeds) (fun _ _ _ => True)
    (fun i : Fin word.reverse.length => word.reverse[i.val])

/-- The quiet-start code covers all physically realizable seams at any positive duration. -/
theorem quietPlanar_ports (rule : Rule) (later : Nat) {n : Nat} (snapshot : Fin n → Fin 128) :
    PlanarEndpointAt (steps := later + 1) rule (fun _ s => s ∈ fourSlotSeeds) (fun _ _ _ => True) snapshot ↔
      ∃ ports : Fin (n + 1) → QuietPort later,
        quietLeftBoundary (ports 0) = true ∧ quietRightBoundary (ports (Fin.last n)) = true ∧
        ∀ i, SpatialTileEndpoint rule (· ∈ fourSlotSeeds) (fun _ _ => True)
          (quietHistory later (ports i.castSucc)) (quietHistory later (ports i.succ)) (snapshot i) := by
  have restrict (states : Fin (later + 1 + 1) → Fin n → Fin 512)
      (seeded : ∀ i, states 0 i ∈ fourSlotSeeds) (i : Fin (n + 1)) :
      (spatialSeamAt (states 0) i).1 = 0 := by
    unfold spatialSeamAt
    split
    · exact fourSlotSeeds_silent _ (seeded _)
    · rfl
  rw [planarEndpointAt_iff_restrictedPorts (steps := later + 1) rule (fun _ s => s ∈ fourSlotSeeds)
    (fun _ port => (port 0).1 = 0) restrict (fun _ _ _ => True) snapshot]
  constructor
  · rintro ⟨histories,silent,outside,each⟩
    let ports := quietCode later ∘ histories
    have same (i : Fin (n + 1)) : quietHistory later (ports i) = histories i :=
      quietCode_exact later _ (silent i)
    refine ⟨ports,(quietLeftBoundary_exact _).mpr (fun t => ?_),
      (quietRightBoundary_exact _).mpr (fun t => ?_),fun i => ?_⟩
    · rw [same]; exact (outside t).1
    · rw [same]; exact (outside t).2
    · rw [same, same]; exact each i
  · rintro ⟨ports,left,right,each⟩
    exact ⟨quietHistory later ∘ ports,fun i => quietHistory_silent later (ports i),
      fun t => ⟨(quietLeftBoundary_exact _).mp left t,(quietRightBoundary_exact _).mp right t⟩,each⟩

end CVLab
