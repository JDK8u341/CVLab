import CVLab.Certificates.HickersonData
import CVLab.FiniteBoard

namespace CVLab.Hickerson

def panel (s : Label) : PackedPanel := (component s).panel
def advance (s : Label) : Label := (component s).nextPhase
def movesLeft (s : Label) : Bool := (component s).movesLeft
def starts (s : Label) : Bool := (component s).start
def finishes (s : Label) : Bool := (component s).finish
def followers (s : Label) : List Label := (component s).followers

def alphabet : StackAlphabet Label := PackedPanel.alphabet panel
def anchorShift : Label → Point := PackedPanel.delta movesLeft

def edge (a b : Label) : Prop := (followers a).contains b = true
instance (a b : Label) : Decidable (edge a b) := inferInstanceAs (Decidable ((followers a).contains b = true))

def predecessors (s : Label) : List Label := (List.finRange 63).filter fun a => (followers a).contains s

def beforeOptions (s : Label) : List (Option Label) :=
  (if starts s then [none] else []) ++ (predecessors s).map some

def afterOptions (s : Label) : List (Option Label) :=
  (if finishes s then [none] else []) ++ (followers s).map some

def windowsAt (s : Label) : List (Option Label × Option Label) :=
  (beforeOptions s).flatMap fun before => (afterOptions s).map fun after => (before, after)

def windows : List (Label × Option Label × Option Label) :=
  (List.finRange 63).flatMap fun s => (windowsAt s).map fun (before, after) => (s, before, after)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 12000000 in
theorem check_all_windows : windows.all (fun (s, a, b) => PackedPanel.checkBand panel advance movesLeft a s b) = true := by
  decide +kernel

set_option maxRecDepth 60000 in
theorem window_count : windows.length = 294 := by decide +kernel

set_option maxRecDepth 60000 in
theorem edge_count : (((List.finRange 63).map fun a => (followers a).length).sum) = 132 := by decide +kernel

def Before (before : Option Label) (head : Label) : Prop :=
  match before with
  | none => starts head = true
  | some prev => edge prev head

def After (head : Label) (after : Option Label) : Prop :=
  match after with
  | none => finishes head = true
  | some next => edge head next

theorem before_mem (before : Option Label) (head : Label) (valid : Before before head) :
    before ∈ beforeOptions head := by
  cases before with
  | none =>
    have start : starts head = true := valid
    simp [beforeOptions, start]
  | some prev =>
    have connected : (followers prev).contains head = true := valid
    have member := List.contains_iff_mem.mp connected
    simp [beforeOptions, predecessors, mem_finRange prev, member]

theorem after_mem (head : Label) (after : Option Label) (valid : After head after) :
    after ∈ afterOptions head := by
  cases after with
  | none =>
    have finish : finishes head = true := valid
    simp [afterOptions, finish]
  | some next =>
    have connected : next ∈ followers head := List.contains_iff_mem.mp valid
    simp [afterOptions, connected]

theorem window_sound (head : Label) (before after : Option Label)
    (hasBefore : Before before head) (hasAfter : After head after) :
    alphabet.WindowProof life advance anchorShift before head after := by
  apply PackedPanel.checkBand_sound
  apply List.all_eq_true.mp check_all_windows (head, before, after)
  apply List.mem_flatMap.mpr
  refine ⟨head, mem_finRange head, List.mem_map.mpr ⟨(before, after), ?_, rfl⟩⟩
  exact List.mem_flatMap.mpr ⟨before, before_mem before head hasBefore,
    List.mem_map.mpr ⟨after, after_mem head after hasAfter, rfl⟩⟩

theorem sameHeight (s : Label) : (alphabet.stride (advance s)).2 = (alphabet.stride s).2 :=
  (by decide +kernel : ∀ s : Label, (alphabet.stride (advance s)).2 = (alphabet.stride s).2) s

set_option maxRecDepth 60000 in
theorem edgePhaseAndShift (a b : Label) (follows : edge a b) : edge (advance a) (advance b) ∧
    add (anchorShift a) (alphabet.stride (advance a)) = add (alphabet.stride a) (anchorShift b) :=
  (by decide +kernel : ∀ a b : Label, edge a b → edge (advance a) (advance b) ∧
    add (anchorShift a) (alphabet.stride (advance a)) = add (alphabet.stride a) (anchorShift b)) a b follows

theorem caps_advance (s : Label) : (starts s = true → starts (advance s) = true) ∧
    (finishes s = true → finishes (advance s) = true) :=
  (by decide +kernel : ∀ s : Label, (starts s = true → starts (advance s) = true) ∧
    (finishes s = true → finishes (advance s) = true)) s

theorem phase_cycle (s : Label) : advance (advance (advance s)) = s :=
  (by decide +kernel : ∀ s : Label, advance (advance (advance s)) = s) s

theorem start_shift (s : Label) (cap : starts s = true) :
    add (add (anchorShift s) (anchorShift (advance s))) (anchorShift (advance (advance s))) = (-1, 0) :=
  (by decide +kernel : ∀ s : Label, starts s = true →
    add (add (anchorShift s) (anchorShift (advance s))) (anchorShift (advance (advance s))) = (-1, 0)) s cap

def TailLegal : Label → List Label → Prop
  | head, [] => finishes head = true
  | head, next :: tail => edge head next ∧ TailLegal next tail

def Legal (head : Label) (tail : List Label) : Prop := starts head = true ∧ TailLegal head tail

theorem TailLegal.adjacent (head : Label) (tail : List Label) (closed : TailLegal head tail) :
    adjacent edge (head :: tail) := by
  induction tail generalizing head with
  | nil => trivial
  | cons next tail ih => exact ⟨closed.1, ih next closed.2⟩

theorem TailLegal.certified (head : Label) (tail : List Label) (closed : TailLegal head tail)
    (before : Option Label) (hasBefore : Before before head) : alphabet.Certified life advance anchorShift before head tail := by
  induction tail generalizing head before with
  | nil => exact window_sound head before none hasBefore closed
  | cons next tail ih => exact ⟨window_sound head before (some next) hasBefore closed.1,
      ih next closed.2 (some head) closed.1⟩

theorem Legal.advance (head : Label) (tail : List Label) (accepted : Legal head tail) :
    Legal (advance head) (tail.map advance) := by
  refine ⟨(caps_advance head).1 accepted.1, ?_⟩
  have rest := accepted.2
  clear accepted
  induction tail generalizing head with
  | nil => exact (caps_advance head).2 rest
  | cons next tail ih => exact ⟨(edgePhaseAndShift head next rest.1).1, ih next rest.2⟩

theorem word_step (head : Label) (tail : List Label) (accepted : Legal head tail) (origin : Point) :
    step life (alphabet.render origin (head :: tail)) =
      alphabet.render (add origin (anchorShift head)) ((advance head) :: tail.map advance) :=
  alphabet.render_step life (by decide) edge advance anchorShift (fun _ => rfl) sameHeight
    (fun a b e => (edgePhaseAndShift a b e).2) head tail (accepted.2.adjacent head tail)
    (accepted.2.certified head tail none accepted.1) origin

theorem every_legal_word_returns (head : Label) (tail : List Label) (accepted : Legal head tail) (origin : Point) :
    returns life 3 (-1, 0) (alphabet.render origin (head :: tail)) := by
  have phase1 := accepted.advance head tail
  have phase2 := phase1.advance (advance head) (tail.map advance)
  change step life (step life (step life (alphabet.render origin (head :: tail)))) = _
  rw [word_step head tail accepted, word_step (advance head) (tail.map advance) phase1,
    word_step (advance (advance head)) ((tail.map advance).map advance) phase2]
  have total := start_shift head accepted.1
  have displaced : add (add (add origin (anchorShift head)) (anchorShift (advance head)))
      (anchorShift (advance (advance head))) = add (-1, 0) origin := by
    apply Prod.ext
    · have x := congrArg Prod.fst total
      simp only [add] at x ⊢
      omega
    · have y := congrArg Prod.snd total
      simp only [add] at y ⊢
      omega
  rw [displaced, alphabet.render_shift]
  simp [List.map_map, Function.comp_def, phase_cycle]

end CVLab.Hickerson
