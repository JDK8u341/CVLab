import CVLab.HickersonFamilies
import CVLab.Paths

namespace CVLab.Hickerson

def trail : {a b : Label} → Path edge a b → List Label
  | _, _, .empty _ => []
  | _, _, @Path.prepend _ _ _ next _ _ rest => next :: trail rest

theorem trail_length {a b : Label} (path : Path edge a b) : (trail path).length = path.length := by
  induction path with
  | empty => rfl
  | prepend link tail ih => simp [trail, Path.length, ih]

theorem trail_legal {a b : Label} (path : Path edge a b) (cap : finishes b = true) : TailLegal a (trail path) := by
  induction path with
  | empty => exact cap
  | prepend link tail ih => exact ⟨link, ih cap⟩

theorem legal_has_path (head : Label) (tail : List Label) (accepted : TailLegal head tail) :
    ∃ finish, finishes finish = true ∧ ∃ path : Path edge head finish, trail path = tail := by
  induction tail generalizing head with
  | nil => exact ⟨head, accepted, .empty head, rfl⟩
  | cons next rest ih =>
    obtain ⟨finish, cap, path, equal⟩ := ih next accepted.2
    refine ⟨finish, cap, .prepend accepted.1 path, ?_⟩
    change next :: trail path = next :: rest
    rw [equal]

def wordsOfLength : Nat → List (List Label)
  | 0 => []
  | n + 1 =>
    ((List.finRange 63).filter starts).flatMap fun head =>
      ((List.finRange 63).filter finishes).flatMap fun finish =>
        (Path.enumerate (List.finRange 63) n head finish).map fun path => head :: trail path

theorem wordsOfLength_iff (n : Nat) (head : Label) (tail : List Label) :
    head :: tail ∈ wordsOfLength (n + 1) ↔ Legal head tail ∧ tail.length = n := by
  constructor
  · intro found
    obtain ⟨a, first, branches⟩ := List.mem_flatMap.mp found
    obtain ⟨b, last, candidates⟩ := List.mem_flatMap.mp branches
    obtain ⟨path, enumerated, equal⟩ := List.mem_map.mp candidates
    injection equal with headEq tailEq
    subst a
    subst tail
    exact ⟨⟨(List.mem_filter.mp first).2, trail_legal path (List.mem_filter.mp last).2⟩,
      (trail_length path).trans (Path.enumerate_length _ n path enumerated)⟩
  · rintro ⟨accepted, size⟩
    obtain ⟨finish, cap, path, word⟩ := legal_has_path head tail accepted.2
    have length : path.length = n := (trail_length path).symm.trans (congrArg List.length word) |>.trans size
    have enumerated := Path.enumerate_complete (List.finRange 63) mem_finRange path
    rw [length] at enumerated
    apply List.mem_flatMap.mpr
    refine ⟨head, List.mem_filter.mpr ⟨mem_finRange head, accepted.1⟩, ?_⟩
    apply List.mem_flatMap.mpr
    exact ⟨finish, List.mem_filter.mpr ⟨mem_finRange finish, cap⟩,
      List.mem_map.mpr ⟨path, enumerated, congrArg (head :: ·) word⟩⟩

theorem enumerated_ship (length : Nat) (word : List Label) (found : word ∈ wordsOfLength length) :
    ∃ cells : List Point, cells ≠ [] ∧ finitePattern cells = alphabet.render (0, 0) word ∧
      returns life 3 (-1, 0) (finitePattern cells) := by
  cases length with
  | zero => simp [wordsOfLength] at found
  | succ n =>
    cases word with
    | nil =>
      obtain ⟨a, _, tails⟩ := List.mem_flatMap.mp found
      obtain ⟨b, _, paths⟩ := List.mem_flatMap.mp tails
      obtain ⟨path, _, impossible⟩ := List.mem_map.mp paths
      cases impossible
    | cons head tail =>
      exact legal_word_spaceship head tail ((wordsOfLength_iff n head tail).mp found).1 (0, 0)

end CVLab.Hickerson
