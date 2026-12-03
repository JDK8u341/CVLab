import CVLab.HickersonOpenGrammar

namespace CVLab.Hickerson.OpenGrammar

private theorem after_append (origin : Point) (xs ys : List Label) :
    alphabet.afterWord origin (xs++ys) = alphabet.afterWord (alphabet.afterWord origin xs) ys := by
  induction xs generalizing origin with
  | nil => rfl
  | cons a xs ih => exact ih _

private theorem after_shift (shiftBy origin : Point) (xs : List Label) :
    alphabet.afterWord (add shiftBy origin) xs = add shiftBy (alphabet.afterWord origin xs) := by
  induction xs generalizing origin with
  | nil => rfl
  | cons a xs ih =>
    simp only [StackAlphabet.afterWord]
    have assoc : add (add shiftBy origin) (alphabet.stride a) =
        add shiftBy (add origin (alphabet.stride a)) := by simp [add,Int.add_assoc]
    rw [assoc,ih]

private theorem render_before (origin : Point) (xs ys : List Label) (p : Point)
    (above : p.2 < (alphabet.afterWord origin xs).2) :
    alphabet.render origin (xs++ys) p = alphabet.render origin xs p := by
  induction xs generalizing origin with
  | nil =>
    cases ys with
    | nil => rfl
    | cons a ys =>
      have pos := alphabet.positive a
      change p.2 < origin.2 at above
      simp only [List.nil_append,StackAlphabet.render,joinRows,if_pos (show p.2 < origin.2+(alphabet.stride a).2 by omega)]
      exact alphabet.supported _ _ (Or.inl (by dsimp [sub]; omega))
  | cons a xs ih =>
    simp only [List.cons_append,StackAlphabet.render,joinRows]
    split
    · rfl
    · exact ih _ above

/-- The stored displacement gives the next fragment's anchor. The reader
    receives coordinates relative to its own anchor. -/
structure View (a b : Label) where
  extent : Point
  read : Config

/-- The mathematical path appears only in a proposition. The compiler does
    not pass it as a dependent index into a runtime function. -/
def View.Correct {a b : Label} (view : View a b) (path : Path a b) : Prop :=
  view.extent = alphabet.afterWord (0,0) path.word ∧ view.read = path.decode (0,0)

def View.ofPath {a b : Label} (p : Path a b) : View a b :=
  ⟨alphabet.afterWord (0,0) p.word,p.decode (0,0)⟩

theorem View.ofPath_exact {a b : Label} (p : Path a b) : (View.ofPath p).Correct p :=
  ⟨rfl,rfl⟩

/-- Each query uses only the reader on the side of the seam that owns its
    row. Existing views are captured directly and can be shared by slots. -/
@[noinline] def joinRead (cut : Point) (top bottom : Config) : Config :=
  fun p => if p.2 < cut.2 then top p else bottom (sub p cut)

def View.join {a b c d : Label} (left : View a b) (right : View c d) (_seam : edge b c) : View a d :=
  ⟨add left.extent right.extent,joinRead left.extent left.read right.read⟩

theorem View.join_exact {a b c d : Label} (left : View a b) (right : View c d) (seam : edge b c)
    {p : Path a b} {q : Path c d} (lp : left.Correct p) (rq : right.Correct q) :
    (left.join right seam).Correct (p.join q seam) := by
  obtain ⟨lExtent,lRead⟩ := lp
  obtain ⟨rExtent,rRead⟩ := rq
  constructor
  · change add left.extent right.extent = _
    rw [Path.word_join,after_append,← lExtent,rExtent,← after_shift]
    simp [add]
  · funext point
    simp only [View.join,joinRead,lRead,rRead,Path.decode,Path.word_join]
    by_cases above : point.2 < left.extent.2
    · rw [if_pos above]
      exact (render_before _ _ _ _ (lExtent ▸ above)).symm
    · rw [if_neg above]
      have atPoint := congrFun (alphabet.render_shift left.extent (0,0) q.word) point
      have move : add left.extent (0,0) = left.extent := by simp [add]
      rw [move] at atPoint
      have tail := alphabet.render_after_prefix (0,0) p.word q.word point
        (lExtent ▸ Int.le_of_not_gt above)
      rw [← lExtent] at tail
      exact atPoint.trans tail.symm

/-- Bindings may point to previously constructed views. This compiler
    stores a seam traversal and never constructs the flattened path. -/
def Form.compile {Slot : Endpoints → Type} (cache : ∀ {u v}, Slot (u,v) → View u v) :
    Form Slot a b → View a b
  | .single label => View.ofPath (Path.single label)
  | .slot name => cache name
  | .join p q seam => (p.compile cache).join (q.compile cache) seam

theorem Form.compile_exact {Slot : Endpoints → Type} (form : Form Slot a b)
    (binding : ∀ {u v}, Slot (u,v) → Path u v)
    (cache : ∀ {u v}, Slot (u,v) → View u v)
    (valid : ∀ {u v} (name : Slot (u,v)), (cache name).Correct (binding name)) :
    (form.compile cache).Correct (form.eval binding) := by
  induction form with
  | single c => exact View.ofPath_exact _
  | slot name => exact valid name
  | join p q seam hp hq => exact View.join_exact _ _ seam hp hq

theorem View.read_at {a b : Label} {p : Path a b} (view : View a b) (valid : view.Correct p)
    (origin : Point) : shift origin view.read = p.decode origin := by
  rw [valid.2,Path.decode,alphabet.render_shift]
  simp [add,Path.decode]

@[noinline] def View.window {a b : Label} (view : View a b) (origin : Point) (sites : List Point) : List Bool :=
  sites.map (shift origin view.read)

theorem View.window_exact {a b : Label} {p : Path a b} (view : View a b) (valid : view.Correct p)
    (origin : Point) (sites : List Point) :
    view.window origin sites = sites.map (p.decode origin) := by rw [View.window,view.read_at valid]

/-- The mathematical path described by the doubled view. -/
def Path.doublePower {a b : Label} (p : Path a b) (seam : edge b a) : Nat → Path a b
  | 0 => p
  | n+1 =>
    let half := p.doublePower seam n
    half.join half seam

/-- Share the previous view on both sides of each join. -/
def View.doublePower {a b : Label} (view : View a b) (seam : edge b a) : Nat → View a b
  | 0 => view
  | n+1 =>
    let half := view.doublePower seam n
    half.join half seam

theorem View.double_exact {a b : Label} {p : Path a b} (view : View a b) (valid : view.Correct p)
    (seam : edge b a) (n : Nat) : (view.doublePower seam n).Correct (p.doublePower seam n) := by
  induction n with
  | zero => exact valid
  | succ n ih => exact View.join_exact _ _ seam ih ih

theorem View.double_extent {a b : Label} (view : View a b) (seam : edge b a) (n : Nat) :
    (view.doublePower seam n).extent =
      ((2^(n : Nat) : Int)*view.extent.1,(2^(n : Nat) : Int)*view.extent.2) := by
  induction n with
  | zero => simp [View.doublePower]
  | succ n ih =>
    change add (view.doublePower seam n).extent (view.doublePower seam n).extent = _
    rw [ih,Int.pow_succ,Int.mul_comm _ 2]
    simp only [add,Int.mul_assoc,Prod.mk.injEq]
    omega

theorem Path.double_length {a b : Label} (path : Path a b) (seam : edge b a) (n : Nat) :
    (path.doublePower seam n).word.length = 2^n*path.word.length := by
  induction n with
  | zero => simp [Path.doublePower]
  | succ n ih =>
    change ((path.doublePower seam n).join (path.doublePower seam n) seam).word.length = _
    rw [Path.word_join,List.length_append,ih,Nat.pow_succ,Nat.mul_comm _ 2,Nat.mul_assoc]
    omega

theorem View.closed_return {a b : Label} {p : Path a b} (view : View a b) (valid : view.Correct p)
    (first : starts a = true) (last : finishes b = true) (origin : Point) :
    returns life 3 (-1,0) (shift origin view.read) := by
  rw [view.read_at valid]
  exact p.closed_return first last origin

end CVLab.Hickerson.OpenGrammar
