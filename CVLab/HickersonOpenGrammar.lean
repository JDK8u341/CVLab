import CVLab.HickersonOpenDynamics
import CVLab.HickersonOpenReader

namespace CVLab.Hickerson.OpenGrammar

open OpenDynamics (End)

abbrev Endpoints := Label × Label

/-- The interface records the first and last panels. The enclosing context
    supplies a predecessor and a successor, independently, at these endpoints. -/
structure Path (a b : Label) where
  tail : List Label
  connected : adjacent edge (a::tail)
  last_eq : End a tail = b

def Path.word {a b : Label} (p : Path a b) : List Label := a::p.tail

theorem Path.ext_tail {a b : Label} {p q : Path a b} (same : p.tail = q.tail) : p=q := by
  cases p
  cases q
  cases same
  rfl

def Path.single (a : Label) : Path a a := ⟨[],trivial,rfl⟩

private theorem adjacent_append (a c : Label) (xs ys : List Label)
    (left : adjacent edge (a::xs)) (right : adjacent edge (c::ys)) (seam : edge (End a xs) c) :
    adjacent edge ((a::xs) ++ (c::ys)) := by
  induction xs generalizing a with
  | nil => exact ⟨seam,right⟩
  | cons b xs ih =>
    exact ⟨left.1,ih b left.2 (by simpa only [End,List.getLast_cons (by simp : b::xs ≠ [])] using seam)⟩

/-- Joining two paths needs exactly their specified seam edge. -/
def Path.join {a b c d : Label} (p : Path a b) (q : Path c d) (seam : edge b c) : Path a d :=
  ⟨p.tail ++ q.word,
    adjacent_append a c p.tail q.tail p.connected q.connected (p.last_eq.symm ▸ seam),
    by
      change ((a::p.tail)++(c::q.tail)).getLast _ = d
      rw [List.getLast_append_of_ne_nil _ (by simp)]
      exact q.last_eq⟩

theorem Path.word_join {a b c d : Label} (p : Path a b) (q : Path c d) (seam : edge b c) :
    (p.join q seam).word = p.word ++ q.word := rfl

theorem Path.join_assoc {a b c d e f : Label} (p : Path a b) (q : Path c d) (r : Path e f)
    (first : edge b c) (second : edge d e) :
    (p.join q first).join r second = p.join (q.join r second) first :=
  Path.ext_tail (by simp [Path.join,Path.word,List.append_assoc])

def Path.decode {a b : Label} (p : Path a b) (origin : Point) : Config :=
  alphabet.render origin p.word

theorem Path.decode_inj {a b : Label} (p q : Path a b) (o anchor : Point) :
    p.decode o = q.decode anchor ↔ o=anchor ∧ p=q := by
  rw [Path.decode,Path.decode]
  constructor
  · intro eq
    have ⟨where_,word⟩ := (OpenReader.render_eq_iff o anchor a a p.tail q.tail p.connected q.connected).mp eq
    exact ⟨where_,Path.ext_tail (List.cons.inj word).2⟩
  · rintro ⟨rfl,rfl⟩
    rfl

private theorem legalEnd (a : Label) (xs : List Label)
    (edges : adjacent edge (a::xs)) (cap : finishes (End a xs) = true) : TailLegal a xs := by
  induction xs generalizing a with
  | nil => exact cap
  | cons b xs ih =>
    exact ⟨edges.1,ih b edges.2 (by simpa only [End,List.getLast_cons (by simp : b::xs ≠ [])] using cap)⟩

theorem Path.closed {a b : Label} (p : Path a b) (first : starts a = true) (last : finishes b = true) :
    Legal a p.tail := ⟨first,legalEnd a p.tail p.connected (p.last_eq.symm ▸ last)⟩

theorem Path.closed_return {a b : Label} (p : Path a b) (first : starts a = true) (last : finishes b = true)
    (origin : Point) : returns life 3 (-1,0) (p.decode origin) :=
  every_legal_word_returns a p.tail (p.closed first last) origin

private theorem advanceConnected (a : Label) (xs : List Label) (good : adjacent edge (a::xs)) :
    adjacent edge ((a::xs).map advance) := by
  induction xs generalizing a with
  | nil => trivial
  | cons b ys ih => exact ⟨(edgePhaseAndShift a b good.1).1,ih b good.2⟩

def Path.phase {a b : Label} (p : Path a b) : Path (advance a) (advance b) :=
  ⟨p.tail.map advance,advanceConnected a _ p.connected, by
    change ((a::p.tail).map advance).getLast _ = advance b
    rw [List.getLast_map]
    exact congrArg advance p.last_eq⟩

theorem Path.phase_join {a b c d : Label} (p : Path a b) (q : Path c d) (seam : edge b c) :
    (p.join q seam).phase = p.phase.join q.phase (edgePhaseAndShift b c seam).1 :=
  Path.ext_tail (by simp [Path.join,Path.phase,Path.word,List.map_append])

/-- On the fragment's slab, one Life step in a certified boundary context
    is exactly phase transport of the same typed path. -/
theorem Path.step_rows {a b : Label} (path : Path a b)
    (before after : Option Label) (start : Before before a) (finish : After b after)
    (origin p : Point) (lower : origin.2 ≤ p.2)
    (upper : p.2 < origin.2 + stackHeight alphabet.stride path.word) :
    step life (OpenDynamics.surrounded origin before after a path.tail) p =
      path.phase.decode (add origin (anchorShift a)) p :=
  OpenDynamics.step_rows origin before after a path.tail start path.connected (path.last_eq.symm ▸ finish) p lower upper

/-- Endpoint-typed slots preserve the identities of inputs. The binding
    function interprets all occurrences of the same slot by the same path. -/
inductive Form (Slot : Endpoints → Type) : Label → Label → Type where
  | single (label : Label) : Form Slot label label
  | slot : Slot (a,b) → Form Slot a b
  | join : Form Slot a b → Form Slot c d → edge b c → Form Slot a d

def Form.eval {Slot : Endpoints → Type} :
    Form Slot a b → (∀ {u v}, Slot (u,v) → Path u v) → Path a b
  | .single label, _ => Path.single label
  | .slot name, input => input name
  | .join p q seam, input => (p.eval input).join (q.eval input) seam

def Form.substitute {Slot Next : Endpoints → Type} :
    Form Slot a b → (∀ {u v}, Slot (u,v) → Form Next u v) → Form Next a b
  | .single a, _ => .single a
  | .slot name, replace => replace name
  | .join p q seam, replace => .join (p.substitute replace) (q.substitute replace) seam

theorem Form.eval_substitute {Slot Next : Endpoints → Type} (form : Form Slot a b)
    (replace : ∀ {u v}, Slot (u,v) → Form Next u v)
    (input : ∀ {u v}, Next (u,v) → Path u v) :
    (form.substitute replace).eval input = form.eval (fun name => (replace name).eval input) := by
  induction form with
  | single a => rfl
  | slot name => rfl
  | join p q seam hp hq => simp only [substitute,eval,hp,hq]

theorem Form.substitute_assoc {Slot Mid Next : Endpoints → Type} (form : Form Slot a b)
    (first : ∀ {u v}, Slot (u,v) → Form Mid u v)
    (second : ∀ {u v}, Mid (u,v) → Form Next u v) :
    (form.substitute first).substitute second =
      form.substitute (fun name => (first name).substitute second) := by
  induction form with
  | single a => rfl
  | slot name => rfl
  | join p q seam hp hq => simp only [substitute,hp,hq]

/-- Emit each panel occurrence once, beneath a supplied output suffix.
    No join materializes an intermediate appended word. -/
def Form.emit {Slot : Endpoints → Type} :
    Form Slot a b → (∀ {u v}, Slot (u,v) → Path u v) → List Label → List Label
  | .single a, _, tail => a::tail
  | .slot name, input, tail => (input name).word ++ tail
  | .join p q _, input, tail => p.emit input (q.emit input tail)

theorem Form.emit_eq {Slot : Endpoints → Type} (form : Form Slot a b)
    (input : ∀ {u v}, Slot (u,v) → Path u v) (tail : List Label) :
    form.emit input tail = (form.eval input).word ++ tail := by
  induction form generalizing tail with
  | single a => rfl
  | slot name => rfl
  | join p q seam hp hq => simp only [emit,hp,hq,eval,Path.word_join,List.append_assoc]

def Form.decode {Slot : Endpoints → Type} (form : Form Slot a b)
    (input : ∀ {u v}, Slot (u,v) → Path u v) (origin : Point) : Config :=
  alphabet.render origin (form.emit input [])

theorem Form.decode_exact {Slot : Endpoints → Type} (form : Form Slot a b)
    (input : ∀ {u v}, Slot (u,v) → Path u v) (origin : Point) :
    form.decode input origin = (form.eval input).decode origin := by
  simp [decode,emit_eq,Path.decode]

theorem Form.decode_substitute {Slot Next : Endpoints → Type} (form : Form Slot a b)
    (replace : ∀ {u v}, Slot (u,v) → Form Next u v)
    (input : ∀ {u v}, Next (u,v) → Path u v) (origin : Point) :
    (form.substitute replace).decode input origin =
      form.decode (fun name => (replace name).eval input) origin := by
  rw [decode_exact,decode_exact,eval_substitute]

/-- Dropping a valid continuation can change the very last output row
    of an open panel, even if the queried cell belongs to the panel. -/
theorem isolated_panel_counterexample :
    step life (alphabet.render (0,0) [0]) (-1,5) ≠
      step life (OpenDynamics.surrounded (0,0) none (some 24) 0 []) (-1,5) := by
  decide +kernel

end CVLab.Hickerson.OpenGrammar
