import Std

namespace CVLab

universe u

inductive Path {Vertex : Type u} (edge : Vertex → Vertex → Prop) : Vertex → Vertex → Type u where
  | empty (v : Vertex) : Path edge v v
  | prepend {a b c : Vertex} : edge a b → Path edge b c → Path edge a c

namespace Path

variable {Vertex : Type u} {edge : Vertex → Vertex → Prop} {a b c d : Vertex}

def append : {a b c : Vertex} → Path edge a b → Path edge b c → Path edge a c
  | _, _, _, .empty _, rest => rest
  | _, _, _, .prepend link tail, rest => .prepend link (tail.append rest)

theorem append_assoc (p : Path edge a b) (q : Path edge b c) (r : Path edge c d) :
    (p.append q).append r = p.append (q.append r) := by
  induction p with
  | empty => rfl
  | prepend link tail ih => simp only [append, ih]

def length : {a b : Vertex} → Path edge a b → Nat
  | _, _, .empty _ => 0
  | _, _, .prepend _ tail => tail.length + 1

@[nospecialize]
def enumerate [DecidableEq Vertex] [DecidableRel edge] (vertices : List Vertex) :
    (size : Nat) → (start finish : Vertex) → List (Path edge start finish)
  | 0, a, b => if h : a = b then [h ▸ Path.empty a] else []
  | size + 1, a, b => vertices.flatMap fun middle =>
      if link : edge a middle then
        (enumerate vertices size middle b).map (Path.prepend link)
      else []

theorem enumerate_complete [DecidableEq Vertex] [DecidableRel edge] (vertices : List Vertex)
    (covers : ∀ v, v ∈ vertices) (path : Path edge a b) :
    path ∈ enumerate vertices path.length a b := by
  induction path with
  | empty => simp [length, enumerate]
  | @prepend a b c link tail ih =>
    apply List.mem_flatMap.mpr
    refine ⟨b, covers b, ?_⟩
    rw [dif_pos link]
    exact List.mem_map.mpr ⟨tail, ih, rfl⟩

theorem enumerate_length [DecidableEq Vertex] [DecidableRel edge] (vertices : List Vertex)
    (size : Nat) (path : Path edge a b) (member : path ∈ enumerate vertices size a b) :
    path.length = size := by
  induction size generalizing a b with
  | zero =>
    by_cases h : a = b
    · subst b
      have pathEq : path = .empty a := by simpa [enumerate] using member
      simp [pathEq, length]
    · simp [enumerate, h] at member
  | succ size ih =>
    unfold enumerate at member
    obtain ⟨middle, _, memTail⟩ := List.mem_flatMap.mp member
    by_cases h : edge a middle
    · rw [dif_pos h] at memTail
      obtain ⟨tail, tailMember, rfl⟩ := List.mem_map.mp memTail
      simp only [length, ih tail tailMember]
    · simp [h] at memTail

end Path

inductive Term {Vertex : Type u} (edge : Vertex → Vertex → Prop) : Vertex → Vertex → Type u where
  | empty (v : Vertex) : Term edge v v
  | atom {a b : Vertex} : edge a b → Term edge a b
  | join {a b c : Vertex} : Term edge a b → Term edge b c → Term edge a c

namespace Term

variable {Vertex : Type u} {edge : Vertex → Vertex → Prop} {a b c d : Vertex}

def normalize : {a b : Vertex} → Term edge a b → Path edge a b
  | _, _, .empty v => .empty v
  | _, _, .atom link => .prepend link (.empty _)
  | _, _, .join left right => left.normalize.append right.normalize

def ofPath : {a b : Vertex} → Path edge a b → Term edge a b
  | _, _, .empty v => .empty v
  | _, _, .prepend link rest => .join (.atom link) (ofPath rest)

theorem normalize_ofPath (path : Path edge a b) : (ofPath path).normalize = path := by
  induction path with
  | empty => rfl
  | prepend link tail ih => simp [ofPath, normalize, Path.append, ih]

theorem normalize_assoc (p : Term edge a b) (q : Term edge b c) (r : Term edge c d) :
    ((p.join q).join r).normalize = (p.join (q.join r)).normalize :=
  Path.append_assoc p.normalize q.normalize r.normalize

end Term

/-- A term with a typed slot between two existing fragments. -/
structure Frame {Vertex : Type u} (edge : Vertex → Vertex → Prop) (a b c d : Vertex) where
  left : Term edge a b
  right : Term edge c d

def Frame.fill {Vertex : Type u} {edge : Vertex → Vertex → Prop} {a b c d : Vertex}
    (frame : Frame edge a b c d) (filler : Term edge b c) : Term edge a d :=
  frame.left.join (filler.join frame.right)

end CVLab
