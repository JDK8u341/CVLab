import CVLab.QuietSeamPlanarBank

namespace CVLab.CausalColumnSeam.QuietProbe

def Observation.place (q : Observation width) (offset : Nat) (fits : offset+width ≤ span) : Observation span where
  center := offset+q.center
  delay := q.delay
  live := q.live
  leftFits := by have h := q.leftFits; omega
  rightFits := by have h := q.rightFits; omega

theorem Observation.place_physical (q : Observation width) (offset : Nat) (fits : offset+width ≤ span)
    (high : Bool) (origin : Int) (line : Int → Bool) (rows : Int → Row) :
    (q.place offset fits).physical high origin line rows ↔ q.physical high (origin+(offset : Int)) line rows := by
  have center : origin+((offset+q.center : Nat) : Int) = origin+(offset : Int)+(q.center : Int) := by omega
  simp only [Observation.physical,Observation.inCone,Observation.place,center]

/-- A hole is indexed by its vertical span. Placement translates the
    child’s queries, and both children read the same exterior. -/
inductive BankForm (Slot : Nat → Type) : Nat → Type where
  | empty : BankForm Slot span
  | observe (query : Observation span) : BankForm Slot span
  | hole (name : Slot span) : BankForm Slot span
  | both (left right : BankForm Slot span) : BankForm Slot span
  | place (offset : Nat) (fits : offset+width ≤ span) (child : BankForm Slot width) : BankForm Slot span

variable {Slot Next Final : Nat → Type}

def BankForm.substitute (bindings : ∀ {n}, Slot n → BankForm Next n) : BankForm Slot span → BankForm Next span
  | .empty => .empty
  | .observe q => .observe q
  | .hole name => bindings name
  | .both left right => .both (left.substitute bindings) (right.substitute bindings)
  | .place offset fits child => .place offset fits (child.substitute bindings)

theorem BankForm.substitute_assoc (form : BankForm Slot span)
    (first : ∀ {n}, Slot n → BankForm Next n) (last : ∀ {n}, Next n → BankForm Final n) :
    (form.substitute first).substitute last = form.substitute (fun name => (first name).substitute last) := by
  induction form with
  | empty | observe | hole => rfl
  | both left right il ir => simp only [substitute,il,ir]
  | place offset fits child ih => simp only [substitute,ih]

def BankForm.compile (bindings : ∀ {n}, Slot n → List (Observation n)) : BankForm Slot span → List (Observation span)
  | .empty => []
  | .observe q => [q]
  | .hole name => bindings name
  | .both left right => left.compile bindings ++ right.compile bindings
  | .place offset fits child => (child.compile bindings).map (fun q => q.place offset fits)

theorem BankForm.compile_substitute (form : BankForm Slot span)
    (replacement : ∀ {n}, Slot n → BankForm Next n) (bindings : ∀ {n}, Next n → List (Observation n)) :
    (form.substitute replacement).compile bindings = form.compile (fun name => (replacement name).compile bindings) := by
  induction form with
  | empty | observe | hole => rfl
  | both left right il ir => simp only [substitute,compile,il,ir]
  | place offset fits child ih => simp only [substitute,compile,ih]

def BankForm.HoldsWith (bindings : ∀ {n}, Slot n → List (Observation n))
    (test : ∀ {n}, Observation n → Int → Prop) :
    {span : Nat} → BankForm Slot span → Int → Prop
  | _, .empty, _ => True
  | _, .observe q, origin => test q origin
  | _, .hole name, origin => ∀ q ∈ bindings name, test q origin
  | _, .both left right, origin => left.HoldsWith bindings test origin ∧ right.HoldsWith bindings test origin
  | _, .place offset _ child, origin => child.HoldsWith bindings test (origin+(offset : Int))

theorem BankForm.compile_with (form : BankForm Slot span) (bindings : ∀ {n}, Slot n → List (Observation n))
    (test : ∀ {n}, Observation n → Int → Prop)
    (coherent : ∀ {width span} (q : Observation width) (offset : Nat) (fits : offset+width ≤ span) (origin : Int),
      test (q.place offset fits) origin ↔ test q (origin+(offset : Int))) (origin : Int) :
    (∀ q ∈ form.compile bindings, test q origin) ↔ form.HoldsWith bindings test origin := by
  induction form generalizing origin with
  | empty => simp [compile,HoldsWith]
  | observe q => simp [compile,HoldsWith]
  | hole name => rfl
  | both left right il ir =>
    simp only [compile,HoldsWith,List.mem_append]
    exact ⟨fun all => ⟨(il origin).mp (fun q mem => all q (.inl mem)),(ir origin).mp (fun q mem => all q (.inr mem))⟩,
      fun ⟨l,r⟩ q mem => mem.elim ((il origin).mpr l q) ((ir origin).mpr r q)⟩
  | place offset fits child ih =>
    simp only [compile,HoldsWith]
    rw [← ih]
    constructor
    · intro all q member
      exact (coherent q offset fits origin).mp (all _ (List.mem_map.mpr ⟨q,member,rfl⟩))
    · intro all placed member
      obtain ⟨q,within,equal⟩ := List.mem_map.mp member
      rw [← equal]
      exact (coherent q offset fits origin).mpr (all q within)

def BankForm.Holds (bindings : ∀ {n}, Slot n → List (Observation n)) (high : Bool) (line : Int → Bool) (rows : Int → Row)
    (form : BankForm Slot span) (origin : Int) : Prop :=
  form.HoldsWith bindings (fun q atY => q.physical high atY line rows) origin

theorem BankForm.compile_physical (form : BankForm Slot span) (bindings : ∀ {n}, Slot n → List (Observation n))
    (high : Bool) (line : Int → Bool) (rows : Int → Row) (origin : Int) :
    (∀ q ∈ form.compile bindings, q.physical high origin line rows) ↔ form.Holds bindings high line rows origin :=
  form.compile_with bindings (fun q atY => q.physical high atY line rows)
    (fun q offset fits atY => q.place_physical offset fits high atY line rows) origin

def BankForm.solves (form : BankForm Slot span) (bindings : ∀ {n}, Slot n → List (Observation n))
    (high : Bool) (origin : Int) (line : Int → Bool) : Bool :=
  solvePlanarBank high origin line (form.compile bindings)

theorem BankForm.solves_exact (form : BankForm Slot span) (bindings : ∀ {n}, Slot n → List (Observation n))
    (high : Bool) (origin : Int) (line : Int → Bool) :
    form.solves bindings high origin line = true ↔ ∃ rows, form.Holds bindings high line rows origin := by
  rw [solves,solvePlanarBank_exact]
  exact exists_congr (fun rows => form.compile_physical bindings high line rows origin)

theorem BankForm.solve_substitute (form : BankForm Slot span) (replacement : ∀ {n}, Slot n → BankForm Next n)
    (bindings : ∀ {n}, Next n → List (Observation n)) (high : Bool) (origin : Int) (line : Int → Bool) :
    (form.substitute replacement).solves bindings high origin line =
      form.solves (fun name => (replacement name).compile bindings) high origin line := by
  simp only [solves,compile_substitute]

end CVLab.CausalColumnSeam.QuietProbe
