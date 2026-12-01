import CVLab.QuietSeamMixedBank
import CVLab.QuietSeamSecondGrammar

namespace CVLab.CausalColumnSeam.SecondCut

open QuietProbe (BankForm)

variable {Slot Next Final : Nat → Type}

/-- Two stage projections of a grammar. A hole can bind a fragment with
    requests in both stages, on the same exterior and with the same span. -/
structure MixedForm (Slot : Nat → Type) (span : Nat) where
  early : BankForm Slot span
  late : BankForm Slot span

def MixedForm.hole (name : Slot span) : MixedForm Slot span := ⟨.hole name,.hole name⟩

def MixedForm.both (left right : MixedForm Slot span) : MixedForm Slot span :=
  ⟨.both left.early right.early,.both left.late right.late⟩

def MixedForm.place (offset : Nat) (fits : offset+width ≤ span) (child : MixedForm Slot width) : MixedForm Slot span :=
  ⟨.place offset fits child.early,.place offset fits child.late⟩

def MixedForm.substitute (form : MixedForm Slot span) (replace : ∀ {n}, Slot n → MixedForm Next n) : MixedForm Next span :=
  ⟨form.early.substitute (fun name => (replace name).early),form.late.substitute (fun name => (replace name).late)⟩

theorem MixedForm.substitute_assoc (form : MixedForm Slot span)
    (first : ∀ {n}, Slot n → MixedForm Next n) (last : ∀ {n}, Next n → MixedForm Final n) :
    (form.substitute first).substitute last = form.substitute (fun name => (first name).substitute last) := by
  simp only [substitute,BankForm.substitute_assoc]

def MixedForm.compile (form : MixedForm Slot span) (bindings : ∀ {n}, Slot n → MixedBank n) : MixedBank span :=
  ⟨form.early.compile (fun name => (bindings name).early),form.late.compile (fun name => (bindings name).late)⟩

theorem MixedForm.compile_substitute (form : MixedForm Slot span) (replace : ∀ {n}, Slot n → MixedForm Next n)
    (bindings : ∀ {n}, Next n → MixedBank n) :
    (form.substitute replace).compile bindings = form.compile (fun name => (replace name).compile bindings) := by
  simp only [compile,substitute,BankForm.compile_substitute]

def MixedForm.Holds (form : MixedForm Slot span) (bindings : ∀ {n}, Slot n → MixedBank n)
    (high : Bool) (origin : Int) (line : Int → Bool) (rows : Int → Row) : Prop :=
  form.early.HoldsWith (fun name => (bindings name).early) (fun q atY => firstPhysical q high atY line rows) origin ∧
  form.late.HoldsWith (fun name => (bindings name).late) (fun q atY => physical q high atY line rows) origin

theorem MixedForm.compile_physical (form : MixedForm Slot span) (bindings : ∀ {n}, Slot n → MixedBank n)
    (high : Bool) (origin : Int) (line : Int → Bool) (rows : Int → Row) :
    (form.compile bindings).physical high origin line rows ↔ form.Holds bindings high origin line rows := by
  unfold MixedBank.physical compile Holds
  exact and_congr
    (form.early.compile_with (fun name => (bindings name).early) (fun q atY => firstPhysical q high atY line rows)
      (fun q off fits atY => q.place_physical off fits high atY line _) origin)
    (form.late.compile_with (fun name => (bindings name).late) (fun q atY => physical q high atY line rows)
      (fun q off fits atY => physical_place q off fits high atY line rows) origin)

def MixedForm.solves (form : MixedForm Slot span) (bindings : ∀ {n}, Slot n → MixedBank n)
    (high : Bool) (origin : Int) (line : Int → Bool) : Bool :=
  (form.compile bindings).accepts high origin line

theorem MixedForm.solves_exact (form : MixedForm Slot span) (bindings : ∀ {n}, Slot n → MixedBank n)
    (high : Bool) (origin : Int) (line : Int → Bool) :
    form.solves bindings high origin line = true ↔ ∃ rows, form.Holds bindings high origin line rows := by
  rw [solves,MixedBank.accepts_exact]
  exact exists_congr (form.compile_physical bindings high origin line)

theorem MixedForm.solves_substitute (form : MixedForm Slot span) (replace : ∀ {n}, Slot n → MixedForm Next n)
    (bindings : ∀ {n}, Next n → MixedBank n) (high : Bool) (origin : Int) (line : Int → Bool) :
    (form.substitute replace).solves bindings high origin line =
      form.solves (fun name => (replace name).compile bindings) high origin line := by
  simp only [solves,compile_substitute]

end CVLab.CausalColumnSeam.SecondCut
