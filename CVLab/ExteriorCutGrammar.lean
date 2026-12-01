import CVLab.ExteriorCutBanks
import CVLab.QuietSeamBankGrammar
import CVLab.ExteriorCutSparse
import CVLab.PackedExteriorBank

namespace CVLab.CausalColumnSeam.ExteriorCut

open QuietProbe (BankForm)

variable {Slot Next Final : Nat → Type}

abbrev Requests (tracked span : Nat) := Fin (tracked+1) → List (QuietProbe.Observation span)

structure Form (Slot : Nat → Type) (tracked span : Nat) where
  project : Fin (tracked+1) → BankForm Slot span

def Form.observe (stage : Fin (tracked+1)) (q : QuietProbe.Observation span) : Form Slot tracked span :=
  ⟨fun i => if i = stage then .observe q else .empty⟩

def Form.hole (name : Slot span) : Form Slot tracked span := ⟨fun _ => .hole name⟩

def Form.both (left right : Form Slot tracked span) : Form Slot tracked span :=
  ⟨fun i => .both (left.project i) (right.project i)⟩

def Form.place (offset : Nat) (fits : offset+width ≤ span) (child : Form Slot tracked width) : Form Slot tracked span :=
  ⟨fun i => .place offset fits (child.project i)⟩

def Form.substitute (form : Form Slot tracked span) (replace : ∀ {n}, Slot n → Form Next tracked n) : Form Next tracked span :=
  ⟨fun stage => (form.project stage).substitute (fun name => (replace name).project stage)⟩

theorem Form.substitute_assoc (form : Form Slot tracked span) (first : ∀ {n}, Slot n → Form Next tracked n)
    (last : ∀ {n}, Next n → Form Final tracked n) :
    (form.substitute first).substitute last = form.substitute (fun name => (first name).substitute last) := by
  simp only [substitute,BankForm.substitute_assoc]

def Form.compile (form : Form Slot tracked span) (bindings : ∀ {n}, Slot n → Requests tracked n)
    (time : Fin (tracked+1) → Fin (depth+1)) : Bank depth tracked span :=
  ⟨time,fun stage => (form.project stage).compile (fun name => (bindings name) stage)⟩

theorem Form.compile_substitute (form : Form Slot tracked span) (replace : ∀ {n}, Slot n → Form Next tracked n)
    (bindings : ∀ {n}, Next n → Requests tracked n) (time : Fin (tracked+1) → Fin (depth+1)) :
    (form.substitute replace).compile bindings time = form.compile (fun name => ((replace name).compile bindings time).requests) time := by
  simp only [compile,substitute,BankForm.compile_substitute]

theorem physical_place (q : QuietProbe.Observation height) (offset : Nat) (fits : offset+height ≤ span)
    (high : Bool) (phase : Nat) (origin : Int) (line : Int → Bool) (rows : Int → Row width) :
    physical (q.place offset fits) high phase origin line rows ↔ physical q high phase (origin+(offset : Int)) line rows := by
  have center : origin+((offset+q.center : Nat) : Int) = origin+(offset : Int)+(q.center : Int) := by omega
  simp only [physical,QuietProbe.Observation.inCone,QuietProbe.Observation.place,center]

def Form.Holds (form : Form Slot tracked span) (bindings : ∀ {n}, Slot n → Requests tracked n)
    (time : Fin (tracked+1) → Fin (depth+1)) (high : Bool) (origin : Int) (line : Int → Bool) (rows : Int → Row width) : Prop :=
  ∀ stage, (form.project stage).HoldsWith (fun name => (bindings name) stage)
    (fun q atY => physical q high (time stage).val atY line rows) origin

theorem Form.compile_physical (form : Form Slot tracked span) (bindings : ∀ {n}, Slot n → Requests tracked n)
    (time : Fin (tracked+1) → Fin (depth+1)) (high : Bool) (origin : Int) (line : Int → Bool) (rows : Int → Row width) :
    (form.compile bindings time).Holds high origin line rows ↔ form.Holds bindings time high origin line rows := by
  apply forall_congr'
  intro stage
  exact (form.project stage).compile_with (fun name => (bindings name) stage)
    (fun q atY => physical q high (time stage).val atY line rows)
    (fun q off fits atY => physical_place q off fits high (time stage).val atY line rows) origin

def Form.verify (form : Form Slot tracked span) (bindings : ∀ {n}, Slot n → Requests tracked n)
    (time : Fin (tracked+1) → Fin (depth+1)) (high : Bool) (origin : Int) (line : Int → Bool) (rows : Int → Row width) : Bool :=
  (form.compile bindings time).verify high origin line rows

theorem Form.verify_exact (form : Form Slot tracked span) (bindings : ∀ {n}, Slot n → Requests tracked n)
    (time : Fin (tracked+1) → Fin (depth+1)) (high : Bool) (origin : Int) (line : Int → Bool) (rows : Int → Row width) :
    form.verify bindings time high origin line rows = true ↔ form.Holds bindings time high origin line rows := by
  rw [verify,Bank.verify_exact,form.compile_physical]

def Form.verifyPacked (form : Form Slot tracked span) (bindings : ∀ {n}, Slot n → Requests tracked n)
    (time : Fin (tracked+1) → Fin (depth+1)) (high : Bool) (origin : Int) (line : Int → Bool) (rows : Int → Row width) : Bool :=
  (form.compile bindings time).verifyPacked high origin line rows

theorem Form.verifyPacked_exact (form : Form Slot tracked span) (bindings : ∀ {n}, Slot n → Requests tracked n)
    (time : Fin (tracked+1) → Fin (depth+1)) (high : Bool) (origin : Int) (line : Int → Bool) (rows : Int → Row width) :
    form.verifyPacked bindings time high origin line rows = true ↔ form.Holds bindings time high origin line rows := by
  rw [verifyPacked,Bank.verifyPacked_exact,form.compile_physical]

def Form.solves (form : Form Slot tracked span) (bindings : ∀ {n}, Slot n → Requests tracked n)
    (time : Fin (tracked+1) → Fin (depth+1)) (high : Bool) (origin : Int) (line : Int → Bool) (width : Nat) : Bool :=
  (form.compile bindings time).accepts high origin line width

theorem Form.solves_exact (form : Form Slot tracked span) (bindings : ∀ {n}, Slot n → Requests tracked n)
    (time : Fin (tracked+1) → Fin (depth+1)) (high : Bool) (origin : Int) (line : Int → Bool) (width : Nat) :
    form.solves bindings time high origin line width = true ↔ ∃ rows : Int → Row width, form.Holds bindings time high origin line rows := by
  rw [solves,Bank.accepts_complete]
  exact exists_congr (form.compile_physical bindings time high origin line)

def Form.solvesSparse (form : Form Slot tracked span) (bindings : ∀ {n}, Slot n → Requests tracked n)
    (time : Fin (tracked+1) → Fin (depth+1)) (high : Bool) (origin : Int) (line : Int → Bool) (width : Nat) : Bool :=
  (form.compile bindings time).acceptsSparse high origin line width

theorem Form.solvesSparse_exact (form : Form Slot tracked span) (bindings : ∀ {n}, Slot n → Requests tracked n)
    (time : Fin (tracked+1) → Fin (depth+1)) (high : Bool) (origin : Int) (line : Int → Bool) (width : Nat) :
    form.solvesSparse bindings time high origin line width = true ↔ ∃ rows : Int → Row width, form.Holds bindings time high origin line rows := by
  rw [solvesSparse,Bank.acceptsSparse_exact]
  exact exists_congr (form.compile_physical bindings time high origin line)

def Form.solvesMoving (form : Form Slot tracked span) (bindings : ∀ {n}, Slot n → Requests tracked n)
    (time : Fin (tracked+1) → Fin (depth+1)) (high : Bool) (origin : Int) (line : Int → Bool) (width : Nat) : Bool :=
  (form.compile bindings time).acceptsMoving high origin line width

theorem Form.solvesMoving_exact (form : Form Slot tracked span) (bindings : ∀ {n}, Slot n → Requests tracked n)
    (time : Fin (tracked+1) → Fin (depth+1)) (high : Bool) (origin : Int) (line : Int → Bool) (width : Nat) :
    form.solvesMoving bindings time high origin line width = true ↔ ∃ rows : Int → Row width, form.Holds bindings time high origin line rows := by
  rw [solvesMoving,Bank.acceptsMoving_exact]
  exact exists_congr (form.compile_physical bindings time high origin line)

theorem Form.solves_substitute (form : Form Slot tracked span) (replace : ∀ {n}, Slot n → Form Next tracked n)
    (bindings : ∀ {n}, Next n → Requests tracked n) (time : Fin (tracked+1) → Fin (depth+1))
    (high : Bool) (origin : Int) (line : Int → Bool) (width : Nat) :
    (form.substitute replace).solves bindings time high origin line width =
      form.solves (fun name => ((replace name).compile bindings time).requests) time high origin line width := by
  simp only [solves,compile_substitute]

theorem Form.solvesMoving_substitute (form : Form Slot tracked span) (replace : ∀ {n}, Slot n → Form Next tracked n)
    (bindings : ∀ {n}, Next n → Requests tracked n) (time : Fin (tracked+1) → Fin (depth+1))
    (high : Bool) (origin : Int) (line : Int → Bool) (width : Nat) :
    (form.substitute replace).solvesMoving bindings time high origin line width =
      form.solvesMoving (fun name => ((replace name).compile bindings time).requests) time high origin line width := by
  simp only [solvesMoving,compile_substitute]

end CVLab.CausalColumnSeam.ExteriorCut
