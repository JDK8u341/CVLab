import CVLab.SignedPorts

namespace CVLab

universe u v w z

abbrev SignedInterface (Input : Type u) (Output : Type v) := Output → SignedPort Input

namespace SignedInterface

variable {Input : Type u} {Output : Type v}

def reads (interface : SignedInterface Input Output) (inputs : Input → Bool) (outputs : Output → Bool) : Prop :=
  ∀ port, outputs port = (interface port).eval inputs

def realizable (interface : SignedInterface Input Output) (outputs : Output → Bool) : Prop :=
  ∃ inputs, interface.reads inputs outputs

def substitute {Middle : Type w} (outer : SignedInterface Input Middle)
    (inner : SignedInterface Middle Output) : SignedInterface Input Output :=
  fun port => (inner port).subst outer

theorem substitute_assoc {Middle : Type w} {Inner : Type z}
    (outer : SignedInterface Input Middle) (child : SignedInterface Middle Inner) (inner : SignedInterface Inner Output) :
    substitute (substitute outer child) inner = substitute outer (substitute child inner) := by
  funext port
  exact (SignedPort.subst_assoc child outer (inner port)).symm

theorem substitute_reads_iff {Middle : Type w} (outer : SignedInterface Input Middle)
    (inner : SignedInterface Middle Output) (inputs : Input → Bool) (outputs : Output → Bool) :
    (substitute outer inner).reads inputs outputs ↔
      ∃ middle, outer.reads inputs middle ∧ inner.reads middle outputs := by
  constructor
  · intro combined
    refine ⟨fun port => (outer port).eval inputs,fun _ => rfl,?_⟩
    intro port
    simpa only [substitute,SignedPort.eval_subst] using combined port
  · rintro ⟨middle,outerReads,innerReads⟩ port
    have middleEq : middle = fun position => (outer position).eval inputs := funext outerReads
    simpa only [substitute,SignedPort.eval_subst,← middleEq] using innerReads port

/-- One common input assignment realizes all typed slots. Projection may
    hide slots while keeping the names shared by their remaining outputs. -/
theorem projection_iff {Port : Type w} (interface : SignedInterface Input Output)
    (expose : Port → Output) (values : Port → Bool) :
    realizable (interface ∘ expose : SignedInterface Input Port) values ↔
      ∃ complete, interface.realizable complete ∧ ∀ port, complete (expose port) = values port := by
  constructor
  · rintro ⟨bits,agrees⟩
    exact ⟨fun port => (interface port).eval bits,⟨bits,fun _ => rfl⟩,fun port => (agrees port).symm⟩
  · rintro ⟨complete,⟨bits,agrees⟩,restrict⟩
    exact ⟨bits,fun port => (restrict port).symm.trans (agrees (expose port))⟩

/-- Unary pins and the parity between ports on the same input describe the
    entire output relation. Distinct input names have independent values. -/
theorem realizable_iff (interface : SignedInterface Input Output) (outputs : Output → Bool) :
    interface.realizable outputs ↔
      (∀ port value, interface port = .const value → outputs port = value) ∧
      (∀ first second name flipFirst flipSecond,
        interface first = .lit name flipFirst → interface second = .lit name flipSecond →
        Bool.xor (outputs first) (outputs second) = Bool.xor flipFirst flipSecond) := by
  constructor
  · rintro ⟨bits,agrees⟩
    constructor
    · intro port value fixed
      simpa only [fixed,SignedPort.eval] using agrees port
    · intro first second name a b linkedA linkedB
      rw [agrees first,agrees second,linkedA,linkedB]
      have cancel : ∀ x y z : Bool, Bool.xor (Bool.xor x y) (Bool.xor x z) = Bool.xor y z := by decide
      exact cancel (bits name) a b
  · rintro ⟨fixed,parity⟩
    classical
    let occurs (name : Input) : Prop := ∃ port flip, interface port = .lit name flip
    let bits (name : Input) := if proof : occurs name then
      Bool.xor (outputs (Classical.choose proof)) (Classical.choose (Classical.choose_spec proof))
      else false
    refine ⟨bits,?_⟩
    intro port
    cases entry : interface port with
    | const value => exact fixed port value entry
    | lit name flip =>
      have present : occurs name := ⟨port,flip,entry⟩
      let first := Classical.choose present
      let firstFlip := Classical.choose (Classical.choose_spec present)
      have firstClaim : interface first = .lit name firstFlip :=
        Classical.choose_spec (Classical.choose_spec present)
      have relation := parity first port name firstFlip flip firstClaim entry
      have solve : ∀ a b f g : Bool, Bool.xor a b = Bool.xor f g → b = Bool.xor (Bool.xor a f) g := by decide
      simpa only [SignedPort.eval,bits,dif_pos present] using
        solve (outputs first) (outputs port) firstFlip flip relation

theorem reads_name_unique {interface : SignedInterface Input Output} {first second : Input → Bool}
    {outputs : Output → Bool} (a : interface.reads first outputs) (b : interface.reads second outputs)
    {port : Output} {name : Input} {flip : Bool} (present : interface port = .lit name flip) :
    first name = second name := by
  have same := (a port).symm.trans (b port)
  rw [present,SignedPort.eval,SignedPort.eval] at same
  cases x : first name <;> cases y : second name <;> cases flip <;> simp_all

end SignedInterface

end CVLab
