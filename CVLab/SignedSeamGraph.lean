import CVLab.SignedInterfaces

namespace CVLab

universe u v

/-- An edge fixes the XOR between two vertex values. Vertex types may be
    sums of the different port types of the glued fragments. -/
abbrev SignedSeamGraph (Vertex : Type u) := Vertex → Vertex → Bool → Prop

namespace SignedSeamGraph

variable {Vertex : Type u}

inductive Path (graph : SignedSeamGraph Vertex) : Vertex → Vertex → Bool → Prop
  | refl (vertex : Vertex) : Path graph vertex vertex false
  | edge {first second parity} : graph first second parity → Path graph first second parity
  | reverse {first second parity} : Path graph first second parity → Path graph second first parity
  | join {first middle last a b} :
      Path graph first middle a → Path graph middle last b → Path graph first last (Bool.xor a b)

def models (graph : SignedSeamGraph Vertex) (bits : Vertex → Bool) : Prop :=
  ∀ first second parity, graph first second parity → Bool.xor (bits first) (bits second) = parity

def cycleConsistent (graph : SignedSeamGraph Vertex) : Prop :=
  ∀ vertex parity, Path graph vertex vertex parity → parity = false

theorem Path.sound {graph : SignedSeamGraph Vertex} {bits : Vertex → Bool} (models : graph.models bits)
    {first second parity} (route : Path graph first second parity) :
    Bool.xor (bits first) (bits second) = parity := by
  induction route with
  | refl vertex => exact Bool.xor_self _
  | @edge first second parity present => exact models first second parity present
  | reverse _ ih => rw [Bool.xor_comm,ih]
  | @join first middle last a b _ _ ih₁ ih₂ =>
    have cancel : ∀ x y z : Bool, Bool.xor (Bool.xor x y) (Bool.xor y z) = Bool.xor x z := by decide
    exact (cancel (bits first) (bits middle) (bits last)).symm.trans
      (congrArg (fun t => Bool.xor t _) ih₁ |>.trans (congrArg (Bool.xor a) ih₂))

theorem paths_unique {graph : SignedSeamGraph Vertex} (consistent : graph.cycleConsistent)
    {first second a b} (left : Path graph first second a) (right : Path graph first second b) : a = b := by
  have closed := consistent first _ (left.join right.reverse)
  cases a <;> cases b <;> simp_all

def components (graph : SignedSeamGraph Vertex) : Setoid Vertex where
  r first second := ∃ sign, Path graph first second sign
  iseqv :=
    { refl := fun vertex => ⟨false,.refl vertex⟩
      symm := fun ⟨sign,route⟩ => ⟨sign,route.reverse⟩
      trans := fun ⟨a,left⟩ ⟨b,right⟩ => ⟨Bool.xor a b,left.join right⟩ }

abbrev Component (graph : SignedSeamGraph Vertex) := Quotient graph.components

def component (graph : SignedSeamGraph Vertex) (vertex : Vertex) : graph.Component := Quotient.mk _ vertex

theorem component_eq_iff (graph : SignedSeamGraph Vertex) (a b : Vertex) :
    graph.component a = graph.component b ↔ ∃ sign, Path graph a b sign :=
  ⟨@Quotient.exact Vertex graph.components a b, @Quotient.sound Vertex graph.components a b⟩

private theorem component_has_vertex (graph : SignedSeamGraph Vertex) (group : graph.Component) :
    ∃ vertex, graph.component vertex = group := by
  induction group using Quotient.inductionOn with
  | _ vertex => exact ⟨vertex,rfl⟩

/-- Every consistent signed graph admits a valuation specified by one
    independent bit per connected component. -/
theorem componentModel (graph : SignedSeamGraph Vertex) (consistent : graph.cycleConsistent) :
    ∃ anchor : graph.Component → Vertex, ∃ phase : Vertex → Bool,
      (∀ group, graph.component (anchor group) = group) ∧
      (∀ group, phase (anchor group) = false) ∧
      (∀ bits : Vertex → Bool, graph.models bits ↔
        ∀ vertex, bits vertex = Bool.xor (bits (anchor (graph.component vertex))) (phase vertex)) := by
  let anchor (group : graph.Component) := Classical.choose (component_has_vertex graph group)
  have anchored (group : graph.Component) : graph.component (anchor group) = group :=
    Classical.choose_spec (component_has_vertex graph group)
  have attached (vertex : Vertex) : ∃ parity, Path graph (anchor (graph.component vertex)) vertex parity :=
    (component_eq_iff graph _ _).mp (anchored _)
  let phase (vertex : Vertex) := Classical.choose (attached vertex)
  have route (vertex : Vertex) : Path graph (anchor (graph.component vertex)) vertex (phase vertex) :=
    Classical.choose_spec (attached vertex)
  refine ⟨anchor,phase,anchored,?_,?_⟩
  · intro group
    have atAnchor := route (anchor group)
    rw [anchored group] at atAnchor
    exact consistent _ _ atAnchor
  · intro bits
    constructor
    · intro fits vertex
      have known := (route vertex).sound fits
      have solve : ∀ x y c : Bool, Bool.xor x y = c → y = Bool.xor x c := by decide
      exact solve _ _ _ known
    · intro fits first second parity edge
      have shared := (component_eq_iff graph _ _).mpr ⟨parity,.edge edge⟩
      have viaFirst := (route first).join (.edge edge)
      rw [shared] at viaFirst
      have phases := paths_unique consistent viaFirst (route second)
      have rhs := fits first
      rw [shared] at rhs
      rw [rhs,fits second]
      have cancel : ∀ x a b c : Bool, Bool.xor a c = b →
          Bool.xor (Bool.xor x a) (Bool.xor x b) = c := by decide
      exact cancel _ _ _ _ phases

/-- Hiding vertices preserves exactly the signed path constraints
    between visible vertices. A fixed zero vertex can express constants. -/
theorem project_iff {Visible : Type v} (graph : SignedSeamGraph Vertex)
    (expose : Visible → Vertex) (values : Visible → Bool) :
    (∃ bits, graph.models bits ∧ ∀ port, bits (expose port) = values port) ↔
      graph.cycleConsistent ∧
      ∀ a b sign, Path graph (expose a) (expose b) sign → Bool.xor (values a) (values b) = sign := by
  constructor
  · rintro ⟨bits,fits,agrees⟩
    constructor
    · intro vertex parity circuit
      exact (circuit.sound fits).symm.trans (Bool.xor_self _)
    · intro a b sign route
      simpa only [agrees] using route.sound fits
  · rintro ⟨consistent,agrees⟩
    obtain ⟨anchor,phase,anchored,zero,model⟩ := componentModel graph consistent
    classical
    let witnessed (group : graph.Component) : Prop := ∃ port, graph.component (expose port) = group
    let rootBit (group : graph.Component) : Bool :=
      if h : witnessed group then
        Bool.xor (values (Classical.choose h)) (phase (expose (Classical.choose h)))
      else false
    let bits (vertex : Vertex) := Bool.xor (rootBit (graph.component vertex)) (phase vertex)
    have valid : graph.models bits := by
      apply (model bits).mpr
      intro vertex
      dsimp only [bits]
      rw [anchored,zero]
      simp only [Bool.xor_false]
    refine ⟨bits,valid,?_⟩
    intro port
    have shown : witnessed (graph.component (expose port)) := ⟨port,rfl⟩
    let first := Classical.choose shown
    have sameClass : graph.component (expose first) = graph.component (expose port) :=
      Classical.choose_spec shown
    obtain ⟨sign,route⟩ := (component_eq_iff graph _ _).mp sameClass
    have known := agrees first port sign route
    have actual := route.sound valid
    dsimp only [bits] at actual ⊢
    rw [sameClass] at actual
    have cancel : ∀ x a b : Bool, Bool.xor (Bool.xor x a) (Bool.xor x b) = Bool.xor a b := by decide
    rw [cancel] at actual
    have force : ∀ a b x y : Bool, Bool.xor a b = Bool.xor x y →
        Bool.xor (Bool.xor a x) y = b := by decide
    exact (show _ = values port from by
      rw [show rootBit (graph.component (expose port)) = Bool.xor (values first) (phase (expose first))
        from dif_pos shown]
      exact force _ _ _ _ (known.trans actual.symm))

end SignedSeamGraph

end CVLab
