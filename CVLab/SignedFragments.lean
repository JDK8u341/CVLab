import CVLab.SignedSeamGraph

namespace CVLab

universe u v w x z

/-- A fragment exposes typed ports of an internal signed constraint graph. -/
structure SignedFragment (Port : Type u) where
  Vertex : Type v
  graph : SignedSeamGraph Vertex
  expose : Port → Vertex

namespace SignedFragment

variable {Port : Type u}

def realizable (fragment : SignedFragment.{u,v} Port) (values : Port → Bool) : Prop :=
  ∃ bits, fragment.graph.models bits ∧ ∀ port, bits (fragment.expose port) = values port

def boundaryGraph (fragment : SignedFragment.{u,v} Port) : SignedSeamGraph Port :=
  fun first second parity => SignedSeamGraph.Path fragment.graph (fragment.expose first) (fragment.expose second) parity

theorem realizable_iff (fragment : SignedFragment.{u,v} Port) (values : Port → Bool) :
    fragment.realizable values ↔ fragment.graph.cycleConsistent ∧ fragment.boundaryGraph.models values :=
  SignedSeamGraph.project_iff fragment.graph fragment.expose values

/-- Replace each child by its internal graph and add the signed ties between
    child ports. Only the chosen outer ports remain exposed. -/
def glue {Slot : Type w} {ChildPort : Slot → Type u} {OuterPort : Type x}
    (children : ∀ slot, SignedFragment.{u,v} (ChildPort slot))
    (ties : SignedSeamGraph (Sigma ChildPort)) (outer : OuterPort → Sigma ChildPort) :
    SignedFragment.{x,max w v} OuterPort where
  Vertex := Σ slot, (children slot).Vertex
  expose port := ⟨(outer port).1, (children (outer port).1).expose (outer port).2⟩
  graph first second parity :=
    (∃ slot a b, (children slot).graph a b parity ∧ first = ⟨slot,a⟩ ∧ second = ⟨slot,b⟩) ∨
      ∃ a b, ties a b parity ∧ first = ⟨a.1,(children a.1).expose a.2⟩ ∧ second = ⟨b.1,(children b.1).expose b.2⟩

theorem glue_iff {Slot : Type w} {ChildPort : Slot → Type u} {OuterPort : Type x}
    (children : ∀ slot, SignedFragment.{u,v} (ChildPort slot))
    (ties : SignedSeamGraph (Sigma ChildPort)) (outer : OuterPort → Sigma ChildPort) (values : OuterPort → Bool) :
    (glue children ties outer).realizable values ↔
      ∃ interface : Sigma ChildPort → Bool,
        (∀ slot, (children slot).realizable (fun port => interface ⟨slot,port⟩)) ∧
        ties.models interface ∧ ∀ port, interface (outer port) = values port := by
  constructor
  · rintro ⟨bits,models,visible⟩
    let interface (port : Sigma ChildPort) := bits ⟨port.1,(children port.1).expose port.2⟩
    refine ⟨interface,?_,?_,visible⟩
    · intro slot
      refine ⟨fun vertex => bits ⟨slot,vertex⟩,?_,fun _ => rfl⟩
      intro a b parity linked
      exact models _ _ _ (Or.inl ⟨slot,a,b,linked,rfl,rfl⟩)
    · intro a b parity linked
      exact models _ _ _ (Or.inr ⟨a,b,linked,rfl,rfl⟩)
  · rintro ⟨interface,fills,wired,visible⟩
    let childValue (slot : Slot) := Classical.choose (fills slot)
    have childFits (slot : Slot) := Classical.choose_spec (fills slot)
    let bits (vertex : (glue children ties outer).Vertex) := childValue vertex.1 vertex.2
    refine ⟨bits,?_,?_⟩
    · rintro a b parity (⟨slot,first,second,linked,rfl,rfl⟩ | ⟨first,second,linked,rfl,rfl⟩)
      · exact (childFits slot).1 first second parity linked
      · have atPort (port : Sigma ChildPort) :
            bits ⟨port.1,(children port.1).expose port.2⟩ = interface port := (childFits port.1).2 port.2
        rw [atPort first,atPort second]
        exact wired first second parity linked
    · intro port
      exact ((childFits (outer port).1).2 (outer port).2).trans (visible port)

/-- A replacement only has to preserve the relation on the child's typed
    ports. This holds for simultaneous replacements and nested uses of glue. -/
theorem glue_congr {Slot : Type w} {ChildPort : Slot → Type u} {OuterPort : Type x}
    (first : ∀ slot, SignedFragment.{u,v} (ChildPort slot))
    (second : ∀ slot, SignedFragment.{u,z} (ChildPort slot))
    (same : ∀ slot values, (first slot).realizable values ↔ (second slot).realizable values)
    (ties : SignedSeamGraph (Sigma ChildPort)) (outer : OuterPort → Sigma ChildPort) (values : OuterPort → Bool) :
    (glue first ties outer).realizable values ↔ (glue second ties outer).realizable values := by
  rw [glue_iff,glue_iff]
  constructor
  · rintro ⟨interface,fits,connected,visible⟩
    exact ⟨interface,fun slot => (same slot _).mp (fits slot),connected,visible⟩
  · rintro ⟨interface,fits,connected,visible⟩
    exact ⟨interface,fun slot => (same slot _).mpr (fits slot),connected,visible⟩

def compress (fragment : SignedFragment.{u,v} Port) : SignedFragment.{u,u} Port :=
  ⟨Port,fragment.boundaryGraph,id⟩

theorem compress_iff (fragment : SignedFragment.{u,v} Port) (consistent : fragment.graph.cycleConsistent)
    (values : Port → Bool) : fragment.compress.realizable values ↔ fragment.realizable values := by
  rw [realizable_iff fragment]
  constructor
  · rintro ⟨bits,holds,visible⟩
    have same : bits = values := funext visible
    exact ⟨consistent,same ▸ holds⟩
  · rintro ⟨_,holds⟩
    exact ⟨values,holds,fun _ => rfl⟩

theorem glue_compress_iff {Slot : Type w} {ChildPort : Slot → Type u} {OuterPort : Type x}
    (children : ∀ slot, SignedFragment.{u,v} (ChildPort slot))
    (consistent : ∀ slot, (children slot).graph.cycleConsistent)
    (ties : SignedSeamGraph (Sigma ChildPort)) (outer : OuterPort → Sigma ChildPort) (values : OuterPort → Bool) :
    (glue (fun slot => (children slot).compress) ties outer).realizable values ↔
      (glue children ties outer).realizable values :=
  glue_congr _ _ (fun slot => (children slot).compress_iff (consistent slot)) ties outer values

end SignedFragment

end CVLab
