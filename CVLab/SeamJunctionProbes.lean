import CVLab.SeamJunctionGrammar

namespace CVLab.ContiguousSeam.CountTransfer

/-- Each row is tested by a menu of local one-step exterior probes.
    The port remains the same throughout the segment. -/
def ProbeSegmentFits (rule : Rule) (segment : List CountSpec) (start finish : Pair) : Prop :=
  ∃ port : Port segment.length,
    edgeBits port.getLsbD 0 = start ∧ edgeBits port.getLsbD segment.length = finish ∧
    ∀ i : Fin segment.length, ∃ count : Fin 4,
      segment[i] count.val = true ∧ accepts rule (isolate i count) port

theorem probe_segment_exact (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (segment : List CountSpec) (start finish : Pair) :
    ProbeSegmentFits rule segment start finish ↔ SegmentFits segment start finish := by
  constructor
  · rintro ⟨port,left,right,rows⟩
    refine ⟨port,left,right,fun i => ?_⟩
    obtain ⟨count,allowed,observed⟩ := rows i
    rw [(isolate_exact rule supported i count port).mp observed]
    exact allowed
  · rintro ⟨port,left,right,rows⟩
    refine ⟨port,left,right,fun i => ?_⟩
    have small : signature port i < 4 := by
      unfold signature tripleCount
      generalize port.getLsbD i.val = a
      generalize port.getLsbD (i.val+1) = b
      generalize port.getLsbD (i.val+2) = c
      cases a <;> cases b <;> cases c <;> decide +kernel
    let count : Fin 4 := ⟨signature port i,small⟩
    exact ⟨count,rows i,(isolate_exact rule supported i count port).mpr rfl⟩

mutual
  def Junction.ProbeRealizes (rule : Rule) : Junction → Pair → Prop
    | .node allowed branches, root => allowed root = true ∧ branches.ProbeRealizes rule root

  def Branches.ProbeRealizes (rule : Rule) : Branches → Pair → Prop
    | .empty, _ => True
    | .add segment child siblings, root =>
      (∃ finish, ProbeSegmentFits rule segment root finish ∧ child.ProbeRealizes rule finish) ∧
        siblings.ProbeRealizes rule root
end

mutual
  theorem Junction.probes_exact (rule : Rule) (supported : rule = life ∨ rule = highLife)
      (tree : Junction) (root : Pair) : tree.ProbeRealizes rule root ↔ tree.Realizes root := by
    cases tree with
    | node accepted branches =>
      simp only [Junction.ProbeRealizes,Junction.Realizes,Branches.probes_exact rule supported branches root]

  theorem Branches.probes_exact (rule : Rule) (supported : rule = life ∨ rule = highLife)
      (branches : Branches) (root : Pair) : branches.ProbeRealizes rule root ↔ branches.Realizes root := by
    cases branches with
    | empty => rfl
    | add segment child siblings =>
      simp only [Branches.ProbeRealizes,Branches.Realizes,probe_segment_exact rule supported,
        Junction.probes_exact rule supported child,Branches.probes_exact rule supported siblings root]
end

theorem JunctionForm.probe_sound_complete {Slot : Type} (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (form : JunctionForm Slot) (bindings : Slot → Junction) (root : Pair) :
    readMessage (form.evaluate (fun name => (bindings name).compile)) root = true ↔
      (form.plug bindings).ProbeRealizes rule root :=
  (form.sound_complete bindings root).trans (Junction.probes_exact rule supported _ root).symm

end CVLab.ContiguousSeam.CountTransfer
