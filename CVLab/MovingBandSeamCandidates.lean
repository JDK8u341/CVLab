import CVLab.MovingBandCompactSeam

namespace CVLab.CausalColumnSeam.ExteriorCut.MovingBand.SeamChain

structure CandidateStage (width : Nat) where
  cut : Int
  donors : List (MovingBand width)

/-- A choice uses one middle donor on both incident edges. -/
inductive Choice (rule : Rule) : MovingBand width → List (CandidateStage width) → SeamChain width → Prop
  | last (donor) : Choice rule donor [] (.last donor)
  | cons {donor next : MovingBand width} {stage : CandidateStage width} {remaining}
      {suffix : SeamChain width} :
    next ∈ stage.donors → Choice rule next remaining suffix →
    verifyJoin rule (.last donor) stage.cut suffix = true →
    Choice rule donor (stage::remaining) (.cons donor stage.cut suffix)

theorem Choice.first_eq {rule : Rule} {donor : MovingBand width} {stages : List (CandidateStage width)}
    {chain : SeamChain width} (picked : Choice rule donor stages chain) : chain.first = donor := by
  cases picked <;> rfl

theorem Choice.firstCut_eq {rule : Rule} {donor : MovingBand width} {stages : List (CandidateStage width)}
    {chain : SeamChain width} (picked : Choice rule donor stages chain) :
    chain.firstCut = (stages.head?).map CandidateStage.cut := by
  cases picked <;> rfl

theorem Choice.verified {rule : Rule} {donor : MovingBand width} {stages : List (CandidateStage width)}
    {chain : SeamChain width} (picked : Choice rule donor stages chain) : chain.verify rule = true := by
  induction picked with
  | last => rfl
  | @cons donor next stage rest suffix present picked edge prior =>
    simpa only [append,verify,Bool.true_and,prior] using
      (verify_append rule (.last donor) stage.cut suffix).trans (by simp [verify,prior,edge])

private def fromCache (rule : Rule) (seam : Int) (lower : MovingBand width)
    (above : List (SeamChain width × CompactSeamProfile width)) : Option (SeamChain width) :=
  let prepared := makeCompactSeamProfile rule lower seam
  (above.find? fun (suffix,data) =>
      suffix.firstCut.all (fun next => decide (seam < next)) && prepared.compatible rule data).map
      (fun (suffix,_) => .cons lower seam suffix)

private def cached (rule : Rule) (cut : Int) (suffixes : List (SeamChain width)) :
    List (SeamChain width × CompactSeamProfile width) :=
  suffixes.map fun suffix => (suffix,makeCompactSeamProfile rule suffix.first cut)

private theorem fromCache_some (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (seam : Int) (lower : MovingBand width) (suffixes : List (SeamChain width))
    (output : SeamChain width) (chosen : fromCache rule seam lower (cached rule seam suffixes) = some output) :
    ∃ suffix ∈ suffixes, output = .cons lower seam suffix ∧ verifyJoin rule (.last lower) seam suffix = true := by
  unfold fromCache at chosen
  obtain ⟨⟨suffix,data⟩,found,rfl⟩ := Option.map_eq_some'.mp chosen
  obtain ⟨original,inList,eq⟩ := List.mem_map.mp (List.mem_of_find?_eq_some found)
  cases eq
  have tested := List.find?_some found
  change (suffix.firstCut.all (fun next => decide (seam < next)) &&
    (makeCompactSeamProfile rule lower seam).compatible rule
      (makeCompactSeamProfile rule suffix.first seam)) = true at tested
  rw [compact_compatible_exact rule supported] at tested
  exact ⟨suffix,inList,rfl,tested⟩

private theorem fromCache_exists (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (seam : Int) (lower : MovingBand width) (suffixes : List (SeamChain width))
    (suffix : SeamChain width) (inList : suffix ∈ suffixes)
    (fits : verifyJoin rule (.last lower) seam suffix = true) :
    (fromCache rule seam lower (cached rule seam suffixes)).isSome = true := by
  unfold fromCache
  let target := (suffix,makeCompactSeamProfile rule suffix.first seam)
  let predicate := fun (p : SeamChain width × CompactSeamProfile width) =>
    p.1.firstCut.all (fun next => decide (seam < next)) &&
      (makeCompactSeamProfile rule lower seam).compatible rule p.2
  have present : target ∈ cached rule seam suffixes := List.mem_map.mpr ⟨suffix,inList,rfl⟩
  have passes : predicate target = true := by
    dsimp only [predicate,target]
    rw [compact_compatible_exact rule supported]
    exact fits
  change ((List.find? predicate (cached rule seam suffixes)).map _).isSome = true
  cases result : List.find? predicate (cached rule seam suffixes) with
  | none => exact False.elim (List.find?_eq_none.mp result target present passes)
  | some _ => rfl

/-- Compute the suffix table once. Each live donor retains one witness for all
    remaining seams, which any predecessor may share. -/
def candidateTable (rule : Rule) (donors : List (MovingBand width)) :
    List (CandidateStage width) → List (SeamChain width)
  | [] => donors.map .last
  | stage::remaining =>
    let suffixes := (candidateTable rule stage.donors remaining)
    let profiles := cached rule stage.cut suffixes
    donors.filterMap fun lower => fromCache rule stage.cut lower profiles

theorem candidateTable_sound (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (donors : List (MovingBand width)) (stages : List (CandidateStage width)) (chain : SeamChain width)
    (inTable : chain ∈ candidateTable rule donors stages) :
    ∃ head ∈ donors, Choice rule head stages chain := by
  induction stages generalizing donors chain with
  | nil =>
    obtain ⟨head,inList,equal⟩ := List.mem_map.mp inTable
    exact ⟨head,inList,equal ▸ Choice.last head⟩
  | cons stage remaining prior =>
    obtain ⟨lower,inList,chosen⟩ := List.mem_filterMap.mp inTable
    obtain ⟨suffix,inTail,equal,edge⟩ := fromCache_some rule supported _ _ _ _ chosen
    obtain ⟨next,inStage,path⟩ := prior _ suffix inTail
    exact ⟨lower,inList,equal.symm ▸ Choice.cons inStage path edge⟩

theorem candidateTable_complete (rule : Rule) (supported : rule = life ∨ rule = highLife)
    {head : MovingBand width} {stages : List (CandidateStage width)} {chain : SeamChain width}
    (path : Choice rule head stages chain) (donors : List (MovingBand width)) (inList : head ∈ donors) :
    ∃ result ∈ candidateTable rule donors stages, result.first = head := by
  induction path generalizing donors with
  | last donor =>
    exact ⟨.last donor,List.mem_map.mpr ⟨donor,inList,rfl⟩,rfl⟩
  | @cons donor next stage rest suffix present path edge prior =>
    obtain ⟨replace,listed,first⟩ := prior stage.donors present
    obtain ⟨sameHead,replaces,proofReplace⟩ :=
      candidateTable_sound rule supported stage.donors rest replace listed
    have sameCut : replace.firstCut = suffix.firstCut := proofReplace.firstCut_eq.trans path.firstCut_eq.symm
    have edge' : verifyJoin rule (.last donor) stage.cut replace = true := by
      unfold verifyJoin joinOrder at edge ⊢
      rw [sameCut,first]
      rw [path.first_eq] at edge
      exact edge
    obtain ⟨result,picked⟩ := Option.isSome_iff_exists.mp
      (fromCache_exists rule supported stage.cut donor _ _ listed edge')
    have ⟨suffix',_,equal,_⟩ := fromCache_some rule supported stage.cut donor _ _ picked
    exact ⟨result,List.mem_filterMap.mpr ⟨donor,inList,picked⟩,equal ▸ rfl⟩

theorem candidateTable_size (rule : Rule) (donors : List (MovingBand width))
    (stages : List (CandidateStage width)) :
    (candidateTable rule donors stages).length ≤ donors.length := by
  cases stages with
  | nil => simp [candidateTable]
  | cons => exact List.length_filterMap_le ..

/-- Return the first surviving root of the suffix table. The constructor
    attaches the original chain certificate without re-running its checks. -/
def solveCandidates (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (donors : List (MovingBand width)) (stages : List (CandidateStage width)) :
    Option (Checked rule width) :=
  match found : (candidateTable rule donors stages).head? with
  | none => none
  | some chain =>
    some ⟨chain,by
      have inTable : chain ∈ candidateTable rule donors stages :=
        List.mem_of_mem_head? (found ▸ rfl)
      obtain ⟨_,_,choice⟩ := candidateTable_sound rule supported donors stages chain inTable
      exact choice.verified⟩

theorem solveCandidates_sound (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (donors : List (MovingBand width)) (stages : List (CandidateStage width)) (value : Checked rule width)
    (found : solveCandidates rule supported donors stages = some value) :
    ∃ donor ∈ donors, Choice rule donor stages value.val := by
  unfold solveCandidates at found
  split at found
  · contradiction
  · rename_i chain selected
    cases Option.some.inj found
    exact candidateTable_sound rule supported donors stages chain (List.mem_of_mem_head? (selected ▸ rfl))

theorem solveCandidates_exact (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (donors : List (MovingBand width)) (stages : List (CandidateStage width)) :
    (solveCandidates rule supported donors stages).isSome = true ↔
      ∃ head ∈ donors, ∃ result, Choice rule head stages result := by
  constructor
  · intro success
    obtain ⟨value,found⟩ := Option.isSome_iff_exists.mp success
    obtain ⟨donor,listed,path⟩ := solveCandidates_sound rule supported donors stages value found
    exact ⟨donor,listed,value.val,path⟩
  · rintro ⟨donor,listed,_,path⟩
    obtain ⟨result,member,_⟩ := candidateTable_complete rule supported path donors listed
    unfold solveCandidates
    split
    · rename_i missing
      have empty := List.head?_eq_none_iff.mp missing
      rw [empty] at member
      simp at member
    · rfl

end CVLab.CausalColumnSeam.ExteriorCut.MovingBand.SeamChain
