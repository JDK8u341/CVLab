import CVLab.CausalFragments
import Std.Data.TreeMap.Lemmas

namespace CVLab

abbrev SparseCausalValues := Std.TreeMap SpacetimeSite Bool

def readCausalValues {Value : Type} (boundary : SpacetimeSite → Value)
    (computed : Std.TreeMap SpacetimeSite Value) : SpacetimeSite → Value :=
  fun site =>
    match computed[site]? with
    | some value => value
    | none => boundary site

def runCausalCheck {rule : Rule} (encoding : LocalPolynomialRule rule)
    (boundary : Trace) (computed : SparseCausalValues) (check : SpacetimeSite) : SparseCausalValues :=
  let value := encoding.formula.eval
    (fun offset => readCausalValues boundary computed (check.1,add check.2 offset))
  computed.insert (causalOutput check) value

private theorem causalWritten_singleton (check site : SpacetimeSite) :
    causalWritten (fun gate => gate == check) site = true ↔ site = causalOutput check := by
  rcases check with ⟨t,p⟩
  rcases site with ⟨s,q⟩
  cases s with
  | zero => simp [causalWritten,causalOutput]
  | succ s => simp [causalWritten,causalOutput,Prod.mk.injEq,Nat.succ.injEq]

theorem readCausalValues_insert {Value : Type} (boundary : SpacetimeSite → Value)
    (computed : Std.TreeMap SpacetimeSite Value) (name site : SpacetimeSite) (value : Value) :
    readCausalValues boundary (computed.insert name value) site =
      if site = name then value else readCausalValues boundary computed site := by
  simp only [readCausalValues,Std.TreeMap.getElem?_insert,Std.compare_eq_iff_eq]
  by_cases same : site = name
  · simp [same]
  · simp [same,Ne.symm same]

theorem readCausalValues_empty {Value : Type} (boundary : SpacetimeSite → Value) :
    readCausalValues boundary ∅ = boundary := by
  funext site
  simp [readCausalValues,Std.TreeMap.getElem?_emptyc]

theorem readCausalValues_after {rule : Rule} (encoding : LocalPolynomialRule rule)
    (boundary : Trace) (previous : SparseCausalValues) (check site : SpacetimeSite) :
    readCausalValues boundary (runCausalCheck encoding boundary previous check) site =
      if site = causalOutput check then
        step rule (layer (readCausalValues boundary previous) check.1) check.2
      else readCausalValues boundary previous site := by
  have sound := encoding.sound (layer (readCausalValues boundary previous) check.1) check.2
  unfold runCausalCheck
  rw [readCausalValues_insert]
  exact congrArg (fun value => if site = causalOutput check then value else readCausalValues boundary previous site) sound

private theorem runCausalCheck_sound {rule : Rule} (encoding : LocalPolynomialRule rule)
    (boundary : Trace) (computed : SparseCausalValues) (check : SpacetimeSite) :
    readCausalValues boundary (runCausalCheck encoding boundary computed check) =
      causalTrace encoding (fun gate => gate == check) (readCausalValues boundary computed) := by
  apply (causalTrace_iff encoding _ _ _).mpr
  let prior := readCausalValues boundary computed
  let next := readCausalValues boundary (runCausalCheck encoding boundary computed check)
  have onWrite (site : SpacetimeSite) : next site =
      if site = causalOutput check then
        encoding.formula.eval (fun offset => prior (check.1,add check.2 offset))
      else prior site :=
    readCausalValues_insert _ _ _ _ _
  constructor
  · intro site notWritten
    have different : site ≠ causalOutput check := by
      intro same
      have present := (causalWritten_singleton check site).mpr same
      rw [notWritten] at present
      contradiction
    exact (onWrite site).trans (if_neg different)
  · intro gate active
    change (gate == check) = true at active
    have same := beq_iff_eq.mp active
    subst gate
    have reads (p : Point) : layer next check.1 p = layer prior check.1 p := by
      have different : (check.1,p) ≠ causalOutput check := by
        intro contact
        have time := congrArg Prod.fst contact
        simp only [causalOutput] at time
        omega
      exact (onWrite _).trans (if_neg different)
    have sameLayer : layer next check.1 = layer prior check.1 := funext reads
    change next (causalOutput check) = step rule (layer next check.1) check.2
    rw [onWrite,if_pos rfl,sameLayer]
    exact encoding.sound (layer prior check.1) check.2

private theorem causalAppend_sorted {rule : Rule} (encoding : LocalPolynomialRule rule)
    (earlier : List SpacetimeSite) (last : SpacetimeSite) (boundary : Trace)
    (order : ∀ check ∈ earlier, check.1 ≤ last.1) :
    causalTrace encoding (fun gate => gate == last) (causalTrace encoding earlier.contains boundary) =
      causalTrace encoding (earlier ++ [last]).contains boundary := by
  have union : (earlier ++ [last]).contains = (fun gate => earlier.contains gate || (gate == last)) := by
    funext gate
    apply Bool.eq_iff_iff.mpr
    simp [List.contains_iff_mem]
  by_cases duplicate : last ∈ earlier
  · have enabled : (earlier ++ [last]).contains = earlier.contains := by
      funext gate
      apply Bool.eq_iff_iff.mpr
      simp [List.contains_iff_mem]
      exact fun same => same ▸ duplicate
    rw [enabled]
    apply Eq.symm
    apply (causalTrace_iff encoding _ _ _).mpr
    refine ⟨fun _ _ => rfl,?_⟩
    intro gate active
    change (gate == last) = true at active
    have equal := beq_iff_eq.mp active
    subst gate
    exact causalTrace_valid encoding earlier.contains boundary last (List.contains_iff_mem.mpr duplicate)
  · rw [union]
    apply causalTrace_compose encoding _ _ boundary
    · intro gate selected
      apply Bool.eq_false_iff.mpr
      intro equal
      exact duplicate ((beq_iff_eq.mp equal) ▸ List.contains_iff_mem.mp selected)
    · rintro site ⟨_,check,selected,reads⟩
      apply Bool.eq_false_iff.mpr
      intro written
      have time := causalReads_time reads
      have after := congrArg Prod.fst ((causalWritten_singleton last site).mp written)
      have prior := order check (List.contains_iff_mem.mp selected)
      simp only [causalOutput] at after
      omega

private theorem sparseCausalFold_reverse {rule : Rule} (encoding : LocalPolynomialRule rule)
    (reverseChecks : List SpacetimeSite) (boundary : Trace)
    (ordered : reverseChecks.reverse.Pairwise (fun first second => first.1 ≤ second.1)) :
    readCausalValues boundary (reverseChecks.reverse.foldl (runCausalCheck encoding boundary) ∅) =
      causalTrace encoding reverseChecks.reverse.contains boundary := by
  induction reverseChecks with
  | nil =>
    apply (causalTrace_iff encoding _ _ _).mpr
    refine ⟨?_,?_⟩
    · intro site _
      simp [readCausalValues,Std.TreeMap.getElem?_emptyc]
    · intro check active
      change false = true at active
      contradiction
  | cons last earlier ih =>
    rw [List.reverse_cons] at ordered ⊢
    obtain ⟨prefixOrder,_,rel⟩ := List.pairwise_append.mp ordered
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil,runCausalCheck_sound,ih prefixOrder]
    exact causalAppend_sorted encoding _ _ boundary
      (fun check listed => rel check listed last List.mem_cons_self)

private def causalTimeLE (left right : SpacetimeSite) : Bool := decide (left.1 ≤ right.1)

def sparseCausalSchedule (checks : List SpacetimeSite) : List SpacetimeSite :=
  checks.mergeSort causalTimeLE

theorem sparseCausalSchedule_order (checks : List SpacetimeSite) :
    (sparseCausalSchedule checks).Pairwise (fun first second => first.1 ≤ second.1) := by
  have sorted := List.sorted_mergeSort (le := causalTimeLE)
    (fun a b c ab bc => decide_eq_true (Nat.le_trans (of_decide_eq_true ab) (of_decide_eq_true bc)))
    (fun a b => by simpa [causalTimeLE] using Nat.le_total a.1 b.1) checks
  exact sorted.imp fun h => of_decide_eq_true h

theorem sparseCausalSchedule_eq (checks : List SpacetimeSite)
    (chronological : checks.Pairwise (fun first second => first.1 ≤ second.1)) :
    sparseCausalSchedule checks = checks :=
  List.mergeSort_of_sorted (chronological.imp fun ordered => decide_eq_true ordered)

/-- Complete an explicitly listed finite fragment on the infinite plane.
    The table holds one Boolean value for each computed site. -/
def sparseCausalTrace {rule : Rule} (encoding : LocalPolynomialRule rule)
    (checks : List SpacetimeSite) (boundary : Trace) : Trace :=
  readCausalValues boundary ((sparseCausalSchedule checks).foldl (runCausalCheck encoding boundary) ∅)

theorem sparseCausalTrace_sound {rule : Rule} (encoding : LocalPolynomialRule rule)
    (checks : List SpacetimeSite) (boundary : Trace) :
    sparseCausalTrace encoding checks boundary = causalTrace encoding checks.contains boundary := by
  have ordered := sparseCausalSchedule_order checks
  have processed := sparseCausalFold_reverse encoding (sparseCausalSchedule checks).reverse boundary
    (by simpa only [List.reverse_reverse] using ordered)
  have same : (sparseCausalSchedule checks).contains = checks.contains := by
    funext gate
    apply Bool.eq_iff_iff.mpr
    simp only [sparseCausalSchedule,List.contains_iff_mem,List.mem_mergeSort]
  simpa only [sparseCausalTrace,List.reverse_reverse,same] using processed

end CVLab
