import CVLab.OneColumnRunGrammar

namespace CVLab.CausalColumnSeam.ExteriorCut.BlankWestRuns.Inverse

private inductive Plan where
  | empty
  | gap (rest : Plan)
  | last (count : Nat)
  | run (count : Nat) (afterGap : Plan)

private def Plan.input : Plan → List Bool
  | .empty => []
  | .gap rest => false :: Plan.input rest
  | .last count => List.replicate count true
  | .run count rest => List.replicate count true ++ false :: Plan.input rest

private abbrev Cached := List (Option Plan)

private def entry (answers : Cached) (index : Nat) : Option Plan :=
  (answers[index]?).getD none

private def tryRun (time : Nat) (requests : List Check) (suffixes : Cached)
    (count : Nat) : Option Plan :=
  if permitsRun time count (requests.take count) then
    match requests.drop count with
    | [] => some (.last count)
    | guard::_ =>
      if guard dark then (entry suffixes count).map (Plan.run count)
      else none
  else none

private def tryHead (time : Nat) (check : Check) (tail : List Check) (suffixes : Cached) :
    Option Plan :=
  match if check dark then (entry suffixes 0).map Plan.gap else none with
  | some input => some input
  | none => (List.range' 1 (check::tail).length).findSome? (tryRun time (check::tail) suffixes)

/-- Each entry shares the completed suffix table. The run test uses the bounded
    residual replay, independently of the observation time. -/
private def table (time : Nat) : List Check → Cached
  | [] => [some .empty]
  | check::tail =>
    let suffixes := table time tail
    tryHead time check tail suffixes :: suffixes

private theorem entry_suffix (time : Nat) (requests : List Check) (index : Nat) (fits : index ≤ requests.length) :
    entry (table time requests) index = entry (table time (requests.drop index)) 0 := by
  induction requests generalizing index with
  | nil => have zero : index = 0 := by simp at fits; omega
           subst index
           rfl
  | cons head rest prior =>
    cases index with
    | zero => rfl
    | succ index =>
      change entry (table time rest) index = entry (table time (rest.drop index)) 0
      apply prior
      simp only [List.length_cons] at fits
      omega

private def Answer (time : Nat) (requests : List Check) (plan : Plan) : Prop :=
  plan.input.length = requests.length ∧
    ∀ origin, checkRows (run time empty (tape origin plan.input)) origin requests = true

private theorem inRange (requests : List Check) (count : Nat) :
    count ∈ List.range' 1 requests.length ↔ 0 < count ∧ count ≤ requests.length := by
  simp only [List.mem_range',Nat.one_mul]
  constructor
  · rintro ⟨i,below,rfl⟩
    omega
  · rintro ⟨positive,within⟩
    exact ⟨count-1,by omega,by omega⟩

private theorem drop_head_suffix (requests : List Check) (count : Nat) (guard : Check) (rest : List Check)
    (shape : requests.drop count = guard::rest) : requests.drop (count+1) = rest := by
  have next := congrArg (List.drop 1) shape
  simpa only [List.drop_drop,List.drop_succ_cons,List.drop_zero] using next

private theorem tryRun_sound (time : Nat) (check : Check) (tail : List Check) (suffixes : Cached)
    (sound : ∀ i input, i ≤ tail.length → entry suffixes i = some input → Answer time (tail.drop i) input)
    (count : Nat) (within : count ≤ (check::tail).length) (input : Plan)
    (chosen : tryRun time (check::tail) suffixes count = some input) : Answer time (check::tail) input := by
  let head := (check::tail).take count
  have headSize : head.length = count := by simp only [head,List.length_take,Nat.min_eq_left within]
  unfold tryRun at chosen
  split at chosen
  · rename_i passed
    change permitsRun time count head = true at passed
    have splitRequests : head ++ (check::tail).drop count = check::tail := List.take_append_drop _ _
    split at chosen
    · rename_i final
      have same := Option.some.inj chosen
      have all : head = check::tail := by simpa only [final,List.append_nil] using splitRequests
      subst input
      unfold Answer
      simp only [Plan.input]
      refine ⟨by rw [List.length_replicate,← headSize,all],fun origin => ?_⟩
      rw [← all,← headSize,finalRun_check]
      simpa only [headSize] using passed
    · rename_i guard rest shape
      split at chosen
      · rename_i dry
        have stage := Option.map_eq_some'.mp chosen
        obtain ⟨continuation,found,form⟩ := stage
        have remain := drop_head_suffix (check::tail) count guard rest shape
        change tail.drop count = rest at remain
        have endInside : count ≤ tail.length := by
          have positive := congrArg List.length shape
          simp only [List.length_drop,List.length_cons] at positive
          omega
        have valid := sound count continuation endInside found
        rw [remain] at valid
        have frames : check::tail = head ++ guard::rest := by rw [shape] at splitRequests; exact splitRequests.symm
        rw [← form]
        unfold Answer
        simp only [Plan.input]
        refine ⟨by
          simp only [List.length_append,List.length_replicate,List.length_cons,valid.1]
          have n := congrArg List.length frames
          simp only [List.length_append,List.length_cons,headSize] at n
          omega,fun origin => ?_⟩
        rw [frames,← headSize,runCons_check,headSize,passed,dry,valid.2]
        rfl
      · contradiction
  · contradiction

private theorem tryHead_sound (time : Nat) (check : Check) (tail : List Check) (suffixes : Cached)
    (sound : ∀ i input, i ≤ tail.length → entry suffixes i = some input → Answer time (tail.drop i) input)
    (input : Plan) (chosen : tryHead time check tail suffixes = some input) :
    Answer time (check::tail) input := by
  unfold tryHead at chosen
  split at chosen
  · rename_i ready found
    have chosenInput := Option.some.inj chosen
    subst input
    split at found
    · rename_i dry
      obtain ⟨earlier,old,equal⟩ := Option.map_eq_some'.mp found
      have feasible := sound 0 earlier (Nat.zero_le _) old
      simp only [List.drop_zero] at feasible
      rw [← equal]
      unfold Answer
      simp only [Plan.input]
      refine ⟨by simp [feasible.1],fun origin => ?_⟩
      rw [deadCons_check,dry,feasible.2]
      rfl
    · contradiction
  · obtain ⟨count,available,selected⟩ := List.exists_of_findSome?_eq_some chosen
    exact tryRun_sound time check tail suffixes sound count ((inRange _ _).mp available).2 input selected

private theorem table_sound_at (time : Nat) (size : Nat) :
    ∀ (requests : List Check), requests.length = size → ∀ input : Plan,
      entry (table time requests) 0 = some input → Answer time requests input := by
  induction size using Nat.strongRecOn with
  | ind size prior =>
    intro requests length input chosen
    cases requests with
    | nil =>
      change some .empty = some input at chosen
      have fixed := Option.some.inj chosen
      subst input
      exact ⟨rfl,fun _ => rfl⟩
    | cons check tail =>
      change tryHead time check tail (table time tail) = some input at chosen
      apply tryHead_sound time check tail (table time tail) _ input chosen
      intro index rest within found
      rw [entry_suffix time tail index within] at found
      simp only [List.length_cons] at length
      exact prior (tail.drop index).length (by simp only [List.length_drop]; omega) (tail.drop index) rfl rest found

private theorem table_sound (time : Nat) (requests : List Check) (input : Plan)
    (chosen : entry (table time requests) 0 = some input) : Answer time requests input :=
  table_sound_at time requests.length requests rfl input chosen

private theorem tryHead_has (time : Nat) (check : Check) (tail : List Check) (suffixes : Cached)
    (count : Nat) (range : 0 < count ∧ count ≤ (check::tail).length)
    (success : (tryRun time (check::tail) suffixes count).isSome = true) :
    (tryHead time check tail suffixes).isSome = true := by
  unfold tryHead
  split
  · rfl
  · exact List.findSome?_isSome_iff.mpr ⟨count,(inRange _ _).mpr range,success⟩

private theorem table_complete (time : Nat) {requests : List Check} (valid : Derives time requests) :
    (entry (table time requests) 0).isSome = true := by
  induction valid with
  | nil => rfl
  | @dead check tail dry _ prior =>
    change (tryHead time check tail (table time tail)).isSome = true
    unfold tryHead
    rw [if_pos dry]
    obtain ⟨input,found⟩ := Option.isSome_iff_exists.mp prior
    rw [found]
    rfl
  | @lastRun head positive accepted =>
    cases head with
    | nil => exact (positive rfl).elim
    | cons check tail =>
      apply tryHead_has time check tail (table time tail) (check::tail).length (by simp)
      unfold tryRun
      rw [List.take_length,if_pos accepted,List.drop_length]
      rfl
  | @withRun head gap tail positive accepted dry _ prior =>
    cases head with
    | nil => exact (positive rfl).elim
    | cons first earlier =>
      let rest := earlier ++ gap::tail
      let count := (first::earlier).length
      have whole : first::rest = (first::earlier) ++ gap::tail := rfl
      change (tryHead time first rest (table time rest)).isSome = true
      apply tryHead_has time first rest (table time rest) count
      · rw [whole,List.length_append]
        exact ⟨by simp [count],Nat.le_add_right _ _⟩
      have takeHead : (first::rest).take count = first::earlier := by
        rw [whole,List.take_append_of_le_length (Nat.le_refl _),List.take_length]
      have atGap : (first::rest).drop count = gap::tail := by rw [whole,List.drop_left]
      have afterGap := drop_head_suffix (first::rest) count gap tail atGap
      change rest.drop count = tail at afterGap
      have available : count ≤ rest.length := by
        dsimp [rest,count]
        simp only [List.length_cons,List.length_append]
        omega
      unfold tryRun
      rw [takeHead,if_pos accepted,atGap]
      change (if gap dark then (entry (table time rest) count).map
        (Plan.run count) else none).isSome = true
      rw [if_pos dry,entry_suffix time rest count available,afterGap]
      obtain ⟨answer,known⟩ := Option.isSome_iff_exists.mp prior
      rw [known]
      rfl

/-- Return a finite eastern column of length request height plus twice the
    observation time. Its first row is at origin minus observation time. -/
def solve (time : Nat) (requests : List Check) : Option (List Bool) :=
  (entry (table time (withHalo time requests)) 0).map Plan.input

theorem solve_exact (time : Nat) (requests : List Check) (origin : Int) :
    (solve time requests).isSome = true ↔ Fits time origin requests := by
  rw [← derives_iff_fits time origin requests]
  unfold solve
  rw [Option.isSome_map']
  constructor
  · intro found
    obtain ⟨input,chosen⟩ := Option.isSome_iff_exists.mp found
    have answer := table_sound time _ input chosen
    apply (derives_iff_finite time origin _).mpr
    exact ⟨input.input,answer.1,answer.2 origin⟩
  · exact table_complete time

theorem solve_witness (time : Nat) (requests : List Check) (input : List Bool)
    (solved : solve time requests = some input) (origin : Int) :
    input.length = requests.length+2*time ∧
      checkRows (run time empty (tape (origin-(time : Int)) input)) origin requests = true := by
  obtain ⟨plan,chosen,rfl⟩ := Option.map_eq_some'.mp solved
  have proof := table_sound time _ plan chosen
  refine ⟨by
    rw [proof.1]
    simp only [withHalo,List.length_append,List.length_replicate]
    omega,?_⟩
  have checked := proof.2 (origin-(time : Int))
  rwa [checkRows_withHalo] at checked

theorem solve_physical (high : Bool) (column : Int) (time : Nat) (origin : Int) (requests : List Check) :
    (solve time requests).isSome = true ↔ PhysicalFits high column time origin requests :=
  (solve_exact time requests origin).trans (fits_iff_physical high column time origin requests)


theorem solve_replays (high : Bool) (column : Int) (time : Nat) (origin : Int)
    (requests : List Check) (input : List Bool) (solved : solve time requests = some input) :
    checkRows (physicalTracks high (installs column (tape (origin-(time : Int)) input)) column time)
      origin requests = true := by
  let east := tape (origin-(time : Int)) input
  have eastBlank (p : Point) (outside : column+1 < p.1) : installs column east p = false := by
    exact if_neg (by omega)
  have westBlank (y : Int) : installs column east (column,y) = false := by
    exact if_neg (by simp; omega)
  rw [tracks_exact high _ column time eastBlank westBlank]
  simpa only [installs,if_pos rfl] using (solve_witness time requests input solved origin).2

end CVLab.CausalColumnSeam.ExteriorCut.BlankWestRuns.Inverse
