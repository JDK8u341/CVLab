import Std

namespace CVLab.RunPlan

/-- Geometric models supply only these local replay laws. The parser and its
    suffix table are independent of the observation alphabet and the time schedule. -/
structure Model (Request : Type) where
  darkPass : Request → Bool
  permitsRun : Nat → List Request → Bool
  replay : List Bool → Int → List Request → Bool
  nil : ∀ input origin, replay input origin [] = true
  deadCons : ∀ origin check tail input,
    replay (false::input) origin (check::tail) =
      (darkPass check && replay input (origin+1) tail)
  finalRun : ∀ origin head,
    replay (List.replicate head.length true) origin head = permitsRun head.length head
  runCons : ∀ origin head gap tail input,
    replay (List.replicate head.length true ++ false::input) origin (head ++ gap::tail) =
      (permitsRun head.length head && darkPass gap &&
        replay input (origin+(head.length : Int)+1) tail)

variable {Request : Type}

/-- Run lengths are typed by the associated list of row requests. The intervening
    dead row is the certificate allowing one run to be solved independently. -/
inductive Derives (model : Model Request) : List Request → Prop where
  | nil : Derives model []
  | dead {check : Request} {tail : List Request} :
      model.darkPass check = true → Derives model tail → Derives model (check::tail)
  | lastRun {head : List Request} :
      head ≠ [] → model.permitsRun head.length head = true → Derives model head
  | withRun {head : List Request} {gap : Request} {tail : List Request} :
      head ≠ [] → model.permitsRun head.length head = true → model.darkPass gap = true →
      Derives model tail → Derives model (head ++ gap::tail)

def FiniteFits (model : Model Request) (origin : Int) (requests : List Request) : Prop :=
  ∃ input : List Bool, input.length = requests.length ∧
    model.replay input origin requests = true

theorem Derives.finiteFits {model : Model Request} {requests : List Request} (derived : Derives model requests)
    (origin : Int) : FiniteFits model origin requests := by
  induction derived generalizing origin with
  | nil => exact ⟨[],rfl,model.nil [] origin⟩
  | @dead check tail accepts _ prior =>
    obtain ⟨input,size,reads⟩ := prior (origin+1)
    exact ⟨false::input,by simp [size],by rw [model.deadCons,accepts,reads]; rfl⟩
  | @lastRun head _ accepts =>
    exact ⟨List.replicate head.length true,List.length_replicate,by rw [model.finalRun,accepts]⟩
  | @withRun head gap tail _ accepts gapFits _ prior =>
    obtain ⟨input,size,reads⟩ := prior (origin+(head.length : Int)+1)
    refine ⟨List.replicate head.length true ++ false::input,by simp [size],?_⟩
    rw [model.runCons,accepts,gapFits,reads]
    rfl

private theorem split_live (input : List Bool) : ∃ count rest,
    input = List.replicate count true ++ rest ∧ (rest = [] ∨ ∃ tail, rest = false::tail) := by
  induction input with
  | nil => exact ⟨0,[],rfl,.inl rfl⟩
  | cons bit input prior =>
    cases bit
    · exact ⟨0,false::input,rfl,.inr ⟨input,rfl⟩⟩
    · obtain ⟨count,rest,equal,shape⟩ := prior
      exact ⟨count+1,rest,by simp only [List.replicate_succ,List.cons_append,← equal],shape⟩

private theorem fits_proof (model : Model Request) (size : Nat) :
    ∀ (requests : List Request), requests.length = size →
      ∀ (origin : Int), FiniteFits model origin requests → Derives model requests := by
  induction size using Nat.strongRecOn with
  | ind size prior =>
    intro requests count origin
    rintro ⟨input,lengthEq,reads⟩
    cases input with
    | nil =>
      have emptyRequests : requests = [] := List.length_eq_zero_iff.mp lengthEq.symm
      rw [emptyRequests]
      exact .nil
    | cons bit input =>
      cases bit
      · cases requests with
        | nil => simp at lengthEq
        | cons check tail =>
          rw [model.deadCons,Bool.and_eq_true] at reads
          exact .dead reads.1 (prior tail.length (by simp only [List.length_cons] at count; omega)
            tail rfl (origin+1) ⟨input,by simpa using lengthEq,reads.2⟩)
      · obtain ⟨runLength,remaining,equal,shape⟩ := split_live (true::input)
        have positive : 0 < runLength := by
          apply Nat.pos_of_ne_zero
          intro zero
          rw [zero,List.replicate_zero,List.nil_append] at equal
          rcases shape with none|⟨rest,deadStart⟩
          · rw [none] at equal
            cases equal
          · rw [deadStart] at equal
            cases List.cons.inj equal |>.1
        rw [equal] at lengthEq reads
        rcases shape with rfl|⟨suffix,rfl⟩
        · simp only [List.append_nil,List.length_replicate] at lengthEq reads
          apply Derives.lastRun (by intro gone; simp [gone] at lengthEq; omega)
          rw [lengthEq] at reads
          rwa [model.finalRun] at reads
        · have lengths : requests.length = runLength + (suffix.length+1) := by
            simpa only [List.length_append,List.length_replicate,List.length_cons] using lengthEq.symm
          let head := requests.take runLength
          let tail := requests.drop (runLength+1)
          let gap := requests[runLength]'(by omega)
          have countHead : head.length = runLength := by
            change (requests.take runLength).length = runLength
            rw [List.length_take,Nat.min_eq_left (by omega)]
          have countTail : tail.length = suffix.length := by
            simp only [tail,List.length_drop]
            omega
          have splitRequests : requests = head ++ gap::tail := by
            unfold head tail gap
            rw [← List.drop_eq_getElem_cons (by omega : runLength < requests.length),List.take_append_drop]
          have chunked :
              model.replay (List.replicate head.length true ++ false::suffix)
                origin (head ++ gap::tail) = true := by
            simpa only [countHead,← splitRequests] using reads
          rw [model.runCons,Bool.and_eq_true,Bool.and_eq_true] at chunked
          have derived := prior tail.length (by omega) tail rfl (origin+(head.length : Int)+1)
            ⟨suffix,countTail.symm,chunked.2⟩
          rw [splitRequests]
          exact .withRun (by intro gone; simp [gone] at countHead; omega) chunked.1.1 chunked.1.2 derived

theorem derives_iff_finite (model : Model Request) (origin : Int) (requests : List Request) :
    Derives model requests ↔ FiniteFits model origin requests :=
  ⟨fun proof => proof.finiteFits origin,fits_proof model requests.length requests rfl origin⟩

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

private def tryRun (model : Model Request) (requests : List Request) (suffixes : Cached)
    (count : Nat) : Option Plan :=
  if model.permitsRun count (requests.take count) then
    match requests.drop count with
    | [] => some (.last count)
    | guard::_ =>
      if model.darkPass guard then (entry suffixes count).map (Plan.run count)
      else none
  else none

private def tryHead (model : Model Request) (check : Request) (tail : List Request) (suffixes : Cached) :
    Option Plan :=
  match if model.darkPass check then (entry suffixes 0).map Plan.gap else none with
  | some input => some input
  | none => (List.range' 1 (check::tail).length).findSome? (tryRun model (check::tail) suffixes)

/-- Each entry shares the completed suffix table. The run test uses the bounded
    residual replay, independently of the observation time. -/
private def table (model : Model Request) : List Request → Cached
  | [] => [some .empty]
  | check::tail =>
    let suffixes := table model tail
    tryHead model check tail suffixes :: suffixes

private theorem entry_suffix (model : Model Request) (requests : List Request) (index : Nat) (fits : index ≤ requests.length) :
    entry (table model requests) index = entry (table model (requests.drop index)) 0 := by
  induction requests generalizing index with
  | nil => have zero : index = 0 := by simp at fits; omega
           subst index
           rfl
  | cons head rest prior =>
    cases index with
    | zero => rfl
    | succ index =>
      change entry (table model rest) index = entry (table model (rest.drop index)) 0
      apply prior
      simp only [List.length_cons] at fits
      omega

private def Answer (model : Model Request) (requests : List Request) (plan : Plan) : Prop :=
  plan.input.length = requests.length ∧
    ∀ origin, model.replay plan.input origin requests = true

private theorem inRange (requests : List Request) (count : Nat) :
    count ∈ List.range' 1 requests.length ↔ 0 < count ∧ count ≤ requests.length := by
  simp only [List.mem_range',Nat.one_mul]
  constructor
  · rintro ⟨i,below,rfl⟩
    omega
  · rintro ⟨positive,within⟩
    exact ⟨count-1,by omega,by omega⟩

private theorem drop_head_suffix (requests : List Request) (count : Nat) (guard : Request) (rest : List Request)
    (shape : requests.drop count = guard::rest) : requests.drop (count+1) = rest := by
  have next := congrArg (List.drop 1) shape
  simpa only [List.drop_drop,List.drop_succ_cons,List.drop_zero] using next

private theorem tryRun_sound (model : Model Request) (check : Request) (tail : List Request) (suffixes : Cached)
    (sound : ∀ i input, i ≤ tail.length → entry suffixes i = some input → Answer model (tail.drop i) input)
    (count : Nat) (within : count ≤ (check::tail).length) (input : Plan)
    (chosen : tryRun model (check::tail) suffixes count = some input) : Answer model (check::tail) input := by
  let head := (check::tail).take count
  have headSize : head.length = count := by simp only [head,List.length_take,Nat.min_eq_left within]
  unfold tryRun at chosen
  split at chosen
  · rename_i passed
    change model.permitsRun count head = true at passed
    have splitRequests : head ++ (check::tail).drop count = check::tail := List.take_append_drop _ _
    split at chosen
    · rename_i final
      have same := Option.some.inj chosen
      have all : head = check::tail := by simpa only [final,List.append_nil] using splitRequests
      subst input
      unfold Answer
      simp only [Plan.input]
      refine ⟨by rw [List.length_replicate,← headSize,all],fun origin => ?_⟩
      rw [← all,← headSize,model.finalRun]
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
        rw [frames,← headSize,model.runCons,headSize,passed,dry,valid.2]
        rfl
      · contradiction
  · contradiction

private theorem tryHead_sound (model : Model Request) (check : Request) (tail : List Request) (suffixes : Cached)
    (sound : ∀ i input, i ≤ tail.length → entry suffixes i = some input → Answer model (tail.drop i) input)
    (input : Plan) (chosen : tryHead model check tail suffixes = some input) :
    Answer model (check::tail) input := by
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
      rw [model.deadCons,dry,feasible.2]
      rfl
    · contradiction
  · obtain ⟨count,available,selected⟩ := List.exists_of_findSome?_eq_some chosen
    exact tryRun_sound model check tail suffixes sound count ((inRange _ _).mp available).2 input selected

private theorem table_sound_at (model : Model Request) (size : Nat) :
    ∀ (requests : List Request), requests.length = size → ∀ input : Plan,
      entry (table model requests) 0 = some input → Answer model requests input := by
  induction size using Nat.strongRecOn with
  | ind size prior =>
    intro requests length input chosen
    cases requests with
    | nil =>
      change some .empty = some input at chosen
      have fixed := Option.some.inj chosen
      subst input
      exact ⟨rfl,fun y => model.nil [] y⟩
    | cons check tail =>
      change tryHead model check tail (table model tail) = some input at chosen
      apply tryHead_sound model check tail (table model tail) _ input chosen
      intro index rest within found
      rw [entry_suffix model tail index within] at found
      simp only [List.length_cons] at length
      exact prior (tail.drop index).length (by simp only [List.length_drop]; omega) (tail.drop index) rfl rest found

private theorem table_sound (model : Model Request) (requests : List Request) (input : Plan)
    (chosen : entry (table model requests) 0 = some input) : Answer model requests input :=
  table_sound_at model requests.length requests rfl input chosen

private theorem tryHead_has (model : Model Request) (check : Request) (tail : List Request) (suffixes : Cached)
    (count : Nat) (range : 0 < count ∧ count ≤ (check::tail).length)
    (success : (tryRun model (check::tail) suffixes count).isSome = true) :
    (tryHead model check tail suffixes).isSome = true := by
  unfold tryHead
  split
  · rfl
  · exact List.findSome?_isSome_iff.mpr ⟨count,(inRange _ _).mpr range,success⟩

private theorem table_complete (model : Model Request) {requests : List Request} (valid : Derives model requests) :
    (entry (table model requests) 0).isSome = true := by
  induction valid with
  | nil => rfl
  | @dead check tail dry _ prior =>
    change (tryHead model check tail (table model tail)).isSome = true
    unfold tryHead
    rw [if_pos dry]
    obtain ⟨input,found⟩ := Option.isSome_iff_exists.mp prior
    rw [found]
    rfl
  | @lastRun head positive accepted =>
    cases head with
    | nil => exact (positive rfl).elim
    | cons check tail =>
      apply tryHead_has model check tail (table model tail) (check::tail).length (by simp)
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
      change (tryHead model first rest (table model rest)).isSome = true
      apply tryHead_has model first rest (table model rest) count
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
      change (if model.darkPass gap then (entry (table model rest) count).map
        (Plan.run count) else none).isSome = true
      rw [if_pos dry,entry_suffix model rest count available,afterGap]
      obtain ⟨answer,known⟩ := Option.isSome_iff_exists.mp prior
      rw [known]
      rfl

/-- Solve the requests on an equally long, zero-padded input tape. -/
def solve (model : Model Request) (requests : List Request) : Option (List Bool) :=
  (entry (table model requests) 0).map Plan.input

theorem solve_witness (model : Model Request) (requests : List Request) (input : List Bool)
    (solved : solve model requests = some input) (origin : Int) :
    input.length = requests.length ∧ model.replay input origin requests = true := by
  obtain ⟨plan,chosen,rfl⟩ := Option.map_eq_some'.mp solved
  have proof := table_sound model _ plan chosen
  exact ⟨proof.1,proof.2 origin⟩

theorem solve_exact (model : Model Request) (requests : List Request) (origin : Int) :
    (solve model requests).isSome = true ↔ FiniteFits model origin requests := by
  constructor
  · intro found
    obtain ⟨input,chosen⟩ := Option.isSome_iff_exists.mp found
    exact ⟨input,solve_witness model requests input chosen origin⟩
  · intro fits
    unfold solve
    rw [Option.isSome_map']
    exact table_complete model ((derives_iff_finite model origin requests).mpr fits)

end CVLab.RunPlan
