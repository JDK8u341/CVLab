import CVLab.OneColumnTimeSchedule
import CVLab.OneColumnCompactInverse

namespace CVLab.CausalColumnSeam.ExteriorCut.BlankWestRuns.Inverse.TimeSchedule

/-- The effective height for a band of query times includes twice its spread. -/
def searchHeight (lower upper height : Nat) : Nat := height + 2*(upper-lower)

theorem interval_candidate_bound (lower upper height : Nat) :
    (paddingPairs (searchHeight lower upper height+3)).length ≤
      (searchHeight lower upper height+4)*(searchHeight lower upper height+4) :=
  paddingPairs_length_le _

private def tryInterval (upper : Nat) (origin : Int) (schedule : Schedule) (pads : Nat × Nat) : Bool :=
  intervalScore (startAt origin upper pads.1) (endAt origin schedule.length upper pads.2) origin schedule

private def wideCheck (lower upper : Nat) (origin : Int) (schedule : Schedule) : Option Seed :=
  if schedule.all darkPass then some .empty
  else ((paddingPairs (searchHeight lower upper schedule.length+3)).find? (tryInterval upper origin schedule)).map
    fun (left,right) => .interval (startAt origin upper left) (endAt origin schedule.length upper right)

def solveBand (lower upper : Nat) (origin : Int) (schedule : Schedule) : Option Seed :=
  if 2*lower ≤ searchHeight lower upper schedule.length+5 then
    (solvePadded upper schedule).map (.finite (origin-(upper : Int)))
  else wideCheck lower upper origin schedule

private theorem wide_sound (lower upper : Nat) (origin : Int) (schedule : Schedule) (seed : Seed)
    (picked : wideCheck lower upper origin schedule = some seed) :
    score (trajectory seed.line) origin schedule = true := by
  unfold wideCheck at picked
  split at picked
  · rename_i passes
    rcases Option.some.inj picked with rfl
    exact (dark_schedule origin schedule).trans passes
  · obtain ⟨⟨left,right⟩,chosen,rfl⟩ := Option.map_eq_some'.mp picked
    have good := List.find?_some chosen
    unfold tryInterval at good
    rwa [intervalScore_exact] at good

theorem solveBand_replays (lower upper : Nat) (origin : Int) (schedule : Schedule) (seed : Seed)
    (picked : solveBand lower upper origin schedule = some seed) :
    score (trajectory seed.line) origin schedule = true := by
  unfold solveBand at picked
  split at picked
  · obtain ⟨input,solved,rfl⟩ := Option.map_eq_some'.mp picked
    exact solvePadded_replays upper origin schedule input solved
  · exact wide_sound lower upper origin schedule seed picked

/-- In the long-offset regime only one run can contribute across the entire
    schedule. The same pair of endpoints is reused for every time and row. -/
private theorem wide_complete (lower upper : Nat) (ordered : lower ≤ upper)
    (origin : Int) (schedule : Schedule) (bounded : Bounded schedule lower upper)
    (long : searchHeight lower upper schedule.length+5 < 2*lower) (fits : Fits origin schedule) :
    (wideCheck lower upper origin schedule).isSome = true := by
  obtain ⟨input,length,passes⟩ := finiteWitness schedule upper bounded origin fits
  let lo := origin-(upper : Int)
  let frame := compile lo input
  have width : lo+((input.length-1 : Nat) : Int)-lo+1+5 < 4*(lower : Int) := by
    unfold searchHeight at long
    omega
  rw [← compile_seed] at passes
  change score (trajectory (listSeed frame.pieces)) origin schedule = true at passes
  unfold wideCheck
  split
  · rfl
  · rename_i needsLight
    have someLarge : ∃ piece ∈ frame.pieces, Large lower piece := by
      apply Classical.byContradiction
      intro absent
      have noLight := score_eq (trajectory (listSeed frame.pieces)) (trajectory empty) origin schedule (by
        intro row listed query asked y _ _
        have notEarly := (bounded row listed query asked).1
        have tracks := track_pair query.1 frame.pieces frame.separated (empty,empty) (by
          intro k x
          rw [all_dark lower query.1 notEarly frame.pieces (fun p present big => absent ⟨p,present,big⟩)]
          cases x using Fin.cases <;> rfl)
        simp only [trajectory,tracks,empty_fixed])
      rw [noLight] at passes
      exact needsLight ((dark_schedule origin schedule).symm.trans passes)
    obtain ⟨piece,listed,large⟩ := someLarge
    have retains := score_eq (trajectory (listSeed frame.pieces)) (trajectory (interval piece.lo piece.hi))
      origin schedule (by
        intro row present query asked y _ _
        have notEarly := (bounded row present query asked).1
        have tracks := track_pair query.1 frame.pieces frame.separated (predict query.1 piece.lo piece.hi)
          (only_large frame lower query.1 width notEarly piece listed large)
        simp only [trajectory,tracks,predict_exact])
    rw [retains] at passes
    obtain ⟨loBound,hiBound⟩ := frame.contained piece listed
    have hiLimit : piece.hi ≤ origin+(schedule.length : Int)+(upper : Int)-1 := by
      dsimp [lo] at hiBound
      unfold searchHeight at long
      omega
    let left := (piece.lo-lo).toNat
    let right := (origin+(schedule.length : Int)+(upper : Int)-1-piece.hi).toNat
    have pads : left+right ≤ searchHeight lower upper schedule.length+3 := by
      unfold Large at large
      dsimp [left,right,lo,searchHeight] at *
      omega
    have snappedLo : startAt origin upper left = piece.lo := by dsimp [startAt,left,lo] at *; omega
    have snappedHi : endAt origin schedule.length upper right = piece.hi := by dsimp [endAt,right]; omega
    have chosen : tryInterval upper origin schedule (left,right) = true := by
      simpa only [tryInterval,snappedLo,snappedHi,intervalScore_exact] using passes
    rw [Option.isSome_map',List.find?_isSome]
    exact ⟨(left,right),(paddingPairs_exact _ _ _).mpr pads,chosen⟩

theorem solveBand_exact (lower upper : Nat) (ordered : lower ≤ upper)
    (origin : Int) (schedule : Schedule) (bounded : Bounded schedule lower upper) :
    (solveBand lower upper origin schedule).isSome = true ↔ Fits origin schedule := by
  constructor
  · intro yes
    obtain ⟨seed,picked⟩ := Option.isSome_iff_exists.mp yes
    exact ⟨seed.line,solveBand_replays lower upper origin schedule seed picked⟩
  · intro fits
    unfold solveBand
    split
    · rw [Option.isSome_map']
      exact (solvePadded_exact schedule upper bounded origin).mpr fits
    · rename_i long
      exact wide_complete lower upper ordered origin schedule bounded (by omega) fits

theorem solveBand_physical (high : Bool) (column : Int) (lower upper : Nat) (ordered : lower ≤ upper)
    (origin : Int) (schedule : Schedule) (bounded : Bounded schedule lower upper) :
    (solveBand lower upper origin schedule).isSome = true ↔ PhysicalFits high column origin schedule :=
  (solveBand_exact lower upper ordered origin schedule bounded).trans (fits_iff_physical high column origin schedule)

theorem solveBand_replays_planar (high : Bool) (column : Int) (lower upper : Nat)
    (origin : Int) (schedule : Schedule) (seed : Seed)
    (picked : solveBand lower upper origin schedule = some seed) :
    score (physicalTracks high (installs column seed.line) column) origin schedule = true := by
  rw [installs_score]
  exact solveBand_replays lower upper origin schedule seed picked

theorem padded_length_bound (lower upper height : Nat) (ordered : lower ≤ upper)
    (short : 2*lower ≤ searchHeight lower upper height+5) :
    height+2*upper ≤ 2*searchHeight lower upper height+5 := by
  dsimp [searchHeight] at *
  omega


private def times (schedule : Schedule) : List Nat :=
  schedule.flatten.map Prod.fst

def bounds (schedule : Schedule) : Nat × Nat :=
  let clock := times schedule
  (clock.min?.getD 0,clock.max?.getD 0)

theorem bounds_bounded (schedule : Schedule) : Bounded schedule (bounds schedule).1 (bounds schedule).2 := by
  intro row present query asked
  have member : query.1 ∈ times schedule :=
    List.mem_map_of_mem (List.mem_flatten.mpr ⟨row,present,asked⟩)
  exact ⟨List.min?_getD_le_of_mem member,List.le_max?_getD_of_mem member⟩

theorem bounds_ordered (schedule : Schedule) : (bounds schedule).1 ≤ (bounds schedule).2 := by
  cases shape : times schedule with
  | nil => simp [bounds,shape]
  | cons head rest =>
    have present : head ∈ times schedule := by rw [shape]; exact List.mem_cons_self
    exact Nat.le_trans (List.min?_getD_le_of_mem present) (List.le_max?_getD_of_mem present)

def solve (origin : Int) (schedule : Schedule) : Option Seed :=
  let limits := bounds schedule
  solveBand limits.1 limits.2 origin schedule

theorem solve_physical (high : Bool) (column origin : Int) (schedule : Schedule) :
    (solve origin schedule).isSome = true ↔ PhysicalFits high column origin schedule :=
  solveBand_physical high column _ _ (bounds_ordered schedule) origin schedule (bounds_bounded schedule)

theorem solve_replays_planar (high : Bool) (column origin : Int) (schedule : Schedule) (seed : Seed)
    (picked : solve origin schedule = some seed) :
    score (physicalTracks high (installs column seed.line) column) origin schedule = true :=
  solveBand_replays_planar high column _ _ origin schedule seed picked

def postpone (delay : Nat) (schedule : Schedule) : Schedule :=
  schedule.map fun row => row.map fun query => (query.1+delay,query.2)

theorem postpone_length (delay : Nat) (schedule : Schedule) :
    (postpone delay schedule).length = schedule.length :=
  List.length_map _

theorem postpone_bounded (delay : Nat) (schedule : Schedule) (bounded : Bounded schedule lower upper) :
    Bounded (postpone delay schedule) (lower+delay) (upper+delay) := by
  intro row listed q asked
  have preimage : ∃ previous ∈ schedule, (previous.map fun query : Query => (query.1+delay,query.2)) = row :=
    List.mem_map.mp listed
  obtain ⟨previous,oldListed,rfl⟩ := preimage
  have request : ∃ query ∈ previous, (query.1+delay,query.2) = q := List.mem_map.mp asked
  obtain ⟨query,oldAsked,rfl⟩ := request
  have good := bounded previous oldListed query oldAsked
  exact ⟨Nat.add_le_add_right good.1 _,Nat.add_le_add_right good.2 _⟩

theorem score_postpone (delay : Nat) (schedule : Schedule) (view : View) (origin : Int) :
    score view origin (postpone delay schedule) =
      score (fun t => view (t+delay)) origin schedule := by
  induction schedule generalizing origin with
  | nil => rfl
  | cons row rest prior =>
    unfold postpone
    rw [List.map_cons,score,score]
    change (_ && score view (origin+1) (postpone delay rest)) = _
    rw [prior]
    simp only [rowPass,List.all_map,Function.comp_def]

private theorem intervalCheck_grow (lower upper : Nat) (ordered : lower ≤ upper)
    (origin : Int) (schedule : Schedule) (bounded : Bounded schedule lower upper)
    (long : searchHeight lower upper schedule.length+5 < 2*lower) (pads : Nat × Nat)
    (listed : pads ∈ paddingPairs (searchHeight lower upper schedule.length+3)) :
    tryInterval (upper+4) origin (postpone 4 schedule) pads = tryInterval upper origin schedule pads := by
  rcases pads with ⟨left,right⟩
  have budget := (paddingPairs_exact _ _ _).mp listed
  let lo := startAt origin upper left
  let hi := endAt origin schedule.length upper right
  have first : startAt origin (upper+4) left = lo-4 := by dsimp [startAt,lo]; omega
  have last : endAt origin schedule.length (upper+4) right = hi+4 := by dsimp [endAt,hi]; omega
  have fits : lo+1 ≤ hi := by
    dsimp [lo,hi,startAt,endAt,searchHeight] at *
    omega
  simp only [tryInterval,postpone_length,first,last,intervalScore_exact,score_postpone]
  apply score_eq
  intro row present query known y _ _
  have positive := (bounded row present query known).1
  simp only [trajectory,grow_four query.1 (by omega) lo hi fits]
  rfl

/-- Shift every query together by four. The long-band catalog remains exact,
    even when different rows ask at different times and in any order. -/
theorem solveBand_period_four (lower upper : Nat) (ordered : lower ≤ upper)
    (origin : Int) (schedule : Schedule) (bounded : Bounded schedule lower upper)
    (long : searchHeight lower upper schedule.length+5 < 2*lower) :
    (solveBand (lower+4) (upper+4) origin (postpone 4 schedule)).isSome =
      (solveBand lower upper origin schedule).isSome := by
  have height : searchHeight (lower+4) (upper+4) (postpone 4 schedule).length =
      searchHeight lower upper schedule.length := by rw [postpone_length]; simp [searchHeight]
  unfold solveBand
  rw [height,if_neg (by omega),if_neg (by omega)]
  unfold wideCheck
  rw [show searchHeight (lower+4) (upper+4)
    (postpone 4 schedule).length + 3 = searchHeight lower upper schedule.length+3 by rw [height]]
  have blank : (postpone 4 schedule).all darkPass = schedule.all darkPass := by
    rw [← dark_schedule origin, ← dark_schedule origin, score_postpone]
    unfold trajectory
    simp only [empty_fixed]
  rw [blank]
  split
  · rfl
  · simp only [Option.isSome_map']
    apply Bool.eq_iff_iff.mpr
    simp only [List.find?_isSome]
    have eq := intervalCheck_grow lower upper ordered origin schedule bounded long
    exact ⟨fun ⟨choice,listed,pass⟩ => ⟨choice,listed,(eq choice listed).symm.trans pass⟩,
      fun ⟨choice,listed,pass⟩ => ⟨choice,listed,(eq choice listed).trans pass⟩⟩

theorem physical_period_four (high : Bool) (column origin : Int) (lower upper : Nat) (ordered : lower ≤ upper)
    (schedule : Schedule) (bounded : Bounded schedule lower upper)
    (long : searchHeight lower upper schedule.length+5 < 2*lower) :
    PhysicalFits high column origin (postpone 4 schedule) ↔ PhysicalFits high column origin schedule := by
  rw [← solveBand_physical high column (lower+4) (upper+4) (by omega)
      origin (postpone 4 schedule) (postpone_bounded 4 schedule bounded),
    ← solveBand_physical high column lower upper ordered origin schedule bounded,
    solveBand_period_four lower upper ordered origin schedule bounded long]

end CVLab.CausalColumnSeam.ExteriorCut.BlankWestRuns.Inverse.TimeSchedule
