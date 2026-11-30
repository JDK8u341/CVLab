import CVLab.LifeChainCut

namespace CVLab

open BoundaryMachine

private def darkCut (snapshot : AdjacentTileSnapshot) : LifeCutSnapshot := (snapshot,0)

private def lifeCutFibre : List LifeCutState :=
  (adjacentFibre lifeAdjacentObstruction.first).flatMap fun state =>
    (List.finRange 4).map fun hidden => (state, Fin.castLE (by decide) hidden)

private theorem lifeCutFibre_covers (state : LifeCutState)
    (reports : lifeChainCut.emit state = darkCut lifeAdjacentObstruction.first) :
    state ∈ lifeCutFibre := by
  have joint : (twoAdjacentTiles life).emit state.1 = lifeAdjacentObstruction.first := congrArg Prod.fst reports
  have hidden : state.2.val / 4 = 0 := congrArg (fun s : LifeCutSnapshot => s.2.val) reports
  let bits : Fin 4 := ⟨state.2.val, by omega⟩
  apply List.mem_flatMap.mpr
  refine ⟨state.1, by rw [← joint]; exact adjacentFibre_covers life state.1, ?_⟩
  exact List.mem_map.mpr ⟨bits, mem_finRange bits, Prod.ext rfl (Fin.ext rfl)⟩

private def cutPivot : List LifeCutState := [((0,363),0)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 15000000 in
private theorem cut_entry :
    lifeChainCut.wireEnds lifeChainCut.emit lifeCutFibre
      [darkCut lifeAdjacentObstruction.first, darkCut lifeAdjacentObstruction.pulse] = cutPivot := by
  decide +kernel

private theorem cut_loop : lifeChainCut.wireFollow lifeChainCut.emit cutPivot (darkCut lifeAdjacentObstruction.pulse) = cutPivot := by
  decide +kernel

private theorem cut_exit : ((lifeAdjacentObstruction.approach ++ [lifeAdjacentObstruction.last]).map darkCut).foldl
    (lifeChainCut.wireFollow lifeChainCut.emit) cutPivot = [] := by
  decide +kernel

private theorem lifeCut_rejects (repetitions : Nat) :
    ¬ lifeChainCut.TraceAllowed lifeChainCut.emit (fun _ => True) ((lifeAdjacentObstruction.word repetitions).map darkCut) := by
  have loop (n : Nat) :
      (List.replicate n (darkCut lifeAdjacentObstruction.pulse)).foldl (lifeChainCut.wireFollow lifeChainCut.emit) cutPivot =
        cutPivot := by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ, List.foldl_cons, cut_loop, ih]
  change ¬ lifeChainCut.TraceAllowed lifeChainCut.emit (fun _ => True)
    (darkCut lifeAdjacentObstruction.first :: ((lifeAdjacentObstruction.middle repetitions ++ [lifeAdjacentObstruction.last]).map darkCut))
  apply lifeChainCut.trace_rejected_by_fibre lifeChainCut.emit _ lifeCutFibre _ _ (fun s _ => lifeCutFibre_covers s)
  change lifeChainCut.wireEnds lifeChainCut.emit lifeCutFibre ((lifeAdjacentObstruction.word repetitions).map darkCut) = []
  have shape : lifeAdjacentObstruction.word repetitions = [lifeAdjacentObstruction.first,lifeAdjacentObstruction.pulse] ++
      (List.replicate repetitions lifeAdjacentObstruction.pulse ++
        (lifeAdjacentObstruction.approach ++ [lifeAdjacentObstruction.last])) := by
    simp [AdjacentObstruction.word, AdjacentObstruction.middle, List.append_assoc]
  rw [shape, List.map_append, lifeChainCut.wireEnds_append _ _ _ _ (by simp)]
  simp only [List.map_cons, List.map_nil]
  rw [cut_entry, List.map_append, List.map_replicate, List.foldl_append, loop]
  exact cut_exit

def lifeChainFromSeeds (extra : Nat) (state : LifeChainState extra) : Prop :=
  ∃ seed : LifeChainState extra, (∀ i, seed i ∈ fourSlotSeeds) ∧
    ∃ commands, (packedLifeChain extra).run seed commands = state

def lifeChainHistory (extra : Nat) : List (LifeChainSnapshot extra) → Prop :=
  (packedLifeChain extra).TraceAllowed (packedLifeChain extra).emit (lifeChainFromSeeds extra)

def paddedLifeWord (extra repetitions : Nat) : List (LifeChainSnapshot extra) :=
  (lifeAdjacentObstruction.word repetitions).map (padAdjacentPair extra 0)

private theorem lifeChain_closed (extra : Nat) (state : LifeChainState extra)
    (reached : lifeChainFromSeeds extra state) (command : Fin (2 ^ (extra + 3))) :
    lifeChainFromSeeds extra ((packedLifeChain extra).advance command state) := by
  obtain ⟨seed, member, route, rfl⟩ := reached
  exact ⟨seed, member, route ++ [command], (packedLifeChain extra).run_append seed route [command]⟩

private theorem pad_run (extra : Nat) (s : AdjacentTileState) (commands : List (Fin 4)) :
    (packedLifeChain extra).run (padAdjacentPair extra 0 s) (commands.map (padAdjacentDrive extra)) =
      padAdjacentPair extra 0 ((twoAdjacentTiles life).run s commands) := by
  induction commands generalizing s with
  | nil => rfl
  | cons command rest ih =>
    simp only [List.map_cons, run, padAdjacent_advance]
    exact ih _

private theorem pad_trace (extra : Nat) (s : AdjacentTileState) (commands : List (Fin 4)) :
    (packedLifeChain extra).wireTrace (packedLifeChain extra).emit
      (padAdjacentPair extra 0 s) (commands.map (padAdjacentDrive extra)) =
        ((twoAdjacentTiles life).wireTrace (twoAdjacentTiles life).emit s commands).map (padAdjacentPair extra 0) := by
  induction commands generalizing s with
  | nil => simp [wireTrace, padAdjacent_emit]
  | cons command rest ih =>
    simp only [List.map_cons, wireTrace, padAdjacent_emit, padAdjacent_advance, ih]

private theorem lift_history (extra : Nat) (word : List AdjacentTileSnapshot) (legal : twoTileHistory life word) :
    lifeChainHistory extra (word.map (padAdjacentPair extra 0)) := by
  obtain ⟨s, reached, witness⟩ := legal
  obtain ⟨seed, member, history, rfl⟩ := reached
  have seedOK : ∀ i, padAdjacentPair extra 0 seed i ∈ fourSlotSeeds := by
    obtain ⟨a, aOK, tail⟩ := List.mem_flatMap.mp member
    obtain ⟨b, bOK, rfl⟩ := List.mem_map.mp tail
    have empty : (0 : Fin 512) ∈ fourSlotSeeds := by decide +kernel
    intro i
    by_cases first : i.val = 0 <;> by_cases second : i.val = 1 <;>
      simp [padAdjacentPair, first, second, aOK, bOK, empty]
  have reach : lifeChainFromSeeds extra (padAdjacentPair extra 0 ((twoAdjacentTiles life).run seed history)) :=
    ⟨padAdjacentPair extra 0 seed, seedOK, history.map (padAdjacentDrive extra), pad_run extra seed history⟩
  rcases witness with empty | ⟨commands, reports⟩
  · exact ⟨_, reach, .inl (by simp [empty])⟩
  · exact ⟨_, reach, .inr ⟨commands.map (padAdjacentDrive extra), by rw [pad_trace, reports]⟩⟩

private theorem readLifeCut_pad (extra : Nat) (s : AdjacentTileSnapshot) :
    readLifeCut (padAdjacentPair extra 0 s) = darkCut s := by
  simp [readLifeCut, padAdjacentPair, chainFirst, chainSecond, chainThird, darkCut]

theorem paddedLifeWord_rejected (extra repetitions : Nat) : ¬ lifeChainHistory extra (paddedLifeWord extra repetitions) := by
  rintro ⟨state, starts, empty | ⟨commands, reports⟩⟩
  · simp [paddedLifeWord, AdjacentObstruction.word] at empty
  · have allDark : ∀ snapshot ∈ (packedLifeChain extra).wireTrace (packedLifeChain extra).emit state commands,
        snapshot (chainThird extra) = 0 := by
      rw [reports]
      intro snapshot present
      obtain ⟨old, _, rfl⟩ := List.mem_map.mp present
      simp [padAdjacentPair, chainThird]
    have projected := lifeCut_history state commands allDark
    apply lifeCut_rejects repetitions
    refine ⟨lifeCutState state, trivial, .inr ⟨commands.map lifeCutCommand, ?_⟩⟩
    rw [projected, reports]
    simp [paddedLifeWord, List.map_map, Function.comp_def, readLifeCut_pad]

theorem paddedLifeWord_minimal (extra repetitions : Nat) :
    MinimallyForbidden (lifeChainHistory extra) (paddedLifeWord extra repetitions) := by
  have narrow := (adjacentLife_forbidden_family repetitions).1.2
  let middle := lifeAdjacentObstruction.middle repetitions
  let first := lifeAdjacentObstruction.first
  let last := lifeAdjacentObstruction.last
  have front : twoTileHistory life (first :: middle) :=
    narrow _ (List.prefix_append (first :: middle) [last]).isInfix (by simp [AdjacentObstruction.word, middle])
  have back : twoTileHistory life (middle ++ [last]) :=
    narrow _ (List.suffix_cons first (middle ++ [last])).isInfix (by simp [AdjacentObstruction.word, middle])
  refine ⟨paddedLifeWord_rejected extra repetitions, ?_⟩
  intro factor inside short
  simp only [paddedLifeWord, AdjacentObstruction.word, List.map_append, List.map_cons, List.map_nil] at inside short
  have backWide := lift_history extra _ back
  simp only [List.map_append, List.map_cons, List.map_nil] at backWide
  exact (packedLifeChain extra).traceAllowed_proper_factor (packedLifeChain extra).emit _ (lifeChain_closed extra)
    (lift_history extra _ front) backWide inside short

abbrev LifeChainView (extra : Nat) := Nat × (Fin (extra + 1) → Fin 128)

private def extraTile (extra : Nat) (i : Fin (extra + 1)) : Fin (extra + 3) := ⟨i.val + 2, by have := i.isLt; omega⟩

def lifeChainJoinedView (extra : Nat) (snapshot : LifeChainSnapshot extra) : LifeChainView extra :=
  (adjacentEraseLeft 6 (snapshot (chainFirst extra), snapshot (chainSecond extra)), fun i => snapshot (extraTile extra i))

def lifeChainTileView (extra : Nat) (tile : Fin (extra + 3)) (snapshot : LifeChainSnapshot extra) : LifeChainView extra :=
  ((snapshot tile).val, fun _ => 0)

def lifeChainViews (extra : Nat) : List (LifeChainSnapshot extra → LifeChainView extra) :=
  lifeChainJoinedView extra :: (List.finRange (extra + 3)).map (lifeChainTileView extra)

private theorem pad_view_witness (extra repetitions : Nat) (wide : LifeChainSnapshot extra → LifeChainView extra)
    (narrow : AdjacentTileSnapshot → Nat) (member : narrow ∈ lifeAdjacentViews)
    (coerceView : Nat → LifeChainView extra)
    (projection : ∀ s, wide (padAdjacentPair extra 0 s) = coerceView (narrow s)) :
    ProjectsTo (lifeChainHistory extra) wide ((paddedLifeWord extra repetitions).map wide) := by
  obtain ⟨word, legal, agrees⟩ := (adjacentLife_forbidden_family repetitions).2 narrow member
  refine ⟨word.map (padAdjacentPair extra 0), lift_history extra _ legal, ?_⟩
  simpa only [List.map_map, Function.comp_def, paddedLifeWord, projection] using congrArg (List.map coerceView) agrees

private theorem paddedLifeWord_projections (extra repetitions : Nat) (view : LifeChainSnapshot extra → LifeChainView extra)
    (selected : view ∈ lifeChainViews extra) :
    ProjectsTo (lifeChainHistory extra) view ((paddedLifeWord extra repetitions).map view) := by
  rcases List.mem_cons.mp selected with rfl | individual
  · apply pad_view_witness extra repetitions _ (adjacentEraseLeft 6) (by simp [lifeAdjacentViews]) (fun n => (n, fun _ => 0))
    intro s
    apply Prod.ext
    · simp [lifeChainJoinedView, padAdjacentPair, chainFirst, chainSecond]
    · funext i
      have notFirst : i.val + 2 ≠ 0 := by omega
      have notSecond : i.val + 2 ≠ 1 := by omega
      simp [lifeChainJoinedView, extraTile, padAdjacentPair, notFirst, notSecond]
  · obtain ⟨tile, _, rfl⟩ := List.mem_map.mp individual
    by_cases first : tile.val = 0
    · exact pad_view_witness extra repetitions _ adjacentLeftView (by simp [lifeAdjacentViews]) (fun n => (n, fun _ => 0))
        (fun s => by simp [lifeChainTileView, padAdjacentPair, first, adjacentLeftView])
    · by_cases second : tile.val = 1
      · exact pad_view_witness extra repetitions _ adjacentRightView (by simp [lifeAdjacentViews]) (fun n => (n, fun _ => 0))
          (fun s => by simp [lifeChainTileView, padAdjacentPair, first, second, adjacentRightView])
      · exact pad_view_witness extra repetitions _ adjacentLeftView (by simp [lifeAdjacentViews]) (fun _ => (0, fun _ => 0))
          (fun s => by simp [lifeChainTileView, padAdjacentPair, first, second])

/-- Every chain of at least three tiles has no finite window bound with these long projections. -/
theorem lifeLongChain_no_fixed_windows (extra k : Nat) :
    ¬ WindowComplete (lifeChainHistory extra) (lifeChainViews extra) k := by
  intro complete
  have long : k < (paddedLifeWord extra k).length := by
    simp only [paddedLifeWord, AdjacentObstruction.word, AdjacentObstruction.middle, List.length_map,
      List.length_append, List.length_cons, List.length_nil, List.length_replicate]
    omega
  obtain ⟨illegal, proper⟩ := paddedLifeWord_minimal extra k
  exact illegal ((complete (paddedLifeWord extra k)).mpr ⟨fun factor inside short =>
    proper factor inside (Nat.lt_of_le_of_lt short long), paddedLifeWord_projections extra k⟩)

end CVLab
