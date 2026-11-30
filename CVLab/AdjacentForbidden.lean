import CVLab.TwoAdjacentTiles

namespace CVLab

open BoundaryMachine

structure AdjacentObstruction where
  first : AdjacentTileSnapshot
  pulse : AdjacentTileSnapshot
  approach : List AdjacentTileSnapshot
  last : AdjacentTileSnapshot

def AdjacentObstruction.middle (pattern : AdjacentObstruction) (extra : Nat) : List AdjacentTileSnapshot :=
  pattern.pulse :: (List.replicate extra pattern.pulse ++ pattern.approach)

def AdjacentObstruction.word (pattern : AdjacentObstruction) (extra : Nat) : List AdjacentTileSnapshot :=
  (pattern.first :: pattern.middle extra) ++ [pattern.last]

def AdjacentPump {Visible : Type} (rule : Rule) (view : AdjacentTileSnapshot → Visible)
    (seed state : AdjacentTileState) (startup enter leave : List (Fin 4)) (cycle : Fin 4)
    (lead : List AdjacentTileSnapshot) (pulse : AdjacentTileSnapshot) (exit : List AdjacentTileSnapshot) : Prop :=
  let machine := twoAdjacentTiles rule
  let read := view ∘ machine.emit
  seed ∈ adjacentTileSeeds ∧ machine.run seed startup = state ∧
  machine.wireTrace read state enter = lead.map view ++ [view pulse] ∧
  machine.advance cycle (machine.run state enter) = machine.run state enter ∧
  read (machine.run state enter) = view pulse ∧
  (machine.wireTrace read (machine.run state enter) leave).tail = exit.map view

theorem adjacentPump_allowed {Visible : Type} (rule : Rule) (view : AdjacentTileSnapshot → Visible)
    (seed state : AdjacentTileState) (startup enter leave : List (Fin 4)) (cycle : Fin 4)
    (lead : List AdjacentTileSnapshot) (pulse : AdjacentTileSnapshot) (exit : List AdjacentTileSnapshot)
    (checked : AdjacentPump rule view seed state startup enter leave cycle lead pulse exit) (extra : Nat) :
    (twoAdjacentTiles rule).TraceAllowed (view ∘ (twoAdjacentTiles rule).emit)
      ((twoAdjacentTiles rule).ReachFrom adjacentTileSeeds) ((lead ++ [pulse] ++ List.replicate extra pulse ++ exit).map view) := by
  obtain ⟨seedMember, starts, entry, fixed, report, suffix⟩ := checked
  simpa only [List.map_append, List.map_cons, List.map_nil, List.map_replicate] using
    (twoAdjacentTiles rule).traceAllowed_pump (view ∘ (twoAdjacentTiles rule).emit)
      ((twoAdjacentTiles rule).ReachFrom adjacentTileSeeds) state ⟨seed, seedMember, startup, starts⟩
      enter leave cycle (lead.map view) (view pulse) (exit.map view) entry fixed report suffix extra

def AdjacentPumpRejects (rule : Rule) (pattern : AdjacentObstruction)
    (fibre pivot : List AdjacentTileState) : Prop :=
  let machine := twoAdjacentTiles rule
  machine.wireEnds machine.emit fibre [pattern.first, pattern.pulse] = pivot ∧
    machine.wireFollow machine.emit pivot pattern.pulse = pivot ∧
    (pattern.approach ++ [pattern.last]).foldl (machine.wireFollow machine.emit) pivot = []

theorem adjacentPump_impossible (rule : Rule) (pattern : AdjacentObstruction) (fibre pivot : List AdjacentTileState)
    (covers : ∀ state, (twoAdjacentTiles rule).ReachFrom adjacentTileSeeds state →
      (twoAdjacentTiles rule).emit state = pattern.first → state ∈ fibre)
    (checked : AdjacentPumpRejects rule pattern fibre pivot) (extra : Nat) :
    ¬ twoTileHistory rule (pattern.word extra) := by
  obtain ⟨enter, fixed, exit⟩ := checked
  let machine := twoAdjacentTiles rule
  have loop (n : Nat) : (List.replicate n pattern.pulse).foldl (machine.wireFollow machine.emit) pivot = pivot := by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ, List.foldl_cons, fixed, ih]
  change ¬ machine.TraceAllowed machine.emit (machine.ReachFrom adjacentTileSeeds)
    (pattern.first :: ((pattern.middle extra) ++ [pattern.last]))
  apply machine.trace_rejected_by_fibre machine.emit _ fibre _ _ covers
  change machine.wireEnds machine.emit fibre ([pattern.first, pattern.pulse] ++
    (List.replicate extra pattern.pulse ++ pattern.approach) ++ [pattern.last]) = []
  rw [List.append_assoc, List.append_assoc (List.replicate extra pattern.pulse), machine.wireEnds_append _ _ _ _ (by simp), enter,
    List.foldl_append, loop]
  exact exit

theorem adjacentPump_minimal (rule : Rule) (pattern : AdjacentObstruction) (extra : Nat)
    (rejected : ¬ twoTileHistory rule (pattern.word extra))
    (front : twoTileHistory rule (pattern.first :: pattern.middle extra))
    (back : twoTileHistory rule (pattern.middle extra ++ [pattern.last])) :
    MinimallyForbidden (twoTileHistory rule) (pattern.word extra) :=
  ⟨rejected, fun _ inside shorter =>
    (twoAdjacentTiles rule).traceAllowed_proper_factor (twoAdjacentTiles rule).emit _
      (fun _ seed command => reachFrom_next (machine := twoAdjacentTiles rule) (seeds := adjacentTileSeeds) seed command)
      front back inside shorter⟩

theorem adjacentPump_prefix (rule : Rule) (pattern : AdjacentObstruction)
    (seed state : AdjacentTileState) (startup enter leave : List (Fin 4)) (cycle : Fin 4)
    (checked : AdjacentPump rule id seed state startup enter leave cycle [pattern.first] pattern.pulse pattern.approach)
    (extra : Nat) : twoTileHistory rule (pattern.first :: pattern.middle extra) := by
  have witness := adjacentPump_allowed rule id seed state startup enter leave cycle [pattern.first] pattern.pulse pattern.approach checked extra
  simpa only [twoTileHistory, AdjacentObstruction.middle, List.map_id, List.cons_append, List.nil_append] using witness

theorem adjacentPump_suffix (rule : Rule) (pattern : AdjacentObstruction)
    (seed state : AdjacentTileState) (startup leave : List (Fin 4)) (cycle : Fin 4)
    (checked : AdjacentPump rule id seed state startup [] leave cycle [] pattern.pulse (pattern.approach ++ [pattern.last]))
    (extra : Nat) : twoTileHistory rule (pattern.middle extra ++ [pattern.last]) := by
  have witness := adjacentPump_allowed rule id seed state startup [] leave cycle [] pattern.pulse
    (pattern.approach ++ [pattern.last]) checked extra
  simpa only [twoTileHistory, AdjacentObstruction.middle, List.map_id, List.cons_append, List.nil_append, List.append_assoc] using witness

theorem adjacentPump_projection {Visible : Type} (rule : Rule) (pattern : AdjacentObstruction)
    (view : AdjacentTileSnapshot → Visible) (seed state : AdjacentTileState)
    (startup enter leave : List (Fin 4)) (cycle : Fin 4)
    (checked : AdjacentPump rule view seed state startup enter leave cycle [pattern.first] pattern.pulse
      (pattern.approach ++ [pattern.last])) (extra : Nat) :
    ProjectsTo (twoTileHistory rule) view ((pattern.word extra).map view) := by
  apply ((twoAdjacentTiles rule).projectsTo_iff_traceAllowed (twoAdjacentTiles rule).emit _ view _).mpr
  have witness := adjacentPump_allowed rule view seed state startup enter leave cycle [pattern.first] pattern.pulse
    (pattern.approach ++ [pattern.last]) checked extra
  simpa only [AdjacentObstruction.word, AdjacentObstruction.middle, List.cons_append, List.nil_append, List.append_assoc] using witness

theorem no_adjacent_window_bound (rule : Rule) (pattern : AdjacentObstruction) (views : List (AdjacentTileSnapshot → Nat))
    (witness : ∀ extra, MinimallyForbidden (twoTileHistory rule) (pattern.word extra) ∧
      ∀ view ∈ views, ProjectsTo (twoTileHistory rule) view ((pattern.word extra).map view)) (k : Nat) :
    ¬ WindowComplete (twoTileHistory rule) views k := by
  intro complete
  have long : k < (pattern.word k).length := by
    simp only [AdjacentObstruction.word, AdjacentObstruction.middle, List.length_append, List.length_cons,
      List.length_replicate, List.length_nil]
    omega
  obtain ⟨⟨illegal, factors⟩, checks⟩ := witness k
  exact illegal ((complete (pattern.word k)).mpr ⟨fun factor inside small =>
    factors factor inside (Nat.lt_of_le_of_lt small long), checks⟩)

end CVLab
