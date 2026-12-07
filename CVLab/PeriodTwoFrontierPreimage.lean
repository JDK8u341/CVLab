import CVLab.PeriodTwoProjectedPreimage
import CVLab.FrontierWitness

namespace CVLab.PeriodicColumns.ReceiverPreimage

private def frontierRows (pins : List (Point × Bool)) (seed : Config) : Signal 1 :=
  fun y lane =>
    let p : Point := (lane.val,y)
    match pinnedAt pins p with
    | some bit => bit
    | none => seed p

private def makeClause (pins : List (Point × Bool)) (center : Int) (q : Reading k) : LocalClause Point :=
  let sites := (q.initialSites center).filter (fun p => (pinnedAt pins p).isNone)
  let accepts := fun seed => readCell (frontierRows pins seed) (q.site center).2 q.age.val q.lane == q.value
  ⟨sites,accepts,by
    intro a b agree
    unfold accepts
    rw [readCell_exact,readCell_exact]
    have same : agreeWithin q.age.val (q.site center) (place (frontierRows pins a)) (place (frontierRows pins b)) := by
      intro p inside
      let representative : Point := ((residue 1 p.1).val,p.2)
      have supported := q.site_in_cone center p inside
      change (match pinnedAt pins representative with | some bit => bit | none => a representative) =
        (match pinnedAt pins representative with | some bit => bit | none => b representative)
      cases fixed : pinnedAt pins representative with
      | some _ => rfl
      | none =>
        exact agree representative (List.mem_filter.mpr ⟨supported,by simp [fixed]⟩)
    change (evolve highLife q.age.val (place (frontierRows pins a)) (q.site center) == q.value) =
      (evolve highLife q.age.val (place (frontierRows pins b)) (q.site center) == q.value)
    rw [evolve_local highLife q.age.val same]⟩

private theorem clause_holds (pins : List (Point × Bool)) (center : Int) (q : Reading k) (seed : Config) :
    (makeClause pins center q).accepts seed = true ↔ q.Holds center (place (frontierRows pins seed)) := by
  simp only [makeClause,beq_iff_eq,readCell_exact,Reading.Holds,Reading.site]

private def clauses (pins : List (Point × Bool)) (base : Int) (word : List (List (Reading k))) :
    List (LocalClause Point) :=
  (List.finRange word.length).flatMap fun i => word[i.val].map (makeClause pins (base+i.val))

private theorem all_clauses (pins : List (Point × Bool)) (base : Int) (word : List (List (Reading k))) (seed : Config) :
    (∀ clause ∈ clauses pins base word, clause.accepts seed = true) ↔
      Fits base word (place (frontierRows pins seed)) := by
  constructor
  · intro good i q requested
    exact (clause_holds pins (base+i.val) q seed).mp (good _
      (List.mem_flatMap.mpr ⟨i,mem_finRange i,List.mem_map.mpr ⟨q,requested,rfl⟩⟩))
  · intro good clause found
    obtain ⟨i,_,mapped⟩ := List.mem_flatMap.mp found
    obtain ⟨q,requested,same⟩ := List.mem_map.mp mapped
    rw [← same]
    exact (clause_holds _ _ _ _).mpr (good i q requested)

structure FrontierProgram where
  pins : List (Point × Bool)
  witness : FrontierWitness.Witness

def FrontierProgram.decode (program : FrontierProgram) : Config :=
  place (frontierRows program.pins (FrontierWitness.read program.witness))

theorem FrontierProgram.periodic (program : FrontierProgram) : Periodic 1 program.decode :=
  place_periodic _

/-- Every request is processed in the given order. A site's accumulated
value is retained in the frontier only while a later request uses it. -/
def compileFrontier (base : Int) (word : List (List (Reading k))) : Option FrontierProgram :=
  let pins := fixedSites base word
  (FrontierWitness.solve (clauses pins base word)).map fun witness => ⟨pins,witness⟩

theorem compileFrontier_sound (base : Int) (word : List (List (Reading k)))
    {program : FrontierProgram} (found : compileFrontier base word = some program) :
    Fits base word program.decode := by
  let pins := fixedSites base word
  cases picked : FrontierWitness.solve (clauses pins base word) with
  | none => simp [compileFrontier,← show pins = fixedSites base word from rfl,picked] at found
  | some witness =>
    have same : (⟨pins,witness⟩ : FrontierProgram) = program := by
      simpa [compileFrontier,← show pins = fixedSites base word from rfl,picked] using found
    subst program
    exact (all_clauses pins base word (FrontierWitness.read witness)).mp (FrontierWitness.solve_sound _ picked)

theorem compileFrontier_exact (base : Int) (word : List (List (Reading k))) :
    (compileFrontier base word).isSome = true ↔ ∃ seed : Config, Periodic 1 seed ∧ Fits base word seed := by
  constructor
  · intro admitted
    cases found : compileFrontier base word with
    | none => simp [found] at admitted
    | some program => exact ⟨_,program.periodic,compileFrontier_sound base word found⟩
  · rintro ⟨seed,periodic,fits⟩
    let pins := fixedSites base word
    have initial : place (frontierRows pins seed) = seed := by
      funext p
      let representative : Point := ((residue 1 p.1).val,p.2)
      have agrees : seed representative = seed p := congrFun (place_sample seed periodic) p
      change (match pinnedAt pins representative with | some bit => bit | none => seed representative) = seed p
      cases pinned : pinnedAt pins representative with
      | none => exact agrees
      | some bit => exact (pinnedAt_sound base word seed fits representative pinned).symm.trans agrees
    have accepts := (FrontierWitness.solve_exact (clauses pins base word)).mpr
      ⟨seed,(all_clauses pins base word seed).mpr (initial.symm ▸ fits)⟩
    change ((FrontierWitness.solve (clauses pins base word)).map
      (fun witness => FrontierProgram.mk pins witness)).isSome = true
    cases found : FrontierWitness.solve (clauses pins base word) <;> simp_all only [Option.map_none',Option.map_some',Option.isSome_none,Option.isSome_some,Bool.false_eq_true]

theorem compileFrontier_same_admission (base : Int) (word : List (List (Reading k))) :
    (compileFrontier base word).isSome = (compileProjected k base word).isSome :=
  Bool.eq_iff_iff.mpr ((compileFrontier_exact base word).trans (compileProjected_exact k base word).symm)

/-- For each request, count the bits carried in and the bits newly
introduced. These counts exclude age-zero fixed sites. -/
def frontierProfile (base : Int) (word : List (List (Reading k))) : List (Nat × Nat) :=
  FrontierWitness.profile (clauses (fixedSites base word) base word)

end CVLab.PeriodicColumns.ReceiverPreimage
