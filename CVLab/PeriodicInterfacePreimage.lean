import CVLab.PeriodicFrontierPreimage

namespace CVLab.PeriodicColumns.FrontierPreimage

/-- Form the fixed-cell observations for one common interface assignment. -/
def interfacePins (left right : List (Reading p)) (values : Config) : List (Reading p) :=
  (interfaceSites left right).map fun point => fixedReading p point (values point)

theorem interfacePins_separate (left right : List (Reading p)) (values : Config)
    {a b : Reading p} (ha : a ∈ left) (hb : b ∈ right) (point : Point) :
    point ∈ freeSupport ((left++right)++interfacePins left right values) a →
      point ∉ freeSupport ((left++right)++interfacePins left right values) b := by
  apply interface_separates left right _ _ ha hb point
  intro site member
  obtain ⟨⟨q,_,inside⟩,_,_⟩ := (interfaceSites_exact left right site).mp member
  exact ⟨_,List.mem_map_of_mem member,rfl,fixedReading_site site q inside _⟩

structure InterfaceSearch (p : Nat) where
  program : Option (Program p)
  branches : Nat
  work : FrontierWitness.SearchWork

private def afterFailure (first second : InterfaceSearch p) : InterfaceSearch p :=
  ⟨second.program,first.branches+second.branches,
    ⟨first.work.checked+second.work.checked,first.work.materialized+second.work.materialized⟩⟩

private def visit (rule : LocalPolynomialRule r) (requests : List (Reading p)) (pins : List (Reading p)) :
    List Point → InterfaceSearch p
  | [] =>
    let (program,work) := compileComponents rule (requests++pins)
    ⟨program,1,work⟩
  | point::rest =>
    let low := visit rule requests (fixedReading p point false::pins) rest
    if low.program.isSome then low
    else afterFailure low (visit rule requests (fixedReading p point true::pins) rest)

private theorem fits_append (rule : Rule) (a b : List (Reading p)) (seed : Config) :
    Fits rule (a++b) seed ↔ Fits rule a seed ∧ Fits rule b seed := by
  simp only [Fits,List.mem_append]
  exact ⟨fun h => ⟨fun q l => h q (.inl l),fun q l => h q (.inr l)⟩,
    fun ⟨a,b⟩ q found => found.elim (a q) (b q)⟩

private theorem fits_keep {a b : List (Reading p)} (fit : Fits r (a++b) seed) : Fits r a seed :=
  ((fits_append r a b seed).mp fit).1

/-- For fixed interface values, existence factors over the two sides.
Each side also receives all fixed readings, including those from the other side. -/
theorem interface_factors (rule : LocalPolynomialRule r) (left right : List (Reading p)) (values : Config) :
    let extra := interfacePins left right values
    let fixed := pinsOnly ((left++right)++extra)
    (∃ seed : Config, Periodic p seed ∧ Fits r ((left++right)++extra) seed) ↔
      (∃ seed : Config, Periodic p seed ∧ Fits r (left++fixed) seed) ∧
      (∃ seed : Config, Periodic p seed ∧ Fits r (right++fixed) seed) := by
  dsimp only
  constructor
  · rintro ⟨seed,period,fit⟩
    have ⟨fitA,fitB⟩ := (fits_append r left right seed).mp (fits_keep fit)
    have fixed : Fits r (pinsOnly ((left++right)++interfacePins left right values)) seed :=
      fun q found => fit q (List.mem_filter.mp found).1
    exact ⟨⟨seed,period,(fits_append ..).mpr ⟨fitA,fixed⟩⟩,⟨seed,period,(fits_append ..).mpr ⟨fitB,fixed⟩⟩⟩
  · rintro ⟨⟨a,periodA,knownA⟩,⟨b,periodB,knownB⟩⟩
    obtain ⟨fitA,fixedA⟩ := (fits_append ..).mp knownA
    obtain ⟨fitB,fixedB⟩ := (fits_append ..).mp knownB
    apply separated_seed rule left right _ _ _ a b periodA periodB fitA fitB fixedA fixedB
    · intro q listed
      obtain ⟨point,_,rfl⟩ := List.mem_map.mp listed
      rfl
    · exact fun _ ha _ hb => interfacePins_separate left right values ha hb

private theorem visit_sound (rule : LocalPolynomialRule r) (requests pins : List (Reading p)) (sites : List Point)
    {program : Program p} (found : (visit rule requests pins sites).program = some program) :
    Fits r (requests++pins) program.decode := by
  induction sites generalizing pins with
  | nil => exact compileComponents_sound rule (requests++pins) found
  | cons point rest ih =>
    unfold visit at found
    dsimp only at found
    have keep (value : Bool) (fit : Fits r (requests++fixedReading p point value::pins) program.decode) :
        Fits r (requests++pins) program.decode := by
      obtain ⟨all,added⟩ := (fits_append ..).mp fit
      exact (fits_append ..).mpr ⟨all,fun q seen => added q (List.mem_cons_of_mem _ seen)⟩
    split at found
    · exact keep false (ih _ found)
    · exact keep true (ih _ found)

private theorem visit_complete (rule : LocalPolynomialRule r) (requests pins : List (Reading p)) (sites : List Point)
    (seed : Config) (period : Periodic p seed) (fit : Fits r (requests++pins) seed) :
    (visit rule requests pins sites).program.isSome = true := by
  induction sites generalizing pins with
  | nil => exact (compileComponents_exact rule (requests++pins)).mpr ⟨seed,period,fit⟩
  | cons point rest ih =>
    let current := fixedReading p point (seed (fixedReading p point false).site)
    have next : Fits r (requests++current::pins) seed := by
      obtain ⟨all,prior⟩ := (fits_append ..).mp fit
      apply (fits_append ..).mpr
      refine ⟨all,?_⟩
      intro q listed
      rcases List.mem_cons.mp listed with rfl | known
      · rfl
      · exact prior q known
    have available := ih (current::pins) next
    unfold visit
    dsimp only
    split
    · assumption
    · rename_i missing
      cases bit : seed (fixedReading p point false).site with
      | false => exact (missing (by simpa only [current,bit] using available)).elim
      | true => simpa only [afterFailure,current,bit] using available

private theorem visit_bound (rule : LocalPolynomialRule r) (requests pins : List (Reading p)) (sites : List Point) :
    (visit rule requests pins sites).branches ≤ 2^sites.length := by
  induction sites generalizing pins with
  | nil => exact Nat.le_refl 1
  | cons point rest ih =>
    unfold visit
    dsimp only
    split
    · exact Nat.le_trans (ih _) (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.le_succ _))
    · rw [afterFailure,List.length_cons,Nat.pow_succ,Nat.mul_two]
      exact Nat.add_le_add (ih _) (ih _)

/-- Try interface assignments in false-first order. Each leaf fixes the
same assignment for all groups, then runs the existing grouped solver. -/
def compileInterface (rule : LocalPolynomialRule r) (left right : List (Reading p)) : InterfaceSearch p :=
  visit rule (left++right) [] (interfaceSites left right)

theorem compileInterface_sound (rule : LocalPolynomialRule r) (left right : List (Reading p))
    {program : Program p} (found : (compileInterface rule left right).program = some program) :
    Fits r (left++right) program.decode :=
  fits_keep (visit_sound rule (left++right) [] (interfaceSites left right) found)

theorem compileInterface_exact (rule : LocalPolynomialRule r) (left right : List (Reading p)) :
    (compileInterface rule left right).program.isSome = true ↔
      ∃ seed : Config, Periodic p seed ∧ Fits r (left++right) seed := by
  constructor
  · intro admitted
    cases found : (compileInterface rule left right).program with
    | none => simp [found] at admitted
    | some program => exact ⟨_,program.periodic,compileInterface_sound rule left right found⟩
  · rintro ⟨seed,period,fit⟩
    exact visit_complete rule (left++right) [] (interfaceSites left right) seed period (by simpa using fit)

theorem compileInterface_branch_bound (rule : LocalPolynomialRule r) (left right : List (Reading p)) :
    (compileInterface rule left right).branches ≤ 2^(interfaceSites left right).length :=
  visit_bound rule (left++right) [] (interfaceSites left right)

end CVLab.PeriodicColumns.FrontierPreimage
