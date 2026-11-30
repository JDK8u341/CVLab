import CVLab.InteractionLocality
import CVLab.LocalLinearLifting

namespace CVLab

def columnSeed (column : Int) (values : Int → Bool) : Config :=
  fun site => (site.1 == column) && values site.2

private theorem columnSeed_evolve_before (rule : Rule) (quiet : rule false 0 = false)
    (column : Int) (values : Int → Bool) (time : Nat) (site : Point)
    (before : site.1 < column-time) : evolve rule time (columnSeed column values) site = false := by
  have agrees : agreeWithin time site (columnSeed column values) emptyConfig := by
    intro q near
    have other : q.1 ≠ column := by omega
    simp [columnSeed,emptyConfig,beq_eq_false_iff_ne.mpr other]
  have dead (t : Nat) : evolve rule t emptyConfig = emptyConfig := by
    induction t with
    | zero => rfl
    | succ t ih => rw [evolve,ih,step_empty rule quiet]
  rw [evolve_local rule time agrees,dead]
  rfl

private theorem step_before_column (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (input : Config) (edge y : Int) (before : ∀ q, q.1 < edge → input q = false) :
    step rule input (edge-1,y) = rowErode (fun z => input (edge,z)) y := by
  have center (z : Int) : input (edge-1,z) = false := before (edge-1,z) (by omega)
  have west (z : Int) : input ((edge-1)+(-1),z) = false := before ((edge-1)+(-1),z) (by omega)
  have east : (edge-1)+1 = edge := by omega
  have lower : y+(-1) = y-1 := by omega
  simp only [step,neighborCount,moore,add,List.filter_cons,List.filter_nil,center,west,east,lower,Int.add_zero,
    Bool.false_eq_true,if_false,rowErode]
  rcases supported with rfl | rfl <;>
    cases input (edge,y-1) <;> cases input (edge,y) <;> cases input (edge,y+1) <;> rfl

/-- On the leading edge of a single seeded column, the full planar rule
    acts as a three-input AND at each generation. No other cells are clamped. -/
theorem evolve_column_front (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (column : Int) (values : Int → Bool) (time : Nat) (y : Int) :
    evolve rule time (columnSeed column values) (column-time,y) =
      iterate rowErode time values y := by
  have quiet : rule false 0 = false := by rcases supported with rfl | rfl <;> decide
  induction time generalizing y with
  | zero => simp [evolve,iterate,columnSeed]
  | succ t ih =>
    have edge : column - ((t+1 : Nat) : Int) = (column - (t : Int))-1 := by omega
    rw [evolve,edge,step_before_column rule supported _ _ _
      (columnSeed_evolve_before rule quiet column values t)]
    change rowErode (fun z => evolve rule t (columnSeed column values) (column-t,z)) y =
      rowErode (iterate rowErode t values) y
    rw [show (fun z => evolve rule t (columnSeed column values) (column-t,z)) =
      iterate rowErode t values from funext ih]

theorem evolve_column_front_iff (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (column : Int) (values : Int → Bool) (time : Nat) (y : Int) :
    evolve rule time (columnSeed column values) (column-time,y) = true ↔
      ∀ z : Int, y-time ≤ z → z ≤ y+time → values z = true := by
  rw [evolve_column_front rule supported,iterate_rowErode]

def planarFrontSites (time : Nat) (column y : Int) : List Point :=
  (columnsInCone time y).map (fun z => (column,z))

theorem planarFrontSites_length (time : Nat) (column y : Int) :
    (planarFrontSites time column y).length = 2*time+1 := by
  simp [planarFrontSites,columnsInCone]

theorem mem_planarFrontSites (time : Nat) (column y : Int) (site : Point) :
    site ∈ planarFrontSites time column y ↔ site.1 = column ∧ y-time ≤ site.2 ∧ site.2 ≤ y+time := by
  constructor
  · intro listed
    obtain ⟨z,near,rfl⟩ := List.mem_map.mp listed
    obtain ⟨i,inside,rfl⟩ := List.mem_map.mp near
    have limit := List.mem_range.mp inside
    simp only [true_and]
    omega
  · rintro ⟨same,low,high⟩
    have listed : site.2 ∈ columnsInCone time y :=
      column_in_cone time (y,0) (site.2,0) ⟨low,high,by omega,by omega⟩
    exact List.mem_map.mpr ⟨site.2,listed,Prod.ext same.symm rfl⟩

theorem planarFrontSites_nodup (time : Nat) (column y : Int) :
    (planarFrontSites time column y).Nodup := by
  unfold planarFrontSites columnsInCone
  rw [List.map_map]
  apply List.pairwise_map.mpr
  apply List.nodup_range.imp
  intro a b different equal
  apply different
  have vertical := congrArg Prod.snd equal
  simp only [Function.comp_apply] at vertical
  omega

private theorem evolve_column_front_all (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (column : Int) (input : Config) (time : Nat) (y : Int) :
    evolve rule time (fun p => (p.1 == column) && input p) (column-time,y) =
      (planarFrontSites time column y).all input := by
  have onlyColumn : (fun p => (p.1 == column) && input p) = columnSeed column (fun z => input (column,z)) := by
    funext ⟨x,z⟩
    by_cases same : x = column
    · simp [same,columnSeed]
    · simp [columnSeed,beq_eq_false_iff_ne.mpr same]
  rw [onlyColumn]
  apply Bool.eq_iff_iff.mpr
  rw [evolve_column_front_iff rule supported,List.all_eq_true]
  constructor
  · intro all point listed
    obtain ⟨same,low,high⟩ := (mem_planarFrontSites _ _ _ _).mp listed
    exact (Prod.ext same.symm rfl : (column,point.2) = point) ▸ all point.2 low high
  · intro all z low high
    exact all _ ((mem_planarFrontSites _ _ _ _).mpr ⟨rfl,low,high⟩)

/-- The GF(2) interaction degree of a single cell's planar reading grows at
    least linearly in time, for both Life and HighLife. -/
theorem planar_evolve_degree_lower (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (time degree : Nat) (p : Point) (smaller : degree < 2*time+1) :
    ¬ SlotDegree (Index := Point) degree (fun input : Config => evolve rule time input p) := by
  intro bounded
  let column : Int := p.1+time
  have same : p = (column-time,p.2) := by
    apply Prod.ext
    · dsimp [column]
      omega
    · rfl
  have limited := slotDegree_pullback (fun site value => (site.1 == column) && value) bounded
  have formula : (fun input : Config => evolve rule time (fun site => (site.1 == column) && input site) p) =
      (fun input => (planarFrontSites time column p.2).all input) := by
    funext input
    calc
      _ = evolve rule time (fun site => (site.1 == column) && input site) (column-time,p.2) :=
          congrArg (evolve rule time _) same
      _ = _ := evolve_column_front_all rule supported column input time p.2
  rw [formula] at limited
  apply slotDegree_all_lower _ (planarFrontSites_nodup time column p.2) degree _ limited
  simpa only [planarFrontSites_length] using smaller

/-- Every site along the leading edge of the causal square can be essential,
    even with finite initial support. -/
theorem planar_front_site_essential (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (time : Nat) (p site : Point) (listed : site ∈ planarFrontSites time (p.1+time) p.2) :
    ∃ first second : List Point,
      (∀ q, q ≠ site → finitePattern first q = finitePattern second q) ∧
      evolve rule time (finitePattern first) p = true ∧ evolve rule time (finitePattern second) p = false := by
  let column : Int := p.1+time
  let sites := planarFrontSites time column p.2
  let removed := sites.filter (· != site)
  have read (cells : List Point) (within : ∀ q ∈ cells, q ∈ sites) :
      evolve rule time (finitePattern cells) p = sites.all (finitePattern cells) := by
    have columnOnly : (fun q => (q.1 == column) && finitePattern cells q) = finitePattern cells := by
      funext q
      cases alive : finitePattern cells q
      · simp [alive]
      · have member := within q (List.contains_iff_mem.mp alive)
        have atColumn := ((mem_planarFrontSites _ _ _ _).mp member).1
        simp [atColumn,alive]
    have atFront : (column-time,p.2) = p := by
      apply Prod.ext
      · dsimp [column]; omega
      · rfl
    simpa only [columnOnly,atFront] using evolve_column_front_all rule supported column (finitePattern cells) time p.2
  refine ⟨sites,removed,?_,?_,?_⟩
  · intro q different
    apply Bool.eq_iff_iff.mpr
    simp [finitePattern,removed,List.contains_iff_mem,different]
  · rw [read sites (fun _ h => h),List.all_eq_true]
    exact fun q member => List.contains_iff_mem.mpr member
  · rw [read removed (fun _ member => (List.mem_filter.mp member).1)]
    apply Bool.eq_false_iff.mpr
    intro all
    have live := List.all_eq_true.mp all site listed
    have member := List.contains_iff_mem.mp live
    simp [removed] at member

theorem planar_evolve_radius_sharp (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (time radius : Nat) (p : Point) (smaller : radius < time) :
    ∃ first second : List Point, agreeWithin radius p (finitePattern first) (finitePattern second) ∧
      evolve rule time (finitePattern first) p ≠ evolve rule time (finitePattern second) p := by
  let site : Point := (p.1+time,p.2)
  have member : site ∈ planarFrontSites time (p.1+time) p.2 :=
    (mem_planarFrontSites _ _ _ _).mpr ⟨rfl,by dsimp [site]; omega,by dsimp [site]; omega⟩
  obtain ⟨first,second,same,trueOutput,falseOutput⟩ := planar_front_site_essential rule supported time p site member
  refine ⟨first,second,?_,by rw [trueOutput,falseOutput]; decide⟩
  intro q near
  apply same q
  intro equal
  subst q
  dsimp [site] at near
  omega

/-- A Koopman-invariant family containing a single cell reading cannot be
    confined to uniformly bounded interaction degree. -/
theorem plane_no_boundedDegree_invariant {rule : Rule} (supported : rule = life ∨ rule = highLife)
    (degree : Nat) (p : Point) (family : (Config → Bool) → Prop)
    (includesCell : family (fun input => input p))
    (closed : ∀ f, family f → family (fun input => f (step rule input)))
    (bounded : ∀ f, family f → SlotDegree (Index := Point) degree f) : False := by
  have included (time : Nat) : family (fun input => evolve rule time input p) := by
    induction time with
    | zero => exact includesCell
    | succ t ih =>
      have same (input : Config) : evolve rule (t+1) input = evolve rule t (step rule input) := by
        simpa only [evolve,Nat.add_comm 1 t] using evolve_add rule 1 t input
      simpa only [same] using (closed _ ih)
  exact planar_evolve_degree_lower rule supported degree degree p (by omega) (bounded _ (included degree))

/-- Even an affine map with arbitrary spatial dependence cannot predict
    the whole layer at time T from uniform feature windows of radius below T. -/
theorem planar_affine_readout_radius_lower {Channel : Type u} {rule : Rule}
    (supported : rule = life ∨ rule = highLife) (time radius : Nat)
    (encode : Config → (Channel × Point → Bool)) (observe : (Channel × Point → Bool) → Config)
    (locality : UniformLocalEncoding radius encode) (affineRead : PreservesPairXor observe)
    (reads : ∀ input, observe (encode input) = evolve rule time input) : time ≤ radius := by
  apply Nat.le_of_not_gt
  intro smaller
  let col : Int := time
  let low : Int := -(time : Int)
  let high : Int := time
  let vertical (a b : Bool) (z : Int) : Bool :=
    if z = low then a else if z = high then b else decide (low < z ∧ z < high)
  let input (a b : Bool) := columnSeed col (vertical a b)
  have endpoints : low < high := by dsimp [low,high]; omega
  have distinct : high ≠ low := by omega
  have leftToggle (b : Bool) (q : Point) (different : q ≠ (col,low)) :
      input false b q = input true b q := by
    by_cases column : q.1 = col
    · have notLow : q.2 ≠ low := fun same => different (Prod.ext column same)
      simp [input,columnSeed,vertical,notLow]
    · simp [input,columnSeed,beq_eq_false_iff_ne.mpr column]
  have rightToggle (a : Bool) (q : Point) (different : q ≠ (col,high)) :
      input a false q = input a true q := by
    by_cases column : q.1 = col
    · have notHigh : q.2 ≠ high := fun same => different (Prod.ext column same)
      simp [input,columnSeed,vertical,notHigh]
    · simp [input,columnSeed,beq_eq_false_iff_ne.mpr column]
  have apart (p : Point) : ¬ (within radius p (col,low) ∧ within radius p (col,high)) := by
    dsimp [low,high]
    omega
  have separated := localEncoding_two_toggles locality input (col,low) (col,high) leftToggle rightToggle apart
  have response (a b : Bool) : evolve rule time (input a b) (0,0) = (a && b) := by
    have front : (col-(time : Int), (0 : Int)) = (0,0) := by simp [col]
    rw [← front]
    apply Bool.eq_iff_iff.mpr
    rw [evolve_column_front_iff rule supported,Bool.and_eq_true_iff]
    constructor
    · intro all
      have lo := all low (by dsimp [low]; omega) (by dsimp [low]; omega)
      have hi := all high (by dsimp [high]; omega) (by dsimp [high]; omega)
      exact ⟨by simpa [vertical] using lo,by simpa [vertical,distinct] using hi⟩
    · rintro ⟨ha,hb⟩ z lower upper
      by_cases lo : z = low
      · simp [vertical,lo,ha]
      · by_cases hi : z = high
        · simp [vertical,lo,hi,hb,distinct]
        · have inside : low < z ∧ z < high := by dsimp [low,high] at *; omega
          simp [vertical,lo,hi,inside]
  have outputs := congrFun (affineRead _ _ _ _ separated) (0,0)
  simp only [fieldXor,reads,response] at outputs
  contradiction

theorem planar_affine_readout_radius_achievable (rule : Rule) (time : Nat) :
    ∃ (encode : Config → (Unit × Point → Bool)) (observe : (Unit × Point → Bool) → Config),
      UniformLocalEncoding time encode ∧ PreservesPairXor observe ∧
        ∀ input, observe (encode input) = evolve rule time input := by
  refine ⟨fun input coordinate => evolve rule time input coordinate.2,fun feature p => feature ((),p),?_,?_,?_⟩
  · intro a b coordinate near
    exact evolve_local rule time near
  · apply preservesPairXor_of_linear
    intro _ _
    rfl
  · intro input
    rfl

end CVLab
