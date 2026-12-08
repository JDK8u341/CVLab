import CVLab.PeriodicColumns
import CVLab.ColumnSweep
import CVLab.FrontierWitness
import CVLab.PackedBitRouting
import CVLab.SupportComponents
import CVLab.SeparatorWitnessTable
import CVLab.SeparatorWitnessCache
import CVLab.SeparatorPrefixSearch

namespace CVLab.PeriodicColumns.FrontierPreimage

/-- `p+1` is a horizontal period. Ages and absolute row addresses are
independent of the sizes of any blocks containing the requests. -/
structure Reading (p : Nat) where
  row : Int
  lane : Fin (p+1)
  age : Nat
  value : Bool

private abbrev ReadingKey (p : Nat) := Int × Fin (p+1) × Nat × Bool

private def Reading.key (q : Reading p) : ReadingKey p :=
  (q.row,q.lane,q.age,q.value)

private def Reading.ofKey (key : ReadingKey p) : Reading p :=
  ⟨key.1,key.2.1,key.2.2.1,key.2.2.2⟩

def Reading.site (q : Reading p) : Point := (q.lane.val,q.row)

def Fits (rule : Rule) (requests : List (Reading p)) (grid : Config) : Prop :=
  ∀ q ∈ requests, evolve rule q.age grid q.site = q.value

private abbrev Pins := List (Point × Bool)

private def collectPins (requests : List (Reading p)) : Pins :=
  requests.filterMap fun q => if q.age = 0 then some (q.site,q.value) else none

private def pinned (pins : Pins) (p : Point) : Option Bool :=
  (pins.find? fun entry => entry.1 == p).map Prod.snd

private def pinIndex (pins : Pins) : Std.TreeMap Point Bool :=
  pins.foldr (fun (point,bit) known => known.insert point bit) ∅

private theorem pinIndex_exact (pins : Pins) (point : Point) :
    (pinIndex pins)[point]? = pinned pins point := by
  induction pins with
  | nil => rfl
  | cons head tail ih =>
    rcases head with ⟨address,bit⟩
    change ((pinIndex tail).insert address bit)[point]? = pinned ((address,bit)::tail) point
    rw [Std.TreeMap.getElem?_insert]
    by_cases same : address = point
    · subst address
      simp [pinned,Std.compare_eq_iff_eq]
    · simp [pinned,Std.compare_eq_iff_eq,same,ih]

private theorem pinned_exists (requests : List (Reading p)) (point : Point) :
    (pinned (collectPins requests) point).isSome = true ↔
      ∃ q ∈ requests, q.age = 0 ∧ q.site = point := by
  simp only [pinned,Option.isSome_map',List.find?_isSome,beq_iff_eq]
  constructor
  · rintro ⟨entry,listed,same⟩
    obtain ⟨q,inWord,made⟩ := List.mem_filterMap.mp listed
    by_cases now : q.age = 0
    · have equal : (q.site,q.value) = entry := by simpa [now] using made
      exact ⟨q,inWord,now,(congrArg Prod.fst equal).trans same⟩
    · simp [now] at made
  · rintro ⟨q,listed,now,same⟩
    exact ⟨(q.site,q.value),List.mem_filterMap.mpr ⟨q,listed,by simp [now]⟩,same⟩

private def readSite (pins : Pins) (seed : Config) (p : Point) : Bool :=
  match pinned pins p with
  | some bit => bit
  | none => seed p

private def rows (p : Nat) (pins : Pins) (seed : Config) : Signal p :=
  fun y lane => readSite pins seed (lane.val,y)

private theorem pinned_agrees {requests : List (Reading p)} {seed : Config}
    (fits : ∀ q ∈ requests, q.age = 0 → seed q.site = q.value)
    {point : Point} {value : Bool}
    (found : pinned (collectPins requests) point = some value) : seed point = value := by
  unfold pinned at found
  cases hit : (collectPins requests).find? (fun entry => entry.1 == point) with
  | none => simp [hit] at found
  | some entry =>
    have same := beq_iff_eq.mp (List.find?_some (p := fun entry : Point × Bool => entry.1 == point) hit)
    have val : entry.2 = value := by simpa [hit] using found
    obtain ⟨q,listed,made⟩ := List.mem_filterMap.mp (List.mem_of_find?_eq_some hit)
    by_cases now : q.age = 0
    · have eq : (q.site,q.value) = entry := by simpa [now] using made
      subst entry
      exact same ▸ val ▸ fits q listed now
    · simp [now] at made

private theorem place_rows_of_pins {requests : List (Reading p)} (period : Periodic p seed)
    (fits : ∀ q ∈ requests, q.age = 0 → seed q.site = q.value) :
    place (rows p (collectPins requests) seed) = seed := by
  funext point
  have same := congrFun (place_sample seed period) point
  change seed ((residue p point.1).val,point.2) = seed point at same
  change readSite (collectPins requests) seed ((residue p point.1).val,point.2) = seed point
  unfold readSite
  split
  · rename_i value hit
    exact (pinned_agrees fits hit).symm.trans same
  · exact same

private theorem place_rows_of_fits {requests : List (Reading p)} (period : Periodic p seed) (fits : Fits rule requests seed) :
    place (rows p (collectPins requests) seed) = seed := by
  apply place_rows_of_pins period
  intro q listed now
  have h := fits q listed
  simpa only [now,evolve] using h

private def area (p height : Nat) : Nat := (p+1)*height

private def bandSite (p : Nat) (bottom : Int) (i : Nat) : Point :=
  (((i%(p+1) : Nat) : Int),bottom+((i/(p+1) : Nat) : Int))

private theorem bandSite_index (p : Nat) (bottom : Int) (row : Nat) (lane : Fin (p+1)) :
    bandSite p bottom ((p+1)*row+lane.val) = ((lane.val : Int),bottom+(row : Int)) := by
  have pos : 0 < p+1 := Nat.zero_lt_succ p
  have index : ((p+1)*row+lane.val)/(p+1) = row := by
    rw [Nat.mul_add_div pos,Nat.div_eq_of_lt lane.isLt,Nat.add_zero]
  have col : ((p+1)*row+lane.val)%(p+1) = lane.val := by
    rw [Nat.mul_add_mod,Nat.mod_eq_of_lt lane.isLt]
  simp [bandSite,index,col]

private def bandSites (p : Nat) (bottom : Int) (height : Nat) : List Point :=
  (List.range (area p height)).map (bandSite p bottom)

private theorem bandSites_length (p : Nat) (bottom : Int) (height : Nat) :
    (bandSites p bottom height).length = area p height := by simp [bandSites]

private theorem mem_bandSites (p : Nat) (bottom : Int) (height : Nat) (point : Point) :
    point ∈ bandSites p bottom height ↔ 0 ≤ point.1 ∧ point.1 < ((p+1 : Nat) : Int) ∧
      bottom ≤ point.2 ∧ point.2 < bottom+(height : Int) := by
  have positive : 0 < p+1 := Nat.zero_lt_succ p
  constructor
  · intro found
    obtain ⟨i,inside,rfl⟩ := List.mem_map.mp found
    have size : i < (p+1)*height := List.mem_range.mp inside
    have row : i/(p+1) < height := (Nat.div_lt_iff_lt_mul positive).mpr (by rwa [Nat.mul_comm])
    have lane := Nat.mod_lt i positive
    have nonnegative : 0 ≤ ((i/(p+1) : Nat) : Int) := Int.ofNat_nonneg _
    simp only [bandSite,Prod.fst,Prod.snd]
    exact ⟨by omega,by exact_mod_cast lane,by omega,Int.add_lt_add_left (by exact_mod_cast row) _⟩
  · rintro ⟨x0,x1,y0,y1⟩
    let lane : Fin (p+1) := ⟨point.1.toNat,(Int.toNat_lt x0).mpr x1⟩
    let row := (point.2-bottom).toNat
    have rowIn : row < height := (Int.toNat_lt (by omega)).mpr (by omega)
    have small := Nat.add_lt_add_left lane.isLt ((p+1)*row)
    have bound := Nat.mul_le_mul_left (p+1) (Nat.succ_le_of_lt rowIn)
    apply List.mem_map.mpr
    refine ⟨(p+1)*row+lane.val,List.mem_range.mpr ?_,?_⟩
    · rw [area]
      rw [Nat.mul_succ] at bound
      exact Nat.lt_of_lt_of_le small bound
    · rw [bandSite_index]
      apply Prod.ext <;> dsimp [lane,row] <;> omega

private theorem bandSites_nodup (p : Nat) (bottom : Int) (height : Nat) :
    (bandSites p bottom height).Nodup := by
  apply List.pairwise_map.mpr
  apply List.nodup_range.imp
  intro i j distinct same
  have row := congrArg Prod.snd same
  have col := congrArg Prod.fst same
  have rowEq : i/(p+1) = j/(p+1) := by simp [bandSite] at row; omega
  have colEq : i%(p+1) = j%(p+1) := Int.ofNat.inj col
  exact distinct (calc
    i = i%(p+1)+(p+1)*(i/(p+1)) := (Nat.mod_add_div i (p+1)).symm
    _ = j%(p+1)+(p+1)*(j/(p+1)) := by rw [rowEq,colEq]
    _ = j := Nat.mod_add_div j (p+1))

private def bottom (q : Reading p) : Int := q.row-(q.age : Int)

private def leftEdge (q : Reading p) : Int := (q.lane.val : Int)-(q.age : Int)

private def localPeriod (q : Reading p) : Nat := min p (2*q.age)

private def worldSite (q : Reading p) (point : Point) : Point :=
  ((residue p (leftEdge q+point.1)).val,point.2)

/-- The distinct quotient representatives of the square causal cone. -/
def coneSites (q : Reading p) : List Point :=
  (bandSites (localPeriod q) (bottom q) (2*q.age+1)).map (worldSite q)

theorem coneSites_length (q : Reading p) :
    (coneSites q).length = min (p+1) (2*q.age+1)*(2*q.age+1) := by
  simp only [coneSites,List.length_map,bandSites_length,area,localPeriod]
  congr 1
  omega

private theorem left_residue (q : Reading p) (x : Int) (nonneg : 0 ≤ x) (upper : x ≤ 2*(q.age : Int)) :
    residue p (leftEdge q+((residue (localPeriod q) x).val : Int)) = residue p (leftEdge q+x) := by
  by_cases narrow : p ≤ 2*q.age
  · rw [localPeriod,Nat.min_eq_left narrow]
    simpa only [translate,Int.add_comm] using translate_residue p x (leftEdge q)
  · have wide : 2*q.age ≤ p := by omega
    have xr := residue_value (localPeriod q) x
    rw [localPeriod,Nat.min_eq_right wide,Int.emod_eq_of_lt nonneg (by omega)] at xr
    rw [localPeriod,Nat.min_eq_right wide,xr]

theorem coneSites_exact (q : Reading p) (site : Point) : site ∈ coneSites q ↔
    ∃ point : Point, within q.age q.site point ∧ (((residue p point.1).val : Int),point.2) = site := by
  constructor
  · intro found
    obtain ⟨point,inside,rfl⟩ := List.mem_map.mp found
    obtain ⟨xlo,xhi,ylo,yhi⟩ := (mem_bandSites _ _ _ _).mp inside
    have bound : localPeriod q ≤ 2*q.age := Nat.min_le_right ..
    refine ⟨(leftEdge q+point.1,point.2),?_,rfl⟩
    simp only [within,Reading.site,Prod.fst,Prod.snd,leftEdge,bottom] at *
    omega
  · rintro ⟨point,near,rfl⟩
    let x := point.1-leftEdge q
    have xlo : 0 ≤ x := by simp [x,leftEdge,Reading.site] at *; omega
    have xhi : x ≤ 2*(q.age : Int) := by simp [x,leftEdge,Reading.site] at *; omega
    have join : leftEdge q+x = point.1 := by dsimp [x]; omega
    let lane := residue (localPeriod q) x
    apply List.mem_map.mpr
    refine ⟨((lane.val : Int),point.2),(mem_bandSites _ _ _ _).mpr ?_,?_⟩
    · have below := lane.isLt
      simp only [bottom,Reading.site,within,Prod.fst,Prod.snd] at near ⊢
      exact ⟨by omega,by exact_mod_cast below,by omega,by omega⟩
    · unfold worldSite
      simp only [Prod.fst,Prod.snd]
      rw [left_residue q x xlo xhi,join]

theorem coneSites_nodup (q : Reading p) : (coneSites q).Nodup := by
  apply List.pairwise_map.mpr
  apply (bandSites_nodup (localPeriod q) (bottom q) (2*q.age+1)).imp_of_mem
  intro a b inA inB distinct same
  have row := congrArg Prod.snd same
  have sameLane := congrArg Prod.fst same
  have ⟨alo,ahi,_,_⟩ := (mem_bandSites _ _ _ _).mp inA
  have ⟨blo,bhi,_,_⟩ := (mem_bandSites _ _ _ _).mp inB
  have small : localPeriod q ≤ p := Nat.min_le_left ..
  let u := leftEdge q
  let m : Int := (p+1 : Nat)
  have residues : (u+a.1)%m = (u+b.1)%m := by
    simpa only [worldSite,Prod.fst,residue_value,u,m] using sameLane
  have adjust : a.1%m = b.1%m := by
    have h := congrArg (fun x : Int => (x-u)%m) residues
    simpa only [Int.emod_sub_emod,show u+a.1-u = a.1 by omega,show u+b.1-u = b.1 by omega] using h
  rw [Int.emod_eq_of_lt alo (by omega),Int.emod_eq_of_lt blo (by omega)] at adjust
  exact distinct (Prod.ext adjust row)

private def freeSites (pins : Pins) (q : Reading p) : List Point :=
  (coneSites q).filter fun point => (pinned pins point).isNone

private def pinsOn (points : List Point) (fixed : Std.TreeMap Point Bool) : Pins :=
  points.filterMap fun point => fixed[point]?.map (fun bit => (point,bit))

private theorem pinned_pinsOn (points : List Point) (fixed : Std.TreeMap Point Bool) (point : Point) :
    pinned (pinsOn points fixed) point = if point ∈ points then fixed[point]? else none := by
  induction points with
  | nil => rfl
  | cons head tail ih =>
    by_cases same : head = point
    · subst head
      cases hit : fixed[point]? <;> simp [pinsOn,List.filterMap_cons,hit,pinned] at ih ⊢
      exact ih
    · cases hit : fixed[head]? <;> simpa [pinsOn,List.filterMap_cons,pinned,same,Ne.symm same,hit] using ih

private theorem pinsOn_congr (points : List Point) (a b : Std.TreeMap Point Bool)
    (same : ∀ point ∈ points, a[point]? = b[point]?) : pinsOn points a = pinsOn points b := by
  induction points with
  | nil => rfl
  | cons first rest ih =>
    have later := ih (fun p used => same p (List.mem_cons_of_mem _ used))
    simp only [pinsOn,List.filterMap_cons] at later ⊢
    rw [same first List.mem_cons_self,later]

/-- The quotient addresses a reading can use beyond the fixed cells. -/
def freeSupport (requests : List (Reading p)) (q : Reading p) : List Point :=
  freeSites (collectPins requests) q

/-- The unknown representatives common to both sides of a proposed cut. -/
def interfaceSites (left right : List (Reading p)) : List Point :=
  let pins := collectPins (left++right)
  let a := Std.TreeSet.ofList (left.flatMap (freeSites pins))
  let b := Std.TreeSet.ofList (right.flatMap (freeSites pins))
  a.toList.filter b.contains

theorem interfaceSites_exact (left right : List (Reading p)) (point : Point) :
    point ∈ interfaceSites left right ↔
      (∃ q ∈ left, point ∈ coneSites q) ∧ (∃ q ∈ right, point ∈ coneSites q) ∧
      ¬ ∃ q ∈ left++right, q.age = 0 ∧ q.site = point := by
  have notPinned : (pinned (collectPins (left++right)) point).isNone = true ↔
      ¬ ∃ q ∈ left++right, q.age = 0 ∧ q.site = point := by
    rw [← pinned_exists]
    cases (pinned (collectPins (left++right)) point) <;> simp
  simp only [interfaceSites,List.mem_filter,Std.TreeSet.mem_toList,Std.TreeSet.mem_iff_contains,
    Std.TreeSet.contains_ofList,List.contains_iff_mem,List.mem_flatMap,freeSites,notPinned]
  constructor
  · rintro ⟨⟨a,ha,sa,free⟩,⟨b,hb,sb,_⟩⟩
    exact ⟨⟨a,ha,sa⟩,⟨b,hb,sb⟩,free⟩
  · rintro ⟨⟨a,ha,sa⟩,⟨b,hb,sb⟩,free⟩
    exact ⟨⟨a,ha,sa,free⟩,⟨b,hb,sb,free⟩⟩

theorem interfaceSites_nodup (left right : List (Reading p)) : (interfaceSites left right).Nodup := by
  unfold interfaceSites
  apply List.Pairwise.filter
  exact Std.TreeSet.distinct_toList.imp fun apart eq => apart (Std.compare_eq_iff_eq.mpr eq)

def fixedReading (p : Nat) (point : Point) (value : Bool) : Reading p :=
  ⟨point.2,residue p point.1,0,value⟩

theorem fixedReading_site (point : Point) (q : Reading p) (inside : point ∈ coneSites q) (value : Bool) :
    (fixedReading p point value).site = point := by
  obtain ⟨physical,_,rfl⟩ := (coneSites_exact q point).mp inside
  simp only [fixedReading,Reading.site,Prod.fst,Prod.snd,residue_repr]

/-- Once all interface addresses have been fixed, no unknown address
can connect a left request to a right request. -/
theorem interface_separates (left right pins : List (Reading p))
    (covers : ∀ point ∈ interfaceSites left right, ∃ q ∈ pins, q.age = 0 ∧ q.site = point)
    {a b : Reading p} (ha : a ∈ left) (hb : b ∈ right) (point : Point) :
    point ∈ freeSupport ((left++right)++pins) a →
      point ∉ freeSupport ((left++right)++pins) b := by
  intro first second
  obtain ⟨atA,none⟩ := List.mem_filter.mp first
  obtain ⟨atB,_⟩ := List.mem_filter.mp second
  have absent : ¬ ∃ q ∈ (left++right)++pins, q.age = 0 ∧ q.site = point := by
    intro existsPin
    have somePin := (pinned_exists _ _).mpr existsPin
    rw [Option.isSome_iff_ne_none] at somePin
    exact somePin (Option.isNone_iff_eq_none.mp none)
  have iface := (interfaceSites_exact left right point).mpr
    ⟨⟨a,ha,atA⟩,⟨b,hb,atB⟩,fun ⟨q,listed,data⟩ => absent ⟨q,List.mem_append_left _ listed,data⟩⟩
  obtain ⟨q,listed,data⟩ := covers point iface
  exact absent ⟨q,List.mem_append_right _ listed,data⟩

private def localRows (q : Reading p) (source : Signal p) : Signal (localPeriod q) :=
  fun y lane => source y (residue p (leftEdge q+lane.val))

private def targetLane (q : Reading p) : Fin (localPeriod q+1) := residue (localPeriod q) (q.age : Int)

private def readBand (rule : LocalPolynomialRule r) (q : Reading p) (source : Signal p) : Bool :=
  if q.age = 0 then source q.row q.lane
  else (runBand rule 1 q.age (crop (bottom q) (expandedHeight 1 q.age) (localRows q source)))[0][(targetLane q).val]

private theorem readBand_exact (rule : LocalPolynomialRule r) (q : Reading p) (source : Signal p) :
    readBand rule q source = evolve r q.age (place source) q.site := by
  unfold readBand bottom
  split
  · rename_i now
    rw [now,evolve]
    simp only [Reading.site,place,Prod.fst,Prod.snd,residue_repr]
  · let delta : Point := (-leftEdge q,0)
    let center : Point := ((q.age : Int),q.row)
    have agrees : agreeWithin q.age center (place (localRows q source)) (shift delta (place source)) := by
      intro point ⟨xlo,xhi,_,_⟩
      change source point.2 (residue p (leftEdge q+((residue (localPeriod q) point.1).val : Int))) =
        source (point.2-0) (residue p (point.1-(-leftEdge q)))
      rw [left_residue q point.1 (by dsimp [center] at xlo; omega) (by dsimp [center] at xhi; omega)]
      simp [Int.add_comm]
    have read := congrFun (replay_exact rule q.age (localRows q source)) center
    change replay rule q.age (localRows q source) q.row (targetLane q) = _ at read
    rw [runBand_exact]
    simp only [crop,Vector.getElem_ofFn,Int.natCast_zero,Int.add_zero]
    rw [read,evolve_local r q.age agrees,evolve_shift]
    apply congrArg (evolve r q.age (place source))
    simp [shift,sub,delta,center,leftEdge,Reading.site] <;> omega

private def clause (rule : LocalPolynomialRule r) (pins : Pins) (q : Reading p) : LocalClause Point where
  sites := freeSites pins q
  accepts seed := readBand rule q (rows p pins seed) == q.value
  localCongr a b agree := by
    change (readBand rule q (rows p pins a) == q.value) = (readBand rule q (rows p pins b) == q.value)
    rw [readBand_exact,readBand_exact]
    have same : agreeWithin q.age q.site (place (rows p pins a)) (place (rows p pins b)) := by
      intro point near
      let representative : Point := ((residue p point.1).val,point.2)
      have inCone : representative ∈ coneSites q := (coneSites_exact q _).mpr ⟨point,near,rfl⟩
      change readSite pins a representative = readSite pins b representative
      unfold readSite
      cases fixed : pinned pins representative with
      | some _ => rfl
      | none => exact agree representative (List.mem_filter.mpr ⟨inCone,by simp [fixed]⟩)
    rw [evolve_local r q.age same]

private theorem clause_congrPins (rule : LocalPolynomialRule r) (q : Reading p) (a b : Pins)
    (same : ∀ point ∈ coneSites q, pinned a point = pinned b point) : clause rule a q = clause rule b q := by
  have support : freeSites a q = freeSites b q := List.filter_congr fun point used =>
    congrArg Option.isNone (same point used)
  have verdict (seed : Config) : (readBand rule q (rows p a seed) == q.value) =
      (readBand rule q (rows p b seed) == q.value) := by
    rw [readBand_exact,readBand_exact]
    have localEq : agreeWithin q.age q.site (place (rows p a seed)) (place (rows p b seed)) := by
      intro point near
      let rep : Point := ((residue p point.1).val,point.2)
      have listed : rep ∈ coneSites q := (coneSites_exact q _).mpr ⟨point,near,rfl⟩
      change readSite a seed rep = readSite b seed rep
      rw [readSite,readSite,same rep listed]
    rw [evolve_local r q.age localEq]
  simp only [clause,LocalClause.mk.injEq]
  exact ⟨support,funext verdict⟩

private abbrev ReadingGuardKey (p : Nat) := ReadingKey p × Pins

private def Reading.guardKey (fixed : Std.TreeMap Point Bool) (q : Reading p) : ReadingGuardKey p :=
  (q.key,pinsOn (coneSites q) fixed)

private def readingGuard (rule : LocalPolynomialRule r) (key : ReadingGuardKey p) : LocalClause Point :=
  clause rule key.2 (Reading.ofKey key.1)

private theorem readingGuard_key (rule : LocalPolynomialRule r) (pins : Pins) (q : Reading p) :
    readingGuard rule (q.guardKey (pinIndex pins)) = clause rule pins q := by
  change clause rule (pinsOn (coneSites q) (pinIndex pins)) q = clause rule pins q
  apply clause_congrPins
  intro point listed
  rw [pinned_pinsOn,if_pos listed,pinIndex_exact]

private theorem Reading.guardKey_eq_iff (q : Reading p) (a b : Pins) :
    q.guardKey (pinIndex a) = q.guardKey (pinIndex b) ↔
      ∀ point ∈ coneSites q, pinned a point = pinned b point := by
  constructor
  · intro same point listed
    have reads := congrArg (fun key : ReadingGuardKey p => pinned key.2 point) same
    simpa only [guardKey,Prod.snd,pinned_pinsOn,if_pos listed,pinIndex_exact] using reads
  · intro same
    refine Prod.ext rfl (pinsOn_congr _ _ _ fun point listed => ?_)
    simpa only [pinIndex_exact] using same point listed

private abbrev ConeUsers (n : Nat) := Std.TreeMap Point (List (Fin n))

private def usersAt (users : ConeUsers n) (point : Point) : List (Fin n) :=
  users[point]?.getD []

private def addUser (i : Fin n) (users : ConeUsers n) (point : Point) : ConeUsers n :=
  users.insert point (i :: usersAt users point)

private theorem addUser_fold (i : Fin n) (points : List Point) (unique : points.Nodup)
    (users : ConeUsers n) (point : Point) :
    usersAt (points.foldl (addUser i) users) point =
      if point ∈ points then i :: usersAt users point else usersAt users point := by
  induction points generalizing users with
  | nil => simp
  | cons head rest ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp unique
    rw [List.foldl_cons,ih tail]
    have headLookup : usersAt (addUser i users head) point =
        if head = point then i :: usersAt users point else usersAt users point := by
      by_cases same : head = point <;>
        simp_all [addUser,usersAt,Std.TreeMap.getElem?_insert,Std.compare_eq_iff_eq]
    rw [headLookup]
    by_cases same : head = point
    · subst head
      simp [fresh]
    · simp [same,Ne.symm same]

private def collectUsers (requests : Vector (Reading p) n) (users : ConeUsers n) (i : Fin n) : ConeUsers n :=
  (coneSites (requests.get i)).foldl (addUser i) users

private theorem collectUsers_fold (requests : Vector (Reading p) n) (indices : List (Fin n)) (users : ConeUsers n)
    (point : Point) :
    usersAt (indices.foldr (fun i tab => collectUsers requests tab i) users) point =
      indices.filter (fun i => decide (point ∈ coneSites (requests.get i))) ++ usersAt users point := by
  induction indices with
  | nil => rfl
  | cons i rest ih =>
    rw [List.foldr_cons,collectUsers,addUser_fold _ _ (coneSites_nodup _),ih]
    by_cases present : point ∈ coneSites (requests.get i) <;> simp [present]

/-- The incidence table is shared by every pin snapshot of this catalog.
An index refers to an occurrence, so repeated readings keep distinct IDs. -/
structure PinGeometry (requests : Vector (Reading p) n) where
  private mk ::
  private users : ConeUsers n
  private exactAt : ∀ point, usersAt users point =
    (List.finRange n).filter (fun i => decide (point ∈ coneSites (requests.get i)))

def PinGeometry.prepare (requests : Vector (Reading p) n) : PinGeometry requests :=
  ⟨(List.finRange n).foldr (fun i tab => collectUsers requests tab i) ∅,by
    intro point
    rw [collectUsers_fold]
    simp [usersAt]⟩

def PinGeometry.affected {requests : Vector (Reading p) n} (geometry : PinGeometry requests)
    (point : Point) : List (Fin n) :=
  usersAt geometry.users point

private theorem mem_allIndices (i : Fin n) : i ∈ List.finRange n := by
  apply List.mem_iff_getElem?.mpr
  refine ⟨i.val,?_⟩
  rw [List.getElem?_eq_getElem (by simp),List.getElem_finRange]
  exact congrArg some (Fin.ext rfl)

theorem PinGeometry.affected_exact {requests : Vector (Reading p) n} (geometry : PinGeometry requests)
    (point : Point) (i : Fin n) : i ∈ geometry.affected point ↔ point ∈ coneSites (requests.get i) := by
  rw [affected,geometry.exactAt]
  simp [mem_allIndices]

theorem PinGeometry.affected_nodup {requests : Vector (Reading p) n} (geometry : PinGeometry requests)
    (point : Point) : (geometry.affected point).Nodup := by
  rw [affected,geometry.exactAt]
  apply List.Pairwise.filter
  apply List.pairwise_iff_getElem.mpr
  intro i j ilt jlt before eq
  have same : i = j := by simpa using congrArg Fin.val eq
  omega

private abbrev PinKeys (p n : Nat) := Std.TreeMap (Fin n) (ReadingGuardKey p)

private def rewriteKeys (requests : Vector (Reading p) n) (fixed : Std.TreeMap Point Bool)
    (ids : List (Fin n)) (keys : PinKeys p n) : PinKeys p n :=
  ids.foldl (fun tab i => tab.insert i ((requests.get i).guardKey fixed)) keys

private theorem rewriteKeys_lookup (requests : Vector (Reading p) n) (fixed : Std.TreeMap Point Bool)
    (ids : List (Fin n)) (keys : PinKeys p n) (i : Fin n) :
    (rewriteKeys requests fixed ids keys)[i]? =
      if i ∈ ids then some ((requests.get i).guardKey fixed) else keys[i]? := by
  induction ids generalizing keys with
  | nil => simp [rewriteKeys]
  | cons head rest ih =>
    unfold rewriteKeys
    rw [List.foldl_cons]
    change (rewriteKeys requests fixed rest (keys.insert head ((requests.get head).guardKey fixed)))[i]? = _
    rw [ih,Std.TreeMap.getElem?_insert]
    by_cases same : head = i
    · subst head
      by_cases inTail : i ∈ rest <;> simp [inTail]
    · simp [Std.compare_eq_iff_eq,same,Ne.symm same]

private def setPin (fixed : Std.TreeMap Point Bool) (point : Point) : Option Bool → Std.TreeMap Point Bool
  | some bit => fixed.insert point bit
  | none => fixed.erase point

private theorem setPin_lookup (fixed : Std.TreeMap Point Bool) (point other : Point) (value : Option Bool) :
    (setPin fixed point value)[other]? = if point = other then value else fixed[other]? := by
  cases value <;> simp [setPin,Std.TreeMap.getElem?_erase,Std.TreeMap.getElem?_insert,Std.compare_eq_iff_eq]

/-- A persistent key table with a fixed catalog and separately editable
time-zero values. Its keys agree with full recomputation at every index. -/
structure PinKeySnapshot (requests : Vector (Reading p) n) where
  private mk ::
  private geometry : PinGeometry requests
  private fixed : Std.TreeMap Point Bool
  private keys : PinKeys p n
  private exactAt : ∀ i, keys[i]? = some ((requests.get i).guardKey fixed)

def PinGeometry.snapshot {requests : Vector (Reading p) n} (geometry : PinGeometry requests)
    (pins : List (Point × Bool)) : PinKeySnapshot requests :=
  let fixed := pinIndex pins
  ⟨geometry,fixed,rewriteKeys requests fixed (List.finRange n) ∅,by
    intro i
    rw [rewriteKeys_lookup]
    simp [mem_allIndices]⟩

def PinKeySnapshot.readPin {requests : Vector (Reading p) n} (snapshot : PinKeySnapshot requests)
    (point : Point) : Option Bool :=
  snapshot.fixed[point]?

theorem PinGeometry.snapshot_readPin {requests : Vector (Reading p) n} (geometry : PinGeometry requests)
    (pins : List (Point × Bool)) (point : Point) :
    (geometry.snapshot pins).readPin point = (pins.find? fun entry => entry.1 == point).map Prod.snd :=
  pinIndex_exact pins point

private def PinKeySnapshot.key {requests : Vector (Reading p) n} (snapshot : PinKeySnapshot requests)
    (i : Fin n) : ReadingGuardKey p :=
  snapshot.keys[i]'(Std.TreeMap.mem_iff_isSome_getElem?.mpr (by rw [snapshot.exactAt]; rfl))

private theorem PinKeySnapshot.key_exact {requests : Vector (Reading p) n} (snapshot : PinKeySnapshot requests)
    (i : Fin n) : snapshot.key i = (requests.get i).guardKey snapshot.fixed := by
  have hit := snapshot.exactAt i
  rw [Std.TreeMap.getElem?_eq_some_getElem (h := Std.TreeMap.mem_iff_isSome_getElem?.mpr
    (by rw [snapshot.exactAt]; rfl))] at hit
  exact Option.some.inj hit

/-- The exact list of keys that change when the effective value is edited. -/
def PinKeySnapshot.changes {requests : Vector (Reading p) n} (snapshot : PinKeySnapshot requests)
    (point : Point) (value : Option Bool) : List (Fin n) :=
  if snapshot.readPin point = value then [] else snapshot.geometry.affected point

def PinKeySnapshot.setPin {requests : Vector (Reading p) n} (snapshot : PinKeySnapshot requests)
    (point : Point) (value : Option Bool) : PinKeySnapshot requests :=
  if snapshot.readPin point = value then snapshot else
    let changed := CVLab.PeriodicColumns.FrontierPreimage.setPin snapshot.fixed point value
    let ids := snapshot.geometry.affected point
    ⟨snapshot.geometry,changed,rewriteKeys requests changed ids snapshot.keys,by
      intro i
      rw [rewriteKeys_lookup]
      by_cases affected : i ∈ ids
      · simp [affected]
      · rw [if_neg affected,snapshot.exactAt]
        apply congrArg some
        unfold Reading.guardKey
        apply congrArg (Prod.mk (requests.get i).key)
        apply pinsOn_congr
        intro other inCone
        have away : point ≠ other := fun eq => affected
          ((snapshot.geometry.affected_exact point i).mpr (eq.symm ▸ inCone))
        simp [changed,setPin_lookup,away]⟩

theorem PinKeySnapshot.setPin_read {requests : Vector (Reading p) n} (snapshot : PinKeySnapshot requests)
    (point other : Point) (value : Option Bool) :
    (snapshot.setPin point value).readPin other =
      if point = other then value else snapshot.readPin other := by
  unfold setPin
  split
  · rename_i same
    by_cases eq : point = other <;> simp_all
  · exact setPin_lookup _ _ _ _

theorem PinKeySnapshot.changes_iff {requests : Vector (Reading p) n} (snapshot : PinKeySnapshot requests)
    (point : Point) (value : Option Bool) (i : Fin n) :
    i ∈ snapshot.changes point value ↔ snapshot.readPin point ≠ value ∧ point ∈ coneSites (requests.get i) := by
  unfold changes
  by_cases same : snapshot.readPin point = value
  · simp [same]
  · simp [same,snapshot.geometry.affected_exact]

private theorem PinKeySnapshot.key_setPin_iff {requests : Vector (Reading p) n} (snapshot : PinKeySnapshot requests)
    (point : Point) (value : Option Bool) (i : Fin n) :
    (snapshot.setPin point value).key i = snapshot.key i ↔ i ∉ snapshot.changes point value := by
  rw [(snapshot.setPin point value).key_exact,snapshot.key_exact,snapshot.changes_iff,not_and]
  constructor
  · intro same edited listed
    have atPoint := congrArg (fun key : ReadingGuardKey p => pinned key.2 point) same
    simp only [Reading.guardKey,Prod.snd,pinned_pinsOn,if_pos listed] at atPoint
    change (snapshot.setPin point value).readPin point = snapshot.readPin point at atPoint
    rw [snapshot.setPin_read,if_pos rfl] at atPoint
    exact edited atPoint.symm
  · intro h
    unfold Reading.guardKey
    apply congrArg (Prod.mk (requests.get i).key)
    apply pinsOn_congr
    intro other listed
    change (snapshot.setPin point value).readPin other = snapshot.readPin other
    rw [snapshot.setPin_read]
    split
    · rename_i eq
      subst other
      exact (Decidable.byContradiction fun edited => h edited listed).symm
    · rfl

/-- Query a single observation against an arbitrary shared seed. The catalog
and pins are finite, while the seed may be an infinite configuration. -/
def PinKeySnapshot.check {requests : Vector (Reading p) n} (snapshot : PinKeySnapshot requests)
    (rule : LocalPolynomialRule r) (i : Fin n) (seed : Config) : Bool :=
  (readingGuard rule (snapshot.key i)).accepts seed

theorem PinKeySnapshot.check_exact {requests : Vector (Reading p) n} (snapshot : PinKeySnapshot requests)
    (rule : LocalPolynomialRule r) (i : Fin n) (seed : Config) :
    snapshot.check rule i seed =
      (evolve r (requests.get i).age
        (place (p := p) (fun y lane => (snapshot.readPin (lane.val,y)).getD (seed (lane.val,y))))
        (requests.get i).site == (requests.get i).value) := by
  rw [check,snapshot.key_exact]
  let q := requests.get i
  let pins := pinsOn (coneSites q) snapshot.fixed
  change (readBand rule q (rows p pins seed) == q.value) = _
  rw [readBand_exact]
  apply congrArg (fun bit => bit == q.value)
  apply evolve_local
  intro point near
  let rep : Point := ((residue p point.1).val,point.2)
  have listed : rep ∈ coneSites q := (coneSites_exact q _).mpr ⟨point,near,rfl⟩
  change readSite pins seed rep = (snapshot.readPin rep).getD (seed rep)
  rw [readSite,show pinned pins rep = snapshot.readPin rep by
    simp [pins,pinned_pinsOn,listed,readPin]]
  cases snapshot.readPin rep <;> rfl

/-- Unrelated observations give exactly the old verdict for every shared seed. -/
theorem PinKeySnapshot.check_setPin_of_unaffected {requests : Vector (Reading p) n}
    (snapshot : PinKeySnapshot requests) (point : Point) (value : Option Bool) (i : Fin n)
    (absent : i ∉ snapshot.changes point value) (rule : LocalPolynomialRule r) (seed : Config) :
    (snapshot.setPin point value).check rule i seed = snapshot.check rule i seed := by
  unfold check
  rw [(snapshot.key_setPin_iff point value i).mpr absent]

private def pinMemoKey (rule : LocalPolynomialRule r) (label : ReadingGuardKey p) (seed : Config) :
    ReadingGuardKey p × Nat :=
  (label,(encodeSites (readingGuard rule label).sites seed).val)

/-- Saved answers are tied to a rule and a period. Different pin snapshots
and catalogs can reuse a record when the full local label and input agree. -/
structure PinCheckCache (p : Nat) (rule : LocalPolynomialRule r) where
  private mk ::
  private rows : Std.TreeMap (ReadingGuardKey p × Nat) Bool
  private exactAt : ∀ (label : ReadingGuardKey p) seed answer, rows[pinMemoKey rule label seed]? = some answer →
    (readingGuard rule label).accepts seed = answer

def PinCheckCache.empty (p : Nat) (rule : LocalPolynomialRule r) : PinCheckCache p rule :=
  ⟨∅,by simp⟩

def PinCheckCache.entries (memo : PinCheckCache p rule) : Nat :=
  memo.rows.size

private def PinCheckCache.save (memo : PinCheckCache p rule) (label : ReadingGuardKey p) (seed : Config)
    (address : ReadingGuardKey p × Nat) (keyExact : address = pinMemoKey rule label seed)
    (answer : Bool) (exactAnswer : (readingGuard rule label).accepts seed = answer) : PinCheckCache p rule :=
  ⟨memo.rows.insert address answer,by
    intro other row value found
    rw [Std.TreeMap.getElem?_insert,keyExact] at found
    split at found
    · rename_i eq
      have ⟨sameLabel,sameBits⟩ := Prod.mk.inj (Std.compare_eq_iff_eq.mp eq)
      subst other
      let guard := readingGuard rule label
      have bits : encodeSites guard.sites seed = encodeSites guard.sites row := Fin.ext sameBits
      have sameVerdict : guard.accepts row = guard.accepts seed :=
        guard.localCongr _ _ fun point listed => by
          rw [← decodeSites_encode_at guard.sites seed listed,bits,decodeSites_encode_at guard.sites row listed]
      exact sameVerdict.trans (exactAnswer.trans (Option.some.inj found))
    · exact memo.exactAt other row value found⟩

private def PinCheckCache.queryKey (memo : PinCheckCache p rule) (label : ReadingGuardKey p) (seed : Config) :
    Bool × Bool × PinCheckCache p rule :=
  let address := pinMemoKey rule label seed
  match memo.rows[address]? with
  | some answer => (answer,true,memo)
  | none =>
    let answer := (readingGuard rule label).accepts seed
    (answer,false,memo.save label seed address rfl answer rfl)

/-- Check one catalog observation. The middle component records a cache hit.
The old cache can also be used with any earlier or later snapshot. -/
@[nospecialize] def PinCheckCache.query (memo : PinCheckCache p rule) {requests : Vector (Reading p) n}
    (snapshot : PinKeySnapshot requests) (i : Fin n) (seed : Config) :
    Bool × Bool × PinCheckCache p rule :=
  memo.queryKey (snapshot.key i) seed

theorem PinCheckCache.query_exact (memo : PinCheckCache p rule) {requests : Vector (Reading p) n}
    (snapshot : PinKeySnapshot requests) (i : Fin n) (seed : Config) :
    (memo.query snapshot i seed).1 = snapshot.check rule i seed := by
  unfold query queryKey PinKeySnapshot.check
  dsimp only
  split
  · rename_i answer found
    exact (memo.exactAt _ _ _ found).symm
  · rfl

theorem PinCheckCache.query_entries (memo : PinCheckCache p rule) {requests : Vector (Reading p) n}
    (snapshot : PinKeySnapshot requests) (i : Fin n) (seed : Config) :
    let result := memo.query snapshot i seed
    result.2.2.entries = memo.entries + (if result.2.1 then 0 else 1) := by
  unfold query queryKey
  dsimp only
  split
  · simp
  · rename_i absent
    simp [entries,save,Std.TreeMap.size_insert,Std.TreeMap.contains_eq_isSome_getElem?,absent]

theorem PinCheckCache.query_unaffected_hit (memo : PinCheckCache p rule) {requests : Vector (Reading p) n}
    (snapshot : PinKeySnapshot requests) (i : Fin n) (seed : Config) (point : Point) (value : Option Bool)
    (absent : i ∉ snapshot.changes point value) :
    ((memo.query snapshot i seed).2.2.query (snapshot.setPin point value) i seed).2.1 = true := by
  have same := (snapshot.key_setPin_iff point value i).mpr absent
  simp only [query]
  rw [same]
  unfold queryKey
  dsimp only
  cases found : memo.rows[pinMemoKey rule (snapshot.key i) seed]? with
  | some answer => simp [found]
  | none => simp [found,save,Std.TreeMap.getElem?_insert_self]

/-- All fixed observations must be respected by each side of a split. -/
def pinsOnly (requests : List (Reading p)) : List (Reading p) :=
  requests.filter fun q => q.age == 0

private theorem can_read_pins (r : Rule) (requests : List (Reading p)) (seed : Config)
    (period : Periodic p seed) (fits : Fits r (pinsOnly requests) seed) :
    place (rows p (collectPins requests) seed) = seed := by
  apply place_rows_of_pins period
  intro q inWord now
  have accepted := fits q (List.mem_filter.mpr ⟨inWord,by simp [now]⟩)
  simpa only [now,evolve] using accepted

/-- Disjoint free supports permit independent witnesses under the same
fixed readings, including fixed cells originally supplied by the other side. -/
theorem separated_seed (rule : LocalPolynomialRule r) (left right extra : List (Reading p))
    (fixed : ∀ q ∈ extra, q.age = 0)
    (apart : ∀ a ∈ left, ∀ b ∈ right, ∀ point,
      point ∈ freeSupport ((left++right)++extra) a → point ∉ freeSupport ((left++right)++extra) b)
    (a b : Config) (periodA : Periodic p a) (periodB : Periodic p b)
    (fitA : Fits r left a) (fitB : Fits r right b)
    (pinsA : Fits r (pinsOnly ((left++right)++extra)) a) (pinsB : Fits r (pinsOnly ((left++right)++extra)) b) :
    ∃ seed : Config, Periodic p seed ∧ Fits r ((left++right)++extra) seed := by
  let all := (left++right)++extra
  let pins := collectPins all
  let leftSites := Std.TreeSet.ofList (left.flatMap (freeSites pins))
  let combine : Config := fun point => if leftSites.contains point then a point else b point
  have localA (q : Reading p) (listed : q ∈ left) : ∀ point ∈ (clause rule pins q).sites, combine point = a point := by
    intro point here
    have onLeft : leftSites.contains point = true := by
      rw [Std.TreeSet.contains_ofList,List.contains_iff_mem]
      exact List.mem_flatMap.mpr ⟨q,listed,here⟩
    simp [combine,onLeft]
  have localB (q : Reading p) (listed : q ∈ right) : ∀ point ∈ (clause rule pins q).sites, combine point = b point := by
    intro point here
    have notLeft : leftSites.contains point = false := by
      apply Bool.eq_false_iff.mpr
      rw [Std.TreeSet.contains_ofList]
      intro present
      obtain ⟨other,onLeft,shares⟩ := List.mem_flatMap.mp (List.contains_iff_mem.mp present)
      exact apart other onLeft q listed point shares here
    simp [combine,notLeft]
  have fits (q : Reading p) (seed : Config) : (clause rule pins q).accepts seed = true ↔
      evolve r q.age (place (rows p pins seed)) q.site = q.value := by simp [clause,readBand_exact]
  refine ⟨place (rows p pins combine),place_periodic _,?_⟩
  intro q requested
  rcases List.mem_append.mp requested with readings | extraPin
  · rcases List.mem_append.mp readings with inA | inB
    · apply (fits q combine).mp
      rw [(clause rule pins q).localCongr _ _ (localA q inA),fits,can_read_pins r all a periodA pinsA]
      exact fitA q inA
    · apply (fits q combine).mp
      rw [(clause rule pins q).localCongr _ _ (localB q inB),fits,can_read_pins r all b periodB pinsB]
      exact fitB q inB
  · have now := fixed q extraPin
    have canonical : residue p (q.lane.val : Int) = q.lane := residue_repr _ _
    have pinnedAt : (pinned pins q.site).isSome = true :=
      (pinned_exists _ _).mpr ⟨q,requested,now,rfl⟩
    rw [now,evolve]
    change readSite pins combine ((residue p (q.lane.val : Int)).val,q.row) = q.value
    rw [canonical]
    change readSite pins combine q.site = _
    unfold readSite
    cases found : pinned pins q.site with
    | none => simp [found] at pinnedAt
    | some value =>
      have seen := pinsA q (List.mem_filter.mpr ⟨requested,by simp [now]⟩)
      have agrees := pinned_agrees (seed := a) (requests := all) (fun prior listed age => by
        have hit := pinsA prior (List.mem_filter.mpr ⟨listed,by simp [age]⟩)
        simpa only [age,evolve] using hit) found
      rw [now,evolve] at seen
      exact agrees.symm.trans seen

private def ordered (requests : List (Reading p)) : List (Reading p) :=
  ColumnSweep.orderBy Reading.row requests

private theorem clauses_fit (rule : LocalPolynomialRule r) (requests : List (Reading p)) (pins : Pins)
    (seed : Config) : (∀ c ∈ (ordered requests).map (clause rule pins), c.accepts seed = true) ↔
      Fits r requests (place (rows p pins seed)) := by
  simp only [List.mem_map,forall_exists_index,and_imp,forall_apply_eq_imp_iff₂,Fits]
  constructor <;> intro all q listed
  · have h := all q ((ColumnSweep.orderBy_perm Reading.row requests).mem_iff.mpr listed)
    simpa only [clause,beq_iff_eq,readBand_exact] using h
  · have h := all q ((ColumnSweep.orderBy_perm Reading.row requests).mem_iff.mp listed)
    simpa only [clause,beq_iff_eq,readBand_exact] using h

/-- A closed witness with total point queries and a fixed horizontal period. -/
structure Program (p : Nat) where
  private mk ::
  private pins : Pins
  private witness : FrontierWitness.Witness

def Program.decode (program : Program p) : Config :=
  place (rows p program.pins (FrontierWitness.read program.witness))

theorem Program.periodic (program : Program p) : Periodic p program.decode := place_periodic _

def Program.readWindow (program : Program p) (points : List Point) : List Bool :=
  points.map program.decode

/-- Query the future on demand by evolving only its finite quotient band. -/
def Program.readAfter (program : Program p) (rule : LocalPolynomialRule r) (age : Nat) (point : Point) : Bool :=
  readBand rule ⟨point.2,residue p point.1,age,false⟩ (rows p program.pins (FrontierWitness.read program.witness))

theorem Program.readAfter_exact (program : Program p) (rule : LocalPolynomialRule r) (age : Nat) (point : Point) :
    program.readAfter rule age point = evolve r age program.decode point := by
  let source := rows p program.pins (FrontierWitness.read program.witness)
  change readBand rule ⟨point.2,residue p point.1,age,false⟩ source = evolve r age (place source) point
  rw [readBand_exact,← replay_exact rule]
  simp only [Reading.site,place,Prod.fst,Prod.snd,residue_repr]

/-- Row-ordered solver with local band evaluation. -/
def compile (rule : LocalPolynomialRule r) (requests : List (Reading p)) : Option (Program p) :=
  let pins := collectPins requests
  (FrontierWitness.solve ((ordered requests).map (clause rule pins))).map (Program.mk pins)

theorem compile_sound (rule : LocalPolynomialRule r) (requests : List (Reading p))
    {program : Program p} (found : compile rule requests = some program) : Fits r requests program.decode := by
  let pins := collectPins requests
  cases result : FrontierWitness.solve ((ordered requests).map (clause rule pins)) with
  | none => simp [compile,← show pins = collectPins requests from rfl,result] at found
  | some witness =>
    have same : Program.mk pins witness = program := by
      simpa [compile,← show pins = collectPins requests from rfl,result] using found
    subst program
    exact (clauses_fit rule requests pins _).mp (FrontierWitness.solve_sound _ result)

theorem compile_exact (rule : LocalPolynomialRule r) (requests : List (Reading p)) :
    (compile rule requests).isSome = true ↔ ∃ seed : Config, Periodic p seed ∧ Fits r requests seed := by
  constructor
  · intro admitted
    cases found : compile rule requests with
    | none => simp [found] at admitted
    | some program => exact ⟨_,program.periodic,compile_sound rule requests found⟩
  · rintro ⟨seed,period,fits⟩
    simp only [compile,Option.isSome_map',FrontierWitness.solve_exact]
    exact ⟨seed,(clauses_fit rule requests _ seed).mpr ((place_rows_of_fits period fits).symm ▸ fits)⟩

private def route (pins : Pins) (active fresh : List Point) (point : Point) : PackedBitRouting.Source :=
  match pinned pins point with
  | some value => .fixed value
  | none => if fresh.contains point then .added (fresh.idxOf point) else .held (active.idxOf point)

private theorem route_read (pins : Pins) (active fresh : List Point) (point : Point) (held : Nat)
    (bits : SiteBits fresh) : (route pins active fresh point).read held bits.val =
      readSite pins (FrontierWitness.projectedInput active fresh held bits) point := by
  unfold route readSite
  split
  · rfl
  · simp only [FrontierWitness.projectedInput,decodeSites]
    split <;> simp [PackedBitRouting.Source.read, *]

private def wordBand (p height : Nat) (word : Nat) : Band p height :=
  Vector.ofFn fun row =>
    Vector.ofFn fun lane => word.testBit ((p+1)*row.val+lane.val)

private def readPacked (rule : LocalPolynomialRule r) (q : Reading p) (word : Nat) : Bool :=
  (runBand rule 1 q.age (wordBand (localPeriod q) (expandedHeight 1 q.age) word))[0][(targetLane q).val]

private def inputWidth (q : Reading p) : Nat := area (localPeriod q) (expandedHeight 1 q.age)

private def inputSite (q : Reading p) (i : Nat) : Point :=
  worldSite q (bandSite (localPeriod q) (bottom q) i)

private theorem readPacked_exact (rule : LocalPolynomialRule r) (q : Reading p) (pins : Pins)
    (active fresh : List Point) (held : Nat) (bits : SiteBits fresh) (future : q.age ≠ 0) :
    let layout (i : Fin (inputWidth q)) := route pins active fresh (inputSite q i.val)
    let plan := PackedBitRouting.plan layout
    readPacked rule q (plan.extend (plan.base held) bits.val).val =
      readBand rule q (rows p pins (FrontierWitness.projectedInput active fresh held bits)) := by
  let layout (i : Fin (inputWidth q)) := route pins active fresh (inputSite q i.val)
  let plan := PackedBitRouting.plan layout
  change readPacked rule q (plan.extend (plan.base held) bits.val).val = _
  unfold readPacked readBand
  rw [if_neg future]
  have same : wordBand (localPeriod q) (expandedHeight 1 q.age) (plan.extend (plan.base held) bits.val).val =
      crop (bottom q) (expandedHeight 1 q.age) (localRows q (rows p pins (FrontierWitness.projectedInput active fresh held bits))) := by
    apply Vector.ext
    intro row rh
    apply Vector.ext
    intro lane lh
    have below : (localPeriod q+1)*row+lane < inputWidth q := by
      have room := Nat.mul_le_mul_left (localPeriod q+1) (Nat.succ_le_of_lt rh)
      rw [Nat.mul_succ] at room
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left lh _) room
    let i : Fin (inputWidth q) := ⟨(localPeriod q+1)*row+lane,below⟩
    simp only [crop,wordBand,Vector.getElem_ofFn]
    change ((PackedBitRouting.plan layout).extend ((PackedBitRouting.plan layout).base held) bits.val).val.testBit i.val = _
    rw [PackedBitRouting.plan_bit _ held bits.val i,route_read]
    change readSite _ _ (worldSite q (bandSite (localPeriod q) (bottom q)
      ((localPeriod q+1)*row+(⟨lane,lh⟩ : Fin (localPeriod q+1)).val))) = _
    rw [bandSite_index]
    rfl
  rw [same]

private def prepareKeyed (rule : LocalPolynomialRule r) (pins : Pins) (q : Reading p) (active : List Point) :
    FrontierWitness.KeyedStage Unit (FrontierWitness.freshSites active (clause rule pins q)) :=
  let fresh := FrontierWitness.freshSites active (clause rule pins q)
  if q.age = 0 then
    let plan := PackedBitRouting.plan fun _ : Fin 1 => route pins active fresh q.site
    ⟨1,plan.base,fun base bits _ => ((plan.extend base bits.val).val.testBit 0 == q.value,())⟩
  else
    let plan := PackedBitRouting.plan fun i : Fin (inputWidth q) =>
      route pins active fresh (inputSite q i.val)
    ⟨inputWidth q,plan.base,fun base bits _ =>
      (readPacked rule q (plan.extend base bits.val).val == q.value,())⟩

private def keyed (rule : LocalPolynomialRule r) (pins : Pins) (q : Reading p) :
    FrontierWitness.KeyedClause Unit where
  clause := clause rule pins q
  prepare := prepareKeyed rule pins q
  exact active held bits cache := by
    let test (stage : FrontierWitness.KeyedStage Unit _) := (stage.check (stage.base held) bits cache).1
    change test (prepareKeyed rule pins q active) = _
    unfold prepareKeyed
    dsimp only
    by_cases now : q.age = 0
    · rw [if_pos now]
      change (Nat.testBit _ (0 : Fin 1).val == q.value) = (readBand rule q (rows p pins _) == q.value)
      rw [PackedBitRouting.plan_bit _ held bits.val (0 : Fin 1),route_read]
      simp only [readBand,now,if_true,Reading.site,rows]
    · rw [if_neg now]
      dsimp only [test]
      rw [readPacked_exact _ _ _ _ _ _ _ now]
      rfl

/-- A local cone is assembled from its frontiers before allocating a
candidate witness. Every accepted assignment uses the same physical rule. -/
def compilePacked (rule : LocalPolynomialRule r) (requests : List (Reading p)) :
    Option (Program p) × FrontierWitness.SearchWork :=
  let pins := collectPins requests
  let result := FrontierWitness.solveKeyed () ((ordered requests).map (keyed rule pins))
  (result.witness.map (Program.mk pins),result.work)

theorem compilePacked_eq (rule : LocalPolynomialRule r) (requests : List (Reading p)) :
    (compilePacked rule requests).1 = compile rule requests := by
  unfold compilePacked compile
  dsimp only
  rw [FrontierWitness.solveKeyed_exact,List.map_map]
  rfl

theorem compilePacked_exact (rule : LocalPolynomialRule r) (requests : List (Reading p)) :
    (compilePacked rule requests).1.isSome = true ↔ ∃ seed : Config, Periodic p seed ∧ Fits r requests seed := by
  rw [compilePacked_eq,compile_exact]

/-- Use a single table of fixed cells for the entire problem. Only shared
unknown addresses link requests, so equal pins need no search connection. -/
def compileComponents (rule : LocalPolynomialRule r) (requests : List (Reading p)) :
    Option (Program p) × FrontierWitness.SearchWork :=
  let pins := collectPins requests
  let (witness,work) := SupportComponents.solve (keyed rule pins) ordered requests
  (witness.map (Program.mk pins),work)

private theorem component_accepts (rule : LocalPolynomialRule r) (requests : List (Reading p))
    (pins : Pins) (seed : Config) : SupportComponents.Accepts (keyed rule pins) requests seed ↔
    Fits r requests (place (rows p pins seed)) := by
  have perm := ColumnSweep.orderBy_perm Reading.row requests
  rw [← clauses_fit rule requests pins]
  constructor
  · intro all c listed
    obtain ⟨q,inOrder,rfl⟩ := List.mem_map.mp listed
    exact all q (perm.mem_iff.mp inOrder)
  · intro all q listed
    exact all _ (List.mem_map_of_mem (perm.mem_iff.mpr listed))

theorem compileComponents_sound (rule : LocalPolynomialRule r) (requests : List (Reading p))
    {program : Program p} (found : (compileComponents rule requests).1 = some program) : Fits r requests program.decode := by
  let pins := collectPins requests
  change ((SupportComponents.solve (keyed rule pins) ordered requests).1.map (Program.mk pins)) = some program at found
  cases result : (SupportComponents.solve (keyed rule pins) ordered requests).1 with
  | none => simp [result] at found
  | some witness =>
    have same : Program.mk pins witness = program := by simpa [result] using found
    subst program
    exact (component_accepts rule requests pins _).mp
      (SupportComponents.solve_sound _ _ (ColumnSweep.orderBy_perm Reading.row) _ result)

theorem compileComponents_exact (rule : LocalPolynomialRule r) (requests : List (Reading p)) :
    (compileComponents rule requests).1.isSome = true ↔ ∃ seed : Config, Periodic p seed ∧ Fits r requests seed := by
  constructor
  · intro admitted
    cases found : (compileComponents rule requests).1 with
    | none => simp [found] at admitted
    | some program => exact ⟨_,program.periodic,compileComponents_sound rule requests found⟩
  · rintro ⟨seed,period,fits⟩
    change ((SupportComponents.solve (keyed rule (collectPins requests)) ordered requests).1.map _).isSome = true
    rw [Option.isSome_map',SupportComponents.solve_exact _ ordered (ColumnSweep.orderBy_perm Reading.row)]
    exact ⟨seed,(component_accepts rule requests _ seed).mpr ((place_rows_of_fits period fits).symm ▸ fits)⟩

theorem compileComponents_same_admission (rule : LocalPolynomialRule r) (requests : List (Reading p)) :
    (compileComponents rule requests).1.isSome = (compilePacked rule requests).1.isSome :=
  Bool.eq_iff_iff.mpr ((compileComponents_exact rule requests).trans (compilePacked_exact rule requests).symm)

/-- Counts for each group, with the globally collected fixed cells. -/
def componentProfiles (rule : LocalPolynomialRule r) (requests : List (Reading p)) : List (List (Nat × Nat)) :=
  let pins := collectPins requests
  let make := keyed rule pins
  (SupportComponents.partition (SupportComponents.sites make) requests).map fun group =>
    FrontierWitness.profile ((ordered group.items).map (clause rule pins))

def profile (rule : LocalPolynomialRule r) (requests : List (Reading p)) : List (Nat × Nat) :=
  FrontierWitness.profile ((ordered requests).map (clause rule (collectPins requests)))

private theorem clause_row_bounds (rule : LocalPolynomialRule r) (pins : Pins) (q : Reading p) (site : Point)
    (found : site ∈ (clause rule pins q).sites) :
    q.row-(q.age : Int) ≤ site.2 ∧ site.2 ≤ q.row+(q.age : Int) := by
  obtain ⟨point,near,rfl⟩ := (coneSites_exact q _).mp (List.mem_filter.mp found).1
  exact near.2.2

private theorem profile_of_cover (rule : LocalPolynomialRule r) (requests : List (Reading p)) (t width : Nat)
    (ages : ∀ q ∈ requests, q.age ≤ t)
    (cover : ∀ y : Int, ∃ bag : List Point, bag.length ≤ width ∧ ∀ point,
      (∃ a ∈ requests, point ∈ coneSites a) → y-(t : Int) ≤ point.2 → point.2 ≤ y+(t : Int) → point ∈ bag) :
    ∀ sizes ∈ profile rule requests, sizes.1+sizes.2 ≤ width := by
  let pins := collectPins requests
  let schedule := ordered requests
  change ∀ sizes ∈ FrontierWitness.profile (schedule.map (clause rule pins)), _
  have original {q : Reading p} (listed : q ∈ schedule) :=
    (ColumnSweep.orderBy_perm Reading.row requests).mem_iff.mp listed
  have sorted : schedule.Pairwise (fun a b => a.row ≤ b.row) := ColumnSweep.orderBy_sorted Reading.row requests
  apply FrontierWitness.profile_bounded
  · intro q _
    exact (coneSites_nodup q).filter _
  · intro before q after split
    have inOrder := split ▸ sorted
    have listed : q ∈ schedule := by rw [split]; exact List.mem_append_right _ List.mem_cons_self
    have ageQ := ages q (original listed)
    obtain ⟨bag,size,contains⟩ := cover q.row
    refine ⟨bag,size,?_⟩
    intro point present
    rcases present with direct | ⟨early,late⟩
    · have ⟨ylo,yhi⟩ := clause_row_bounds rule pins q point direct
      exact contains point ⟨q,original listed,(List.mem_filter.mp direct).1⟩ (by omega) (by omega)
    · obtain ⟨left,foundLeft,insideLeft⟩ := early
      obtain ⟨right,foundRight,insideRight⟩ := late
      obtain ⟨a,prior,rfl⟩ := List.mem_map.mp foundLeft
      obtain ⟨b,later,rfl⟩ := List.mem_map.mp foundRight
      have originalA : a ∈ requests := original (by rw [split]; exact List.mem_append_left _ prior)
      have ageA := ages a originalA
      have ageB := ages b (original (by rw [split]; exact List.mem_append_right _ later))
      have aBelow := inOrder.rel_of_mem_append prior List.mem_cons_self
      have bAbove : q.row ≤ b.row := by
        rcases List.mem_cons.mp later with rfl | afterQ
        · exact Int.le_refl _
        · exact (List.pairwise_cons.mp (List.pairwise_append.mp inOrder).2.1).1 b afterQ
      have ⟨_,hi⟩ := clause_row_bounds rule pins a point insideLeft
      have ⟨lo,_⟩ := clause_row_bounds rule pins b point insideRight
      exact contains point ⟨a,originalA,(List.mem_filter.mp insideLeft).1⟩ (by omega) (by omega)

/-- For a row-ordered list, every carried or newly introduced address
at a request belongs to a band of `2*t+1` rows around it. -/
theorem profile_width (rule : LocalPolynomialRule r) (requests : List (Reading p)) (t : Nat)
    (ages : ∀ q ∈ requests, q.age ≤ t) :
    ∀ sizes ∈ profile rule requests, sizes.1+sizes.2 ≤ (p+1)*(2*t+1) := by
  apply profile_of_cover rule requests t _ ages
  intro y
  refine ⟨bandSites p (y-(t : Int)) (2*t+1),by simp [bandSites_length,area],?_⟩
  rintro point ⟨q,_,read⟩ lo hi
  obtain ⟨physical,_,rfl⟩ := (coneSites_exact q point).mp read
  have lane := (residue p physical.1).isLt
  apply (mem_bandSites _ _ _ _).mpr
  simp only [Prod.fst,Prod.snd] at lo hi ⊢
  exact ⟨by omega,by exact_mod_cast lane,lo,by omega⟩

/-- In a single receiver column, the row sweep is bounded by the clipped
square, regardless of its height, the coordinate spread, or the period. -/
theorem profile_column_width (rule : LocalPolynomialRule r) (requests : List (Reading p)) (t : Nat)
    (lane : Fin (p+1)) (ages : ∀ q ∈ requests, q.age ≤ t) (aligned : ∀ q ∈ requests, q.lane = lane) :
    ∀ sizes ∈ profile rule requests, sizes.1+sizes.2 ≤ min (p+1) (2*t+1)*(2*t+1) := by
  apply profile_of_cover rule requests t _ ages
  intro y
  let receiver : Reading p := ⟨y,lane,t,false⟩
  refine ⟨coneSites receiver,by simp [receiver,coneSites_length],?_⟩
  rintro point ⟨q,listed,used⟩ lo hi
  obtain ⟨physical,near,rfl⟩ := (coneSites_exact q point).mp used
  have age := ages q listed
  apply (coneSites_exact receiver _).mpr
  refine ⟨physical,?_,rfl⟩
  simp only [Reading.site,aligned q listed,receiver,within,Prod.fst,Prod.snd] at near ⊢
  exact ⟨by omega,by omega,lo,hi⟩

private theorem candidate_bound_of_width (rule : LocalPolynomialRule r) (requests : List (Reading p)) (width : Nat)
    (bounded : ∀ sizes ∈ profile rule requests, sizes.1+sizes.2 ≤ width) :
    FrontierWitness.candidateBound (profile rule requests) ≤ requests.length * 2^width := by
  have len : (profile rule requests).length = requests.length := by
    simp [profile,FrontierWitness.profile_length,ordered,ColumnSweep.orderBy]
  rw [← len]
  exact FrontierWitness.candidateBound_le _ _ bounded

theorem candidate_bound (rule : LocalPolynomialRule r) (requests : List (Reading p)) (t : Nat)
    (ages : ∀ q ∈ requests, q.age ≤ t) :
    FrontierWitness.candidateBound (profile rule requests) ≤ requests.length * 2^((p+1)*(2*t+1)) :=
  candidate_bound_of_width rule requests _ (profile_width rule requests t ages)

theorem candidate_column_bound (rule : LocalPolynomialRule r) (requests : List (Reading p)) (t : Nat)
    (lane : Fin (p+1)) (ages : ∀ q ∈ requests, q.age ≤ t) (aligned : ∀ q ∈ requests, q.lane = lane) :
    FrontierWitness.candidateBound (profile rule requests) ≤ requests.length * 2^(min (p+1) (2*t+1)*(2*t+1)) :=
  candidate_bound_of_width rule requests _ (profile_column_width rule requests t lane ages aligned)

/-- A nested cut grammar for periodic reading requests. Each leaf retains
its original absolute row and quotient column. -/
inductive ReadingTree (p : Nat) where
  | leaf (query : Reading p)
  | join (left right : ReadingTree p)

def ReadingTree.requests : ReadingTree p → List (Reading p)
  | .leaf q => [q]
  | .join left right => left.requests++right.requests

private def ReadingTree.guardKeysInto (fixed : Std.TreeMap Point Bool) (tail : List (ReadingGuardKey p)) :
    ReadingTree p → List (ReadingGuardKey p)
  | .leaf q => q.guardKey fixed :: tail
  | .join left right => left.guardKeysInto fixed (right.guardKeysInto fixed tail)

private theorem ReadingTree.guardKeysInto_exact (tree : ReadingTree p) (fixed : Std.TreeMap Point Bool)
    (tail : List (ReadingGuardKey p)) : tree.guardKeysInto fixed tail = tree.requests.map (Reading.guardKey fixed) ++ tail := by
  induction tree generalizing tail with
  | leaf _ => rfl
  | join left right ihLeft ihRight =>
    simp only [guardKeysInto,ihLeft,ihRight,requests,List.map_append,List.append_assoc]

private def ReadingTree.localTree (rule : LocalPolynomialRule r) (pins : Pins) :
    ReadingTree p → SeparatorTree Point
  | .leaf q => .leaf (clause rule pins q)
  | .join left right => .join (left.localTree rule pins) (right.localTree rule pins)

def ReadingTree.clauses (tree : ReadingTree p) (rule : LocalPolynomialRule r) : SeparatorTree Point :=
  tree.localTree rule (collectPins tree.requests)

private theorem ReadingTree.localClauses_keys (tree : ReadingTree p) (rule : LocalPolynomialRule r) (pins : Pins) :
    (tree.localTree rule pins).localClauses =
      (tree.requests.map (Reading.guardKey (pinIndex pins))).map (readingGuard rule) := by
  induction tree with
  | leaf q =>
    change [clause rule pins q] = [readingGuard rule (q.guardKey (pinIndex pins))]
    rw [readingGuard_key]
  | join left right ihLeft ihRight =>
    simp only [localTree,SeparatorTree.localClauses_join,requests,List.map_append,ihLeft,ihRight]

private theorem ReadingTree.localTree_exact (rule : LocalPolynomialRule r) (pins : Pins) (tree : ReadingTree p)
    (seed : Config) : (tree.localTree rule pins).accepts seed = true ↔ Fits r tree.requests (place (rows p pins seed)) := by
  induction tree with
  | leaf q => simp [localTree,requests,SeparatorTree.accepts,clause,readBand_exact,Fits]
  | join left right ihLeft ihRight =>
    simp only [localTree,requests,SeparatorTree.accepts,Bool.and_eq_true,ihLeft,ihRight]
    constructor
    · rintro ⟨a,b⟩ q found
      exact (List.mem_append.mp found).elim (a q) (b q)
    · intro fit
      exact ⟨fun q found => fit q (List.mem_append_left _ found),fun q found => fit q (List.mem_append_right _ found)⟩

private theorem ReadingTree.scope_exact (rule : LocalPolynomialRule r) (pins : Pins) (tree : ReadingTree p)
    (point : Point) : point ∈ (tree.localTree rule pins).scope ↔ ∃ q ∈ tree.requests, point ∈ freeSites pins q := by
  induction tree with
  | leaf q => simp [localTree,requests,SeparatorTree.scope,clause]
  | join left right ihLeft ihRight =>
    simp only [localTree,requests,SeparatorTree.mem_join_scope,ihLeft,ihRight,List.mem_append]
    constructor
    · rintro (⟨q,listed,used⟩ | ⟨q,listed,used⟩)
      · exact ⟨q,.inl listed,used⟩
      · exact ⟨q,.inr listed,used⟩
    · rintro ⟨q,listed|listed,used⟩
      · exact .inl ⟨q,listed,used⟩
      · exact .inr ⟨q,listed,used⟩

private def exposedSites (raw : SeparatorTree Point) (expose : List Point) : List Point :=
  (Std.TreeSet.ofList (SeparatorTree.restrict expose raw.scope)).toList

private def PinKeySnapshot.support {requests : Vector (Reading p) n} (snapshot : PinKeySnapshot requests)
    (i : Fin n) : List Point :=
  (coneSites (requests.get i)).filter fun point => (snapshot.readPin point).isNone

private theorem PinKeySnapshot.support_guard {requests : Vector (Reading p) n} (snapshot : PinKeySnapshot requests)
    (rule : LocalPolynomialRule r) (i : Fin n) :
    snapshot.support i = (readingGuard rule (snapshot.key i)).sites := by
  rw [snapshot.key_exact]
  change _ = (coneSites (requests.get i)).filter fun point =>
    (pinned (pinsOn (coneSites (requests.get i)) snapshot.fixed) point).isNone
  exact List.filter_congr fun point listed => by
    rw [pinned_pinsOn,if_pos listed]
    rfl

private theorem PinKeySnapshot.support_setFixed {requests : Vector (Reading p) n} (snapshot : PinKeySnapshot requests)
    (point : Point) (value : Bool) (present : (snapshot.readPin point).isSome = true) (i : Fin n) :
    snapshot.support i = (snapshot.setPin point (some value)).support i := by
  apply List.filter_congr
  intro other _
  rw [snapshot.setPin_read]
  split
  · rename_i eq
    subst other
    cases old : snapshot.readPin point <;> simp [old] at present ⊢
  · rfl

private def catalogTree (guard : Fin (n+1) → LocalClause Point) : SeparatorTree Point :=
  ((List.finRange n).map (guard ∘ Fin.succ)).foldl
    (fun tree q => tree.join (.leaf q)) (.leaf (guard 0))

private theorem catalogTree_clauses (guard : Fin (n+1) → LocalClause Point) :
    (catalogTree guard).localClauses = (List.finRange (n+1)).map guard := by
  have append (rest : List (LocalClause Point)) (base : SeparatorTree Point) :
      (rest.foldl (fun tree q => tree.join (.leaf q)) base).localClauses = base.localClauses ++ rest := by
    induction rest generalizing base with
    | nil => simp
    | cons q rest ih =>
      rw [List.foldl_cons,ih,SeparatorTree.localClauses_join,List.append_assoc]
      rfl
  rw [catalogTree,append,List.finRange_succ,List.map_cons,List.map_map]
  rfl

private theorem catalogTree_scope_filter {a b : Fin (n+1) → LocalClause Point} (keep : Point → Bool)
    (same : ∀ i, (a i).sites.filter keep = (b i).sites) :
    (catalogTree a).scope.filter keep = (catalogTree b).scope := by
  have merge (ids : List (Fin n)) (left right : SeparatorTree Point)
      (start : left.scope.filter keep = right.scope) :
      ((ids.map (a ∘ Fin.succ)).foldl (fun tree q => tree.join (.leaf q)) left).scope.filter keep =
      ((ids.map (b ∘ Fin.succ)).foldl (fun tree q => tree.join (.leaf q)) right).scope := by
    induction ids generalizing left right with
    | nil => exact start
    | cons i rest ih =>
      simp only [List.map_cons,List.foldl_cons]
      apply ih
      simp only [SeparatorTree.scope,regionUnion_filter,Function.comp_def,start,same]
  exact merge _ _ _ (same 0)

private theorem catalogTree_scope {a b : Fin (n+1) → LocalClause Point}
    (same : ∀ i, (a i).sites = (b i).sites) : (catalogTree a).scope = (catalogTree b).scope := by
  have all (xs : List Point) : xs.filter (fun _ => true) = xs := List.filter_eq_self.mpr (by simp)
  simpa only [all] using catalogTree_scope_filter (fun _ => true) (a := a) (b := b) (by simpa only [all] using same)

private def PinKeySnapshot.tree {requests : Vector (Reading p) (n+1)} (snapshot : PinKeySnapshot requests)
    (rule : LocalPolynomialRule r) : SeparatorTree Point :=
  catalogTree (fun i => readingGuard rule (snapshot.key i))

private theorem PinKeySnapshot.scope_setFixed {requests : Vector (Reading p) (n+1)}
    (snapshot : PinKeySnapshot requests) (rule : LocalPolynomialRule r)
    (point : Point) (value : Bool) (present : (snapshot.readPin point).isSome = true) :
    (snapshot.tree rule).scope = ((snapshot.setPin point (some value)).tree rule).scope := by
  apply catalogTree_scope
  intro i
  exact (snapshot.support_guard rule i).symm.trans
    ((snapshot.support_setFixed point value present i).trans
      ((snapshot.setPin point (some value)).support_guard rule i))

private def PinKeySnapshot.decode {requests : Vector (Reading p) n} (snapshot : PinKeySnapshot requests)
    (seed : Config) : Config :=
  place (p := p) (fun y lane => (snapshot.readPin (lane.val,y)).getD (seed (lane.val,y)))

private theorem PinKeySnapshot.accepts_tree {requests : Vector (Reading p) (n+1)} (snapshot : PinKeySnapshot requests)
    (rule : LocalPolynomialRule r) (seed : Config) :
    (snapshot.tree rule).accepts seed = true ↔
      ∀ i, evolve r (requests.get i).age (snapshot.decode seed) (requests.get i).site = (requests.get i).value := by
  rw [SeparatorTree.accepts_localClauses,tree,catalogTree_clauses]
  constructor
  · intro accepted i
    have good : snapshot.check rule i seed = true := accepted _ (List.mem_map.mpr ⟨i,mem_allIndices i,rfl⟩)
    rw [snapshot.check_exact] at good
    exact beq_iff_eq.mp good
  · intro accepted q listed
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp listed
    change snapshot.check rule i seed = true
    rw [snapshot.check_exact]
    exact beq_iff_eq.mpr (accepted i)

/-- A compiled prefix schedule for a fixed set of pinned representatives.
Observations have persistent indices and the initial pins are separate inputs. -/
structure PinPrefix (requests : Vector (Reading p) (n+1)) (rule : LocalPolynomialRule r)
    (expose : List Point) where
  private mk ::
  snapshot : PinKeySnapshot requests
  boundary : List Point
  private schedule : List Point
  private layout : SeparatorTree.GuardLayout schedule (List.finRange (n+1)) snapshot.support
  private boundary_eq : boundary = exposedSites (snapshot.tree rule) expose
  private schedule_eq : schedule = (snapshot.tree rule).freeWrites boundary

@[inline] private def PinPrefix.prepareSnapshot {requests : Vector (Reading p) (n+1)}
    (snapshot : PinKeySnapshot requests) (rule : LocalPolynomialRule r) (expose : List Point) :
    PinPrefix requests rule expose :=
  let tree := snapshot.tree rule
  let boundary := exposedSites tree expose
  let schedule := tree.freeWrites boundary
  ⟨snapshot,boundary,schedule,SeparatorTree.GuardLayout.prepare schedule (List.finRange _) snapshot.support,rfl,rfl⟩

def PinPrefix.prepare (requests : Vector (Reading p) (n+1)) (rule : LocalPolynomialRule r)
    (pins : List (Point × Bool)) (expose : List Point) : PinPrefix requests rule expose :=
  prepareSnapshot ((PinGeometry.prepare requests).snapshot pins) rule expose

def PinPrefix.choices (plan : PinPrefix requests rule expose) : Nat :=
  plan.schedule.length

/-- Changing the value of an existing pin preserves every read support,
the external interface and the whole compiled prefix layout. -/
def PinPrefix.setFixed (plan : PinPrefix requests rule expose) (point : Point) (value : Bool) :
    Option (PinPrefix requests rule expose) :=
  if present : (plan.snapshot.readPin point).isSome = true then
    let next := plan.snapshot.setPin point (some value)
    have scope := plan.snapshot.scope_setFixed rule point value present
    some ⟨next,plan.boundary,plan.schedule,
      plan.layout.retarget (plan.snapshot.support_setFixed point value present),by
        simp only [plan.boundary_eq,exposedSites,← scope,next],by
        simp only [plan.schedule_eq,SeparatorTree.freeWrites,← scope,next]⟩
  else none

theorem PinPrefix.setFixed_exact (plan : PinPrefix requests rule expose) (point : Point) (value : Bool) :
    (plan.setFixed point value).isSome = (plan.snapshot.readPin point).isSome := by
  unfold setFixed
  split
  · rename_i present
    exact present.symm
  · rename_i absent
    exact (Bool.eq_false_iff.mpr absent).symm

theorem PinPrefix.setFixed_layout (plan : PinPrefix requests rule expose) (point : Point) (value : Bool)
    {updated : PinPrefix requests rule expose} (found : plan.setFixed point value = some updated) :
    updated.snapshot = plan.snapshot.setPin point (some value) ∧
      updated.boundary = plan.boundary ∧ updated.choices = plan.choices := by
  unfold setFixed at found
  split at found
  · cases Option.some.inj found
    exact ⟨rfl,rfl,rfl⟩
  · contradiction

def PinPrefix.reference (plan : PinPrefix requests rule expose) (pin : Config) :
    Option Config × SeparatorTree.PrefixWork :=
  let result := (SeparatorTree.PrefixPlan.withBoundary (plan.snapshot.tree rule) plan.boundary).search
    (pasteRegion plan.boundary pin (fun _ => false))
  (result.1.map plan.snapshot.decode,result.2)

@[nospecialize] def PinPrefix.query {rule : LocalPolynomialRule r}
    (plan : PinPrefix (p := p) requests rule expose) (memo : PinCheckCache p rule) (pin : Config) :
    Option Config × PinCheckCache p rule × SeparatorTree.PrefixWork :=
  let (answer,next,work) := plan.layout.query (fun i row memo => memo.query plan.snapshot i row)
    (pasteRegion plan.boundary pin (fun _ => false)) memo
  (answer.map plan.snapshot.decode,next,work)

theorem PinPrefix.query_reference {rule : LocalPolynomialRule r}
    (plan : PinPrefix (p := p) requests rule expose) (memo : PinCheckCache p rule) (pin : Config) :
    (plan.query memo pin).1 = (plan.reference pin).1 ∧
      (plan.query memo pin).2.2.trace = (plan.reference pin).2.trace := by
  obtain ⟨answer,work⟩ := plan.layout.query_exact (fun i row memo => memo.query plan.snapshot i row)
    (plan.snapshot.tree rule) (fun i => readingGuard rule (plan.snapshot.key i)) (catalogTree_clauses _)
    (plan.snapshot.support_guard rule) (fun i row memo => memo.query_exact plan.snapshot i row)
    (pasteRegion plan.boundary pin (fun _ => false)) memo
  unfold query reference SeparatorTree.PrefixPlan.withBoundary
  rw [← plan.schedule_eq]
  exact ⟨congrArg (Option.map plan.snapshot.decode) answer,work⟩

theorem PinPrefix.query_entries {rule : LocalPolynomialRule r}
    (plan : PinPrefix (p := p) requests rule expose) (memo : PinCheckCache p rule) (pin : Config) :
    let result := plan.query memo pin
    result.2.1.entries + result.2.2.cacheHits = memo.entries + result.2.2.guardChecks :=
  plan.layout.query_entries _ PinCheckCache.entries (fun i row memo => memo.query_entries plan.snapshot i row) _ _

private theorem PinKeySnapshot.decode_scope {requests : Vector (Reading p) (n+1)}
    (snapshot : PinKeySnapshot requests) (rule : LocalPolynomialRule r) (seed : Config) {point : Point}
    (used : point ∈ (snapshot.tree rule).scope) : snapshot.decode seed point = seed point := by
  obtain ⟨q,listed,reads⟩ := (SeparatorTree.mem_scope_localClauses _ _).mp used
  rw [tree,catalogTree_clauses] at listed
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp listed
  rw [← snapshot.support_guard rule i] at reads
  obtain ⟨inCone,free⟩ := List.mem_filter.mp reads
  obtain ⟨_,_,representative⟩ := (coneSites_exact (requests.get i) point).mp inCone
  have normalized : (((residue p point.1).val : Int),point.2) = point := by
    rw [← representative]
    simp only [Prod.fst,Prod.snd,residue_repr]
  change (snapshot.readPin (((residue p point.1).val : Int),point.2)).getD
    (seed (((residue p point.1).val : Int),point.2)) = _
  rw [normalized,Option.isNone_iff_eq_none.mp free]
  rfl

private theorem PinPrefix.boundary_scope {rule : LocalPolynomialRule r}
    (plan : PinPrefix (p := p) requests rule expose) {point : Point} (listed : point ∈ plan.boundary) :
    point ∈ (plan.snapshot.tree rule).scope := by
  rw [plan.boundary_eq] at listed
  simp only [exposedSites,Std.TreeSet.mem_toList,Std.TreeSet.mem_iff_contains,Std.TreeSet.contains_ofList,
    List.contains_iff_mem,SeparatorTree.mem_restrict] at listed
  exact listed.2

/-- The same periodic configuration respects every fixed representative,
the requested boundary values and all readings at once. -/
def PinPrefix.Satisfies {rule : LocalPolynomialRule r} (plan : PinPrefix (p := p) requests rule expose)
    (pin grid : Config) : Prop :=
  Periodic p grid ∧
    (∀ (row : Int) (lane : Fin (p+1)) (value : Bool), plan.snapshot.readPin (lane.val,row) = some value →
      grid (lane.val,row) = value) ∧
    (∀ i, evolve r (requests.get i).age grid (requests.get i).site = (requests.get i).value) ∧
    ∀ point ∈ plan.boundary, grid point = pin point

theorem PinPrefix.query_sound {rule : LocalPolynomialRule r}
    (plan : PinPrefix (p := p) requests rule expose) (memo : PinCheckCache p rule) (pin grid : Config)
    (found : (plan.query memo pin).1 = some grid) : plan.Satisfies pin grid := by
  rw [(plan.query_reference memo pin).1] at found
  obtain ⟨seed,accepted,decoded⟩ := Option.map_eq_some'.mp found
  obtain ⟨good,kept⟩ := SeparatorTree.PrefixPlan.withBoundary_sound _ _ _ _ accepted
  rw [← decoded]
  refine ⟨place_periodic _,?_,(plan.snapshot.accepts_tree rule seed).mp good,?_⟩
  · intro row lane value fixed
    simp [PinKeySnapshot.decode,place,residue_repr,fixed]
  · intro point listed
    exact (plan.snapshot.decode_scope rule seed (plan.boundary_scope listed)).trans (kept point listed)

theorem PinPrefix.query_exists {rule : LocalPolynomialRule r}
    (plan : PinPrefix (p := p) requests rule expose) (memo : PinCheckCache p rule) (pin : Config) :
    (plan.query memo pin).1.isSome = true ↔ ∃ grid, plan.Satisfies pin grid := by
  constructor
  · intro existsGrid
    obtain ⟨grid,hit⟩ := Option.isSome_iff_exists.mp existsGrid
    exact ⟨grid,plan.query_sound memo pin grid hit⟩
  · rintro ⟨grid,period,respects,observes,outer⟩
    have same : plan.snapshot.decode grid = grid := by
      refine Eq.trans (congrArg place ?_) (place_sample grid period)
      funext row lane
      change (plan.snapshot.readPin (lane.val,row)).getD (grid (lane.val,row)) = grid (lane.val,row)
      cases fixed : plan.snapshot.readPin (lane.val,row) with
      | none => rfl
      | some value => exact (respects row lane value fixed).symm
    rw [(plan.query_reference memo pin).1]
    change (Option.map _ ((SeparatorTree.PrefixPlan.withBoundary _ _).search _).1).isSome = true
    rw [Option.isSome_map',SeparatorTree.PrefixPlan.withBoundary_exact]
    exact ⟨grid,(plan.snapshot.accepts_tree rule grid).mpr (same.symm ▸ observes),outer⟩

private def fullCatalog (requests : Vector (Reading p) (n+1)) : SeparatorTree Point :=
  catalogTree (fun i => ⟨coneSites (requests.get i),fun _ => true,fun _ _ _ => rfl⟩)

private theorem fullCatalog_nodup (requests : Vector (Reading p) (n+1)) : (fullCatalog requests).scope.Nodup := by
  let guard (i : Fin (n+1)) : LocalClause Point := ⟨coneSites (requests.get i),fun _ => true,fun _ _ _ => rfl⟩
  have fold (base : SeparatorTree Point) (guards : List (LocalClause Point)) (prior : base.scope.Nodup)
      (distinct : ∀ q ∈ guards, q.sites.Nodup) :
      (guards.foldl (fun tree q => tree.join (.leaf q)) base).scope.Nodup := by
    induction guards generalizing base with
    | nil => exact prior
    | cons q rest ih =>
      apply ih
      · exact @regionUnion_distinct Point instBEqOfDecidableEq _ _ _ prior (distinct q List.mem_cons_self)
      · exact fun g found => distinct g (List.mem_cons_of_mem q found)
  change (((List.finRange n).map (guard ∘ Fin.succ)).foldl (fun (t : SeparatorTree Point) q => t.join (.leaf q))
    (SeparatorTree.leaf (guard 0))).scope.Nodup
  apply fold
  · exact coneSites_nodup _
  · intro q listed
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp listed
    exact coneSites_nodup _

private def PinKeySnapshot.fullGuard {requests : Vector (Reading p) n} (snapshot : PinKeySnapshot requests)
    (rule : LocalPolynomialRule r) (i : Fin n) : LocalClause Point :=
  ⟨coneSites (requests.get i),snapshot.check rule i,by
    intro a b same
    apply (readingGuard rule (snapshot.key i)).localCongr
    intro point used
    rw [← snapshot.support_guard rule i] at used
    exact same point (List.mem_filter.mp used).1⟩

private theorem PinKeySnapshot.full_accepts {requests : Vector (Reading p) (n+1)}
    (snapshot : PinKeySnapshot requests) (rule : LocalPolynomialRule r) (seed : Config) :
    (catalogTree (snapshot.fullGuard rule)).accepts seed = (snapshot.tree rule).accepts seed := by
  apply Bool.eq_iff_iff.mpr
  rw [SeparatorTree.accepts_localClauses,SeparatorTree.accepts_localClauses,tree,
    catalogTree_clauses,catalogTree_clauses]
  simp only [List.forall_mem_map,fullGuard,check]

private theorem PinKeySnapshot.scope_filter {requests : Vector (Reading p) (n+1)}
    (snapshot : PinKeySnapshot requests) (rule : LocalPolynomialRule r) :
    (fullCatalog requests).scope.filter (fun point => (snapshot.readPin point).isNone) =
      (snapshot.tree rule).scope :=
  catalogTree_scope_filter _ (snapshot.support_guard rule)

private theorem mem_exposedSites (tree : SeparatorTree Point) (expose : List Point) (point : Point) :
    point ∈ exposedSites tree expose ↔ point ∈ expose ∧ point ∈ tree.scope := by
  simp only [exposedSites,Std.TreeSet.mem_toList,Std.TreeSet.mem_iff_contains,Std.TreeSet.contains_ofList,
    List.contains_iff_mem,SeparatorTree.mem_restrict]

private structure PinMaskFrame (requests : Vector (Reading p) (n+1)) (rule : LocalPolynomialRule r)
    (expose : List Point) where
  snapshot : PinKeySnapshot requests
  outer : List Point
  candidates : List Point
  outer_eq : outer = exposedSites (fullCatalog requests) expose
  candidates_eq : candidates = (fullCatalog requests).freeWrites outer

private def PinMaskFrame.prepare (requests : Vector (Reading p) (n+1)) (rule : LocalPolynomialRule r)
    (pins : List (Point × Bool)) (expose : List Point) : PinMaskFrame requests rule expose :=
  let snapshot := (PinGeometry.prepare requests).snapshot pins
  let tree := fullCatalog requests
  let outer := exposedSites tree expose
  let candidates := tree.freeWrites outer
  ⟨snapshot,outer,candidates,rfl,rfl⟩

private def PinMaskFrame.setPin (plan : PinMaskFrame requests rule expose) (point : Point)
    (value : Option Bool) : PinMaskFrame requests rule expose :=
  {plan with snapshot := plan.snapshot.setPin point value}

private def PinMaskFrame.enabled (plan : PinMaskFrame requests rule expose) (point : Point) : Bool :=
  (plan.snapshot.readPin point).isNone

private def PinMaskFrame.choices (plan : PinMaskFrame requests rule expose) : Nat :=
  (plan.candidates.filter plan.enabled).length

private theorem PinMaskFrame.mem_currentBoundary (plan : PinMaskFrame requests rule expose) (point : Point) :
    point ∈ exposedSites (plan.snapshot.tree rule) expose ↔ point ∈ plan.outer ∧ plan.enabled point = true := by
  rw [plan.outer_eq,mem_exposedSites,mem_exposedSites,← plan.snapshot.scope_filter rule,List.mem_filter]
  exact and_assoc.symm

private theorem PinMaskFrame.schedule_eq (plan : PinMaskFrame requests rule expose) :
    plan.candidates.filter plan.enabled =
      (plan.snapshot.tree rule).freeWrites (exposedSites (plan.snapshot.tree rule) expose) := by
  rw [plan.candidates_eq]
  exact SeparatorTree.freeWrites_filter _ _ _ _ plan.enabled (plan.snapshot.scope_filter rule)
    plan.mem_currentBoundary

private theorem PinMaskFrame.candidates_distinct (plan : PinMaskFrame requests rule expose) :
    plan.candidates.Nodup := by
  rw [plan.candidates_eq,SeparatorTree.freeWrites]
  exact (fullCatalog_nodup requests).filter _

private def PinMaskFrame.seed (plan : PinMaskFrame requests rule expose) (pin : Config) : Config :=
  pasteRegion plan.outer (fun point => if plan.enabled point then pin point else false) (fun _ => false)

private theorem PinMaskFrame.seed_eq (plan : PinMaskFrame requests rule expose) (pin : Config) :
    plan.seed pin = pasteRegion (exposedSites (plan.snapshot.tree rule) expose) pin (fun _ => false) := by
  funext point
  unfold seed
  by_cases outer : point ∈ plan.outer
  · rw [pasteRegion_left _ _ _ _ outer]
    by_cases enabled : plan.enabled point = true
    · rw [if_pos enabled,pasteRegion_left _ _ _ _ ((plan.mem_currentBoundary point).mpr ⟨outer,enabled⟩)]
    · have absent : point ∉ exposedSites (plan.snapshot.tree rule) expose :=
        fun found => enabled ((plan.mem_currentBoundary point).mp found).2
      simp only [pasteRegion,if_neg enabled,if_neg absent]
  · have absent : point ∉ exposedSites (plan.snapshot.tree rule) expose :=
      fun found => outer ((plan.mem_currentBoundary point).mp found).1
    simp only [pasteRegion,if_neg outer,if_neg absent]

private def PinMaskFrame.reference (frame : PinMaskFrame requests rule expose) (pin : Config) :
    Option Config × SeparatorTree.PrefixWork :=
  let tree := frame.snapshot.tree rule
  let boundary := exposedSites tree expose
  let result := (SeparatorTree.PrefixPlan.withBoundary tree boundary).search (pasteRegion boundary pin (fun _ => false))
  (result.1.map frame.snapshot.decode,result.2)

/-- The full cone layout is independent of the current pin mask.
Newly pinned writes can be skipped without redistributing the guards. -/
structure EditablePinPrefix (requests : Vector (Reading p) (n+1)) (rule : LocalPolynomialRule r)
    (expose : List Point) where
  private mk ::
  private frame : PinMaskFrame requests rule expose
  private layout : SeparatorTree.GuardLayout frame.candidates (List.finRange (n+1)) (fun i => coneSites (requests.get i))

def EditablePinPrefix.prepare (requests : Vector (Reading p) (n+1)) (rule : LocalPolynomialRule r)
    (pins : List (Point × Bool)) (expose : List Point) : EditablePinPrefix requests rule expose :=
  let frame := PinMaskFrame.prepare requests rule pins expose
  ⟨frame,SeparatorTree.GuardLayout.prepare frame.candidates (List.finRange _) (fun i => coneSites (requests.get i))⟩

def EditablePinPrefix.snapshot (plan : EditablePinPrefix requests rule expose) : PinKeySnapshot requests :=
  plan.frame.snapshot

def EditablePinPrefix.setPin (plan : EditablePinPrefix requests rule expose) (point : Point)
    (value : Option Bool) : EditablePinPrefix requests rule expose :=
  ⟨plan.frame.setPin point value,plan.layout⟩

def EditablePinPrefix.choices (plan : EditablePinPrefix requests rule expose) : Nat :=
  plan.frame.choices

def EditablePinPrefix.reference (plan : EditablePinPrefix requests rule expose) (pin : Config) : Option Config :=
  (plan.frame.reference pin).1

@[nospecialize] def EditablePinPrefix.query {rule : LocalPolynomialRule r}
    (plan : EditablePinPrefix (p := p) requests rule expose) (memo : PinCheckCache p rule) (pin : Config) :
    Option Config × PinCheckCache p rule × SeparatorTree.PrefixWork :=
  let (answer,next,work) := plan.layout.queryMasked plan.frame.enabled
    (fun i row state => state.query plan.snapshot i row) (plan.frame.seed pin) memo
  (answer.map plan.snapshot.decode,next,work)

theorem EditablePinPrefix.query_reference {rule : LocalPolynomialRule r}
    (plan : EditablePinPrefix (p := p) requests rule expose) (memo : PinCheckCache p rule) (pin : Config) :
    (plan.query memo pin).1 = plan.reference pin := by
  have first := plan.layout.queryMasked_first plan.frame.enabled (fun i row state => state.query plan.snapshot i row)
    (catalogTree (plan.snapshot.fullGuard rule)) (plan.snapshot.fullGuard rule) (catalogTree_clauses _)
    (fun _ => rfl) (fun i row state => state.query_exact plan.snapshot i row) (plan.frame.seed pin) memo
  unfold query
  dsimp only
  rw [first,SeparatorTree.firstSolution_congr _ _ (plan.snapshot.full_accepts rule),plan.frame.schedule_eq,plan.frame.seed_eq]
  exact congrArg (Option.map plan.snapshot.decode)
    ((SeparatorTree.PrefixPlan.withBoundary (plan.snapshot.tree rule) (exposedSites (plan.snapshot.tree rule) expose)).search_first _).symm

theorem EditablePinPrefix.query_entries {rule : LocalPolynomialRule r}
    (plan : EditablePinPrefix (p := p) requests rule expose) (memo : PinCheckCache p rule) (pin : Config) :
    let result := plan.query memo pin
    result.2.1.entries + result.2.2.cacheHits = memo.entries + result.2.2.guardChecks :=
  plan.layout.queryMasked_entries _ _ PinCheckCache.entries
    (fun i row state => state.query_entries plan.snapshot i row) _ _

def EditablePinPrefix.Satisfies {rule : LocalPolynomialRule r}
    (plan : EditablePinPrefix (p := p) requests rule expose) (pin grid : Config) : Prop :=
  (PinPrefix.prepareSnapshot plan.snapshot rule expose).Satisfies pin grid

theorem EditablePinPrefix.query_exists {rule : LocalPolynomialRule r}
    (plan : EditablePinPrefix (p := p) requests rule expose) (memo : PinCheckCache p rule) (pin : Config) :
    (plan.query memo pin).1.isSome = true ↔ ∃ grid, plan.Satisfies pin grid := by
  rw [plan.query_reference memo pin]
  change ((PinPrefix.prepareSnapshot plan.snapshot rule expose).reference pin).1.isSome = true ↔ _
  rw [← ((PinPrefix.prepareSnapshot plan.snapshot rule expose).query_reference memo pin).1]
  exact (PinPrefix.prepareSnapshot plan.snapshot rule expose).query_exists memo pin

private theorem PinKeySnapshot.support_sameMask {requests : Vector (Reading p) n}
    (snapshot : PinKeySnapshot requests) (point : Point) (value : Option Bool)
    (same : (snapshot.readPin point).isSome = value.isSome) (i : Fin n) :
    snapshot.support i = (snapshot.setPin point value).support i := by
  apply List.filter_congr
  intro other _
  rw [snapshot.setPin_read]
  split
  · rename_i eq
    subst other
    cases prior : snapshot.readPin point <;> cases value <;> simp_all
  · rfl

private theorem PinKeySnapshot.support_unaffected {requests : Vector (Reading p) n}
    (snapshot : PinKeySnapshot requests) (rule : LocalPolynomialRule r) (point : Point)
    (value : Option Bool) (i : Fin n) (absent : i ∉ snapshot.changes point value) :
    snapshot.support i = (snapshot.setPin point value).support i := by
  rw [snapshot.support_guard rule i,(snapshot.setPin point value).support_guard rule i,
    (snapshot.key_setPin_iff point value i).mpr absent]

/-- Maintain earliest check times in the original sparse write coordinates.
Only observations that use the edited representative need reconsideration. -/
structure AdaptivePinPrefix (requests : Vector (Reading p) (n+1)) (rule : LocalPolynomialRule r)
    (expose : List Point) where
  private mk ::
  private base : PinMaskFrame requests rule expose
  private positions : SeparatorTree.WriteRanks base.candidates
  private guards : SeparatorTree.RankedGuards (fun i => positions.ready (base.snapshot.support i))
  private active : SeparatorTree.ActiveWrites positions base.enabled

def AdaptivePinPrefix.prepare (requests : Vector (Reading p) (n+1)) (rule : LocalPolynomialRule r)
    (pins : List (Point × Bool)) (expose : List Point) : AdaptivePinPrefix requests rule expose :=
  let base := PinMaskFrame.prepare requests rule pins expose
  let positions := SeparatorTree.WriteRanks.prepare base.candidates
  ⟨base,positions,SeparatorTree.RankedGuards.prepare (fun i => positions.ready (base.snapshot.support i)),
    SeparatorTree.ActiveWrites.prepare positions base.enabled base.candidates_distinct⟩

def AdaptivePinPrefix.choices (plan : AdaptivePinPrefix requests rule expose) : Nat :=
  plan.active.size

/-- The affected occurrences are found directly by address. Changing an
already fixed bit changes local signatures but cannot change their ranks. -/
def AdaptivePinPrefix.rankUpdates {requests : Vector (Reading p) (n+1)}
    (plan : AdaptivePinPrefix requests rule expose) (point : Point)
    (value : Option Bool) : List (Fin (n+1)) :=
  if (plan.base.snapshot.readPin point).isSome = value.isSome then [] else
    plan.base.snapshot.changes point value

def AdaptivePinPrefix.setPin (plan : AdaptivePinPrefix requests rule expose) (point : Point)
    (value : Option Bool) : AdaptivePinPrefix requests rule expose :=
  let next := plan.base.setPin point value
  ⟨next,plan.positions,plan.guards.reindex (plan.rankUpdates point value) (by
    intro i absent
    apply congrArg plan.positions.ready
    change plan.base.snapshot.support i = (plan.base.snapshot.setPin point value).support i
    unfold rankUpdates at absent
    split at absent
    · rename_i same
      exact plan.base.snapshot.support_sameMask point value same i
    · exact plan.base.snapshot.support_unaffected rule point value i absent),
    plan.active.set next.enabled point plan.base.candidates_distinct (by
      intro other away
      change ((plan.base.snapshot.setPin point value).readPin other).isNone = (plan.base.snapshot.readPin other).isNone
      rw [plan.base.snapshot.setPin_read,if_neg (Ne.symm away)])⟩

def AdaptivePinPrefix.reference (plan : AdaptivePinPrefix requests rule expose) (pin : Config) :
    Option Config × SeparatorTree.PrefixWork :=
  plan.base.reference pin

@[nospecialize] def AdaptivePinPrefix.query {rule : LocalPolynomialRule r}
    (plan : AdaptivePinPrefix (p := p) requests rule expose) (memo : PinCheckCache p rule) (pin : Config) :
    Option Config × PinCheckCache p rule × SeparatorTree.PrefixWork :=
  let (answer,next,work) := plan.guards.queryLive plan.active
    (fun i row memo => memo.query plan.base.snapshot i row) (plan.base.seed pin) memo
  (answer.map plan.base.snapshot.decode,next,work)

theorem AdaptivePinPrefix.query_reference {rule : LocalPolynomialRule r} {requests : Vector (Reading p) (n+1)}
    (plan : AdaptivePinPrefix (p := p) requests rule expose) (memo : PinCheckCache p rule) (pin : Config) :
    (plan.query memo pin).1 = (plan.reference pin).1 ∧
      (plan.query memo pin).2.2.trace = (plan.reference pin).2.trace := by
  let snapshot := plan.base.snapshot
  let denote (i : Fin (n+1)) := readingGuard rule (snapshot.key i)
  have ranks (i : Fin (n+1)) : plan.positions.ready (snapshot.support i) =
      SeparatorTree.guardDepth plan.base.candidates (denote i) := by
    rw [snapshot.support_guard rule i]
    exact plan.positions.ready_exact (denote i)
  have included (i : Fin (n+1)) (point : Point) (used : point ∈ (denote i).sites) :
      plan.base.enabled point = true := by
    change point ∈ (readingGuard rule (snapshot.key i)).sites at used
    rw [← snapshot.support_guard rule i] at used
    exact (List.mem_filter.mp used).2
  obtain ⟨answer,work⟩ := plan.guards.query_exact plan.base.candidates plan.base.enabled
    (fun i row memo => memo.query snapshot i row) (snapshot.tree rule) denote (catalogTree_clauses _)
    ranks included (fun i row memo => memo.query_exact snapshot i row) (plan.base.seed pin) memo
  rw [plan.base.schedule_eq] at answer work
  simpa only [query,reference,PinMaskFrame.reference,
    plan.guards.queryLive_eq plan.active plan.base.candidates_distinct,
    SeparatorTree.PrefixPlan.withBoundary,← plan.base.seed_eq] using
      And.intro (congrArg (Option.map snapshot.decode) answer) work

theorem AdaptivePinPrefix.query_entries {rule : LocalPolynomialRule r}
    (plan : AdaptivePinPrefix (p := p) requests rule expose) (memo : PinCheckCache p rule) (pin : Config) :
    let result := plan.query memo pin
    result.2.1.entries + result.2.2.cacheHits = memo.entries + result.2.2.guardChecks := by
  simp only [query,plan.guards.queryLive_eq plan.active plan.base.candidates_distinct]
  exact plan.guards.query_entries _ _ _ PinCheckCache.entries (fun i row memo =>
    memo.query_entries plan.base.snapshot i row) _ _

def AdaptivePinPrefix.Satisfies {rule : LocalPolynomialRule r}
    (plan : AdaptivePinPrefix (p := p) requests rule expose) (pin grid : Config) : Prop :=
  (PinPrefix.prepareSnapshot plan.base.snapshot rule expose).Satisfies pin grid

theorem AdaptivePinPrefix.query_exists {rule : LocalPolynomialRule r}
    (plan : AdaptivePinPrefix (p := p) requests rule expose) (memo : PinCheckCache p rule) (pin : Config) :
    (plan.query memo pin).1.isSome = true ↔ ∃ grid, plan.Satisfies pin grid := by
  rw [(plan.query_reference memo pin).1]
  change ((PinPrefix.prepareSnapshot plan.base.snapshot rule expose).reference pin).1.isSome = true ↔ _
  rw [← ((PinPrefix.prepareSnapshot plan.base.snapshot rule expose).query_reference memo pin).1]
  exact (PinPrefix.prepareSnapshot plan.base.snapshot rule expose).query_exists memo pin

/-- Only free representatives used by the tree are part of its external interface. -/
def ReadingTree.boundary (tree : ReadingTree p) (rule : LocalPolynomialRule r) (expose : List Point) : List Point :=
  exposedSites (tree.clauses rule) expose

theorem ReadingTree.mem_boundary (tree : ReadingTree p) (rule : LocalPolynomialRule r) (expose : List Point)
    (point : Point) : point ∈ tree.boundary rule expose ↔ point ∈ expose ∧ point ∈ (tree.clauses rule).scope := by
  simp only [boundary,exposedSites,Std.TreeSet.mem_toList,Std.TreeSet.mem_iff_contains,Std.TreeSet.contains_ofList,
    List.contains_iff_mem,SeparatorTree.mem_restrict]

theorem ReadingTree.boundary_nodup (tree : ReadingTree p) (rule : LocalPolynomialRule r) (expose : List Point) :
    (tree.boundary rule expose).Nodup :=
  Std.TreeSet.distinct_toList.imp fun apart eq => apart (Std.compare_eq_iff_eq.mpr eq)

structure ReadingTree.Prepared (tree : ReadingTree p) (rule : LocalPolynomialRule r) (expose : List Point) where
  private mk ::
  private pins : Pins
  private table : SeparatorTree.WitnessTable (tree.clauses rule) (tree.boundary rule expose)
  private pins_eq : pins = collectPins tree.requests

def ReadingTree.Prepared.work {tree : ReadingTree p} {rule : LocalPolynomialRule r} {expose : List Point}
    (prepared : tree.Prepared rule expose) : SeparatorTree.WitnessTableWork :=
  prepared.table.work

def ReadingTree.prepare (tree : ReadingTree p) (rule : LocalPolynomialRule r) (expose : List Point) :
    tree.Prepared rule expose :=
  let pins := collectPins tree.requests
  let raw := tree.localTree rule pins
  ⟨pins,raw.witnessTable (exposedSites raw expose)
    (fun point listed => ((tree.mem_boundary rule expose point).mp listed).2),rfl⟩

def ReadingTree.decode (tree : ReadingTree p) (rule : LocalPolynomialRule r) (expose : List Point)
    (prepared : tree.Prepared rule expose) (pin : Config) : Option Config :=
  (prepared.table.read pin).map (fun seed => place (rows p prepared.pins seed))

theorem ReadingTree.decode_congr (tree : ReadingTree p) (rule : LocalPolynomialRule r) (expose : List Point)
    (table : tree.Prepared rule expose) {a b : Config}
    (same : ∀ point ∈ tree.boundary rule expose, a point = b point) :
    tree.decode rule expose table a = tree.decode rule expose table b := by
  simp only [decode,table.table.read_congr same]

private theorem ReadingTree.physical_sound (tree : ReadingTree p) (rule : LocalPolynomialRule r) (expose : List Point)
    (pin seed : Config) (accepted : (tree.clauses rule).accepts seed = true)
    (fixed : ∀ point ∈ tree.boundary rule expose, seed point = pin point) :
    let grid := place (rows p (collectPins tree.requests) seed)
    Periodic p grid ∧ Fits r tree.requests grid ∧ ∀ point ∈ tree.boundary rule expose, grid point = pin point := by
  dsimp only
  refine ⟨place_periodic _,(tree.localTree_exact rule _ seed).mp accepted,?_⟩
  intro point listed
  have inScope := ((tree.mem_boundary rule expose point).mp listed).2
  obtain ⟨q,_,appears⟩ := (tree.scope_exact rule _ point).mp inScope
  have unpinned := (List.mem_filter.mp appears).2
  obtain ⟨_,_,loc⟩ := (coneSites_exact q point).mp (List.mem_filter.mp appears).1
  have normalized : (((residue p point.1).val : Int),point.2) = point := by
    rw [← loc]
    simp only [Prod.fst,Prod.snd,residue_repr]
  change readSite (collectPins tree.requests) seed (((residue p point.1).val : Int),point.2) = _
  rw [normalized,readSite,Option.isNone_iff_eq_none.mp unpinned]
  exact fixed point listed

theorem ReadingTree.realizes_iff (tree : ReadingTree p) (rule : LocalPolynomialRule r) (expose : List Point) (pin : Config) :
    (tree.clauses rule).realizes (tree.boundary rule expose) pin ↔ ∃ grid : Config,
      Periodic p grid ∧ Fits r tree.requests grid ∧ ∀ point ∈ tree.boundary rule expose, grid point = pin point := by
  constructor
  · rintro ⟨seed,accepted,fixed⟩
    exact ⟨_,tree.physical_sound rule expose pin seed accepted fixed⟩
  · rintro ⟨seed,period,fit,fixed⟩
    have same := place_rows_of_fits period fit
    exact ⟨seed,(tree.localTree_exact rule _ seed).mpr (same.symm ▸ fit),fixed⟩

/-- A reusable plan for periodic queries with prefix rejection. -/
structure ReadingTree.Prefix (tree : ReadingTree p) (rule : LocalPolynomialRule r) (expose : List Point) where
  private mk ::
  private pins : Pins
  private boundary : List Point
  private plan : SeparatorTree.PrefixPlan (tree.clauses rule)
  private pins_eq : pins = collectPins tree.requests
  private boundary_eq : boundary = tree.boundary rule expose
  private plan_eq : plan = SeparatorTree.PrefixPlan.withBoundary (tree.clauses rule) boundary

def ReadingTree.preparePrefix (tree : ReadingTree p) (rule : LocalPolynomialRule r) (expose : List Point) :
    tree.Prefix rule expose :=
  let pins := collectPins tree.requests
  let raw := tree.localTree rule pins
  let boundary := exposedSites raw expose
  ⟨pins,boundary,SeparatorTree.PrefixPlan.withBoundary raw boundary,rfl,rfl,rfl⟩

def ReadingTree.Prefix.query {tree : ReadingTree p} {rule : LocalPolynomialRule r} {expose : List Point}
    (prepared : tree.Prefix rule expose) (pin : Config) : Option Config × SeparatorTree.PrefixWork :=
  let result := prepared.plan.search (pasteRegion prepared.boundary pin (fun _ => false))
  (result.1.map (fun seed => place (rows p prepared.pins seed)),result.2)

/-- Local checks retained across different boundary queries to the same
periodic plan. The rule, addresses and guard positions are fixed by the plan. -/
structure ReadingTree.PrefixCache {tree : ReadingTree p} {rule : LocalPolynomialRule r} {expose : List Point}
    (prepared : tree.Prefix rule expose) where
  private mk ::
  private inner : SeparatorTree.PrefixMemo prepared.plan

def ReadingTree.Prefix.cache {tree : ReadingTree p} {rule : LocalPolynomialRule r} {expose : List Point}
    (prepared : tree.Prefix rule expose) : tree.PrefixCache prepared :=
  ⟨prepared.plan.memo⟩

def ReadingTree.PrefixCache.entries {tree : ReadingTree p} {rule : LocalPolynomialRule r} {expose : List Point}
    {prepared : tree.Prefix rule expose} (memo : tree.PrefixCache prepared) : Nat :=
  memo.inner.entries

def ReadingTree.PrefixCache.query {tree : ReadingTree p} {rule : LocalPolynomialRule r} {expose : List Point}
    {prepared : tree.Prefix rule expose} (memo : tree.PrefixCache prepared) (pin : Config) :
    Option Config × tree.PrefixCache prepared × SeparatorTree.PrefixWork :=
  let (answer,next,work) := memo.inner.query (pasteRegion prepared.boundary pin (fun _ => false))
  (answer.map (fun seed => place (rows p prepared.pins seed)),⟨next⟩,work)

theorem ReadingTree.PrefixCache.query_exact {tree : ReadingTree p} {rule : LocalPolynomialRule r} {expose : List Point}
    {prepared : tree.Prefix rule expose} (memo : tree.PrefixCache prepared) (pin : Config) :
    (memo.query pin).1 = (prepared.query pin).1 ∧
      (memo.query pin).2.2.trace = (prepared.query pin).2.trace := by
  obtain ⟨answer,work⟩ := memo.inner.query_exact (pasteRegion prepared.boundary pin (fun _ => false))
  exact ⟨congrArg (Option.map (fun seed => place (rows p prepared.pins seed))) answer,work⟩

theorem ReadingTree.PrefixCache.query_entries {tree : ReadingTree p} {rule : LocalPolynomialRule r} {expose : List Point}
    {prepared : tree.Prefix rule expose} (memo : tree.PrefixCache prepared) (pin : Config) :
    let result := memo.query pin
    result.2.1.entries + result.2.2.cacheHits = memo.entries + result.2.2.guardChecks :=
  memo.inner.query_entries (pasteRegion prepared.boundary pin (fun _ => false))

@[inline] private def ReadingTree.Prefix.guardIndex {tree : ReadingTree p} {rule : LocalPolynomialRule r}
    {expose : List Point} (prepared : tree.Prefix rule expose) :
    SeparatorTree.GuardIndex prepared.plan (readingGuard (p := p) rule) :=
  let fixed := pinIndex prepared.pins
  prepared.plan.guardIndex (tree.guardKeysInto fixed []) _ (by
    intro depth
    rw [prepared.plan_eq,SeparatorTree.PrefixPlan.withBoundary,SeparatorTree.PrefixPlan.guardsAt_compile]
    rw [show (tree.clauses rule).localClauses =
        (tree.guardKeysInto fixed []).map (readingGuard rule) from by
      rw [clauses,← prepared.pins_eq,tree.localClauses_keys,guardKeysInto_exact,List.append_nil]]
    rfl)

/-- Match readings by address, age, expected bit and the effective fixed
bits inside each cone. Unmatched guards start with no cached checks. -/
def ReadingTree.PrefixCache.reindexTo {source target : ReadingTree p} {rule : LocalPolynomialRule r}
    {sourceExpose targetExpose : List Point} {oldPlan : source.Prefix rule sourceExpose}
    (memo : source.PrefixCache oldPlan) (newPlan : target.Prefix rule targetExpose) :
    target.PrefixCache newPlan :=
  ⟨memo.inner.reindex (oldPlan.guardIndex.movesTo newPlan.guardIndex)⟩

theorem ReadingTree.PrefixCache.reindexTo_entries {source target : ReadingTree p} {rule : LocalPolynomialRule r}
    {sourceExpose targetExpose : List Point} {oldPlan : source.Prefix rule sourceExpose}
    (memo : source.PrefixCache oldPlan) (newPlan : target.Prefix rule targetExpose) :
    (memo.reindexTo newPlan).entries ≤ memo.entries :=
  memo.inner.reindex_entries _

def ReadingTree.Prefix.choices {tree : ReadingTree p} {rule : LocalPolynomialRule r} {expose : List Point}
    (prepared : tree.Prefix rule expose) : Nat :=
  prepared.plan.schedule.length

theorem ReadingTree.Prefix.query_sound {tree : ReadingTree p} {rule : LocalPolynomialRule r} {expose : List Point}
    (prepared : tree.Prefix rule expose) (pin grid : Config) (found : (prepared.query pin).1 = some grid) :
    Periodic p grid ∧ Fits r tree.requests grid ∧ ∀ point ∈ tree.boundary rule expose, grid point = pin point := by
  obtain ⟨seed,hit,decoded⟩ := Option.map_eq_some'.mp found
  rw [prepared.plan_eq,prepared.boundary_eq] at hit
  obtain ⟨accepted,fixed⟩ := SeparatorTree.PrefixPlan.withBoundary_sound _ _ _ _ hit
  rw [prepared.pins_eq] at decoded
  rw [← decoded]
  exact tree.physical_sound rule expose pin seed accepted fixed

theorem ReadingTree.Prefix.query_exact {tree : ReadingTree p} {rule : LocalPolynomialRule r} {expose : List Point}
    (prepared : tree.Prefix rule expose) (pin : Config) : (prepared.query pin).1.isSome = true ↔
      ∃ grid : Config, Periodic p grid ∧ Fits r tree.requests grid ∧
        ∀ point ∈ tree.boundary rule expose, grid point = pin point := by
  simp only [query,Option.isSome_map',prepared.plan_eq,prepared.boundary_eq,
    SeparatorTree.PrefixPlan.withBoundary_exact,tree.realizes_iff]

theorem ReadingTree.decode_sound (tree : ReadingTree p) (rule : LocalPolynomialRule r) (expose : List Point)
    (table : tree.Prepared rule expose) (pin grid : Config)
    (found : tree.decode rule expose table pin = some grid) :
    Periodic p grid ∧ Fits r tree.requests grid ∧ ∀ point ∈ tree.boundary rule expose, grid point = pin point := by
  unfold decode at found
  rw [table.pins_eq] at found
  cases row : table.table.read pin with
  | none => simp [row] at found
  | some seed =>
    have same : place (rows p (collectPins tree.requests) seed) = grid := by simpa [row] using found
    subst grid
    obtain ⟨accepted,fixed⟩ := table.table.read_sound pin seed row
    exact tree.physical_sound rule expose pin seed accepted fixed

theorem ReadingTree.decode_exact (tree : ReadingTree p) (rule : LocalPolynomialRule r) (expose : List Point)
    (table : tree.Prepared rule expose) (pin : Config) :
    (tree.decode rule expose table pin).isSome = true ↔ ∃ grid : Config,
      Periodic p grid ∧ Fits r tree.requests grid ∧ ∀ point ∈ tree.boundary rule expose, grid point = pin point := by
  simp only [decode,Option.isSome_map',table.table.read_exact,tree.realizes_iff]

/-- The original fixed cells and the per-node sparse snapshot persist
across queries. Every snapshot is tied to one rule and one request tree. -/
structure ReadingTree.Sparse (tree : ReadingTree p) (rule : LocalPolynomialRule r) (expose : List Point) where
  private mk ::
  private pins : Pins
  private cache : SeparatorTree.Demand (tree.clauses rule) (tree.boundary rule expose)
  private pins_eq : pins = collectPins tree.requests

def ReadingTree.prepareSparse (tree : ReadingTree p) (rule : LocalPolynomialRule r) (expose : List Point) :
    tree.Sparse rule expose :=
  let pins := collectPins tree.requests
  let raw := tree.localTree rule pins
  let geometry := SeparatorTree.ScopePlan.prepare raw
  let boundary := (Std.TreeSet.ofList (geometry.restrict expose)).toList
  have exactBoundary : boundary = tree.boundary rule expose := by
    simp only [boundary,geometry.restrict_exact,ReadingTree.boundary,exposedSites]
    rfl
  let cache := geometry.demand boundary (fun point listed =>
    ((tree.mem_boundary rule expose point).mp (exactBoundary ▸ listed)).2)
  ⟨pins,exactBoundary ▸ cache,rfl⟩

def ReadingTree.Sparse.query {tree : ReadingTree p} {rule : LocalPolynomialRule r} {expose : List Point}
    (prepared : tree.Sparse rule expose) (pin : Config) :
    Option Config × tree.Sparse rule expose × SeparatorTree.CacheWork :=
  let (answer,next,work) := prepared.cache.query pin
  (answer.map (fun seed => place (rows p prepared.pins seed)),{prepared with cache := next},work)

/-- Query a periodic snapshot with a slice of a shared ordered address array. -/
def ReadingTree.Sparse.queryView {tree : ReadingTree p} {rule : LocalPolynomialRule r} {expose : List Point}
    (prepared : tree.Sparse rule expose) (view : SiteKeyView)
    (same : view.sites = tree.boundary rule expose) (pin : Config) :
    Option Config × tree.Sparse rule expose × SeparatorTree.CacheWork :=
  let (answer,next,work) := prepared.cache.queryView view same pin
  (answer.map (fun seed => place (rows p prepared.pins seed)),{prepared with cache := next},work)

theorem ReadingTree.Sparse.queryView_eq {tree : ReadingTree p} {rule : LocalPolynomialRule r} {expose : List Point}
    (prepared : tree.Sparse rule expose) (view : SiteKeyView)
    (same : view.sites = tree.boundary rule expose) (pin : Config) :
    prepared.queryView view same pin = prepared.query pin := by
  simp only [queryView, prepared.cache.queryView_eq view same pin, query]

def ReadingTree.Sparse.queryOrder {tree : ReadingTree p} {rule : LocalPolynomialRule r} {expose : List Point}
    (prepared : tree.Sparse rule expose) (order : SeparatorTree.BoundaryOrder (tree.boundary rule expose))
    (pin : Config) : Option Config × tree.Sparse rule expose × SeparatorTree.CacheWork :=
  let (answer,next,work) := prepared.cache.queryOrder order pin
  (answer.map (fun seed => place (rows p prepared.pins seed)),{prepared with cache := next},work)

theorem ReadingTree.Sparse.queryOrder_eq {tree : ReadingTree p} {rule : LocalPolynomialRule r} {expose : List Point}
    (prepared : tree.Sparse rule expose) (order : SeparatorTree.BoundaryOrder (tree.boundary rule expose))
    (pin : Config) : prepared.queryOrder order pin = prepared.query pin := by
  simp only [queryOrder,prepared.cache.queryOrder_eq order pin,query]

def ReadingTree.Sparse.rootEntries {tree : ReadingTree p} {rule : LocalPolynomialRule r} {expose : List Point}
    (prepared : tree.Sparse rule expose) : Nat := prepared.cache.localEntries

theorem ReadingTree.Sparse.rootEntries_le {tree : ReadingTree p} {rule : LocalPolynomialRule r} {expose : List Point}
    (prepared : tree.Sparse rule expose) : prepared.rootEntries ≤ 2^(tree.boundary rule expose).length :=
  prepared.cache.localEntries_le

theorem ReadingTree.prepareSparse_empty (tree : ReadingTree p) (rule : LocalPolynomialRule r) (expose : List Point) :
    (tree.prepareSparse rule expose).rootEntries = 0 := by
  simp only [prepareSparse,ReadingTree.Sparse.rootEntries,SeparatorTree.Demand.localEntries_boundaryCast,
    SeparatorTree.ScopePlan.demand_localEntries]

theorem ReadingTree.Sparse.query_exact {tree : ReadingTree p} {rule : LocalPolynomialRule r} {expose : List Point}
    (prepared : tree.Sparse rule expose) (pin : Config) : (prepared.query pin).1.isSome = true ↔ ∃ grid : Config,
      Periodic p grid ∧ Fits r tree.requests grid ∧ ∀ point ∈ tree.boundary rule expose, grid point = pin point := by
  simp only [query,Option.isSome_map',prepared.cache.query_exact,tree.realizes_iff]

theorem ReadingTree.Sparse.query_sound {tree : ReadingTree p} {rule : LocalPolynomialRule r} {expose : List Point}
    (prepared : tree.Sparse rule expose) (pin grid : Config) (found : (prepared.query pin).1 = some grid) :
    Periodic p grid ∧ Fits r tree.requests grid ∧ ∀ point ∈ tree.boundary rule expose, grid point = pin point := by
  change ((prepared.cache.query pin).1.map (fun seed => place (rows p prepared.pins seed))) = some grid at found
  rw [prepared.pins_eq] at found
  cases row : (prepared.cache.query pin).1 with
  | none => simp [row] at found
  | some seed =>
    have same : place (rows p (collectPins tree.requests) seed) = grid := by simpa [row] using found
    subst grid
    obtain ⟨accepted,fixed⟩ := prepared.cache.query_sound pin row
    exact tree.physical_sound rule expose pin seed accepted fixed

theorem ReadingTree.Sparse.query_rehit {tree : ReadingTree p} {rule : LocalPolynomialRule r} {expose : List Point}
    (prepared : tree.Sparse rule expose) {a b : Config} (same : ∀ point ∈ tree.boundary rule expose, a point = b point) :
    let first := prepared.query a
    let again := first.2.1.query b
    again.1 = first.1 ∧ again.2.2 = {hits := 1} := by
  obtain ⟨value,work⟩ := prepared.cache.query_rehit same
  exact ⟨congrArg (Option.map fun seed => place (rows p prepared.pins seed)) value,work⟩

/-- A missing entry denotes pending work. An entry containing `none`
certifies that the given boundary has no periodic witness. -/
def ReadingTree.Sparse.cached {tree : ReadingTree p} {rule : LocalPolynomialRule r} {expose : List Point}
    (prepared : tree.Sparse rule expose) (pin : Config) : Option (Option Config) :=
  (prepared.cache.cached pin).map (Option.map fun seed => place (rows p prepared.pins seed))

theorem ReadingTree.Sparse.query_hit {tree : ReadingTree p} {rule : LocalPolynomialRule r} {expose : List Point}
    (prepared : tree.Sparse rule expose) (pin : Config) {answer : Option Config}
    (known : prepared.cached pin = some answer) :
    (prepared.query pin).1 = answer ∧ (prepared.query pin).2.2 = {hits := 1} := by
  obtain ⟨raw,hit,read⟩ := Option.map_eq_some'.mp known
  obtain ⟨value,work⟩ := prepared.cache.query_hit pin hit
  exact ⟨(congrArg (Option.map fun seed => place (rows p prepared.pins seed)) value).trans read,work⟩

/-- Count the join edges followed by a cached initial-state point read. -/
def ReadingTree.Sparse.cachedReadDepth {tree : ReadingTree p} {rule : LocalPolynomialRule r} {expose : List Point}
    (prepared : tree.Sparse rule expose) (pin : Config) (point : Point) : Option Nat :=
  let representative : Point := ((residue p point.1).val,point.2)
  ((prepared.cache.cachedWitness pin).bind id).map fun witness =>
    if (pinned prepared.pins representative).isSome then 0 else witness.readDepth representative

/-- A periodic initial state with a shared index of all witness overrides
and fixed cells. -/
structure IndexedSeed (p : Nat) where
  private mk ::
  private index : SeparatorTree.Witness.PointIndex
  writes : Nat
  prefixChecks : Nat
  preparedChecks : Nat
  preparedHits : Nat

def IndexedSeed.read (seed : IndexedSeed p) : Config :=
  place (p := p) fun y column => seed.index.read (column.val,y)

def IndexedSeed.entries (seed : IndexedSeed p) : Nat := seed.index.entries

private def IndexedSeed.ofWitness (p : Nat) (pins : Pins) (witness : SeparatorTree.Witness) : IndexedSeed p :=
  let build := witness.indexShared
  ⟨build.index.overlay pins,build.writes + pins.length,build.prefixChecks,build.preparedChecks,build.preparedHits⟩

private theorem IndexedSeed.ofWitness_read (p : Nat) (pins : Pins) (witness : SeparatorTree.Witness) :
    (ofWitness p pins witness).read = place (rows p pins witness.read) := by
  funext point
  simp only [ofWitness,read,place,rows,readSite,pinned]
  rw [SeparatorTree.Witness.PointIndex.overlay_read,SeparatorTree.Witness.indexShared_read]
  rfl

/-- Prepare a read index for a cached success. The two outer cases
distinguish a pending key from a certified rejection. -/
def ReadingTree.Sparse.indexCached {tree : ReadingTree p} {rule : LocalPolynomialRule r} {expose : List Point}
    (prepared : tree.Sparse rule expose) (pin : Config) : Option (Option (IndexedSeed p)) :=
  (prepared.cache.cachedWitness pin).map (Option.map (IndexedSeed.ofWitness p prepared.pins))

/-- Obtain the actual insertion count. Keep the prepared index when both
the count and subsequent point queries are needed. -/
def ReadingTree.Sparse.cachedIndexWrites {tree : ReadingTree p} {rule : LocalPolynomialRule r} {expose : List Point}
    (prepared : tree.Sparse rule expose) (pin : Config) : Option Nat :=
  ((prepared.indexCached pin).bind id).map IndexedSeed.writes

/-- Count the insertion calls of the reference construction. -/
def ReadingTree.Sparse.cachedUnsharedIndexWrites {tree : ReadingTree p} {rule : LocalPolynomialRule r} {expose : List Point}
    (prepared : tree.Sparse rule expose) (pin : Config) : Option Nat :=
  ((prepared.cache.cachedWitness pin).bind id).map fun witness =>
    witness.indexWrites + prepared.pins.length

theorem ReadingTree.Sparse.indexCached_exact {tree : ReadingTree p} {rule : LocalPolynomialRule r} {expose : List Point}
    (prepared : tree.Sparse rule expose) (pin : Config) :
    (prepared.indexCached pin).map (Option.map IndexedSeed.read) = prepared.cached pin := by
  unfold indexCached cached SeparatorTree.Demand.cached
  cases prepared.cache.cachedWitness pin with
  | none => rfl
  | some answer =>
    cases answer with
    | none => rfl
    | some witness =>
      change some (some (IndexedSeed.ofWitness p prepared.pins witness).read) =
        some (some (place (rows p prepared.pins witness.read)))
      rw [IndexedSeed.ofWitness_read]

theorem ReadingTree.Sparse.indexCached_entries_le {tree : ReadingTree p} {rule : LocalPolynomialRule r}
    {expose : List Point} (prepared : tree.Sparse rule expose) (pin : Config) (seed : IndexedSeed p)
    (found : prepared.indexCached pin = some (some seed)) :
    ∃ writes, prepared.cachedIndexWrites pin = some writes ∧ seed.entries ≤ writes := by
  refine ⟨seed.writes,by simp [cachedIndexWrites,found],?_⟩
  obtain ⟨_,_,selected⟩ := Option.map_eq_some'.mp found
  obtain ⟨witness,_,rfl⟩ := Option.map_eq_some'.mp selected
  exact Nat.le_trans (witness.indexShared.index.overlay_entries_le prepared.pins)
    (Nat.add_le_add_right witness.indexShared_cost.1 _)

theorem ReadingTree.Sparse.indexCached_writes_le {tree : ReadingTree p} {rule : LocalPolynomialRule r}
    {expose : List Point} (prepared : tree.Sparse rule expose) (pin : Config) (seed : IndexedSeed p)
    (found : prepared.indexCached pin = some (some seed)) :
    ∃ reference, prepared.cachedUnsharedIndexWrites pin = some reference ∧ seed.writes ≤ reference := by
  obtain ⟨prior,hit,selected⟩ := Option.map_eq_some'.mp found
  obtain ⟨witness,rfl,rfl⟩ := Option.map_eq_some'.mp selected
  exact ⟨witness.indexWrites + prepared.pins.length,by simp [cachedUnsharedIndexWrites,hit],
    Nat.add_le_add_right witness.indexShared_cost.2 _⟩

theorem ReadingTree.Sparse.indexCached_sound {tree : ReadingTree p} {rule : LocalPolynomialRule r} {expose : List Point}
    (prepared : tree.Sparse rule expose) (pin : Config) (seed : IndexedSeed p)
    (found : prepared.indexCached pin = some (some seed)) :
    Periodic p seed.read ∧ Fits r tree.requests seed.read ∧
      ∀ point ∈ tree.boundary rule expose, seed.read point = pin point := by
  have prior := prepared.indexCached_exact pin
  rw [found] at prior
  have cached : prepared.cached pin = some (some seed.read) := prior.symm
  exact prepared.query_sound pin seed.read (prepared.query_hit pin cached).1

/-- Apply up to the requested number of rotations along the left spine. -/
def ReadingTree.rotatePrefix : Nat → ReadingTree p → ReadingTree p
  | 0, tree => tree
  | steps+1, .join (.join a b) c => rotatePrefix steps (.join a (.join b c))
  | _+1, tree => tree

theorem ReadingTree.rotatePrefix_requests (steps : Nat) (tree : ReadingTree p) :
    (tree.rotatePrefix steps).requests = tree.requests := by
  induction steps generalizing tree with
  | zero => rfl
  | succ n ih =>
    cases tree with
    | leaf _ => rfl
    | join left right =>
      cases left with
      | leaf _ => rfl
      | join a b => simp only [rotatePrefix,ih,requests,List.append_assoc]

private theorem ReadingTree.rotatePrefix_localTree (steps : Nat) (tree : ReadingTree p)
    (rule : LocalPolynomialRule r) (pins : Pins) :
    (tree.rotatePrefix steps).localTree rule pins = (tree.localTree rule pins).rotatePrefix steps := by
  induction steps generalizing tree with
  | zero => rfl
  | succ n ih =>
    cases tree with
    | leaf _ => rfl
    | join left right =>
      cases left with
      | leaf _ => rfl
      | join a b => exact ih (a.join (b.join right))

private theorem rotatePrefix_localClauses (steps : Nat) (tree : SeparatorTree Point) :
    (tree.rotatePrefix steps).localClauses = tree.localClauses := by
  induction steps generalizing tree with
  | zero => rfl
  | succ n ih =>
    cases tree with
    | leaf _ => rfl
    | join left right =>
      cases left with
      | leaf _ => rfl
      | join a b =>
        simp only [SeparatorTree.rotatePrefix,ih,SeparatorTree.localClauses_join,List.append_assoc]

private theorem ReadingTree.rotatePrefix_clauses (tree : ReadingTree p) (rule : LocalPolynomialRule r)
    (steps : Nat) : (tree.rotatePrefix steps).clauses rule = (tree.clauses rule).rotatePrefix steps := by
  simp only [clauses,rotatePrefix_requests,rotatePrefix_localTree]

/-- Change the request tree along its left spine while keeping the
compiled write schedule, ordered checks and fixed input addresses. -/
def ReadingTree.Prefix.reassociatePrefix {tree : ReadingTree p} {rule : LocalPolynomialRule r}
    {expose : List Point} (source : tree.Prefix rule expose) (steps : Nat) :
    (tree.rotatePrefix steps).Prefix rule expose :=
  have raw := tree.rotatePrefix_clauses rule steps
  have clauses : (tree.clauses rule).localClauses = ((tree.rotatePrefix steps).clauses rule).localClauses := by
    rw [raw,rotatePrefix_localClauses]
  have scope : (tree.clauses rule).scope = ((tree.rotatePrefix steps).clauses rule).scope := by
    rw [raw,SeparatorTree.rotatePrefix_scope]
  ⟨source.pins,source.boundary,source.plan.retarget clauses,
    source.pins_eq.trans (congrArg collectPins (tree.rotatePrefix_requests steps).symm),by
      simp only [source.boundary_eq,ReadingTree.boundary,exposedSites,scope],by
      rw [source.plan_eq,SeparatorTree.PrefixPlan.retarget_withBoundary _ clauses scope]⟩

theorem ReadingTree.Prefix.reassociatePrefix_query {tree : ReadingTree p} {rule : LocalPolynomialRule r}
    {expose : List Point} (source : tree.Prefix rule expose) (steps : Nat) (pin : Config) :
    (source.reassociatePrefix steps).query pin = source.query pin :=
  rfl

/-- Preserve both successful and failed guard results across reassociation.
The underlying ordered map is shared without traversing its entries. -/
def ReadingTree.PrefixCache.reassociatePrefix {tree : ReadingTree p} {rule : LocalPolynomialRule r}
    {expose : List Point} {source : tree.Prefix rule expose} (memo : tree.PrefixCache source)
    (steps : Nat) : (tree.rotatePrefix steps).PrefixCache (source.reassociatePrefix steps) :=
  ⟨memo.inner.retarget (fun _ => rfl)⟩

theorem ReadingTree.PrefixCache.reassociatePrefix_entries {tree : ReadingTree p} {rule : LocalPolynomialRule r}
    {expose : List Point} {source : tree.Prefix rule expose} (memo : tree.PrefixCache source) (steps : Nat) :
    (memo.reassociatePrefix steps).entries = memo.entries :=
  rfl

theorem ReadingTree.PrefixCache.reassociatePrefix_query {tree : ReadingTree p} {rule : LocalPolynomialRule r}
    {expose : List Point} {source : tree.Prefix rule expose} (memo : tree.PrefixCache source)
    (steps : Nat) (pin : Config) :
    ((memo.reassociatePrefix steps).query pin).1 = (memo.query pin).1 ∧
      ((memo.reassociatePrefix steps).query pin).2.2.trace = (memo.query pin).2.2.trace := by
  obtain ⟨afterAnswer,afterTrace⟩ := (memo.reassociatePrefix steps).query_exact pin
  obtain ⟨beforeAnswer,beforeTrace⟩ := memo.query_exact pin
  rw [source.reassociatePrefix_query steps pin] at afterAnswer afterTrace
  exact ⟨afterAnswer.trans beforeAnswer.symm,afterTrace.trans beforeTrace.symm⟩

/-- Compile the local constraints once and rotate the prepared cache at
most the given number of times. -/
def ReadingTree.Sparse.reassociatePrefix {tree : ReadingTree p} {rule : LocalPolynomialRule r} {expose : List Point}
    (source : tree.Sparse rule expose) (steps : Nat) : (tree.rotatePrefix steps).Sparse rule expose :=
  let raw := tree.localTree rule source.pins
  let next := tree.rotatePrefix steps
  have samePins : source.pins = collectPins next.requests :=
    source.pins_eq.trans (congrArg collectPins (tree.rotatePrefix_requests steps).symm)
  have beforeEq : tree.clauses rule = raw := congrArg (fun pins => tree.localTree rule pins) source.pins_eq.symm
  have afterEq : next.clauses rule = raw.rotatePrefix steps := by
    simp only [clauses,← samePins,raw,next,rotatePrefix_localTree]
  have boundaryEq : tree.boundary rule expose = next.boundary rule expose := by
    simp only [boundary,exposedSites,beforeEq,afterEq,SeparatorTree.rotatePrefix_scope]
  have within : ∀ point ∈ tree.boundary rule expose, point ∈ raw.scope := by
    intro point found
    exact beforeEq ▸ ((tree.mem_boundary rule expose point).mp found).2
  let original : SeparatorTree.Demand raw _ := beforeEq ▸ source.cache
  let moved := SeparatorTree.Demand.rotatePrefix steps raw original within
  ⟨source.pins,afterEq.symm ▸ boundaryEq ▸ moved,samePins⟩

theorem ReadingTree.Sparse.reassociatePrefix_cached {tree : ReadingTree p}
    {rule : LocalPolynomialRule r} {expose : List Point} (source : tree.Sparse rule expose)
    (steps : Nat) (pin : Config) : (source.reassociatePrefix steps).cached pin = source.cached pin := by
  unfold reassociatePrefix cached
  dsimp only
  simp only [SeparatorTree.Demand.cached_cast,SeparatorTree.Demand.rotatePrefix_cached]
  rw [SeparatorTree.Demand.cached_treeCast]

theorem ReadingTree.Sparse.reassociatePrefix_cachedReadDepth {tree : ReadingTree p}
    {rule : LocalPolynomialRule r} {expose : List Point} (source : tree.Sparse rule expose)
    (steps : Nat) (pin : Config) (point : Point) :
    (source.reassociatePrefix steps).cachedReadDepth pin point = source.cachedReadDepth pin point := by
  unfold reassociatePrefix cachedReadDepth
  dsimp only
  simp only [SeparatorTree.Demand.cachedWitness_cast,SeparatorTree.Demand.rotatePrefix_cachedWitness]
  rw [SeparatorTree.Demand.cachedWitness_treeCast]

/-- Keep the root answers and reattach child snapshots at their new positions. -/
def ReadingTree.Sparse.reassociate {a b c : ReadingTree p} {rule : LocalPolynomialRule r} {expose : List Point}
    (source : ((a.join b).join c).Sparse rule expose) : (a.join (b.join c)).Sparse rule expose :=
  source.reassociatePrefix 1

theorem ReadingTree.Sparse.reassociate_cached {a b c : ReadingTree p} {rule : LocalPolynomialRule r} {expose : List Point}
    (source : ((a.join b).join c).Sparse rule expose) (pin : Config) :
    source.reassociate.cached pin = source.cached pin :=
  source.reassociatePrefix_cached 1 pin

private theorem collectPins_append_later (tree : ReadingTree p) (q : Reading p) (later : q.age ≠ 0) :
    collectPins (tree.join (.leaf q)).requests = collectPins tree.requests := by
  simp [ReadingTree.requests,collectPins,List.filterMap_append,later]

private theorem ReadingTree.append_accepts (tree : ReadingTree p) (rule : LocalPolynomialRule r) (q : Reading p)
    (later : q.age ≠ 0) (seed : Config) :
    ((tree.join (.leaf q)).clauses rule).accepts seed =
      ((tree.clauses rule).accepts seed && (clause rule (collectPins tree.requests) q).accepts seed) := by
  simp only [clauses,collectPins_append_later tree q later,localTree,SeparatorTree.accepts]

private def ReadingTree.Sparse.prepareAppend {tree : ReadingTree p} {rule : LocalPolynomialRule r} {expose : List Point}
    (source : tree.Sparse rule expose) (q : Reading p) (later : q.age ≠ 0) : (tree.join (.leaf q)).Sparse rule expose :=
  let left := tree.localTree rule source.pins
  let right := SeparatorTree.leaf (clause rule source.pins q)
  let joined := SeparatorTree.join left right
  let boundary := exposedSites joined expose
  have leftEq : tree.clauses rule = left := congrArg (fun pins => tree.localTree rule pins) source.pins_eq.symm
  have treeEq : (tree.join (.leaf q)).clauses rule = joined := by
    simp only [joined,left,right,source.pins_eq,clauses,collectPins_append_later tree q later,localTree]
  have boundaryEq : (tree.join (.leaf q)).boundary rule expose = boundary :=
    congrArg (fun raw => exposedSites raw expose) treeEq
  have within : ∀ point ∈ boundary, point ∈ joined.scope := by
    intro point found
    exact treeEq ▸ (((tree.join (.leaf q)).mem_boundary rule expose point).mp (boundaryEq.symm ▸ found)).2
  let old : SeparatorTree.Demand left (tree.boundary rule expose) := leftEq ▸ source.cache
  let attached := old.attach right boundary within
  ⟨source.pins,treeEq.symm ▸ boundaryEq.symm ▸ attached,source.pins_eq.trans (collectPins_append_later tree q later).symm⟩

private theorem ReadingTree.Sparse.prepareAppend_empty {tree : ReadingTree p} {rule : LocalPolynomialRule r} {expose : List Point}
    (source : tree.Sparse rule expose) (q : Reading p) (later : q.age ≠ 0) :
    (source.prepareAppend q later).rootEntries = 0 := by
  unfold prepareAppend rootEntries
  dsimp only
  simp only [SeparatorTree.Demand.localEntries_cast,SeparatorTree.Demand.attach_localEntries]

/-- Append a reading at positive age, so the fixed initial cells stay
unchanged. Each interface is checked before reusing a snapshot or a row. -/
def ReadingTree.Sparse.addReading {tree : ReadingTree p} {rule : LocalPolynomialRule r} {expose : List Point}
    (source : tree.Sparse rule expose) (q : Reading p) (later : q.age ≠ 0) : (tree.join (.leaf q)).Sparse rule expose :=
  let target := source.prepareAppend q later
  letI := source.cache.decideBoundary target.cache
  if same : tree.boundary rule expose = (tree.join (.leaf q)).boundary rule expose then
    let test := (clause rule source.pins q).accepts
    { target with cache := source.cache.reuseStrengthened target.cache same test (by
        simp only [test,source.pins_eq]
        exact tree.append_accepts rule q later) }
  else target

theorem ReadingTree.Sparse.addReading_cached {tree : ReadingTree p} {rule : LocalPolynomialRule r} {expose : List Point}
    (source : tree.Sparse rule expose) (q : Reading p) (later : q.age ≠ 0) (pin : Config)
    (same : tree.boundary rule expose = (tree.join (.leaf q)).boundary rule expose) :
    (source.addReading q later).cached pin =
      (source.cached pin).filter (fun answer => (answer.map fun grid => evolve r q.age grid q.site == q.value).getD true) := by
  unfold addReading
  rw [dif_pos same]
  unfold cached
  dsimp only
  rw [SeparatorTree.Demand.reuseStrengthened_cached]
  cases row : source.cache.cached pin with
  | none => rfl
  | some answer =>
    cases answer with
    | none => rfl
    | some raw =>
      let grid := place (rows p source.pins raw)
      change (if readBand rule q (rows p source.pins raw) == q.value then some (some raw) else none).map
        (Option.map fun seed => place (rows p source.pins seed)) =
          if evolve r q.age grid q.site == q.value then some (some grid) else none
      rw [readBand_exact]
      split <;> rfl

theorem ReadingTree.Sparse.addReading_empty {tree : ReadingTree p} {rule : LocalPolynomialRule r} {expose : List Point}
    (source : tree.Sparse rule expose) (q : Reading p) (later : q.age ≠ 0)
    (changed : tree.boundary rule expose ≠ (tree.join (.leaf q)).boundary rule expose) :
    (source.addReading q later).rootEntries = 0 := by
  unfold addReading
  rw [dif_neg changed]
  exact source.prepareAppend_empty q later

end CVLab.PeriodicColumns.FrontierPreimage
