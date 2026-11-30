import CVLab.CausalStrip

namespace CVLab.RectangularCausalCut

open CausalStrip (Action)

def pins (span height time : Nat) : List CausalStrip.Observation :=
  (List.range span).flatMap fun (x : Nat) =>
    (List.range height).map fun (y : Nat) => ((time,((x : Int),(y : Int))),true)

theorem pins_iff (span height time : Nat) (pin : CausalStrip.Observation) :
    pin ∈ pins span height time ↔ pin.1.1 = time ∧ pin.2 = true ∧
      0 ≤ pin.1.2.1 ∧ pin.1.2.1 < (span : Int) ∧
      0 ≤ pin.1.2.2 ∧ pin.1.2.2 < (height : Int) := by
  simp only [pins,List.mem_flatMap,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨x,hx,y,hy,rfl⟩
    simp only [Prod.fst,Prod.snd,true_and]
    omega
  · rcases pin with ⟨⟨t,x,y⟩,value⟩
    rintro ⟨rfl,rfl,xmin,xmax,ymin,ymax⟩
    refine ⟨x.toNat,(Int.toNat_lt xmin).mpr xmax,y.toNat,(Int.toNat_lt ymin).mpr ymax,?_⟩
    simp only [Int.toNat_of_nonneg xmin,Int.toNat_of_nonneg ymin]

def clamp (width : Nat) (x : Int) : Int := max 0 (min x ((width : Int)-1))

theorem clamp_near (width : Nat) (positive : 0 < width) (radius : Nat) (x : Int)
    (lo : -(radius : Int) ≤ x) (hi : x < (width : Int)+(radius : Int)) :
    0 ≤ clamp width x ∧ clamp width x < (width : Int) ∧
      clamp width x - (radius : Int) ≤ x ∧ x ≤ clamp width x + (radius : Int) := by
  unfold clamp
  omega

def Active (span height time : Nat) (event : SpacetimeSite) : Prop :=
  let radius := ((time-(event.1+1) : Nat) : Int)
  event.1 < time ∧
    -radius ≤ event.2.1 ∧ event.2.1 < (span : Int)+radius ∧
    -radius ≤ event.2.2 ∧ event.2.2 < (height : Int)+radius

theorem active_iff (span height time : Nat) (wide : 0 < span) (tall : 0 < height) (event : SpacetimeSite) :
    event ∈ distinctPlanarChecks ((pins span height time).map Prod.fst) ↔ Active span height time event := by
  rw [mem_distinctPlanarChecks,mem_planarObservationChecks]
  constructor
  · rintro ⟨target,chosen,earlier,support⟩
    obtain ⟨pin,listed,rfl⟩ := List.mem_map.mp chosen
    obtain ⟨atTime,_,loX,hiX,loY,hiY⟩ := (pins_iff span height time pin).mp listed
    unfold Active
    rw [atTime] at earlier support
    omega
  · intro present
    let r := time-(event.1+1)
    let x := clamp span event.2.1
    let y := clamp height event.2.2
    have ax := clamp_near span wide r event.2.1 present.2.1 present.2.2.1
    have ay := clamp_near height tall r event.2.2 present.2.2.2.1 present.2.2.2.2
    let pin : CausalStrip.Observation := ((time,(x,y)),true)
    refine ⟨pin.1,List.mem_map.mpr ⟨pin,(pins_iff span height time pin).mpr ⟨rfl,rfl,ax.1,ax.2.1,ay.1,ay.2.1⟩,
      rfl⟩,present.1,?_⟩
    exact ⟨ax.2.2.1,ax.2.2.2,ay.2.2.1,ay.2.2.2⟩

theorem update_reads_iff (event cell : SpacetimeSite) :
    cell ∈ updateSupport event ↔ cell = (event.1+1,event.2) ∨ (cell.1 = event.1 ∧ within 1 event.2 cell.2) := by
  rcases event with ⟨t,center⟩
  simp only [updateSupport,List.mem_cons,List.mem_map,Prod.fst,Prod.snd]
  constructor
  · rintro (rfl | rfl | ⟨delta,near,rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨rfl,by simp only [Prod.snd]; omega⟩
    · have near := moore_bounds near
      exact Or.inr ⟨rfl,by simp only [add,Prod.fst,Prod.snd]; omega⟩
  · rintro (direct | ⟨time,close⟩)
    · exact Or.inl direct
    · let d : Point := sub cell.2 center
      have restore : add center d = cell.2 := by
        apply Prod.ext <;> simp only [d,add,sub,Prod.fst,Prod.snd] <;> omega
      have x : d.1 = -1 ∨ d.1 = 0 ∨ d.1 = 1 := by simp only [d,sub,Prod.fst]; omega
      have y : d.2 = -1 ∨ d.2 = 0 ∨ d.2 = 1 := by simp only [d,sub,Prod.snd]; omega
      by_cases zero : d = (0,0)
      · have point : center = cell.2 := by
          rw [zero] at restore
          simpa [add] using restore
        exact Or.inr (Or.inl (Prod.ext time point.symm))
      · have neighbor : d ∈ moore := by
          have pair : d = (d.1,d.2) := by cases d; rfl
          rcases x with x | x | x <;> rcases y with y | y | y
          all_goals
            rw [x,y] at pair
            first | exact (zero pair).elim | simp [pair,moore]
        exact Or.inr (Or.inr ⟨d,neighbor,Prod.ext time.symm restore⟩)

def anchor : Action → SpacetimeSite
  | .update check => check
  | .pin site _ => site

/-- The lexicographic cut at column one, after its penultimate update
    in the final update layer. -/
def Before (height time : Nat) (a : Action) : Prop :=
  let k := anchor a
  k.2.1 < 1 ∨ k.2.1 = 1 ∧ (k.1 < time-1 ∨ k.1 = time-1 ∧ k.2.2 ≤ (height : Int)-2)

instance beforeDecidable (height time : Nat) (a : Action) : Decidable (Before height time a) :=
  inferInstanceAs (Decidable (_ ∨ _ ∧ (_ ∨ _ ∧ _)))

def firstHalf (span height time : Nat) : List Action :=
  (CausalStrip.raw (pins span height time)).filter fun a => decide (Before height time a)

def secondHalf (span height time : Nat) : List Action :=
  (CausalStrip.raw (pins span height time)).filter fun a => !decide (Before height time a)

def goodAction (span height time : Nat) : Action → Prop
  | .update event => Active span height time event
  | .pin site value => (site,value) ∈ pins span height time

theorem action_good (span height time : Nat) (wide : 0 < span) (tall : 0 < height) (a : Action) :
    a ∈ CausalStrip.raw (pins span height time) ↔ goodAction span height time a := by
  cases a <;> simp [CausalStrip.raw,goodAction,List.mem_map,active_iff _ _ _ wide tall]

def supports (cell : SpacetimeSite) : Action → Prop
  | .update event => cell ∈ updateSupport event
  | .pin site _ => cell = site

def witnessed (span height time : Nat) (side : Action → Prop) (cell : SpacetimeSite) : Prop :=
  ∃ a, goodAction span height time a ∧ side a ∧ supports cell a

private theorem supports_clause (r : Rule) (a : Action) (cell : SpacetimeSite) :
    cell ∈ (a.clause r).sites ↔ supports cell a := by
  cases a
  · rfl
  · exact List.mem_singleton

@[nospecialize] private def sharedCells {α : Type} [DecidableEq α]
    (left right : SeparatorTree α) : List α :=
  SeparatorTree.restrict left.scope right.scope

def cells (r : Rule) (span height time : Nat) : List SpacetimeSite :=
  sharedCells (ColumnSweep.tree (Action.clause r) (firstHalf span height time))
    (ColumnSweep.tree (Action.clause r) (secondHalf span height time))

theorem cells_iff (r : Rule) (span height time : Nat) (wide : 0 < span) (tall : 0 < height)
    (p : SpacetimeSite) :
    p ∈ cells r span height time ↔ witnessed span height time (Before height time) p ∧
      witnessed span height time (fun a => ¬ Before height time a) p := by
  simp only [cells,sharedCells,SeparatorTree.mem_restrict,ColumnSweep.mem_scope,firstHalf,secondHalf,witnessed,
    List.mem_filter,decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not,action_good _ _ _ wide tall,
    supports_clause]
  simp only [and_assoc]

theorem cells_actualCut (r : Rule) (span height time : Nat) (p : SpacetimeSite) :
    p ∈ cells r span height time ↔
      p ∈ ColumnSweep.suffixBoundary (Action.clause r) (firstHalf span height time) (secondHalf span height time) [] := by
  rw [ColumnSweep.closedCut_iff]
  exact SeparatorTree.mem_restrict ..

def Expected (h time : Nat) (p : SpacetimeSite) : Prop :=
  let t := p.1
  let x := p.2.1
  let y := p.2.2
  let radius := ((time-t : Nat) : Int)
  (t < time-1 ∧ (x = 1 ∨ x = 2) ∧ -radius ≤ y ∧ y < (h : Int)+radius) ∨
  (t = time-1 ∧
    ((x = 1 ∧ -1 ≤ y ∧ y ≤ (h : Int)) ∨
      (x = 2 ∧ -1 ≤ y ∧ y < (h : Int)) ∨ (x = 0 ∧ (h : Int)-2 ≤ y ∧ y ≤ (h : Int)))) ∨
  (t = time ∧ x = 1 ∧ 0 ≤ y ∧ y ≤ (h : Int)-2)

private def Access (span h time : Nat) (k p : SpacetimeSite) : Prop :=
  (Active span h time k ∧ p.1=k.1 ∧ within 1 k.2 p.2) ∨
    (Active span h time k ∧ p=(k.1+1,k.2)) ∨
    (k.1=time ∧ 0 ≤ k.2.1 ∧ k.2.1 < (span : Int) ∧ 0 ≤ k.2.2 ∧ k.2.2 < (h : Int) ∧ p=k)

private theorem access (span h time : Nat) (a : Action) (p : SpacetimeSite)
    (good : goodAction span h time a) (atSite : supports p a) :
    Access span h time (anchor a) p := by
  cases a with
  | update k =>
    rcases (update_reads_iff k p).mp atSite with write | read
    · exact Or.inr (Or.inl ⟨good,write⟩)
    · exact Or.inl ⟨good,read⟩
  | pin k v =>
    obtain ⟨when,_,x₁,x₂,y₁,y₂⟩ := (pins_iff span h time (k,v)).mp good
    exact Or.inr (Or.inr ⟨when,x₁,x₂,y₁,y₂,atSite⟩)

set_option maxHeartbeats 4000000 in
theorem cells_upper (r : Rule) (span h time : Nat) (wide : 3 ≤ span) (tall : 2 ≤ h) (next : 0 < time)
    (p : SpacetimeSite) (inside : p ∈ cells r span h time) : Expected h time p := by
  obtain ⟨⟨a,aGood,before,seenA⟩,⟨b,bGood,after,seenB⟩⟩ :=
    (cells_iff r span h time (by omega) (by omega) p).mp inside
  have left := access span h time a p aGood seenA
  have right := access span h time b p bGood seenB
  simp only [Before] at before after
  clear aGood bGood seenA seenB inside
  generalize ka : anchor a = l at before left
  generalize kb : anchor b = m at after right
  rcases p with ⟨t,x,y⟩
  rcases l with ⟨lt,lx,ly⟩
  rcases m with ⟨rt,rx,ry⟩
  simp only [Access,Active,Expected,Prod.fst,Prod.snd,Prod.mk.injEq] at *
  rcases left with ⟨hL,eqL,readL⟩ | ⟨hL,writeL⟩ | leftPin <;>
    rcases right with ⟨hR,eqR,readR⟩ | ⟨hR,writeR⟩ | rightPin <;> omega

private theorem read_witness (span h time : Nat) (side : Action → Prop) (t : Nat) (x y : Int)
    (p : SpacetimeSite) (active : Active span h time (t,(x,y))) (onSide : side (.update (t,(x,y))))
    (same : p.1 = t) (near : within 1 (x,y) p.2) : witnessed span h time side p :=
  ⟨.update (t,(x,y)),active,onSide,(update_reads_iff ..).mpr (Or.inr ⟨same,near⟩)⟩

theorem cells_lower (r : Rule) (span h time : Nat) (wide : 3 ≤ span) (tall : 2 ≤ h) (next : 0 < time)
    (p : SpacetimeSite) (expected : Expected h time p) : p ∈ cells r span h time := by
  apply (cells_iff r span h time (by omega) (by omega) p).mpr
  rcases p with ⟨t,x,y⟩
  simp only [Expected,Prod.fst,Prod.snd] at expected
  rcases expected with ⟨far,near,lo,hi⟩ | ⟨near,kind⟩ | ⟨atEnd,rfl,lower,upper⟩
  · let ry := clamp (h+2*(time-(t+1))) (y+((time-(t+1) : Nat) : Int))
    let radius := time-(t+1)
    let center := ry-(radius : Int)
    have info := clamp_near (h+2*radius) (by omega) 1 (y+(radius : Int))
      (by dsimp [radius]; omega) (by dsimp [radius]; omega)
    have vertical : -(radius : Int) ≤ center ∧ center < (h : Int)+(radius : Int) ∧
        center-1 ≤ y ∧ y ≤ center+1 := by
      change 0 ≤ ry ∧ ry < ((h+2*radius : Nat) : Int) ∧ ry-1 ≤ y+(radius : Int) ∧ y+(radius : Int) ≤ ry+1 at info
      dsimp only [center]
      omega
    have e (i : Int) (good : 0 ≤ i) (valid : i < span) : Active span h time (t,(i,center)) := by
      change t < time ∧ -(radius : Int) ≤ i ∧ i < (span : Int)+(radius : Int) ∧
        -(radius : Int) ≤ center ∧ center < (h : Int)+(radius : Int)
      omega
    constructor
    · apply read_witness span h time (Before h time) t 1 center _ (e 1 (by omega) (by omega))
      · exact Or.inr ⟨rfl,Or.inl far⟩
      · rfl
      · simp only [Prod.fst,Prod.snd]; omega
    · apply read_witness span h time (fun a => ¬ Before h time a) t 2 center _ (e 2 (by omega) (by omega))
      · simp only [Before,anchor,Prod.fst,Prod.snd]; omega
      · rfl
      · simp only [Prod.fst,Prod.snd]; omega
  · have radius : time-(t+1) = 0 := by omega
    have valid (i cy : Int) (lo : 0 ≤ i) (hi : i < span) (lower : 0 ≤ cy) (upper : cy < h) :
        Active span h time (t,(i,cy)) := by
      simp only [Active,Prod.fst,Prod.snd,radius,Int.natCast_zero]
      omega
    have onLeft (i cy : Int) (earlier : i < 1 ∨ i = 1 ∧ cy ≤ (h : Int)-2) :
        Before h time (.update (t,(i,cy))) := by
      simp only [Before,anchor,Prod.fst,Prod.snd]; omega
    have onRight (i cy : Int) (later : 1 < i ∨ i = 1 ∧ (h : Int)-2 < cy) :
        ¬ Before h time (.update (t,(i,cy))) := by
      simp only [Before,anchor,Prod.fst,Prod.snd]; omega
    rcases kind with ⟨rfl,lo,hi⟩ | ⟨rfl,lo,hi⟩ | ⟨rfl,lo,hi⟩
    · have seen := clamp_near h (by omega) 1 y (by omega) (by omega)
      exact ⟨read_witness _ _ _ _ t 0 (clamp h y) _ (valid _ _ (by omega) (by omega) seen.1 seen.2.1)
        (onLeft _ _ (by omega)) rfl (by simp only [Prod.fst,Prod.snd]; omega),
        read_witness _ _ _ _ t 2 (clamp h y) _ (valid _ _ (by omega) (by omega) seen.1 seen.2.1)
          (onRight _ _ (by omega)) rfl (by simp only [Prod.fst,Prod.snd]; omega)⟩
    · have seen := clamp_near h (by omega) 1 y (by omega) (by omega)
      have leftSeen := clamp_near (h-1) (by omega) 1 y (by omega) (by omega)
      exact ⟨read_witness _ _ _ _ t 1 (clamp (h-1) y) _ (valid _ _ (by omega) (by omega) leftSeen.1 (by omega))
        (onLeft _ _ (by omega)) rfl (by simp only [Prod.fst,Prod.snd]; omega),
        read_witness _ _ _ _ t 2 (clamp h y) _ (valid _ _ (by omega) (by omega) seen.1 seen.2.1)
          (onRight _ _ (by omega)) rfl (by simp only [Prod.fst,Prod.snd]; omega)⟩
    · have seen := clamp_near h (by omega) 1 y (by omega) (by omega)
      exact ⟨read_witness _ _ _ _ t 0 (clamp h y) _ (valid _ _ (by omega) (by omega) seen.1 seen.2.1)
        (onLeft _ _ (by omega)) rfl (by simp only [Prod.fst,Prod.snd]; omega),
        read_witness _ _ _ _ t 1 ((h : Int)-1) _ (valid _ _ (by omega) (by omega) (by omega) (by omega))
          (onRight _ _ (by omega)) rfl (by simp only [Prod.fst,Prod.snd]; omega)⟩
  · subst t
    constructor
    · refine ⟨.update (time-1,(1,y)),?_,?_,(update_reads_iff ..).mpr (Or.inl ?_)⟩
      · have radius : time-(time-1+1) = 0 := by omega
        simp only [goodAction,Active,radius,Prod.fst,Prod.snd,Int.natCast_zero]
        omega
      · exact Or.inr ⟨rfl,Or.inr ⟨rfl,upper⟩⟩
      · rw [show time-1+1 = time by omega]
    · refine ⟨.pin (time,(1,y)) true,?_,?_,rfl⟩
      · apply (pins_iff ..).mpr
        simp only [Prod.fst,Prod.snd,true_and]
        omega
      · simp only [Before,anchor,Prod.fst,Prod.snd]
        omega

theorem exact_cut (r : Rule) (span h time : Nat) (wide : 3 ≤ span) (tall : 2 ≤ h) (next : 0 < time)
    (p : SpacetimeSite) : p ∈ cells r span h time ↔ Expected h time p :=
  ⟨cells_upper r span h time wide tall next p,cells_lower r span h time wide tall next p⟩

private def sectionCells (time : Nat) (x lower : Int) (height : Nat) : List SpacetimeSite :=
  (List.range height).map fun (i : Nat) => (time,(x,lower+(i : Int)))

private theorem section_mem (time : Nat) (x lower : Int) (height : Nat) (p : SpacetimeSite) :
    p ∈ sectionCells time x lower height ↔
      p.1 = time ∧ p.2.1 = x ∧ lower ≤ p.2.2 ∧ p.2.2 < lower+(height : Int) := by
  simp only [sectionCells,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨i,hi,rfl⟩
    simp only [Prod.fst,Prod.snd,true_and]
    omega
  · rcases p with ⟨t,u,v⟩
    rintro ⟨sameTime,sameColumn,lo,hi⟩
    change t = time at sameTime
    change u = x at sameColumn
    change lower ≤ v at lo
    change v < lower + (height : Int) at hi
    subst t
    subst u
    let row := (v-lower).toNat
    have both : (row : Int) = v-lower := Int.toNat_of_nonneg (by omega)
    have size : row < height := by omega
    refine ⟨row,size,Prod.ext rfl (Prod.ext rfl ?_)⟩
    change lower + (row : Int) = v
    omega

private theorem section_distinct (time : Nat) (x lower : Int) (height : Nat) :
    (sectionCells time x lower height).Nodup := by
  apply List.pairwise_map.mpr
  exact (List.nodup_range).imp (fun different eq => different (by
    have row := congrArg (fun p : SpacetimeSite => p.2.2) eq
    simp only [Prod.snd] at row
    omega))

private theorem flatten_distinct {α β : Type} (rows : List α) (family : α → List β)
    (contained : ∀ a ∈ rows, (family a).Nodup)
    (apart : rows.Pairwise (fun a b => ∀ p ∈ family a, p ∉ family b)) :
    (rows.flatMap family).Nodup := by
  induction rows with
  | nil => exact List.nodup_nil
  | cons a tail ih =>
    obtain ⟨edges,rest⟩ := List.pairwise_cons.mp apart
    rw [List.flatMap_cons]
    change List.Pairwise (· ≠ ·) (family a ++ tail.flatMap family)
    apply List.pairwise_append.mpr
    refine ⟨contained a List.mem_cons_self,ih (fun b listed => contained b (List.mem_cons_of_mem _ listed)) rest,?_⟩
    intro p inPart q later equal
    subst q
    obtain ⟨b,chosen,occurs⟩ := List.mem_flatMap.mp later
    exact edges b chosen p inPart occurs

private def layerSections (h : Nat) : Nat → List (Int × Int × Nat)
  | 0 => [(1,0,h-1)]
  | 1 => [(1,-1,h+2),(2,-1,h+1),(0,(h : Int)-2,3)]
  | r+2 => [(1,-((r+2 : Nat) : Int),h+2*(r+2)),(2,-((r+2 : Nat) : Int),h+2*(r+2))]

private def layerCells (h time radius : Nat) : List SpacetimeSite :=
  (layerSections h radius).flatMap fun s => sectionCells (time-radius) s.1 s.2.1 s.2.2

private theorem layerColumnsDistinct (h radius : Nat) :
    (layerSections h radius).Pairwise (fun a b => a.1 ≠ b.1) := by
  cases radius with
  | zero => simp [layerSections]
  | succ r =>
    cases r <;> simp [layerSections]

private theorem layer_nodup (h time radius : Nat) : (layerCells h time radius).Nodup := by
  apply flatten_distinct
  · intro slab _
    exact section_distinct _ _ _ _
  · apply (layerColumnsDistinct h radius).imp
    intro a b different p inPart coincides
    have x := (section_mem _ _ _ _ _).mp inPart
    have x' := (section_mem _ _ _ _ _).mp coincides
    exact different (x.2.1.symm.trans x'.2.1)

private theorem layer_time (h time radius : Nat) (p : SpacetimeSite) (member : p ∈ layerCells h time radius) :
    p.1 = time-radius := by
  obtain ⟨slab,_,inside⟩ := List.mem_flatMap.mp member
  exact ((section_mem _ _ _ _ _).mp inside).1

def enumerateCut (h time : Nat) : List SpacetimeSite :=
  (List.range (time+1)).flatMap (layerCells h time)

theorem enumerateCut_distinct (h time : Nat) : (enumerateCut h time).Nodup := by
  apply flatten_distinct
  · intro rad _
    exact layer_nodup _ _ _
  · have listOrder : ∀ (r s : Nat), r ∈ List.range (time+1) → s ∈ List.range (time+1) →
        r ≠ s → ∀ p ∈ layerCells h time r, p ∉ layerCells h time s := by
      intro r s low high unequal p seen other
      have a := layer_time h time r p seen
      have b := layer_time h time s p other
      have ar := List.mem_range.mp low
      have bs := List.mem_range.mp high
      omega
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj before
    apply listOrder _ _ (List.getElem_mem hi) (List.getElem_mem hj)
    simpa only [List.getElem_range] using (by omega : i ≠ j)

private theorem inLayer_zero (h time : Nat) (p : SpacetimeSite) :
    p ∈ layerCells h time 0 ↔ p.1 = time ∧ p.2.1 = 1 ∧ 0 ≤ p.2.2 ∧ p.2.2 < ((h-1 : Nat) : Int) := by
  simp only [layerCells,layerSections,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    section_mem,Nat.sub_zero,Prod.fst,Prod.snd,Int.zero_add]

private theorem inLayer_one (h time : Nat) (p : SpacetimeSite) :
    p ∈ layerCells h time 1 ↔ p.1 = time-1 ∧
      ((p.2.1 = 1 ∧ -1 ≤ p.2.2 ∧ p.2.2 ≤ (h : Int)) ∨
        (p.2.1 = 2 ∧ -1 ≤ p.2.2 ∧ p.2.2 < (h : Int)) ∨
        (p.2.1 = 0 ∧ (h : Int)-2 ≤ p.2.2 ∧ p.2.2 ≤ (h : Int))) := by
  simp only [layerCells,layerSections,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.mem_append,
    section_mem,Prod.fst,Prod.snd]
  omega

private theorem inLayer_regular (h time radius : Nat) (p : SpacetimeSite) :
    p ∈ layerCells h time (radius+2) ↔ p.1 = time-(radius+2) ∧
      (p.2.1 = 1 ∨ p.2.1 = 2) ∧ -((radius+2 : Nat) : Int) ≤ p.2.2 ∧
        p.2.2 < (h : Int)+((radius+2 : Nat) : Int) := by
  simp only [layerCells,layerSections,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.mem_append,
    section_mem,Prod.fst,Prod.snd]
  omega

theorem enumerateCut_iff (h time : Nat) (tall : 2 ≤ h) (next : 0 < time) (p : SpacetimeSite) :
    p ∈ enumerateCut h time ↔ Expected h time p := by
  simp only [enumerateCut,List.mem_flatMap,List.mem_range,Expected]
  constructor
  · rintro ⟨radius,use,listed⟩
    cases radius with
    | zero => have atEnd := (inLayer_zero h time p).mp listed; omega
    | succ radius =>
      cases radius with
      | zero => exact Or.inr (Or.inl ((inLayer_one h time p).mp listed))
      | succ radius => have before := (inLayer_regular h time radius p).mp listed; omega
  · rintro (⟨early,near,lo,hi⟩ | atLast | ⟨atEnd,x,lo,hi⟩)
    · let radius := time-p.1-2
      refine ⟨radius+2,by dsimp [radius]; omega,(inLayer_regular h time radius p).mpr ?_⟩
      dsimp only [radius]
      exact ⟨by omega,near,by omega,by omega⟩
    · exact ⟨1,by omega,(inLayer_one h time p).mpr atLast⟩
    · exact ⟨0,by omega,(inLayer_zero h time p).mpr ⟨atEnd,x,lo,by omega⟩⟩

private def area (h : Nat) : Nat → Nat
  | 0 => h-1
  | 1 => 2*h+6
  | r+2 => 2*(h+2*(r+2))

private theorem layer_length (h time radius : Nat) : (layerCells h time radius).length = area h radius := by
  cases radius with
  | zero => simp [sectionCells,layerCells,layerSections,area,List.length_flatMap]
  | succ r =>
    cases r <;>
      simp only [sectionCells,layerCells,layerSections,area,List.flatMap_cons,List.flatMap_nil,List.append_nil,
        List.length_append,List.length_map,List.length_range] <;> omega

theorem enumerateCut_count (h time : Nat) (tall : 2 ≤ h) (next : 0 < time) :
    (enumerateCut h time).length = 2*((time+1)*(h+time))-h+1 := by
  have sum_append (a b : List Nat) : (a++b).sum = a.sum+b.sum := by
    induction a with
    | nil => simp
    | cons first rest ih => simp [ih,Nat.add_assoc]
  have total (t : Nat) :
      ((List.range (t+2)).map (area h)).sum + h = 2*((t+2)*(h+(t+1)))+1 := by
    induction t with
    | zero => simp [show List.range 2 = [0,1] by decide,area]; omega
    | succ t ih =>
      rw [show t+1+2 = (t+2)+1 by omega,List.range_succ,List.map_append,sum_append]
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,area]
      rw [show ((List.range (t+2)).map (area h)).sum + 2*(h+2*(t+2)) + h =
          (((List.range (t+2)).map (area h)).sum + h) + 2*(h+2*(t+2)) by omega,ih]
      simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
      omega
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : time ≠ 0)
  have expanded := total t
  have whole : (enumerateCut h (t+1)).length = ((List.range (t+2)).map (area h)).sum := by
    simp only [enumerateCut,List.length_flatMap,layer_length]
  rw [← whole] at expanded
  have bound : h ≤ 2*((t+2)*(h+(t+1))) := by
    have a := Nat.mul_le_mul_right (h+(t+1)) (show 1 ≤ t+2 by omega)
    rw [Nat.one_mul] at a
    omega
  change (enumerateCut h (t+1)).length = 2*((t+2)*(h+(t+1)))-h+1
  omega

theorem width_of_cut (r : Rule) (span h time : Nat) (wide : 3 ≤ span) (tall : 2 ≤ h) (next : 0 < time) :
    (cells r span h time).length = 2*((time+1)*(h+time))-h+1 := by
  have cutDistinct : (cells r span h time).Nodup := by
    unfold cells sharedCells SeparatorTree.restrict
    apply List.Pairwise.filter
    exact ColumnSweep.scope_nodup _ _ (fun a _ => Action.distinct r a)
  have same (p : SpacetimeSite) :
      p ∈ cells r span h time ↔ p ∈ enumerateCut h time :=
    (exact_cut r span h time wide tall next p).trans (enumerateCut_iff h time tall next p).symm
  rw [← enumerateCut_count h time tall next]
  exact Nat.le_antisymm
    (nodup_length_of_subset _ _ cutDistinct (fun p => (same p).mp))
    (nodup_length_of_subset _ _ (enumerateCut_distinct h time) (fun p => (same p).mpr))

private theorem suffix_distinct (r : Rule) (earlier later : List Action) (ports : List SpacetimeSite)
    (distinct : ports.Nodup) : (ColumnSweep.suffixBoundary (Action.clause r) earlier later ports).Nodup := by
  induction earlier generalizing ports with
  | nil => exact distinct
  | cons a rest ih =>
    apply ih
    unfold SeparatorTree.childBoundary SeparatorTree.restrict
    letI : BEq SpacetimeSite := instBEqOfDecidableEq
    exact regionUnion_distinct _ _ (distinct.filter _)
      ((ColumnSweep.scope_nodup (Action.clause r) (rest++later) (fun b _ => Action.distinct r b)).filter _)

/-- Sorting the two halves internally does not affect the closed cut. -/
theorem width_of_boundary (r : Rule) (span h time : Nat) (wide : 3 ≤ span) (tall : 2 ≤ h) (next : 0 < time)
    (earlier later : List Action) (left : earlier.Perm (firstHalf span h time))
    (right : later.Perm (secondHalf span h time)) :
    (ColumnSweep.suffixBoundary (Action.clause r) earlier later []).length = 2*((time+1)*(h+time))-h+1 := by
  have same (p : SpacetimeSite) :
      p ∈ ColumnSweep.suffixBoundary (Action.clause r) earlier later [] ↔
        p ∈ enumerateCut h time := by
    rw [enumerateCut_iff h time tall next,← exact_cut r span h time wide tall next,
      cells_actualCut,ColumnSweep.closedCut_iff,ColumnSweep.closedCut_iff]
    simp only [ColumnSweep.mem_scope,left.mem_iff,right.mem_iff]
  rw [← enumerateCut_count h time tall next]
  exact Nat.le_antisymm
    (nodup_length_of_subset _ _ (suffix_distinct r earlier later [] List.nodup_nil) (fun p => (same p).mp))
    (nodup_length_of_subset _ _ (enumerateCut_distinct h time) (fun p => (same p).mpr))

end CVLab.RectangularCausalCut
