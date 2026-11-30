import CVLab.StencilLayoutExamples
import CVLab.StencilStripExamples

namespace CVLab.StencilCompletion

def OnRow (y : Int) (requests : List Request) : Prop :=
  ∀ entry ∈ requests, entry.1.2 = y

def horizontalArity (high : Bool) : Nat := if high then 3 else 4

private def reach : Vector Int 4 := #v[-2,-1,1,2]

private def centerAt (p : Point) (index : Fin 4) : Point := add p (reach[index],0)

/-- Shape zero fixes no bits. The other two shapes fix either the ring
    or the entire stencil. The geometry of the projection only uses this
    information, independently of which held bits are zero or one. -/
private def footprint (high : Bool) (code : Mask) : Fin 3 :=
  if code = 511 then 0 else if clearsCenter high code then 1 else 2

private def hasBit (shape : Fin 3) (index : Fin 9) : Bool :=
  shape != 0 && (shape == 2 || index != 8)

private theorem fullShape_high (code : Mask) : footprint true code ≠ 1 := by
  by_cases codeFull : code = 511 <;> simp [footprint,codeFull,clearsCenter] <;> decide

private theorem hasBit_exact (high : Bool) (code : Mask) (index : Fin 9) :
    hasBit (footprint high code) index = (requiredBit high code index).isSome := by
  have centerEq : (index == 8) = decide (index.val = 8) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq,decide_eq_true_eq]
    exact ⟨fun equal => congrArg Fin.val equal,fun equal => Fin.ext equal⟩
  by_cases full : code = 511
  · simp [hasBit,footprint,requiredBit,full]
  · cases h : clearsCenter high code <;> by_cases mid : index.val = 8 <;>
      simp [hasBit,footprint,requiredBit,full,h,bne,centerEq,mid]

private def relative (position : Fin 4) (i : Fin 9) : Point :=
  add (reach[position],0) offsets[i]

private def visibleFrom (shape : Fin 4 → Fin 3) (positions : List (Fin 4)) (q : Fin 9) : Bool :=
  positions.any fun position => (List.finRange 9).any fun i =>
    hasBit (shape position) i && relative position i == offsets[q]

private def picked (mask : Fin 16) : List (Fin 4) :=
  (List.finRange 4).filter fun i => mask.val.testBit i.val

private def covered (high : Bool) (shape : Fin 4 → Fin 3) : Bool :=
  (List.finRange 16).any fun mask =>
    (picked mask).length + 1 ≤ horizontalArity high &&
    (List.finRange 9).all fun q =>
      !visibleFrom shape (List.finRange 4) q || visibleFrom shape (picked mask) q

private def shapes (a b c d : Fin 3) (i : Fin 4) : Fin 3 :=
  #[a,b,c,d][i.val]!

set_option maxRecDepth 18000 in
set_option maxHeartbeats 20000000 in
private theorem covers (high : Bool) (a b c d : Fin 3)
    (onlyFull : high = true → a ≠ 1 ∧ b ≠ 1 ∧ c ≠ 1 ∧ d ≠ 1) :
    covered high (shapes a b c d) = true := by
  exact (by decide +kernel : ∀ (high : Bool) (a b c d : Fin 3),
    (high = true → a ≠ 1 ∧ b ≠ 1 ∧ c ≠ 1 ∧ d ≠ 1) → covered high (shapes a b c d) = true)
    high a b c d onlyFull

private theorem shapes_eta (shape : Fin 4 → Fin 3) :
    shapes (shape 0) (shape 1) (shape 2) (shape 3) = shape := by
  funext i
  have indices : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  rcases indices i with rfl | rfl | rfl | rfl <;> rfl

private theorem cover_shape (high : Bool) (shape : Fin 4 → Fin 3)
    (onlyFull : high = true → ∀ i, shape i ≠ 1) :
    ∃ selected : List (Fin 4), selected.length + 1 ≤ horizontalArity high ∧
      ∀ q, visibleFrom shape (List.finRange 4) q = true → visibleFrom shape selected q = true := by
  have pass := covers high (shape 0) (shape 1) (shape 2) (shape 3)
    (fun h => ⟨onlyFull h 0,onlyFull h 1,onlyFull h 2,onlyFull h 3⟩)
  rw [shapes_eta] at pass
  obtain ⟨mask,_,test⟩ := List.any_eq_true.mp pass
  have ⟨short,covered⟩ := Bool.and_eq_true_iff.mp test
  refine ⟨picked mask,of_decide_eq_true short,?_⟩
  intro q before
  have ok := List.all_eq_true.mp covered q (mem_finRange _)
  simpa only [before,Bool.not_true,Bool.false_or] using ok

private def activeAt (requests : List Request) (p : Point) : Option Request :=
  requests.find? fun entry => entry.1 == p && entry.2 != 511

private theorem active_spec {requests : List Request} {p : Point} {entry : Request}
    (found : activeAt requests p = some entry) :
    entry ∈ requests ∧ entry.1 = p ∧ entry.2 ≠ 511 := by
  have pass := (List.find?_eq_some_iff_append.mp found).1
  have ⟨site,explicit⟩ := Bool.and_eq_true_iff.mp pass
  exact ⟨List.mem_of_find?_eq_some found,beq_iff_eq.mp site,bne_iff_ne.mp explicit⟩

private theorem active_exists {requests : List Request} {entry : Request}
    (listed : entry ∈ requests) (explicit : entry.2 ≠ 511) :
    ∃ other, activeAt requests entry.1 = some other := by
  cases h : activeAt requests entry.1 with
  | some other => exact ⟨other,rfl⟩
  | none =>
    have test := List.find?_eq_none.mp h entry listed
    exact (test (Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr rfl,bne_iff_ne.mpr explicit⟩)).elim

private def nearCode (requests : List Request) (p : Point) (i : Fin 4) : Mask :=
  (activeAt requests (centerAt p i)).elim 511 Prod.snd

private theorem same_label {high : Bool} {requests : List Request}
    (pairs : ∀ a ∈ requests, ∀ b ∈ requests, checkLayout high [a,b] = true)
    {a b : Request} (one : a ∈ requests) (two : b ∈ requests) (atSame : a.1 = b.1) : a.2 = b.2 := by
  obtain ⟨state,legal⟩ := (checkLayout_iff ..).mp (pairs a one b two)
  exact (legal a (by simp)).symm.trans (atSame ▸ legal b (by simp))

private theorem shared_offsets {p owner : Point} (sameRow : owner.2 = p.2)
    (distinct : owner ≠ p) (i j : Fin 9)
    (shared : add owner offsets[j] = add p offsets[i]) :
    ∃ index : Fin 4, owner = centerAt p index ∧ relative index j = offsets[i] := by
  have bounds : ∀ k : Fin 9, -1 ≤ (offsets[k]).1 ∧ (offsets[k]).1 ≤ 1 := by decide
  have near := congrArg Prod.fst shared
  have neq : owner.1 ≠ p.1 := fun eq => distinct (Prod.ext eq sameRow)
  simp only [add,Prod.fst] at near
  obtain ⟨a,b⟩ := bounds i
  obtain ⟨c,d⟩ := bounds j
  have dx : owner.1 = p.1-2 ∨ owner.1 = p.1-1 ∨ owner.1 = p.1+1 ∨ owner.1 = p.1+2 := by omega
  have atOffset (k : Fin 4) (same : owner = centerAt p k) : relative k j = offsets[i] := by
    rw [same] at shared
    have left := congrArg Prod.fst shared
    have right := congrArg Prod.snd shared
    simp only [centerAt,add,Prod.fst,Prod.snd] at left right
    apply Prod.ext <;> simp only [relative,add,Prod.fst,Prod.snd] <;> omega
  have along (k : Fin 4) (x : owner.1 = p.1+reach[k]) : owner = centerAt p k :=
    Prod.ext x (by simpa [centerAt,add] using sameRow)
  rcases dx with h | h | h | h
  · exact ⟨0,along 0 (by change owner.1 = p.1 + -2; omega),atOffset 0 (along 0 (by change owner.1 = p.1 + -2; omega))⟩
  · exact ⟨1,along 1 (by change owner.1 = p.1 + -1; omega),atOffset 1 (along 1 (by change owner.1 = p.1 + -1; omega))⟩
  · exact ⟨2,along 2 h,atOffset 2 (along 2 h)⟩
  · exact ⟨3,along 3 h,atOffset 3 (along 3 h)⟩

private theorem same_site (anchor : Point) (position : Fin 4) (i j : Fin 9)
    (atOffset : relative position j = offsets[i]) :
    add (centerAt anchor position) offsets[j] = add anchor offsets[i] := by
  have equal := congrArg (add anchor) atOffset
  simpa only [centerAt,relative,add,Prod.fst,Prod.snd,Int.add_assoc] using equal

private theorem has_value {code : Mask} {index : Fin 9} {high : Bool}
    (visible : hasBit (footprint high code) index = true) :
    ∃ value, requiredBit high code index = some value := by
  rw [hasBit_exact] at visible
  cases field : requiredBit high code index with
  | none => rw [field] at visible; cases visible
  | some value => exact ⟨value,rfl⟩

private theorem aligned_saturated {high : Bool} {requests : List Request} {y : Int}
    (along : OnRow y requests) (entry : Request) (listed : entry ∈ requests) (full : entry.2 = 511)
    (small : ∀ near : List Request, near.length ≤ horizontalArity high →
      (∀ other ∈ near, other ∈ requests) → checkLayout high near = true) :
    representative high (readMask entry.1 (largestState high requests)) = 511 := by
  have two : 2 ≤ horizontalArity high := by cases high <;> decide
  have pairs (a : Request) (one : a ∈ requests) (b : Request) (other : b ∈ requests) :
      checkLayout high [a,b] = true :=
    small _ two (fun u here => by
      rcases List.mem_cons.mp here with rfl | tail
      · exact one
      · rw [List.mem_singleton.mp tail]
        exact other)
  let shape (i : Fin 4) := footprint high (nearCode requests entry.1 i)
  obtain ⟨positions,short,cover⟩ := cover_shape high shape (fun h i => by
    subst high
    exact fullShape_high _)
  let nearby := positions.filterMap (fun i => activeAt requests (centerAt entry.1 i))
  let localRequests := entry :: nearby
  have included (req : Request) (mem : req ∈ localRequests) : req ∈ requests := by
    rcases List.mem_cons.mp mem with rfl | there
    · exact listed
    · obtain ⟨_,_,found⟩ := List.mem_filterMap.mp there
      exact (active_spec found).1
  have width : localRequests.length ≤ horizontalArity high := by
    exact Nat.le_trans (Nat.add_le_add_right (List.length_filterMap_le _ positions) 1) short
  have known := List.all_eq_true.mp (small localRequests width included) entry List.mem_cons_self
  have maskEq : readMask entry.1 (largestState high localRequests) =
      readMask entry.1 (largestState high requests) := by
    apply readMask_congr
    intro i
    unfold largestState
    apply congrArg (!·)
    apply Bool.eq_iff_iff.mpr
    let pt := add entry.1 offsets[i]
    change pt ∈ requiredZeros high localRequests ↔ pt ∈ requiredZeros high requests
    constructor
    · intro dead
      obtain ⟨owner,inside,j,fixed,whereAt⟩ := (requiredZeros_exact high localRequests pt).mp dead
      exact (requiredZeros_exact high requests pt).mpr ⟨owner,included _ inside,j,fixed,whereAt⟩
    · intro dead
      obtain ⟨owner,inside,j,fixed,whereAt⟩ := (requiredZeros_exact high requests pt).mp dead
      have explicit : owner.2 ≠ 511 := fun all => by simp [requiredBit,all] at fixed
      have different : owner.1 ≠ entry.1 := fun eq =>
        explicit ((same_label pairs inside listed eq).trans full)
      obtain ⟨position,location,relativeAt⟩ :=
        shared_offsets ((along owner inside).trans (along entry listed).symm) different i j whereAt
      obtain ⟨pickedOwner,found⟩ := active_exists inside explicit
      have chosen := active_spec found
      have sameCode := same_label pairs chosen.1 inside chosen.2.1
      have sees : hasBit (shape position) j = true := by
        simp [shape,hasBit_exact,nearCode,← location,found,sameCode,fixed]
      have before : visibleFrom shape (List.finRange 4) i = true :=
        List.any_eq_true.mpr ⟨position,mem_finRange _,List.any_eq_true.mpr
          ⟨j,mem_finRange _,Bool.and_eq_true_iff.mpr ⟨sees,beq_iff_eq.mpr relativeAt⟩⟩⟩
      obtain ⟨chosenPos,inPositions,hits⟩ := List.any_eq_true.mp (cover i before)
      obtain ⟨k,_,reading⟩ := List.any_eq_true.mp hits
      obtain ⟨holds,place⟩ := Bool.and_eq_true_iff.mp reading
      cases localOwner : activeAt requests (centerAt entry.1 chosenPos) with
      | none =>
        simp [shape,nearCode,localOwner,footprint,hasBit] at holds
      | some other =>
        have otherSpec := active_spec localOwner
        have otherWhere : add other.1 offsets[k] = pt := by
          rw [otherSpec.2.1]
          exact same_site _ _ _ _ (beq_iff_eq.mp place)
        have inLocal : other ∈ localRequests :=
          List.mem_cons_of_mem _ (List.mem_filterMap.mpr ⟨chosenPos,inPositions,localOwner⟩)
        obtain ⟨value,pin⟩ := has_value (high := high) (code := other.2) (index := k) (by
          simpa only [shape,nearCode,localOwner,Option.elim_some] using holds)
        obtain ⟨state,legal⟩ := (checkLayout_iff ..).mp (pairs owner inside other otherSpec.1)
        have dead := legal.forced_at owner (by simp) j false fixed
        have bit := legal.forced_at other (by simp) k value pin
        rw [whereAt] at dead
        rw [otherWhere] at bit
        rw [bit.symm.trans dead] at pin
        exact (requiredZeros_exact high localRequests pt).mpr ⟨other,inLocal,k,pin,otherWhere⟩
  change (representative high (readMask entry.1 (largestState high localRequests)) == entry.2) = true at known
  exact (congrArg (representative high) maskEq).symm.trans ((beq_iff_eq.mp known).trans full)

/-- Overlaps with a saturated horizontal request are already covered
    by three Life or two HighLife stencils, plus the request itself. -/
theorem horizontal_small_iff (high : Bool) {requests : List Request} {y : Int} (onRow : OnRow y requests) :
    checkLayout high requests = true ↔ ∀ near : List Request, near.length ≤ horizontalArity high →
      (∀ r ∈ near, r ∈ requests) → checkLayout high near = true := by
  constructor
  · intro good near _ included
    obtain ⟨state,witness⟩ := (checkLayout_iff ..).mp good
    exact (checkLayout_iff ..).mpr ⟨state,fun r mem => witness r (included r mem)⟩
  · intro small
    apply checkLayout_from_pairs
    · intro a one b other
      have two : 2 ≤ horizontalArity high := by cases high <;> decide
      apply small [a,b] two
      intro e mem
      rcases List.mem_cons.mp mem with rfl | tail
      · exact one
      · rw [List.mem_singleton.mp tail]
        exact other
    · intro entry listed full
      exact aligned_saturated onRow entry listed full small

def horizontalObstruction (high : Bool) : List Request :=
  if high then [((0,0),18),((1,0),511),((2,0),10)]
  else [((-2,0),132),((-1,0),194),((0,0),511),((2,0),0)]

private def without (requests : List Request) (gone : Request) : List Request :=
  requests.filter (· != gone)

set_option maxRecDepth 16000 in
private theorem obstruction_properties (high : Bool) :
    let requests := horizontalObstruction high
    requests.Nodup ∧ requests.length = horizontalArity high ∧
      checkLayout high requests = false ∧
      requests.all (fun r => checkLayout high (without requests r)) = true := by
  cases high
  · exact ⟨by decide,by decide,by decide +kernel,by decide +kernel⟩
  · exact ⟨by decide,by decide,by decide +kernel,by decide +kernel⟩

theorem horizontalObstruction_onRow (high : Bool) : OnRow 0 (horizontalObstruction high) := by
  intro r member
  cases high
  · simp [horizontalObstruction] at member
    rcases member with rfl | rfl | rfl | rfl <;> rfl
  · simp [horizontalObstruction] at member
    rcases member with rfl | rfl | rfl <;> rfl

theorem horizontalObstruction_rejected (high : Bool) :
    checkLayout high (horizontalObstruction high) = false := (obstruction_properties high).2.2.1

theorem horizontalObstruction_small (high : Bool) (near : List Request) (short : near.length < horizontalArity high)
    (included : ∀ r ∈ near, r ∈ horizontalObstruction high) : checkLayout high near = true := by
  have cert := obstruction_properties high
  let requests := horizontalObstruction high
  have proper : ∃ r ∈ requests, r ∉ near := by
    apply Classical.byContradiction
    intro notMissing
    have all : ∀ r ∈ requests, r ∈ near := fun r present =>
      Classical.byContradiction fun absent => notMissing ⟨r,present,absent⟩
    have bound := nodup_length_of_subset requests near cert.1 all
    rw [cert.2.1] at bound
    omega
  obtain ⟨gone,present,absent⟩ := proper
  obtain ⟨state,legal⟩ := (checkLayout_iff ..).mp (List.all_eq_true.mp cert.2.2.2 gone present)
  exact (checkLayout_iff ..).mpr ⟨state,fun r listed =>
    legal r (List.mem_filter.mpr ⟨included r listed,bne_iff_ne.mpr (fun eq => absent (eq ▸ listed))⟩)⟩

theorem horizontal_arity_exact (high : Bool) (k : Nat) :
    (∀ y requests, OnRow y requests →
      (∀ near : List Request, near.length ≤ k →
        (∀ r ∈ near, r ∈ requests) → checkLayout high near = true) → checkLayout high requests = true) ↔
      horizontalArity high ≤ k := by
  constructor
  · intro exactness
    by_cases enough : horizontalArity high ≤ k
    · exact enough
    · have invalid := exactness 0 _ (horizontalObstruction_onRow high)
        (fun near bound included => horizontalObstruction_small high near (by omega) included)
      rw [horizontalObstruction_rejected] at invalid
      cases invalid
  · intro enough y requests along verify
    exact (horizontal_small_iff high along).mpr
      (fun near bound included => verify near (Nat.le_trans bound enough) included)

end CVLab.StencilCompletion
