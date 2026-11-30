import CVLab.StencilLayout
import CVLab.PlanarTemporalCut

namespace CVLab.StencilCompletion

variable {Port : Type}

def rule (high : Bool) : Rule := if high then highLife else life

abbrev TimedRequest := Nat × Request

def FitsTimed (high : Bool) (requests : List TimedRequest) (seed : Config) : Prop :=
  ∀ query ∈ requests, representative high (readMask query.2.1 (evolve (rule high) query.1 seed)) = query.2.2

def initialSites (requests : List TimedRequest) : Std.TreeSet Point :=
  Std.TreeSet.ofList (requests.flatMap fun check => coneSquare check.2.1 (check.1+1))

theorem initialSites_spec (requests : List TimedRequest) (site : Point) :
    site ∈ initialSites requests ↔ ∃ check ∈ requests, within (check.1+1) check.2.1 site := by
  simp only [initialSites,Std.TreeSet.mem_ofList,List.contains_iff_mem,List.mem_flatMap,mem_coneSquare]

theorem initialSites_size (requests : List TimedRequest) :
    (initialSites requests).size ≤ (requests.map fun check => (2*check.1+3)^2).sum := by
  apply Nat.le_trans Std.TreeSet.size_ofList_le
  rw [List.length_flatMap]
  apply Nat.le_of_eq
  apply congrArg List.sum
  apply List.map_congr_left
  intro query _
  rw [length_coneSquare,show 2*(query.1+1)+1 = 2*query.1+3 by omega]

private theorem offsets_near (i : Fin 9) :
    -1 ≤ (offsets[i]).1 ∧ (offsets[i]).1 ≤ 1 ∧ -1 ≤ (offsets[i]).2 ∧ (offsets[i]).2 ≤ 1 :=
  (by decide : ∀ j : Fin 9,
    -1 ≤ (offsets[j]).1 ∧ (offsets[j]).1 ≤ 1 ∧ -1 ≤ (offsets[j]).2 ∧ (offsets[j]).2 ≤ 1) i

theorem timed_mask_congr (r : Rule) (time : Nat) (center : Point) (a b : Config)
    (agree : agreeWithin (time+1) center a b) :
    readMask center (evolve r time a) = readMask center (evolve r time b) := by
  apply readMask_congr
  intro i
  apply evolve_local
  intro site near
  apply agree
  have offsets := offsets_near i
  simp only [add,Prod.fst,Prod.snd] at near
  omega

theorem fitsTimed_congr (high : Bool) (requests : List TimedRequest) (a b : Config)
    (agree : ∀ site ∈ initialSites requests, a site = b site) :
    FitsTimed high requests a ↔ FitsTimed high requests b := by
  have same (query : TimedRequest) (mem : query ∈ requests) :
      readMask query.2.1 (evolve (rule high) query.1 a) =
        readMask query.2.1 (evolve (rule high) query.1 b) :=
    timed_mask_congr _ _ _ _ _ (fun site near =>
      agree site ((initialSites_spec requests site).mpr ⟨query,mem,near⟩))
  constructor
  · intro h query mem
    rw [← same query mem]
    exact h query mem
  · intro h query mem
    rw [same query mem]
    exact h query mem

private theorem initialSites_append (left right : List TimedRequest) (site : Point) :
    site ∈ initialSites (left++right) ↔ site ∈ initialSites left ∨ site ∈ initialSites right := by
  simp only [initialSites_spec,List.mem_append]
  constructor
  · rintro ⟨query,li | ri,near⟩
    · exact Or.inl ⟨query,li,near⟩
    · exact Or.inr ⟨query,ri,near⟩
  · rintro (⟨query,li,near⟩ | ⟨query,ri,near⟩)
    · exact ⟨query,Or.inl li,near⟩
    · exact ⟨query,Or.inr ri,near⟩

def Inside (left right : List TimedRequest) : Type :=
  { site : Point // site ∈ initialSites left ∧ site ∈ initialSites right }

def Preimage (high : Bool) (requests : List TimedRequest) {Port : Type} (site : Port → Point)
    (port : Port → Bool) : Prop :=
  ∃ state, FitsTimed high requests state ∧ ∀ index, state (site index) = port index

abbrev OuterPort (requests : List TimedRequest) (site : Port → Point) : Type :=
  { j : Port // site j ∈ initialSites requests }

/-- Each child receives the values of the shared seam and only those
    exposed coordinates that are in its own causal support. -/
def childSites (requests sibling : List TimedRequest) (site : Port → Point) :
    Inside requests sibling ⊕ OuterPort requests site → Point
  | .inl shared => shared.val
  | .inr exposed => site exposed.val

def childValues {requests sibling : List TimedRequest} {site : Port → Point}
    (inner : Inside requests sibling → Bool) (outer : Port → Bool) :
    Inside requests sibling ⊕ OuterPort requests site → Bool
  | .inl shared => inner shared
  | .inr exposed => outer exposed.val

private theorem childFiber (high : Bool) (requests sibling : List TimedRequest) (site : Port → Point)
    (inner : Inside requests sibling → Bool) (outer : Port → Bool) :
    Preimage high requests (childSites requests sibling site) (childValues inner outer) ↔
      ∃ state, FitsTimed high requests state ∧ (∀ i : Inside requests sibling, state i.val = inner i) ∧
        ∀ j, site j ∈ initialSites requests → state (site j) = outer j := by
  constructor
  · rintro ⟨state,legal,sets⟩
    exact ⟨state,legal,fun i => sets (.inl i),fun j inside => sets (.inr ⟨j,inside⟩)⟩
  · rintro ⟨state,legal,innerOK,outerOK⟩
    refine ⟨state,legal,?_⟩
    rintro (shared | exposed)
    · exact innerOK shared
    · exact outerOK exposed.val exposed.property

/-- All correlations across this composition are assignments on the
    intersection of the two causal supports, at their common initial time. -/
theorem preimage_join (high : Bool) (left right : List TimedRequest) {Port : Type}
    (site : Port → Point) (outer : Port → Bool)
    (supported : ∀ i, site i ∈ initialSites (left++right)) :
    Preimage high (left++right) site outer ↔
      ∃ port : Inside left right → Bool,
        (∃ a, FitsTimed high left a ∧ (∀ i : Inside left right, a i.val = port i) ∧
          ∀ j, site j ∈ initialSites left → a (site j) = outer j) ∧
        (∃ b, FitsTimed high right b ∧ (∀ i : Inside left right, b i.val = port i) ∧
          ∀ j, site j ∈ initialSites right → b (site j) = outer j) := by
  constructor
  · rintro ⟨state,valid,outerOK⟩
    exact ⟨fun index => state index.val,
      ⟨state,fun query mem => valid query (List.mem_append_left _ mem),fun _ => rfl,fun j _ => outerOK j⟩,
      ⟨state,fun query mem => valid query (List.mem_append_right _ mem),fun _ => rfl,fun j _ => outerOK j⟩⟩
  · rintro ⟨port,⟨a,aOK,aPort,aOuter⟩,⟨b,bOK,bPort,bOuter⟩⟩
    let seed : Config := fun site => if (initialSites left).contains site then a site else b site
    have agreeA (site : Point) (inA : site ∈ initialSites left) : seed site = a site := by
      change (initialSites left).contains site = true at inA
      simp [seed,inA]
    have agreeB (site : Point) (inB : site ∈ initialSites right) : seed site = b site := by
      cases h : (initialSites left).contains site
      · simp [seed,h]
      · let index : Inside left right := ⟨site,h,inB⟩
        have matchBits := (aPort index).trans (bPort index).symm
        simpa [seed,h] using matchBits
    have leftOK := (fitsTimed_congr high left seed a agreeA).mpr aOK
    have rightOK := (fitsTimed_congr high right seed b agreeB).mpr bOK
    refine ⟨seed,fun query linked => (List.mem_append.mp linked).elim (leftOK query) (rightOK query),?_⟩
    intro i
    rcases (initialSites_append left right _).mp (supported i) with onLeft | onRight
    · exact (agreeA _ onLeft).trans (aOuter i onLeft)
    · exact (agreeB _ onRight).trans (bOuter i onRight)

theorem preimage_append (high : Bool) (left right : List TimedRequest) :
    (∃ initial, FitsTimed high (left++right) initial) ↔
      ∃ port : Inside left right → Bool,
        Preimage high left Subtype.val port ∧ Preimage high right Subtype.val port := by
  have combine := preimage_join high left right (Port := Empty) Empty.elim Empty.elim (fun i => i.elim)
  constructor
  · rintro ⟨state,fits⟩
    obtain ⟨port,⟨a,aFits,aPort,_⟩,⟨b,bFits,bPort,_⟩⟩ := combine.mp ⟨state,fits,fun i => i.elim⟩
    exact ⟨port,⟨a,aFits,aPort⟩,⟨b,bFits,bPort⟩⟩
  · rintro ⟨port,⟨a,aFits,aPort⟩,⟨b,bFits,bPort⟩⟩
    obtain ⟨state,fits,_⟩ := combine.mpr
      ⟨port,⟨a,aFits,aPort,fun i => i.elim⟩,⟨b,bFits,bPort,fun i => i.elim⟩⟩
    exact ⟨state,fits⟩

def reverseInside {left right : List TimedRequest} (i : Inside right left) : Inside left right :=
  ⟨i.val,i.property.2,i.property.1⟩

/-- Both children expose preimages of the same type as their parent.
    This gives a recursively composable boundary relation. -/
theorem preimage_recursive (high : Bool) (left right : List TimedRequest)
    (site : Port → Point) (outer : Port → Bool)
    (supported : ∀ i, site i ∈ initialSites (left++right)) :
    Preimage high (left++right) site outer ↔
      ∃ shared : Inside left right → Bool,
        Preimage high left (childSites left right site) (childValues shared outer) ∧
        Preimage high right (childSites right left site) (childValues (shared ∘ reverseInside) outer) := by
  rw [preimage_join high left right site outer supported]
  apply exists_congr
  intro shared
  rw [childFiber,childFiber]
  apply and_congr_right'
  constructor
  · rintro ⟨state,fits,seam,ext⟩
    exact ⟨state,fits,fun i => seam (reverseInside i),ext⟩
  · rintro ⟨state,fits,seam,ext⟩
    exact ⟨state,fits,fun i => seam (reverseInside i),ext⟩

def remaining (cut : Nat) (requests : List TimedRequest) : List TimedRequest :=
  requests.map fun q => (q.1-cut,q.2)

theorem fitsTimed_shifted (high : Bool) (cut : Nat) (requests : List TimedRequest) (initial : Config)
    (after : ∀ q ∈ requests, cut ≤ q.1) :
    FitsTimed high requests initial ↔ FitsTimed high (remaining cut requests) (evolve (rule high) cut initial) := by
  constructor
  · intro legal q listed
    obtain ⟨full,here,rfl⟩ := List.mem_map.mp listed
    simp only
    rw [← evolve_add,Nat.add_sub_of_le (after full here)]
    exact legal full here
  · intro legal q listed
    have later := legal (q.1-cut,q.2) (List.mem_map.mpr ⟨q,listed,rfl⟩)
    change representative high (readMask q.2.1 (evolve (rule high) (q.1-cut) (evolve (rule high) cut initial))) =
      q.2.2 at later
    rwa [← evolve_add,Nat.add_sub_of_le (after q listed)] at later

/-- A collection of checks can be split by time, retaining exactly the
    outgoing values on the later checks' backward support at the cut. -/
theorem preimage_time_cut (high : Bool) (cut : Nat) (early late : List TimedRequest)
    (after : ∀ q ∈ late, cut ≤ q.1) :
    (∃ initial, FitsTimed high (early++late) initial) ↔
      ∃ boundary : {p : Point // p ∈ initialSites (remaining cut late)} → Bool,
        (∃ initial, FitsTimed high early initial ∧
          ∀ site, evolve (rule high) cut initial site.val = boundary site) ∧
        Preimage high (remaining cut late) Subtype.val boundary := by
  constructor
  · rintro ⟨initial,valid⟩
    let state := evolve (rule high) cut initial
    have lateOK := (fitsTimed_shifted high cut late initial after).mp
      (fun q mem => valid q (List.mem_append_right _ mem))
    exact ⟨fun site => state site.val,⟨initial,fun q mem => valid q (List.mem_append_left _ mem),fun _ => rfl⟩,
      ⟨state,lateOK,fun _ => rfl⟩⟩
  · rintro ⟨boundary,⟨initial,earlyOK,writes⟩,⟨middle,lateOK,reads⟩⟩
    have actual := (fitsTimed_congr high (remaining cut late) (evolve (rule high) cut initial) middle
      (fun p nearby => (writes ⟨p,nearby⟩).trans (reads ⟨p,nearby⟩).symm)).mpr lateOK
    have full := (fitsTimed_shifted high cut late initial after).mpr actual
    exact ⟨initial,fun q mem => (List.mem_append.mp mem).elim (earlyOK q) (full q)⟩

def SharedCut (left right : List TimedRequest) : List Point :=
  (initialSites left).toList.filter (initialSites right).contains

theorem mem_sharedCut (left right : List TimedRequest) (site : Point) :
    site ∈ SharedCut left right ↔ site ∈ initialSites left ∧ site ∈ initialSites right := by
  simp only [SharedCut,List.mem_filter,Std.TreeSet.mem_toList]
  rfl

theorem sharedCut_left (left right : List TimedRequest) :
    (SharedCut left right).length ≤ (initialSites left).size := by
  simpa only [SharedCut,Std.TreeSet.length_toList] using
    (List.length_filter_le (initialSites right).contains (initialSites left).toList)

theorem sharedCut_right (left right : List TimedRequest) :
    (SharedCut left right).length ≤ (initialSites right).size := by
  rw [← Std.TreeSet.length_toList]
  apply nodup_length_of_subset
  · apply List.Pairwise.filter
    exact (Std.TreeSet.distinct_toList (t := initialSites left)).imp
      (fun different equal => different (Std.compare_eq_iff_eq.mpr equal))
  · intro site present
    exact Std.TreeSet.mem_toList.mpr ((mem_sharedCut left right site).mp present).2

end CVLab.StencilCompletion
