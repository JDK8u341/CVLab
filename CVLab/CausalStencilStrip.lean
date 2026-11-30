import CVLab.CausalStrip
import CVLab.StencilHorizontalTrack

namespace CVLab.StencilCompletion.Strip

abbrev Action := Sum SpacetimeSite TimedRequest

def windowSites (query : TimedRequest) : List SpacetimeSite :=
  (List.finRange 9).map fun i => (query.1,add query.2.1 offsets[i])

def windowClause (high : Bool) (query : TimedRequest) : LocalClause SpacetimeSite where
  sites := windowSites query
  accepts := fun trace => representative high (readMask query.2.1 (layer trace query.1)) == query.2.2
  localCongr := by
    intro a b agrees
    have same : readMask query.2.1 (layer a query.1) = readMask query.2.1 (layer b query.1) := by
      apply readMask_congr
      intro i
      exact agrees _ (List.mem_map.mpr ⟨i,mem_finRange i,rfl⟩)
    simp only [same]

private theorem window_distinct (query : TimedRequest) : (windowSites query).Nodup := by
  apply List.pairwise_map.mpr
  apply (finRange_distinct 9).imp
  intro i j different same
  have x := congrArg (fun p : SpacetimeSite => p.2.1) same
  have y := congrArg (fun p : SpacetimeSite => p.2.2) same
  simp only [add,Prod.snd,Prod.fst] at x y
  have equal : offsets[i] = offsets[j] := Prod.ext (by omega) (by omega)
  exact different ((by decide +kernel : ∀ i j : Fin 9, offsets[i] = offsets[j] → i = j) i j equal)

def owner : Action → Int
  | .inl event => CausalStrip.rank event
  | .inr query => query.2.1.1

def clause (high : Bool) : Action → LocalClause SpacetimeSite
  | .inl event => CausalSeparator.updateClause (rule high) event
  | .inr query => windowClause high query

def observedSites (requests : List TimedRequest) : List SpacetimeSite := requests.flatMap windowSites

private def raw (requests : List TimedRequest) : List Action :=
  (distinctPlanarChecks (observedSites requests)).map Sum.inl ++ requests.map Sum.inr

@[nospecialize] def actions (requests : List TimedRequest) : List Action :=
  ColumnSweep.orderBy owner (raw requests)

private theorem update_mem (requests : List TimedRequest) (event : SpacetimeSite) :
    Sum.inl event ∈ actions requests ↔ event ∈ planarObservationChecks (observedSites requests) := by
  rw [actions,(ColumnSweep.orderBy_perm owner (raw requests)).mem_iff]
  simp [raw,List.mem_map,mem_distinctPlanarChecks]

private theorem window_mem (requests : List TimedRequest) (query : TimedRequest) :
    Sum.inr query ∈ actions requests ↔ query ∈ requests := by
  rw [actions,(ColumnSweep.orderBy_perm owner (raw requests)).mem_iff]
  simp [raw,List.mem_map]

private theorem observed_band (requests : List TimedRequest) (base : Int) (height horizon : Nat)
    (band : ∀ query ∈ requests, CausalStrip.inStrip base height horizon (query.1,query.2.1)) :
    ∀ p ∈ observedSites requests, CausalStrip.inStrip (base-1) (height+2) horizon p := by
  intro p listed
  obtain ⟨q,found,onWindow⟩ := List.mem_flatMap.mp listed
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp onWindow
  obtain ⟨t,lo,hi⟩ := band q found
  have near := offsets_near i
  simp only [CausalStrip.inStrip,add,Prod.fst,Prod.snd] at *
  omega

private theorem locality (high : Bool) (requests : List TimedRequest) (base : Int) (height horizon : Nat)
    (band : ∀ query ∈ requests, CausalStrip.inStrip base height horizon (query.1,query.2.1))
    (a : Action) (listed : a ∈ actions requests) (p : SpacetimeSite) (used : p ∈ (clause high a).sites) :
    p ∈ CausalStrip.column (base-1) (CausalStrip.rank p) (height+2) horizon ∧
      owner a - 1 ≤ CausalStrip.rank p ∧ CausalStrip.rank p ≤ owner a + 1 := by
  cases a with
  | inl event =>
    exact CausalStrip.ancestor_locality (observedSites requests) (base-1) (height+2) horizon
      (observed_band requests base height horizon band) event ((update_mem requests event).mp listed) p used
  | inr query =>
    have inBand := observed_band requests base height horizon band p
      (List.mem_flatMap.mpr ⟨query,(window_mem requests query).mp listed,used⟩)
    have inColumn := CausalStrip.mem_column_of_bounds (base-1) (height+2) horizon p inBand.1 (by have := inBand.2.1; omega)
      (by have := inBand.2.2; omega)
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp used
    have near := offsets_near i
    refine ⟨inColumn,?_⟩
    simp only [owner,CausalStrip.rank,add,Prod.fst,Prod.snd]
    omega

private theorem accepts_exact (high : Bool) (requests : List TimedRequest) :
    (∃ trace, (ColumnSweep.tree (clause high) (actions requests)).accepts trace = true) ↔
      ∃ initial, FitsTimed high requests initial := by
  simp only [ColumnSweep.accepts_iff]
  constructor
  · rintro ⟨trace,good⟩
    have checked : (SpacetimeSystem (rule high)).ValidOn (· ∈ planarObservationChecks (observedSites requests)) trace := by
      intro event present
      exact beq_iff_eq.mp (good (.inl event) ((update_mem requests event).mpr present))
    refine ⟨layer trace 0,?_⟩
    intro query included
    have agreement (p : SpacetimeSite) (used : p ∈ windowSites query) :
        trace p = planarTrace (rule high) (layer trace 0) p :=
      planarObservation_sound _ _ _ checked p (List.mem_flatMap.mpr ⟨query,included,used⟩)
    have accepted := good (.inr query) ((window_mem requests query).mpr included)
    exact beq_iff_eq.mp (((windowClause high query).localCongr _ _ agreement).symm.trans accepted)
  · rintro ⟨initial,realized⟩
    refine ⟨planarTrace (rule high) initial,?_⟩
    intro a included
    cases a with
    | inl event => exact beq_iff_eq.mpr rfl
    | inr query => exact beq_iff_eq.mpr (realized query ((window_mem requests query).mp included))

@[nospecialize] def solve (high : Bool) (base : Int) (height horizon : Nat) (requests : List TimedRequest) : Bool :=
  ColumnSweep.feasible (clause high) (fun x => CausalStrip.column (base-1) x (height+2) horizon) owner
    (actions requests)

theorem solve_exact (high : Bool) (base : Int) (height horizon : Nat) (requests : List TimedRequest)
    (band : ∀ query ∈ requests, CausalStrip.inStrip base height horizon (query.1,query.2.1)) :
    solve high base height horizon requests = true ↔ ∃ initial, FitsTimed high requests initial := by
  rw [solve,ColumnSweep.feasible_exact (clause high) CausalStrip.rank _ owner (actions requests)
        (fun x p => CausalStrip.column_rank (base-1) x (height+2) horizon p)
        (ColumnSweep.orderBy_sorted owner (raw requests)) (locality high requests base height horizon band)]
  exact accepts_exact high requests

theorem width_le (high : Bool) (base : Int) (height horizon : Nat) (requests : List TimedRequest)
    (band : ∀ query ∈ requests, CausalStrip.inStrip base height horizon (query.1,query.2.1)) :
    (ColumnSweep.tree (clause high) (actions requests)).width [] ≤ 3*((horizon+1)*(height+2+horizon)) := by
  apply ColumnSweep.width_le (clause high) CausalStrip.rank owner
    (fun x => CausalStrip.column (base-1) x (height+2) horizon)
  · intro x
    rw [CausalStrip.column_length]
    exact Nat.le_refl _
  · exact ColumnSweep.orderBy_sorted owner (raw requests)
  · exact locality high requests base height horizon band
  · intro a _
    cases a with
    | inl e => exact CausalStrip.Action.distinct (rule high) (.update e)
    | inr q => exact window_distinct q

def horizontalRequests (start y : Int) (extras : List Nat) : List TimedRequest :=
  (horizontalOffsets extras).map fun (i : Nat) => (1,((start+(i : Int)+2,y),258))

/-- The indexed solver accepts arbitrary finite chains built using the
    independently checked horizontal gap certificates. -/
theorem solves_horizontal (high : Bool) (start y : Int) (extras : List Nat) :
    solve high y 1 1 (horizontalRequests start y extras) = true := by
  have band : ∀ q ∈ horizontalRequests start y extras, CausalStrip.inStrip y 1 1 (q.1,q.2.1) := by
    intro q selected
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp selected
    simp only [CausalStrip.inStrip,Prod.fst,Prod.snd]
    omega
  apply (solve_exact high y 1 1 _ band).mpr
  obtain ⟨initial,valid⟩ := horizontalTrack_realized high start y extras
  refine ⟨initial,?_⟩
  intro q seen
  obtain ⟨i,there,rfl⟩ := List.mem_map.mp seen
  exact beq_iff_eq.mp (valid i there)

end CVLab.StencilCompletion.Strip
