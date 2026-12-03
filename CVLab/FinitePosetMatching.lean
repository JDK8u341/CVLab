import CVLab.FiniteBipartiteCover

namespace CVLab.BipartiteAugmentation

variable {n : Nat} {g : Graph n}

/-- The edge test represents the strict order of the candidate vertices. -/
structure StrictOrder (g : Graph n) : Prop where
  irrefl : ∀ v ∈ g.vertices, g.edge v v = false
  trans : ∀ {a b c}, g.edge a b = true → g.edge b c = true → g.edge a c = true

private def outgoing (g : Graph n) (v : Fin n) : List (Fin n) := g.vertices.filter (g.edge v)

private def incoming (g : Graph n) (v : Fin n) : List (Fin n) := g.vertices.filter fun i => g.edge i v

private theorem outgoing_lt (strict : StrictOrder g) {v : Fin n} (member : v ∈ g.vertices) :
    (outgoing g v).length < g.vertices.length := by
  have fresh : v ∉ outgoing g v := by simp [outgoing,strict.irrefl v member]
  have subset : ∀ i ∈ v :: outgoing g v, i ∈ g.vertices := by
    intro i listed
    rcases List.mem_cons.mp listed with rfl | later
    · exact member
    · exact (List.mem_filter.mp later).1
  have fit := nodup_length_of_subset _ _ (List.nodup_cons.mpr ⟨fresh,g.distinct.filter _⟩) subset
  simpa only [List.length_cons] using fit

private theorem outgoing_decreases (strict : StrictOrder g) {a b : Fin n}
    (bIn : b ∈ g.vertices) (edge : g.edge a b = true) :
    (outgoing g b).length < (outgoing g a).length := by
  have fresh : b ∉ outgoing g b := by simp [outgoing,strict.irrefl b bIn]
  have subset : ∀ i ∈ b :: outgoing g b, i ∈ outgoing g a := by
    intro i listed
    rcases List.mem_cons.mp listed with rfl | later
    · exact List.mem_filter.mpr ⟨bIn,edge⟩
    · obtain ⟨within,h⟩ := List.mem_filter.mp later
      exact List.mem_filter.mpr ⟨within,strict.trans edge h⟩
  have fit := nodup_length_of_subset _ _ (List.nodup_cons.mpr ⟨fresh,g.distinct.filter _⟩) subset
  simpa only [List.length_cons] using fit

private theorem incoming_decreases (strict : StrictOrder g) {a b : Fin n}
    (aIn : a ∈ g.vertices) (edge : g.edge a b = true) :
    (incoming g a).length < (incoming g b).length := by
  have fresh : a ∉ incoming g a := by simp [incoming,strict.irrefl a aIn]
  have subset : ∀ i ∈ a :: incoming g a, i ∈ incoming g b := by
    intro i listed
    rcases List.mem_cons.mp listed with rfl | earlier
    · exact List.mem_filter.mpr ⟨aIn,edge⟩
    · obtain ⟨within,h⟩ := List.mem_filter.mp earlier
      exact List.mem_filter.mpr ⟨within,strict.trans h edge⟩
  have fit := nodup_length_of_subset _ _ (List.nodup_cons.mpr ⟨fresh,g.distinct.filter _⟩) subset
  simpa only [List.length_cons] using fit

private def chainFrom (m : Matching g) (v : Fin n) : Nat → List (Fin n)
  | 0 => []
  | fuel+1 => v :: ((m.next v).elim [] (fun w => chainFrom m w fuel))

private theorem chain_members (m : Matching g) (strict : StrictOrder g) (v : Fin n) (fuel : Nat)
    (x : Fin n) (used : x ∈ chainFrom m v fuel) : x = v ∨ g.edge v x = true := by
  induction fuel generalizing v with
  | zero => simp [chainFrom] at used
  | succ fuel ih =>
    rw [chainFrom] at used
    rcases List.mem_cons.mp used with rfl | later
    · exact .inl rfl
    · cases step : m.next v with
      | none => simp [step] at later
      | some w =>
        have link := (m.sound w v ((m.next_some v w).mp step)).2.2
        rw [step] at later
        rcases ih w later with rfl | after
        · exact .inr link
        · exact .inr (strict.trans link after)

private theorem chain_ordered (m : Matching g) (strict : StrictOrder g) (v : Fin n) (fuel : Nat) :
    (chainFrom m v fuel).Pairwise (fun a b => g.edge a b = true) := by
  induction fuel generalizing v with
  | zero => exact .nil
  | succ fuel ih =>
    cases step : m.next v with
    | none => simp [chainFrom,step]
    | some w =>
      rw [chainFrom,step]
      have link := (m.sound w v ((m.next_some v w).mp step)).2.2
      refine List.pairwise_cons.mpr ⟨?_,ih w⟩
      intro x listed
      rcases chain_members m strict w fuel x listed with rfl | after
      · exact link
      · exact strict.trans link after

private theorem chain_forward (m : Matching g) (strict : StrictOrder g) (v : Fin n) (fuel : Nat)
    (enough : (outgoing g v).length < fuel) {a b : Fin n} (used : a ∈ chainFrom m v fuel)
    (matched : m.owner b = some a) : b ∈ chainFrom m v fuel := by
  induction fuel generalizing v with
  | zero => omega
  | succ fuel ih =>
    rw [chainFrom] at used ⊢
    rcases List.mem_cons.mp used with rfl | later
    · have someNext := (m.next_some a b).mpr matched
      have details := m.sound b a matched
      have decreases := outgoing_decreases strict details.1 details.2.2
      have positive : 0 < fuel := by omega
      rw [someNext]
      cases fuel with
      | zero => omega
      | succ tail => simp [chainFrom]
    · apply List.mem_cons_of_mem
      cases step : m.next v with
      | none => simp [step] at later
      | some w =>
        have details := m.sound w v ((m.next_some v w).mp step)
        have decreases := outgoing_decreases strict details.1 details.2.2
        rw [step] at later
        exact ih w (by omega) later

private def starts (m : Matching g) : List (Fin n) :=
  g.vertices.filter (fun v => !(m.owner v).isSome)

private theorem starts_count (m : Matching g) : (starts m).length = g.vertices.length-m.used := by
  have count := length_partition g.vertices (fun v => (m.owner v).isSome)
  change m.used + (starts m).length = g.vertices.length at count
  omega

def Matching.chains (m : Matching g) : List (List (Fin n)) :=
  (starts m).map (fun v => chainFrom m v g.vertices.length)

theorem Matching.chains_count (m : Matching g) : m.chains.length = g.vertices.length-m.used := by
  rw [chains,List.length_map,starts_count]

theorem Matching.chains_ordered (m : Matching g) (strict : StrictOrder g) :
    ∀ chain ∈ m.chains, chain.Pairwise (fun a b => g.edge a b = true) := by
  intro chain mem
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp mem
  exact chain_ordered m strict v _

private theorem covered_from_start (m : Matching g) (strict : StrictOrder g) (v : Fin n) (vIn : v ∈ g.vertices) :
    ∃ start ∈ starts m, v ∈ chainFrom m start g.vertices.length := by
  cases owner : m.owner v with
  | none =>
    have nonempty : 0 < g.vertices.length := List.length_pos_of_mem vIn
    exact ⟨v,List.mem_filter.mpr ⟨vIn,by simp [owner]⟩,by
      cases h : g.vertices.length with
      | zero => omega
      | succ => simp [chainFrom]⟩
  | some a =>
    have details := m.sound v a owner
    obtain ⟨start,root,earlier⟩ := covered_from_start m strict a details.2.1
    exact ⟨start,root,chain_forward m strict start _
      (outgoing_lt strict (List.mem_filter.mp root).1) earlier owner⟩
termination_by (incoming g v).length
decreasing_by exact incoming_decreases strict details.2.1 details.2.2

theorem Matching.chains_cover (m : Matching g) (strict : StrictOrder g) :
    ∀ v ∈ g.vertices, ∃ chain ∈ m.chains, v ∈ chain := by
  intro v listed
  obtain ⟨root,isStart,reached⟩ := covered_from_start m strict v listed
  exact ⟨_,List.mem_map_of_mem isStart,reached⟩

def Saturated.antichain (m : Matching g) (s : Saturated m) : List (Fin n) :=
  s.seen.filter fun i => !(s.right m).contains i

theorem Saturated.antichain_distinct (m : Matching g) (s : Saturated m) : (s.antichain m).Nodup :=
  s.distinct.filter _

theorem Saturated.antichain_inside (m : Matching g) (s : Saturated m) {i : Fin n} (used : i ∈ s.antichain m) :
    i ∈ g.vertices := s.inside i (List.mem_filter.mp used).1

theorem Saturated.antichain_unordered (m : Matching g) (s : Saturated m) {a b : Fin n}
    (leftIn : a ∈ s.antichain m) (rightIn : b ∈ s.antichain m) : g.edge a b = false := by
  have noRight : b ∉ s.right m := by
    simpa [List.contains_iff_mem] using (List.mem_filter.mp rightIn).2
  apply Bool.eq_false_iff.mpr
  intro hit
  exact noRight ((s.left_right_cover m (s.antichain_inside m rightIn) hit).resolve_left
    (fun absent => absent (List.mem_filter.mp leftIn).1))

private theorem right_subset_seen (m : Matching g) (s : Saturated m) (strict : StrictOrder g) {r : Fin n}
    (got : r ∈ s.right m) : r ∈ s.seen := by
  obtain ⟨listed,l,reached,link⟩ := (s.mem_right m r).mp got
  cases result : m.leftFree r with
  | true => exact s.roots r listed result
  | false =>
    obtain ⟨p,pIn,owns⟩ := (m.exists_owner_iff r).mpr result
    have rToP := (m.sound p r owns).2.2
    have reachesP := (s.mem_right m p).mpr ⟨pIn,l,reached,strict.trans link rToP⟩
    exact (s.right_owner m owns).mp reachesP

theorem Saturated.antichain_count (m : Matching g) (s : Saturated m) (strict : StrictOrder g) :
    (s.antichain m).length = m.chains.length := by
  have reached := s.left_right_count m
  have cardinal := length_partition s.seen (fun v => (s.right m).contains v)
  have count : (s.seen.filter (fun v => (s.right m).contains v)).length = (s.right m).length := by
    apply lengths_equal (s.distinct.filter _) (g.distinct.filter _)
    intro v
    simp only [List.mem_filter,List.contains_iff_mem]
    exact ⟨fun h => List.mem_filter.mp h.2,fun h =>
      ⟨right_subset_seen m s strict (List.mem_filter.mpr h),List.mem_filter.mpr h⟩⟩
  rw [count] at cardinal
  rw [m.chains_count]
  change (s.seen.filter fun i => !(s.right m).contains i).length = _
  omega

end CVLab.BipartiteAugmentation
