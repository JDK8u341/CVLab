import CVLab.FrontSixthManyExactOne

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.ExactOne

open Universal (RightZero locate)
open FrontStream (span)

variable {z : Nat}

/-- Face i uses exactly the three other variable identities. -/
def tetraFace (i : Fin 4) : Clause 4 :=
  (#v[⟨1,2,3⟩,⟨0,2,3⟩,⟨0,1,3⟩,⟨0,1,2⟩] : Vector (Clause 4) 4)[i.val]

def tetra : List (Clause 4) := (List.finRange 4).map tetraFace

def tetraRequests : List (Request 4) := tetra.map Clause.request

theorem tetra_length : tetra.length = 4 ∧ tetraRequests.length = 4 := by
  simp [tetraRequests,tetra]

theorem tetra_distinct (i : Fin 4) :
    let c := tetraFace i
    c.i ≠ c.j ∧ c.i ≠ c.k ∧ c.j ≠ c.k ∧ c.i ≠ i ∧ c.j ≠ i ∧ c.k ≠ i := by
  revert i
  decide +kernel

theorem tetra_mem (i : Fin 4) : tetraFace i ∈ tetra :=
  List.mem_map.mpr ⟨i,mem_finRange _,rfl⟩

/-- Each variable occurs in three clauses, so the sum of the four
    required unit counts would be a multiple of three. -/
theorem tetra_unsat (b : Fin 4 → Bool) : ¬ Satisfies tetra b := by
  intro ok
  have a : (b 1).toNat + (b 2).toNat + (b 3).toNat = 1 := ok _ (tetra_mem 0)
  have c : (b 0).toNat + (b 2).toNat + (b 3).toNat = 1 := ok _ (tetra_mem 1)
  have d : (b 0).toNat + (b 1).toNat + (b 3).toNat = 1 := ok _ (tetra_mem 2)
  have e : (b 0).toNat + (b 1).toNat + (b 2).toNat = 1 := ok _ (tetra_mem 3)
  have impossible : 3*((b 0).toNat + (b 1).toNat + (b 2).toNat + (b 3).toNat) = 4 := by omega
  omega

theorem tetra_failed (len : locate z = 8) : ¬ Feasible tetraRequests (fun _ => z) := by
  rintro ⟨x,ok⟩
  exact tetra_unsat (bits x) (extract len ok)

/-- Assign width nine to i and width eight to all others. This
    violates exactly the face that omits i. -/
def tetraBit (i j : Fin 4) : Bool := decide (i = j)

theorem tetra_choice (i j : Fin 4) : (tetraFace j).TrueAt (tetraBit i) ↔ i ≠ j := by
  unfold Clause.TrueAt
  revert i j
  decide +kernel

theorem tetra_hit (zero : RightZero z) (len : locate z = 8) (i j : Fin 4) :
    (tetraFace j).request.holds (inputs z (tetraBit i)) ↔ i ≠ j := by
  rw [holds,width zero len,width zero len,width zero len,← tetra_choice,Clause.TrueAt]
  omega

theorem tetra_request_mem (r : Request 4) :
    r ∈ tetraRequests ↔ ∃ i, (tetraFace i).request = r := by
  simp only [tetraRequests,tetra,List.map_map,List.mem_map,Function.comp_apply,mem_finRange,true_and]

theorem tetra_unique_requests : tetraRequests.Nodup := by
  obtain ⟨z,zero,len⟩ := Universal.rightZero_eight
  rw [tetraRequests,tetra,List.map_map]
  apply List.pairwise_map.mpr
  apply (finRange_distinct 4).imp
  intro i j different eq
  change (tetraFace i).request = (tetraFace j).request at eq
  have hit := (tetra_hit zero len i j).mpr different
  rw [← eq] at hit
  exact (tetra_hit zero len i i).mp hit rfl

theorem tetra_nodup : tetra.Nodup := by
  have p : (tetra.map Clause.request).Nodup := tetra_unique_requests
  exact (List.pairwise_map.mp p).imp (fun ne eq => ne (congrArg Clause.request eq))

/-- The same four physical inputs work for the entire subfamily
    as long as a single face is missing, including repeated clauses. -/
theorem tetra_witness (zero : RightZero z) (len : locate z = 8)
    (rs : List (Request 4)) (included : rs ⊆ tetraRequests) (i : Fin 4)
    (miss : (tetraFace i).request ∉ rs) :
    Joint rs (fun _ => z) (inputs z (tetraBit i)) := by
  refine ⟨materialize_code _ _,?_⟩
  intro r mem
  obtain ⟨j,rfl⟩ := (tetra_request_mem r).mp (included mem)
  exact (tetra_hit zero len i j).mpr (fun eq => miss (eq.symm ▸ mem))

theorem tetra_feasible_iff (zero : RightZero z) (len : locate z = 8)
    (rs : List (Request 4)) (included : rs ⊆ tetraRequests) :
    Feasible rs (fun _ => z) ↔ ¬ tetraRequests ⊆ rs := by
  constructor
  · rintro ⟨x,ok⟩ all
    exact tetra_failed len ⟨x,ok.1,fun r mem => ok.2 r (all mem)⟩
  intro missing
  have absent : ∃ i : Fin 4, (tetraFace i).request ∉ rs := by
    apply Classical.byContradiction
    intro every
    apply missing
    intro r mem
    obtain ⟨i,rfl⟩ := (tetra_request_mem r).mp mem
    exact Classical.byContradiction (fun h => every ⟨i,h⟩)
  obtain ⟨i,miss⟩ := absent
  exact ⟨_,tetra_witness zero len rs included i miss⟩

theorem tetra_small (zero : RightZero z) (len : locate z = 8)
    (rs : List (Request 4)) (included : rs ⊆ tetraRequests) (small : rs.length ≤ 3) :
    Feasible rs (fun _ => z) := by
  classical
  apply (tetra_feasible_iff zero len rs included).mpr
  intro all
  have bound := nodup_length_of_subset _ rs tetra_unique_requests (fun _ h => all h)
  rw [tetra_length.2] at bound
  omega

theorem tetra_lower (zero : RightZero z) (len : locate z = 8) :
    ¬ Feasible (tetra.map Clause.request) (fun _ => z) ∧
    ∀ cs : List (Clause 4), cs ⊆ tetra → cs.length ≤ 3 →
      Feasible (cs.map Clause.request) (fun _ => z) := by
  refine ⟨tetra_failed len,?_⟩
  intro cs sub small
  apply tetra_small zero len _ _ (by rw [List.length_map]; exact small)
  intro r mem
  obtain ⟨c,member,rfl⟩ := List.mem_map.mp mem
  exact List.mem_map.mpr ⟨c,sub member,rfl⟩

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.ExactOne
