import CVLab.FrontSixthManySubset
import CVLab.FrontSixthManySharp

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many

open FrontStream (span)
open Universal (RightZero locate)

variable {n z : Nat}

/-- Exact number of original requests sufficient to preserve feasibility.
    The subset may contain repetitions, and the bound includes arity zero. -/
theorem local_threshold (n k : Nat) :
    (∀ rs : List (Request n), ∀ z, (∀ sub : List (Request n),
      sub ⊆ rs → sub.length ≤ k → Feasible sub z) → Feasible rs z) ↔ n+1 ≤ k := by
  constructor
  · intro sufficient
    apply Nat.le_of_not_gt
    intro small
    obtain ⟨z,_,_,miss,others⟩ := Sharp.lower n
    apply miss
    exact sufficient (Sharp.requests n) (fun _ => z)
      (fun sub included short => others sub included (by omega))
  · intro le rs z small
    exact (local_iff rs z).mpr (fun sub included short => small sub included (Nat.le_trans short le))

namespace SubsetSum

/-- Pack one decision bit and its complement into two one-bit fields. -/
def payload (b : Fin n → Bool) : Payload (n+n) 1 :=
  Vector.ofFn (Fin.addCases (motive := fun _ => BitVec 1)
    (fun i => BitVec.ofNat 1 (b i).toNat) (fun i => BitVec.ofNat 1 (!b i).toNat))

def inputs (z : Nat) (b : Fin n → Bool) :=
  materialize (fun _ => z) (payload b)

theorem spans (zero : RightZero z) (len : locate z = 8) (b : Fin n → Bool) (i : Fin n) :
    span (inputs z b (Binary.first i)) = 8 + (b i).toNat ∧
    span (inputs z b (Binary.second i)) = 8 + (!b i).toNat := by
  simp only [inputs,materialize_span,widths,payload,Vector.getElem_ofFn,
    Binary.first,Binary.second,Fin.addCases_left,Fin.addCases_right,
    PairMeasure.width,PairMeasure.free,if_pos zero,len]
  let f := fun i => BitVec.ofNat 1 (b i).toNat
  let g := fun i => BitVec.ofNat 1 (!b i).toNat
  change 8 + (Fin.addCases (motive := fun _ => BitVec 1) f g (Fin.castAdd n i)).toNat =
    8 + (b i).toNat ∧ 8 + (Fin.addCases (motive := fun _ => BitVec 1) f g (Fin.natAdd n i)).toNat =
    8 + (!b i).toNat
  rw [Fin.addCases_left,Fin.addCases_right]
  unfold f g
  cases b i <;> decide

theorem roundtrip (zero : RightZero z) (len : locate z = 8) (b : Fin n → Bool) :
    Binary.bits (inputs z b) = b := by
  funext i
  rw [Binary.bits,(spans zero len b i).1]
  cases b i <;> decide

theorem bit_check (zero : RightZero z) (len : locate z = 8) (w : Fin n → Nat) (t : Nat)
    (b : Fin n → Bool) :
    verify (instanceFor w t) (fun _ => z) (payload b) ↔ weight w b = t := by
  rw [verify_iff]
  have guards : Joint (Binary.requests n) (fun _ => z) (inputs z b) := by
    refine (Binary.joint_iff _ _).mpr ⟨materialize_code _ _,fun i => ?_⟩
    rw [(spans zero len b i).1,(spans zero len b i).2]
    cases b i <;> decide
  have chk := check_iff w t (inputs z b) b (fun i => (spans zero len b i).1)
  constructor
  · intro ok
    exact chk.mp (ok.2 _ List.mem_cons_self)
  · intro hit
    refine ⟨guards.1,fun r h => ?_⟩
    rcases List.mem_cons.mp h with rfl | mem
    · exact chk.mpr hit
    · exact guards.2 _ mem

/-- Even with a growing binary target a single bit per slot suffices
    for all yes instances in the image of this reduction. -/
theorem one_bit (zero : RightZero z) (len : locate z = 8) (w : Fin n → Nat) (t : Nat) :
    Feasible (instanceFor w t) (fun _ => z) ↔
      ∃ p : Payload (n+n) 1, (build? (instanceFor w t) (fun _ => z) p).isSome := by
  constructor
  · intro ok
    obtain ⟨b,hit⟩ := (reduction zero len w t).mp ok
    exact ⟨payload b,by rw [build_iff,bit_check zero len]; exact hit⟩
  · rintro ⟨p,ok⟩
    exact ⟨_,(verify_iff _ _ _).mp ((build_iff _ _ _).mp ok)⟩

private theorem costs (w : Fin n → Nat) :
    ((List.finRange (n+n)).map (fun i => weightCost (padded w i))).sum =
      ((List.finRange n).map (fun i => weightCost (w i))).sum := by
  rw [split_indices,List.map_append]
  have nilCost : weightCost 0 = 0 := rfl
  simp only [List.map_map,Function.comp_def,padded,Binary.first,Binary.second,
    Fin.addCases_left,Fin.addCases_right,nilCost,List.map_const',sum_zeros]

theorem diagram_size (w : Fin n → Nat) (t : Nat) :
    (check w t).graph.nodes ≤ 1+((List.finRange n).map (fun i => weightCost (w i))).sum ∧
      (check w t).graph.edges+2 = 2*(check w t).graph.nodes := by
  unfold check
  rw [← costs w]
  exact ⟨weighted_nodes _ _,weighted_edges _ _⟩

end SubsetSum
end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many
