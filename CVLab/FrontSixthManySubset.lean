import CVLab.FrontSixthManyBinary
import CVLab.FrontSixthManyWeighted
import CVLab.FrontSixthManyWitness

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.SubsetSum

open FrontStream (span)
open Universal (RightZero locate)

variable {n z : Nat}

def weight (w : Fin n → Nat) (b : Fin n → Bool) :=
  ((List.finRange n).map (fun i => w i * (b i).toNat)).sum

def total (w : Fin n → Nat) := ((List.finRange n).map w).sum

def padded (w : Fin n → Nat) : Fin (n+n) → Nat :=
  Fin.addCases (motive := fun _ => Nat) w (fun _ => 0)

/-- One additional diagram checks the selected weight. The guard diagrams
    share the same variable identities, including with this last diagram. -/
def check (w : Fin n → Nat) (t : Nat) := weighted (padded w) (8*total w + t)

def instanceFor (w : Fin n → Nat) (t : Nat) := check w t :: Binary.requests n

theorem request_count (w : Fin n → Nat) (t : Nat) : (instanceFor w t).length = n+1 := by
  rw [instanceFor,List.length_cons,Binary.length]

theorem split_indices (n : Nat) :
    List.finRange (n+n) = (List.finRange n).map Binary.first ++ (List.finRange n).map Binary.second := by
  apply List.ext_getElem
  · simp
  intro i hl hr
  by_cases lo : i < n
  · rw [List.getElem_append_left (by simpa),List.getElem_map,List.getElem_finRange,
      List.getElem_finRange]
    rfl
  · rw [List.getElem_append_right (by simp; omega),List.getElem_map,List.getElem_finRange,
      List.getElem_finRange]
    apply Fin.ext
    change i = n + (i - ((List.finRange n).map Binary.first).length)
    simp
    omega

theorem sum_zeros (xs : List Nat) (m : Nat) :
    (xs ++ List.replicate m 0).sum = xs.sum := by
  induction xs with
  | nil => simp [List.sum_replicate_nat]
  | cons i xs ih => simp [ih]

theorem selected_sum (w : Fin n → Nat) (x : Fin (n+n) → Nat) :
    ((List.finRange (n+n)).map (fun i => padded w i*x i)).sum =
      ((List.finRange n).map (fun i => w i * x (Binary.first i))).sum := by
  rw [split_indices,List.map_append]
  simp only [List.map_map,Function.comp_def,padded,Binary.first,Binary.second,Fin.addCases_left,
    Fin.addCases_right,Nat.zero_mul,List.map_const',sum_zeros]

private theorem distribute (w : Fin n → Nat) (bits : Fin n → Bool) (indices : List (Fin n)) :
    (indices.map (fun i => w i * (8+(bits i).toNat))).sum =
      8*(indices.map w).sum + (indices.map (fun i => w i*(bits i).toNat)).sum := by
  induction indices with
  | nil => simp
  | cons i xs ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [ih,Nat.mul_add,Nat.mul_add]
    omega

theorem check_iff (w : Fin n → Nat) (t : Nat) (x : Fin (n+n) → Input) (b : Fin n → Bool)
    (widths : ∀ i, span (x (Binary.first i)) = 8 + (b i).toNat) :
    (check w t).holds x ↔ weight w b = t := by
  rw [check,weighted_iff,selected_sum w (fun i => span (x i))]
  simp only [widths,distribute,weight,total,Nat.add_left_cancel_iff]

theorem decode (len : locate z = 8) {x : Fin (n+n) → Input} {w : Fin n → Nat} {t : Nat}
    (ok : Joint (instanceFor w t) (fun _ => z) x) : weight w (Binary.bits x) = t := by
  have guards : Joint (Binary.requests n) (fun _ => z) x :=
    ⟨ok.1,fun r mem => ok.2 r (List.mem_cons_of_mem _ mem)⟩
  exact (check_iff w t x (Binary.bits x) (Binary.extract len guards)).mp
    (ok.2 _ List.mem_cons_self)

theorem encode (zero : RightZero z) (len : locate z = 8) {w : Fin n → Nat} {b : Fin n → Bool}
    (hit : weight w b = t) :
    Joint (instanceFor w t) (fun _ => z) (Binary.assignment z b) := by
  have ok := Binary.assignment_joint zero len b
  refine ⟨ok.1,fun r mem => ?_⟩
  rcases List.mem_cons.mp mem with rfl | present
  · exact (check_iff w t _ b (fun i => (Binary.assignment_width len b i).1)).mpr hit
  · exact ok.2 _ present

theorem reduction (zero : RightZero z) (len : locate z = 8) (w : Fin n → Nat) (t : Nat) :
    Feasible (instanceFor w t) (fun _ => z) ↔ ∃ b, weight w b = t := by
  exact ⟨fun ⟨_,ok⟩ => ⟨_,decode len ok⟩,fun ⟨b,hit⟩ => ⟨_,encode zero len hit⟩⟩

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.SubsetSum
