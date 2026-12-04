import Init.Data.Vector.Lemmas
import Init.Data.List.FinRange

namespace CVLab.FiniteReachability

abbrev Matrix (n : Nat) := Vector (Vector Bool n) n

variable {n : Nat}

def Matrix.read (paths : Matrix n) (i j : Fin n) : Bool := (paths.get i).get j

private def predecessors (old : Matrix n) (enter : Vector Bool n) : Vector Bool n :=
  Vector.ofFn fun i => (List.finRange n).any fun j => old.read i j && enter.get j

private def successors (old : Matrix n) (leave : Vector Bool n) : Vector Bool n :=
  Vector.ofFn fun j => (List.finRange n).any fun i => leave.get i && old.read i j

/-- Close the edges to and from a fresh final vertex of a closed relation. -/
def Matrix.append (old : Matrix n) (enter leave : Vector Bool n) : Matrix (n+1) :=
  let into := predecessors old enter
  let out := successors old leave
  Vector.ofFn (Fin.lastCases
    (Vector.ofFn (Fin.lastCases true out.get))
    (fun i => Vector.ofFn (Fin.lastCases (into.get i) (fun j => old.read i j || (into.get i && out.get j)))))

private theorem getOfFn (f : Fin n → α) (i : Fin n) : (Vector.ofFn f).get i = f i := by
  simp [Vector.get]

private theorem memRange (i : Fin n) : i ∈ List.finRange n :=
  List.mem_ofFn.mpr ⟨i,rfl⟩

private theorem predecessors_true (old : Matrix n) (enter : Vector Bool n) (i : Fin n) :
    (predecessors old enter).get i = true ↔ ∃ j, old.read i j = true ∧ enter.get j = true := by
  simp [predecessors,getOfFn,List.any_eq_true,Bool.and_eq_true_iff,memRange]

private theorem successors_true (old : Matrix n) (leave : Vector Bool n) (j : Fin n) :
    (successors old leave).get j = true ↔ ∃ i, leave.get i = true ∧ old.read i j = true := by
  simp [successors,getOfFn,List.any_eq_true,Bool.and_eq_true_iff,memRange]

@[simp] theorem Matrix.append_last (old : Matrix n) (enter leave : Vector Bool n) :
    (old.append enter leave).read (Fin.last n) (Fin.last n) = true := by
  simp [Matrix.append,read,getOfFn]

theorem Matrix.append_in (old : Matrix n) (enter leave : Vector Bool n) (i : Fin n) :
    (old.append enter leave).read i.castSucc (Fin.last n) = true ↔
      ∃ j, old.read i j = true ∧ enter.get j = true := by
  simpa [Matrix.append,read,getOfFn] using predecessors_true old enter i

theorem Matrix.append_out (old : Matrix n) (enter leave : Vector Bool n) (j : Fin n) :
    (old.append enter leave).read (Fin.last n) j.castSucc = true ↔
      ∃ i, leave.get i = true ∧ old.read i j = true := by
  simpa [Matrix.append,read,getOfFn] using successors_true old leave j

theorem Matrix.append_old (old : Matrix n) (enter leave : Vector Bool n) (i j : Fin n) :
    (old.append enter leave).read i.castSucc j.castSucc = true ↔
      old.read i j = true ∨
        (old.append enter leave).read i.castSucc (Fin.last n) = true ∧
        (old.append enter leave).read (Fin.last n) j.castSucc = true := by
  simp [Matrix.append,read,getOfFn,Bool.or_eq_true_iff,Bool.and_eq_true_iff]

theorem Matrix.append_refl (old : Matrix n) (enter leave : Vector Bool n)
    (refl : ∀ i, old.read i i = true) (i : Fin (n+1)) : (old.append enter leave).read i i = true := by
  induction i using Fin.lastCases with
  | last => exact old.append_last enter leave
  | cast i => exact (old.append_old enter leave i i).mpr (.inl (refl i))

theorem Matrix.append_trans (old : Matrix n) (enter leave : Vector Bool n)
    (transitive : ∀ {i j l}, old.read i j = true → old.read j l = true → old.read i l = true)
    {i j l : Fin (n+1)} (ij : (old.append enter leave).read i j = true)
    (jl : (old.append enter leave).read j l = true) : (old.append enter leave).read i l = true := by
  have before {a b : Fin n} (ab : old.read a b = true)
      (last : (old.append enter leave).read b.castSucc (Fin.last n) = true) :
      (old.append enter leave).read a.castSucc (Fin.last n) = true := by
    obtain ⟨c,bc,edge⟩ := (old.append_in enter leave b).mp last
    exact (old.append_in enter leave a).mpr ⟨c,transitive ab bc,edge⟩
  have after {a b : Fin n} (first : (old.append enter leave).read (Fin.last n) a.castSucc = true)
      (ab : old.read a b = true) : (old.append enter leave).read (Fin.last n) b.castSucc = true := by
    obtain ⟨c,edge,ca⟩ := (old.append_out enter leave a).mp first
    exact (old.append_out enter leave b).mpr ⟨c,edge,transitive ca ab⟩
  induction i using Fin.lastCases with
  | last =>
    induction l using Fin.lastCases with
    | last => exact old.append_last enter leave
    | cast l =>
      induction j using Fin.lastCases with
      | last => exact jl
      | cast j =>
        rcases (old.append_old enter leave j l).mp jl with direct | through
        · exact after ij direct
        · exact through.2
  | cast i =>
    induction j using Fin.lastCases with
    | last =>
      induction l using Fin.lastCases with
      | last => exact ij
      | cast l => exact (old.append_old enter leave i l).mpr (.inr ⟨ij,jl⟩)
    | cast j =>
      rcases (old.append_old enter leave i j).mp ij with direct | through
      · induction l using Fin.lastCases with
        | last => exact before direct jl
        | cast l =>
          rcases (old.append_old enter leave j l).mp jl with trail | tail
          · exact (old.append_old enter leave i l).mpr (.inl (transitive direct trail))
          · exact (old.append_old enter leave i l).mpr (.inr ⟨before direct tail.1,tail.2⟩)
      · induction l using Fin.lastCases with
        | last => exact through.1
        | cast l =>
          rcases (old.append_old enter leave j l).mp jl with trail | tail
          · exact (old.append_old enter leave i l).mpr (.inr ⟨through.1,after through.2 trail⟩)
          · exact (old.append_old enter leave i l).mpr (.inr ⟨through.1,tail.2⟩)

/-- With connections in both directions at every old vertex, the new vertex joins all old pairs. -/
theorem Matrix.append_all_old (old : Matrix n) (enter leave : Vector Bool n)
    (refl : ∀ i, old.read i i = true)
    (allEnter : ∀ i, enter.get i = true) (allLeave : ∀ i, leave.get i = true) (i j : Fin n) :
    (old.append enter leave).read i.castSucc j.castSucc = true :=
  (old.append_old enter leave i j).mpr (.inr
    ⟨(old.append_in enter leave i).mpr ⟨i,refl i,allEnter i⟩,
      (old.append_out enter leave j).mpr ⟨j,allLeave j,refl j⟩⟩)

end CVLab.FiniteReachability
