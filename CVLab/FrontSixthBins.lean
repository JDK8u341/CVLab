import Std

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Bins

variable {α : Type} (size : α → Nat)

/-- Concatenate the intervals in list order. Empty intervals are allowed. -/
def total (xs : List α) : Nat := (xs.map size).sum

theorem total_nil : total size [] = 0 := rfl

theorem total_cons (a : α) (xs : List α) : total size (a :: xs) = size a + total size xs := by
  simp only [total,List.map_cons,List.sum_cons]

/-- Skip entire bins until the requested key. The value for an absent key
    is outside the interval of valid ranks. -/
@[nospecialize] def rank [DecidableEq α] (xs : List α) (a : α) (i : Nat) : Nat :=
  match xs with
  | [] => i
  | b :: rest => if a = b then i else size b + rank rest a i

/-- The loop consumes one key at a time, even for a bin of size zero.
    The fallback is unreachable at every valid rank. -/
def get [Inhabited α] (xs : List α) (n : Nat) : α × Nat :=
  match xs with
  | [] => (default,0)
  | b :: rest =>
    let width := size b
    if n < width then (b,n) else get rest (n-width)

theorem rank_lt [DecidableEq α] (xs : List α) {a : α} {i : Nat}
    (distinct : xs.Nodup) (mem : a ∈ xs) (inside : i < size a) :
    rank size xs a i < total size xs := by
  induction xs with
  | nil => contradiction
  | cons b rest ih =>
    rw [rank,total_cons]
    split
    · subst b
      exact Nat.lt_of_lt_of_le inside (Nat.le_add_right _ _)
    · rename_i different
      have found := (List.mem_cons.mp mem).resolve_left different
      exact Nat.add_lt_add_left (ih (List.nodup_cons.mp distinct).2 found) _

theorem get_rank [DecidableEq α] [Inhabited α] (xs : List α) {a : α} {i : Nat}
    (distinct : xs.Nodup) (mem : a ∈ xs) (inside : i < size a) :
    get size xs (rank size xs a i) = (a,i) := by
  induction xs with
  | nil => contradiction
  | cons b rest ih =>
    by_cases same : a = b
    · subst b
      simp only [rank,if_true,get,if_pos inside]
    · have found := (List.mem_cons.mp mem).resolve_left same
      simp only [rank,if_neg same,get,if_neg (Nat.not_lt.mpr (Nat.le_add_right _ _)),
        Nat.add_sub_cancel_left]
      exact ih (List.nodup_cons.mp distinct).2 found

theorem get_valid [Inhabited α] (xs : List α) {n : Nat}
    (distinct : xs.Nodup) (lt : n < total size xs) :
    (get size xs n).1 ∈ xs ∧ (get size xs n).2 < size (get size xs n).1 := by
  induction xs generalizing n with
  | nil => rw [total_nil] at lt; omega
  | cons b rest ih =>
    rw [total_cons] at lt
    by_cases hit : n < size b
    · simp [get,hit]
    · have found := ih (n := n-size b) (List.nodup_cons.mp distinct).2 (by omega)
      simp only [get,if_neg hit]
      exact ⟨List.mem_cons_of_mem _ found.1,found.2⟩

theorem rank_get [DecidableEq α] [Inhabited α] (xs : List α) {n : Nat}
    (distinct : xs.Nodup) (lt : n < total size xs) :
    rank size xs (get size xs n).1 (get size xs n).2 = n := by
  induction xs generalizing n with
  | nil => rw [total_nil] at lt; omega
  | cons b rest ih =>
    rw [total_cons] at lt
    by_cases hit : n < size b
    · simp only [get,if_pos hit,rank,if_true]
    · obtain ⟨absent,tail⟩ := List.nodup_cons.mp distinct
      have next : n-size b < total size rest := by omega
      have different : (get size rest (n-size b)).1 ≠ b := by
        intro equal
        exact absent (equal ▸ (get_valid size rest tail next).1)
      simp only [get,if_neg hit,rank,if_neg different,ih tail next]
      omega

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Bins
