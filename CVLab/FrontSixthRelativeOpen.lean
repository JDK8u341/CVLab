import CVLab.FrontSixthDenseAlgebra

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Open

open FrontFifth.History.ShortTail (profileNumber profileByNumber profileByNumber_number)

/-- A full live run or a tip can still depend on the incoming history. -/
def IsOpen (w : Nat) : Form → Prop
  | .run n => n = w
  | .tip _ _ => True
  | .reset _ _ => False

instance (w : Nat) (f : Form) : Decidable (IsOpen w f) := by
  cases f <;> unfold IsOpen <;> infer_instance

def size (w : Nat) := 1 + Dense.size w .tip

/-- Number of open forms at widths strictly below M. -/
def total (M : Nat) : Nat :=
  if M ≤ 7 then M+M*(M-1)*(M+1)/6 else 63+29*(M-7)

theorem total_zero : total 0 = 0 := rfl

theorem total_large {M : Nat} (large : 7 ≤ M) : total M = 63+29*(M-7) := by
  rcases Nat.eq_or_lt_of_le large with eq | lt
  · subst M; rfl
  · exact if_neg (by omega)

theorem total_succ (w : Nat) : total (w+1) = total w + size w := by
  by_cases small : w < 7
  · have check : ∀ i : Fin 7, total (i.val+1) = total i.val + size i.val := by decide +kernel
    exact check ⟨w,small⟩
  · rw [total_large (by omega),total_large (by omega)]
    simp only [size,Dense.size,Nat.min_eq_right (by omega : 7 ≤ w)]
    omega

theorem total_mono {w v : Nat} (le : w ≤ v) : total w ≤ total v := by
  induction le with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [total_succ]; exact Nat.le_trans ih (Nat.le_add_right _ _)

private def tag : Form → Nat
  | .tip _ s => 1+(profileNumber s).val
  | _ => 0

/-- In each width interval the all-live form comes first, followed by
    the admissible initial segment of the triangular profile numbering. -/
def rank (a : Word) : Nat := total a.width + tag a.form

private theorem tag_lt (valid : f.Valid w) (opened : IsOpen w f) : tag f < size w := by
  cases f with
  | tip m s =>
    have eq : (profileNumber s).val < Dense.size w .tip := (Dense.slot_valid _ valid).2
    exact Nat.add_lt_add_left eq 1
  | run => simp only [tag,size]; omega
  | reset => exact False.elim opened

theorem rank_lt (a : Word) (fits : a.width < M) (ok : IsOpen a.width a.form) :
    rank a < total M := by
  apply Nat.lt_of_lt_of_le _ (total_mono (w := a.width+1) fits)
  rw [rank,total_succ]
  exact Nat.add_lt_add_left (tag_lt (f := a.form) a.valid ok) _

/-- Seven small intervals, then fixed-size intervals of length 29. -/
private def widthOf (z : Nat) : Nat :=
  if 63 ≤ z then 7+(z-63)/29
  else if z < 7 then
    if z < 3 then if z < 1 then 0 else 1 else 2
  else if z < 25 then
    if z < 14 then 3 else 4
  else if z < 41 then 5 else 6

private theorem widthOf_bounds (z : Nat) :
    total (widthOf z) ≤ z ∧ z < total (widthOf z) + size (widthOf z) := by
  rw [← total_succ]
  by_cases large : 63 ≤ z
  · have eq : widthOf z = 7+(z-63)/29 := if_pos large
    rw [eq,total_large (by omega),total_large (by omega)]
    omega
  · have table : ∀ i : Fin 63,
        total (widthOf i.val) ≤ i.val ∧ i.val < total (widthOf i.val+1) := by decide +kernel
    exact table ⟨z,by omega⟩

private def select (w j : Nat) : Form :=
  if j = 0 then .run w else Dense.realize w (.tip,j-1)

private theorem select_spec (lt : j < size w) :
    (select w j).Valid w ∧ IsOpen w (select w j) ∧ tag (select w j) = j := by
  rw [select]
  split
  · rename_i zero
    exact ⟨⟨Nat.le_refl _,.inr rfl⟩,rfl,zero.symm⟩
  · have bound : j-1 < Dense.size w .tip := by unfold size at lt; omega
    obtain ⟨ok,eq⟩ := Dense.realize_valid (width := w) (.tip,j-1)
      ⟨by simp [Dense.tracks],bound⟩
    refine ⟨ok,True.intro,?_⟩
    simp only [Dense.realize,tag]
    simp only [Dense.realize,Dense.slot,Prod.mk.injEq,true_and] at eq
    omega

/-- Decode any natural number directly. No width cap or track scan is required. -/
def get (z : Nat) : Word :=
  let w := widthOf z
  let j := z-total w
  let f := select w j
  have ok : f.Valid w := (select_spec (w := w) (j := j)
    (by have := widthOf_bounds z; dsimp only [j,w]; omega)).1
  ⟨w,⟨number f,number_bound _ ok⟩,by rw [unpack_number _ ok]; exact ok⟩

private theorem get_spec (z : Nat) :
    IsOpen (get z).width (get z).form ∧ rank (get z) = z := by
  let w := widthOf z
  let j := z-total w
  obtain ⟨lo,hi⟩ := widthOf_bounds z
  obtain ⟨ok,opened,idx⟩ := select_spec (w := w) (j := j) (by dsimp only [j,w]; omega)
  have eq : (get z).form = select w j := unpack_number (select w j) ok
  rw [rank,eq,idx]
  exact ⟨opened,Nat.add_sub_of_le lo⟩

theorem get_open (z : Nat) : IsOpen (get z).width (get z).form := (get_spec z).1

theorem get_lt (small : z < total M) : (get z).width < M := by
  change widthOf z < M
  exact Nat.lt_of_not_ge fun h => (Nat.not_le.mpr small)
    (Nat.le_trans (total_mono h) (widthOf_bounds z).1)

theorem rank_get (z : Nat) : rank (get z) = z := (get_spec z).2

private theorem tag_unique (ok : f.Valid w) (valid : g.Valid w)
    (left : IsOpen w f) (right : IsOpen w g) (eq : tag f = tag g) : f = g := by
  cases f <;> cases g <;> simp only [IsOpen,Form.Valid,tag] at ok valid left right eq
  all_goals first | contradiction | skip
  · rw [left,right]
  · omega
  · omega
  · rename_i m s n u
    have same : s = u := by
      rw [← profileByNumber_number s,← profileByNumber_number u]
      exact congrArg profileByNumber (Fin.ext (by omega))
    subst u
    rw [show m = n by omega]

theorem word_ext {a b : Word} (eq : a.width = b.width) (same : a.form = b.form) :
    a = b := by
  obtain ⟨w,i,_⟩ := a
  obtain ⟨v,j,_⟩ := b
  change w = v at eq
  subst v
  have codes := congrArg number same
  change number (unpack w i.val) = number (unpack w j.val) at codes
  rw [number_unpack,number_unpack] at codes
  cases Fin.ext codes
  rfl

theorem rank_injective {a b : Word} (left : IsOpen a.width a.form)
    (right : IsOpen b.width b.form) (eq : rank a = rank b) : a = b := by
  have len : a.width = b.width := by
    by_cases lt : a.width < b.width
    · have h := rank_lt a lt left
      rw [eq,rank] at h
      omega
    by_cases gt : b.width < a.width
    · have h := rank_lt b gt right
      rw [← eq,rank] at h
      omega
    omega
  apply word_ext len
  rw [rank,rank,← len] at eq
  rw [← len] at right
  exact tag_unique a.valid (len.symm ▸ (show b.form.Valid b.width from b.valid))
    left right (Nat.add_left_cancel eq)

theorem get_rank (a : Word) (ok : IsOpen a.width a.form) : get (rank a) = a :=
  rank_injective (get_open _) ok (rank_get _)

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Open
