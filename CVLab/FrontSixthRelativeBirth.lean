import CVLab.FrontSixthRelativeDelta

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Universal

open Dense (Track tracks tracks_distinct slot slot_valid realize realize_valid)

/-- Minimum width recoverable from a fixed-width dense position. -/
def first (w : Nat) : Track × Nat → Nat
  | (.run,i) => if i = 0 then w else w-i+1
  | (.tip,_) => w
  | (.dark,_) => 8
  | (.flash h _ a,i) => 8*i+a+h.val+2

theorem first_slot (ok : Form.Valid w f) : first w (slot w f) = (keyAt w f).minWidth := by
  cases f with
  | run n =>
    simp only [Form.Valid] at ok
    rw [slot,first,keyAt]
    split <;> split <;> simp only [Key.minWidth] <;> omega
  | tip m s =>
    rw [slot,first,keyAt,Key.minWidth]
    exact Eq.symm ok
  | reset m s =>
    rw [slot,keyAt,Reset.stamp]
    cases Reset.index s.1 m with
    | none => rfl
    | some pair => cases pair; rfl

/-- At its first width a flash track has one new member. Its full
    batch index can be recovered from the width alone. -/
def compress : Track × Nat → Track × Nat
  | (.flash h k a,_) => (.flash h k a,0)
  | x => x

def expand (w : Nat) : Track × Nat → Track × Nat
  | (.flash h k a,_) => (.flash h k a,(w-(2+h.val+a))/8)
  | x => x

private theorem shrink (w : Nat) (x : Track × Nat) (inside : x.2 < Dense.size w x.1)
    (minimal : first w x = w) :
    (compress x).2 < delta w (compress x).1 ∧ expand w (compress x) = x := by
  obtain ⟨track,i⟩ := x
  cases track with
  | run =>
    simp only [Dense.size,first,compress,expand,delta] at inside minimal ⊢
    split at minimal <;> split <;> exact ⟨by omega,trivial⟩
  | tip => exact ⟨inside,rfl⟩
  | dark =>
    change 8 = w at minimal
    subst w
    exact ⟨inside,rfl⟩
  | flash h k a =>
    change 8*i+a+h.val+2 = w at minimal
    simp only [compress,expand,delta,Prod.mk.injEq,true_and]
    split <;> omega

private theorem grow (w : Nat) (x : Track × Nat) (inside : x.2 < delta w x.1) :
    (expand w x).2 < Dense.size w (expand w x).1 ∧ first w (expand w x) = w ∧
      compress (expand w x) = x := by
  obtain ⟨track,i⟩ := x
  cases track with
  | run =>
    simp only [delta,expand,compress,Dense.size,first] at inside ⊢
    split at inside <;> split <;> exact ⟨by omega,by omega,trivial⟩
  | tip => exact ⟨inside,rfl,rfl⟩
  | dark =>
    change i < (if w = 8 then 7 else 0) at inside
    split at inside
    · subst w; exact ⟨inside,rfl,rfl⟩
    · omega
  | flash h k a =>
    simp only [delta,expand,compress,Dense.size,first,Prod.mk.injEq,true_and] at inside ⊢
    split at inside <;> omega

private theorem compress_key (x : Track × Nat) : (compress x).1 = x.1 := by
  obtain ⟨track,i⟩ := x
  cases track <;> rfl

private theorem expand_key (w : Nat) (x : Track × Nat) : (expand w x).1 = x.1 := by
  obtain ⟨track,i⟩ := x
  cases track <;> rfl

def localRank (a : Word) : Nat :=
  let x := compress (slot a.width a.form)
  Bins.rank (delta a.width) tracks x.1 x.2

theorem local_lt (a : Word) (minimal : (name a).minWidth = a.width) :
    localRank a < inc a.width := by
  have ok := slot_valid a.form a.valid
  have eq := (first_slot (f := a.form) a.valid).trans minimal
  have low := (shrink _ _ ok.2 eq).1
  exact Bins.rank_lt _ _ tracks_distinct (by rw [compress_key]; exact ok.1) low

private theorem inverse (a : Word) (minimal : (name a).minWidth = a.width) :
    expand a.width (Bins.get (delta a.width) tracks (localRank a)) = slot a.width a.form := by
  have ok := slot_valid a.form a.valid
  have eq := (first_slot (f := a.form) a.valid).trans minimal
  obtain ⟨low,full⟩ := shrink _ _ ok.2 eq
  unfold localRank
  dsimp only
  rw [Bins.get_rank _ _ tracks_distinct (by rw [compress_key]; exact ok.1) low]
  exact full

private theorem valid (w : Nat) (i : Fin (inc w)) :
    let x := expand w (Bins.get (delta w) tracks i.val)
    (realize w x).Valid w ∧ slot w (realize w x) = x ∧ first w x = w := by
  have ok := Bins.get_valid (delta w) tracks tracks_distinct i.isLt
  obtain ⟨inside,minimal,_⟩ := grow w _ ok.2
  have good := realize_valid _ ⟨by rw [expand_key]; exact ok.1,inside⟩
  exact ⟨good.1,good.2,minimal⟩

def localGet (w : Nat) (i : Fin (inc w)) : Word :=
  let f := realize w (expand w (Bins.get (delta w) tracks i.val))
  have ok : f.Valid w := (valid w i).1
  ⟨w,⟨number f,number_bound _ ok⟩,by rw [unpack_number _ ok]; exact ok⟩

theorem localGet_width (w : Nat) (i : Fin (inc w)) : (localGet w i).width = w := rfl

private theorem localGet_slot (w : Nat) (i : Fin (inc w)) :
    slot w (localGet w i).form = expand w (Bins.get (delta w) tracks i.val) := by
  let f := realize w (expand w (Bins.get (delta w) tracks i.val))
  change slot w (unpack w (number f)) = _
  rw [unpack_number _ (valid w i).1]
  exact (valid w i).2.1

theorem localGet_min (w : Nat) (i : Fin (inc w)) : (name (localGet w i)).minWidth = w := by
  rw [name,← first_slot (f := (localGet w i).form) (localGet w i).valid,localGet_width,localGet_slot]
  exact (valid w i).2.2

theorem localRank_get (w : Nat) (i : Fin (inc w)) : localRank (localGet w i) = i.val := by
  have ok := Bins.get_valid (delta w) tracks tracks_distinct i.isLt
  simp only [localRank,localGet_width,localGet_slot,(grow w _ ok.2).2.2]
  exact Bins.rank_get _ _ tracks_distinct i.isLt

theorem localGet_rank (a : Word) (minimal : (name a).minWidth = a.width) :
    (localGet a.width ⟨localRank a,local_lt a minimal⟩).Eqv a := by
  apply (Dense.eqv_slot _ _).mpr
  refine ⟨rfl,?_⟩
  rw [localGet_width,localGet_slot]
  exact inverse a minimal

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Universal
