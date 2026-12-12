import CVLab.FrontSixthRelativeCapacity

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Universal

/-- New relative actions with shortest realization of width w.
    The run track contains a full run and, from width eight, a run
    following one dead cell. A flash track opens every eight cells. -/
def delta (w : Nat) : Dense.Track → Nat
  | .run => if 8 ≤ w then 2 else 1
  | .tip => Dense.size w .tip
  | .dark => if w = 8 then 7 else 0
  | .flash h _ a => if 2+h.val+a ≤ w ∧ (w-(2+h.val+a))%8 = 0 then 1 else 0

def inc (w : Nat) := Bins.total (delta w) Dense.tracks

theorem inc_zero : inc 0 = 1 := by decide +kernel

/-- For a fixed flash track the first width is 2+h+a, after which
    each completed eight-cell interval contributes one more action. -/
theorem flash_step (w : Nat) (h k : Fin 7) (a : Nat) :
    Dense.size w (.flash h k a) + delta (w+1) (.flash h k a) =
      Dense.size (w+1) (.flash h k a) := by
  simp only [Dense.size,delta]
  split <;> omega

private theorem tail_step (w : Nat) (xs : List Dense.Track)
    (runs : .run ∉ xs) (tips : .tip ∉ xs) :
    Bins.total (Dense.size w) xs + Bins.total (delta (w+1)) xs =
      Bins.total (Dense.size (w+1)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mem_cons,not_or] at runs tips
    have head : Dense.size w x + delta (w+1) x = Dense.size (w+1) x := by
      cases x with
      | run => exact False.elim (runs.1 rfl)
      | tip => exact False.elim (tips.1 rfl)
      | dark =>
        simp only [Dense.size,delta]
        split <;> split <;> split <;> omega
      | flash h k a => exact flash_step w h k a
    have tail := ih runs.2 tips.2
    simp only [Bins.total_cons]
    omega

/-- Dark and flash tracks only accumulate. The run and tip tracks
    also need to retain all open actions of the preceding width. -/
theorem inc_succ (w : Nat) : Relative.capacity w + inc (w+1) = Relative.capacity (w+1) := by
  obtain ⟨xs,eq⟩ : ∃ xs, Dense.tracks = .run :: .tip :: xs := ⟨_,rfl⟩
  have distinct := Dense.tracks_distinct
  rw [eq,List.nodup_cons,List.nodup_cons] at distinct
  have tail := tail_step w xs (fun h => distinct.1 (List.mem_cons_of_mem _ h)) distinct.2.1
  have runs : Dense.size w .run + delta (w+1) .run = Dense.size (w+1) .run + 1 := by
    simp only [Dense.size,delta]
    split <;> omega
  rw [capacity_eq,capacity_eq,Open.total_succ]
  change Open.total w + Bins.total (Dense.size w) Dense.tracks +
    Bins.total (delta (w+1)) Dense.tracks =
      Open.total w + Open.size w + Bins.total (Dense.size (w+1)) Dense.tracks
  simp only [eq,Bins.total_cons,Open.size,show delta (w+1) .tip = Dense.size (w+1) .tip from rfl]
  omega

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Universal
