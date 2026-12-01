import CVLab.QuietColumnCut
import CVLab.QuietSeamBuilder

namespace CVLab.CausalColumnSeam.SecondCut

abbrev Row := Fin 4

def initialAt (bit : Bool) (row : Row) : Nat → Bool
  | 0 => bit
  | 1 => row.val.testBit 0
  | 2 => row.val.testBit 1
  | _+3 => false

def seed (line : Int → Bool) (rows : Int → Row) : Config := fun p =>
  if 0 ≤ p.1 then initialAt (line p.2) (rows p.2) p.1.toNat else false

def window {A : Type} (line : Int → A) (y : Int) (i : Fin 5) : A := line (y+(i.val : Int)-2)

private def updateRow (rule : Rule) (a b c : Nat → Bool) (x : Nat) : Bool :=
  rule (b x) (tripleCount (a (x-1)) (b (x-1)) (c (x-1)) +
    (bit (a x)+bit (c x)) + tripleCount (a (x+1)) (b (x+1)) (c (x+1)))

private theorem updateRow_exact (rule : Rule) (grid : Config) (x : Nat) (y : Int) (positive : 1 ≤ x) :
    step rule grid ((x : Int),y) =
      updateRow rule (fun j => grid ((j : Int),y-1)) (fun j => grid ((j : Int),y)) (fun j => grid ((j : Int),y+1)) x := by
  rw [step_three_columns]
  simp only [updateRow,verticalCount,sideCount,Int.natCast_add,Int.natCast_one,
    show (((x-1 : Nat) : Int)) = (x : Int)-1 by omega]

/-- A two-generation update uses five consecutive rows. The three
    intermediate rows carry their first-step values at the needed columns. -/
def cell (high : Bool) (line : Fin 5 → Bool) (rows : Fin 5 → Row) (x : Nat) : Bool :=
  let raw (i : Fin 5) := initialAt (line i) (rows i)
  let rule := probeRule high
  updateRow rule (updateRow rule (raw 0) (raw 1) (raw 2))
    (updateRow rule (raw 1) (raw 2) (raw 3)) (updateRow rule (raw 2) (raw 3) (raw 4)) x

private theorem seed_of_nat (line : Int → Bool) (rows : Int → Row) (x : Nat) (j : Int) :
    seed line rows ((x : Int),j) = initialAt (line j) (rows j) x := by
  simp [seed]

theorem cell_exact (high : Bool) (line : Int → Bool) (rows : Int → Row) (x : Nat) (y : Int) (front : 2 ≤ x) :
    evolve (probeRule high) 2 (seed line rows) ((x : Int),y) = cell high (window line y) (window rows y) x := by
  let raw (j : Int) := initialAt (line j) (rows j)
  let rule := probeRule high
  have initial (j : Int) (w : Nat) (positive : 1 ≤ w) :
      step rule (seed line rows) ((w : Int),j) = updateRow rule (raw (j-1)) (raw j) (raw (j+1)) w := by
    rw [updateRow_exact rule _ _ _ positive]
    simp only [seed_of_nat,raw]
  change step rule (step rule (seed line rows)) ((x : Int),y) = _
  rw [updateRow_exact rule _ _ _ (by omega)]
  unfold updateRow
  simp only [initial _ x (by omega),initial _ (x-1) (by omega),initial _ (x+1) (by omega)]
  have hi : y-1+1 = y := by omega
  have lo : y+1-1 = y := by omega
  have low : y-1-1 = y-2 := by omega
  have highRow : y+1+1 = y+2 := by omega
  simp only [hi,lo,low,highRow]
  have zero : ∀ {A : Type} (f : Int → A), window f y 0 = f (y-2) := by intro A f; simp [window]
  have one : ∀ {A : Type} (f : Int → A), window f y 1 = f (y-1) := by intro A f; simp [window] <;> congr 1 <;> omega
  have two : ∀ {A : Type} (f : Int → A), window f y 2 = f y := by intro A f; simp [window] <;> congr 1 <;> omega
  have three : ∀ {A : Type} (f : Int → A), window f y 3 = f (y+1) := by intro A f; simp [window] <;> congr 1 <;> omega
  have four : ∀ {A : Type} (f : Int → A), window f y 4 = f (y+2) := by intro A f; simp [window] <;> congr 1 <;> omega
  simp only [cell,updateRow,zero,one,two,three,four,raw,rule]

def pulse (high : Bool) (line : Fin 5 → Bool) (rows : Fin 5 → Row) : Bool := cell high line rows 2

def clear (high : Bool) (line : Fin 5 → Bool) (rows : Fin 5 → Row) : Bool :=
  !cell high line rows 3 && !cell high line rows 4

private theorem supported (high : Bool) : probeRule high = life ∨ probeRule high = highLife := by
  cases high
  · exact .inl rfl
  · exact .inr rfl

theorem cleared_far (high : Bool) (line : Int → Bool) (rows : Int → Row) (x y : Int) (far : 5 ≤ x) :
    evolve (probeRule high) 2 (seed line rows) (x,y) = false := by
  have empty : evolve (probeRule high) 2 (fun _ => false) (x,y) = false := by
    have stepEmpty : step (probeRule high) (fun _ => false) = fun _ => false := by
      funext p
      cases high <;> simp [step,neighborCount,probeRule,life,highLife,moore]
    change step (probeRule high) (step (probeRule high) (fun _ => false)) (x,y) = _
    rw [stepEmpty,stepEmpty]
  rw [← empty]
  apply evolve_local
  intro p close
  have bound : 3 ≤ p.1 := by omega
  have positive : 0 ≤ p.1 := by omega
  have beyond : 3 ≤ p.1.toNat := by omega
  unfold seed
  rw [if_pos positive]
  change initialAt (line p.2) (rows p.2) p.1.toNat = false
  obtain ⟨n,same⟩ : ∃ n, p.1.toNat = n+3 := ⟨p.1.toNat-3,by omega⟩
  rw [same]
  rfl

theorem clear_exact (high : Bool) (line : Int → Bool) (rows : Int → Row) (y : Int) :
    clear high (window line y) (window rows y) = true ↔
      ∀ x : Int, 3 ≤ x → evolve (probeRule high) 2 (seed line rows) (x,y) = false := by
  simp only [clear,Bool.and_eq_true_iff,Bool.not_eq_true']
  rw [← cell_exact _ _ _ 3 _ (by decide),← cell_exact _ _ _ 4 _ (by decide)]
  constructor
  · rintro ⟨near,next⟩ x positive
    have cases : x = 3 ∨ x = 4 ∨ 5 ≤ x := by omega
    rcases cases with rfl | rfl | far
    · exact near
    · exact next
    · exact cleared_far high line rows x y far
  · intro h
    exact ⟨h 3 (by decide),h 4 (by decide)⟩

theorem quiet_second_exact (high : Bool) (tail : Nat) (line : Int → Bool) (rows : Int → Row) (y : Int)
    (quiet : ∀ j, y-(tail : Int) ≤ j → j ≤ y+(tail : Int) → clear high (window line j) (window rows j) = true) :
    evolve (probeRule high) (2+tail) (seed line rows) (2+(tail : Int),y) = true ↔
      ∀ j, y-(tail : Int) ≤ j → j ≤ y+(tail : Int) → pulse high (window line j) (window rows j) = true := by
  have after : CutClear (evolve (probeRule high) 2 (seed line rows)) 2 tail y := by
    intro x j xLo _ lo hi
    exact (clear_exact high line rows j).mp (quiet j lo hi) x (by omega)
  have cells : ∀ j, evolve (probeRule high) 2 (seed line rows) (2,j) = pulse high (window line j) (window rows j) :=
    fun j => cell_exact high line rows 2 j (by decide)
  simpa only [cells] using clear_after_evolve (probeRule high) (supported high) (seed line rows) 2 tail 2 y after

end CVLab.CausalColumnSeam.SecondCut
