import CVLab.HickersonOpenView
import CVLab.HickersonOracleBoundary
import CVLab.PeriodicWordCompare

namespace CVLab.Hickerson.OpenGrammar

open PeriodicWordCompare (copies)

def Path.repeatBlocks {a b : Label} (path : Path a b) (seam : edge b a) : Nat → Path a b
  | 0 => path
  | n+1 => path.join (path.repeatBlocks seam n) seam

theorem Path.repeat_word {a b : Label} (path : Path a b) (seam : edge b a) (extra : Nat) :
    (path.repeatBlocks seam extra).word = copies path.word (extra+1) := by
  induction extra with
  | zero => simp [Path.repeatBlocks,copies]
  | succ n ih =>
    change (path.join (path.repeatBlocks seam n) seam).word = _
    rw [Path.word_join,ih]
    rfl

private theorem height_positive (a : Label) (tail : List Label) :
    0 < stackHeight alphabet.stride (a::tail) := by
  have rest : ∀ xs : List Label, 0 ≤ stackHeight alphabet.stride xs := by
    intro xs
    induction xs with
    | nil => decide
    | cons b ys ih =>
      have pos := alphabet.positive b
      change 0 ≤ (alphabet.stride b).2 + stackHeight alphabet.stride ys
      omega
  have pos := alphabet.positive a
  have enough := rest tail
  change 0 < (alphabet.stride a).2 + stackHeight alphabet.stride tail
  omega

theorem View.height_pos {a b : Label} {path : Path a b} (view : View a b) (valid : view.Correct path) :
    0 < view.extent.2 := by
  rw [valid.1,alphabet.afterWord_row]
  simpa [Path.word] using height_positive a path.tail

theorem View.read_outside {a b : Label} {path : Path a b} (view : View a b) (valid : view.Correct path)
    (p : Point) (outside : p.2 < 0 ∨ view.extent.2 ≤ p.2) : view.read p = false := by
  rw [valid.2,Path.decode]
  rcases outside with early | past
  · exact OracleBoundary.render_above (0,0) path.word p early
  · rw [valid.1,alphabet.afterWord_row] at past
    exact alphabet.render_below (0,0) path.word p past

private def scale (n : Int) (extent : Point) : Point := (n*extent.1,n*extent.2)

/-- Full repeated extent and one period's view suffice for direct queries.
    The index is an ordinary quotient of the relative row coordinate. -/
@[noinline] def repeatRead (extent total : Point) (source : Config) (p : Point) : Bool :=
  if 0 ≤ p.2 ∧ p.2 < total.2 then source (sub p (scale (p.2/extent.2) extent)) else false

def View.repeatBlocks {a b : Label} (view : View a b) (_seam : edge b a) (extra : Nat) : View a b :=
  let total := scale ((extra : Int)+1) view.extent
  ⟨total,repeatRead view.extent total view.read⟩

private theorem repeat_succ {a b : Label} {path : Path a b} (view : View a b) (valid : view.Correct path)
    (seam : edge b a) (n : Nat) :
    view.repeatBlocks seam (n+1) = view.join (view.repeatBlocks seam n) seam := by
  have height := view.height_pos valid
  let h := view.extent.2
  have hPos : 0 < h := height
  have rowSum : ((↑(n+1) : Int)+1)*h = h+((n : Int)+1)*h := by
    rw [Int.natCast_succ,Int.add_right_comm]
    simp [Int.add_mul,Int.add_comm]
  have extentEq : scale ((↑(n+1) : Int)+1) view.extent =
      add view.extent (scale ((n : Int)+1) view.extent) := by
    apply Prod.ext
    · simp [scale,add,Int.add_mul,Int.add_comm]
    · exact rowSum
  have bits : (view.repeatBlocks seam (n+1)).read = (view.join (view.repeatBlocks seam n) seam).read := by
    funext p
    change repeatRead view.extent (scale ((↑(n+1) : Int)+1) view.extent) view.read p =
      joinRead view.extent view.read (repeatRead view.extent (scale ((n : Int)+1) view.extent) view.read) p
    rw [joinRead]
    by_cases left : p.2 < h
    · rw [if_pos left,repeatRead]
      have nonneg : 0 ≤ ((n : Int)+1)*h := Int.mul_nonneg (by omega) (by omega)
      by_cases top : 0 ≤ p.2
      · have inside : p.2 < (scale ((↑(n+1) : Int)+1) view.extent).2 := by
          change p.2 < ((↑(n+1) : Int)+1)*h
          rw [rowSum]
          omega
        rw [if_pos ⟨top,inside⟩,show p.2/view.extent.2=0 from Int.ediv_eq_zero_of_lt top left]
        simp [sub,scale]
      · rw [if_neg (fun pair => top pair.1),view.read_outside valid p (Or.inl (by omega))]
    · rw [if_neg left,repeatRead,repeatRead]
      have localRow : (sub p view.extent).2 = p.2-h := rfl
      have stays : 0 ≤ (sub p view.extent).2 ∧
          (sub p view.extent).2 < (scale ((n : Int)+1) view.extent).2 ↔
          0 ≤ p.2 ∧ p.2 < (scale ((↑(n+1) : Int)+1) view.extent).2 := by
        change (0 ≤ p.2-h ∧ p.2-h < ((n : Int)+1)*h) ↔
          0 ≤ p.2 ∧ p.2 < ((↑(n+1) : Int)+1)*h
        rw [rowSum]
        omega
      by_cases inside : 0 ≤ p.2 ∧ p.2 < (scale ((↑(n+1) : Int)+1) view.extent).2
      · rw [if_pos inside,if_pos (stays.mpr inside)]
        have quotient : (sub p view.extent).2 / view.extent.2 = p.2 / view.extent.2 - 1 := by
          rw [localRow,show view.extent.2=h from rfl,Int.sub_ediv_of_dvd _ (Int.dvd_refl h),Int.ediv_self (by omega)]
        rw [quotient]
        congr 1
        apply Prod.ext <;> simp [sub,scale,Int.sub_mul] <;> omega
      · rw [if_neg inside,if_neg (fun yes => inside (stays.mp yes))]
  cases l : view.repeatBlocks seam (n+1) with
  | mk el fl =>
    cases r : view.join (view.repeatBlocks seam n) seam with
    | mk er fr =>
      have extent : el = er := by
        change (view.repeatBlocks seam (n+1)).extent = (view.join (view.repeatBlocks seam n) seam).extent at extentEq
        simpa only [l,r] using extentEq
      simpa only [l,r,View.mk.injEq] using And.intro extent (by simpa only [l,r] using bits : fl = fr)

theorem View.repeat_exact {a b : Label} {path : Path a b} (view : View a b) (valid : view.Correct path)
    (seam : edge b a) (extra : Nat) :
    (view.repeatBlocks seam extra).Correct (path.repeatBlocks seam extra) := by
  induction extra with
  | zero =>
    change (view.repeatBlocks seam 0).Correct path
    refine ⟨by simpa [View.repeatBlocks,scale] using valid.1,?_⟩
    funext p
    rw [← valid.2]
    change repeatRead view.extent (scale 1 view.extent) view.read p = view.read p
    have one : scale 1 view.extent = view.extent := by cases view.extent; simp [scale]
    rw [one,repeatRead]
    split
    next inside =>
      rw [Int.ediv_eq_zero_of_lt inside.1 inside.2]
      simp [sub,scale]
    next outside => exact (view.read_outside valid p (by omega)).symm
  | succ n ih =>
    rw [repeat_succ view valid seam]
    exact View.join_exact _ _ seam valid ih

private theorem copies_add (word : List α) (m n : Nat) :
    copies word (m+n) = copies word m ++ copies word n := by
  induction m with
  | zero => simp [copies]
  | succ m ih => simp [Nat.succ_add,copies,ih,List.append_assoc]

theorem Path.double_word {a b : Label} (path : Path a b) (seam : edge b a) (depth : Nat) :
    (path.doublePower seam depth).word = copies path.word (2^depth) := by
  induction depth with
  | zero => simp [Path.doublePower,copies]
  | succ depth ih =>
    change ((path.doublePower seam depth).join (path.doublePower seam depth) seam).word = _
    rw [Path.word_join,ih,← copies_add,Nat.pow_succ,Nat.mul_two]

/-- Replace a chain of shared self-joins by one repetition node. The same
    projection serves every point and every window of the previous view. -/
theorem View.collapse_double {a b : Label} {path : Path a b} (view : View a b)
    (valid : view.Correct path) (seam : edge b a) (depth : Nat) :
    view.doublePower seam depth = view.repeatBlocks seam (2^depth-1) := by
  have npos := Nat.two_pow_pos depth
  have sameWord : (path.doublePower seam depth).word = (path.repeatBlocks seam (2^depth-1)).word := by
    rw [Path.double_word,Path.repeat_word,show 2^depth-1+1 = 2^depth by omega]
  have left := view.double_exact valid seam depth
  have right := view.repeat_exact valid seam (2^depth-1)
  have extent := left.1.trans ((congrArg (alphabet.afterWord (0,0)) sameWord).trans right.1.symm)
  have read := left.2.trans ((congrArg (alphabet.render (0,0)) sameWord).trans right.2.symm)
  cases l : view.doublePower seam depth
  cases r : view.repeatBlocks seam (2^depth-1)
  apply (View.mk.injEq ..).mpr
  exact ⟨by simpa only [l,r] using extent,by simpa only [l,r] using read⟩

end CVLab.Hickerson.OpenGrammar
