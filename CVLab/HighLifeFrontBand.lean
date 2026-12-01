import CVLab.HighLifeFrontDerivative

namespace CVLab.UniformRows

/-- The first `width` perturbation bits behind a moving left edge. -/
abbrev FrontBand (width : Nat) := Vector Bool width

private def entry {width : Nat} (d : FrontBand width) (i : Int) : Bool :=
  if fits : 0 ≤ i ∧ i < (width : Int) then d.get ⟨i.toNat,(Int.toNat_lt fits.1).mpr fits.2⟩
  else false

private def localDifference (a c x y z : Bool) : Bool :=
  Bool.xor (Bool.xor y (x && !c)) (Bool.xor (!a && z) (x && z))

private theorem high_difference (a b c x y z : Bool) :
    Bool.xor (law true a b c) (law true (Bool.xor a x) (Bool.xor b y) (Bool.xor c z)) =
      localDifference a c x y z := by
  have all : ∀ a b c x y z : Bool,
      Bool.xor (law true a b c) (law true (Bool.xor a x) (Bool.xor b y) (Bool.xor c z)) =
        localDifference a c x y z := by decide +kernel
  exact all a b c x y z

private theorem compound {a b : Bool} : Bool.xor a (Bool.xor a b) = b := by
  cases a <;> cases b <;> decide

private theorem get_ofFn (f : Fin n → α) (i : Fin n) : (Vector.ofFn f).get i = f i := by
  change (Vector.ofFn f)[i.val] = _
  simp only [Vector.getElem_ofFn]

/-- The update at index `i` reads only difference positions `i-2,i-1,i`
    and two reference bits. Each vector is materialized once per step. -/
def bandStep {width : Nat} (reference : Signal) (edge : Int) (d : FrontBand width) : FrontBand width :=
  .ofFn fun i =>
    let x := (i.val : Int)
    localDifference (reference (edge+x-2)) (reference (edge+x))
      (entry d (x-2)) (entry d (x-1)) (d.get i)

def bandReplay {width : Nat} (reference : Signal) (edge : Int) (d : FrontBand width) : Nat → FrontBand width
  | 0 => d
  | t+1 => bandStep (replay true t reference) (edge-(t : Int)) (bandReplay reference edge d t)

def frontDifference {width : Nat} (a b : Signal) (edge : Int) : FrontBand width :=
  .ofFn fun i => Bool.xor (a (edge+i.val)) (b (edge+i.val))

private theorem difference_before (a b : Signal) (edge : Int) (same : ∀ y < edge, a y = b y)
    (t : Nat) (p : Int) (before : p < edge-(t : Int)) :
    replay true t a p = replay true t b p := by
  apply replay_local
  intro q _ upper
  exact same q (by omega)

private theorem entry_difference {width : Nat} (a b : Signal) (edge : Int) (same : ∀ y < edge, a y = b y)
    (i : Int) (within : i < (width : Int)) :
    entry (frontDifference (width := width) a b edge) i = Bool.xor (a (edge+i)) (b (edge+i)) := by
  by_cases after : 0 ≤ i
  · have fits : 0 ≤ i ∧ i < (width : Int) := ⟨after,within⟩
    simp only [entry,dif_pos fits,frontDifference,get_ofFn,Fin.val_mk,Int.toNat_of_nonneg after]
  · have outside : ¬ (0 ≤ i ∧ i < (width : Int)) := fun h => after h.1
    have equal := same (edge+i) (by omega)
    simp only [entry,dif_neg outside,equal,Bool.xor_self]

/-- Given agreement strictly before the initial front, a fixed-width
    band recovers the exact differences for an arbitrary number of steps. -/
theorem bandReplay_exact {width : Nat} (a b : Signal) (edge : Int) (same : ∀ y < edge, a y = b y)
    (time : Nat) :
    bandReplay a edge (frontDifference (width := width) a b edge) time =
      frontDifference (replay true time a) (replay true time b) (edge-(time : Int)) := by
  induction time with
  | zero => simp [bandReplay,replay]
  | succ t ih =>
    rw [bandReplay,ih]
    apply Vector.ext
    intro i bound
    let x := (i : Int)
    let whereNext := edge-((t : Int)+1)+x
    let here := edge-(t : Int)+x
    have past : ∀ y < edge-(t : Int), replay true t a y = replay true t b y :=
      difference_before a b edge same t
    change (bandStep (replay true t a) (edge-(t : Int))
        (frontDifference (replay true t a) (replay true t b) (edge-(t : Int)))).get ⟨i,bound⟩ =
      (frontDifference (replay true (t+1) a) (replay true (t+1) b) (edge-((t+1 : Nat) : Int))).get ⟨i,bound⟩
    simp only [bandStep,get_ofFn,Fin.val_mk]
    rw [entry_difference _ _ _ past ((i : Int)-2) (by omega),
      entry_difference _ _ _ past ((i : Int)-1) (by omega)]
    simp only [frontDifference,get_ofFn,Fin.val_mk,replay,tick]
    have left : edge-(t : Int)+(x-2) = whereNext-1 := by dsimp [whereNext]; omega
    have center : edge-(t : Int)+(x-1) = whereNext := by dsimp [whereNext]; omega
    have leftRef : edge-(t : Int)+x-2 = whereNext-1 := by dsimp [whereNext]; omega
    have right : here = whereNext+1 := by dsimp [whereNext,here]; omega
    have location : edge-((t+1 : Nat) : Int)+(i : Int) = whereNext := by dsimp [whereNext,x]; omega
    change localDifference (replay true t a (edge-(t : Int)+x-2)) (replay true t a here)
        (Bool.xor (replay true t a (edge-(t : Int)+(x-2))) (replay true t b (edge-(t : Int)+(x-2))))
        (Bool.xor (replay true t a (edge-(t : Int)+(x-1))) (replay true t b (edge-(t : Int)+(x-1))))
        (Bool.xor (replay true t a here) (replay true t b here)) = _
    rw [left,center,leftRef,right,location]
    rw [← high_difference,compound,compound,compound]

private theorem replay_after (first later : Nat) (row : Signal) :
    replay true (first+later) row = replay true later (replay true first row) := by
  induction later with
  | zero => rfl
  | succ t ih =>
    rw [Nat.add_succ]
    change tick true (replay true (first+t) row) = tick true (replay true t (replay true first row))
    rw [ih]

theorem bandReplay_concat {width : Nat} (reference : Signal) (edge : Int) (d : FrontBand width)
    (first later : Nat) :
    bandReplay reference edge d (first+later) =
      bandReplay (replay true first reference) (edge-(first : Int)) (bandReplay reference edge d first) later := by
  induction later with
  | zero => rfl
  | succ t ih =>
    rw [Nat.add_succ]
    change bandStep (replay true (first+t) reference) (edge-((first+t : Nat) : Int))
        (bandReplay reference edge d (first+t)) =
      bandStep (replay true t (replay true first reference)) (edge-(first : Int)-(t : Int))
        (bandReplay (replay true first reference) (edge-(first : Int)) (bandReplay reference edge d first) t)
    rw [replay_after,ih,show edge-((first+t : Nat) : Int) = edge-(first : Int)-(t : Int) by omega]

def bandPrefix {small width : Nat} (fits : small ≤ width) (d : FrontBand width) : FrontBand small :=
  .ofFn fun i => d.get ⟨i.val,Nat.lt_of_lt_of_le i.isLt fits⟩

private theorem entry_prefix {small width : Nat} (fits : small ≤ width) (d : FrontBand width)
    (i : Int) (before : i < (small : Int)) : entry (bandPrefix fits d) i = entry d i := by
  by_cases after : 0 ≤ i
  · have inSmall : 0 ≤ i ∧ i < (small : Int) := ⟨after,before⟩
    have inLarge : 0 ≤ i ∧ i < (width : Int) := ⟨after,by omega⟩
    simp only [entry,dif_pos inSmall,dif_pos inLarge,bandPrefix,get_ofFn,Fin.val_mk]
  · have outSmall : ¬ (0 ≤ i ∧ i < (small : Int)) := fun yes => after yes.1
    have outLarge : ¬ (0 ≤ i ∧ i < (width : Int)) := fun yes => after yes.1
    simp only [entry,dif_neg outSmall,dif_neg outLarge]

private theorem bandStep_prefix {small width : Nat} (fits : small ≤ width) (d : FrontBand width)
    (reference : Signal) (edge : Int) :
    bandPrefix fits (bandStep reference edge d) = bandStep reference edge (bandPrefix fits d) := by
  apply Vector.ext
  intro i bound
  change (bandPrefix fits (bandStep reference edge d)).get ⟨i,bound⟩ =
    (bandStep reference edge (bandPrefix fits d)).get ⟨i,bound⟩
  simp only [bandPrefix,bandStep,get_ofFn,Fin.val_mk]
  change localDifference _ _ (entry d ((i : Int)-2)) (entry d ((i : Int)-1)) _ =
    localDifference _ _ (entry (bandPrefix fits d) ((i : Int)-2))
      (entry (bandPrefix fits d) ((i : Int)-1)) _
  rw [entry_prefix fits d ((i : Int)-2) (by omega),entry_prefix fits d ((i : Int)-1) (by omega)]

/-- Extending a band with further trailing positions preserves the
    entire evolution of its prefix. -/
theorem bandReplay_prefix {small width : Nat} (fits : small ≤ width) (d : FrontBand width)
    (reference : Signal) (edge : Int) (time : Nat) :
    bandPrefix fits (bandReplay reference edge d time) =
      bandReplay reference edge (bandPrefix fits d) time := by
  induction time with
  | zero => rfl
  | succ t ih =>
    rw [bandReplay,bandStep_prefix,ih,bandReplay]

/-- At width three there is already a nonzero mixed difference, witnessed
    in a zero reference trajectory and the first time step. -/
theorem band_width_three_nonlinear :
    let value (a c : Bool) := (bandStep (fun _ => false) 0 (#v[a,false,c] : FrontBand 3)).get 2
    Bool.xor (Bool.xor (value false false) (value false true))
      (Bool.xor (value true false) (value true true)) = true := by
  decide +kernel

end CVLab.UniformRows
