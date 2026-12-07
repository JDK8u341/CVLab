import CVLab.PeriodicPackedSixth
import CVLab.PeriodicColumnPiece

namespace CVLab.PeriodicColumns

private def runEdgeStart (clock : Nat) (right : Bool) (lo hi : Int) : Int :=
  if right then hi+1-clock else lo

private def runEdgePosition (clock : Nat) (right : Bool) (lo hi d : Int) : Int :=
  if right then hi+clock-d else lo-clock+d

private theorem run_edge_position (clock : Nat) (right : Bool)
    (lo hi : Int) (i : Fin (clock+2*clock)) :
    runEdgeStart clock right lo hi-clock+i.val =
      runEdgePosition clock right lo hi ((if right then 3*clock-1-i.val else i.val : Nat) : Int) := by
  have fit := i.isLt
  cases right
  · simp [runEdgeStart,runEdgePosition]
  · have value : ((3*clock-1-i.val : Nat) : Int) = 3*(clock : Int)-1-i.val := by omega
    simp only [runEdgeStart,runEdgePosition,if_true]
    rw [value]
    omega

private theorem run_edge_sample (clock : Nat) (positive : 1 ≤ clock)
    (right : Bool) (row : Int → Bool) (lo hi : Int) (wide : lo+2*(clock : Int)-1 ≤ hi)
    (live : ∀ x, lo ≤ x → x ≤ hi → row x = true)
    (left : row (lo-1) = false) (rightHole : row (hi+1) = false) :
    ∃ word : BitVec (clock-1), ∀ i : Fin (clock+2*clock),
      row (runEdgeStart clock right lo hi-clock+i.val) = runEdgeSeed clock right word i := by
  have age : ((clock-1 : Nat) : Int) = (clock : Int)-1 := by omega
  let sample := fun d => row (runEdgePosition clock right lo hi d)
  refine ⟨sampleWord sample 0 (clock-1),?_⟩
  intro i
  rw [run_edge_position clock]
  let d := if right then 3*clock-1-i.val else i.val
  change sample d = if d < clock-1 then (sampleWord sample 0 (clock-1)).getLsbD d else decide (clock ≤ d)
  have bound : d < 3*clock := by
    have fit := i.isLt
    dsimp only [d]
    split <;> omega
  by_cases external : d < clock-1
  · rw [if_pos external,sampleWord_bit _ _ ⟨d,external⟩]
    simp
  · rw [if_neg external]
    by_cases interior : clock ≤ d
    · rw [decide_eq_true interior]
      have dLower : (clock : Int) ≤ d := by exact_mod_cast interior
      have dUpper : (d : Int) < 3*(clock : Int) := by omega
      apply live
      · cases right
        · change lo ≤ lo-clock+(d : Int)
          omega
        · change lo ≤ hi+clock-(d : Int)
          omega
      · cases right
        · change lo-clock+(d : Int) ≤ hi
          omega
        · change hi+clock-(d : Int) ≤ hi
          omega
    · rw [decide_eq_false interior]
      have guard : (d : Int) = (clock : Int)-1 := by omega
      change row (runEdgePosition clock right lo hi d) = false
      rw [guard]
      cases right
      · change row (lo-(clock : Int)+((clock : Int)-1)) = false
        rw [show lo-(clock : Int)+((clock : Int)-1) = lo-1 by omega]
        exact left
      · change row (hi+(clock : Int)-((clock : Int)-1)) = false
        rw [show hi+(clock : Int)-((clock : Int)-1) = hi+1 by omega]
        exact rightHole

/-- A fixed boundary certificate suffices for arbitrarily wide live
runs. Interior cones have only live inputs, and each edge uses one
halo containing a single dead guard. -/
theorem liveRun_cut_congr
    (tick : β → β) (column : β → Int → α) (step : α → α → α → α)
    (seed : (Int → Bool) → β) (seedColumn : Bool → α)
    (locality : ∀ band x, column (tick band) x =
      step (column band (x-1)) (column band x) (column band (x+1)))
    (initial : ∀ row x, column (seed row) x = seedColumn (row x))
    (clock : Nat) (positive : 1 ≤ clock)
    (edge : ∀ (right : Bool) (word : BitVec (clock-1)),
      runColumnWindow step clock clock (Vector.ofFn fun i => seedColumn (runEdgeSeed clock right word i)) =
        runColumnWindow step clock clock (Vector.ofFn fun i => seedColumn (runEdgeSeed clock right 0 i)))
    (row other : Int → Bool) (lo hi : Int) (wide : lo+2*(clock : Int)-1 ≤ hi)
    (live : ∀ x, lo ≤ x → x ≤ hi → row x = true)
    (liveOther : ∀ x, lo ≤ x → x ≤ hi → other x = true)
    (left : row (lo-1) = false) (rightHole : row (hi+1) = false)
    (leftOther : other (lo-1) = false) (rightOther : other (hi+1) = false)
    (x : Int) (lower : lo ≤ x) (upper : x ≤ hi) :
    column (iterate tick clock (seed row)) x = column (iterate tick clock (seed other)) x := by
  have aroundEdge (right : Bool) (lo' : runEdgeStart clock right lo hi ≤ x)
      (hi' : x < runEdgeStart clock right lo hi+clock) :
      column (iterate tick clock (seed row)) x = column (iterate tick clock (seed other)) x := by
    let a := runEdgeStart clock right lo hi
    let j : Fin clock := ⟨(x-a).toNat,by dsimp [a]; omega⟩
    have hcoord : a+(j.val : Int) = x := by dsimp [j]; omega
    obtain ⟨word, sample⟩ := run_edge_sample clock positive right row lo hi wide live left rightHole
    obtain ⟨otherWord, sampleOther⟩ := run_edge_sample clock positive right other lo hi wide liveOther leftOther rightOther
    have represent (source : Int → Bool) (w : BitVec (clock-1))
        (bit : ∀ i : Fin (clock+2*clock), source (a-clock+i.val) = runEdgeSeed clock right w i) :
        runColumnWindow step clock clock (Vector.ofFn fun i => seedColumn (runEdgeSeed clock right w i)) =
          cropColumnPiece column (iterate tick clock (seed source)) a clock := by
      unfold cropColumnPiece
      rw [← runColumnWindow_exact tick column step locality]
      apply congrArg (runColumnWindow step clock clock)
      apply Vector.ext
      intro i fits
      simp only [Vector.getElem_ofFn,initial]
      exact congrArg seedColumn (bit ⟨i,by omega⟩).symm
    have same := (represent row word sample).symm.trans ((edge right word).trans
      ((edge right otherWord).symm.trans (represent other otherWord sampleOther)))
    have read := congrArg (fun v : Vector α clock => v[j.val]) same
    simpa only [cropColumnPiece,Vector.getElem_ofFn,hcoord] using read
  by_cases nearLeft : x < lo+clock
  · exact aroundEdge false lower nearLeft
  · by_cases nearRight : hi-clock < x
    · exact aroundEdge true (by change hi+1-(clock : Int) ≤ x; omega)
        (by change x < hi+1-(clock : Int)+clock; omega)
    · rw [← runColumnCone_exact tick column step locality,← runColumnCone_exact tick column step locality]
      apply congrArg (runColumnCone step clock)
      apply Vector.ext
      intro i fits
      have l : lo ≤ x-clock+(i : Int) := by omega
      have r : x-clock+(i : Int) ≤ hi := by omega
      have same := congrArg seedColumn ((live _ l r).trans (liveOther _ l r).symm)
      simpa only [Vector.getElem_ofFn,initial] using same

end CVLab.PeriodicColumns
