import CVLab.AdvancingColumnFront
import CVLab.SeamCountWitness

namespace CVLab.CausalColumnSeam

open ContiguousSeam.CountTransfer

def verticalCount (line : Int → Bool) (y : Int) : Nat :=
  tripleCount (line (y-1)) (line y) (line (y+1))

def sideCount (line : Int → Bool) (y : Int) : Nat :=
  bit (line (y-1)) + bit (line (y+1))

private theorem outer_neighbors (grid : Config) (y : Int) :
    maskedNeighborCount (fun p => !decide (p.1 < 0)) grid (0,y) =
      sideCount (fun j => grid (0,j)) y + verticalCount (fun j => grid (1,j)) y := by
  have left : y+(-1) = y-1 := by omega
  unfold maskedNeighborCount sideCount verticalCount tripleCount
  simp only [moore,List.filter_cons,List.filter_nil,add,Prod.fst,Prod.snd,Int.zero_add,Int.add_zero,left,
    Int.reduceNeg,Int.reduceLT,decide_true,decide_false,Bool.not_true,Bool.not_false,Bool.false_and,
    Bool.true_and,Bool.false_eq_true,if_false]
  cases h₀ : grid (0,y-1) <;> cases h₁ : grid (0,y+1) <;>
    cases h₂ : grid (1,y-1) <;> cases h₃ : grid (1,y) <;> cases h₄ : grid (1,y+1) <;>
    simp [h₀,h₁,h₂,h₃,h₄,bit]

/-- At every clock, the two next columns determine the complete control
    input, including the two vertical neighbors of its center. -/
theorem supply_two_columns (reference : Nat → Config) (time : Nat) (y : Int) :
    let near (j : Int) := reference time ((time : Int)+1,j)
    let far (j : Int) := reference time ((time : Int)+2,j)
    frontierSupply reference time y = (near y,sideCount near y + verticalCount far y) := by
  dsimp only [frontierSupply]
  rw [outer_neighbors]
  simp only [Int.zero_add,show (1 : Int)+((time : Int)+1) = (time : Int)+2 by omega]

/-- The left and right endpoint pairs use the same row coordinates as
    the two-bit states in the finite column transfer. -/
def endpoint (origin : Int) (line : Int → Bool) : Pair := (line (origin-1),line origin)

theorem constraint_column (checks : List CountSpec) (origin : Int)
    (start finish : Pair → Bool) :
    feasible checks start finish = true ↔ ∃ line : Int → Bool,
      start (endpoint origin line) = true ∧
      finish (endpoint (origin+checks.length) line) = true ∧
      ∀ i : Fin checks.length, checks[i] (verticalCount line (origin+i.val)) = true := by
  rw [feasible_iff]
  constructor
  · rintro ⟨port,left,right,selected⟩
    let line (y : Int) := ContiguousSeam.signal port (y-origin)
    have sample (i : Nat) : line (origin+(i : Int)-1) = port.getLsbD i := by
      have address : origin+(i : Int)-1-origin = (i : Int)-1 := by omega
      simp only [line,address,ContiguousSeam.signal,if_pos (by omega : -1 ≤ (i : Int)-1),
        show (i : Int)-1+1 = (i : Int) by omega,Int.toNat_ofNat]
    have pairs (i : Nat) : endpoint (origin+i) line = edgeBits port.getLsbD i := by
      unfold endpoint edgeBits
      rw [sample,← show origin+((i+1 : Nat) : Int)-1 = origin+(i : Int) by omega,sample]
    refine ⟨line,?_,?_,?_⟩
    · have root : endpoint origin line = edgeBits port.getLsbD 0 := by simpa only [Int.natCast_zero,Int.add_zero] using pairs 0
      rwa [root]
    · exact (pairs checks.length).symm ▸ right
    · intro i
      unfold verticalCount
      have middle : line (origin+(i.val : Int)) = port.getLsbD (i.val+1) := by
        simpa only [show origin+((i.val+1 : Nat) : Int)-1 = origin+(i.val : Int) by omega] using sample (i.val+1)
      have endBit : line (origin+(i.val : Int)+1) = port.getLsbD (i.val+2) := by
        simpa only [show origin+((i.val+2 : Nat) : Int)-1 = origin+(i.val : Int)+1 by omega] using sample (i.val+2)
      rw [sample,middle,endBit]
      exact selected i
  · rintro ⟨line,left,right,selected⟩
    let port := ContiguousSeam.readPort checks.length (fun y => line (origin+y))
    have sample (i : Nat) (fits : i < checks.length+2) :
        port.getLsbD i = line (origin+(i : Int)-1) := by
      have reads := ContiguousSeam.readPort_agrees checks.length (fun j => line (origin+j)) ((i : Int)-1)
        (by omega) (by omega)
      unfold ContiguousSeam.signal at reads
      rw [if_pos (by omega),show (i : Int)-1+1 = (i : Int) by omega,Int.toNat_ofNat] at reads
      simpa only [port,show origin+((i : Int)-1) = origin+(i : Int)-1 by omega] using reads
    have pairs (i : Nat) (fits : i ≤ checks.length) :
        edgeBits port.getLsbD i = endpoint (origin+i) line := by
      unfold endpoint edgeBits
      rw [sample i (by omega),sample (i+1) (by omega)]
      simp only [show origin+((i+1 : Nat) : Int)-1 = origin+(i : Int) by omega]
    refine ⟨port,?_,?_,?_⟩
    · rw [pairs 0 (Nat.zero_le _)]
      simpa using left
    · rw [pairs checks.length (Nat.le_refl _)]
      exact right
    · intro i
      unfold ContiguousSeam.signature
      have fits := i.isLt
      rw [sample _ (by omega),sample _ (by omega),sample _ (by omega)]
      simpa only [verticalCount,show origin+((i.val+1 : Nat) : Int)-1 = origin+(i.val : Int) by omega,
        show origin+((i.val+2 : Nat) : Int)-1 = origin+(i.val : Int)+1 by omega] using selected i

def compileRows (origin : Int) (adjust : Int → α → CountSpec) (requests : List α) : List CountSpec :=
  List.ofFn fun i : Fin requests.length => adjust (origin+i.val) requests[i]

theorem compiled_rows_exact (origin : Int) (adjust : Int → α → CountSpec) (requests : List α) :
    feasible (compileRows origin adjust requests) (fun _ => true) (fun _ => true) = true ↔
    ∃ line : Int → Bool, ∀ i : Fin requests.length,
      adjust (origin+i.val) requests[i] (verticalCount line (origin+i.val)) = true := by
  let compiled := compileRows origin adjust requests
  have length : compiled.length = requests.length := List.length_ofFn
  change feasible compiled _ _ = true ↔ _
  rw [constraint_column compiled origin]
  simp only [true_and]
  have atRow (i : Fin compiled.length) :
      compiled[i.val] = adjust (origin+i.val) (requests[i.val]'(by have bound := i.isLt; omega)) := by
    change (List.ofFn (fun j : Fin requests.length => adjust (origin+j.val) requests[j]))[i.val]'i.isLt = _
    rw [List.getElem_ofFn]
    rfl
  constructor
  · rintro ⟨line,passes⟩
    refine ⟨line,fun i => ?_⟩
    let j : Fin compiled.length := ⟨i.val,by have bound := i.isLt; omega⟩
    have accept := passes j
    rw [show compiled[j] = compiled[j.val] from rfl,atRow j] at accept
    exact accept
  · rintro ⟨line,passes⟩
    refine ⟨line,fun j => ?_⟩
    let i : Fin requests.length := ⟨j.val,by have bound := j.isLt; omega⟩
    rw [show compiled[j] = compiled[j.val] from rfl,atRow j]
    exact passes i

def firstChecks (origin : Int) (near : Int → Bool) (checks : List CountSpec) : List CountSpec :=
  compileRows origin (fun y accept n => accept (sideCount near y + n)) checks

/-- Synthesis of an actual exterior plane from its first control layer,
    with specified near column (including the two halo rows). -/
theorem first_control_exact (origin : Int) (near : Int → Bool) (checks : List CountSpec) :
    feasible (firstChecks origin near checks) (fun _ => true) (fun _ => true) = true ↔
    ∃ reference : Config,
      (∀ y, reference (1,y) = near y) ∧
      ∀ i : Fin checks.length, checks[i] (frontierSupply (fun _ => reference) 0 (origin+i.val)).2 = true := by
  unfold firstChecks
  rw [compiled_rows_exact]
  constructor
  · rintro ⟨far,allowed⟩
    let grid : Config := fun p => if p.1 = 1 then near p.2 else if p.1 = 2 then far p.2 else false
    refine ⟨grid,fun y => by simp [grid],fun i => ?_⟩
    rw [supply_two_columns]
    simpa [grid] using allowed i
  · rintro ⟨grid,agrees,allowed⟩
    refine ⟨fun y => grid (2,y),fun i => ?_⟩
    have yes := allowed i
    rw [supply_two_columns] at yes
    simpa [agrees] using yes

/-- The middle column in a physical one-step update gets a center bit
    and two axial neighbors from itself, and one triple from each side. -/
theorem step_three_columns (rule : Rule) (grid : Config) (x y : Int) :
    step rule grid (x,y) = rule (grid (x,y))
      (verticalCount (fun j => grid (x-1,j)) y +
       sideCount (fun j => grid (x,j)) y + verticalCount (fun j => grid (x+1,j)) y) := by
  let inside : Config := fun p => grid (p.1+x,p.2)
  let left (j : Int) := grid (x-1,j)
  let seed := selectSites (fun (p : Point) => decide (p.1 < 0)) (fun p => left p.2) inside
  have moved := congrFun (step_shift rule seed (x,0)) (x,y)
  change step rule (shift (x,0) seed) (x,y) = step rule seed (sub (x,y) (x,0)) at moved
  rw [show sub (x,y) (x,0) = (0,y) by simp [sub]] at moved
  change _ = seamReadout rule left inside y at moved
  have near : step rule grid (x,y) = step rule (shift (x,0) seed) (x,y) := by
    apply step_local rule
    intro p close
    by_cases before : p.1-x < 0
    · have same : p.1 = x-1 := by omega
      have onLeft : x-1-x < 0 := by omega
      have atPoint : (x-1,p.2) = p := Prod.ext same.symm rfl
      simp only [shift,seed,sub,Prod.fst,Prod.snd,selectSites,Int.sub_zero,left,same,decide_eq_true onLeft,if_true]
      rw [atPoint]
    · simp only [shift,seed,sub,Prod.fst,Prod.snd,selectSites,decide_eq_false before,Bool.false_eq_true,
        if_false,Int.sub_zero,inside,Int.sub_add_cancel]
  rw [near,moved,seamReadout_formula,outer_neighbors]
  simp [inside,verticalCount,left,Nat.add_assoc,Int.add_comm]

def secondChecks (rule : Rule) (origin : Int) (near far : Int → Bool) (requests : List (Bool → Bool)) : List CountSpec :=
  compileRows origin (fun y accept n => accept (rule (far y) (verticalCount near y + sideCount far y + n))) requests

/-- With the first two physical columns fixed, synthesis of any second
    center profile reduces to a four-state scan of the next column. -/
theorem second_center_exact (rule : Rule) (origin : Int) (near far : Int → Bool)
    (requests : List (Bool → Bool)) :
    feasible (secondChecks rule origin near far requests) (fun _ => true) (fun _ => true) = true ↔
    ∃ reference : Config,
      (∀ y, reference (1,y) = near y) ∧
      (∀ y, reference (2,y) = far y) ∧
      ∀ i : Fin requests.length, requests[i]
        (frontierSupply (fun t => evolve rule t reference) 1 (origin+i.val)).1 = true := by
  unfold secondChecks
  rw [compiled_rows_exact]
  constructor
  · rintro ⟨third,allowed⟩
    let grid : Config := fun p => if p.1 = 1 then near p.2 else if p.1 = 2 then far p.2
      else if p.1 = 3 then third p.2 else false
    refine ⟨grid,fun y => by simp [grid],fun y => by simp [grid],fun i => ?_⟩
    rw [supply_two_columns]
    change requests[i] (step rule grid (2,origin+i.val)) = true
    rw [step_three_columns]
    simpa [grid] using allowed i
  · rintro ⟨grid,readNear,readFar,allowed⟩
    refine ⟨fun y => grid (3,y),fun i => ?_⟩
    have yes := allowed i
    rw [supply_two_columns] at yes
    change requests[i] (step rule grid (2,origin+i.val)) = true at yes
    rw [step_three_columns] at yes
    simpa [readNear,readFar] using yes

end CVLab.CausalColumnSeam
