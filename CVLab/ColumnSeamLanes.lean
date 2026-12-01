import CVLab.CausalColumnSeam
import CVLab.PackedPlaneRows
import CVLab.PackedRowParity

namespace CVLab.CausalColumnSeam

open UniformRows.PackedParity (inputWord inputWord_bit)

abbrev LaneBox (side : Nat) := Vector (Vector Nat side) side

private theorem get_ofFn (f : Fin n → α) (i : Fin n) : (Vector.ofFn f).get i = f i := by
  change (Vector.ofFn f)[i.val] = _
  simp only [Vector.getElem_ofFn]

private def readLane {side : Nat} (box : LaneBox side) (x y : Fin side) : Nat := (box.get x).get y

private def around (a b : Point) : Point := (a.1+b.1,a.2+b.2)

private def bitsNeighbor (high : Bool) (center : Nat) (neighbors : List Nat) : Nat :=
  let n := CountLanes.tally 0 (· ^^^ ·) (· &&& ·) neighbors
  if high then CountLanes.outputHighLife (· ^^^ ·) (· &&& ·) (· ||| ·) center n
  else CountLanes.output (· ^^^ ·) (· &&& ·) (· ||| ·) center n

def probeRule (high : Bool) : Rule := if high then highLife else life

private def contract (high : Bool) (side : Nat) (box : LaneBox (side+2)) : LaneBox side :=
  .ofFn fun x => .ofFn fun y =>
    let cell (dx dy : Fin 3) := readLane box
      ⟨x.val+dx.val,by have a := x.isLt; have b := dx.isLt; omega⟩
      ⟨y.val+dy.val,by have a := y.isLt; have b := dy.isLt; omega⟩
    bitsNeighbor high (cell 1 1) [cell 0 0,cell 1 0,cell 2 0,cell 0 1,cell 2 1,cell 0 2,cell 1 2,cell 2 2]

def replayLanes (high : Bool) : (time : Nat) → LaneBox (2*time+1) → Nat
  | 0, box => readLane box 0 0
  | t+1, box => replayLanes high t (contract high (2*t+1) box)

private theorem contract_reads (high : Bool) (side lane : Nat) (box : LaneBox (side+2))
    (origin : Point) (state : Config)
    (reads : ∀ x y : Fin (side+2), (readLane box x y).testBit lane = state (around origin (x.val,y.val)))
    (x y : Fin side) :
    (readLane (contract high side box) x y).testBit lane =
      step (probeRule high) state (around (around origin (1,1)) (x.val,y.val)) := by
  unfold contract readLane
  simp only [get_ofFn,bitsNeighbor]
  let p := around (around origin (1,1)) (x.val,y.val)
  have here (dx dy : Fin 3) :
      (readLane box ⟨x.val+dx.val,by have a := x.isLt; have b := dx.isLt; omega⟩
        ⟨y.val+dy.val,by have a := y.isLt; have b := dy.isLt; omega⟩).testBit lane =
      state (add p ((dx.val : Int)-1,(dy.val : Int)-1)) := by
    rw [reads]
    congr 1
    apply Prod.ext <;> simp only [around,add,p,Prod.fst,Prod.snd,Fin.val_mk,Int.natCast_add] <;> omega
  have n : ((moore.map fun d => state (add p d)).filter id).length = neighborCount state p := by
    simp [neighborCount,← List.countP_eq_length_filter,List.countP_map,Function.comp_def]
  cases high <;> simp only [if_true,if_false,Bool.false_eq_true,CountLanes.outputHighLife_atBit,
    CountLanes.output_atBit,CountLanes.tally_atBit,List.map_cons,List.map_nil,
    CountLanes.output_matches_highLife,CountLanes.output_matches_life,probeRule]
  all_goals
    simp only [readLane] at here
    simp only [here]
    rw [step,← n]
    have d0 : (((0 : Fin 3).val : Nat) : Int)-1 = -1 := by decide
    have d1 : (((1 : Fin 3).val : Nat) : Int)-1 = 0 := by decide
    have d2 : (((2 : Fin 3).val : Nat) : Int)-1 = 1 := by decide
    simp only [d0,d1,d2,moore,List.map_cons,List.map_nil]
    simp only [add,Int.add_zero,p,around,Prod.fst,Prod.snd]

private theorem replayLanes_exact (high : Bool) (time lane : Nat) (box : LaneBox (2*time+1))
    (origin : Point) (state : Config)
    (reads : ∀ x y : Fin (2*time+1), (readLane box x y).testBit lane = state (around origin (x.val,y.val))) :
    (replayLanes high time box).testBit lane =
      evolve (probeRule high) time state (around origin (time,time)) := by
  induction time generalizing origin state with
  | zero => exact reads 0 0
  | succ t ih =>
    rw [replayLanes,ih (contract high (2*t+1) box) (around origin (1,1)) (step (probeRule high) state)
      (fun x y => contract_reads high (2*t+1) lane box origin state reads x y)]
    rw [show t+1 = 1+t by omega,evolve_add]
    change _ = evolve (probeRule high) t (step (probeRule high) state) _
    congr 1
    apply Prod.ext <;> simp only [around,Prod.fst,Prod.snd,Int.natCast_add,Int.natCast_one] <;> omega

private def sampleOrigin (delay : Nat) : Point := (-1,-((delay+1 : Nat) : Int))

private def openColumn (column x : Nat) : Nat := if x < column then x else x-1

/-- The common exterior mask, omitting the seam column. The raster
    starts at local x=-1, so column zero is the earliest-arrival seam. -/
def sampleProbeAt (delay column pattern : Nat) : Config := fun p =>
  if -1 ≤ p.1 ∧ 0 ≤ p.2+((delay+1 : Nat) : Int) then
    pattern.testBit ((2*delay+3)*openColumn column (p.1+1).toNat+(p.2+((delay+1 : Nat) : Int)).toNat)
  else false

def columnReadout (rule : Rule) (delay column : Nat) (line : Int → Bool)
    (exterior : Config) (y : Int) : Bool :=
  let initial := selectSites (fun p => decide (p.1 = (column : Int)-1)) (fun p => line p.2) exterior
  evolve rule (delay+1) initial (delay,y)

private def sampleGrid (delay column pattern : Nat) : LaneBox (2*(delay+1)+1) :=
  let dim := 2*delay+3
  .ofFn fun x => .ofFn fun y =>
    if x.val = column then inputWord dim y.val
    else if pattern.testBit (dim*openColumn column x.val+y.val) then 2^(2^dim)-1 else 0

/-- One integer per spatial site evaluates all assignments of the local
    seam simultaneously, with one bit lane per assignment. -/
def sampleLanesAt (delay column : Nat) (high : Bool) (pattern : Nat) : Nat :=
  replayLanes high (delay+1) (sampleGrid delay column pattern)

theorem sampleLanesAt_exact (delay column : Nat) (high : Bool) (pattern : Nat) (port : Port 1 delay) :
    (sampleLanesAt delay column high pattern).testBit port.toNat =
      columnReadout (probeRule high) delay column (signal (height := 1) (delay := delay) port)
        (sampleProbeAt delay column pattern) 0 := by
  unfold sampleLanesAt columnReadout
  let line := signal (height := 1) (delay := delay) port
  let inside := sampleProbeAt delay column pattern
  let state := selectSites (fun p => decide (p.1 = (column : Int)-1)) (fun p => line p.2) inside
  change _ = evolve (probeRule high) (delay+1) state (delay,0)
  have center : around (sampleOrigin delay) ((delay+1 : Nat),(delay+1 : Nat)) = ((delay : Int),0) := by
    simp [around,sampleOrigin]; omega
  rw [replayLanes_exact high (delay+1) port.toNat (sampleGrid delay column pattern) (sampleOrigin delay) state,center]
  intro x y
  have size : y.val < 2*delay+3 := by have b := y.isLt; omega
  have bound : port.toNat < 2^(2*delay+3) := by
    rw [show 2*delay+3 = 1+2*delay+2 by omega]
    exact port.isLt
  have atY : (-((delay+1 : Nat) : Int)+(y.val : Int))+(delay : Int) = (y.val : Int)-1 := by omega
  simp only [readLane,sampleGrid,get_ofFn,state,selectSites,around,sampleOrigin,Prod.fst,Prod.snd]
  by_cases first : x.val = column
  · have seam : (-1 : Int)+(column : Int) = (column : Int)-1 := by omega
    simp only [if_pos first,decide_eq_true seam,if_true,first,line,signal,atY,ContiguousSeam.signal]
    have above : (-1 : Int) ≤ (y.val : Int)-1 := by omega
    rw [inputWord_bit _ _ _ size bound,if_pos above,show (y.val : Int)-1+1 = (y.val : Int) by omega,Int.toNat_ofNat]
    rfl
  · have interior : ¬ (-1 : Int)+(x.val : Int) = (column : Int)-1 := by omega
    simp only [if_neg first,decide_eq_false interior,Bool.false_eq_true,if_false,inside,sampleProbeAt,Prod.fst,Prod.snd]
    have above : -1 ≤ (-1 : Int)+(x.val : Int) ∧
        0 ≤ -((delay+1 : Nat) : Int)+(y.val : Int)+((delay+1 : Nat) : Int) := ⟨by omega,by omega⟩
    rw [if_pos above,show ((-1 : Int)+(x.val : Int)+1).toNat = x.val by omega,
      show (-((delay+1 : Nat) : Int)+(y.val : Int)+((delay+1 : Nat) : Int)).toNat = y.val by omega]
    by_cases live : pattern.testBit ((2*delay+3)*openColumn column x.val+y.val) = true
    · simp [live,bound]
    · simp [Bool.eq_false_iff.mpr live]

abbrev sampleLanes (delay : Nat) := sampleLanesAt delay 0

theorem sampleLanes_exact (delay : Nat) (high : Bool) (pattern : Nat) (port : Port 1 delay) :
    (sampleLanes delay high pattern).testBit port.toNat =
      readout (probeRule high) delay (signal (height := 1) (delay := delay) port)
        (sampleProbeAt delay 0 pattern) 0 := by
  rw [sampleLanesAt_exact]
  unfold columnReadout readout
  apply evolve_local
  intro q close
  have x : -1 ≤ q.1 := by omega
  have edge : q.1 = (0 : Nat)-(1 : Int) ↔ q.1 < 0 := by omega
  change selectSites (fun p => decide (p.1 = (0 : Nat)-(1 : Int))) _ _ q =
    selectSites (fun p => decide (p.1 < 0)) _ _ q
  simp only [selectSites,edge]

end CVLab.CausalColumnSeam
