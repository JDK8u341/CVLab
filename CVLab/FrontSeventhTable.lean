import CVLab.FrontSeventhGuard

namespace CVLab.FrontSeventh.Table

open PeriodicColumns

set_option Elab.async false
set_option maxRecDepth 8192

/-- The reduced clocks are 30, 31, 32, 33 in that order. The lane
    10*u+v removes u cells on the left of the cone and v on the right. -/
def bank (high : Bool) (phase : Fin 4) : BitVec 100 :=
  if high then match phase.val with
    | 0 => 0x08100210108805000c8402008
    | 1 => 0x20100880002a0110bc090201d
    | 2 => 0x800002a010208442001008000
    | _ => 0x0005008106211000006010c03
  else match phase.val with
    | 0 => 0x0800020c188804f1401024090
    | 1 => 0x000010186015c30000a028121
    | 2 => 0x0080701c000000000d84e2188
    | _ => 0x000102000000d1b060000c030

/-- Interleave the 100 cone centers, with 33 cells of clearance on
    either side. The inputs may touch; no cone crosses a tile boundary. -/
private def start (n i : Nat) := 33-n+i/10
private def width (n i : Nat) := 2*n+1-i/10-i%10
private def center : BitVec 67 := (1 : BitVec 67) <<< 33

private def spread (v : BitVec 100) : BitVec 6700 :=
  SeventhSlabs.pack 6700 (fun i => if v.getLsbD i then center else 0) 100

private def generate (high : Bool) (n : Nat) : BitVec 6700 :=
  let init := SeventhSlabs.seed 6700 67 100 (start n) (width n)
  (iterate (SeventhSlabs.tick high) n init).top &&&
    SeventhSlabs.pack 6700 (fun _ => center) 100

private theorem center_read : center.getLsbD 33 = true := by decide

private theorem check (high : Bool) (phase : Fin 4) (u v : Nat) (lu : u < 10) (lv : v < 10)
    (x : Int) (valid : generate high (30+phase.val) = spread (bank high phase)) :
    let n := 30+phase.val
    (bank high phase).getLsbD (10*u+v) =
      read high n (liveInterval (x-n+u) (x+n-v)) x := by
  let n := 30+phase.val
  have nt : 30 ≤ n ∧ n ≤ 33 := by dsimp [n]; omega
  let i := 10*u+v
  have bound : i < 100 := by dsimp [i]; omega
  have room : 67*i+67 ≤ 6700 := by omega
  have probe := congrArg (fun b : BitVec 6700 => b.getLsbD (67*i+33)) valid
  have test : (if (bank high phase).getLsbD i then center else 0).getLsbD 33 =
      (bank high phase).getLsbD i := by
    cases (bank high phase).getLsbD i
    · exact BitVec.getLsbD_zero
    · exact center_read
  simp only [generate,spread,BitVec.getLsbD_and,
    SeventhSlabs.pack_read _ _ 100 _ _ room (by decide : 33 < 67),
    if_pos bound,center_read,Bool.and_true,test] at probe
  have a := SeventhSlabs.packed_exact high 6700 67 100 (start n) (width n)
    (x-n+u) i n 33 bound room (by omega) (by omega)
  have L : start n i = 33-n+u := by dsimp [start,i]; omega
  have W : width n i = 2*n+1-u-v := by dsimp [width,i]; omega
  rw [show x-n+u+(width n i : Int)-1 = x+n-v by omega,
      show x-n+u-(start n i : Int)+((33 : Nat) : Int) = x by omega] at a
  exact probe.symm.trans (congrArg SeventhColumn.seventh a)

set_option maxHeartbeats 0 in
private theorem valid (high : Bool) (phase : Fin 4) :
    generate high (30+phase.val) = spread (bank high phase) := by
  have four : phase = 0 ∨ phase = 1 ∨ phase = 2 ∨ phase = 3 := by
    have h := phase.isLt
    simp only [Fin.ext_iff]
    omega
  rcases four with rfl|rfl|rfl|rfl <;> cases high <;> decide +kernel

theorem bank_exact (high : Bool) (phase : Fin 4) (u v : Nat) (lu : u < 10) (lv : v < 10)
    (x : Int) :
    let n := 30+phase.val
    (bank high phase).getLsbD (10*u+v) =
      read high n (liveInterval (x-n+u) (x+n-v)) x :=
  check high phase u v lu lv x (valid high phase)

end CVLab.FrontSeventh.Table
