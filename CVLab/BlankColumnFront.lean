import CVLab.AdvancingColumnFront
import CVLab.FiniteSeedDegree

namespace CVLab.CausalColumnSeam

def columnOnly (line : Int → Bool) : Config := fun p => decide (p.1 = 0) && line p.2

private theorem quiet_blank (rule : Rule) (quiet : rule false 0 = false) (p : Point) :
    step rule (fun _ => false) p = false := by
  simpa [step,neighborCount] using quiet

private theorem columnOnly_paste (line : Int → Bool) :
    columnOnly line = ContiguousSeam.paste line (fun _ => false) (fun _ => false) := by
  funext p
  by_cases onColumn : p.1 = 0
  · simp [columnOnly,ContiguousSeam.paste,onColumn]
  · by_cases left : p.1 < 0
    · simp [columnOnly,ContiguousSeam.paste,onColumn,left]
    · have right : 0 < p.1 := by omega
      simp [columnOnly,ContiguousSeam.paste,onColumn,left,right]

private theorem frontier_step (rule : Rule) (quiet : rule false 0 = false)
    (line : Int → Bool) (time : Nat) (y : Int) :
    evolve rule (time+1) (columnOnly line) ((time : Int)+1,y) =
      seamReadout rule (fun z => evolve rule time (columnOnly line) (time,z)) (fun _ => false) y := by
  let blank : Config := fun _ => false
  let emptyLine : Int → Bool := fun _ => false
  have seed : ContiguousSeam.paste emptyLine blank blank = blank := by
    rw [← columnOnly_paste]
    funext p
    simp [columnOnly,emptyLine,blank]
  have evolveBlank : evolve rule time blank = blank := by
    induction time with
    | zero => rfl
    | succ t ih =>
      rw [evolve,ih]
      funext p
      exact quiet_blank rule quiet p
  rw [columnOnly_paste,front_one rule line emptyLine blank blank,seed,seamReadout_formula]
  unfold frontierUpdate frontierSupply
  simp only [evolveBlank]
  rfl

private theorem frontier_truth (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (a b c : Bool) : rule false (tripleCount a b c) = (a && b && c) := by
  rcases supported with rfl | rfl <;> cases a <;> cases b <;> cases c <;> decide +kernel

/-- At the fastest arrival position in a blank exterior, both rules
    compute the conjunction of the entire initial seam interval. -/
theorem blank_frontier_exact (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (time : Nat) (line : Int → Bool) (y : Int) :
    evolve rule time (columnOnly line) (time,y) = true ↔
      ∀ z, y-(time : Int) ≤ z → z ≤ y+(time : Int) → line z = true := by
  induction time generalizing y with
  | zero =>
    change (decide ((0 : Int) = 0) && line y) = true ↔ _
    simp only [decide_true,Bool.true_and,Int.natCast_zero,Int.sub_zero,Int.add_zero]
    constructor
    · intro h z low high
      have same : z = y := by omega
      rwa [same]
    · intro h
      exact h y (by omega) (by omega)
  | succ t ih =>
    have quiet : rule false 0 = false := by rcases supported with rfl|rfl <;> decide
    rw [show ((t+1 : Nat) : Int) = (t : Int)+1 by simp,frontier_step rule quiet,
      seamReadout_formula]
    have no : maskedNeighborCount (fun p => !decide (p.1 < 0)) (fun _ => false) (0,y) = 0 := by
      simp [maskedNeighborCount,moore]
    rw [no,Nat.add_zero,frontier_truth rule supported,Bool.and_eq_true_iff,Bool.and_eq_true_iff,
      ih (y-1),ih y,ih (y+1)]
    constructor
    · rintro ⟨⟨left,middle⟩,right⟩ z lo hi
      by_cases nearLeft : z < y-(t : Int)
      · exact left z (by omega) (by omega)
      by_cases nearRight : y+(t : Int) < z
      · exact right z (by omega) (by omega)
      exact middle z (by omega) (by omega)
    · intro all
      exact ⟨⟨fun z lo hi => all z (by omega) (by omega), fun z lo hi => all z (by omega) (by omega)⟩,
        fun z lo hi => all z (by omega) (by omega)⟩

theorem blank_readout_exact (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (delay : Nat) (line : Int → Bool) (y : Int) :
    readout rule delay line (fun _ => false) y = true ↔
      ∀ z, y-((delay+1 : Nat) : Int) ≤ z → z ≤ y+((delay+1 : Nat) : Int) → line z = true := by
  have moved := congrFun (evolve_shift rule (delay+1) (columnOnly line) (-1,0)) (delay,y)
  change evolve rule (delay+1) (shift (-1,0) (columnOnly line)) (delay,y) =
    evolve rule (delay+1) (columnOnly line) (sub (delay,y) (-1,0)) at moved
  have point : sub ((delay : Int),y) (-1,0) = (((delay+1 : Nat) : Int),y) := by simp [sub,Int.sub_neg]
  rw [point] at moved
  have same : readout rule delay line (fun _ => false) y =
      evolve rule (delay+1) (shift (-1,0) (columnOnly line)) (delay,y) := by
    unfold readout
    apply evolve_local
    intro q nearby
    have boundary : -1 ≤ q.1 := by omega
    change selectSites (fun p => decide (p.1 < 0)) (fun p => line p.2) (fun _ => false) q =
      shift (-1,0) (columnOnly line) q
    by_cases edge : q.1 < 0
    · have atX : q.1+1=0 := by omega
      simp [shift,sub,columnOnly,selectSites,edge,atX]
    · have atX : q.1+1≠0 := by omega
      simp [shift,sub,columnOnly,selectSites,edge,atX]
  rw [same,moved]
  exact blank_frontier_exact rule supported (delay+1) line y

private theorem signal_bit {height delay : Nat} (port : Port height delay)
    (i : Fin (height+2*delay+2)) :
    signal (height := height) (delay := delay) port ((i.val : Int)-((delay+1 : Nat) : Int)) =
      port.getLsbD i.val := by
  unfold signal ContiguousSeam.signal
  have inside : -1 ≤ (i.val : Int)-((delay+1 : Nat) : Int)+(delay : Int) := by omega
  rw [if_pos inside,show (i.val : Int)-((delay+1 : Nat) : Int)+(delay : Int)+1 = (i.val : Int) by omega,
    Int.toNat_ofNat]

/-- Every column bit belongs to some blank-context readout interval.
    Hence requiring every row to light selects exactly the all-live port. -/
theorem all_blank_reads_iff (rule : Rule) (supported : rule = life ∨ rule = highLife)
    {height : Nat} (positive : 0 < height) (delay : Nat) (port : Port height delay) :
    (∀ i : Fin height, readout rule delay (signal (height := height) (delay := delay) port) (fun _ => false) i.val = true) ↔
      port = BitVec.allOnes (height+2*delay+2) := by
  constructor
  · intro all
    apply BitVec.eq_of_getLsbD_eq
    intro i bound
    rw [BitVec.getLsbD_allOnes,decide_eq_true bound]
    let y := (i : Int)-((delay+1 : Nat) : Int)
    let row := RectangularCausalCut.clamp height y
    have within := RectangularCausalCut.clamp_near height positive (delay+1) y (by dsimp [y]; omega)
      (by dsimp [y]; omega)
    change 0 ≤ row ∧ row < (height : Int) ∧ row-((delay+1 : Nat) : Int) ≤ y ∧
      y ≤ row+((delay+1 : Nat) : Int) at within
    let j : Fin height := ⟨row.toNat,(Int.toNat_lt within.1).mpr within.2.1⟩
    have rowVal : (j.val : Int) = row := Int.toNat_of_nonneg within.1
    rw [← signal_bit port ⟨i,bound⟩]
    exact (blank_readout_exact rule supported delay _ j.val).mp (all j) y
      (by rw [rowVal]; exact within.2.2.1) (by rw [rowVal]; exact within.2.2.2)
  · rintro rfl j
    apply (blank_readout_exact rule supported delay _ j.val).mpr
    intro y lo hi
    have jFits := j.isLt
    let i : Fin (height+2*delay+2) := ⟨(y+((delay+1 : Nat) : Int)).toNat,by omega⟩
    have atRow : (i.val : Int)-((delay+1 : Nat) : Int) = y := by
      dsimp [i]
      rw [Int.toNat_of_nonneg (by omega)]
      omega
    rw [← atRow,signal_bit,BitVec.getLsbD_allOnes,decide_eq_true i.isLt]

/-- Even just the blank exterior rules out compression by an affine
    code for all positive heights and arbitrary times. -/
theorem blank_affine_bits_lower (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (height delay bits : Nat) (positive : 0 < height) (encode : Port height delay → BitVec bits)
    (affine : ∀ a b, encode (a ^^^ b) = encode a ^^^ encode b ^^^ encode 0)
    (keeps : ∀ a b, encode a = encode b → ∀ i : Fin height,
      readout rule delay (signal (height := height) (delay := delay) a) (fun _ => false) i.val =
        readout rule delay (signal (height := height) (delay := delay) b) (fun _ => false) i.val) :
    height+2*delay+2 ≤ bits := by
  let full : Port height delay := BitVec.allOnes _
  let predicate (p : Port height delay) := p == full
  have rigid : NoXorPeriod predicate := by
    intro delta same
    have only : full ^^^ delta = full := by simpa [predicate] using same full
    exact (BitVec.xor_right_inj full).mp (only.trans BitVec.xor_zero.symm)
  let decode (c : BitVec bits) := c == encode full
  have reads (p : Port height delay) : decode (encode p) = predicate p := by
    apply Bool.eq_iff_iff.mpr
    simp only [decode,predicate,beq_iff_eq]
    constructor
    · intro same
      apply (all_blank_reads_iff rule supported positive delay p).mp
      intro i
      exact (keeps p full same i).trans ((all_blank_reads_iff rule supported positive delay full).mpr rfl i)
    · exact fun same => congrArg encode same
  exact no_period_affine_readout_lower predicate rigid encode affine decode reads

theorem earliest_affine_bits_lower (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (height delay bits : Nat) (positive : 0 < height) (encode : Port height delay → BitVec bits)
    (affine : ∀ a b, encode (a ^^^ b) = encode a ^^^ encode b ^^^ encode 0)
    (exact : ExactCutCode (bankAccepts rule delay) (bankAccepts rule delay) encode) :
    height+2*delay+2 ≤ bits :=
  blank_affine_bits_lower rule supported height delay bits positive encode affine
    (fun a b same i => (bank_code_iff rule delay encode).mp exact a b same (fun _ => false) i)

/-- The readout in one blank environment has full GF(2) interaction
    degree in the initial column bits. -/
theorem blank_readout_degree (rule : Rule) (supported : rule = life ∨ rule = highLife) (delay : Nat) :
    BooleanInteraction.ExactDegree (1+2*delay+2)
      (fun a : Fin (1+2*delay+2) → Bool =>
        readout rule delay (signal (height := 1) (delay := delay) (OddSupport.writeBits a)) (fun _ => false) 0) := by
  let n := 1+2*delay+2
  let f (a : Fin n → Bool) :=
    readout rule delay (signal (height := 1) (delay := delay) (OddSupport.writeBits a)) (fun _ => false) 0
  change BooleanInteraction.ExactDegree n f
  apply (BooleanInteraction.full_seed_degree n (by dsimp [n]; omega) f).mp
  rw [BooleanInteraction.seedCoefficient_cardinality]
  have only (w : BitVec n) : f (OddSupport.readBits w) = true ↔ w = BitVec.allOnes n := by
    unfold f
    rw [OddSupport.writeBits_readBits]
    constructor
    · intro live
      apply (all_blank_reads_iff rule supported (by decide) delay w).mp
      intro row
      have atZero : row.val = 0 := by have fits := row.isLt; omega
      simpa only [atZero,Int.natCast_zero] using live
    · intro full
      exact (all_blank_reads_iff rule supported (by decide) delay w).mpr full 0
  have support : acceptingInputs (fun w => f (OddSupport.readBits w)) = [(BitVec.allOnes n).toFin] := by
    let points := acceptingInputs (fun w => f (OddSupport.readBits w))
    have member (j : Fin (2^n)) : j ∈ points ↔ j = (BitVec.allOnes n).toFin := by
      simp only [points,acceptingInputs,List.mem_filter,mem_finRange,true_and,Function.comp_apply,only]
      constructor
      · exact fun eq => congrArg BitVec.toFin eq
      · rintro rfl
        exact BitVec.ofFin_toFin _
    have present := (member (BitVec.allOnes n).toFin).mpr rfl
    have unique : points.Nodup := (finRange_distinct _).filter _
    cases listed : points with
    | nil => simp [listed] at present
    | cons head rest =>
      have front : head = (BitVec.allOnes n).toFin :=
        (member head).mp (listed.symm ▸ List.mem_cons_self)
      have empty : rest = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro j inside
        have same := (member j).mp (listed.symm ▸ List.mem_cons_of_mem _ inside)
        have impossible := (List.nodup_cons.mp (listed ▸ unique)).1
        exact impossible ((same.trans front.symm) ▸ inside)
      change points = _
      rw [listed,front,empty]
  rw [support]
  rfl

end CVLab.CausalColumnSeam
