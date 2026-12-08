import CVLab.PeriodicFrontMinimum

namespace CVLab.PeriodicColumns.TrailInverse

open FrontInverse

private theorem fits_append (a b : List Reading) (row : Row p) :
    Fits (a++b) row ↔ Fits a row ∧ Fits b row := by
  simp only [Fits,List.mem_append,or_imp,forall_and]

private theorem fits_one (q : Reading) (row : Row p) :
    Fits [q] row ↔ leadingRow row q.age q.column = q.live := by
  simp [Fits]

private theorem leading_zero (row : Row p) (x : Int) : leadingRow row 0 x = row (residue p x) := by
  apply Bool.eq_iff_iff.mpr
  rw [leadingRow_iff]
  constructor
  · intro all
    exact all x (by omega) (by omega)
  · intro hit z low high
    rwa [show z = x by omega]

/-- At most two ordinary front readings assert that a half-open interval is live. -/
def intervalRequirements (start : Int) : Nat → List Reading
  | 0 => []
  | n+1 =>
    let t := n/2
    let core : Reading := ⟨start+t,t,true,false⟩
    if n%2 = 0 then [core] else [core,⟨start+n,0,true,false⟩]

theorem intervalRequirements_exact (row : Row p) (start : Int) (width : Nat) :
    Fits (intervalRequirements start width) row ↔
      ∀ z : Int, start ≤ z → z < start+(width : Int) → row (residue p z) = true := by
  cases width with
  | zero =>
    simp only [intervalRequirements,Fits,List.not_mem_nil,false_implies,implies_true,Int.ofNat_zero,Int.add_zero,true_iff]
    intro z lo hi
    omega
  | succ n =>
    let t := n/2
    let core : Reading := ⟨start+t,t,true,false⟩
    let last : Reading := ⟨start+n,0,true,false⟩
    have coreSpec : Fits [core] row ↔
        ∀ z : Int, start ≤ z → z ≤ start+(2*t : Nat) → row (residue p z) = true := by
      rw [fits_one]
      change leadingRow row t (start+t) = true ↔ _
      rw [leadingRow_iff]
      have hi : start+(t : Int)+(t : Int) = start+(2*t : Nat) := by omega
      rw [Int.add_sub_cancel,hi]
    have lastSpec : Fits [last] row ↔ row (residue p (start+n)) = true := by
      simpa [last,leading_zero] using fits_one last row
    have div := Nat.mod_add_div n 2
    by_cases even : n%2 = 0
    · have size : 2*t = n := by dsimp [t]; omega
      change Fits (if n%2 = 0 then [core] else [core,last]) row ↔ _
      rw [if_pos even,coreSpec,size]
      constructor
      · intro current z lo hi
        exact current z lo (by omega)
      · intro current z lo hi
        exact current z lo (by omega)
    · have size : 2*t+1 = n := by dsimp [t]; omega
      change Fits (if n%2 = 0 then [core] else [core,last]) row ↔ _
      rw [if_neg even,show [core,last] = [core]++[last] from rfl,fits_append,coreSpec,lastSpec]
      constructor
      · rintro ⟨first,final⟩ z lo hi
        by_cases before : z ≤ start+(2*t : Nat)
        · exact first z lo before
        · rwa [show z = start+(n : Int) by omega]
      · intro current
        exact ⟨fun z lo hi => current z lo (by omega),current _ (by omega) (by omega)⟩

/-- A branch for one second-line reading. Positive distances are measured on the same ring. -/
inductive Branch (p : Nat) where
  | uniform
  | hole
  | run (left right : Fin (p+1)) (leftPos : 0 < left.val) (rightPos : 0 < right.val)

def Branch.Matches (row : Row p) (x : Int) : Branch p → Prop
  | .uniform => ∀ i, row i = true
  | .hole => row (residue p x) = false
  | .run left right _ _ =>
    row (residue p (x-left.val)) = false ∧ row (residue p (x+right.val)) = false ∧
      ∀ z : Int, x-(left.val : Int) < z → z < x+right.val → row (residue p z) = true

def Branch.read (branch : Branch p) (q : Reading) : Bool :=
  match branch with
  | .uniform => q.age%2 == 1
  | .hole => false
  | .run left right _ _ => readTrailDistances left.val right.val q.age q.column

private theorem left_at (x : Int) (d : Fin (p+1)) :
    leftDistance x (residue p (x-d.val)) = d.val := by
  unfold leftDistance
  rw [residue_value,Int.sub_emod_emod,show x-(x-(d.val : Int)) = d.val by omega,
    Int.emod_eq_of_lt (by omega) (by have := d.isLt; omega)]

private theorem right_at (x : Int) (d : Fin (p+1)) :
    rightDistance x (residue p (x+d.val)) = d.val := by
  unfold rightDistance
  rw [residue_value,Int.emod_sub_emod,show x+(d.val : Int)-x = d.val by omega,
    Int.emod_eq_of_lt (by omega) (by have := d.isLt; omega)]

/-- A matched run certifies the nearest dead residue in each direction. -/
theorem runDistances (row : Row p) (x : Int) (left right : Fin (p+1))
    (lp : 0 < left.val) (rp : 0 < right.val) (matched : (.run left right lp rp : Branch p).Matches row x) :
    DeadDistance row (leftDistance x) left.val ∧ DeadDistance row (rightDistance x) right.val := by
  obtain ⟨atLeft,atRight,interior⟩ := matched
  constructor
  · refine ⟨by omega,⟨_,atLeft,(left_at x left).symm⟩,?_⟩
    intro i dead
    have nonneg : 0 ≤ leftDistance x i := Int.emod_nonneg _ (by omega)
    apply Int.le_of_not_gt
    intro closer
    have live := interior (x-leftDistance x i) (by omega) (by omega)
    rw [residue_leftDistance,dead] at live
    contradiction
  · refine ⟨by omega,⟨_,atRight,(right_at x right).symm⟩,?_⟩
    intro i dead
    have nonneg : 0 ≤ rightDistance x i := Int.emod_nonneg _ (by omega)
    apply Int.le_of_not_gt
    intro closer
    have live := interior (x+rightDistance x i) (by omega) (by omega)
    rw [residue_rightDistance,dead] at live
    contradiction

private theorem sameDistance {row : Row p} {measure : Fin (p+1) → Int} {d e : Int}
    (a : DeadDistance row measure d) (b : DeadDistance row measure e) : d = e := by
  obtain ⟨i,atI,first⟩ := a.attained
  obtain ⟨j,atJ,second⟩ := b.attained
  exact Int.le_antisymm (second ▸ a.least j atJ) (first ▸ b.least i atI)

/-- In one common row, a column determines the branch, regardless of the age of its reading. -/
theorem Branch.matches_unique (row : Row p) (x : Int) (a b : Branch p)
    (fitA : a.Matches row x) (fitB : b.Matches row x) : a = b := by
  cases a with
  | uniform =>
    cases b with
    | uniform => rfl
    | hole => exact Bool.noConfusion ((fitA _).symm.trans fitB)
    | run l r lp rp => exact Bool.noConfusion ((fitA _).symm.trans fitB.1)
  | hole =>
    cases b with
    | uniform => exact Bool.noConfusion ((fitB _).symm.trans fitA)
    | hole => rfl
    | run l r lp rp =>
      have center := fitB.2.2 x (by omega) (by omega)
      exact Bool.noConfusion (center.symm.trans fitA)
  | run aL aR al ar =>
    cases b with
    | uniform => exact Bool.noConfusion ((fitB _).symm.trans fitA.1)
    | hole =>
      have center := fitA.2.2 x (by omega) (by omega)
      exact Bool.noConfusion (center.symm.trans fitB)
    | run bL bR bl br =>
      obtain ⟨leftA,rightA⟩ := runDistances row x aL aR al ar fitA
      obtain ⟨leftB,rightB⟩ := runDistances row x bL bR bl br fitB
      have leftEq := Fin.ext (Int.ofNat.inj (sameDistance leftA leftB))
      have rightEq := Fin.ext (Int.ofNat.inj (sameDistance rightA rightB))
      cases leftEq
      cases rightEq
      rfl

theorem Branch.read_exact (branch : Branch p) (q : Reading) (row : Row p) (fit : branch.Matches row q.column) :
    branch.read q = trailingRow row (fun _ => false) q.age q.column := by
  cases branch with
  | uniform => exact trailingRow_full row fit q.age q.column
  | hole =>
    rw [← moving_periodic_trail]
    exact (moving_dead (fun z => row (residue p z)) q.column fit q.age).2.symm
  | run left right lp rp =>
    obtain ⟨l,r⟩ := runDistances row q.column left right lp rp fit
    exact readTrailDistances_exact row q.column q.age left.val right.val l r

private def saturated (p : Nat) : Reading := ⟨0,p,true,false⟩

private theorem fits_saturated (row : Row p) : Fits [saturated p] row ↔ ∀ i, row i = true := by
  rw [fits_one]
  change leadingRow row p 0 = true ↔ _
  rw [leadingRow,List.all_eq_true]
  exact ⟨fun all i => all i (intervalResidues_full p _ _ (by omega) i),fun all i _ => all i⟩

def Branch.require (branch : Branch p) (x : Int) : List Reading :=
  match branch with
  | .uniform => [saturated p]
  | .hole => [⟨x,0,false,false⟩]
  | .run left right _ _ =>
    [⟨x-left.val,0,false,false⟩,⟨x+right.val,0,false,false⟩] ++
      intervalRequirements (x-left.val+1) (left.val+right.val-1)

theorem Branch.require_size (branch : Branch p) (x : Int) : (branch.require x).length ≤ 4 := by
  cases branch with
  | uniform => simp [Branch.require]
  | hole => simp [Branch.require]
  | run left right lp rp =>
    unfold Branch.require
    cases length : left.val+right.val-1 with
    | zero => simp [length,intervalRequirements]
    | succ n =>
      by_cases even : n%2 = 0 <;> simp [intervalRequirements,length,even]

theorem Branch.require_exact (branch : Branch p) (row : Row p) (x : Int) :
    Fits (branch.require x) row ↔ branch.Matches row x := by
  cases branch with
  | uniform => exact fits_saturated row
  | hole => simp [Branch.require,Branch.Matches,fits_one,leading_zero]
  | run left right lp rp =>
    change Fits ([⟨x-left.val,0,false,false⟩] ++ [⟨x+right.val,0,false,false⟩] ++
      intervalRequirements (x-left.val+1) (left.val+right.val-1)) row ↔ _
    simp only [fits_append,fits_one,leading_zero,intervalRequirements_exact,Branch.Matches]
    constructor
    · rintro ⟨⟨atLeft,atRight⟩,all⟩
      exact ⟨atLeft,atRight,fun z lo hi => all z (by omega) (by omega)⟩
    · rintro ⟨atLeft,atRight,all⟩
      exact ⟨⟨atLeft,atRight⟩,fun z lo hi => all z (by omega) (by omega)⟩

/-- Recover a branch from an indexed row without listing a whole period. -/
def Branch.ofSparse (row : SparseRow p) (x : Int) : {branch : Branch p // branch.Matches row.alive x} := by
  cases here : row.alive (residue p x) with
  | false => exact ⟨.hole,here⟩
  | true =>
    cases row.separation x with
    | uniform full => exact ⟨.uniform,full⟩
    | nearest l r nearL nearR =>
      obtain ⟨atL,atR,within⟩ := deadDistance_bounds row.alive x l r nearL nearR
      have leftPos : 0 < l := by
        have nonneg := nearL.nonneg
        apply Int.lt_of_not_ge
        intro zero
        have none : l = 0 := by omega
        simp [none,here] at atL
      have rightPos : 0 < r := by
        have nonneg := nearR.nonneg
        apply Int.lt_of_not_ge
        intro zero
        have none : r = 0 := by omega
        simp [none,here] at atR
      have leftFits : l < (p+1 : Nat) := by
        obtain ⟨i,_,equal⟩ := nearL.attained
        rw [equal]
        exact Int.emod_lt_of_pos _ (by omega)
      have rightFits : r < (p+1 : Nat) := by
        obtain ⟨i,_,equal⟩ := nearR.attained
        rw [equal]
        exact Int.emod_lt_of_pos _ (by omega)
      let left : Fin (p+1) := ⟨l.toNat,by omega⟩
      let right : Fin (p+1) := ⟨r.toNat,by omega⟩
      have leftCast : (left.val : Int) = l := Int.toNat_of_nonneg (by omega)
      have rightCast : (right.val : Int) = r := Int.toNat_of_nonneg (by omega)
      refine ⟨.run left right (by omega) (by omega),?_⟩
      simp only [Branch.Matches,leftCast,rightCast]
      exact ⟨atL,atR,fun z lo hi => within z (by omega) (by omega)⟩

theorem Branch.exists_matches (row : Row p) (x : Int) : ∃ branch : Branch p, branch.Matches row x := by
  let sparse := SparseRow.encode p row
  have same : sparse.alive = row := funext (SparseRow.alive_encode p row)
  let branch := Branch.ofSparse sparse x
  exact ⟨branch.val, same ▸ branch.property⟩

/-- The branch is part of the request. All packets refer to the same initial row. -/
structure Packet (p : Nat) where
  reading : Reading
  branch : Branch p

def TrailFits (requests : List Reading) (row : Row p) : Prop :=
  ∀ q ∈ requests, trailingRow row (fun _ => false) q.age q.column = q.live

def JointFits (front : List Reading) (packets : List (Packet p)) (row : Row p) : Prop :=
  Fits front row ∧ ∀ packet ∈ packets, packet.branch.Matches row packet.reading.column ∧
    trailingRow row (fun _ => false) packet.reading.age packet.reading.column = packet.reading.live

private def flagsAgree (packets : List (Packet p)) : Bool :=
  packets.all fun packet => packet.branch.read packet.reading == packet.reading.live

private def branchRequirements (packets : List (Packet p)) : List Reading :=
  packets.flatMap fun packet => packet.branch.require packet.reading.column

private theorem branchRequirements_exact (packets : List (Packet p)) (row : Row p) :
    Fits (branchRequirements packets) row ↔ ∀ packet ∈ packets, packet.branch.Matches row packet.reading.column := by
  constructor
  · intro fits packet present
    apply (packet.branch.require_exact row packet.reading.column).mp
    intro q listed
    exact fits q (List.mem_flatMap.mpr ⟨packet,present,listed⟩)
  · intro fits q listed
    obtain ⟨packet,member,needed⟩ := List.mem_flatMap.mp listed
    exact (packet.branch.require_exact row packet.reading.column).mpr (fits packet member) q needed

private theorem jointFits_iff (front : List Reading) (packets : List (Packet p)) (row : Row p) :
    JointFits front packets row ↔ flagsAgree packets = true ∧ Fits (front++branchRequirements packets) row := by
  rw [fits_append,branchRequirements_exact]
  simp only [JointFits,flagsAgree,List.all_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨outer,each⟩
    refine ⟨fun packet mem => ?_,outer,fun packet mem => (each packet mem).1⟩
    obtain ⟨matched,wanted⟩ := each packet mem
    exact (packet.branch.read_exact packet.reading row matched).trans wanted
  · rintro ⟨flags,outer,matched⟩
    refine ⟨outer,fun packet mem => ⟨matched packet mem,?_⟩⟩
    exact (packet.branch.read_exact packet.reading row (matched packet mem)).symm.trans (flags packet mem)

/-- Check the promised branches and reduce the mixed request to ordinary front constraints. -/
def lower (front : List Reading) (packets : List (Packet p)) : Option (List Reading) :=
  if flagsAgree packets then some (front++branchRequirements packets) else none

theorem lower_size {front : List Reading} {packets : List (Packet p)} {inputs : List Reading}
    (found : lower front packets = some inputs) : inputs.length ≤ front.length+4*packets.length := by
  have bound (xs : List (Packet p)) : (branchRequirements xs).length ≤ 4*xs.length := by
    induction xs with
    | nil => simp [branchRequirements]
    | cons packet rest ih =>
      have size := packet.branch.require_size packet.reading.column
      simp only [branchRequirements,List.flatMap_cons,List.length_append,List.length_cons] at ih ⊢
      omega
  unfold lower at found
  split at found
  · have same := Option.some.inj found
    rw [← same,List.length_append]
    exact Nat.add_le_add_left (bound packets) _
  · contradiction

theorem lower_exact (front : List Reading) (packets : List (Packet p)) (row : Row p) :
    JointFits front packets row ↔ ∃ inputs, lower front packets = some inputs ∧ Fits inputs row := by
  rw [jointFits_iff]
  cases status : flagsAgree packets <;> simp [lower,status]

/-- Construct the minimum-dead-row program under the supplied branch choices. -/
def compile (p : Nat) (origin : Int) (front : List Reading) (packets : List (Packet p)) : Option (FrontProgram p) :=
  (lower front packets).bind (compileMinDoubling p origin)

private theorem compileMin_agreement (p : Nat) (origin : Int) (requests : List Reading) :
    compileMinDoubling p origin requests = compileMin p origin requests := by
  rw [compileMinDoubling_exact,compileMinGraph_exact,compileMinJump_exact]

theorem compile_complete (p : Nat) (origin : Int) (front : List Reading) (packets : List (Packet p)) :
    (compile p origin front packets).isSome = true ↔ ∃ row : Row p, JointFits front packets row := by
  constructor
  · intro found
    obtain ⟨program,answer⟩ := Option.isSome_iff_exists.mp found
    obtain ⟨inputs,checks,compiled⟩ := Option.bind_eq_some.mp answer
    have possible : (compileMin p origin inputs).isSome = true := by
      rw [← compileMin_agreement,compiled]
      rfl
    simp only [compileMin,Option.isSome_map',solveMin_complete] at possible
    obtain ⟨row,fit⟩ := possible
    exact ⟨row,(lower_exact front packets row).mpr ⟨inputs,checks,fit⟩⟩
  · rintro ⟨row,fit⟩
    obtain ⟨inputs,checks,stands⟩ := (lower_exact front packets row).mp fit
    have possible := (solveMin_complete p inputs).mpr ⟨row,stands⟩
    simp [compile,checks,compileMin_agreement,compileMin,possible]

theorem compile_optimal {p : Nat} {origin : Int} {front : List Reading} {packets : List (Packet p)}
    {program : FrontProgram p} (found : compile p origin front packets = some program) :
    program.origin = origin ∧ program.time = 0 ∧ JointFits front packets program.row.alive ∧
      ∀ row : Row p, JointFits front packets row → zeroCount program.row.alive ≤ zeroCount row := by
  obtain ⟨inputs,checks,compiled⟩ := Option.bind_eq_some.mp found
  rw [compileMin_agreement,compileMin] at compiled
  obtain ⟨points,hit,rfl⟩ := Option.map_eq_some'.mp compiled
  refine ⟨rfl,rfl,(lower_exact ..).mpr ⟨inputs,checks,solveMin_sound hit⟩,?_⟩
  intro row fits
  obtain ⟨other,checked,stands⟩ := (lower_exact ..).mp fits
  cases Option.some.inj (checks.symm.trans checked)
  have count := solveMin_count hit
  exact count.symm ▸ solveMin_optimal hit row stands

def trailSite (origin : Int) (q : Reading) : Point :=
  (q.column,if q.upper then origin+q.age-1 else origin-q.age+1)

theorem trailFits_physical (rule : Rule) (supported : rule = life ∨ rule = highLife) (origin : Int)
    (requests : List Reading) (row : Row p) :
    TrailFits requests row ↔ ∀ q ∈ requests,
      evolve rule q.age (rowSeed origin (fun x => row (residue p x))) (trailSite origin q) = q.live := by
  have exactAt (q : Reading) : trailingRow row (fun _ => false) q.age q.column =
      evolve rule q.age (rowSeed origin (fun x => row (residue p x))) (trailSite origin q) := by
    cases side : q.upper
    · simpa [trailSite,side] using trailingRow_seed rule supported row origin q.age q.column
    · simpa [trailSite,side] using trailingRow_seed_above rule supported row origin q.age q.column
  simp only [TrailFits,exactAt]

theorem JointFits.trail {front : List Reading} {packets : List (Packet p)} {row : Row p}
    (fit : JointFits front packets row) : TrailFits (packets.map Packet.reading) row := by
  intro q listed
  obtain ⟨packet,member,rfl⟩ := List.mem_map.mp listed
  exact (fit.2 packet member).2

theorem JointFits.sharedBranch {front : List Reading} {packets : List (Packet p)} {row : Row p}
    (fit : JointFits front packets row) (a b : Packet p) (hasA : a ∈ packets) (hasB : b ∈ packets)
    (same : a.reading.column = b.reading.column) : a.branch = b.branch := by
  apply Branch.matches_unique row a.reading.column _ _ (fit.2 a hasA).1
  rw [same]
  exact (fit.2 b hasB).1

private theorem annotate (requests : List Reading) (row : Row p) (fit : TrailFits requests row) :
    ∃ packets : List (Packet p), packets.map Packet.reading = requests ∧ JointFits [] packets row := by
  induction requests with
  | nil => exact ⟨[],rfl,by simp [JointFits,Fits]⟩
  | cons q rest ih =>
    obtain ⟨packets,erased,valid⟩ := ih (fun r mem => fit r (List.mem_cons_of_mem _ mem))
    obtain ⟨branch,matched⟩ := Branch.exists_matches row q.column
    refine ⟨⟨q,branch⟩::packets,by simp [erased],valid.1,?_⟩
    intro packet member
    rcases List.mem_cons.mp member with rfl | later
    · exact ⟨matched,fit q List.mem_cons_self⟩
    · exact valid.2 packet later

/-- Branch annotations express all witnesses. This existential statement does not search for them. -/
theorem exists_annotations (p : Nat) (origin : Int) (front back : List Reading) :
    (∃ row : Row p, Fits front row ∧ TrailFits back row) ↔
      ∃ packets : List (Packet p), packets.map Packet.reading = back ∧ (compile p origin front packets).isSome = true := by
  constructor
  · rintro ⟨row,outer,tail⟩
    obtain ⟨packets,erased,valid⟩ := annotate back row tail
    exact ⟨packets,erased,(compile_complete p origin front packets).mpr ⟨row,outer,valid.2⟩⟩
  · rintro ⟨packets,rfl,found⟩
    obtain ⟨row,valid⟩ := (compile_complete p origin front packets).mp found
    exact ⟨row,valid.1,valid.trail⟩

/-- Read either moving line from the same compiled seed at arbitrary absolute ages. -/
def replay (program : FrontProgram p) (front back : List Reading) : List Bool × List Bool :=
  (FrontInverse.replay program front,back.map fun q => program.row.trail q.age q.column)

theorem replay_exact (program : FrontProgram p) (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (front back : List Reading) :
    replay program front back =
      (front.map (fun q => evolve rule q.age program.initial (q.site program.origin)),
       back.map (fun q => evolve rule q.age program.initial (trailSite program.origin q))) := by
  apply Prod.ext (FrontInverse.replay_exact program rule supported front)
  apply List.map_congr_left
  intro q _
  rw [SparseRow.trail_exact]
  cases side : q.upper
  · simpa [trailSite,side,FrontProgram.initial] using trailingRow_seed rule supported program.row.alive program.origin q.age q.column
  · simpa [trailSite,side,FrontProgram.initial] using trailingRow_seed_above rule supported program.row.alive program.origin q.age q.column

theorem compile_physical (rule : Rule) (supported : rule = life ∨ rule = highLife) {origin : Int}
    {front : List Reading} {packets : List (Packet p)} {program : FrontProgram p}
    (found : compile p origin front packets = some program) :
    program.origin = origin ∧ program.time = 0 ∧ Holds rule origin front program.initial ∧
      ∀ q ∈ packets.map Packet.reading, evolve rule q.age program.initial (trailSite origin q) = q.live := by
  obtain ⟨atOrigin,atZero,fit,_⟩ := compile_optimal found
  rw [show program.initial = rowSeed origin (fun x => program.row.alive (residue p x)) from by
    unfold FrontProgram.initial; rw [atOrigin]]
  exact ⟨atOrigin,atZero,(fits_physical rule supported origin front _).mp fit.1,
    (trailFits_physical rule supported origin _ _).mp fit.trail⟩

/-- The age-two trail read can turn off when a dead initial cell is made live. -/
theorem ageTwo_nonmonotone :
    ∃ a b : Row 6, (∀ i, a i = true → b i = true) ∧
      trailingRow a (fun _ => false) 2 0 = true ∧ trailingRow b (fun _ => false) 2 0 = false := by
  refine ⟨fun i => !(i.val == 5),fun _ => true,fun _ _ => rfl,?_,?_⟩ <;> decide

theorem ageTwo_noConjunction (positions : List (Fin 7)) :
    ¬∀ row : Row 6, trailingRow row (fun _ => false) 2 0 = positions.all row := by
  intro form
  obtain ⟨a,b,more,before,after⟩ := ageTwo_nonmonotone
  rw [form a] at before
  rw [form b] at after
  have survives : positions.all b = true := List.all_eq_true.mpr fun i mem =>
    more i (List.all_eq_true.mp before i mem)
  rw [after] at survives
  contradiction

end CVLab.PeriodicColumns.TrailInverse
