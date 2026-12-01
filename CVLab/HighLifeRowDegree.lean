import CVLab.ReflectedRowDegree

namespace CVLab.UniformRows

open BooleanInteraction

private theorem high_cofactor (a b c d : Bool) :
    Bool.xor (law true a b c) (law true a b d) = (!a && Bool.xor c d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel

private theorem agree_before (a b : Signal) (limit : Int)
    (same : ∀ y < limit, a y = b y) (age : Nat) (y : Int) (earlier : y+(age : Int) < limit) :
    replay true age a y = replay true age b y := by
  apply replay_local true age a b y
  intro z _ zb
  exact same z (by omega)

/-- The blockers along the interior side of the right characteristic. -/
def rightClear (row : Signal) (edge : Int) : Nat → Bool
  | 0 => true
  | s+1 => rightClear row edge s && !replay true s row (edge-((s+2 : Nat) : Int))

theorem high_right_cofactor_exact (a b : Signal) (edge : Int)
    (same : ∀ y < edge, a y = b y) (age : Nat) :
    Bool.xor (replay true age a (edge-(age : Int))) (replay true age b (edge-(age : Int))) =
      (Bool.xor (a edge) (b edge) && rightClear a edge age) := by
  induction age with
  | zero => simp [replay,rightClear]
  | succ s ih =>
    let y := edge-((s+1 : Nat) : Int)
    have left := agree_before a b edge same s (y-1) (by dsimp [y]; omega)
    have center := agree_before a b edge same s y (by dsimp [y]; omega)
    have next : y+1 = edge-(s : Int) := by dsimp [y]; omega
    have previous : y-1 = edge-((s+2 : Nat) : Int) := by dsimp [y]; omega
    change Bool.xor (tick true (replay true s a) y) (tick true (replay true s b) y) = _
    simp only [tick,rightClear]
    rw [← left,← center,high_cofactor,next,ih,previous]
    ac_rfl

private theorem rightClear_depends (a c : Signal) (edge : Int)
    (same : ∀ y < edge-1, a y = c y) (age : Nat) : rightClear a edge age = rightClear c edge age := by
  induction age with
  | zero => rfl
  | succ s ih =>
    have kept := agree_before a c (edge-1) same s (edge-((s+2 : Nat) : Int)) (by omega)
    simp only [rightClear,ih,kept]

/-- Along the edge of the light cone, the Boolean derivative is multiplied
    by the negation of the opposite neighbor. Those factors use neither
    the edge input nor the input immediately inside it. -/
theorem high_right_cofactor (a b c d : Signal) (edge : Int)
    (sameAB : ∀ y < edge, a y = b y) (sameCD : ∀ y < edge, c y = d y)
    (sameAC : ∀ y < edge-1, a y = c y)
    (edgeDifference : Bool.xor (a edge) (b edge) = Bool.xor (c edge) (d edge))
    (age : Nat) :
    Bool.xor (replay true age a (edge-(age : Int))) (replay true age b (edge-(age : Int))) =
      Bool.xor (replay true age c (edge-(age : Int))) (replay true age d (edge-(age : Int))) := by
  rw [high_right_cofactor_exact a b edge sameAB,high_right_cofactor_exact c d edge sameCD,
    rightClear_depends a c edge sameAC,edgeDifference]

theorem high_left_cofactor (a b c d : Signal) (edge : Int)
    (sameAB : ∀ y, edge < y → a y = b y) (sameCD : ∀ y, edge < y → c y = d y)
    (sameAC : ∀ y, edge+1 < y → a y = c y)
    (edgeDifference : Bool.xor (a edge) (b edge) = Bool.xor (c edge) (d edge))
    (age : Nat) :
    Bool.xor (replay true age a (edge+(age : Int))) (replay true age b (edge+(age : Int))) =
      Bool.xor (replay true age c (edge+(age : Int))) (replay true age d (edge+(age : Int))) := by
  have mirrored := high_right_cofactor (reflect a) (reflect b) (reflect c) (reflect d) (-edge)
    (fun y h => sameAB (-y) (by omega)) (fun y h => sameCD (-y) (by omega))
    (fun y h => sameAC (-y) (by omega)) (by simpa [reflect] using edgeDifference) age
  simpa only [replay_reflect,reflect,show -(-edge-(age : Int)) = edge+(age : Int) by omega] using mirrored

def masked {α : Type} [DecidableEq α] (sites : List α) (input : α → Bool) : α → Bool :=
  fun i => if i ∈ sites then false else input i

private theorem masked_append {α : Type} [DecidableEq α] (xs ys : List α) (input : α → Bool) :
    masked xs (masked ys input) = masked (xs++ys) input := by
  funext i
  by_cases here : i ∈ xs <;> by_cases there : i ∈ ys <;> simp [masked,List.mem_append,here,there]

private theorem masked_except (time : Nat) (slot : Fin (2*time+1)) (input : Fin (2*time+1) → Bool)
    (y : Int) (apart : y ≠ windowAddress time slot) :
    fromWindow time (masked [slot] input) y = fromWindow time input y := by
  by_cases inCone : -(time : Int) ≤ y ∧ y ≤ (time : Int)
  · obtain ⟨i,rfl⟩ := windowAddress_onto time y inCone.1 inCone.2
    have no : i ≠ slot := fun eq => apart (congrArg (windowAddress time) eq)
    simp [fromWindow_read,masked,no]
  · have bad : ¬ (0 ≤ y+(time : Int) ∧ y+(time : Int) < ((2*time+1 : Nat) : Int)) := by omega
    simp only [fromWindow,dif_neg bad]

private theorem masked_reads (time : Nat) (slot : Fin (2*time+1)) (input : Fin (2*time+1) → Bool) :
    fromWindow time (masked [slot] input) (windowAddress time slot) = false := by
  simp [fromWindow_read,masked]

private theorem xor_split (a b c d : Bool) (cofactor : Bool.xor a b = Bool.xor c d) :
    a = Bool.xor (Bool.xor b c) d := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp at cofactor ⊢

private def EdgeIdentity {α : Type} [DecidableEq α] (f : (α → Bool) → Bool) (l n : α) : Prop :=
  ∀ input, f input = Bool.xor (Bool.xor (f (masked [l] input)) (f (masked [n] input)))
    (f (masked [l] (masked [n] input)))

private theorem high_edge_identity (time : Nat) (l n : Fin (2*time+1)) (sign : Bool)
    (outer : windowAddress time l = (if sign then (time : Int) else -(time : Int)))
    (next : windowAddress time n = (if sign then (time : Int)-1 else -(time : Int)+1)) :
    EdgeIdentity (windowReadout true time) l n := by
  intro input
  let a := fromWindow time input
  let b := fromWindow time (masked [l] input)
  let c := fromWindow time (masked [n] input)
  let d := fromWindow time (masked [l] (masked [n] input))
  have atOuter : fromWindow time (masked [n] input) (windowAddress time l) =
      fromWindow time input (windowAddress time l) := by
    apply masked_except
    cases sign <;> simp only [if_true,Bool.false_eq_true,if_false] at outer next <;> omega
  have base : Bool.xor (a (windowAddress time l)) (b (windowAddress time l)) =
    Bool.xor (c (windowAddress time l)) (d (windowAddress time l)) := by
    simp only [a,b,c,d,masked_reads,atOuter]
  have ab (y : Int) (away : y ≠ windowAddress time l) : a y = b y := (masked_except _ _ _ _ away).symm
  have cd (y : Int) (away : y ≠ windowAddress time l) : c y = d y := (masked_except _ _ _ _ away).symm
  have ac (y : Int) (away : y ≠ windowAddress time n) : a y = c y := (masked_except _ _ _ _ away).symm
  apply xor_split
  change Bool.xor (replay true time a 0) (replay true time b 0) =
    Bool.xor (replay true time c 0) (replay true time d 0)
  cases sign
  · simp only [Bool.false_eq_true,if_false] at outer next
    rw [outer] at base
    have difference := high_left_cofactor a b c d (-(time : Int))
      (fun y hy => ab y (by omega)) (fun y hy => cd y (by omega))
      (fun y hy => ac y (by omega)) base time
    simpa only [show -(time : Int)+(time : Int) = 0 by omega] using difference
  · simp only [if_true] at outer next
    rw [outer] at base
    have difference := high_right_cofactor a b c d (time : Int)
      (fun y hy => ab y (by omega)) (fun y hy => cd y (by omega))
      (fun y hy => ac y (by omega)) base time
    simpa only [Int.sub_self] using difference

private theorem masked_has_support {n : Nat} (f : (Fin n → Bool) → Bool) (mask : List (Fin n))
    (drop : Fin n) (absent : drop ∈ mask) :
    DependsOnSlots (State := fun _ : Fin n => Bool) ((List.finRange n).erase drop)
      (fun input => f (masked mask input)) := by
  intro a b agree
  apply congrArg f
  funext i
  by_cases inMask : i ∈ mask
  · simp [masked,inMask]
  · have different : i ≠ drop := fun eq => inMask (eq.symm ▸ absent)
    simpa only [masked,if_neg inMask] using agree i ((List.mem_erase_of_ne different).mpr (mem_finRange i))

/-- Any ANF coefficient that contains either extreme adjacent pair is
    zero. In fact the corresponding mixed difference vanishes at every input. -/
theorem high_window_edge_cancellation (time : Nat) (outer inner : Fin (2*time+1)) (right : Bool)
    (outerAt : windowAddress time outer = (if right then (time : Int) else -(time : Int)))
    (innerAt : windowAddress time inner = (if right then (time : Int)-1 else -(time : Int)+1))
    (support : List (Fin (2*time+1))) (hasOuter : outer ∈ support) (hasInner : inner ∈ support) :
    slotDifferences (support.map booleanChange) (windowReadout true time) = zeroObservation := by
  let f := windowReadout true time
  let a := fun input => f (masked [outer] input)
  let b := fun input => f (masked [inner] input)
  let c := fun input => f (masked [outer,inner] input)
  have split : f = addObservation (addObservation a b) c := by
    funext input
    simpa only [addObservation,a,b,c,masked_append,List.cons_append,List.nil_append] using
      high_edge_identity time outer inner right outerAt innerAt input
  have vanish (drop : Fin (2*time+1)) (mask : List (Fin (2*time+1)))
      (inSupport : drop ∈ support) (inMask : drop ∈ mask) :
      slotDifferences (support.map booleanChange) (fun input => f (masked mask input)) = zeroObservation := by
    apply slotDifferences_zero_of_absent (masked_has_support _ _ _ inMask)
    refine ⟨booleanChange drop,List.mem_map_of_mem inSupport,?_⟩
    exact (finRange_distinct _).not_mem_erase
  change slotDifferences (support.map booleanChange) f = _
  rw [split,slotDifferences_add,slotDifferences_add,
    show slotDifferences (support.map booleanChange) a = _ from vanish outer _ hasOuter (by simp),
    show slotDifferences (support.map booleanChange) b = _ from vanish inner _ hasInner (by simp),
    show slotDifferences (support.map booleanChange) c = _ from vanish outer _ hasOuter (by simp)]
  rfl

private theorem degree_mask_two {n : Nat} (f : (Fin n → Bool) → Bool) (sites : List (Fin n))
    (i j : Fin n) (distinct : i ≠ j) (first : i ∈ sites) (second : j ∈ sites) :
    SlotDegree (State := fun _ : Fin n => Bool) (n-2) (fun input => f (masked sites input)) := by
  let domain := ((List.finRange n).erase i).erase j
  have spentI : ((List.finRange n).erase i).length = n-1 := by
    rw [List.length_erase_of_mem (mem_finRange i),List.length_finRange]
  have jAvailable : j ∈ (List.finRange n).erase i := (List.mem_erase_of_ne (Ne.symm distinct)).mpr (mem_finRange j)
  have spentJ : domain.length = n-2 := by
    dsimp only [domain]
    rw [List.length_erase_of_mem jAvailable,spentI]
    omega
  refine .generator ⟨domain,by omega,?_⟩
  intro a b agree
  apply congrArg f
  funext k
  by_cases inside : k ∈ sites
  · simp [masked,inside]
  · have ki : k ≠ i := fun eq => inside (eq.symm ▸ first)
    have kj : k ≠ j := fun eq => inside (eq.symm ▸ second)
    have included : k ∈ domain :=
      (List.mem_erase_of_ne kj).mpr ((List.mem_erase_of_ne ki).mpr (mem_finRange k))
    simpa only [masked,if_neg inside] using agree k included

private theorem edge_degree_of_slices {n degree : Nat} (f : (Fin n → Bool) → Bool) (ll ln rr rn : Fin n)
    (left : EdgeIdentity f ll ln) (right : EdgeIdentity f rr rn)
    (bounds : ∀ i : Fin n, i = ll ∨ i = ln → ∀ j : Fin n, j = rr ∨ j = rn →
      SlotDegree (State := fun _ : Fin n => Bool) degree (fun input => f (masked [j,i] input))) :
    SlotDegree (State := fun _ : Fin n => Bool) degree f := by
  have narrow (i j : Fin n) (li : i = ll ∨ i = ln) (rj : j = rr ∨ j = rn) (extra : List (Fin n)) :
      SlotDegree (State := fun _ : Fin n => Bool) degree (fun input => f (masked ([j,i]++extra) input)) := by
    have restrict := slotDegree_pullback (State := fun _ : Fin n => Bool)
      (Other := fun _ : Fin n => Bool) (fun i b => if i ∈ extra then false else b) (bounds i li j rj)
    change SlotDegree degree (fun input => f (masked [j,i] (masked extra input))) at restrict
    simpa only [masked_append] using restrict
  have order (a b : List (Fin n)) (same : ∀ i, i ∈ a ↔ i ∈ b) :
      (fun input => f (masked a input)) = fun input => f (masked b input) := by
    funext input
    apply congrArg f
    funext i
    by_cases inside : i ∈ a
    · simp only [masked,if_pos inside,if_pos ((same i).mp inside)]
    · simp only [masked,if_neg inside,if_neg (fun h => inside ((same i).mpr h))]
  have compress (lhs extra : List (Fin n)) (i : Fin n) (known : i = ll ∨ i = ln)
      (members : ∀ k, k ∈ lhs ↔ k = i ∨ k ∈ extra) :
      SlotDegree (State := fun _ : Fin n => Bool) degree (fun input => f (masked lhs input)) := by
    have eq : (fun input => f (masked lhs input)) = fun input =>
        addObservation
          (addObservation (fun input => f (masked ([rr]++lhs) input)) (fun input => f (masked ([rn]++lhs) input)))
          (fun input => f (masked ([rr,rn]++lhs) input)) input := by
      funext input
      have h := right (masked lhs input)
      simpa only [addObservation,masked_append,List.cons_append,List.nil_append] using h
    rw [eq]
    have a := order ([rr]++lhs) ([rr,i]++extra) (fun k => by simp [members k])
    have b := order ([rn]++lhs) ([rn,i]++extra) (fun k => by simp [members k])
    have c := order ([rr,rn]++lhs) ([rr,i]++rn::extra)
      (fun k => by
        simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false,members k]
        constructor
        · rintro ((p | p) | p | p)
          · exact Or.inl (Or.inl p)
          · exact Or.inr (Or.inl p)
          · exact Or.inl (Or.inr p)
          · exact Or.inr (Or.inr p)
        · rintro ((p | p) | p | p)
          · exact Or.inl (Or.inl p)
          · exact Or.inr (Or.inl p)
          · exact Or.inl (Or.inr p)
          · exact Or.inr (Or.inr p))
    exact .add (.add (a ▸ narrow i rr known (Or.inl rfl) extra) (b ▸ narrow i rn known (Or.inr rfl) extra))
      (c ▸ narrow i rr known (Or.inl rfl) (rn::extra))
  have split : f = fun input => addObservation
      (addObservation (fun input => f (masked [ll] input)) (fun input => f (masked [ln] input)))
      (fun input => f (masked [ll,ln] input)) input := by
    funext input
    simpa only [addObservation,masked_append,List.cons_append,List.nil_append] using left input
  rw [split]
  exact .add (.add (compress [ll] [] ll (Or.inl rfl) (by simp)) (compress [ln] [] ln (Or.inr rfl) (by simp)))
    (compress [ll,ln] [ln] ll (Or.inl rfl) (by simp))

private theorem edge_degree {n : Nat} (f : (Fin n → Bool) → Bool) (ll ln rr rn : Fin n)
    (apart : (ll ≠ rr ∧ ll ≠ rn) ∧ ln ≠ rr ∧ ln ≠ rn)
    (left : EdgeIdentity f ll ln) (right : EdgeIdentity f rr rn) :
    SlotDegree (State := fun _ : Fin n => Bool) (n-2) f := by
  apply edge_degree_of_slices f ll ln rr rn left right
  intro i atL j atR
  have distinct : i ≠ j := by
    rcases atL with rfl | rfl <;> rcases atR with rfl | rfl
    · exact apart.1.1
    · exact apart.1.2
    · exact apart.2.1
    · exact apart.2.2
  exact degree_mask_two f [j,i] i j distinct (by simp) (by simp)

/-- From time two onward, neither of the two extreme adjacent pairs can
    occur together in an ANF monomial. Both pairs are disjoint. -/
theorem high_window_degree_upper (time : Nat) (large : 2 ≤ time) :
    SlotDegree (State := fun _ : Fin (2*time+1) => Bool) (2*time-1) (windowReadout true time) := by
  let l : Fin (2*time+1) := ⟨0,by omega⟩
  let ln : Fin (2*time+1) := ⟨1,by omega⟩
  let r : Fin (2*time+1) := ⟨2*time,by omega⟩
  let rn : Fin (2*time+1) := ⟨2*time-1,by omega⟩
  have distinct : (l ≠ r ∧ l ≠ rn) ∧ ln ≠ r ∧ ln ≠ rn := by
    constructor <;> constructor <;> intro same <;>
      have h := congrArg Fin.val same <;> simp only [l,ln,r,rn,Fin.val_mk] at h <;> omega
  have left := high_edge_identity time l ln false (by simp [windowAddress,l])
    (by simp [windowAddress,ln]; omega)
  have right := high_edge_identity time r rn true (by simp [windowAddress,r]; omega)
    (by simp only [windowAddress,rn,Fin.val_mk,ite_true]; omega)
  have upper := edge_degree (windowReadout true time) l ln r rn distinct left right
  simpa only [show 2*time+1-2 = 2*time-1 by omega] using upper

/-- Assignment of one zero at each end reduces the full degree question
    to four subcubes. Other slices are restrictions of these four. -/
theorem high_degree_of_edge_slices (time degree : Nat) (large : 2 ≤ time)
    (bounds : ∀ i j : Fin (2*time+1), (i.val = 0 ∨ i.val = 1) → (j.val = 2*time ∨ j.val = 2*time-1) →
      SlotDegree (State := fun _ : Fin (2*time+1) => Bool) degree
        (fun input => windowReadout true time (masked [j,i] input))) :
    SlotDegree (State := fun _ : Fin (2*time+1) => Bool) degree (windowReadout true time) := by
  let l : Fin (2*time+1) := ⟨0,by omega⟩
  let ln : Fin (2*time+1) := ⟨1,by omega⟩
  let r : Fin (2*time+1) := ⟨2*time,by omega⟩
  let rn : Fin (2*time+1) := ⟨2*time-1,by omega⟩
  have left := high_edge_identity time l ln false (by simp [windowAddress,l])
    (by simp [windowAddress,ln]; omega)
  have right := high_edge_identity time r rn true (by simp [windowAddress,r]; omega)
    (by simp only [windowAddress,rn,Fin.val_mk,ite_true]; omega)
  apply edge_degree_of_slices _ l ln r rn left right
  intro i iIs j jIs
  exact bounds i j (iIs.imp (congrArg Fin.val) (congrArg Fin.val))
    (jIs.imp (congrArg Fin.val) (congrArg Fin.val))

theorem high_planar_row_degree_upper (time : Nat) (large : 2 ≤ time) (p : Point) :
    SlotDegree (State := fun _ : Int => Bool) (2*time-1) (fun row : Signal => evolve highLife time (place row) p) := by
  have equal : (fun row : Signal => evolve highLife time (place row) p) =
      (fun row => windowReadout true time (fun i => row (p.2+windowAddress time i))) := by
    funext row
    rw [show evolve highLife time (place row) = place (replay true time row) from replay_exact true row time]
    exact replay_window true time row p.2
  rw [equal]
  exact reindex (fun i => p.2+windowAddress time i) (high_window_degree_upper time large)

private def sharpProbe : (time : Nat) → List (Fin (2*time+1))
  | 2 => [0,2,3]
  | 3 => [0,2,3,4,5]
  | 4 => [1,2,3,4,5,6,8]
  | _ => []

theorem high_window_degree_small (time : Nat) (lo : 2 ≤ time) (hi : time ≤ 4) :
    ExactDegree (2*time-1) (windowReadout true time) := by
  have cases : time = 2 ∨ time = 3 ∨ time = 4 := by omega
  refine ⟨high_window_degree_upper time lo,?_⟩
  have distinct : (sharpProbe time).Nodup := by
    rcases cases with rfl | rfl | rfl <;> decide +kernel
  have nonzero :
      slotDifferences ((sharpProbe time).map booleanChange) (windowReadout true time) (fun _ => false) = true := by
    rcases cases with rfl | rfl | rfl <;> decide +kernel
  have size : (sharpProbe time).length = 2*time-1 := by
    rcases cases with rfl | rfl | rfl <;> decide +kernel
  intro degree short
  exact probe_lower _ _ distinct nonzero degree (by rw [size]; exact short)

end CVLab.UniformRows
