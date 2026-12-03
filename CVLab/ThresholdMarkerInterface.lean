import CVLab.ThresholdSeamClosure
import Std.Data.TreeSet

namespace CVLab.ThresholdSeamClosure.MarkerInterface

open HighLifeRowBlocks HighLifeRowBlocks.Clause
open IndependentGliderQueries (Thresholds grid)

variable {m k : Nat} {widths : Fin m → Nat}

abbrev Name (m : Nat) := Fin m × Nat

def source (e : Seam widths) : Name m := (e.src,e.trigger.val)
def target (e : Seam widths) : Name m := (e.dst,e.target.val)

def bit (thresholds : Thresholds widths) (name : Name m) : Bool :=
  decide ((thresholds name.1).val ≤ name.2)

private def markerNames (seams : List (Seam widths)) (pins : List (Name m × Bool)) (expose : Fin k → Name m) :
    List (Name m) := seams.flatMap (fun e => [source e,target e]) ++ pins.map Prod.fst ++ (List.finRange k).map expose

private def positions (names : List (Name m)) (i : Fin m) : List Nat :=
  (names.filterMap (fun p => if p.1 = i then some p.2 else none)).mergeSort

private theorem mem_positions (names : List (Name m)) (i : Fin m) (x : Nat) :
    x ∈ positions names i ↔ (i,x) ∈ names := by
  simp only [positions,List.mem_mergeSort,List.mem_filterMap]
  constructor
  · rintro ⟨⟨j,y⟩,mem,eq⟩
    by_cases same : j = i
    · simp [same] at eq
      subst j
      simpa [eq] using mem
    · simp [same] at eq
  · exact fun used => ⟨(i,x),used,by simp⟩

private theorem positions_sorted (names : List (Name m)) (i : Fin m) : (positions names i).Pairwise (· ≤ ·) := by
  unfold positions
  apply (List.sorted_mergeSort (le := fun a b : Nat => decide (a ≤ b)) ?_ ?_ _).imp
  · exact fun value => of_decide_eq_true value
  · exact fun _ _ _ ab bc => decide_eq_true (Nat.le_trans (of_decide_eq_true ab) (of_decide_eq_true bc))
  · intro a b
    simp only [Bool.or_eq_true,decide_eq_true_eq]
    exact Nat.le_total a b

private def adjacent (lane : Fin m) : List Nat → List (Clause (Name m))
  | a :: b :: rest => .arrow (lane,a) (lane,b) :: adjacent lane (b :: rest)
  | _ => []

private theorem adjacent_sound (lane : Fin m) (slots : List Nat) (model : Name m → Bool)
    (sorted : slots.Pairwise (· ≤ ·))
    (fits : ∀ a ∈ slots, ∀ b ∈ slots, a ≤ b → model (lane,a) = true → model (lane,b) = true) :
    (adjacent lane slots).all (eval model) = true := by
  cases slots with
  | nil => rfl
  | cons a rest =>
    cases rest with
    | nil => rfl
    | cons b tail =>
      obtain ⟨head,next⟩ := List.pairwise_cons.mp sorted
      simp only [adjacent,List.all_cons,Bool.and_eq_true]
      refine ⟨?_,adjacent_sound lane (b::tail) model next (fun a ha b hb =>
        fits a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))⟩
      cases hit : model (lane,a)
      · simp [eval,hit]
      · simpa [eval,hit] using fits a (by simp) b (by simp) (head b (by simp)) hit
termination_by slots.length

private theorem adjacent_complete (lane : Fin m) (slots : List Nat) (model : Name m → Bool)
    (ordered : slots.Pairwise (· ≤ ·)) (fits : (adjacent lane slots).all (eval model) = true) :
    ∀ a ∈ slots, ∀ b ∈ slots, a ≤ b → model (lane,a) = true → model (lane,b) = true := by
  intro a usedA b usedB order on
  cases slots with
  | nil => simp at usedA
  | cons x rest =>
    cases rest with
    | nil =>
      have eq : a = b := (List.mem_singleton.mp usedA).trans (List.mem_singleton.mp usedB).symm
      simpa [eq] using on
    | cons y tail =>
      obtain ⟨head,restOrder⟩ := List.pairwise_cons.mp ordered
      have ⟨first,later⟩ : eval model (.arrow (lane,x) (lane,y)) = true ∧
          (adjacent lane (y::tail)).all (eval model) = true := by simpa [adjacent] using fits
      rcases List.mem_cons.mp usedB with rfl | further
      · have aEq : a = b := by
          rcases List.mem_cons.mp usedA with rfl | inside
          · rfl
          · exact Nat.le_antisymm order (head a inside)
        simpa [aEq] using on
      · rcases List.mem_cons.mp usedA with rfl | furtherA
        · have yOn : model (lane,y) = true := by simpa [eval,on] using first
          rcases List.mem_cons.mp further with rfl | furtherB
          · exact yOn
          · exact adjacent_complete lane (y::tail) model restOrder later y (by simp) b further
              ((List.pairwise_cons.mp restOrder).1 b furtherB) yOn
        · exact adjacent_complete lane (y::tail) model restOrder later a furtherA b further order on
termination_by slots.length

private def aboveBounds (widths : Fin m → Nat) (names : List (Name m)) : List (Clause (Name m)) :=
  names.filterMap (fun name => if widths name.1 ≤ name.2 then some (.pin name true) else none)

private def usedLanes (names : List (Name m)) : List (Fin m) :=
  (Std.TreeSet.ofList (names.map Prod.fst)).toList

private theorem absent_positions {names : List (Name m)} {i : Fin m} (absent : i ∉ usedLanes names) :
    positions names i = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro x used
  apply absent
  apply Std.TreeSet.mem_toList.mpr
  apply Std.TreeSet.mem_ofList.mpr
  exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨(i,x),(mem_positions ..).mp used,rfl⟩)

def clauses (seams : List (Seam widths)) (pins : List (Name m × Bool)) (expose : Fin k → Name m) :
    List (Clause (Name m)) :=
  let names := markerNames seams pins expose
  seams.map (fun e => .arrow (source e) (target e)) ++ pins.map (fun (n,v) => .pin n v) ++
    aboveBounds widths names ++ (usedLanes names).flatMap (fun i => adjacent i (positions names i))

def compile (seams : List (Seam widths)) (pins : List (Name m × Bool)) (expose : Fin k → Name m) : Summary k :=
  summarizeLocal (clauses seams pins expose) expose

private def lower (model : Name m → Bool) (i : Fin m) (base : Nat) (slots : List Nat) : Nat :=
  slots.foldl (fun cut slot => if model (i,slot) then min cut slot else cut) base

private theorem lower_spec (model : Name m → Bool) (i : Fin m) (base : Nat) (slots : List Nat) (x : Nat) :
    lower model i base slots ≤ x ↔ base ≤ x ∨ ∃ n ∈ slots, model (i,n) = true ∧ n ≤ x := by
  induction slots generalizing base with
  | nil => simp [lower]
  | cons a rest ih =>
    change lower model i (if model (i,a) then min base a else base) rest ≤ x ↔ _
    rw [ih]
    have minLe : min base a ≤ x ↔ base ≤ x ∨ a ≤ x := by omega
    cases value : model (i,a) <;> simp [value,minLe,or_assoc]

private def witness (widths : Fin m → Nat) (names : List (Name m)) (model : Name m → Bool) : Thresholds widths :=
  fun i => ⟨lower model i (widths i) (positions names i),
    Nat.lt_succ_of_le ((lower_spec model i _ _ _).mpr (Or.inl (Nat.le_refl _)))⟩

private theorem witness_bits (names : List (Name m)) (model : Name m → Bool)
    (bounded : ∀ p ∈ names, widths p.1 ≤ p.2 → model p = true)
    (ordered : ∀ i, (adjacent i (positions names i)).all (eval model) = true)
    (name : Name m) (used : name ∈ names) : bit (witness widths names model) name = model name := by
  obtain ⟨i,x⟩ := name
  apply Bool.eq_iff_iff.mpr
  change decide (lower model i (widths i) (positions names i) ≤ x) = true ↔ _
  rw [decide_eq_true_eq,lower_spec]
  constructor
  · rintro (cap | ⟨k,mem,live,before⟩)
    · exact bounded _ used cap
    · exact adjacent_complete i _ model (positions_sorted ..) (ordered i) k mem x ((mem_positions ..).mpr used) before live
  · intro live
    exact Or.inr ⟨x,(mem_positions ..).mpr used,live,Nat.le_refl _⟩

theorem clauses_exact (seams : List (Seam widths)) (pins : List (Name m × Bool)) (expose : Fin k → Name m)
    (values : Fin k → Bool) :
    (∃ model : Name m → Bool, (clauses seams pins expose).all (eval model) = true ∧ ∀ i, model (expose i) = values i) ↔
      ∃ thresholds : Thresholds widths,
        (∀ e ∈ seams, e.fits (fun j => (thresholds j).val)) ∧
        (∀ p ∈ pins, bit thresholds p.1 = p.2) ∧ ∀ i, bit thresholds (expose i) = values i := by
  let names := markerNames seams pins expose
  have onEnds (e : Seam widths) (used : e ∈ seams) : source e ∈ names ∧ target e ∈ names := by
    simp only [names,markerNames,List.mem_append]
    exact ⟨Or.inl (Or.inl (List.mem_flatMap.mpr ⟨e,used,by simp⟩)),Or.inl (Or.inl (List.mem_flatMap.mpr ⟨e,used,by simp⟩))⟩
  have onPins (p : Name m × Bool) (used : p ∈ pins) : p.1 ∈ names := by
    simp only [names,markerNames,List.mem_append,List.mem_map]
    exact Or.inl (Or.inr ⟨p,used,rfl⟩)
  have onExpose (i : Fin k) : expose i ∈ names := by
    simp only [names,markerNames,List.mem_append,List.mem_map,mem_finRange,true_and]
    exact Or.inr ⟨i,rfl⟩
  have widthPins (model : Name m → Bool) : (aboveBounds widths names).all (eval model) = true ↔
      ∀ p ∈ names, widths p.1 ≤ p.2 → model p = true := by
    rw [List.all_eq_true]
    constructor
    · intro check p used above
      have mem : .pin p true ∈ aboveBounds widths names := List.mem_filterMap.mpr ⟨p,used,by simp [above]⟩
      simpa [eval] using check _ mem
    · intro check c used
      obtain ⟨p,listed,got⟩ := List.mem_filterMap.mp used
      by_cases above : widths p.1 ≤ p.2
      · have eq : .pin p true = c := Option.some.inj (by simpa [above] using got)
        subst c
        simp [eval,check p listed above]
      · simp [above] at got
  have namedLanes (model : Name m → Bool) : ((usedLanes names).all fun i =>
      (adjacent i (positions names i)).all (eval model)) = true ↔
      ∀ i, (adjacent i (positions names i)).all (eval model) = true := by
    rw [List.all_eq_true]
    constructor
    · intro check i
      by_cases seen : i ∈ usedLanes names
      · exact check i seen
      · rw [absent_positions seen]
        rfl
    · exact fun check i _ => check i
  have clauseChecks (model : Name m → Bool) : (clauses seams pins expose).all (eval model) = true ↔
      (∀ e ∈ seams, eval model (.arrow (source e) (target e)) = true) ∧
      (∀ p ∈ pins, model p.1 = p.2) ∧ (∀ p ∈ names, widths p.1 ≤ p.2 → model p = true) ∧
      ∀ i, (adjacent i (positions names i)).all (eval model) = true := by
    change ((seams.map (fun e => Clause.arrow (source e) (target e)) ++ pins.map (fun p : Name m × Bool => Clause.pin p.1 p.2) ++
      aboveBounds widths names ++ (usedLanes names).flatMap (fun i => adjacent i (positions names i))).all (eval model) = true) ↔ _
    simp only [List.all_append,Bool.and_eq_true,and_assoc,List.all_flatMap,widthPins,namedLanes]
    rw [List.all_eq_true,List.all_eq_true]
    simp only [List.mem_map,forall_exists_index,and_imp]
    constructor
    · rintro ⟨arrows,fixed,upper,ordered⟩
      exact ⟨fun e used => arrows _ _ used rfl,fun p used => by simpa [eval] using fixed _ p used rfl,upper,ordered⟩
    · rintro ⟨arrows,fixed,upper,ordered⟩
      exact ⟨fun c e used eq => eq ▸ arrows e used,fun c p used eq => by
        rw [← eq]
        simpa [eval] using fixed p used,upper,ordered⟩
  constructor
  · rintro ⟨model,legal,outputs⟩
    obtain ⟨edges,fixed,bounded,ordered⟩ := (clauseChecks model).mp legal
    let thresholds := witness widths names model
    have agrees (n : Name m) (used : n ∈ names) : bit thresholds n = model n := witness_bits names model bounded ordered n used
    refine ⟨thresholds,fun e used active => ?_,fun p used => (agrees _ (onPins p used)).trans (fixed p used),
      fun i => (agrees _ (onExpose i)).trans (outputs i)⟩
    have ⟨src,dst⟩ := onEnds e used
    have live : model (source e) = true := (agrees _ src).symm.trans (decide_eq_true active)
    have next : model (target e) = true := by simpa [eval,live] using edges e used
    exact of_decide_eq_true ((agrees _ dst).trans next)
  · rintro ⟨thresholds,fits,on,outputs⟩
    refine ⟨bit thresholds,(clauseChecks _).mpr ⟨?_,on,?_,?_⟩,outputs⟩
    · intro e used
      cases hit : bit thresholds (source e)
      · simp [eval,hit]
      · have active : (thresholds e.src).val ≤ e.trigger.val := of_decide_eq_true hit
        have next : bit thresholds (target e) = true := decide_eq_true (fits e used active)
        simp [eval,hit,next]
    · intro p _ cap
      exact decide_eq_true (Nat.le_trans (Nat.le_of_lt_succ (thresholds p.1).isLt) cap)
    · intro i
      apply adjacent_sound _ _ _ (positions_sorted ..)
      intro a _ b _ order on
      exact decide_eq_true (Nat.le_trans (of_decide_eq_true on) order)

theorem compile_exact (seams : List (Seam widths)) (pins : List (Name m × Bool)) (expose : Fin k → Name m)
    (values : Fin k → Bool) : (compile seams pins expose).Accepts values ↔
      ∃ thresholds : Thresholds widths,
        (∀ e ∈ seams, e.fits (fun j => (thresholds j).val)) ∧
        (∀ p ∈ pins, bit thresholds p.1 = p.2) ∧ ∀ i, bit thresholds (expose i) = values i := by
  rw [compile,summarizeLocal_exact,clauses_exact]

open DelayedBlocks.Dense.Named.LifeHistory.RectangleCover

structure Observation (widths : Fin m → Nat) where
  time : Nat
  lane : Fin m
  slot : Fin (widths lane)

def Observation.name (p : Observation widths) : Name m := (p.lane,p.slot.val)

def Observation.read (rule : Rule) (thresholds : Thresholds widths) (p : Observation widths) : Bool :=
  evolve rule p.time ((grid widths thresholds).decode 0) (Glider.marker p.time (p.lane.val : Int) (p.slot.val : Int))

theorem Observation.read_exact (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (thresholds : Thresholds widths) (p : Observation widths) : p.read rule thresholds = bit thresholds p.name := by
  rw [Observation.read,← IndependentGliderQueries.read_exact rule supported]
  exact IndependentGliderQueries.marker_read widths thresholds p.time p.lane p.slot

def compilePhysical (seams : List (Seam widths)) (pins : List (Observation widths × Bool))
    (expose : Fin k → Observation widths) : Summary k :=
  compile seams (pins.map (fun (p,v) => (p.name,v))) (Observation.name ∘ expose)

theorem compilePhysical_exact (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (seams : List (Seam widths)) (pins : List (Observation widths × Bool))
    (expose : Fin k → Observation widths) (values : Fin k → Bool) :
    (compilePhysical seams pins expose).check values = true ↔
      ∃ thresholds : Thresholds widths,
        (∀ e ∈ seams, e.fits (fun i => (thresholds i).val)) ∧
        (∀ p ∈ pins, p.1.read rule thresholds = p.2) ∧ ∀ i, (expose i).read rule thresholds = values i := by
  rw [Summary.check_exact,compilePhysical,compile_exact]
  simp only [Observation.read_exact rule supported,Function.comp_apply]
  constructor
  · rintro ⟨thresholds,fits,fixed,ports⟩
    exact ⟨thresholds,fits,fun p used => fixed _ (List.mem_map.mpr ⟨p,used,rfl⟩),ports⟩
  · rintro ⟨thresholds,fits,fixed,ports⟩
    refine ⟨thresholds,fits,?_,ports⟩
    intro p used
    obtain ⟨who,mem,rfl⟩ := List.mem_map.mp used
    exact fixed who mem

namespace Examples

private abbrev widthOne : Fin 2 → Nat := fun _ => 1
private def seam : List (Seam widthOne) := [⟨0,0,1,0⟩]

private def left : Observation widthOne := ⟨0,0,0⟩
private def right : Observation widthOne := ⟨19,1,0⟩

/-- The two marginal answers are possible, but their shared request has no solution. -/
theorem joint_gap :
    (compilePhysical seam [] (fun (_ : Fin 1) => left)).check (fun _ => true) = true ∧
    (compilePhysical seam [] (fun (_ : Fin 1) => right)).check (fun _ => false) = true ∧
    (compilePhysical seam [(left,true)] (fun (_ : Fin 1) => right)).check (fun _ => false) = false := by
  refine ⟨?_,?_,?_⟩
  · rw [Summary.check_exact,compilePhysical,compile_exact]
    refine ⟨fun _ => 0,?_,by simp,?_⟩
    · intro e used _
      have equal := List.mem_singleton.mp used
      subst e
      exact Nat.le_refl _
    · intro i
      rfl
  · rw [Summary.check_exact,compilePhysical,compile_exact]
    refine ⟨fun _ => 1,?_,by simp,?_⟩
    · intro e used hit
      have equal := List.mem_singleton.mp used
      subst e
      have impossible : ¬(1 : Nat) ≤ 0 := by decide
      exact (impossible hit).elim
    · intro i
      rfl
  · apply Bool.eq_false_iff.mpr
    intro check
    have legal := (Summary.check_exact _ _).mp check
    rw [compilePhysical,compile_exact] at legal
    obtain ⟨thresholds,seams,pins,outputs⟩ := legal
    have live : (thresholds 0).val ≤ 0 := of_decide_eq_true (pins (left.name,true) (by simp))
    have follow : (thresholds 1).val ≤ 0 := seams ⟨0,0,1,0⟩ (by simp [seam]) live
    have contradicts : ¬(thresholds 1).val ≤ 0 := of_decide_eq_false (outputs 0)
    exact contradicts follow

end Examples

end CVLab.ThresholdSeamClosure.MarkerInterface
