import CVLab.HickersonFamilies
import CVLab.CellHitCapacity
import CVLab.FirstLiveSearch

namespace CVLab.Hickerson.HorizontalSearch

open AdaptiveCellQueries CellQueryPlan

/-- A0 E0 B0-, one of the two complete words in the source. -/
def word : List Label := [0,24,7]

def frame (base : Point) (i : Nat) : Config := alphabet.render (add base (i,0)) word

def cells := wordCells (0,0) word

theorem cells_length : cells.length = 25 := by decide +kernel

theorem legal_word : Legal 0 [24,7] := by
  simp only [Legal,TailLegal]
  decide +kernel

theorem frame_cells (base : Point) (i : Nat) :
    frame base i = shift (add base (i,0)) (finitePattern cells) := by
  rw [cells,finite_wordCells,alphabet.render_shift]
  simp [frame,add]

private theorem row_bound (y : Int) : (cells.filter fun p => p.2 == y).length ≤ 3 := by
  have valid : cells.all (fun p => decide (0 ≤ p.2 ∧ p.2 < 16)) = true := by decide +kernel
  by_cases inside : 0 ≤ y ∧ y < 16
  · have cast : (y.toNat : Int) = y := Int.toNat_of_nonneg inside.1
    have b : y.toNat < 16 := by omega
    let r : Fin 16 := ⟨y.toNat,b⟩
    have lookup : ∀ i : Fin 16, (cells.filter fun p => p.2 == (i.val : Int)).length ≤ 3 := by decide +kernel
    simpa only [r,Fin.val_mk,cast] using lookup r
  · have none : cells.filter (fun p => p.2 == y) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro p hp lit
      exact inside (by simpa [← beq_iff_eq.mp lit] using of_decide_eq_true (List.all_eq_true.mp valid p hp))
    simp [none]

theorem three_hits (base : Point) (n : Nat) (q : Point) :
    (hits (fun i : Fin n => frame base i.val) q).length ≤ 3 := by
  let seen := hits (fun i : Fin n => frame base i.val) q
  let pull (i : Fin n) := sub q (add base (i.val,0))
  have different (i j : Fin n) (same : pull i = pull j) : i=j := by
    have x := congrArg Prod.fst same
    dsimp [pull,sub,add] at x
    exact Fin.ext (by omega)
  have distinct : (seen.map pull).Nodup :=
    List.pairwise_map.mpr ((List.filter_sublist.nodup (finRange_distinct n)).imp
      (fun ne eq => ne (different _ _ eq)))
  have bound := nodup_length_of_subset (seen.map pull) (cells.filter fun p => p.2 == q.2-base.2)
    distinct (fun p hp => by
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
      have on := (List.mem_filter.mp hi).2
      change frame base i.val q = true at on
      rw [frame_cells] at on
      exact List.mem_filter.mpr ⟨List.contains_iff_mem.mp on,by simp [pull,sub,add]⟩)
  simpa only [List.length_map] using Nat.le_trans bound (row_bound (q.2-base.2))

private theorem row_cells (y : Int) (row : List Point)
    (exactRow : (cells.filter fun p => p.2 == y) = row) (x : Int) :
    finitePattern cells (x,y) = finitePattern row (x,y) := by
  rw [← exactRow]
  apply Bool.eq_iff_iff.mpr
  simp [finitePattern,List.contains_iff_mem,List.mem_filter]

/-- The first row has exactly one live cell. -/
def single (base : Point) (j : Nat) : Point := add base ((j : Int)+1,0)

/-- From row eight, this site detects the three consecutive positions j,j+1,j+2. -/
def group (base : Point) (j : Nat) : Point := add base ((j : Int)+1,8)

theorem single_iff (base : Point) (i j : Nat) : frame base i (single base j) = true ↔ i=j := by
  rw [frame_cells,shift]
  have p : sub (single base j) (add base (i,0)) = ((j : Int)+1-i,0) := by
    apply Prod.ext <;> simp [single,add,sub] <;> omega
  rw [p,row_cells 0 [(1,0)] (by decide +kernel)]
  simp only [finitePattern,List.contains_iff_mem,List.mem_singleton,Prod.mk.injEq,true_and,and_true]
  omega

theorem group_iff (base : Point) (i j : Nat) :
    frame base i (group base j) = true ↔ j ≤ i ∧ i ≤ j+2 := by
  rw [frame_cells,shift]
  have p : sub (group base j) (add base (i,0)) = ((j : Int)+1-i,8) := by
    apply Prod.ext <;> simp [group,add,sub] <;> omega
  rw [p,row_cells 8 [(-1,8),(0,8),(1,8)] (by decide +kernel)]
  simp only [finitePattern,List.contains_iff_mem,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq,and_true]
  omega

private def pair (base : Point) (start : Nat) : Plan Nat :=
  .ask (single base start) fun on => .done (if on then start else start+1)

private def triple (base : Point) (start : Nat) : Plan Nat :=
  .ask (single base start) fun on => if on then .done start else pair base (start+1)

/-- Resolve one group of three or skip it with a single dark answer. A final
    group of four uses a two-versus-two split. -/
def search (base : Point) (start size : Nat) : Plan Nat :=
  match size with
  | 0 | 1 => .done start
  | 2 => pair base start
  | 3 => triple base start
  | 4 => .ask (group base (start+2)) fun on =>
    if on then pair base (start+2) else pair base start
  | k+5 => .ask (group base start) fun on =>
    if on then triple base start else search base (start+3) (k+2)
termination_by size

def budget : Nat → Nat
  | 0 | 1 => 0
  | 2 => 1
  | k+3 => (k+7)/3

private theorem pair_exact (base : Point) (start i : Nat) (lo : start ≤ i) (hi : i < start+2) :
    run (frame base i) (pair base start) = i := by
  simp only [pair,run,single_iff]
  split <;> omega

private theorem triple_exact (base : Point) (start i : Nat) (lo : start ≤ i) (hi : i < start+3) :
    run (frame base i) (triple base start) = i := by
  simp only [triple,run,single_iff]
  split
  · change start = i; omega
  · exact pair_exact base (start+1) i (by omega) (by omega)

theorem search_exact (base : Point) (start size i : Nat) (lo : start ≤ i) (hi : i < start+size) :
    run (frame base i) (search base start size) = i := by
  match size with
  | 0 => omega
  | 1 => simp [search,run]; omega
  | 2 => rw [search]; exact pair_exact base start i lo hi
  | 3 => rw [search]; exact triple_exact base start i lo hi
  | 4 =>
    rw [search]
    simp only [run,group_iff]
    split <;> apply pair_exact <;> omega
  | k+5 =>
    rw [search]
    simp only [run,group_iff]
    split
    · exact triple_exact base start i lo (by omega)
    · exact search_exact base (start+3) (k+2) i (by omega) (by omega)
termination_by size

private theorem pair_depth (base : Point) (i : Nat) : depth (pair base i) = 1 := rfl
private theorem triple_depth (base : Point) (i : Nat) : depth (triple base i) = 2 := rfl

theorem search_depth (base : Point) (start size : Nat) : depth (search base start size) = budget size := by
  match size with
  | 0 | 1 => simp [search,depth,budget]
  | 2 => simp [search,pair_depth,budget]
  | 3 => simp [search,triple_depth,budget]
  | 4 => simp [search,depth,pair_depth,budget]
  | k+5 =>
    rw [search]
    simp only [depth,Bool.false_eq_true,if_false,if_true,triple_depth,search_depth base (start+3) (k+2)]
    cases k <;> simp [budget] <;> omega
termination_by size

private theorem capacity_three (k : Nat) : hitCapacity 3 (k+2) = 3*k+4 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change hitCapacity 3 ((k+2)+1) = _
    rw [hitCapacity,ih,Nat.min_eq_left (by omega)]
    omega

/-- Exact budget for learning the displacement of this known word at a
    horizontally translated anchor in [0,size), with arbitrary cell addresses. -/
theorem adaptive_budget_iff (base : Point) (size k : Nat) :
    (∃ (State : Type) (p : Policy State Nat), ∀ i : Fin size,
      (trace p (frame base i.val) p.start k).2 = some i.val) ↔ budget size ≤ k := by
  constructor
  · rintro ⟨State,p,correct⟩
    have cap := bounded_hits_capacity p (fun i : Fin size => frame base i.val)
      (fun i => i.val) (fun _ _ => Fin.ext) 3 (three_hits base size) k correct
    cases k with
    | zero => cases size with
      | zero => decide
      | succ size =>
        change size+1 ≤ 1 at cap
        obtain rfl : size=0 := by omega
        decide
    | succ k =>
      cases k with
      | zero =>
        have fit : size ≤ 2 := cap
        match size with
        | 0 | 1 | 2 => decide
        | m+3 => omega
      | succ k =>
        change size ≤ hitCapacity 3 (k+2) at cap
        rw [capacity_three] at cap
        match size with
        | 0 | 1 | 2 => simp [budget]
        | m+3 => change (m+7)/3 ≤ k+2; omega
  · intro fits
    let plan := search base 0 size
    refine ⟨_,policy plan,fun i => ?_⟩
    have enough : depth plan ≤ k := by simpa only [plan,search_depth] using fits
    rw [policy_trace plan _ k enough]
    exact congrArg some (search_exact base 0 size i.val (Nat.zero_le _) (by simp))

/-- Same word and number of candidate anchors as before, but placed five
    cells apart. The supports of distinct candidates now have disjoint columns. -/
def spacedFrame (base : Point) (i : Nat) := frame base (5*i)

def spacedPlan (base : Point) (size : Nat) :=
  FirstLiveSearch.scan (fun i => single base (5*i)) 0 size

theorem spaced_exact (base : Point) (size i : Nat) (inside : i < size) :
    run (spacedFrame base i) (spacedPlan base size) = some (single base (5*i)) := by
  apply FirstLiveSearch.scan_exact _ _ _ _ i (Nat.zero_le _) (by simp [inside])
  · intro j _ earlier
    exact Bool.eq_false_iff.mpr (fun yes => by
      have eq := (single_iff base (5*i) (5*j)).mp yes
      omega)
  · exact (single_iff base _ _).mpr rfl

private theorem spaced_disjoint (base : Point) (i j : Nat) (q : Point)
    (a : spacedFrame base i q = true) (b : spacedFrame base j q = true) : i=j := by
  have bounds : cells.all (fun p => decide (-1 ≤ p.1 ∧ p.1 < 4)) = true := by decide +kernel
  change frame base (5*i) q = true at a
  change frame base (5*j) q = true at b
  rw [frame_cells] at a b
  have left := of_decide_eq_true (List.all_eq_true.mp bounds _ (List.contains_iff_mem.mp a))
  have right := of_decide_eq_true (List.all_eq_true.mp bounds _ (List.contains_iff_mem.mp b))
  dsimp [sub,add] at left right
  push_cast at left right
  omega

theorem spaced_budget_iff (base : Point) (size k : Nat) :
    (∃ (State : Type) (p : Policy State (Option Point)), ∀ i : Fin size,
      (trace p (spacedFrame base i.val) p.start k).2 = some (some (single base (5*i.val)))) ↔ size-1 ≤ k := by
  constructor
  · rintro ⟨_,p,correct⟩
    have injective (i j : Fin size)
        (same : (some (single base (5*i.val)) : Option Point) = some (single base (5*j.val))) : i=j := by
      have x := congrArg Prod.fst (Option.some.inj same)
      dsimp [single,add] at x
      push_cast at x
      exact Fin.ext (by omega)
    have limit := single_hit_bound (fun i : Fin size => spacedFrame base i.val)
      (fun i j q hi hj => Fin.ext (spaced_disjoint base i.val j.val q hi hj))
    have low := bounded_hits_capacity p _ (fun i => some (single base (5*i.val))) injective 1 limit k correct
    have cap := hitCapacity_linear 1 k
    omega
  · intro fits
    let plan := spacedPlan base size
    have enough : depth plan ≤ k := by simpa only [plan,spacedPlan,FirstLiveSearch.scan_depth] using fits
    exact ⟨_,policy plan,fun i => (policy_trace plan _ k enough).trans
      (congrArg some (spaced_exact base size i.val i.isLt))⟩

theorem spaced_index_budget_iff (base : Point) (size k : Nat) :
    (∃ (State : Type) (p : Policy State Nat), ∀ i : Fin size,
      (trace p (spacedFrame base i.val) p.start k).2 = some i.val) ↔ size-1 ≤ k := by
  constructor
  · rintro ⟨_,p,correct⟩
    apply (spaced_budget_iff base size k).mp
    let label (i : Nat) := some (single base (5*i))
    refine ⟨_,p.mapAnswer label,fun i => ?_⟩
    rw [show (p.mapAnswer label).start = p.start from rfl,
      trace_mapAnswer,correct]
    rfl
  · intro fits
    obtain ⟨_,p,correct⟩ := (spaced_budget_iff base size k).mpr fits
    let decode (p : Option Point) := ((p.getD base).1-base.1-1).toNat/5
    refine ⟨_,p.mapAnswer decode,fun i => ?_⟩
    rw [show (p.mapAnswer decode).start = p.start from rfl,trace_mapAnswer,correct]
    change some (((base.1+((↑(5*i.val) : Int)+1)-base.1-1).toNat)/5) = some i.val
    rw [show base.1+((↑(5*i.val) : Int)+1)-base.1-1 = ↑(5*i.val) by omega]
    exact congrArg some (Nat.mul_div_cancel_left i.val (by decide : 0 < 5))

end CVLab.Hickerson.HorizontalSearch
