import CVLab.FiniteContextQuotient
import CVLab.PeriodicSparseRow

namespace CVLab.FrontContinuation

open PeriodicColumns

/-- The past state is the run of live cells immediately before the cut, capped at
one less than the observation width. Output is emitted as the next cell arrives. -/
abbrev State (cap : Nat) := Fin (cap+1)

def rise (s : State cap) : State cap := ⟨min cap (s.val+1),by have := Nat.min_le_left cap (s.val+1); omega⟩

def label (alive : Bool) : Fin 2 := if alive then 1 else 0

def machine (cap : Nat) : FiniteContextQuotient.Machine (cap+1) 2 Bool where
  read s input := input == 1 && decide (s.val = cap)
  next s input := if input = 1 then rise s else 0

private theorem below_cap {cap : Nat} (s : State cap) : s.val ≤ cap := by have := s.isLt; omega

private theorem rise_value (s : State cap) (below : s.val < cap) : (rise s).val = s.val+1 :=
  Nat.min_eq_right (by omega)

/-- At depth `d`, the states too short to reach a lit output in `d` steps still
share a class. All other states are distinguished. -/
theorem compare_exact (cap depth : Nat) (a b : State cap) :
    ((machine cap).compare depth).same a b = true ↔
      a = b ∨ (a.val+depth ≤ cap ∧ b.val+depth ≤ cap) := by
  induction depth generalizing a b with
  | zero =>
    simp [FiniteContextQuotient.Machine.compare,FiniteContextQuotient.Pairs.same,below_cap]
  | succ depth ih =>
    rw [FiniteContextQuotient.Machine.compare,FiniteContextQuotient.Machine.refine_exact]
    constructor
    · intro agree
      by_cases equal : a = b
      · exact .inl equal
      have ahead := agree 1
      change (true && decide (a.val = cap)) = (true && decide (b.val = cap)) ∧
        ((machine cap).compare depth).same (rise a) (rise b) = true at ahead
      have sameEnds : a.val = cap ↔ b.val = cap := by simpa using (Bool.eq_iff_iff.mp ahead.1)
      have aShort : a.val < cap := Nat.lt_of_le_of_ne (below_cap a)
        (fun atCap => equal (Fin.ext (atCap.trans (sameEnds.mp atCap).symm)))
      have bShort : b.val < cap := Nat.lt_of_le_of_ne (below_cap b)
        (fun atCap => equal (Fin.ext ((sameEnds.mpr atCap).trans atCap.symm)))
      have differentRise : rise a ≠ rise b := by
        intro same
        have values := congrArg Fin.val same
        rw [rise_value a aShort,rise_value b bShort] at values
        exact equal (Fin.ext (by omega))
      have small := ((ih (rise a) (rise b)).mp ahead.2).resolve_left differentRise
      rw [rise_value a aShort,rise_value b bShort] at small
      exact .inr ⟨by omega,by omega⟩
    · intro good input
      rcases good with rfl | ⟨aShort,bShort⟩
      · exact ⟨rfl,(ih _ _).mpr (.inl rfl)⟩
      by_cases live : input = 1
      · subst input
        have aBelow : a.val < cap := by omega
        have bBelow : b.val < cap := by omega
        refine ⟨by simp [machine,show a.val ≠ cap by omega,show b.val ≠ cap by omega],(ih _ _).mpr (.inr ?_)⟩
        change (rise a).val+depth ≤ cap ∧ (rise b).val+depth ≤ cap
        rw [rise_value a aBelow,rise_value b bBelow]
        exact ⟨by omega,by omega⟩
      · simp only [machine,beq_eq_false_iff_ne.mpr live,Bool.false_and,if_neg live,true_and]
        exact (ih _ _).mpr (.inl rfl)

theorem compare_final (cap : Nat) (a b : State cap) :
    ((machine cap).compare cap).same a b = true ↔ a = b := by
  rw [compare_exact]
  refine ⟨fun agree => agree.elim id ?_,Or.inl⟩
  rintro ⟨left,right⟩
  exact Fin.ext (by omega)

theorem stable (cap : Nat) :
    (machine cap).compare (cap+1) = (machine cap).compare cap := by
  apply Vector.ext
  intro i hi
  apply Vector.ext
  intro j hj
  change ((machine cap).compare (cap+1)).same ⟨i,hi⟩ ⟨j,hj⟩ =
    ((machine cap).compare cap).same ⟨i,hi⟩ ⟨j,hj⟩
  apply Bool.eq_iff_iff.mpr
  rw [compare_exact,compare_final]
  exact ⟨fun h => h.resolve_right (by omega),Or.inl⟩

theorem unstable_before (cap depth : Nat) (early : depth < cap) :
    (machine cap).compare (depth+1) ≠ (machine cap).compare depth := by
  let a : State cap := 0
  let b : State cap := ⟨cap-depth,by omega⟩
  have equal : ((machine cap).compare depth).same a b = true :=
    (compare_exact ..).mpr (.inr ⟨by dsimp [a]; omega,by dsimp [b]; omega⟩)
  intro stable
  rw [← stable,compare_exact] at equal
  rcases equal with coincident | ⟨_,late⟩
  · have values := congrArg Fin.val coincident
    change 0 = cap-depth at values
    omega
  · change cap-depth+(depth+1) ≤ cap at late
    omega

theorem minimal (cap : Nat) (encode : State cap → Code)
    (sound : ∀ a b, encode a = encode b → ∀ word, (machine cap).trace a word = (machine cap).trace b word)
    (a b : State cap) (same : encode a = encode b) : a = b :=
  (compare_final cap a b).mp (((machine cap).stable_exact cap (stable cap) a b).mpr (sound a b same))

/-- Read the offset in a live block without visiting any preceding cells. -/
def liveRead (s : State cap) (offset : Nat) : Bool := decide (cap ≤ s.val+offset)

theorem liveRead_trace (s : State cap) (length offset : Nat) (inside : offset < length) :
    ((machine cap).trace s (List.replicate length 1))[offset]? = some (liveRead s offset) := by
  induction length generalizing s offset with
  | zero => omega
  | succ length ih =>
    cases offset with
    | zero =>
      simp only [List.replicate_succ,FiniteContextQuotient.Machine.trace,List.getElem?_cons_zero]
      congr 1
      simp [machine,liveRead,show (s.val = cap) ↔ cap ≤ s.val by have := below_cap s; omega]
    | succ offset =>
      simp only [List.replicate_succ,FiniteContextQuotient.Machine.trace,List.getElem?_cons_succ,machine,if_pos rfl]
      change ((machine cap).trace (rise s) (List.replicate length 1))[offset]? = _
      rw [ih (rise s) offset (by omega)]
      congr 1
      simp only [liveRead,decide_eq_decide]
      change cap ≤ min cap (s.val+1)+offset ↔ cap ≤ s.val+(offset+1)
      omega

/-- Update the state across a repeated live input in one capped addition. -/
def jumpLive (s : State cap) (length : Nat) : State cap :=
  ⟨min cap (s.val+length),by have := Nat.min_le_left cap (s.val+length); omega⟩

theorem jumpLive_exact (s : State cap) (length : Nat) :
    (List.replicate length (1 : Fin 2)).foldl (machine cap).next s = jumpLive s length := by
  induction length generalizing s with
  | zero =>
    apply Fin.ext
    simp [jumpLive,Nat.min_eq_right (below_cap s)]
  | succ length ih =>
    rw [List.replicate_succ,List.foldl_cons,ih]
    apply Fin.ext
    change min cap (min cap (s.val+1)+length) = min cap (s.val+(length+1))
    omega

theorem jumpLive_append (s : State cap) (a b : Nat) :
    jumpLive (jumpLive s a) b = jumpLive s (a+b) := by
  apply Fin.ext
  change min cap (min cap (s.val+a)+b) = min cap (s.val+(a+b))
  omega

/-- A state certifies every suffix length up to the observation cap. The cut is
the first coordinate that has yet to be read. -/
def Fits (row : Int → Bool) (edge : Int) (s : State cap) : Prop :=
  ∀ width ≤ cap, width ≤ s.val ↔ ∀ z, edge-(width : Int) ≤ z → z < edge → row z = true

theorem fits_at_dead (row : Int → Bool) (edge : Int) (width : Nat)
    (dead : row (edge-(width : Int)-1) = false)
    (live : ∀ z, edge-(width : Int) ≤ z → z < edge → row z = true) :
    Fits row edge (jumpLive (0 : State cap) width) := by
  intro k under
  simp only [jumpLive,Fin.val_zero,Nat.zero_add,Nat.le_min,under,true_and]
  constructor
  · intro short z lo hi
    exact live z (by omega) hi
  · intro all
    apply Classical.byContradiction
    intro longer
    have lit := all (edge-(width : Int)-1) (by omega) (by omega)
    rw [dead] at lit
    contradiction

theorem jumpLive_fits {row : Int → Bool} {edge : Int} {s : State cap} (past : Fits row edge s)
    (length : Nat) (live : ∀ z, edge ≤ z → z < edge+(length : Int) → row z = true) :
    Fits row (edge+length) (jumpLive s length) := by
  intro width under
  simp only [jumpLive,Nat.le_min,under,true_and]
  by_cases inside : width ≤ length
  · exact ⟨fun _ z lo hi => live z (by omega) hi,fun _ => by omega⟩
  · have need := past (width-length) (by omega)
    constructor
    · intro small z lo hi
      by_cases prior : z < edge
      · exact (need.mp (by omega)) z (by omega) prior
      · exact live z (by omega) hi
    · intro all
      have ready := need.mpr fun z lo hi => all z (by omega) (by omega)
      omega

theorem next_fits {row : Int → Bool} {edge : Int} {s : State cap} (past : Fits row edge s) :
    Fits row (edge+1) ((machine cap).next s (label (row edge))) := by
  cases atEdge : row edge with
  | true =>
    change Fits row (edge+1) (jumpLive s 1)
    exact jumpLive_fits past 1 (fun z lo hi => by
      have same : z = edge := by omega
      simpa only [same] using atEdge)
  | false =>
    intro width bounded
    change width ≤ 0 ↔ _
    constructor
    · intro empty z lo hi
      omega
    · intro lit
      apply Classical.byContradiction
      intro positive
      have saw := lit edge (by omega) (by omega)
      rw [atEdge] at saw
      contradiction

private theorem label_alive (alive : Bool) : (label alive == 1) = alive := by cases alive <;> rfl

theorem read_physical (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (origin : Int) (t : Nat) {row : Int → Bool} {edge : Int} {s : State (2*t)} (past : Fits row edge s) :
    (machine (2*t)).read s (label (row edge)) = evolve rule t (rowSeed origin row) (edge-t,origin-t) := by
  apply Bool.eq_iff_iff.mpr
  rw [rowSeed_front rule supported]
  change ((label (row edge) == 1) && decide (s.val = 2*t)) = true ↔ _
  rw [label_alive,Bool.and_eq_true,decide_eq_true_eq,
    show edge-(t : Int)-t = edge-((2*t : Nat) : Int) by omega,
    show edge-(t : Int)+t = edge by omega]
  have capBound := below_cap s
  constructor
  · rintro ⟨atEdge,cap⟩ z lo hi
    by_cases same : z = edge
    · simpa only [same] using atEdge
    · exact (past _ (by omega)).mp (by omega) z lo (by omega)
  · intro all
    have enough := (past _ (by omega)).mpr (fun z lo hi => all z lo (by omega))
    exact ⟨all edge (by omega) (by omega),by omega⟩

theorem liveRead_physical (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (origin : Int) (t : Nat) {row : Int → Bool} {edge : Int} {s : State (2*t)} (past : Fits row edge s)
    (offset : Nat) (live : ∀ z, edge ≤ z → z ≤ edge+(offset : Int) → row z = true) :
    liveRead s offset = evolve rule t (rowSeed origin row) (edge+offset-t,origin-t) := by
  have advanced := jumpLive_fits past offset (fun z lo hi => live z lo (by omega))
  have atOffset := live (edge+offset) (by omega) (by omega)
  have step := read_physical rule supported origin t advanced
  rw [atOffset] at step
  change (decide ((jumpLive s offset).val = 2*t)) = _ at step
  rw [← step]
  simp only [liveRead,jumpLive,decide_eq_decide]
  omega

/-- A block cache keeps capped past length and an optional finite live
suffix to the right of the cut. Missing limit means an all-live future. -/
structure LiveBlock (row : Int → Bool) (edge : Int) (cap : Nat) where
  past : State cap
  limit : Option Nat
  exactPast : Fits row edge past
  exactFuture : ∀ offset : Nat, (limit.all fun length => offset < length) →
    ∀ z, edge ≤ z → z ≤ edge+(offset : Int) → row z = true

def LiveBlock.query (block : LiveBlock row edge cap) (offset : Nat) : Option Bool :=
  if block.limit.all (fun length => offset < length) then some (liveRead block.past offset) else none

theorem LiveBlock.query_exact (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (origin : Int) (t : Nat) (block : LiveBlock row edge (2*t)) (offset : Nat) {bit : Bool}
    (hit : block.query offset = some bit) :
    bit = evolve rule t (rowSeed origin row) (edge+offset-t,origin-t) := by
  unfold LiveBlock.query at hit
  split at hit
  · rename_i allowed
    exact (Option.some.inj hit).symm.trans
      (liveRead_physical rule supported origin t block.exactPast offset (block.exactFuture offset allowed))
  · contradiction

private theorem sameZero {row : Row p} {edge left right : Int}
    (leftNear : DeadDistance row (leftDistance edge) left)
    (rightNear : DeadDistance row (rightDistance edge) right) : left = 0 ↔ right = 0 := by
  have facts := deadDistance_bounds row edge left right leftNear rightNear
  constructor
  · intro zero
    have dead : row (residue p edge) = false := by simpa only [zero,Int.sub_zero] using facts.1
    have closest := rightNear.least (residue p edge) dead
    rw [rightDistance,residue_value,Int.emod_sub_emod,Int.sub_self,Int.zero_emod] at closest
    have := rightNear.nonneg
    omega
  · intro zero
    have dead : row (residue p edge) = false := by simpa only [zero,Int.add_zero] using facts.2.1
    have closest := leftNear.least (residue p edge) dead
    rw [leftDistance,residue_value,Int.sub_emod_emod,Int.sub_self,Int.zero_emod] at closest
    have := leftNear.nonneg
    omega

private def sparsePast (row : SparseRow p) (edge : Int) (cap : Nat) :
    {s : State cap // Fits (fun z => row.alive (residue p z)) edge s} :=
  match row.separation (edge-1) with
  | .uniform all => ⟨⟨cap,by omega⟩,fun _ within => ⟨fun _ z _ _ => all (residue p z),fun _ => within⟩⟩
  | .nearest left right leftNear rightNear =>
    let facts := deadDistance_bounds row.alive (edge-1) left right leftNear rightNear
    have prior := leftNear.nonneg
    have future := rightNear.nonneg
    have cast : (left.toNat : Int) = left := Int.toNat_of_nonneg prior
    ⟨jumpLive 0 left.toNat,fits_at_dead _ edge left.toNat
      (by simpa only [cast,show edge-left-1 = edge-1-left by omega] using facts.1)
      (fun z lo hi => by
        rw [cast] at lo
        apply facts.2.2 z
        · rw [show edge-1-left+1 = edge-left by omega]
          exact lo
        · by_cases zero : right = 0
          · have leftZero := (sameZero leftNear rightNear).mpr zero
            omega
          · omega)⟩

/-- Prepare an arbitrary periodic cut using the existing sparse nearest-hole index. -/
def sparseBlock (row : SparseRow p) (edge : Int) (cap : Nat) :
    LiveBlock (fun z => row.alive (residue p z)) edge cap :=
  let past := sparsePast row edge cap
  match row.separation edge with
  | .uniform all => ⟨past.val,none,past.property,fun _ _ z _ _ => all (residue p z)⟩
  | .nearest left right leftNear rightNear =>
    let facts := deadDistance_bounds row.alive edge left right leftNear rightNear
    have cast : (right.toNat : Int) = right := Int.toNat_of_nonneg rightNear.nonneg
    ⟨past.val,some right.toNat,past.property,fun offset room z lo hi => by
      have accessible : offset < right.toNat := of_decide_eq_true room
      have leftPositive : 0 < left := by
        have nonneg := leftNear.nonneg
        by_cases zero : left = 0
        · have rightZero := (sameZero leftNear rightNear).mp zero
          omega
        · omega
      exact facts.2.2 z (by omega) (by omega)⟩

theorem sparseBlock_available (row : SparseRow p) (edge : Int) (cap offset : Nat) :
    ((sparseBlock row edge cap).query offset).isSome = true ↔
      ∀ z, edge ≤ z → z ≤ edge+(offset : Int) → row.alive (residue p z) = true := by
  let block := sparseBlock row edge cap
  have admits : (block.query offset).isSome = (block.limit.all fun length => offset < length) := by
    unfold LiveBlock.query
    split <;> simp_all
  rw [admits]
  constructor
  · exact block.exactFuture offset
  · intro live
    cases separated : row.separation edge with
    | uniform all => simp [block,sparseBlock,separated]
    | nearest left right leftNear rightNear =>
      simp only [block,sparseBlock,separated,Option.all_some,decide_eq_true_eq]
      apply Nat.lt_of_not_ge
      intro outside
      have cast : (right.toNat : Int) = right := Int.toNat_of_nonneg rightNear.nonneg
      have nonneg := rightNear.nonneg
      have here := live (edge+right) (by omega) (by omega)
      rw [(deadDistance_bounds row.alive edge left right leftNear rightNear).2.1] at here
      contradiction

private theorem differentResidues (p : Nat) (left right : Int)
    (after : left < right) (short : right < left+((p+1 : Nat) : Int)) :
    residue p right ≠ residue p left := by
  intro equal
  have values := congrArg (fun i : Fin (p+1) => (i.val : Int)) equal
  simp only [residue_value] at values
  have cancel := (Int.emod_sub_cancel_right left).mpr values
  rw [Int.sub_self,Int.zero_emod,Int.emod_eq_of_lt (by omega : 0 ≤ right-left) (by omega)] at cancel
  omega

/-- A periodic row of length `cap+2` realizes each capped past state at zero.
The sole dead residue is immediately before the specified live suffix. -/
def witnessRow (s : State cap) : Row (cap+1) :=
  fun i => decide (i ≠ residue (cap+1) (-(s.val : Int)-1))

private theorem witness_fits (s : State cap) :
    Fits (fun z => witnessRow s (residue (cap+1) z)) 0 s := by
  have restore : jumpLive (0 : State cap) s.val = s := by
    apply Fin.ext
    simp [jumpLive,Nat.min_eq_right (below_cap s)]
  have exactPast := fits_at_dead (cap := cap) (fun z => witnessRow s (residue (cap+1) z)) 0 s.val
    (by simp [witnessRow]) (fun z lo hi => decide_eq_true (differentResidues (cap+1) _ _ (by omega) (by omega)))
  simpa only [restore] using exactPast

private theorem witness_future (s : State cap) (offset : Nat) (ready : s.val+offset ≤ cap)
    (z : Int) (lo : 0 ≤ z) (hi : z ≤ (offset : Int)) : witnessRow s (residue (cap+1) z) = true :=
  decide_eq_true (differentResidues (cap+1) _ _ (by omega) (by omega))

/-- Even on a fixed period, two different past states have a common live
continuation that forces different planar reads at the chosen horizon. -/
theorem periodic_separation (rule : Rule) (supported : rule = life ∨ rule = highLife) (t : Nat)
    (a b : State (2*t)) (order : a.val < b.val) :
    ∃ offset : Nat,
      (∀ z : Int, 0 ≤ z → z ≤ (offset : Int) →
        witnessRow a (residue (2*t+1) z) = true ∧ witnessRow b (residue (2*t+1) z) = true) ∧
      evolve rule t (rowSeed 0 (fun z => witnessRow a (residue (2*t+1) z))) ((offset : Int)-t,-(t : Int)) = false ∧
      evolve rule t (rowSeed 0 (fun z => witnessRow b (residue (2*t+1) z))) ((offset : Int)-t,-(t : Int)) = true := by
  let offset := 2*t-b.val
  have capBound := below_cap b
  have first := witness_future a offset (by dsimp [offset]; omega)
  have second := witness_future b offset (by dsimp [offset]; omega)
  refine ⟨offset,fun z lo hi => ⟨first z lo hi,second z lo hi⟩,?_⟩
  have dark := liveRead_physical rule supported 0 t (witness_fits a) offset (by simpa only [Int.zero_add] using first)
  have lit := liveRead_physical rule supported 0 t (witness_fits b) offset (by simpa only [Int.zero_add] using second)
  simp only [Int.zero_add,Int.zero_sub] at dark lit
  rw [← dark,← lit]
  simp only [liveRead,decide_eq_false_iff_not,decide_eq_true_eq]
  dsimp only [offset]
  omega

/-- The lower bound is information-theoretic. A decoder sees the common future
as a promised live block and is told its requested offset. -/
theorem periodic_minimal (rule : Rule) (supported : rule = life ∨ rule = highLife) (t : Nat)
    (encode : Row (2*t+1) → Code) (decode : Code → Nat → Bool)
    (correct : ∀ (row : Row (2*t+1)) (offset : Nat),
      (∀ z : Int, 0 ≤ z → z ≤ (offset : Int) → row (residue (2*t+1) z) = true) →
      decode (encode row) offset =
        evolve rule t (rowSeed 0 (fun z => row (residue (2*t+1) z))) ((offset : Int)-t,-(t : Int))) :
    ∃ embed : Fin (2*t+1) → Code, ∀ a b, embed a = embed b → a = b := by
  refine ⟨fun s => encode (witnessRow s),fun a b same => ?_⟩
  have separate (first last : State (2*t)) (order : first.val < last.val)
      (equal : encode (witnessRow first) = encode (witnessRow last)) : False := by
    obtain ⟨offset,common,dark,lit⟩ := periodic_separation rule supported t first last order
    have x := (correct (witnessRow first) offset (fun z lo hi => (common z lo hi).1)).trans dark
    have y := (correct (witnessRow last) offset (fun z lo hi => (common z lo hi).2)).trans lit
    rw [equal] at x
    exact Bool.false_ne_true (x.symm.trans y)
  apply Fin.ext
  exact Nat.le_antisymm (Nat.le_of_not_gt (fun before => separate b a before same.symm))
    (Nat.le_of_not_gt (fun before => separate a b before same))

end CVLab.FrontContinuation
