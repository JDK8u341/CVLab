import CVLab.ExteriorCutBanks
import CVLab.CutContextCode

namespace CVLab.CausalColumnSeam.ExteriorCut.PhysicalRank

def fullLine : Int → Bool := fun _ => true

def finiteLine (cut : Nat) (y : Int) : Bool :=
  decide (-1 ≤ y ∧ y ≤ 2*(cut : Int)+1)

private def marked (tag : Nat) (y : Int) : Bool := decide (0 < tag ∧ y = (tag : Int)-2)

/-- Tag zero has blank exterior. A positive tag inserts one live cell,
    one row below the latest interruption it produces. -/
def representative (tag : Nat) (y : Int) : Row 1 := if marked tag y then 1 else 0

private theorem seamSeed (rows : Int → Row 1) (y : Int) : seed fullLine rows (0,y) = true := rfl

private theorem nearSeed (tag : Nat) (y : Int) : seed fullLine (representative tag) (1,y) = marked tag y := by
  cases hit : marked tag y <;> simp only [seed,Prod.fst,Prod.snd,representative,hit,
    Bool.false_eq_true,if_false,if_true,initialBit] <;> rfl

private theorem marked_true (tag : Nat) (y : Int) :
    marked tag y = true ↔ 0 < tag ∧ y = (tag : Int)-2 := by simp [marked]

private theorem count_one (tag : Nat) (y : Int) :
    verticalCount (marked tag) y ≤ 1 := by
  unfold verticalCount tripleCount bit
  cases a : marked tag (y-1) <;> cases b : marked tag y <;> cases c : marked tag (y+1) <;>
    simp only [Bool.false_eq_true,if_false,if_true,a,b,c]
  all_goals
    first
    | omega
    | have h := (marked_true tag (y-1)).mp a; have k := (marked_true tag y).mp b; omega
    | have h := (marked_true tag (y-1)).mp a; have k := (marked_true tag (y+1)).mp c; omega
    | have h := (marked_true tag y).mp b; have k := (marked_true tag (y+1)).mp c; omega

private theorem rule_quiet (high : Bool) : probeRule high false 0 = false := by cases high <;> decide

theorem representative_front (high : Bool) (tag : Nat) (y : Int) :
    frontAt high 1 fullLine (representative tag) y = false ↔
      0 < tag ∧ (y = (tag : Int)-3 ∨ y = (tag : Int)-1) := by
  unfold frontAt front
  rw [evaluate_exact]
  change step (probeRule high) (seed fullLine (representative tag)) (1,y) = false ↔ _
  rw [step_three_columns]
  have left : ∀ j, seed fullLine (representative tag) (1-1,j) = true := fun _ => rfl
  have right : ∀ j, seed fullLine (representative tag) (1+1,j) = false := fun _ =>
    seed_far _ _ (show (1 : Int) < 1+1 by decide)
  simp only [left,right,nearSeed,verticalCount,sideCount,tripleCount,bit,if_true,if_false,Bool.false_eq_true]
  have rule : ∀ flag center a b : Bool, probeRule flag center (3+((if a then 1 else 0)+(if b then 1 else 0))) = false ↔
      (a = true ∨ b = true) := by
    -- If both neighbors were alive, the center would see five neighbors.
    decide +kernel
  change probeRule high (marked tag y)
    (3+((if marked tag (y-1) then 1 else 0)+(if marked tag (y+1) then 1 else 0))) = false ↔ _
  rw [rule,marked_true,marked_true]
  omega

theorem representative_clear (high : Bool) (tag : Nat) (y : Int) :
    clearAt high 1 fullLine (representative tag) y = true := by
  apply (cleared_exact _ (rule_quiet high) 1 fullLine (representative tag) y).mpr
  intro x far
  by_cases farther : (2 : Int) < x
  · exact evolved_far _ (rule_quiet high) 1 fullLine (representative tag) (by omega)
  · have near : x = 2 := by omega
    subst x
    change step (probeRule high) (seed fullLine (representative tag)) (2,y) = false
    rw [step_three_columns]
    have outside (x : Int) (past : 1 < x) (j : Int) : seed fullLine (representative tag) (x,j) = false :=
      seed_far _ _ past
    have near : ∀ j, seed fullLine (representative tag) (2-1,j) = marked tag j := nearSeed tag
    simp only [near,outside 2 (by decide),outside (2+1) (by decide),sideCount,bit,if_false,Bool.false_eq_true]
    have small := count_one tag y
    have rightEmpty : verticalCount (fun _ => false) y = 0 := rfl
    rw [rightEmpty]
    simp only [Nat.add_zero]
    have bits : ∀ (flag : Bool) (c : Fin 2), probeRule flag false c.val = false := by decide +kernel
    change probeRule high false (verticalCount (marked tag) y) = false
    exact bits high ⟨verticalCount (marked tag) y,Nat.lt_succ_of_le small⟩

private theorem finite_front (high : Bool) (cut : Nat) (rows : Int → Row 1) (i : Nat) (fits : i < 2*cut+1) :
    frontAt high 1 (finiteLine cut) rows (i : Int) = frontAt high 1 fullLine rows (i : Int) := by
  have seam : window 1 (finiteLine cut) (i : Int) = window 1 fullLine (i : Int) := by
    funext j
    have width := j.isLt
    unfold window finiteLine fullLine
    apply decide_eq_true
    constructor <;> omega
  simp only [frontAt,seam]

private theorem finite_clear (high : Bool) (cut : Nat) (rows : Int → Row 1) (y : Int) :
    clearAt high 1 (finiteLine cut) rows y = clearAt high 1 fullLine rows y :=
  cleared_independent _ (rule_quiet high) 1 _ _ rows y

/-- Histories at a fixed cut in the first-generation seam. All share a
    blank exterior suffix and a certificate clearing ahead of the front. -/
structure History (high : Bool) (cut : Nat) where
  rows : Int → Row 1
  suffix : ∀ y : Int, (cut : Int)-1 ≤ y → rows y = 0
  clear : ∀ y, clearAt high 1 fullLine rows y = true

theorem History.boundary_blank (history : History high cut) :
    ConditionalRanks.boundary (sampled 1 0 history.rows) 2 cut = fun _ => 0 := by
  funext j
  apply history.suffix
  change (cut : Int)-1 ≤ 0-1+((cut+j.val : Nat) : Int)
  omega

def History.front (history : History high cut) (i : Nat) : Bool :=
  frontAt high 1 fullLine history.rows (i : Int)

theorem History.front_suffix (history : History high cut) (i : Nat) (after : cut ≤ i) :
    history.front i = true := by
  have empty : window 1 history.rows (i : Int) = window 1 (representative 0) (i : Int) := by
    funext j
    unfold window
    rw [history.suffix _ (by omega)]
    rfl
  have blank : frontAt high 1 fullLine (representative 0) (i : Int) = true := by
    cases read : frontAt high 1 fullLine (representative 0) (i : Int) with
    | false => exact False.elim (by have bad := (representative_front high 0 i).mp read; omega)
    | true => rfl
  unfold History.front
  simpa only [frontAt,empty] using blank

private theorem rank_bounds (front : Nat → Bool) (cut : Nat) :
    0 < QuietProbe.latestDead front cut ∧ QuietProbe.latestDead front cut ≤ cut+1 := by
  induction cut with
  | zero => simp [QuietProbe.latestDead]
  | succ n earlier =>
    rw [QuietProbe.latestDead]
    split <;> omega

def History.rank (history : History high cut) : Fin (cut+1) :=
  ⟨QuietProbe.latestDead history.front cut-1,by have bounds := rank_bounds history.front cut; omega⟩

theorem History.rank_lt_iff (history : History high cut) (lo : Nat) :
    lo < history.rank.val ↔ ∃ i, lo ≤ i ∧ i < cut ∧ history.front i = false := by
  have compare : lo < history.rank.val ↔ lo+2 ≤ QuietProbe.latestDead history.front cut := by
    simp only [History.rank]
    omega
  exact compare.trans (QuietProbe.latestDead_iff _ _ _)

def sample (high : Bool) (tag : Fin (cut+1)) : History high cut where
  rows := representative tag.val
  suffix := by
    intro y ub
    unfold representative
    have absent : marked tag.val y ≠ true := by
      intro markedOn
      have location := (marked_true tag.val y).mp markedOn
      have bound := tag.isLt
      omega
    simp only [if_neg absent]
  clear := representative_clear high tag.val

theorem sample_rank (high : Bool) (tag : Fin (cut+1)) : (sample high tag).rank = tag := by
  apply Fin.ext
  have front : ∀ i : Nat, (sample high tag).front i = false ↔
      0 < tag.val ∧ ((i : Int) = (tag.val : Int)-3 ∨ (i : Int) = (tag.val : Int)-1) :=
    fun i => representative_front high tag.val i
  have upper : (sample high tag).rank.val ≤ tag.val := by
    apply Nat.le_of_not_gt
    intro big
    obtain ⟨i,lo,_,dead⟩ := ((sample high tag).rank_lt_iff tag.val).mp big
    have event := (front i).mp dead
    omega
  have lower : tag.val ≤ (sample high tag).rank.val := by
    by_cases empty : tag.val = 0
    · simp [empty]
    · have bound := tag.isLt
      have dead : (sample high tag).front (tag.val-1) = false := (front _).mpr ⟨by omega,.inr (by omega)⟩
      have sees := ((sample high tag).rank_lt_iff (tag.val-1)).mpr ⟨_,by omega,by omega,dead⟩
      omega
  exact Nat.le_antisymm upper lower

private theorem physical_clean_iff (q : QuietProbe.Observation (2*cut+1)) (history : History high cut) :
    physical q high 1 0 (finiteLine cut) history.rows ↔
      if q.live then (∀ i, q.lo ≤ i → i ≤ q.hi → history.front i = true)
      else (∃ i, q.lo ≤ i ∧ i ≤ q.hi ∧ history.front i = false) := by
  rw [physical_exact]
  unfold QuietProbe.Observation.satisfied
  simp only [Int.zero_add]
  have quiet : ∀ i : Nat, clearAt high 1 (finiteLine cut) history.rows i = true := fun i =>
    (finite_clear high cut history.rows i).trans (history.clear _)
  rw [and_iff_right (fun i _ _ => quiet i)]
  have equal (i : Nat) (hi : i ≤ q.hi) :
      frontAt high 1 (finiteLine cut) history.rows (i : Int) = history.front i :=
    finite_front high cut history.rows i (q.inside_span hi)
  cases wanted : q.live
  · apply exists_congr
    intro i
    constructor <;> rintro ⟨lo,hi,value⟩
    · exact ⟨lo,hi,(equal i hi).symm ▸ value⟩
    · exact ⟨lo,hi,(equal i hi) ▸ value⟩
  · constructor <;> intro all i lo hi
    · rw [← equal i hi]
      exact all i lo hi
    · rw [equal i hi]
      exact all i lo hi

abbrev Probe (cut : Nat) := {q : QuietProbe.Observation (2*cut+1) // q.lo < cut ∧ cut ≤ q.hi}

def follows (q : Probe cut) (history : History high cut) : Prop :=
  physical q.val high 1 0 (finiteLine cut) history.rows

theorem follows_rank (q : Probe cut) (history : History high cut) :
    follows q history ↔ if q.val.live then history.rank.val ≤ q.val.lo else q.val.lo < history.rank.val := by
  unfold follows
  rw [physical_clean_iff]
  have found : (∃ i, q.val.lo ≤ i ∧ i ≤ q.val.hi ∧ history.front i = false) ↔ q.val.lo < history.rank.val := by
    rw [history.rank_lt_iff]
    constructor
    · rintro ⟨i,lo,_,dead⟩
      have before : i < cut := by
        by_cases after : cut ≤ i
        · rw [history.front_suffix i after] at dead
          contradiction
        · omega
      exact ⟨i,lo,before,dead⟩
    · rintro ⟨i,lo,before,dead⟩
      exact ⟨i,lo,by have crosses := q.property.2; omega,dead⟩
  cases q.val.live
  · exact found
  · simp only [if_true]
    rw [← Nat.not_lt,← found,← QuietProbe.false_in_interval]
    exact ⟨fun yes no => no yes,fun yes => Classical.byContradiction yes⟩

def livePoint (cut : Nat) (i : Fin cut) : QuietProbe.Observation (2*cut+1) :=
  ⟨i.val,0,true,by omega,by have fits := i.isLt; omega⟩

def passes (lo : Fin (cut+1)) (history : History high cut) : Prop :=
  ∀ i : Fin cut, lo.val ≤ i.val → physical (livePoint cut i) high 1 0 (finiteLine cut) history.rows

theorem passes_rank (lo : Fin (cut+1)) (history : History high cut) : passes lo history ↔ history.rank.val ≤ lo.val := by
  have point (i : Fin cut) : physical (livePoint cut i) high 1 0 (finiteLine cut) history.rows ↔ history.front i.val = true := by
    rw [physical_clean_iff]
    simp only [livePoint,if_true,QuietProbe.Observation.lo,QuietProbe.Observation.hi,Nat.sub_zero,Nat.add_zero]
    constructor
    · intro all
      exact all _ (Nat.le_refl _) (Nat.le_refl _)
    · intro here j lo hi
      have exactIdx : j = i.val := by omega
      rwa [exactIdx]
  unfold passes
  simp only [point]
  rw [← Nat.not_lt,history.rank_lt_iff]
  constructor
  · rintro all ⟨i,start,bound,dead⟩
    have lit := all ⟨i,bound⟩ start
    change history.front i = true at lit
    rw [lit] at dead
    contradiction
  · intro none i start
    cases state : history.front i.val
    · exact False.elim (none ⟨i.val,start,i.isLt,state⟩)
    · rfl

def deadProbe (cut left : Nat) (fits : left < cut) : Probe cut := by
  let q : QuietProbe.Observation (2*cut+1) := ⟨cut,cut-left,false,by omega,by omega⟩
  refine ⟨q,?_,?_⟩ <;> dsimp [q,QuietProbe.Observation.lo,QuietProbe.Observation.hi] <;> omega

theorem deadProbe_exact (history : History high cut) (left : Nat) (fits : left < cut) :
    follows (deadProbe cut left fits) history ↔ left < history.rank.val := by
  rw [follows_rank]
  change (history.rank.val > cut-(cut-left)) ↔ left < history.rank.val
  omega

/-- A single physical rank is sufficient for every crossing observation
    in the certified class. -/
theorem rank_code_exact (high : Bool) (cut : Nat) :
    ExactCutCode (passes (high := high) (cut := cut)) (follows (high := high) (cut := cut)) History.rank := by
  intro lo probe
  constructor
  · rintro ⟨a,b,acceptL,acceptR,same⟩
    refine ⟨a,acceptL,(follows_rank probe a).mpr ?_⟩
    rw [same]
    exact (follows_rank probe b).mp acceptR
  · rintro ⟨p,left,right⟩
    exact ⟨p,p,left,right,rfl⟩

/-- Even with a fixed blank suffix, any exact join code for the physical
    crossing tests needs at least `cut+1` different values. -/
theorem rank_code_lower (high : Bool) (cut classes : Nat) (encode : History high cut → Fin classes)
    (exact : ExactCutCode (passes (high := high) (cut := cut)) (follows (high := high) (cut := cut)) encode) :
    cut+1 ≤ classes := by
  apply exactCutCode_clique_lower _ _ encode (sample high) exact
  have separated (a b : Fin (cut+1)) (ordered : a.val < b.val) :
      CutConflict (passes (high := high) (cut := cut)) (follows (high := high) (cut := cut)) (sample high a) (sample high b) := by
    have limit := b.isLt
    let left := b.val-1
    have fits : left < cut := by dsimp [left]; omega
    refine ⟨a,deadProbe cut left fits,?_,?_,?_⟩
    · rw [passes_rank,sample_rank]
      exact Nat.le_refl _
    · rw [deadProbe_exact,sample_rank]
      dsimp [left]
      omega
    · rintro ⟨history,acceptedL,acceptedR⟩
      have up := (passes_rank a history).mp acceptedL
      have down := (deadProbe_exact history left fits).mp acceptedR
      dsimp [left] at down
      omega
  intro a b different
  have values : a.val ≠ b.val := fun h => different (Fin.ext h)
  by_cases less : a.val < b.val
  · exact .inl (separated a b less)
  · exact .inr (separated b a (by omega))

theorem rank_code_size (high : Bool) (cut classes : Nat) :
    (∃ encode : History high cut → Fin classes, ExactCutCode passes follows encode) ↔ cut+1 ≤ classes := by
  constructor
  · rintro ⟨encode,exact⟩
    exact rank_code_lower high cut classes encode exact
  · intro room
    let encode (history : History high cut) : Fin classes := history.rank.castLE room
    refine ⟨encode,?_⟩
    intro l r
    constructor
    · rintro ⟨a,b,left,right,equal⟩
      have values := congrArg (fun code : Fin classes => code.val) equal
      have same : a.rank = b.rank := Fin.ext values
      exact (rank_code_exact high cut l r).mp ⟨a,b,left,right,same⟩
    · rintro ⟨p,left,right⟩
      exact ⟨p,p,left,right,rfl⟩

end CVLab.CausalColumnSeam.ExteriorCut.PhysicalRank
