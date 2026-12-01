import CVLab.OneColumnRunSurvival

namespace CVLab.CausalColumnSeam.ExteriorCut.BlankWestRuns.Inverse

/-- Integer cut positions retain equality as well as either strict side. -/
def SameCuts (cuts : List Int) (a b : Int) : Prop :=
  ∀ cut ∈ cuts, (a ≤ cut ↔ b ≤ cut) ∧ (cut ≤ a ↔ cut ≤ b)

theorem SameCuts.restrict {src dst : List Int} {a b : Int}
    (same : SameCuts src a b) (inside : ∀ cut ∈ dst, cut ∈ src) : SameCuts dst a b :=
  fun cut present => same cut (inside cut present)

theorem SameCuts.eq_at {cuts : List Int} {a b z : Int} (same : SameCuts cuts a b)
    (inList : z ∈ cuts) : a = z ↔ b = z := by
  have h := same z inList
  omega

structure EndpointCuts where
  start : List Int
  stop : List Int
  span : List Int

def EndpointCuts.combine (a b : EndpointCuts) : EndpointCuts :=
  ⟨a.start++b.start,a.stop++b.stop,a.span++b.span⟩

def EndpointCuts.Agree (cuts : EndpointCuts) (lo hi lo' hi' : Int) : Prop :=
  SameCuts cuts.start lo lo' ∧ SameCuts cuts.stop hi hi' ∧ SameCuts cuts.span (hi-lo) (hi'-lo')

theorem EndpointCuts.agree_combine (a b : EndpointCuts) (lo hi lo' hi' : Int) :
    (a.combine b).Agree lo hi lo' hi' ↔ a.Agree lo hi lo' hi' ∧ b.Agree lo hi lo' hi' := by
  constructor
  · rintro ⟨start,stop,span⟩
    exact ⟨⟨start.restrict (fun _ => List.mem_append_left _),stop.restrict (fun _ => List.mem_append_left _),
      span.restrict (fun _ => List.mem_append_left _)⟩,
      ⟨start.restrict (fun _ => List.mem_append_right _),stop.restrict (fun _ => List.mem_append_right _),
        span.restrict (fun _ => List.mem_append_right _)⟩⟩
  · rintro ⟨a,b⟩
    refine ⟨?_,?_,?_⟩
    · intro cut member
      exact (List.mem_append.mp member).elim (a.1 cut) (b.1 cut)
    · intro cut member
      exact (List.mem_append.mp member).elim (a.2.1 cut) (b.2.1 cut)
    · intro cut member
      exact (List.mem_append.mp member).elim (a.2.2 cut) (b.2.2 cut)

private def shortStartCuts (y inward : Int) : List Int :=
  (List.range 7).map fun (row : Nat) => y-inward-(row : Int)

private def shortSpanCuts (inward : Int) : List Int :=
  (List.range 9).map fun (size : Nat) => 2*inward-1+(size : Int)

private def shortCuts (y inward : Int) : EndpointCuts :=
  ⟨shortStartCuts y inward,[],shortSpanCuts inward⟩

private def longCuts (phase : Fin 4) (y inward : Int) : EndpointCuts :=
  ⟨[y-inward-phaseMargin phase,y-inward-(phase.val : Int)],
   [y+inward+phaseMargin phase,y+inward+(phase.val : Int)],[]⟩

private def recentInward (blocks : Nat) : Int := 4*(blocks : Int)+1

private def cutsPositive (blocks : Nat) (phase : Fin 4) (y : Int) : EndpointCuts :=
  (longCuts phase y (recentInward blocks)).combine
    ((shortCuts y (recentInward blocks)).combine (shortCuts y (recentInward (blocks-1))))

/-- The endpoints needed by a single observation. The list sizes are bounded
    independently of the observation time and row. -/
def queryCuts (time : Nat) (y : Int) : EndpointCuts :=
  match time with
  | 0 => ⟨[y],[y],[]⟩
  | t+1 => cutsPositive (t/4) ⟨t%4,Nat.mod_lt _ (by decide)⟩ y

theorem queryCuts_size (time : Nat) (y : Int) :
    (queryCuts time y).start.length ≤ 16 ∧
      (queryCuts time y).stop.length ≤ 2 ∧ (queryCuts time y).span.length ≤ 18 := by
  cases time <;> simp [queryCuts,cutsPositive,EndpointCuts.combine,longCuts,shortCuts,shortStartCuts,shortSpanCuts]

private theorem shortStart_mem (y inward : Int) (i : Nat) (fits : i < 7) :
    y-inward-(i : Int) ∈ shortStartCuts y inward :=
  List.mem_map.mpr ⟨i,List.mem_range.mpr fits,rfl⟩

private theorem shortSpan_mem (inward : Int) (i : Nat) (fits : i < 9) :
    2*inward-1+(i : Int) ∈ shortSpanCuts inward :=
  List.mem_map.mpr ⟨i,List.mem_range.mpr fits,rfl⟩

private theorem aligned_at_short (time : Nat) (origin : Int) (width : Nat) (y : Int) :
    seen (run time (interval origin (origin+(width : Int)-1)) (interval origin (origin+(width : Int)-1))) y =
      seen (run time (interval 0 ((width : Int)-1)) (interval 0 ((width : Int)-1))) (y-origin) := by
  rw [show origin+(width : Int)-1 = origin+((width : Int)-1) by omega,interval_translate,run_translate]
  rfl

private theorem short_agrees (time : Nat) (y inward lo hi lo' hi' : Int)
    (cuts : (shortCuts y inward).Agree lo hi lo' hi')
    (current : 2*inward-1 ≤ hi-lo ∧ hi-lo < 2*inward+7) :
    seen (run time (interval (lo+inward) (hi-inward)) (interval (lo+inward) (hi-inward))) y =
      seen (run time (interval (lo'+inward) (hi'-inward)) (interval (lo'+inward) (hi'-inward))) y := by
  let width := (hi-lo-2*inward+1).toNat
  have size : width < 8 := by dsimp [width]; omega
  have here : hi-lo = 2*inward-1+(width : Int) := by dsimp [width]; omega
  have there : hi'-lo' = 2*inward-1+(width : Int) :=
    (SameCuts.eq_at cuts.2.2 (shortSpan_mem inward width (by omega))).mp here
  have first : hi-inward = (lo+inward)+(width : Int)-1 := by omega
  have second : hi'-inward = (lo'+inward)+(width : Int)-1 := by omega
  rw [first,second,aligned_at_short,aligned_at_short]
  let rel := y-(lo+inward)
  let rel' := y-(lo'+inward)
  change seen _ rel = seen _ rel'
  by_cases inside : 0 ≤ rel ∧ rel < (width : Int)
  · let k := rel.toNat
    have known : lo = y-inward-(k : Int) := by dsimp [k,rel] at *; omega
    have known' := (SameCuts.eq_at cuts.1 (shortStart_mem y inward k (by dsimp [k]; omega))).mp known
    rw [show rel = rel' by dsimp [rel,rel']; omega]
  · have beyond : rel' < 0 ∨ (width : Int) ≤ rel' := by
      by_cases tooLow : rel < 0
      · have compares := (cuts.1 _ (shortStart_mem y inward 0 (by decide))).1
        left
        dsimp [rel,rel'] at *
        omega
      · by_cases zero : width = 0
        · omega
        · have compares := (cuts.1 _ (shortStart_mem y inward (width-1) (by omega))).2
          right
          dsimp [rel,rel'] at *
          omega
    have dark1 := aligned_dark_outside time width rel (by omega)
    have dark2 := aligned_dark_outside time width rel' beyond
    simp only [seen]
    exact Prod.ext (dark1.1.trans dark2.1.symm) (dark1.2.trans dark2.2.symm)

private theorem long_agrees (phase : Fin 4) (y inward lo hi lo' hi' : Int)
    (cuts : (longCuts phase y inward).Agree lo hi lo' hi') :
    seen (phasePair phase (lo+inward) (hi-inward)) y =
      seen (phasePair phase (lo'+inward) (hi'-inward)) y := by
  have first := (cuts.1 (y-inward-phaseMargin phase) (by simp [longCuts])).1
  have last := (cuts.2.1 (y+inward+phaseMargin phase) (by simp [longCuts])).2
  have start := (cuts.1 (y-inward-(phase.val : Int)) (by simp [longCuts])).1
  have stop := (cuts.2.1 (y+inward+(phase.val : Int)) (by simp [longCuts])).2
  apply Prod.ext
  · change intervalPhase phase (lo+inward) (hi-inward) y =
      intervalPhase phase (lo'+inward) (hi'-inward) y
    unfold intervalPhase
    by_cases even : phase.val % 2 = 0
    · simp only [if_pos even,interval]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      omega
    · simp only [if_neg even,pulse]
      have readLo := SameCuts.eq_at cuts.1 (show y-inward-phaseMargin phase ∈ (longCuts phase y inward).start by simp [longCuts])
      have readHi := SameCuts.eq_at cuts.2.1 (show y+inward+phaseMargin phase ∈ (longCuts phase y inward).stop by simp [longCuts])
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq,Bool.or_eq_true]
      omega
  · change interval (lo+inward+(phase.val : Int)) (hi-inward-(phase.val : Int)) y =
      interval (lo'+inward+(phase.val : Int)) (hi'-inward-(phase.val : Int)) y
    apply Bool.eq_iff_iff.mpr
    simp only [interval,decide_eq_true_eq]
    omega

private theorem positive_agrees (blocks : Nat) (phase : Fin 4) (y lo hi lo' hi' : Int)
    (cuts : (cutsPositive blocks phase y).Agree lo hi lo' hi') :
    seen (alignedPhase blocks phase (lo+1) (hi-1)) y =
      seen (alignedPhase blocks phase (lo'+1) (hi'-1)) y := by
  let b := recentInward blocks
  let a := recentInward (blocks-1)
  obtain ⟨long,shorts⟩ := (EndpointCuts.agree_combine _ _ _ _ _ _).mp cuts
  obtain ⟨recent,earlier⟩ := (EndpointCuts.agree_combine _ _ _ _ _ _).mp shorts
  have big1 := (recent.2.2 _ (shortSpan_mem b 8 (by decide))).2
  have middle1 := (recent.2.2 _ (shortSpan_mem b 0 (by decide))).2
  have small1 := (earlier.2.2 _ (shortSpan_mem a 0 (by decide))).2
  unfold alignedPhase
  dsimp only
  have big : (lo+1+2*(4*(blocks : Int))+7 ≤ hi-1) ↔
      (lo'+1+2*(4*(blocks : Int))+7 ≤ hi'-1) := by dsimp [recentInward,b] at big1; omega
  have middle : (lo+1+2*(4*(blocks : Int))-1 ≤ hi-1) ↔
      (lo'+1+2*(4*(blocks : Int))-1 ≤ hi'-1) := by dsimp [recentInward,b] at middle1; omega
  have small : (0 < blocks ∧ lo+1+2*(4*((blocks-1 : Nat) : Int))-1 ≤ hi-1) ↔
      (0 < blocks ∧ lo'+1+2*(4*((blocks-1 : Nat) : Int))-1 ≤ hi'-1) := by
    dsimp [recentInward,a] at small1
    omega
  by_cases bigFits : lo+1+2*(4*(blocks : Int))+7 ≤ hi-1
  · rw [if_pos bigFits,if_pos (big.mp bigFits)]
    have agree := long_agrees phase y b lo hi lo' hi' long
    simpa only [b,recentInward,show ∀ q : Int, lo+1+q = lo+(q+1) by intro q; omega,
      show ∀ q : Int, lo'+1+q = lo'+(q+1) by intro q; omega,
      show ∀ q : Int, hi-1-q = hi-(q+1) by intro q; omega,
      show ∀ q : Int, hi'-1-q = hi'-(q+1) by intro q; omega] using agree
  · rw [if_neg bigFits,if_neg (fun fit => bigFits (big.mpr fit))]
    by_cases room : lo+1+2*(4*(blocks : Int))-1 ≤ hi-1
    · rw [if_pos room,if_pos (middle.mp room)]
      have agree := short_agrees phase.val y b lo hi lo' hi' recent (by dsimp [recentInward,b]; omega)
      simpa only [b,recentInward,show ∀ q : Int, lo+1+q = lo+(q+1) by intro q; omega,
        show ∀ q : Int, lo'+1+q = lo'+(q+1) by intro q; omega,
        show ∀ q : Int, hi-1-q = hi-(q+1) by intro q; omega,
        show ∀ q : Int, hi'-1-q = hi'-(q+1) by intro q; omega] using agree
    · rw [if_neg room,if_neg (fun fit => room (middle.mpr fit))]
      by_cases earlierFits : 0 < blocks ∧ lo+1+2*(4*((blocks-1 : Nat) : Int))-1 ≤ hi-1
      · rw [if_pos earlierFits,if_pos (small.mp earlierFits)]
        have bounds : 2*a-1 ≤ hi-lo ∧ hi-lo < 2*a+7 := by
          have := earlierFits.1
          have := earlierFits.2
          dsimp [recentInward,a]
          omega
        have agree := short_agrees (4+phase.val) y a lo hi lo' hi' earlier bounds
        simpa only [a,recentInward,show ∀ q : Int, lo+1+q = lo+(q+1) by intro q; omega,
          show ∀ q : Int, lo'+1+q = lo'+(q+1) by intro q; omega,
          show ∀ q : Int, hi-1-q = hi-(q+1) by intro q; omega,
          show ∀ q : Int, hi'-1-q = hi'-(q+1) by intro q; omega] using agree
      · rw [if_neg earlierFits,if_neg (fun fit => earlierFits (small.mpr fit))]

theorem query_agrees (time : Nat) (y lo hi lo' hi' : Int)
    (cuts : (queryCuts time y).Agree lo hi lo' hi') :
    seen (phasePredict time lo hi) y = seen (phasePredict time lo' hi') y := by
  cases time with
  | zero =>
    have low := (cuts.1 y (by simp [queryCuts])).1
    have high := (cuts.2.1 y (by simp [queryCuts])).2
    apply Prod.ext
    · rfl
    · change interval lo hi y = interval lo' hi' y
      apply Bool.eq_iff_iff.mpr
      simp only [interval,decide_eq_true_eq,low,high]
  | succ t => exact positive_agrees _ _ _ _ _ _ _ cuts

end CVLab.CausalColumnSeam.ExteriorCut.BlankWestRuns.Inverse
