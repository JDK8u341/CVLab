import CVLab.FrontInteriorMixed
import CVLab.FrontSixthSegment

namespace CVLab.FrontFifth.History.ShortTail

open Segment
open PeriodicColumns (liveInterval)

/-- Elapsed cells and the live suffix of a short tail. -/
abbrev Profile := Σ elapsed : Fin 7, Fin (elapsed.val+1)

private def recentLive : List Bool → Nat
  | true :: rest => recentLive rest + 1
  | _ => 0

private theorem recentLive_le (bits : List Bool) : recentLive bits ≤ bits.length := by
  induction bits with
  | nil => decide
  | cons bit rest ih =>
    cases bit
    · exact Nat.zero_le _
    · exact Nat.succ_le_succ ih

private theorem recentLive_true (bits : List Bool) (i : Nat) (within : i < recentLive bits) :
    bits[i]'(Nat.lt_of_lt_of_le within (recentLive_le bits)) = true := by
  induction bits generalizing i with
  | nil => contradiction
  | cons bit rest ih =>
    cases bit with
    | false => contradiction
    | true =>
      cases i with
      | zero => rfl
      | succ i =>
        exact ih i (by simpa only [recentLive,Nat.add_lt_add_iff_right] using within)

private theorem recentLive_false (bits : List Bool) (within : recentLive bits < bits.length) :
    bits[recentLive bits] = false := by
  induction bits with
  | nil => contradiction
  | cons bit rest ih =>
    cases bit with
    | false => rfl
    | true => exact ih (by simpa only [recentLive,List.length_cons,Nat.add_lt_add_iff_right] using within)

def profile (bits : List Bool) (short : bits.length ≤ 6) : Profile :=
  ⟨⟨bits.length,by omega⟩,⟨recentLive bits,by
    change recentLive bits < bits.length+1
    have := recentLive_le bits
    omega⟩⟩

def profiles : List Profile :=
  (List.finRange 7).flatMap fun elapsed => (List.finRange (elapsed.val+1)).map fun k => ⟨elapsed,k⟩

theorem profiles_complete (shape : Profile) : shape ∈ profiles := by
  exact List.mem_flatMap.mpr ⟨shape.1,CVLab.mem_finRange _,List.mem_map.mpr ⟨shape.2,CVLab.mem_finRange _,by
    cases shape
    rfl⟩⟩

theorem profiles_length : profiles.length = 28 := by decide +kernel

/-- A physical representative for each profile, starting at the new cut. -/
def Profile.bits (shape : Profile) : List Bool :=
  List.replicate shape.2.val true ++ List.replicate (shape.1.val-shape.2.val) false

theorem Profile.bits_length (shape : Profile) : shape.bits.length = shape.1.val := by
  have := shape.2.isLt
  simp only [Profile.bits,List.length_append,List.length_replicate]
  omega

private theorem recentLive_rep (live dead : Nat) :
    recentLive (List.replicate live true ++ List.replicate dead false) = live := by
  induction live with
  | zero =>
    cases dead <;> rfl
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,recentLive,ih]

private theorem fin_heq {n m : Nat} (cap : n = m) (a : Fin n) (b : Fin m)
    (value : a.val = b.val) : HEq a b := by
  subst m
  exact heq_of_eq (Fin.ext value)

theorem Profile.realized (shape : Profile) :
    profile shape.bits (by rw [shape.bits_length]; exact Nat.le_of_lt_succ shape.1.isLt) = shape := by
  obtain ⟨elapsed,k⟩ := shape
  have length := Profile.bits_length ⟨elapsed,k⟩
  have live : recentLive (Profile.bits ⟨elapsed,k⟩) = k.val := recentLive_rep _ _
  unfold profile
  apply Sigma.ext (Fin.ext length)
  exact fin_heq (congrArg (·+1) length) _ _ live

/-- The old interval shifts left, and its left endpoint may clip at the new
    horizon. Its right endpoint and the new live suffix are both short. -/
def output (shape : Profile) (offset : Nat) : ShortCode :=
  let h := shape.1.val
  let k := shape.2.val
  have hb := shape.1.isLt
  have kb := shape.2.isLt
  let count : Fin 7 := ⟨k,by omega⟩
  ⟨count,if kept : offset < 15 then
    some (⟨offset-h,by omega⟩,⟨6-h,by change 6-h < 7-k; omega⟩)
  else none⟩

private def pastAfter (t offset : Nat) (bits : List Bool) : Int → Bool :=
  advancePast ((firstDeadCode t offset).representative t) (bitBlocks bits)

private theorem firstDead_rep (t offset : Nat) (z : Int) :
    (firstDeadCode t offset).representative t z =
      if offset < 15 then liveInterval ((offset : Int)-2*(t : Int)) (-2) z else false := by
  have empty : canonical 0 z = false := decide_eq_false (by omega)
  by_cases kept : offset < 15
  · simp only [firstDeadCode,dif_pos kept,Code.representative,if_pos kept]
    change (liveInterval ((offset : Int)-2*(t : Int)) (-2) z || canonical 0 z) = _
    rw [empty,Bool.or_false]
  · simpa only [firstDeadCode,dif_neg kept,Code.representative,if_neg kept,Fin.val_zero] using empty

private theorem gap_after (source : Int → Bool) (dark : source (-1) = false) (bits : List Bool) :
    advancePast source (bitBlocks bits) (-(bits.length : Int)-1) = false := by
  rw [advancePast_bit_before _ bits _ (by omega),
    show (bits.length : Int)+(-(bits.length : Int)-1) = -1 by omega,dark]

private theorem firstDead_dark (t offset : Nat) :
    (firstDeadCode t offset).representative t (-1) = false := by
  rw [firstDead_rep]
  split
  · exact decide_eq_false (by omega)
  · rfl

private theorem tailFits (source : Int → Bool) (dark : source (-1) = false)
    (t : Nat) (bits : List Bool) (late : 12 ≤ t) (short : bits.length ≤ 6) :
    FrontContinuation.Fits (advancePast source (bitBlocks bits)) 0
      (⟨recentLive bits,by have := recentLive_le bits; omega⟩ : FrontContinuation.State (2*t)) := by
  let k := recentLive bits
  have bound : k ≤ bits.length := recentLive_le bits
  let state : FrontContinuation.State (2*t) := ⟨k,by omega⟩
  have capped : FrontContinuation.jumpLive 0 k = state := by
    apply Fin.ext
    simp only [FrontContinuation.jumpLive,Fin.val_zero,Nat.zero_add,state]
    exact Nat.min_eq_right (by omega)
  change FrontContinuation.Fits (advancePast source (bitBlocks bits)) 0 state
  rw [← capped]
  apply FrontContinuation.fits_at_dead
  · by_cases inside : k < bits.length
    · rw [show (0 : Int)-(k : Int)-1 = -((k : Int)+1) by omega]
      exact (advancePast_bit _ bits k inside).trans (recentLive_false bits inside)
    · have last : k = bits.length := by omega
      rw [last,Int.zero_sub]
      exact gap_after source dark bits
  · intro z lo hi
    let i := (-z-1).toNat
    have within : i < k := by dsimp [i]; omega
    have coordinate : -((i : Int)+1) = z := by dsimp [i]; omega
    have cell := (advancePast_bit source bits i (by omega)).trans
      (recentLive_true bits i within)
    rw [coordinate] at cell
    exact cell

private theorem view_before (t offset : Nat) (bits : List Bool)
    (late : 12 ≤ t) (short : bits.length ≤ 6) (z : Int)
    (atOld : z ≤ -(bits.length : Int)-1) :
    olderView t (pastAfter t offset bits) z =
      if offset < 15 then liveInterval (((offset-bits.length : Nat) : Int)-2*(t : Int))
        (-2-(bits.length : Int)) z else false := by
  have past : z < 0 := by omega
  have before : (bits.length : Int)+z < 0 := by omega
  have clipped : ((-8 : Int) - ((2*t-8 : Nat) : Int) ≤ z ∧
    z ≤ (-8 : Int) + ((2*t-8 : Nat) : Int)) ↔ -2*(t : Int) ≤ z := by omega
  unfold olderView FrontStream.clipped
  by_cases within : -2*(t : Int) ≤ z
  · rw [if_pos (clipped.mpr within),FrontPair.join,if_pos past,pastAfter,advancePast_bit_before _ bits z before]
    rw [firstDead_rep]
    split
    · simp only [liveInterval,decide_eq_decide]
      omega
    · rfl
  · rw [if_neg (fun h => within (clipped.mp h))]
    split
    · exact (decide_eq_false (by omega)).symm
    · rfl

/-- Every short tail yields the same raw output on every age in the
    applicable range, before the phase-specific history quotient. -/
theorem prepared (t offset : Nat) (bits : List Bool) (late : 12 ≤ t) (short : bits.length ≤ 6) :
    let past := pastAfter t offset bits
    ∃ (state : FrontContinuation.State (2*t)) (locate : Unit → FrontStream.Located (olderView t past) (-8)),
      FrontContinuation.Fits past 0 state ∧
        encodePrepared t state locate = .inr (output (profile bits short) offset) := by
  let count : Fin 7 := ⟨recentLive bits,by have := recentLive_le bits; omega⟩
  have fit := tailFits _ (firstDead_dark t offset) t bits late short
  by_cases kept : offset < 15
  · let left : Fin 15 := ⟨offset-bits.length,by omega⟩
    let right : Fin (7-count.val) := ⟨6-bits.length,by
      have := recentLive_le bits
      dsimp [count]
      omega⟩
    let lo : Int := (left.val : Int)-2*(t : Int)
    let hi : Int := (right.val : Int)-8
    have upper : hi = -2-(bits.length : Int) := by dsimp [hi,right]; omega
    have inside : lo ≤ -8 ∧ -8 ≤ hi := by dsimp [lo,left]; omega
    have agrees (z : Int) (before : z ≤ hi+1) :
        olderView t (pastAfter t offset bits) z = liveInterval lo hi z := by
      rw [view_before t offset bits late short z (by omega),if_pos kept,← upper]
    let run : FrontPair.Run (olderView t (pastAfter t offset bits)) :=
      ⟨lo,hi,fun z le ge => (agrees z (by omega)).trans (decide_eq_true ⟨le,ge⟩),
        (agrees (lo-1) (by omega)).trans (decide_eq_false (by omega)),
        (agrees (hi+1) (by omega)).trans (decide_eq_false (by omega))⟩
    refine ⟨⟨count.val,by have := count.isLt; omega⟩,fun _ => .live run inside,fit,?_⟩
    rw [encodePrepared_known_run t count (by have := count.isLt; omega) left right run inside rfl rfl]
    simp only [output,profile,dif_pos kept]
    rfl
  · have dark : olderView t (pastAfter t offset bits) (-8) = false := by
      rw [view_before t offset bits late short (-8) (by omega),if_neg kept]
    refine ⟨⟨count.val,by have := count.isLt; omega⟩,fun _ => .dead dark,fit,?_⟩
    rw [encodePrepared_dark t count (by have := count.isLt; omega) dark]
    simp only [output,profile,dif_neg kept]
    rfl

/-- The short suffix stays at the cut. The earlier run is translated by the
    whole input length, with its left endpoint clipped to the viewing window. -/
def lowOutput (prior : ShortCode) (leading : Nat) (shape : Profile) : ShortCode :=
  let shift := leading+1+shape.1.val
  let count : Fin 7 := ⟨shape.2.val,by have := shape.1.isLt; have := shape.2.isLt; omega⟩
  ⟨count,match prior.2 with
    | none => none
    | some (left,right) =>
      if kept : shift ≤ right.val then
        some (⟨left.val-shift,by have := left.isLt; omega⟩,
          ⟨right.val-shift,by
            have := right.isLt
            have := shape.2.isLt
            change right.val-shift < 7-shape.2.val
            omega⟩)
      else none⟩

private def lowSource (t : Nat) (prior : ShortCode) (leading : Nat) : Int → Bool :=
  afterSegment (afterSegment (Code.representative t (.inr prior)) (fun _ => true) leading)
    (fun _ => false) 1

private def lowPast (t : Nat) (prior : ShortCode) (leading : Nat) (bits : List Bool) : Int → Bool :=
  advancePast (lowSource t prior leading) (bitBlocks bits)

private def shiftedEarly (t : Nat) (prior : ShortCode) (shift : Nat) (z : Int) : Bool :=
  match prior.2 with
  | none => false
  | some (left,right) =>
    liveInterval (((left.val-shift : Nat) : Int)-2*(t : Int)) ((right.val : Int)-8-shift) z

private def shiftedSuffix (prior : ShortCode) (leading elapsed : Nat) (z : Int) : Bool :=
  liveInterval (-(prior.1.val : Int)-leading-1-elapsed) (-2-(elapsed : Int)) z

private theorem short_rep_clipped (t : Nat) (prior : ShortCode) (shift : Nat) (z : Int)
    (within : -2*(t : Int) ≤ z) :
    Code.representative t (.inr prior) ((shift : Int)+z) =
      (shiftedEarly t prior shift z || canonical prior.1.val ((shift : Int)+z)) := by
  obtain ⟨count,run⟩ := prior
  cases run with
  | none => rfl
  | some pair =>
    obtain ⟨left,right⟩ := pair
    simp only [Code.representative,shiftedEarly]
    congr 1
    simp only [liveInterval,decide_eq_decide]
    omega

private theorem shiftedEarly_left (t : Nat) (prior : ShortCode) (shift : Nat) (z : Int)
    (below : z < -2*(t : Int)) : shiftedEarly t prior shift z = false := by
  obtain ⟨count,run⟩ := prior
  cases run with
  | none => rfl
  | some pair =>
    obtain ⟨left,right⟩ := pair
    exact decide_eq_false (by omega)

private theorem shiftedEarly_right (t : Nat) (prior : ShortCode) (shift : Nat) (z : Int)
    (above : -(prior.1.val : Int)-shift-1 ≤ z) : shiftedEarly t prior shift z = false := by
  obtain ⟨count,run⟩ := prior
  cases run with
  | none => rfl
  | some pair =>
    obtain ⟨left,right⟩ := pair
    have bound := right.isLt
    exact decide_eq_false (by change -(count.val : Int)-shift-1 ≤ z at above; omega)

private theorem view_low_before (t : Nat) (prior : ShortCode) (leading : Nat) (bits : List Bool)
    (late : 28 ≤ t) (low : leading ≤ 6) (short : bits.length ≤ 6) (z : Int)
    (atOld : z ≤ -(bits.length : Int)-1) :
    olderView t (lowPast t prior leading bits) z =
      (shiftedEarly t prior (leading+1+bits.length) z || shiftedSuffix prior leading bits.length z) := by
  have countFit := prior.1.isLt
  have before : (bits.length : Int)+z < 0 := by omega
  have clipped : ((-8 : Int) - ((2*t-8 : Nat) : Int) ≤ z ∧
    z ≤ (-8 : Int) + ((2*t-8 : Nat) : Int)) ↔ -2*(t : Int) ≤ z := by omega
  unfold olderView FrontStream.clipped
  by_cases within : -2*(t : Int) ≤ z
  · rw [if_pos (clipped.mpr within),FrontPair.join,if_pos (show z < 0 by omega),
      lowPast,advancePast_bit_before _ bits z before]
    unfold lowSource
    rw [afterSegment]
    by_cases dead : (1 : Int)+(bits.length : Int)+z < 0
    · rw [if_pos (by simpa only [Int.natCast_one,Int.add_assoc] using dead)]
      rw [afterSegment]
      by_cases older : ((leading+1+bits.length : Nat) : Int)+z < 0
      · rw [if_pos (by simpa only [Int.natCast_one,Int.natCast_add,Int.add_assoc] using older)]
        rw [show (leading : Int)+(↑(1 : Nat)+((bits.length : Int)+z)) =
          ((leading+1+bits.length : Nat) : Int)+z by simp [Int.add_assoc]]
        rw [short_rep_clipped _ _ _ _ within]
        congr 1
        simp only [canonical,shiftedSuffix,liveInterval,decide_eq_decide,Int.natCast_add,Int.natCast_one]
        omega
      · rw [if_neg (by simpa only [Int.natCast_one,Int.natCast_add,Int.add_assoc] using older)]
        have on : shiftedSuffix prior leading bits.length z = true := decide_eq_true (by omega)
        rw [on,Bool.or_true]
    · rw [if_neg (by simpa only [Int.natCast_one,Int.add_assoc] using dead)]
      have off : shiftedSuffix prior leading bits.length z = false := decide_eq_false (by omega)
      have dark := shiftedEarly_right t prior (leading+1+bits.length) z (by omega)
      rw [off,dark]
      rfl
  · rw [if_neg (fun h => within (clipped.mp h)),
      shiftedEarly_left _ _ _ _ (by omega)]
    have dark : shiftedSuffix prior leading bits.length z = false := decide_eq_false (by omega)
    rw [dark]
    rfl

private theorem low_no_early (t : Nat) (prior : ShortCode) (leading : Nat) (bits : List Bool)
    (late : 28 ≤ t) (low : leading ≤ 6) (short : bits.length ≤ 6)
    (count : Fin 7) (notEarly : shiftedEarly t prior (leading+1+bits.length) (-8) = false) :
    ∃ locate : Unit → FrontStream.Located (olderView t (lowPast t prior leading bits)) (-8),
      encodePrepared t ⟨count.val,by have := count.isLt; omega⟩ locate = .inr ⟨count,none⟩ := by
  let lo : Int := -(prior.1.val : Int)-leading-1-bits.length
  let hi : Int := -2-(bits.length : Int)
  have cap : count.val ≤ 2*t := by have := count.isLt; omega
  by_cases inside : lo ≤ -8 ∧ -8 ≤ hi
  · have agrees (z : Int) (left : lo-1 ≤ z) (right : z ≤ hi+1) :
        olderView t (lowPast t prior leading bits) z = liveInterval lo hi z := by
      rw [view_low_before t prior leading bits late low short z (by dsimp [hi] at right; omega),
        shiftedEarly_right _ _ _ _ (by dsimp [lo] at left; omega),Bool.false_or]
      rfl
    let run : FrontPair.Run (olderView t (lowPast t prior leading bits)) :=
      ⟨lo,hi,fun z left right => (agrees z (by omega) (by omega)).trans (decide_eq_true ⟨left,right⟩),
        (agrees (lo-1) (by omega) (by omega)).trans (decide_eq_false (by omega)),
        (agrees (hi+1) (by omega) (by omega)).trans (decide_eq_false (by omega))⟩
    exact ⟨fun _ => .live run inside,encodePrepared_far_run t count cap run inside (by
      dsimp [run,lo]
      have := prior.1.isLt
      omega)⟩
  · have dark : olderView t (lowPast t prior leading bits) (-8) = false := by
      rw [view_low_before t prior leading bits late low short (-8) (by omega),notEarly,Bool.false_or]
      exact decide_eq_false inside
    exact ⟨fun _ => .dead dark,encodePrepared_dark t count cap dark⟩

/-- The middle run may contain the anchor, but its left endpoint is too
    close to the cut to survive the early-history encoding. -/
private theorem low_prepared (t : Nat) (prior : ShortCode) (leading : Nat) (bits : List Bool)
    (late : 28 ≤ t) (low : leading ≤ 6) (short : bits.length ≤ 6) :
    let past := lowPast t prior leading bits
    ∃ (state : FrontContinuation.State (2*t)) (locate : Unit → FrontStream.Located (olderView t past) (-8)),
      FrontContinuation.Fits past 0 state ∧
        encodePrepared t state locate = .inr (lowOutput prior leading (profile bits short)) := by
  let count : Fin 7 := ⟨recentLive bits,by have := recentLive_le bits; omega⟩
  let shift := leading+1+bits.length
  have fit := tailFits (lowSource t prior leading) rfl t bits (by omega) short
  have cap : count.val ≤ 2*t := by have := count.isLt; omega
  cases old : prior.2 with
  | none =>
    obtain ⟨locate,result⟩ := low_no_early t prior leading bits late low short count (by simp [shiftedEarly,old])
    exact ⟨⟨count.val,by omega⟩,locate,fit,by simpa only [lowOutput,old,profile] using result⟩
  | some pair =>
    obtain ⟨left,right⟩ := pair
    have rightFit := right.isLt
    by_cases kept : shift ≤ right.val
    · let newLeft : Fin 15 := ⟨left.val-shift,by have := left.isLt; omega⟩
      let newRight : Fin (7-count.val) := ⟨right.val-shift,by
        have := recentLive_le bits
        dsimp [shift,count]
        omega⟩
      let lo : Int := (newLeft.val : Int)-2*(t : Int)
      let hi : Int := (newRight.val : Int)-8
      have inside : lo ≤ -8 ∧ -8 ≤ hi := by have := newLeft.isLt; dsimp [lo,hi]; omega
      have upper : hi = (right.val : Int)-8-shift := by dsimp [hi,newRight]; omega
      have agrees (z : Int) (within : z ≤ hi+1) :
          olderView t (lowPast t prior leading bits) z = liveInterval lo hi z := by
        have before : z ≤ -(bits.length : Int)-1 := by dsimp [shift] at upper; omega
        have off : shiftedSuffix prior leading bits.length z = false := decide_eq_false (by
          dsimp [shift] at upper
          omega)
        rw [view_low_before t prior leading bits late low short z before,off,Bool.or_false,
          shiftedEarly,old,upper]
      let run : FrontPair.Run (olderView t (lowPast t prior leading bits)) :=
        ⟨lo,hi,fun z a b => (agrees z (by omega)).trans (decide_eq_true ⟨a,b⟩),
          (agrees (lo-1) (by omega)).trans (decide_eq_false (by omega)),
          (agrees (hi+1) (by omega)).trans (decide_eq_false (by omega))⟩
      refine ⟨⟨count.val,by omega⟩,fun _ => .live run inside,fit,?_⟩
      rw [encodePrepared_known_run t count cap newLeft newRight run inside rfl rfl]
      have kept' : leading+1+bits.length ≤ right.val := kept
      simp only [lowOutput,old,profile,dif_pos kept']
      rfl
    · have notEarly : shiftedEarly t prior shift (-8) = false := by
        rw [shiftedEarly,old]
        exact decide_eq_false (by omega)
      obtain ⟨locate,result⟩ := low_no_early t prior leading bits late low short count notEarly
      have dropped : ¬ leading+1+bits.length ≤ right.val := kept
      exact ⟨⟨count.val,by omega⟩,locate,fit,by simpa only [lowOutput,old,profile,dif_neg dropped] using result⟩

/-- A preceding dead cell separates the run inspected at -8 from a short
    tail. Its endpoint witness can be transported between equal profiles. -/
theorem prepared_pair (t : Nat) (late : 12 ≤ t) (source : Int → Bool)
    (dark : source (-1) = false) (a b : List Bool) (sa : a.length ≤ 6) (sb : b.length ≤ 6)
    (same : profile a sa = profile b sb) :
    let pa := advancePast source (bitBlocks a)
    let pb := advancePast source (bitBlocks b)
    ∃ (state : FrontContinuation.State (2*t))
      (locateA : Unit → FrontStream.Located (olderView t pa) (-8))
      (locateB : Unit → FrontStream.Located (olderView t pb) (-8)),
      FrontContinuation.Fits pa 0 state ∧ FrontContinuation.Fits pb 0 state ∧
        encodePrepared t state locateA = encodePrepared t state locateB := by
  simp only
  have length : a.length = b.length := congrArg (fun q : Profile => q.1.val) same
  have suffix : recentLive a = recentLive b := congrArg (fun q : Profile => q.2.val) same
  let pa := advancePast source (bitBlocks a)
  let pb := advancePast source (bitBlocks b)
  let gap : Int := -(a.length : Int)-1
  have before (z : Int) (old : z ≤ gap) : olderView t pa z = olderView t pb z := by
    have neg : z < 0 := by dsimp [gap] at old; omega
    have shifted : (a.length : Int)+z < 0 := by dsimp [gap] at old; omega
    simp only [olderView,FrontStream.clipped]
    split
    · simp only [FrontPair.join,if_pos neg,pa,pb,advancePast_bit_before _ a _ shifted,
        advancePast_bit_before _ b _ (by rw [← length]; exact shifted),length]
    · rfl
  have gapDark : olderView t pa gap = false := by
    simp only [olderView,FrontStream.clipped]
    split
    · rw [FrontPair.join,if_pos (show gap < 0 by dsimp [gap]; omega)]
      exact gap_after source dark a
    · rfl
  let state : FrontContinuation.State (2*t) := ⟨recentLive a,by have := recentLive_le a; omega⟩
  have fitA : FrontContinuation.Fits pa 0 state := tailFits source dark t a late sa
  have fitB : FrontContinuation.Fits pb 0 state := by
    have eq : state = (⟨recentLive b,by have := recentLive_le b; omega⟩ : FrontContinuation.State (2*t)) :=
      Fin.ext suffix
    rw [eq]
    exact tailFits source dark t b late sb
  have older : (-8 : Int) < gap := by dsimp [gap]; omega
  let location : FrontStream.Located (olderView t pa) (-8) :=
    FrontStream.locate (FrontPair.join pa blankFuture) (2*t-8) (-8) 0 (by omega)
      (fun _ lo hi => False.elim (by omega))
  cases location with
  | dead cell =>
    have cellB := (before (-8) (by omega)).symm.trans cell
    exact ⟨state,fun _ => .dead cell,fun _ => .dead cellB,fitA,fitB,by unfold encodePrepared; split <;> rfl⟩
  | live run inside =>
    have upper : run.hi < gap := by
      apply Classical.byContradiction
      intro covered
      have cell := run.live gap (by omega) (by omega)
      rw [gapDark] at cell
      contradiction
    let runB : FrontPair.Run (olderView t pb) :=
      ⟨run.lo,run.hi,fun z lo hi => (before z (by omega)).symm.trans (run.live z lo hi),
        (before (run.lo-1) (by omega)).symm.trans run.before,
        (before (run.hi+1) (by omega)).symm.trans run.after⟩
    exact ⟨state,fun _ => .live run inside,fun _ => .live runB inside,fitA,fitB,
      by unfold encodePrepared; split <;> rfl⟩

/-- A machine that respects short-tail profiles can canonicalize the tail
    of any mixed input, including when its live prefix is short. -/
theorem mixed_profile (machine : GuardedAdvance α)
    (encode_profile : ∀ (source : Int → Bool), source (-1) = false →
      ∀ a b (sa : a.length ≤ 6) (sb : b.length ≤ 6), profile a sa = profile b sb →
        machine.encode (advancePast source (bitBlocks a)) =
          machine.encode (advancePast source (bitBlocks b)))
    (leading : Nat) (tail : List FrontStream.Block) (short : FrontStream.span tail ≤ 6) (code : α) :
    let bits := blockBits tail
    let shape := profile bits (by rwa [blockBits_length])
    (SegmentForm.mixed leading tail).runWith machine code =
      (SegmentForm.mixed leading (bitBlocks shape.bits)).runWith machine code := by
  let bits := blockBits tail
  have fits : bits.length ≤ 6 := by rwa [blockBits_length]
  let shape := profile bits fits
  have canonicalFits : shape.bits.length ≤ 6 := by rw [shape.bits_length]; exact Nat.le_of_lt_succ shape.1.isLt
  change machine.advance _ tail = machine.advance _ (bitBlocks shape.bits)
  let shifted := machine.appendBlock code true leading
  change machine.advance (machine.appendBlock shifted false 1) tail =
    machine.advance (machine.appendBlock shifted false 1) (bitBlocks shape.bits)
  rw [← machine.advance_bits,← machine.roundtrip shifted,machine.append_encode,
    machine.advance_encode,machine.advance_encode]
  exact encode_profile _ (by rfl) bits shape.bits fits canonicalFits shape.realized.symm

theorem five_mixed_profile (program : BlockProgram high t) (late : 28 ≤ t)
    (leading : Nat) (tail : List FrontStream.Block) (short : FrontStream.span tail ≤ 6)
    (code : CompactCode high t) :
    let shape := profile (blockBits tail) (by rwa [blockBits_length])
    (SegmentForm.mixed leading tail).runWith (fiveOrdinal program late).machine code =
      (SegmentForm.mixed leading (bitBlocks shape.bits)).runWith (fiveOrdinal program late).machine code := by
  apply mixed_profile (fiveOrdinal program late).machine _ leading tail short code
  intro source dark a b sa sb same
  obtain ⟨state,la,lb,fa,fb,raw⟩ := prepared_pair t (by omega) source dark a b sa sb same
  apply (program.catalog.encode_eq_iff late _ _).mpr
  intro future offset
  rw [← prepared_exact high (by omega) fa la,← prepared_exact high (by omega) fb lb,raw]


private theorem encode_of_reads (compiled : Compiled high (phaseOf t)) (late : 28 ≤ t)
    (past : Int → Bool) (raw : Code t)
    (correct : ∀ future i, decode high t raw future i =
      Obs high t ((i : Int)-t) (FrontPair.join past future)) :
    compiled.encode past = compiled.compress raw := by
  apply compiled.observational_injective late
  intro future i
  rw [← compiled.expand_exact late,← compiled.expand_exact late,compiled.exact late,compiled.decode_compress late]
  exact (correct future i).symm

/-- A short tail's sixteen output labels depend on its profile and phase. -/
theorem five_sample (program : BlockProgram high t) (late : 28 ≤ t) (bits : List Bool)
    (short : bits.length ≤ 6) (j : Fin 16) :
    InteriorMixed.sample (fiveOrdinal program late) (bitBlocks bits) j =
      .inr (program.catalog.index (output (profile bits short) (15-j.val))) := by
  let offset := 15-j.val
  let raw := firstDeadCode t offset
  let past := raw.representative t
  have initial : program.catalog.encode past = program.catalog.compress raw :=
    encode_of_reads program.catalog late past raw (fun future i => raw.representative_exact (by omega) high future i)
  change program.advance late (program.catalog.compress raw) (bitBlocks bits) = _
  rw [← initial,program.advance_encode late]
  obtain ⟨state,locate,fits,result⟩ := prepared t offset bits (by omega) short
  have exactAt (future : Int → Bool) (i : Nat) :=
    prepared_exact high (by omega) fits locate future i
  rw [result] at exactAt
  exact encode_of_reads program.catalog late _ _ exactAt

/-- Prepare the age-independent output vector using any short catalog indexer. -/
def phaseResponses (index : ShortCode → α) (shape : Profile) : Vector α 16 :=
  Vector.ofFn (fun j => index (output shape (15-j.val)))

@[nospecialize] def phasePrepared [DecidableEq α] (index : ShortCode → α) (shape : Profile) : InteriorMixed.Prepared α :=
  InteriorMixed.prepareResponses (phaseResponses index shape)

theorem five_prepare (program : BlockProgram high t) (late : 28 ≤ t) (bits : List Bool)
    (short : bits.length ≤ 6) :
    InteriorMixed.prepare (fiveOrdinal program late) (bitBlocks bits) =
      (phasePrepared program.catalog.index (profile bits short)).map Sum.inr := by
  have answers : Vector.ofFn (InteriorMixed.sample (fiveOrdinal program late) (bitBlocks bits)) =
      (phaseResponses program.catalog.index (profile bits short)).map Sum.inr := by
    apply Vector.ext
    intro i within
    simp only [Vector.getElem_ofFn,Vector.getElem_map,phaseResponses]
    exact five_sample program late bits short ⟨i,within⟩
  rw [InteriorMixed.prepare,answers,InteriorMixed.prepareResponses_map Sum.inr (fun _ _ => Sum.inr.inj)]
  rfl

private theorem prepare_bits (ordinal : OrdinalAdvance s t) (tail : List FrontStream.Block) :
    InteriorMixed.prepare ordinal tail = InteriorMixed.prepare ordinal (bitBlocks (blockBits tail)) := by
  unfold InteriorMixed.prepare
  apply congrArg InteriorMixed.prepareResponses
  apply Vector.ext
  intro j inside
  simp only [Vector.getElem_ofFn,InteriorMixed.sample]
  exact (ordinal.machine.advance_bits _ tail).symm

/-- Only the 28 physical short profiles are needed for every nonconstant
    interior key. Tails longer than six cells are absorbed by the guard. -/
theorem moving_key_iff (ordinal : OrdinalAdvance s t)
    (templates : Profile → InteriorMixed.Prepared (OrdinalCode s t))
    (verified : ∀ bits short, InteriorMixed.prepare ordinal (bitBlocks bits) = templates (profile bits short))
    (key : InteriorMixed.Key (OrdinalCode s t)) (moving : key.lastChange.isSome = true) :
    (∃ (leading : InteriorMixed.Leading t) (tail : List FrontStream.Block),
      InteriorMixed.compile ordinal leading tail = key) ↔
    (∃ (leading : InteriorMixed.Leading t) (shape : Profile), (templates shape).atLeading leading = key) := by
  constructor
  · rintro ⟨leading,tail,exactKey⟩
    have short : FrontStream.span tail ≤ 6 := by
      apply Classical.byContradiction
      intro wide
      let base : OrdinalCode s t := .inl ⟨0,by have := ordinal.late; omega⟩
      have constant : (InteriorMixed.prepare ordinal tail).lastInWindow = none := by
        apply (InteriorMixed.constant_iff ordinal leading tail).mp
        refine ⟨(InteriorMixed.compile ordinal leading tail).run base,fun code => ?_⟩
        simp only [InteriorMixed.compile_exact]
        exact SegmentForm.long_tail_constant ordinal.machine leading.val tail (by omega) code base
      have placed : (InteriorMixed.compile ordinal leading tail).lastChange = none := by
        simp only [InteriorMixed.compile,InteriorMixed.Prepared.atLeading,constant,Option.map]
      rw [exactKey] at placed
      simp [placed] at moving
    let bits := blockBits tail
    have fits : bits.length ≤ 6 := by simpa only [bits,blockBits_length] using short
    refine ⟨leading,profile bits fits,?_⟩
    unfold InteriorMixed.compile at exactKey
    rw [prepare_bits ordinal tail,verified bits fits] at exactKey
    exact exactKey
  · rintro ⟨leading,shape,same⟩
    have fits : shape.bits.length ≤ 6 := by rw [shape.bits_length]; exact Nat.le_of_lt_succ shape.1.isLt
    refine ⟨leading,bitBlocks shape.bits,?_⟩
    unfold InteriorMixed.compile
    rw [verified shape.bits fits,shape.realized]
    exact same

end CVLab.FrontFifth.History.ShortTail

namespace CVLab.FrontSixth.History

open FrontFifth.History (phaseOf SegmentForm firstDeadCode)
open FrontFifth.History.ShortTail (profile output prepared phaseResponses phasePrepared)
open FrontFifth.History.Segment (bitBlocks)

private theorem encode_of_reads (compiled : Compiled high (phaseOf t)) (late : 60 ≤ t)
    (past : Int → Bool) (raw : Code t)
    (correct : ∀ future i, decode high t late raw future i =
      Obs high t ((i : Int)-t) (FrontPair.join past future)) :
    compiled.encode past = compiled.compress raw := by
  apply compiled.observational_injective late
  intro future i
  rw [← compiled.expand_exact late,← compiled.expand_exact late,compiled.exact late,compiled.decode_compress late]
  exact (correct future i).symm

theorem six_sample (program : BlockProgram high t) (late : 60 ≤ t) (bits : List Bool)
    (short : bits.length ≤ 6) (j : Fin 16) :
    FrontFifth.History.InteriorMixed.sample (program.ordinal late) (bitBlocks bits) j =
      .inr (program.catalog.index (output (profile bits short) (15-j.val))) := by
  let offset := 15-j.val
  let raw := FrontFifth.History.firstDeadCode t offset
  let past := raw.representative t
  have initial : program.catalog.encode past = program.catalog.compress raw :=
    encode_of_reads program.catalog late past raw (fun future i => representative_exact high late raw future i)
  change program.advance late (program.catalog.compress raw) (bitBlocks bits) = _
  rw [← initial,program.advance_encode late]
  obtain ⟨state,locate,fits,result⟩ := prepared t offset bits (by omega) short
  have exactAt (future : Int → Bool) (i : Nat) :=
    prepared_exact high late fits locate future i
  rw [result] at exactAt
  exact encode_of_reads program.catalog late _ _ exactAt

private theorem six_firstDead_phase (program : BlockProgram high t) (late : 60 ≤ t)
    (bits : List Bool) (short : bits.length ≤ 6) (d : Nat) :
    (program.ordinal late).machine.advance ((program.ordinal late).compress (firstDeadCode t d)) (bitBlocks bits) =
      .inr (program.catalog.index (output (profile bits short) d)) := by
  let j : Fin 16 := ⟨15-min 15 d,by omega⟩
  have index : 15-j.val = min 15 d := by dsimp [j]; omega
  have sameInput : firstDeadCode t (15-j.val) = firstDeadCode t d := by
    rw [index]
    by_cases kept : d < 15
    · rw [Nat.min_eq_right (by omega)]
    · rw [Nat.min_eq_left (by omega)]
      simp only [firstDeadCode,dif_neg kept,dif_neg (by decide : ¬ 15 < 15)]
  have sameOutput : output (profile bits short) (15-j.val) = output (profile bits short) d := by
    rw [index]
    by_cases kept : d < 15
    · rw [Nat.min_eq_right (by omega)]
    · rw [Nat.min_eq_left (by omega)]
      simp only [output,dif_neg kept,dif_neg (by decide : ¬ 15 < 15)]
  rw [← sameInput,← sameOutput]
  exact six_sample program late bits short j

/-- The long branch uses the same sixteen phase responses even at both
    boundaries of the prefix interval. -/
theorem six_mixed_long_phase (program : BlockProgram high t) (late : 60 ≤ t)
    (leading : Nat) (bits : List Bool) (short : bits.length ≤ 6) (i : Fin (2*t-6)) :
    (SegmentForm.mixed leading (bitBlocks bits)).runWith (program.ordinal late).machine (.inl i) =
      .inr (program.catalog.index (output (profile bits short) (SegmentForm.center t leading-i.val))) := by
  rw [SegmentForm.mixed_longWith]
  exact six_firstDead_phase program late bits short _

/-- A prefix of at least seven live cells makes the same first-dead formula
    available for short histories, including the saturated end of the ramp. -/
theorem six_wide_prefix_phase (program : BlockProgram high t) (late : 60 ≤ t)
    (leading : Nat) (wide : 7 ≤ leading) (bits : List Bool) (short : bits.length ≤ 6)
    (code : CompactCode high t) :
    let live := ((program.witness code).suffix (by omega)).val
    (SegmentForm.mixed leading (bitBlocks bits)).runWith (program.ordinal late).machine code =
      .inr (program.catalog.index (output (profile bits short) (2*t-1-(live+leading)))) := by
  let ordinal := program.ordinal late
  let live := ((program.witness code).suffix (by omega)).val
  obtain ⟨i,shifted,length⟩ := program.appendBlock_live late code wide
  change ordinal.machine.advance
      (ordinal.machine.appendBlock (program.appendBlock late code true leading) false 1) (bitBlocks bits) = _
  rw [shifted,ordinal.append_long i false 1 (by decide),FrontFifth.History.Code.appendDead_long]
  have offset : 2*t-8-i.val = 2*t-1-(live+leading) := by
    change i.val+7 = min (2*t) (live+leading) at length
    omega
  rw [offset]
  exact six_firstDead_phase program late bits short _

/-- A short history and a short live prefix use an age-independent raw
    response for every short tail. -/
theorem six_mixed_low_phase (program : BlockProgram high t) (late : 60 ≤ t)
    (prior : FrontFifth.History.ShortCode) (leading : Nat) (low : leading ≤ 6)
    (bits : List Bool) (short : bits.length ≤ 6) :
    (SegmentForm.mixed leading (bitBlocks bits)).runWith (program.ordinal late).machine
      (program.catalog.compress (.inr prior)) =
      .inr (program.catalog.index (FrontFifth.History.ShortTail.lowOutput prior leading (profile bits short))) := by
  let machine := (program.ordinal late).machine
  let past := FrontFifth.History.Code.representative t (.inr prior)
  have start : machine.encode past = program.catalog.compress (.inr prior) :=
    encode_of_reads program.catalog late past (.inr prior) (fun future offset =>
      representative_exact high late (.inr prior) future offset)
  change machine.advance (machine.appendBlock
    (machine.appendBlock (program.catalog.compress (.inr prior)) true leading) false 1) (bitBlocks bits) = _
  rw [← start,machine.append_encode,machine.append_encode,machine.advance_encode]
  obtain ⟨state,locate,fit,result⟩ := FrontFifth.History.ShortTail.low_prepared t prior leading bits (by omega) low short
  have reads (future : Int → Bool) (offset : Nat) := prepared_exact high late fit locate future offset
  rw [result] at reads
  exact encode_of_reads program.catalog late _ _ reads

theorem six_prepare (program : BlockProgram high t) (late : 60 ≤ t) (bits : List Bool)
    (short : bits.length ≤ 6) :
    FrontFifth.History.InteriorMixed.prepare (program.ordinal late) (bitBlocks bits) =
      (phasePrepared program.catalog.index (profile bits short)).map Sum.inr := by
  have answers : Vector.ofFn (FrontFifth.History.InteriorMixed.sample (program.ordinal late) (bitBlocks bits)) =
      (phaseResponses program.catalog.index (profile bits short)).map Sum.inr := by
    apply Vector.ext
    intro i within
    simp only [Vector.getElem_ofFn,Vector.getElem_map,phaseResponses]
    exact six_sample program late bits short ⟨i,within⟩
  rw [FrontFifth.History.InteriorMixed.prepare,answers,
    FrontFifth.History.InteriorMixed.prepareResponses_map Sum.inr (fun _ _ => Sum.inr.inj)]
  rfl


theorem six_mixed_profile (program : BlockProgram high t) (late : 60 ≤ t)
    (leading : Nat) (tail : List FrontStream.Block) (short : FrontStream.span tail ≤ 6)
    (code : CompactCode high t) :
    let shape := profile (FrontFifth.History.Segment.blockBits tail) (by rwa [FrontFifth.History.Segment.blockBits_length])
    (FrontFifth.History.SegmentForm.mixed leading tail).runWith (program.ordinal late).machine code =
      (FrontFifth.History.SegmentForm.mixed leading (bitBlocks shape.bits)).runWith (program.ordinal late).machine code := by
  apply FrontFifth.History.ShortTail.mixed_profile (program.ordinal late).machine _ leading tail short code
  intro source dark a b sa sb same
  obtain ⟨state,la,lb,fa,fb,raw⟩ := FrontFifth.History.ShortTail.prepared_pair t (by omega) source dark a b sa sb same
  apply (program.catalog.encode_eq_iff late _ _).mpr
  intro future offset
  rw [← prepared_exact high late fa la,← prepared_exact high late fb lb,raw]

end CVLab.FrontSixth.History
