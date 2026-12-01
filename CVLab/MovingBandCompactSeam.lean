import CVLab.MovingBandBirthWindow

namespace CVLab.CausalColumnSeam.ExteriorCut.MovingBand

/-- A permanent quiet row destroys all three contributions after the
    westernmost participating column has developed a radius-one dark region. -/
theorem contribution_zero_after (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (band : MovingBand width) (row : Int) (quiet : band.PermanentlyQuiet rule row)
    (x time : Nat) (after : 2*(width-x)+1 ≤ time) (y : Int)
    (lower : row-1 ≤ y) (upper : y ≤ row+1) :
    (band.run rule time).contribution y x = 0 := by
  have zero (col : Nat) (east : x ≤ col) : (band.run rule time).read col y = false := by
    apply quiet_rows_of_prefix rule supported band time row (fun t _ => quiet t)
      time (Nat.le_refl _) col 1
    · omega
    · exact lower
    · exact upper
  simp only [contribution,zero x (by omega),zero (x+1) (by omega),zero (x+2) (by omega)]
  rfl

def directionalLength (width : Nat) (distance : Nat) : Nat :=
  min (separatorHorizon width) (2*distance+1)

def directionalEntries (width : Nat) : Nat :=
  ((List.range (width+1)).map (directionalLength width)).sum

private theorem sum_append_nat (a b : List Nat) : (a++b).sum = a.sum+b.sum := by
  induction a with
  | nil => simp
  | cons a as prior => simp [prior,Nat.add_assoc]

private theorem sum_odds (n : Nat) :
    ((List.range n).map (fun d => 2*d+1)).sum = n*n := by
  induction n with
  | zero => rfl
  | succ n prior =>
    rw [List.range_succ,List.map_append,sum_append_nat,prior]
    simp [Nat.succ_mul,Nat.mul_succ,Nat.two_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem directionalEntries_exact (width : Nat) (positive : 0 < width) :
    directionalEntries width = (width+1)*(width+1)-2 := by
  unfold directionalEntries
  rw [List.range_succ,List.map_append,sum_append_nat]
  have before : ((List.range width).map (directionalLength width)) =
      ((List.range width).map (fun d => 2*d+1)) := by
    apply List.map_congr_left
    intro d found
    have lt := List.mem_range.mp found
    exact Nat.min_eq_right (by unfold separatorHorizon; omega)
  have last : directionalLength width width = 2*width-1 := by
    unfold directionalLength separatorHorizon
    exact Nat.min_eq_left (by omega)
  rw [before,sum_odds]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,last]
  rw [Nat.add_mul,Nat.mul_add]
  omega

/-- Each byte stores the low-side count modulo four and the high-side
    count in the next two bits. Columns are stored east to west. -/
structure CompactSeamProfile (width : Nat) where
  quiet : Bool
  columns : Vector ByteArray (width+1)

private def fromEast (distance : Fin (width+1)) : Fin (width+1) :=
  ⟨width-distance.val,by omega⟩

private def packCounts (below above : Nat) : UInt8 := UInt8.ofNat (below+4*above)

private def unpackCounts (entry : UInt8) : Nat × Nat :=
  (entry.toNat%4,entry.toNat/4)

private theorem unpack_pack (a b : Nat) (low : a ≤ 3) (high : b ≤ 3) :
    unpackCounts (packCounts a b) = (a,b) := by
  unfold unpackCounts packCounts
  rw [UInt8.toNat_ofNat_of_lt' (by change a+4*b < 256; omega)]
  apply Prod.ext <;> dsimp <;> omega

private def compactColumn (history : Vector (Raster width 3) (separatorHorizon width+1))
    (distance : Fin (width+1)) : ByteArray :=
  ⟨Array.ofFn fun t : Fin (directionalLength width distance.val) =>
    let time : Fin (separatorHorizon width+1) := ⟨t.val,
      Nat.lt_of_lt_of_le t.isLt (Nat.le_trans (Nat.min_le_left ..) (Nat.le_succ _))⟩
    let rows := layer history time
    let x := (fromEast distance).val
    packCounts (tripleAt rows[0] x) (tripleAt rows[2] x)⟩

/-- Use the shared three-row trace directly, without computing a rectangular
    array of counts. The checking flag determines whether the truncated data
    may be used in a compatibility decision. -/
def makeCompactSeamProfile (rule : Rule) (band : MovingBand width) (cut : Int) : CompactSeamProfile width :=
  let history := profileTrace rule band cut
  ⟨profileTraceQuiet history,.ofFn (compactColumn history)⟩

theorem compact_quiet (rule : Rule) (band : MovingBand width) (cut : Int) :
    (makeCompactSeamProfile rule band cut).quiet = (makeSeamProfile rule band cut).quiet := rfl

theorem compactColumn_size (rule : Rule) (band : MovingBand width) (cut : Int)
    (d : Fin (width+1)) :
    (makeCompactSeamProfile rule band cut).columns[d.val].size = directionalLength width d.val := by
  simp only [makeCompactSeamProfile,Vector.getElem_ofFn,Vector.get,Vector.toArray_ofFn,Fin.coe_cast,Fin.val_mk,compactColumn,ByteArray.size,Array.getElem_ofFn,Array.size_ofFn]

def CompactSeamProfile.counts (p : CompactSeamProfile width) (t : Nat)
    (d : Fin (width+1)) : Nat × Nat :=
  if within : t < p.columns[d.val].size then unpackCounts (p.columns[d.val].get t within) else (0,0)

private theorem trace_counts (rule : Rule) (band : MovingBand width) (cut : Int)
    (t : Fin (separatorHorizon width+1)) (x : Nat) :
    let rows := layer (profileTrace rule band cut) t
    (tripleAt rows[0] x,tripleAt rows[2] x) =
      ((band.run rule t.val).contribution (cut-1) x,(band.run rule t.val).contribution (cut+1) x) := by
  dsimp only
  rw [profileLayer]
  have lo : ((0 : Fin 3).val : Int) = 0 := rfl
  have hi : ((2 : Fin 3).val : Int) = 2 := rfl
  have side (y : Fin 3) : tripleAt (sample (band.run rule t.val) 3 (cut-1))[y.val] x =
      (band.run rule t.val).contribution (cut-1+(y.val : Int)) x := by
    simp only [tripleAt,sample_bit,contribution]
  apply Prod.ext
  · simpa only [lo,Int.add_zero] using side 0
  · simpa only [hi,show cut-1+2 = cut+1 by omega] using side 2

theorem compact_counts_exact (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (band : MovingBand width) (cut : Int) (quiet : band.checkSeparator rule cut = true)
    (t : Nat) (before : t < separatorHorizon width) (d : Fin (width+1)) :
    (makeCompactSeamProfile rule band cut).counts t d =
      ((band.run rule t).contribution (cut-1) (width-d.val),
       (band.run rule t).contribution (cut+1) (width-d.val)) := by
  unfold CompactSeamProfile.counts
  split
  · rename_i fits
    have packed : (makeCompactSeamProfile rule band cut).columns[d.val].get t fits =
        let data := layer (profileTrace rule band cut) ⟨t,by omega⟩
        packCounts (tripleAt data[0] (width-d.val)) (tripleAt data[2] (width-d.val)) := by
      simp only [makeCompactSeamProfile,Vector.getElem_ofFn,Vector.get,Vector.toArray_ofFn,Fin.coe_cast,Fin.val_mk,compactColumn,ByteArray.get,Array.getElem_ofFn,
        fromEast]
    rw [packed]
    dsimp only
    have vals := trace_counts rule band cut ⟨t,by omega⟩ (width-d.val)
    dsimp only at vals
    have low := congrArg Prod.fst vals
    have high := congrArg Prod.snd vals
    dsimp only at low high
    rw [low,high,unpack_pack _ _ (contribution_le ..) (contribution_le ..)]
  · rename_i none
    rw [compactColumn_size] at none
    have radius : 2*(width-(width-d.val))+1 ≤ t := by
      have h := d.isLt
      unfold directionalLength at none
      omega
    have stable := (checkSeparator_exact rule supported band cut).mp quiet
    rw [contribution_zero_after rule supported band cut stable _ _ radius _ (by omega) (by omega),
      contribution_zero_after rule supported band cut stable _ _ radius _ (by omega) (by omega)]

structure CompatibilityResult where
  accepted : Bool
  checks : Nat

private def checkLimits (predicate : α → CompatibilityResult) :
    List α → Nat → CompatibilityResult
  | [], done => ⟨true,done⟩
  | x::xs, done =>
    let reply := predicate x
    if reply.accepted then checkLimits predicate xs (done+reply.checks)
    else ⟨false,done+reply.checks⟩

private theorem checkLimits_accepted (predicate : α → CompatibilityResult)
    (items : List α) (done : Nat) :
    (checkLimits predicate items done).accepted = items.all (fun x => (predicate x).accepted) := by
  induction items generalizing done with
  | nil => rfl
  | cons x xs prior =>
    cases test : (predicate x).accepted <;> simp [checkLimits,test,prior]

private theorem checkLimits_bound (cost : α → Nat) (predicate : α → CompatibilityResult)
    (items : List α) (done : Nat)
    (bounds : ∀ x, (predicate x).checks ≤ cost x) :
    (checkLimits predicate items done).checks ≤ done + (items.map cost).sum := by
  induction items generalizing done with
  | nil => simp [checkLimits]
  | cons x xs prior =>
    simp only [checkLimits,List.map_cons,List.sum_cons]
    have bound := bounds x
    split
    · have := prior (done+(predicate x).checks)
      omega
    · dsimp only
      omega

private theorem checkLimits_full (cost : α → Nat) (predicate : α → CompatibilityResult)
    (items : List α) (done : Nat)
    (full : ∀ x, (predicate x).accepted = true → (predicate x).checks = cost x)
    (accepted : (checkLimits predicate items done).accepted = true) :
    (checkLimits predicate items done).checks = done + (items.map cost).sum := by
  induction items generalizing done with
  | nil => simp [checkLimits]
  | cons x xs prior =>
    cases test : (predicate x).accepted with
    | false => simp [checkLimits,test] at accepted
    | true =>
      simp only [checkLimits,test,if_true] at accepted ⊢
      rw [prior _ accepted,full x test]
      simp [Nat.add_assoc]

private def testAt (rule : Rule) (below above : CompactSeamProfile width)
    (d : Fin (width+1)) (t : Nat) : Bool :=
  !(rule false ((below.counts t d).1 + (above.counts t d).2))

private def compareColumn (length : Nat → Nat) (rule : Rule) (below above : CompactSeamProfile width)
    (d : Fin (width+1)) : CompatibilityResult :=
  checkLimits (fun t => ⟨testAt rule below above d t,1⟩)
    (List.range (length d.val)) 0

private def compareLengths (length : Nat → Nat) (rule : Rule) (below above : CompactSeamProfile width) :
    CompatibilityResult :=
  if below.quiet && above.quiet then
    checkLimits (compareColumn length rule below above) (List.finRange (width+1)) 0
  else ⟨false,0⟩

/-- A check reads one byte from each cache. Iterate only over stored slots,
    and report the number of checks actually traversed. -/
def CompactSeamProfile.compare (rule : Rule) (below above : CompactSeamProfile width) : CompatibilityResult :=
  compareLengths (directionalLength width) rule below above

/-- Life and HighLife need at least three live neighbors for a birth.
    With certified source caches, skip times where at most one column contributes. -/
def CompactSeamProfile.compareBirth (rule : Rule) (below above : CompactSeamProfile width) :
    CompatibilityResult :=
  compareLengths birthTestLength rule below above

def CompactSeamProfile.compatible (rule : Rule) (below above : CompactSeamProfile width) : Bool :=
  (below.compare rule above).accepted

private theorem sum_constant_one (items : List α) : (items.map (fun _ => (1 : Nat))).sum = items.length := by
  induction items with
  | nil => rfl
  | cons x xs prior => simp [prior,Nat.add_comm]

private theorem column_count (length : Nat → Nat) (rule : Rule) (a b : CompactSeamProfile width)
    (d : Fin (width+1)) : (compareColumn length rule a b d).checks ≤ length d.val := by
  simpa only [compareColumn,sum_constant_one,List.length_range,Nat.zero_add] using
    checkLimits_bound (fun (_ : Nat) => 1) (fun t => ⟨testAt rule a b d t,1⟩)
      (List.range (length d.val)) 0 (fun _ => Nat.le_refl _)

private theorem column_full (length : Nat → Nat) (rule : Rule) (a b : CompactSeamProfile width)
    (d : Fin (width+1)) (good : (compareColumn length rule a b d).accepted = true) :
    (compareColumn length rule a b d).checks = length d.val := by
  simpa only [compareColumn,sum_constant_one,List.length_range,Nat.zero_add] using
    checkLimits_full (fun (_ : Nat) => 1) (fun t => ⟨testAt rule a b d t,1⟩)
      (List.range (length d.val)) 0 (fun _ _ => rfl) good

private theorem sum_finRange (width : Nat) (length : Nat → Nat) :
    ((List.finRange (width+1)).map (length ∘ Fin.val)).sum = ((List.range (width+1)).map length).sum := by
  have values : (List.finRange (width+1)).map Fin.val = List.range (width+1) := by
    apply List.ext_getElem
    · simp
    · intro i a b
      simp only [List.getElem_map,List.getElem_finRange,List.getElem_range,Fin.coe_cast,Fin.val_mk]
  rw [← values,List.map_map]

private theorem compareLengths_bound (length : Nat → Nat) (rule : Rule) (a b : CompactSeamProfile width) :
    (compareLengths length rule a b).checks ≤ ((List.range (width+1)).map length).sum := by
  unfold compareLengths
  split
  · simpa only [sum_finRange,Nat.zero_add] using
      checkLimits_bound (length ∘ Fin.val) (compareColumn length rule a b)
        (List.finRange (width+1)) 0 (column_count length rule a b)
  · exact Nat.zero_le _

private theorem compareLengths_full (length : Nat → Nat) (rule : Rule) (a b : CompactSeamProfile width)
    (accepted : (compareLengths length rule a b).accepted = true) :
    (compareLengths length rule a b).checks = ((List.range (width+1)).map length).sum := by
  unfold compareLengths at accepted ⊢
  by_cases tested : (a.quiet && b.quiet) = true
  · rw [if_pos tested] at accepted ⊢
    simpa only [sum_finRange,Nat.zero_add] using
      checkLimits_full (length ∘ Fin.val) (compareColumn length rule a b)
        (List.finRange (width+1)) 0 (column_full length rule a b) accepted
  · rw [if_neg tested] at accepted
    contradiction

theorem CompactSeamProfile.compare_bound (rule : Rule) (a b : CompactSeamProfile width) :
    (a.compare rule b).checks ≤ directionalEntries width :=
  compareLengths_bound (directionalLength width) rule a b

theorem CompactSeamProfile.compare_full (rule : Rule) (a b : CompactSeamProfile width)
    (accepted : a.compatible rule b = true) : (a.compare rule b).checks = directionalEntries width :=
  compareLengths_full (directionalLength width) rule a b accepted

theorem CompactSeamProfile.compareBirth_bound (rule : Rule) (a b : CompactSeamProfile width) :
    (a.compareBirth rule b).checks ≤ width*width := by
  rw [← birthTestEntries_exact]
  exact compareLengths_bound birthTestLength rule a b

theorem CompactSeamProfile.compareBirth_full (rule : Rule) (a b : CompactSeamProfile width)
    (accepted : (a.compareBirth rule b).accepted = true) : (a.compareBirth rule b).checks = width*width := by
  rw [← birthTestEntries_exact]
  exact compareLengths_full birthTestLength rule a b accepted

private theorem compareLengths_exact (length : Nat → Nat) (rule : Rule)
    (supported : rule = life ∨ rule = highLife) (a b : MovingBand width) (cut : Int)
    (fits : ∀ d : Fin (width+1), length d.val ≤ separatorHorizon width)
    (omitted : a.PermanentlyQuiet rule cut → b.PermanentlyQuiet rule cut →
      ∀ (x : Fin (width+1)) t, t < separatorHorizon width → length (width-x.val) ≤ t →
        rule false ((a.run rule t).contribution (cut-1) x.val +
          (b.run rule t).contribution (cut+1) x.val) = false) :
    (compareLengths length rule (makeCompactSeamProfile rule a cut)
      (makeCompactSeamProfile rule b cut)).accepted = checkPair rule cut a b := by
  let left := makeCompactSeamProfile rule a cut
  let right := makeCompactSeamProfile rule b cut
  have leftQuiet : left.quiet = a.checkSeparator rule cut := (compact_quiet rule a cut).trans (profile_quiet rule supported a cut)
  have rightQuiet : right.quiet = b.checkSeparator rule cut := (compact_quiet rule b cut).trans (profile_quiet rule supported b cut)
  apply Bool.eq_iff_iff.mpr
  rw [checkPair_iff_contributions rule supported]
  change (compareLengths length rule left right).accepted = true ↔ _
  unfold compareLengths
  rw [leftQuiet,rightQuiet]
  by_cases accepted : (a.checkSeparator rule cut && b.checkSeparator rule cut) = true
  · have ⟨okA,okB⟩ := Bool.and_eq_true_iff.mp accepted
    rw [if_pos accepted]
    simp only [checkLimits_accepted,compareColumn,List.all_eq_true,mem_finRange,true_implies,List.mem_range,
      testAt,Bool.not_eq_true']
    constructor
    · intro tests
      refine ⟨okA,okB,?_⟩
      intro t inTime x
      let d : Fin (width+1) := fromEast x
      have address : width-d.val = x.val := by dsimp [d,fromEast]; have := x.isLt; omega
      by_cases retained : t < length d.val
      · have check := tests d t retained
        rw [show left.counts t d = _ from compact_counts_exact rule supported a cut okA t inTime d,
          show right.counts t d = _ from compact_counts_exact rule supported b cut okB t inTime d,address] at check
        exact check
      · exact omitted ((checkSeparator_exact rule supported a cut).mp okA)
          ((checkSeparator_exact rule supported b cut).mp okB) x t inTime (Nat.le_of_not_gt retained)
    · rintro ⟨_,_,tests⟩ d t retained
      have inTime : t < separatorHorizon width := Nat.lt_of_lt_of_le retained (fits d)
      change rule false (((makeCompactSeamProfile rule a cut).counts t d).1 +
        ((makeCompactSeamProfile rule b cut).counts t d).2) = false
      rw [compact_counts_exact rule supported a cut okA t inTime d,
        compact_counts_exact rule supported b cut okB t inTime d]
      exact tests t inTime (fromEast d)
  · rw [if_neg accepted]
    constructor
    · intro bad
      contradiction
    · rintro ⟨a,b,_⟩
      exact False.elim (accepted (Bool.and_eq_true_iff.mpr ⟨a,b⟩))

theorem compact_compatible_exact (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (a b : MovingBand width) (cut : Int) :
    (makeCompactSeamProfile rule a cut).compatible rule (makeCompactSeamProfile rule b cut) =
      checkPair rule cut a b := by
  apply compareLengths_exact (directionalLength width) rule supported a b cut
  · intro d
    exact Nat.min_le_left ..
  · intro qa qb x t early after
    have elapsed : 2*(width-x.val)+1 ≤ t := by unfold directionalLength at after; omega
    rw [contribution_zero_after rule supported a cut qa _ _ elapsed _ (by omega) (by omega),
      contribution_zero_after rule supported b cut qb _ _ elapsed _ (by omega) (by omega)]
    rcases supported with rfl|rfl <;> rfl

theorem compact_birth_exact (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (a b : MovingBand width) (cut : Int) :
    ((makeCompactSeamProfile rule a cut).compareBirth rule
      (makeCompactSeamProfile rule b cut)).accepted = checkPair rule cut a b := by
  apply compareLengths_exact birthTestLength rule supported a b cut
  · intro d
    have within := d.isLt
    unfold birthTestLength separatorHorizon
    omega
  · intro qa qb x t _ after
    exact late_contributions_no_birth rule supported a b cut qa qb t x.val after

def CompactSeamProfile.payloadBytes (p : CompactSeamProfile width) : Nat :=
  ((List.finRange (width+1)).map (fun d => p.columns[d.val].size)).sum

theorem compact_bytes (rule : Rule) (band : MovingBand width) (cut : Int) :
    (makeCompactSeamProfile rule band cut).payloadBytes = directionalEntries width := by
  unfold CompactSeamProfile.payloadBytes
  simp only [compactColumn_size]
  exact sum_finRange width (directionalLength width)

/-- Cache identity includes the original donor, rule and cut. -/
structure PreparedCompactSeam (rule : Rule) (band : MovingBand width) (cut : Int) where
  data : CompactSeamProfile width
  exactData : data = makeCompactSeamProfile rule band cut

def prepareCompactSeam (rule : Rule) (band : MovingBand width) (cut : Int) :
    PreparedCompactSeam rule band cut :=
  ⟨makeCompactSeamProfile rule band cut,rfl⟩

theorem PreparedCompactSeam.compatible_exact (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (a b : MovingBand width) (cut : Int)
    (left : PreparedCompactSeam rule a cut) (right : PreparedCompactSeam rule b cut) :
    left.data.compatible rule right.data = checkPair rule cut a b := by
  rw [left.exactData,right.exactData,compact_compatible_exact rule supported]

theorem PreparedCompactSeam.compareBirth_exact (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (a b : MovingBand width) (cut : Int)
    (left : PreparedCompactSeam rule a cut) (right : PreparedCompactSeam rule b cut) :
    (left.data.compareBirth rule right.data).accepted = checkPair rule cut a b := by
  rw [left.exactData,right.exactData,compact_birth_exact rule supported]

namespace SeamChain

def Checked.joinCompact? (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (left : Checked rule width) (cut : Int) (right : Checked rule width)
    (a : PreparedCompactSeam rule left.val.lastDonor cut)
    (b : PreparedCompactSeam rule right.val.first cut) : Option (Checked rule width) :=
  if passed : joinOrder left.val cut right.val && (a.data.compareBirth rule b.data).accepted then
    some (left.joinWith rule cut right (by
      rw [verifyJoin,← PreparedCompactSeam.compareBirth_exact rule supported _ _ cut a b]
      exact passed))
  else none

theorem Checked.joinCompact_exact (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (left : Checked rule width) (cut : Int) (right : Checked rule width)
    (a : PreparedCompactSeam rule left.val.lastDonor cut)
    (b : PreparedCompactSeam rule right.val.first cut) :
    left.joinCompact? rule supported cut right a b = left.join? rule cut right := by
  have same : (joinOrder left.val cut right.val && (a.data.compareBirth rule b.data).accepted) =
      verifyJoin rule left.val cut right.val := by
    rw [verifyJoin,PreparedCompactSeam.compareBirth_exact rule supported _ _ cut a b]
  unfold Checked.joinCompact? Checked.join?
  split <;> split <;> first | rfl | simp_all

end SeamChain
end CVLab.CausalColumnSeam.ExteriorCut.MovingBand
