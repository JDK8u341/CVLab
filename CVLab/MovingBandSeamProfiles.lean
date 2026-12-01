import CVLab.MovingBandSeamChain

namespace CVLab.CausalColumnSeam.ExteriorCut.MovingBand

def SameIncoming (rule : Rule) (cut : Int) (a b : MovingBand width) : Prop :=
  ∀ lower, checkPair rule cut lower a = checkPair rule cut lower b

def SameOutgoing (rule : Rule) (cut : Int) (a b : MovingBand width) : Prop :=
  ∀ upper, checkPair rule cut a upper = checkPair rule cut b upper

theorem stitch_read (cut : Int) (a b : MovingBand width) (y : Int) (x : Nat) :
    (stitch cut a b).read x y = if y ≤ cut then a.read x y else b.read x y := by
  by_cases inside : x < width+1 <;> by_cases below : y ≤ cut <;> simp [read,stitch,inside,below]

def contribution (band : MovingBand width) (y : Int) (x : Nat) : Nat :=
  tripleCount (band.read x y) (band.read (x+1) y) (band.read (x+2) y)

theorem advance_at_cut (rule : Rule) (cut : Int) (a b : MovingBand width)
    (qa : a.QuietRow cut) (x : Fin (width+1)) :
    (stitch cut a b).advance rule cut x =
      rule false (a.contribution (cut-1) x.val + b.contribution (cut+1) x.val) := by
  change rule ((stitch cut a b).read (x.val+1) cut)
    (verticalCount ((stitch cut a b).read x.val) cut +
      sideCount ((stitch cut a b).read (x.val+1)) cut +
      verticalCount ((stitch cut a b).read (x.val+2)) cut) = _
  simp only [verticalCount,sideCount,stitch_read,if_pos (show cut-1 ≤ cut by omega),
    if_pos (Int.le_refl cut),if_neg (show ¬ cut+1 ≤ cut by omega),qa x.val,qa (x.val+1),qa (x.val+2),contribution,tripleCount,bit,
    Bool.false_eq_true,if_false,Nat.add_zero]
  ac_rfl

private theorem advance_stitch_if_quiet (rule : Rule) (cut : Int) (a b : MovingBand width)
    (qa : a.QuietRow cut) (qb : b.QuietRow cut)
    (qa' : (a.advance rule).QuietRow cut)
    (joint : ∀ x : Fin (width+1), (stitch cut a b).advance rule cut x = false) :
    (stitch cut a b).advance rule = stitch cut (a.advance rule) (b.advance rule) := by
  funext y x
  by_cases marked : y = cut
  · subst y
    have off := qa' x.val
    rw [read,dif_pos x.isLt] at off
    simp [joint,stitch,off]
  · have readSame :
        ((stitch cut a b).advance rule).read x.val y =
          (stitch cut (a.advance rule) (b.advance rule)).read x.val y := by
      rw [stitch_read]
      split
      · rename_i below
        apply advance_read_congr
        intro row lo hi col
        rw [stitch_read,if_pos (by omega)]
      · rename_i above
        apply advance_read_congr
        intro row lo hi col
        rw [stitch_read]
        split
        · have same : row = cut := by omega
          subst row
          rw [qa col,qb col]
        · rfl
    simpa [read,x.isLt] using readSame

theorem checkPair_iff_contributions (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (a b : MovingBand width) (cut : Int) :
    checkPair rule cut a b = true ↔
      a.checkSeparator rule cut = true ∧ b.checkSeparator rule cut = true ∧
        ∀ t, t < separatorHorizon width → ∀ x : Fin (width+1),
          rule false ((a.run rule t).contribution (cut-1) x.val +
            (b.run rule t).contribution (cut+1) x.val) = false := by
  constructor
  · intro pair
    have tests := pair
    simp only [checkPair,Bool.and_eq_true] at tests
    refine ⟨tests.1.1,tests.1.2,?_⟩
    let quietA := (checkSeparator_exact rule supported a cut).mp tests.1.1
    let quietJoin := (checkSeparator_exact rule supported _ cut).mp tests.2
    intro t _ x
    rw [← advance_at_cut rule cut _ _ (quietA t) x,← stitch_run rule supported cut a b pair t]
    have off := quietJoin (t+1) x.val
    simpa [run,read,x.isLt] using off
  · rintro ⟨aCheck,bCheck,profiles⟩
    have qa := (checkSeparator_exact rule supported a cut).mp aCheck
    have qb := (checkSeparator_exact rule supported b cut).mp bCheck
    have stitched (t : Nat) (fits : t ≤ separatorHorizon width) :
        (stitch cut a b).run rule t = stitch cut (a.run rule t) (b.run rule t) := by
      induction t with
      | zero => rfl
      | succ t prior =>
        rw [run,prior (by omega)]
        exact advance_stitch_if_quiet rule cut _ _ (qa t) (qb t) (qa (t+1)) (fun x => by
          rw [advance_at_cut rule cut _ _ (qa t),profiles t (by omega) x])
    have joint : (stitch cut a b).checkSeparator rule cut = true := by
      apply (checkSeparator_exact rule supported _ cut).mpr
      apply (quiet_forever_iff_prefix rule supported _ cut).mpr
      intro t fits x
      rw [stitched t fits,stitch_read,if_pos (Int.le_refl cut)]
      exact qa t x
    simp [checkPair,aCheck,bCheck,joint]

/-- A donor's boundary data is computed without a prospective neighbor.
    The same trace supplies the quiet-row certificate and both directions. -/
structure SeamProfile (width : Nat) where
  quiet : Bool
  below : Vector (Vector Nat (width+1)) (separatorHorizon width)
  above : Vector (Vector Nat (width+1)) (separatorHorizon width)

def tripleAt (row : Vector Bool (width+1)) (x : Nat) : Nat :=
  tripleCount (row[x]?.getD false) (row[x+1]?.getD false) (row[x+2]?.getD false)

def profileTrace (rule : Rule) (band : MovingBand width) (cut : Int) :
    Vector (Raster width 3) (separatorHorizon width+1) :=
  let h := separatorHorizon width
  trace rule 3 h (sample band (3+2*h) (cut-1-(h : Int)))

private def profileSide (history : Vector (Raster width 3) (separatorHorizon width+1)) (row : Fin 3) :
    Vector (Vector Nat (width+1)) (separatorHorizon width) :=
  .ofFn fun t =>
    let data := layer history ⟨t.val,by have := t.isLt; omega⟩
    .ofFn fun x => tripleAt data[row.val] x.val

def profileTraceQuiet (history : Vector (Raster width 3) (separatorHorizon width+1)) : Bool :=
  (List.finRange (separatorHorizon width+1)).all fun t =>
    (List.finRange (width+1)).all fun x => !(layer history t)[1][x.val]

def makeSeamProfile (rule : Rule) (band : MovingBand width) (cut : Int) : SeamProfile width :=
  let history := profileTrace rule band cut
  ⟨profileTraceQuiet history,profileSide history 0,profileSide history 2⟩

theorem profileLayer (rule : Rule) (band : MovingBand width) (cut : Int)
    (time : Fin (separatorHorizon width+1)) :
    layer (profileTrace rule band cut) time = sample (band.run rule time.val) 3 (cut-1) := by
  unfold profileTrace
  dsimp only
  rw [layer_trace_sample,Int.sub_add_cancel]

theorem sample_bit (band : MovingBand width) (origin : Int) (y : Fin 3) (x : Nat) :
    ((sample band 3 origin)[y.val][x]?).getD false = band.read x (origin+(y.val : Int)) := by
  by_cases fits : x < width+1
  · simp [sample,read,fits]
  · have beyond : width+1 ≤ x := by omega
    simp [read,fits,Vector.getElem?_eq_none beyond]

private theorem profileSide_exact (rule : Rule) (band : MovingBand width) (cut : Int)
    (t : Fin (separatorHorizon width)) (col : Fin (width+1)) (y : Fin 3) :
    (profileSide (profileTrace rule band cut) y)[t.val][col.val] =
      (band.run rule t.val).contribution (cut-1+(y.val : Int)) col.val := by
  simp only [profileSide,Vector.getElem_ofFn,profileLayer,tripleAt,sample_bit,contribution]

theorem profile_quiet (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (band : MovingBand width) (cut : Int) :
    (makeSeamProfile rule band cut).quiet = band.checkSeparator rule cut := by
  apply Bool.eq_iff_iff.mpr
  rw [checkSeparator_exact rule supported,quiet_forever_iff_prefix rule supported]
  simp only [makeSeamProfile,profileTraceQuiet,List.all_eq_true,mem_finRange,true_implies,Bool.not_eq_true']
  have reads (t : Fin (separatorHorizon width+1)) (x : Fin (width+1)) :
      (layer (profileTrace rule band cut) t)[1][x.val] = (band.run rule t.val).read x.val cut := by
    rw [profileLayer]
    simp [sample,read,x.isLt]
  constructor
  · intro good t within x
    by_cases fits : x < width+1
    · let t' : Fin (separatorHorizon width+1) := ⟨t,by omega⟩
      let x' : Fin (width+1) := ⟨x,fits⟩
      exact (reads t' x').symm.trans (good t' x')
    · exact dif_neg fits
  · intro good t x
    rw [reads]
    exact good t.val (by have := t.isLt; omega) x.val

def SeamProfile.compatible (rule : Rule) (below above : SeamProfile width) : Bool :=
  below.quiet && above.quiet && (List.finRange (separatorHorizon width)).all fun t =>
    (List.finRange (width+1)).all fun x =>
      !(rule false (below.below[t.val][x.val] + above.above[t.val][x.val]))

/-- Compatibility works on precomputed directional profiles. It performs no
    stitched replay and never evaluates either donor again. -/
theorem compatible_profiles (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (a b : MovingBand width) (cut : Int) :
    (makeSeamProfile rule a cut).compatible rule (makeSeamProfile rule b cut) =
      checkPair rule cut a b := by
  apply Bool.eq_iff_iff.mpr
  rw [checkPair_iff_contributions rule supported]
  simp only [SeamProfile.compatible,Bool.and_eq_true,profile_quiet rule supported,
    List.all_eq_true,mem_finRange,true_implies,Bool.not_eq_true']
  have below (t : Fin (separatorHorizon width)) (x : Fin (width+1)) :
      (makeSeamProfile rule a cut).below[t.val][x.val] =
        (a.run rule t.val).contribution (cut-1) x.val := by
    simpa [makeSeamProfile] using profileSide_exact rule a cut t x 0
  have above (t : Fin (separatorHorizon width)) (x : Fin (width+1)) :
      (makeSeamProfile rule b cut).above[t.val][x.val] =
        (b.run rule t.val).contribution (cut+1) x.val := by
    have row : cut-1+((2 : Fin 3).val : Int) = cut+1 := by simp; omega
    simpa only [makeSeamProfile,row] using profileSide_exact rule b cut t x 2
  simp only [below,above]
  constructor
  · rintro ⟨⟨goodA,goodB⟩,test⟩
    exact ⟨goodA,goodB,fun t fits x => test ⟨t,fits⟩ x⟩
  · rintro ⟨goodA,goodB,test⟩
    exact ⟨⟨goodA,goodB⟩,fun t x => test t.val t.isLt x⟩

theorem contribution_le (band : MovingBand width) (y : Int) (x : Nat) :
    band.contribution y x ≤ 3 := by
  unfold contribution
  generalize band.read x y = a
  generalize band.read (x+1) y = b
  generalize band.read (x+2) y = c
  revert a b c
  decide

theorem profile_counts (rule : Rule) (band : MovingBand width) (cut : Int)
    (t : Fin (separatorHorizon width)) (x : Fin (width+1)) :
    (makeSeamProfile rule band cut).below[t.val][x.val] ≤ 3 ∧
      (makeSeamProfile rule band cut).above[t.val][x.val] ≤ 3 := by
  simp only [makeSeamProfile,profileSide_exact]
  exact ⟨contribution_le ..,contribution_le ..⟩

/-- A cache is attached to the donor, boundary coordinate and rule it describes. -/
structure PreparedSeam (rule : Rule) (band : MovingBand width) (cut : Int) where
  data : SeamProfile width
  exactData : data = makeSeamProfile rule band cut

def prepareSeam (rule : Rule) (band : MovingBand width) (cut : Int) : PreparedSeam rule band cut :=
  ⟨makeSeamProfile rule band cut,rfl⟩

theorem PreparedSeam.compatible_exact (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (a b : MovingBand width) (cut : Int) (left : PreparedSeam rule a cut) (right : PreparedSeam rule b cut) :
    left.data.compatible rule right.data = checkPair rule cut a b := by
  rw [left.exactData,right.exactData,compatible_profiles rule supported]

namespace SeamChain

def Checked.joinPrepared? (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (left : Checked rule width) (cut : Int) (right : Checked rule width)
    (a : PreparedSeam rule left.val.lastDonor cut) (b : PreparedSeam rule right.val.first cut) :
    Option (Checked rule width) :=
  if passed : joinOrder left.val cut right.val && a.data.compatible rule b.data then
    some (left.joinWith rule cut right (by
      rw [verifyJoin,← PreparedSeam.compatible_exact rule supported _ _ cut a b]
      exact passed))
  else none

theorem Checked.joinPrepared_exact (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (left : Checked rule width) (cut : Int) (right : Checked rule width)
    (a : PreparedSeam rule left.val.lastDonor cut) (b : PreparedSeam rule right.val.first cut) :
    left.joinPrepared? rule supported cut right a b = left.join? rule cut right := by
  have same : (joinOrder left.val cut right.val && a.data.compatible rule b.data) =
      verifyJoin rule left.val cut right.val := by
    rw [verifyJoin,PreparedSeam.compatible_exact rule supported _ _ cut a b]
  unfold Checked.joinPrepared? Checked.join?
  split <;> split <;> first | rfl | simp_all

end SeamChain
end CVLab.CausalColumnSeam.ExteriorCut.MovingBand
