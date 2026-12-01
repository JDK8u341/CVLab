import CVLab.PhysicalSeamRank
import CVLab.ExteriorCutPanels

namespace CVLab.CausalColumnSeam.ExteriorCut.PhysicalRank

abbrev Panels (high : Bool) (cut count : Nat) := Fin count → History high cut

def panelLine (cut count : Nat) : Int → Bool :=
  packPanels (2*cut+1) 1 (fun _ : Fin count => finiteLine cut) false

def panelRows (histories : Panels high cut count) : Int → Row 1 :=
  packPanels (2*cut+1) 1 (fun j => (histories j).rows) 0

def panelPasses (left : Fin count → Fin (cut+1)) (histories : Panels high cut count) : Prop :=
  ∀ panel : Fin count, ∀ i : Fin cut, (left panel).val ≤ i.val →
    physical (livePoint cut i) high 1 (panelOrigin (2*cut+1) 1 panel.val) (panelLine cut count) (panelRows histories)

def panelFollows (right : Fin count × Probe cut) (histories : Panels high cut count) : Prop :=
  physical right.2.val high 1 (panelOrigin (2*cut+1) 1 right.1.val) (panelLine cut count) (panelRows histories)

def ranks (histories : Panels high cut count) : Fin count → Fin (cut+1) :=
  fun j => (histories j).rank

theorem panelPasses_rank (left : Fin count → Fin (cut+1)) (histories : Panels high cut count) :
    panelPasses left histories ↔ ∀ panel, (ranks histories panel).val ≤ (left panel).val := by
  unfold panelPasses
  apply forall_congr'
  intro panel
  refine Iff.trans ?_ (passes_rank (left panel) (histories panel))
  unfold passes panelLine panelRows
  apply forall_congr'
  intro i
  apply forall_congr'
  intro _
  exact physical_packPanels (livePoint cut i) high 1 1 (Nat.le_refl _)
    (fun _ => finiteLine cut) (fun j => (histories j).rows) panel

theorem panelFollows_rank (right : Fin count × Probe cut) (histories : Panels high cut count) :
    panelFollows right histories ↔
      if right.2.val.live then (ranks histories right.1).val ≤ right.2.val.lo
      else right.2.val.lo < (ranks histories right.1).val := by
  unfold panelFollows panelLine panelRows
  refine Iff.trans (physical_packPanels right.2.val high 1 1 (Nat.le_refl _)
    (fun _ => finiteLine cut) (fun j => (histories j).rows) right.1) ?_
  exact follows_rank right.2 (histories right.1)

private theorem panel_dead (panel : Fin count) (left : Nat) (fits : left < cut)
    (histories : Panels high cut count) :
    panelFollows (panel,deadProbe cut left fits) histories ↔ left < (ranks histories panel).val := by
  rw [panelFollows_rank]
  change (ranks histories panel).val > cut-(cut-left) ↔ _
  omega

theorem panelRanks_exact (high : Bool) (cut count : Nat) :
    ExactCutCode (panelPasses (high := high) (cut := cut) (count := count)) panelFollows ranks := by
  intro left right
  constructor
  · rintro ⟨a,b,acceptL,acceptR,same⟩
    refine ⟨a,acceptL,(panelFollows_rank right a).mpr ?_⟩
    rw [same]
    exact (panelFollows_rank right b).mp acceptR
  · rintro ⟨history,acceptL,acceptR⟩
    exact ⟨history,history,acceptL,acceptR,rfl⟩

private theorem words_length (base count : Nat) :
    (ConditionalRanks.words base count).length = base^count := by
  induction count with
  | zero => rfl
  | succ count earlier =>
    simp [ConditionalRanks.words,List.length_flatMap,List.map_const',earlier,Nat.pow_succ,Nat.mul_comm]

private theorem words_nodup (base count : Nat) : (ConditionalRanks.words base count).Nodup := by
  induction count with
  | zero => simp [ConditionalRanks.words]
  | succ count earlier =>
    rw [ConditionalRanks.words]
    apply List.pairwise_flatMap.mpr
    constructor
    · intro tag _
      apply List.pairwise_map.mpr
      exact earlier.imp (fun distinct eq => distinct (funext fun j => congrFun eq j.succ))
    · apply (finRange_distinct base).imp
      intro a b different x mx y my equal
      obtain ⟨one,_,rfl⟩ := List.mem_map.mp mx
      obtain ⟨two,_,rfl⟩ := List.mem_map.mp my
      exact different (congrFun equal 0)

private def samplePanels (high : Bool) (tags : Fin count → Fin (cut+1)) : Panels high cut count :=
  fun panel => sample high (tags panel)

private theorem samplePanels_rank (high : Bool) (tags : Fin count → Fin (cut+1)) : ranks (samplePanels high tags) = tags :=
  funext fun j => sample_rank high (tags j)

private theorem panel_conflict (high : Bool) (a b : Fin count → Fin (cut+1)) (panel : Fin count)
    (before : (a panel).val < (b panel).val) :
    CutConflict panelPasses panelFollows (samplePanels high a) (samplePanels high b) := by
  let threshold := (b panel).val-1
  have fits : threshold < cut := by dsimp [threshold]; have upper := (b panel).isLt; omega
  refine ⟨a,(panel,deadProbe cut threshold fits),?_,?_,?_⟩
  · rw [panelPasses_rank,samplePanels_rank]
    exact fun _ => Nat.le_refl _
  · rw [panel_dead panel threshold fits,samplePanels_rank]
    dsimp [threshold]
    omega
  · rintro ⟨history,acceptL,acceptR⟩
    have left := (panelPasses_rank a history).mp acceptL panel
    have right := (panel_dead panel threshold fits history).mp acceptR
    dsimp [threshold] at right
    omega

/-- Parallel cuts in disjoint panels in one physical plane can vary
    independently. Their exact join interface has product size. -/
theorem panel_code_lower (high : Bool) (cut count classes : Nat)
    (encode : Panels high cut count → Fin classes) (exact : ExactCutCode panelPasses panelFollows encode) :
    (cut+1)^count ≤ classes := by
  let images := (ConditionalRanks.words (cut+1) count).map (encode ∘ samplePanels high)
  have unique : images.Nodup := by
    apply List.pairwise_map.mpr
    apply (words_nodup (cut+1) count).imp
    intro a b different equal
    obtain ⟨j,distinct⟩ := Classical.not_forall.mp (fun h => different (funext h))
    have digits : (a j).val ≠ (b j).val := fun h => distinct (Fin.ext h)
    have split := (exactCutCode_iff_conflicts panelPasses panelFollows encode).mp exact
    by_cases sooner : (a j).val < (b j).val
    · exact split _ _ (panel_conflict high a b j sooner) equal
    · exact split _ _ (panel_conflict high b a j (by omega)) equal.symm
  have bound := nodup_length_of_subset images (List.finRange classes) unique (fun s _ => mem_finRange s)
  simpa only [images,List.length_map,List.length_finRange,words_length] using bound

/-- Encode a vector one digit at a time in its natural base. The
    construction visits the digits of the given history only. -/
def encodeDigits (base : Nat) : (count : Nat) → (Fin count → Fin base) → Fin (base^count)
  | 0, _ => ⟨0,by simp⟩
  | count+1, word =>
    let tail := encodeDigits base count (fun j => word j.succ)
    ⟨(word 0).val+base*tail.val,by
      have small := (word 0).isLt
      have bigger : (word 0).val+base*tail.val < base*(tail.val+1) := by rw [Nat.mul_add,Nat.mul_one]; omega
      have limit := Nat.mul_le_mul_left base (Nat.succ_le_of_lt tail.isLt)
      exact Nat.lt_of_lt_of_le bigger (by simpa only [Nat.pow_succ,Nat.mul_comm] using limit)⟩

theorem encodeDigits_injective (base count : Nat) (a b : Fin count → Fin base)
    (equal : encodeDigits base count a = encodeDigits base count b) : a = b := by
  induction count with
  | zero =>
    funext j
    exact Fin.elim0 j
  | succ count prior =>
    let p := encodeDigits base count (fun j => a j.succ)
    let q := encodeDigits base count (fun j => b j.succ)
    have values := congrArg (fun k : Fin (base^(count+1)) => k.val) equal
    have shown : (a 0).val+base*p.val = (b 0).val+base*q.val := by simpa only [encodeDigits,p,q] using values
    have positive : 0 < base := by have aFits := (a 0).isLt; omega
    have head : a 0 = b 0 := by
      apply Fin.ext
      have same := congrArg (fun j : Nat => j % base) shown
      simpa only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (a 0).isLt,Nat.mod_eq_of_lt (b 0).isLt] using same
    have tail : (fun j : Fin count => a j.succ) = (fun j : Fin count => b j.succ) := by
      apply prior
      apply Fin.ext
      have same := congrArg (fun j : Nat => j / base) shown
      simpa only [Nat.add_mul_div_left _ _ positive,Nat.div_eq_of_lt (a 0).isLt,
        Nat.div_eq_of_lt (b 0).isLt,Nat.zero_add] using same
    funext j
    exact Fin.cases head (congrFun tail) j

theorem panel_code_size (high : Bool) (cut count classes : Nat) :
    (∃ encode : Panels high cut count → Fin classes, ExactCutCode panelPasses panelFollows encode) ↔
      (cut+1)^count ≤ classes := by
  constructor
  · rintro ⟨encode,exact⟩
    exact panel_code_lower high cut count classes encode exact
  · intro room
    let encode (histories : Panels high cut count) : Fin classes :=
      (encodeDigits (cut+1) count (ranks histories)).castLE room
    refine ⟨encode,?_⟩
    intro left right
    constructor
    · rintro ⟨a,b,validL,validR,equal⟩
      have value := congrArg (fun k : Fin classes => k.val) equal
      have equalWords := encodeDigits_injective (cut+1) count (ranks a) (ranks b) (Fin.ext value)
      exact (panelRanks_exact high cut count left right).mp ⟨a,b,validL,validR,equalWords⟩
    · rintro ⟨history,validL,validR⟩
      exact ⟨history,history,validL,validR,rfl⟩

end CVLab.CausalColumnSeam.ExteriorCut.PhysicalRank
