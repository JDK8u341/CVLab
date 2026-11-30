import CVLab.QuietVerticalComposition

namespace CVLab

def quietVerticalSignature {width : Nat} (parent : QuietVerticalParent width) (x : Int) : Nat :=
  bit (quietVerticalRead parent (x-1)) + bit (quietVerticalRead parent x) + bit (quietVerticalRead parent (x+1))

theorem quietVerticalCount_signatures {width : Nat} (lower upper : QuietVerticalParent width) (x : Int) :
    quietVerticalCount lower upper x = quietVerticalSignature lower x + quietVerticalSignature upper x := by
  unfold quietVerticalCount quietVerticalSignature
  dsimp only
  omega

private theorem quietVerticalSignature_le_two {width : Nat} (parent : QuietVerticalParent width)
    (quiet : quietVerticalQuiet parent = true) (x : Int) : quietVerticalSignature parent x ≤ 2 := by
  have clear := (quietVerticalQuiet_iff parent).mp quiet x
  unfold quietVerticalSignature
  cases a : quietVerticalRead parent (x-1) <;> cases b : quietVerticalRead parent x <;>
    cases c : quietVerticalRead parent (x+1) <;> simp [a,b,c,rowLiveTriple,bit] at clear ⊢

private def verticalSignatureProbe {width : Nat} (site : Fin width) (two : Bool) : QuietVerticalParent width :=
  quietVerticalClip width (fun y => decide (y = (site.val : Int) ∨ (two = true ∧ y = (site.val : Int)+1)))

private theorem verticalSignatureProbe_quiet {width : Nat} (site : Fin width) (two : Bool) :
    quietVerticalQuiet (verticalSignatureProbe site two) = true := by
  unfold verticalSignatureProbe
  apply quietVerticalQuiet_clip
  intro y
  apply Bool.eq_false_iff.mpr
  intro whole
  have asLeft := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp whole).1).1
  have asRight := (Bool.and_eq_true_iff.mp whole).2
  simp only [decide_eq_true_eq] at asLeft asRight
  omega

private theorem verticalSignatureProbe_read {width : Nat} (site : Fin width) (two : Bool) :
    quietVerticalSignature (verticalSignatureProbe site two) site.val = 1+bit two := by
  have bound := site.isLt
  unfold quietVerticalSignature verticalSignatureProbe
  rw [quietVerticalRead_clip width _ ((site.val : Int)-1) (by omega),
    quietVerticalRead_clip width _ (site.val : Int) (by omega),
    quietVerticalRead_clip width _ ((site.val : Int)+1) (by omega)]
  cases two <;> simp [bit,show (site.val : Int)-1 ≠ (site.val : Int) by omega,
    show (site.val : Int)-1 ≠ (site.val : Int)+1 by omega,
    show (site.val : Int)+1 ≠ (site.val : Int) by omega]

private theorem quietVerticalOutput_bit {width : Nat} (a b : QuietVerticalParent width) (site : Fin width) :
    (quietVerticalOutput a b).val.testBit site.val = (quietVerticalCount a b site.val == 3) := by
  change rowObservation width (tabulate (fun j : Fin width => quietVerticalCount a b j.val == 3)) site = _
  rw [tabulate_observation]

set_option maxHeartbeats 4000000 in
/-- The ternary signature is the exact observation class of a quiet parent
    against all possible quiet neighboring parents. -/
theorem quietVerticalSignature_exact {width : Nat} (a b : QuietVerticalParent width)
    (aQuiet : quietVerticalQuiet a = true) (bQuiet : quietVerticalQuiet b = true) :
    (∀ neighbor, quietVerticalQuiet neighbor = true → quietVerticalOutput a neighbor = quietVerticalOutput b neighbor) ↔
      ∀ site : Fin width, quietVerticalSignature a site.val = quietVerticalSignature b site.val := by
  constructor
  · intro reads site
    have observed (two : Bool) :
        (quietVerticalSignature a site.val + (1+bit two) == 3) =
          (quietVerticalSignature b site.val + (1+bit two) == 3) := by
      have same := reads (verticalSignatureProbe site two) (verticalSignatureProbe_quiet site two)
      have atSite := congrArg (fun label : QuietVerticalLabel width => label.val.testBit site.val) same
      dsimp only at atSite
      rwa [quietVerticalOutput_bit,quietVerticalOutput_bit,quietVerticalCount_signatures,
        quietVerticalCount_signatures,verticalSignatureProbe_read] at atSite
    have one := Bool.eq_iff_iff.mp (observed false)
    have two := Bool.eq_iff_iff.mp (observed true)
    simp [bit,beq_iff_eq] at one two
    have aa := quietVerticalSignature_le_two a aQuiet site.val
    have bb := quietVerticalSignature_le_two b bQuiet site.val
    omega
  · intro same neighbor _
    apply Fin.ext
    change tabulate (fun j : Fin width => quietVerticalCount a neighbor j.val == 3) =
      tabulate (fun j : Fin width => quietVerticalCount b neighbor j.val == 3)
    apply congrArg tabulate
    funext j
    simp only [quietVerticalCount_signatures,same j]

theorem quietVerticalEdge_signature_congr {width : Nat} (label : QuietVerticalLabel width)
    (a b c d : QuietVerticalParent width)
    (aQuiet : quietVerticalQuiet a = true) (bQuiet : quietVerticalQuiet b = true)
    (cQuiet : quietVerticalQuiet c = true) (dQuiet : quietVerticalQuiet d = true)
    (lo : ∀ x : Fin width, quietVerticalSignature a x.val = quietVerticalSignature c x.val)
    (hi : ∀ x : Fin width, quietVerticalSignature b x.val = quietVerticalSignature d x.val) :
    quietVerticalEdge label a b = quietVerticalEdge label c d := by
  unfold quietVerticalEdge
  simp only [aQuiet,bQuiet,cQuiet,dQuiet,Bool.true_and,quietVerticalCount_signatures]
  apply congrArg (List.all (List.finRange width))
  funext x
  rw [lo x,hi x]

/-- Any two rows with the same signature differ by a 3-periodic sequence
    on their observed interval and its two guards. -/
theorem quietVerticalSignature_diff_period_three {width : Nat} (a b : QuietVerticalParent width)
    (same : ∀ x : Fin width, quietVerticalSignature a x.val = quietVerticalSignature b x.val)
    (i : Nat) (inside : i+1 < width) :
    (bit (quietVerticalRead a ((i : Int)-1)) : Int) - (bit (quietVerticalRead b ((i : Int)-1)) : Int) =
      (bit (quietVerticalRead a ((i : Int)+2)) : Int) - (bit (quietVerticalRead b ((i : Int)+2)) : Int) := by
  have left := same ⟨i,by omega⟩
  have right := same ⟨i+1,inside⟩
  simp only [quietVerticalSignature,Int.natCast_succ,Int.add_sub_cancel] at left right
  rw [show (i : Int)+1+1 = (i : Int)+2 by omega] at right
  omega

def quietVerticalSignatures (width : Nat) : List (List Nat) :=
  (((List.finRange (2^(width+2))).filter quietVerticalQuiet).map fun parent =>
    (List.finRange width).map fun j => quietVerticalSignature parent j.val).eraseDups

theorem quietVerticalSignatures_five : (quietVerticalSignatures 5).length = 67 := by
  decide +kernel

end CVLab
