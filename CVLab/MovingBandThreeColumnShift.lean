import CVLab.MovingBandThreeColumnCode
import CVLab.MovingBandLateSeams

namespace CVLab.CausalColumnSeam.ExteriorCut.MovingBand
namespace ThreeColumnSeam

private def normalize (cut : Int) (band : MovingBand width) : MovingBand width :=
  band.reindexRows false (-cut)

private theorem normalize_read (band : MovingBand width) (cut : Int) (x : Nat) (y : Int) :
    (normalize cut band).read x y = band.read x (y+cut) := by
  rw [normalize,reindexRows_read,if_neg (by decide)]
  have : y-(-cut) = y+cut := by omega
  rw [this]

private theorem normalize_quiet (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (band : MovingBand width) (cut : Int) :
    (normalize cut band).checkSeparator rule 0 = band.checkSeparator rule cut := by
  apply Bool.eq_iff_iff.mpr
  rw [checkSeparator_exact rule supported,checkSeparator_exact rule supported]
  have same (time x : Nat) :
      ((normalize cut band).run rule time).read x 0 = (band.run rule time).read x cut := by
    rw [normalize,reindexRows_run,← normalize,normalize_read,Int.zero_add]
  constructor <;> intro quiet time x
  · rw [← same]
    exact quiet time x
  · rw [same]
    exact quiet time x

private theorem normalize_stitch (cut : Int) (a b : MovingBand width) :
    stitch 0 (normalize cut a) (normalize cut b) = normalize cut (stitch cut a b) := by
  funext y x
  change (if y ≤ 0 then a (y-(-cut)) x else b (y-(-cut)) x) =
    (if y-(-cut) ≤ cut then a (y-(-cut)) x else b (y-(-cut)) x)
  have side : y ≤ 0 ↔ y-(-cut) ≤ cut := by omega
  by_cases lower : y ≤ 0
  · rw [if_pos lower,if_pos (side.mp lower)]
  · rw [if_neg lower,if_neg (fun le => lower (side.mpr le))]

theorem normalize_pair (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (cut : Int) (a b : MovingBand width) :
    checkPair rule 0 (normalize cut a) (normalize cut b) = checkPair rule cut a b := by
  simp only [checkPair,normalize_stitch,normalize_quiet rule supported]

def encodeAt (high below : Bool) (cut : Int) (donor : MovingBand 2) : Fin (codeCount high) :=
  encode high below (normalize cut donor)

def decodeAt (high below : Bool) (cut : Int) (code : Fin (codeCount high)) (context : MovingBand 2) : Bool :=
  decode high below code (normalize cut context)

theorem decodeAt_exact (high below : Bool) (cut : Int) (a b : MovingBand 2) :
    decodeAt high below cut (encodeAt high below cut a) b =
      if below then checkPair (if high then highLife else life) cut a b
      else checkPair (if high then highLife else life) cut b a := by
  rw [decodeAt,encodeAt,decode_exact]
  cases high <;> cases below
  · exact normalize_pair life (.inl rfl) cut b a
  · exact normalize_pair life (.inl rfl) cut a b
  · exact normalize_pair highLife (.inr rfl) cut b a
  · exact normalize_pair highLife (.inr rfl) cut a b

private theorem normalize_cancel (cut : Int) (a : MovingBand width) :
    normalize cut (normalize (-cut) a) = a := by
  funext y x
  change a (y-(-cut)-(-(-cut))) x = a y x
  rw [show y-(-cut)-(-(-cut)) = y by omega]

/-- The capacity lower bound transfers to any absolute seam coordinate. -/
theorem code_capacity_at (high below : Bool) (cut : Int) (classes : Nat) :
    (∃ (code : MovingBand 2 → Fin classes) (test : Fin classes → MovingBand 2 → Bool),
      ∀ a b, test (code a) b =
        if below then checkPair (if high then highLife else life) cut a b
        else checkPair (if high then highLife else life) cut b a) ↔
      (if high then 31 else 30) ≤ classes := by
  let rule : Rule := if high then highLife else life
  have supported : rule = life ∨ rule = highLife := by cases high <;> simp [rule]
  have translated (a b : MovingBand 2) :
      checkPair rule cut (normalize (-cut) a) (normalize (-cut) b) = checkPair rule 0 a b := by
    rw [← normalize_pair rule supported cut,normalize_cancel,normalize_cancel]
  constructor
  · rintro ⟨code,test,exactly⟩
    apply (code_capacity high below classes).mp
    refine ⟨fun a => code (normalize (-cut) a),fun c b => test c (normalize (-cut) b),?_⟩
    intro a b
    dsimp only
    rw [exactly]
    change (if below then checkPair rule cut (normalize (-cut) a) (normalize (-cut) b)
      else checkPair rule cut (normalize (-cut) b) (normalize (-cut) a)) = _
    rw [translated,translated]
    cases high <;> cases below <;> rfl
  · intro room
    have enough : codeCount high ≤ classes :=
      (codeCount_exact high).symm ▸ room
    let cp (a : MovingBand 2) := (encodeAt high below cut a).castLE enough
    let accept (code : Fin classes) (b : MovingBand 2) :=
      if h : code.val < codeCount high then decodeAt high below cut ⟨code.val,h⟩ b else false
    refine ⟨cp,accept,fun a b => ?_⟩
    unfold cp accept
    have within : ((encodeAt high below cut a).castLE enough).val < codeCount high :=
      (encodeAt high below cut a).isLt
    rw [dif_pos within]
    exact decodeAt_exact high below cut a b

end ThreeColumnSeam
end CVLab.CausalColumnSeam.ExteriorCut.MovingBand
