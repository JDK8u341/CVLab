import CVLab.HickersonMarkedReader
import CVLab.AdaptiveTranscriptCapacity

namespace CVLab.Hickerson.MarkerCapacity

open AdaptiveCellQueries TopMarker

private def witnessWord : Fin 3 → Label × List Label
  | 0 => (0,[24,7])   -- A0 E0 B0-
  | 1 => (4,[28,11])  -- A2 E2 B2-
  | _ => (14,[55,15]) -- C1 J1 C1-

private theorem legalWitness (i : Fin 3) : Legal (witnessWord i).1 (witnessWord i).2 := by
  have cases : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases cases with rfl|rfl|rfl <;> simp only [witnessWord,Legal,TailLegal] <;> decide +kernel

private theorem differentOffsets : ∀ i j : Fin 3,
    offset (witnessWord i).1 = offset (witnessWord j).1 → i = j := by decide +kernel

/-- Supplying the first live site may still leave three different grammatical
    origins. Any deterministic decision procedure needs two bits in the worst case. -/
theorem origin_lower (marker : Point) (p : Policy State Point) (budget : Nat)
    (correct : ∀ a xs o, Legal a xs → IsFirst (alphabet.render o (a::xs)) marker →
      (trace p (alphabet.render o (a::xs)) p.start budget).2 = some o) : 2 ≤ budget := by
  let anchor (i : Fin 3) := sub marker (offset (witnessWord i).1)
  let plane (i : Fin 3) := alphabet.render (anchor i) ((witnessWord i).1 :: (witnessWord i).2)
  have distinct (i j : Fin 3) (eq : anchor i = anchor j) : i=j := by
    have hx := congrArg Prod.fst eq
    have hy := congrArg Prod.snd eq
    dsimp only [anchor,sub] at hx hy
    exact differentOffsets i j (Prod.ext (by omega) (by omega))
  have hit (i : Fin 3) : (trace p (plane i) p.start budget).2 = some (anchor i) := by
    apply correct _ _ _ (legalWitness i)
    have atMarker := first_live _ (witnessWord i).2 (legalWitness i).1 (anchor i)
    simpa only [anchor,add,sub,Int.sub_add_cancel,Prod.eta] using atMarker
  have cap := answer_capacity p budget plane anchor distinct hit
  cases budget with
  | zero => contradiction
  | succ k => cases k with
    | zero => contradiction
    | succ k => omega

/-- Apply the two fixed marker measurements and return a grammatical origin. -/
def anchorPolicy (marker : Point) :=
  fixed (MarkedReader.offsetSites marker) (fun bits =>
    sub marker ((MarkedReader.decodeOffset (bits[0]?.getD false) (bits[1]?.getD false)).getD (0,0)))

theorem anchorPolicy_exact (marker o : Point) (a : Label) (xs : List Label)
    (start : starts a = true) (first : IsFirst (alphabet.render o (a::xs)) marker) :
    (trace (anchorPolicy marker) (alphabet.render o (a::xs)) (anchorPolicy marker).start 2).2 = some o := by
  let image := alphabet.render o (a::xs)
  have success := MarkedReader.identifyOffset_exact o marker a xs start first
  have location := first_unique first (first_live a xs start o)
  unfold anchorPolicy
  rw [show 2 = (MarkedReader.offsetSites marker).length by rfl,trace_fixed]
  change some (sub marker ((MarkedReader.identifyOffset marker image).getD (0,0))) = some o
  rw [show MarkedReader.identifyOffset marker image = some (offset a) from success,location]
  simp [sub,add]

/-- Even an adaptive policy cannot improve on the two fixed measurements
    when the first live site is known but the grammatical origin is hidden. -/
theorem origin_budget_iff (marker : Point) (budget : Nat) :
    (∃ (State : Type) (p : Policy State Point), ∀ a xs o, Legal a xs →
      IsFirst (alphabet.render o (a::xs)) marker →
      (trace p (alphabet.render o (a::xs)) p.start budget).2 = some o) ↔ 2 ≤ budget := by
  constructor
  · rintro ⟨_,p,correct⟩
    exact origin_lower marker p budget correct
  · intro enough
    refine ⟨_,anchorPolicy marker,fun a xs o legal first => ?_⟩
    have h := finished_add (anchorPolicy marker) _ _ 2 (budget-2) _ (anchorPolicy_exact marker o a xs legal.1 first)
    simpa only [show 2+(budget-2)=budget by omega] using h

end CVLab.Hickerson.MarkerCapacity
