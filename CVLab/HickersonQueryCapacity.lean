import CVLab.HickersonBinaryWords
import CVLab.AdaptiveTranscriptCapacity

namespace CVLab.Hickerson.QueryCapacity

open AdaptiveCellQueries

/-- Even with the common anchor, the exact word length, and the grammar
    supplied before the first query, identifying the rendered plane takes
    at least one Boolean query per independent binary choice. -/
theorem plane_lower (origin : Point) (n budget : Nat) (p : Policy State Config)
    (correct : ∀ (head : Label) (tail : List Label), Legal head tail →
      (head::tail).length = 5*n+5 →
      (trace p (alphabet.render origin (head::tail)) p.start budget).2 =
        some (alphabet.render origin (head::tail))) : n ≤ budget := by
  have enough := answer_capacity p budget (BinaryWords.plane origin n) (BinaryWords.plane origin n)
    (BinaryWords.plane_inj origin n) (fun w =>
      correct 0 (BinaryWords.tail n w) (BinaryWords.word_legal n w) (BinaryWords.word_length n w))
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp enough

/-- Recovering the label syntax permits the same output to be rendered
    without any further reads, so the plane lower bound also applies. -/
theorem word_lower (origin : Point) (n budget : Nat) (p : Policy State (List Label))
    (correct : ∀ (head : Label) (tail : List Label), Legal head tail →
      (head::tail).length = 5*n+5 →
      (trace p (alphabet.render origin (head::tail)) p.start budget).2 = some (head::tail)) : n ≤ budget := by
  apply plane_lower origin n budget (p.mapAnswer (alphabet.render origin))
  intro head tail legal length
  change (trace (p.mapAnswer (alphabet.render origin)) (alphabet.render origin (head::tail)) p.start budget).2 = _
  rw [trace_mapAnswer]
  exact congrArg (Option.map (alphabet.render origin)) (correct head tail legal length)

/-- A length bound N contains the binary family with floor((N-5)/5)
    choices. No restriction is placed on internal memory or site selection. -/
theorem bounded_plane_lower (origin : Point) (N budget : Nat) (base : 5 ≤ N) (p : Policy State Config)
    (correct : ∀ (head : Label) (tail : List Label), Legal head tail → (head::tail).length ≤ N →
      (trace p (alphabet.render origin (head::tail)) p.start budget).2 =
        some (alphabet.render origin (head::tail))) : (N-5)/5 ≤ budget := by
  apply plane_lower origin _ budget p
  intro head tail legal length
  exact correct head tail legal (by omega)

theorem bounded_word_lower (origin : Point) (N budget : Nat) (base : 5 ≤ N)
    (p : Policy State (List Label))
    (correct : ∀ (head : Label) (tail : List Label), Legal head tail → (head::tail).length ≤ N →
      (trace p (alphabet.render origin (head::tail)) p.start budget).2 = some (head::tail)) :
    (N-5)/5 ≤ budget := by
  apply word_lower origin _ budget p
  intro head tail legal length
  exact correct head tail legal (by omega)

end CVLab.Hickerson.QueryCapacity
