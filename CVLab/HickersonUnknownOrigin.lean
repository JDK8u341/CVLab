import CVLab.HickersonOracleBoundary

namespace CVLab.Hickerson.OracleBoundary

open AdaptiveCellQueries

/-- A row strictly beyond all sampled rows, including for an empty transcript. -/
private def beyond : List Point → Int
  | [] => 0
  | p :: ps => max (p.2+1) (beyond ps)

private theorem row_lt {p : Point} {ps : List Point} (mem : p ∈ ps) : p.2 < beyond ps := by
  induction ps with
  | nil => contradiction
  | cons q qs ih =>
    unfold beyond
    rcases List.mem_cons.mp mem with rfl | later
    · omega
    · have := ih later
      omega

/-- With unbounded unknown origin even two translations of the same known
    legal word can evade any bounded adaptive run. Both inputs are promised ships. -/
theorem unknown_origin_path (a : Label) (xs : List Label) (legal : Legal a xs)
    (policy : Policy State Answer) (budget : Nat) :
    ∃ o p : Point, alphabet.render o (a::xs) ≠ alphabet.render p (a::xs) ∧
      trace policy (alphabet.render o (a::xs)) policy.start budget =
        trace policy (alphabet.render p (a::xs)) policy.start budget := by
  let blank : Config := fun _ => false
  let row := beyond (trace policy blank policy.start budget).1
  let o : Point := (0,row)
  let p : Point := (0,row+2)
  have hidden (q : Point) (high : row ≤ q.2) :
      trace policy blank policy.start budget = trace policy (alphabet.render q (a::xs)) policy.start budget := by
    apply trace_congr
    intro s visited
    have small : s.2 < row := row_lt visited
    exact (render_above q (a::xs) s (by omega)).symm
  refine ⟨o,p,?_,(hidden o (Int.le_refl row)).symm.trans (hidden p (by dsimp [p]; omega))⟩
  intro same
  have lit := legal_word_living a xs legal o
  rw [same,render_above p (a::xs) (add o (0,1)) (by dsimp [p,o,add]; omega)] at lit
  contradiction

theorem no_uniform_origin_budget (a : Label) (xs : List Label) (legal : Legal a xs)
    (policy : Policy State Config) (budget : Nat) :
    ¬ ∀ o : Point, (trace policy (alphabet.render o (a::xs)) policy.start budget).2 =
      some (alphabet.render o (a::xs)) := by
  intro correct
  obtain ⟨o,p,different,same⟩ := unknown_origin_path a xs legal policy budget
  have result := congrArg Prod.snd same
  rw [correct,correct] at result
  exact different (Option.some.inj result)

end CVLab.Hickerson.OracleBoundary
