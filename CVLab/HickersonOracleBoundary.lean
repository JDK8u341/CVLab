import CVLab.HickersonFamilies
import CVLab.AdaptiveCellQueries

namespace CVLab.Hickerson.OracleBoundary

open AdaptiveCellQueries

/-- Exact membership of an absolute plane at the specified anchor. -/
def Anchored (origin : Point) (f : Config) : Prop :=
  ∃ head tail, Legal head tail ∧ alphabet.render origin (head::tail) = f

/-- All words are dark strictly above the anchor, including words not admitted by the grammar. -/
theorem render_above (origin : Point) (word : List Label) (p : Point) (above : p.2 < origin.2) :
    alphabet.render origin word p = false := by
  cases word with
  | nil => rfl
  | cons head tail =>
    have pos := alphabet.positive head
    change (if p.2 < origin.2+(alphabet.stride head).2 then _ else _) = false
    rw [if_pos (by omega)]
    apply alphabet.supported
    exact Or.inl (by dsimp [sub]; omega)

theorem Anchored.dark_above {origin : Point} {f : Config} (member : Anchored origin f)
    (q : Point) (above : q.2 < origin.2) : f q = false := by
  obtain ⟨head,tail,_,rfl⟩ := member
  exact render_above origin _ q above

private def floorRow (anchorY : Int) : List Point → Int
  | [] => anchorY
  | p::ps => min p.2 (floorRow anchorY ps)

private theorem floor_bounds (y : Int) (points : List Point) :
    floorRow y points ≤ y ∧ ∀ q ∈ points, floorRow y points ≤ q.2 := by
  induction points with
  | nil => simp [floorRow]
  | cons p ps ih =>
    refine ⟨Int.le_trans (Int.min_le_right ..) ih.1,?_⟩
    intro q h
    rcases List.mem_cons.mp h with rfl|inside
    · exact Int.min_le_left ..
    · exact Int.le_trans (Int.min_le_right ..) (ih.2 q inside)

/-- Flip one unobserved exterior cell to live. -/
def addLive (f : Config) (q : Point) : Config := fun site => if site = q then true else f site

/-- Even the full ordered transcript of an arbitrary finite run on a legal
    configuration is shared with a plane outside the entire anchored language. -/
theorem finite_trace_escape (origin : Point) (f : Config) (member : Anchored origin f)
    (policy : Policy State Answer) (state : State) (budget : Nat) :
    ∃ q : Point, q.2 < origin.2 ∧ q ∉ (trace policy f state budget).1 ∧ f q = false ∧
      ¬ Anchored origin (addLive f q) ∧
      trace policy (addLive f q) state budget = trace policy f state budget := by
  let visited := (trace policy f state budget).1
  let q : Point := (origin.1,floorRow origin.2 visited-1)
  have bounds := floor_bounds origin.2 visited
  have above : q.2 < origin.2 := by dsimp [q]; omega
  have fresh : q ∉ visited := by
    intro queried
    have b := bounds.2 q queried
    dsimp only [q] at b
    omega
  refine ⟨q,above,fresh,member.dark_above q above,?_,?_⟩
  · intro legal
    have dark := legal.dark_above q above
    simp [addLive] at dark
  · apply (trace_congr policy f (addLive f q) state budget ?_).symm
    intro p checked
    have different : p ≠ q := fun eq => fresh (eq ▸ checked)
    simp [addLive,different]

private theorem addLive_finite (f : Config) (q : Point)
    (finite : ∃ cells : List Point, finitePattern cells = f) :
    ∃ cells : List Point, finitePattern cells = addLive f q := by
  obtain ⟨cells,rfl⟩ := finite
  refine ⟨q::cells,?_⟩
  funext p
  apply Bool.eq_iff_iff.mpr
  by_cases same : p = q <;> simp [finitePattern,List.contains_iff_mem,addLive,same]

/-- The counterexample with the same accepting path still has finite support. -/
theorem false_positive (origin : Point) (f : Config) (member : Anchored origin f)
    (policy : Policy State Bool) (budget : Nat) (accepted : (trace policy f policy.start budget).2 = some true) :
    ∃ q : Point, q.2 < origin.2 ∧ q ∉ (trace policy f policy.start budget).1 ∧ f q = false ∧
      ¬ Anchored origin (addLive f q) ∧ (∃ cells : List Point, finitePattern cells = addLive f q) ∧
      trace policy (addLive f q) policy.start budget = trace policy f policy.start budget ∧
      (trace policy (addLive f q) policy.start budget).2 = some true := by
  obtain ⟨q,above,fresh,dark,outside,samePath⟩ := finite_trace_escape origin f member policy policy.start budget
  obtain ⟨head,tail,_,rfl⟩ := member
  exact ⟨q,above,fresh,dark,outside,addLive_finite _ q (word_finite (head::tail) origin),samePath,
    (congrArg Prod.snd samePath).trans accepted⟩

private theorem same_finished (policy : Policy State Bool) (f : Config) (budget extra : Nat)
    (yes no : Bool) (first : (trace policy f policy.start budget).2 = some yes)
    (second : (trace policy f policy.start extra).2 = some no) : yes = no := by
  have a := finished_add policy f policy.start budget extra yes first
  have b := finished_add policy f policy.start extra budget no second
  rw [Nat.add_comm extra budget] at b
  exact Option.some.inj (a.symm.trans b)

/-- Even with a finite-support promise, there is no total exact membership
    test from cell queries alone. The stopping budget can depend on the entire plane. -/
theorem no_total_finite_membership (origin : Point) (policy : Policy State Bool) :
    ¬ ∀ f : Config, (∃ cells : List Point, finitePattern cells = f) →
      ∃ budget answer, (trace policy f policy.start budget).2 = some answer ∧
        (answer = true ↔ Anchored origin f) := by
  intro total
  let tail : List Label := [24,30,36,11]
  let f := alphabet.render origin (0::tail)
  have legal : Legal 0 tail := ⟨by decide,by decide,by decide,by decide,by decide,show finishes 11 = true by decide⟩
  have member : Anchored origin f := ⟨0,tail,legal,rfl⟩
  obtain ⟨budget,answer,first,correct⟩ := total f (word_finite _ _)
  have yes := correct.mpr member
  subst answer
  obtain ⟨q,_,_,_,outside,finite,_,other⟩ := false_positive origin f member policy budget first
  obtain ⟨extra,answer,last,recognizes⟩ := total (addLive f q) finite
  exact outside (recognizes.mp (same_finished policy (addLive f q) extra budget answer true last other))

theorem no_total_membership (origin : Point) (policy : Policy State Bool) :
    ¬ ∀ f : Config, ∃ budget answer, (trace policy f policy.start budget).2 = some answer ∧
      (answer = true ↔ Anchored origin f) := by
  intro total
  exact no_total_finite_membership origin policy (fun f _ => total f)

end CVLab.Hickerson.OracleBoundary
