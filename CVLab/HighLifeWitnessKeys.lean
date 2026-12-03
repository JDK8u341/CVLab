import CVLab.HighLifeWitnessTransfer

namespace CVLab.HighLifeRowBlocks.Clause

variable {k h : Nat}

private theorem Summary.accepts_meet (s : Summary k) {a b : Fin k → Bool} (left : s.Accepts a) (right : s.Accepts b) :
    s.Accepts (fun i => a i && b i) := by
  refine ⟨left.1, ?_, ?_, ?_⟩
  · intro i pin; simp [left.2.1 i pin, right.2.1 i pin]
  · intro i pin; simp [left.2.2.1 i pin]
  · intro i j arc on
    obtain ⟨one,two⟩ := Bool.and_eq_true_iff.mp on
    simp [left.follow arc one, right.follow arc two]

private def WitnessTransfer.sources (table : WitnessTransfer k h) (out : Fin h) : List (Fin k) :=
  (List.finRange k).filter (table.routes.get out).get

private theorem WitnessTransfer.mem_sources (table : WitnessTransfer k h) (out : Fin h) (i : Fin k) :
    i ∈ table.sources out ↔ (table.routes.get out).get i = true := by simp [sources, mem_finRange]

/-- When zero is possible, a proposed key is sufficient precisely when it separates
    each potentially true generator from the greatest legal zero assignment. -/
theorem WitnessTransfer.key_exact (table : WitnessTransfer k h) (out : Fin h) (s : Summary k) (closed : s.Closed)
    (zeroFits : s.Accepts seed) (zero : table.run seed out = false) (key : List (Fin k)) :
    (∀ a b, s.Accepts a → s.Accepts b → (∀ i ∈ key, a i = b i) → table.run a out = table.run b out) ↔
      ∀ src ∈ table.sources out, s.negative.get src = false →
        ∃ i ∈ key, s.reaches src i = true ∧ s.available (table.sources out) i = false := by
  have forcedOff : table.forced.get out = false := Bool.eq_false_iff.mpr fun on =>
    Bool.noConfusion (zero.symm.trans ((table.run_true seed out).mpr (.inl on)))
  have offAtSeed (src : Fin k) (mem : src ∈ table.sources out) : seed src = false :=
    Bool.eq_false_iff.mpr fun on => Bool.noConfusion (zero.symm.trans
      ((table.run_true seed out).mpr (.inr ⟨src, on, (table.mem_sources out src).mp mem⟩)))
  have clear (src : Fin k) (mem : src ∈ table.sources out) : s.positive.get src = false :=
    Bool.eq_false_iff.mpr fun pin => Bool.noConfusion ((offAtSeed src mem).symm.trans (zeroFits.2.1 src pin))
  let maxZero := s.available (table.sources out)
  obtain ⟨maxFits, maxOff⟩ := closed.available_accepts zeroFits (table.sources out) clear
  constructor
  · intro sufficient src source notOff
    by_cases separates : ∃ i ∈ key, s.reaches src i = true ∧ maxZero i = false
    · exact separates
    · let raised := s.raiseClass src
      let low := fun i => raised i && maxZero i
      have raisedFits := closed.raise_accepts zeroFits src ⟨clear src source, notOff⟩
      have lowFits := s.accepts_meet raisedFits maxFits
      have agreeing (i : Fin k) (mem : i ∈ key) : raised i = low i := by
        apply Bool.eq_iff_iff.mpr
        refine ⟨?_, fun hit => (Bool.and_eq_true_iff.mp hit).1⟩
        intro on
        refine Bool.and_eq_true_iff.mpr ⟨on, ?_⟩
        change (s.positive.get i || s.reaches src i) = true at on
        rcases Bool.or_eq_true_iff.mp on with pin | link
        · exact maxFits.2.1 i pin
        · exact Bool.ne_false_iff.mp (fun off => separates ⟨i,mem,link,off⟩)
      have raisedOn : table.run raised out = true := (table.run_true raised out).mpr
        (.inr ⟨src, (closed.class_bits src).2, (table.mem_sources out src).mp source⟩)
      have lowOff : table.run low out = false := by
        apply Bool.eq_false_iff.mpr
        intro on
        rcases (table.run_true low out).mp on with pin | ⟨i,hit,link⟩
        · exact Bool.noConfusion (forcedOff.symm.trans pin)
        · exact Bool.noConfusion ((maxOff i ((table.mem_sources out i).mpr link)).symm.trans (Bool.and_eq_true_iff.mp hit).2)
      exact False.elim (Bool.noConfusion (raisedOn.symm.trans ((sufficient raised low raisedFits lowFits agreeing).trans lowOff)))
  · intro separates a b legalA legalB agree
    have push (x y : Fin k → Bool) (validX : s.Accepts x) (validY : s.Accepts y)
        (same : ∀ i ∈ key, x i = y i) (on : table.run x out = true) : table.run y out = true := by
      apply Bool.ne_false_iff.mp
      intro off
      rcases (table.run_true x out).mp on with pin | ⟨src,hit,link⟩
      · exact Bool.noConfusion (forcedOff.symm.trans pin)
      · have free : s.negative.get src = false := Bool.eq_false_iff.mpr fun k =>
          Bool.noConfusion ((validX.2.2.1 src k).symm.trans hit)
        obtain ⟨i, mem, step, unavailable⟩ := separates src ((table.mem_sources out src).mpr link) free
        have noSrc (j : Fin k) (routes : j ∈ table.sources out) : y j = false :=
          Bool.eq_false_iff.mpr fun high => Bool.noConfusion (off.symm.trans
            ((table.run_true y out).mpr (.inr ⟨j,high,(table.mem_sources out j).mp routes⟩)))
        have inMax := s.available_largest validY (table.sources out) noSrc i ((same i mem).symm ▸ validX.follow step hit)
        exact Bool.noConfusion (unavailable.symm.trans inMax)
    exact Bool.eq_iff_iff.mpr ⟨push a b legalA legalB agree,
      push b a legalB legalA (fun i mem => (agree i mem).symm)⟩

/-- Test a projection key using only the boundary's closed implication table. -/
@[nospecialize] def WitnessTransfer.checkKey (table : WitnessTransfer k h) (out : Fin h) (s : Summary k)
    (key : List (Fin k)) : Bool :=
  let sources := table.sources out
  if !s.consistent || table.forced.get out || sources.any s.positive.get then true
  else
    let maxZero := Vector.ofFn (s.available sources)
    sources.all fun src => s.negative.get src || key.any (fun i => s.reaches src i && !maxZero.get i)

theorem WitnessTransfer.checkKey_exact (table : WitnessTransfer k h) (out : Fin h) (s : Summary k) (closed : s.Closed)
    (key : List (Fin k)) :
    table.checkKey out s key = true ↔
      ∀ a b, s.Accepts a → s.Accepts b → (∀ i ∈ key, a i = b i) → table.run a out = table.run b out := by
  unfold checkKey
  dsimp only
  split
  · rename_i fires
    refine ⟨fun _ a b goodA goodB _ => ?_, fun _ => rfl⟩
    simp only [Bool.or_eq_true_iff, Bool.not_eq_true', List.any_eq_true] at fires
    rcases fires with (bad | forced) | ⟨src, source, pin⟩
    · exact False.elim (Bool.noConfusion (bad.symm.trans (closed.consistent_exact.mpr ⟨a, goodA⟩)))
    · exact ((table.run_true a out).mpr (.inl forced)).trans ((table.run_true b out).mpr (.inl forced)).symm
    · have route := (table.mem_sources out src).mp source
      exact ((table.run_true a out).mpr (.inr ⟨src, goodA.2.1 src pin, route⟩)).trans
        ((table.run_true b out).mpr (.inr ⟨src, goodB.2.1 src pin, route⟩)).symm
  · rename_i no
    have consistent : s.consistent = true := Bool.ne_false_iff.mp fun off => no (by simp [off])
    have unforced : table.forced.get out = false := Bool.eq_false_iff.mpr fun on => no (by simp [on])
    have clear (src : Fin k) (mem : src ∈ table.sources out) : s.positive.get src = false :=
      Bool.eq_false_iff.mpr fun pin => no (by simp [List.any_eq_true, show ∃ x ∈ table.sources out, s.positive.get x = true from ⟨src,mem,pin⟩])
    obtain ⟨seed, good⟩ := closed.consistent_exact.mp consistent
    obtain ⟨maxGood, off⟩ := closed.available_accepts good (table.sources out) clear
    have readsZero : table.run (s.available (table.sources out)) out = false := by
      apply Bool.eq_false_iff.mpr
      intro yes
      rcases (table.run_true _ out).mp yes with forced | ⟨src, on, route⟩
      · exact Bool.noConfusion (unforced.symm.trans forced)
      · exact Bool.noConfusion ((off src ((table.mem_sources out src).mpr route)).symm.trans on)
    rw [table.key_exact out s closed maxGood readsZero key]
    have literal (a b : Bool) : (a || b) = true ↔ (a = false → b = true) := by cases a <;> cases b <;> decide
    simp only [List.all_eq_true, literal, List.any_eq_true, Bool.and_eq_true_iff, Bool.not_eq_true']
    have snapshot (i : Fin k) : (Vector.ofFn (s.available (table.sources out))).get i = s.available (table.sources out) i :=
      Vector.getElem_ofFn i.isLt
    simp only [snapshot]

end CVLab.HighLifeRowBlocks.Clause
