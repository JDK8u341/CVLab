import CVLab.ExteriorCutBanks
import CVLab.CutContextCode

namespace CVLab.CausalColumnSeam.ExteriorCut

private theorem sharedQuiet (high : Bool) : probeRule high false 0 = false := by cases high <;> decide

private theorem sharedRule (high : Bool) : probeRule high = life ∨ probeRule high = highLife := by
  cases high
  · exact .inl rfl
  · exact .inr rfl

private theorem sharedFront_exact (high : Bool) (phase : Nat) (line : Int → Bool)
    (rows : Int → Row width) (y : Int) :
    frontAt high phase line rows y = evolve (probeRule high) phase (seed line rows) ((phase : Int),y) := by
  unfold frontAt front
  simpa only [Fin.val_zero,Int.natCast_zero,Int.add_zero] using
    evaluate_exact (probeRule high) phase line rows y (0 : Fin (width+1))

/-- On a cleared window a late front bit is the conjunction of its
    earlier front interval. This holds for each row separately. -/
theorem frontAt_later_iff (high : Bool) (phase elapsed : Nat) (line : Int → Bool)
    (rows : Int → Row width) (y : Int)
    (clear : ∀ j, y-(elapsed : Int) ≤ j → j ≤ y+(elapsed : Int) →
      clearAt high phase line rows j = true) :
    frontAt high (phase+elapsed) line rows y = true ↔
      ∀ j, y-(elapsed : Int) ≤ j → j ≤ y+(elapsed : Int) → frontAt high phase line rows j = true := by
  have before : CutClear (evolve (probeRule high) phase (seed line rows)) phase elapsed y := by
    intro x j ahead _ lo hi
    exact (cleared_exact _ (sharedQuiet high) phase line rows j).mp (clear j lo hi) x ahead
  simp only [sharedFront_exact]
  rw [Int.natCast_add]
  exact clear_after_evolve _ (sharedRule high) (seed line rows) phase elapsed phase y before

/-- Search for at least one dead front bit between the first row and the
    exclusive end row. -/
def deadRange (front : Nat → Bool) (lo stop : Nat) : Prop :=
  ∃ i, lo ≤ i ∧ i < stop ∧ front i = false

theorem deadRange_split (front : Nat → Bool) (lo cut stop : Nat)
    (left : lo ≤ cut) (right : cut ≤ stop) :
    deadRange front lo stop ↔ deadRange front lo cut ∨ deadRange front cut stop := by
  constructor
  · rintro ⟨i,loFits,stopFits,dead⟩
    by_cases past : i < cut
    · exact .inl ⟨i,loFits,past,dead⟩
    · exact .inr ⟨i,by omega,stopFits,dead⟩
  · rintro (⟨i,loFits,cutFits,dead⟩ | ⟨i,cutFits,stopFits,dead⟩)
    · exact ⟨i,loFits,by omega,dead⟩
    · exact ⟨i,by omega,stopFits,dead⟩

abbrev frontRows (high : Bool) (phase : Nat) (origin : Int) (line : Int → Bool)
    (rows : Int → Row width) : Nat → Bool :=
  fun i => frontAt high phase line rows (origin+(i : Int))

/-- Dilation of a nonempty late interval gives exactly the early interval
    in which a death can account for a late death. -/
theorem deadRange_later_iff (high : Bool) (phase elapsed : Nat) (origin : Int)
    (line : Int → Bool) (rows : Int → Row width) (lo stop : Nat)
    (fits : elapsed ≤ lo) (nonempty : lo < stop)
    (clear : ∀ i : Nat, lo-elapsed ≤ i → i < stop+elapsed →
      clearAt high phase line rows (origin+(i : Int)) = true) :
    deadRange (frontRows high (phase+elapsed) origin line rows) lo stop ↔
      deadRange (frontRows high phase origin line rows) (lo-elapsed) (stop+elapsed) := by
  have early (i : Nat) (left : lo ≤ i) (right : i < stop) :
      frontRows high (phase+elapsed) origin line rows i = true ↔
      ∀ j : Nat, i-elapsed ≤ j → j ≤ i+elapsed → frontRows high phase origin line rows j = true := by
    have nonneg (j : Int) (lower : origin+(i : Int)-(elapsed : Int) ≤ j) :
        ((j-origin).toNat : Int) = j-origin := Int.toNat_of_nonneg (by omega)
    rw [frontRows,frontAt_later_iff]
    · constructor
      · intro all j lower upper
        exact all (origin+(j : Int)) (by omega) (by omega)
      · intro all j lower upper
        have cast := nonneg j lower
        have hit := all (j-origin).toNat (by omega) (by omega)
        have place : origin+((j-origin).toNat : Int) = j := by omega
        simpa only [frontRows,place] using hit
    · intro j lower upper
      have cast := nonneg j lower
      have hit := clear (j-origin).toNat (by omega) (by omega)
      have place : origin+((j-origin).toNat : Int) = j := by omega
      simpa only [place] using hit
  classical
  constructor
  · rintro ⟨i,left,right,dead⟩
    apply Classical.byContradiction
    intro none
    have alive := (early i left right).mpr (fun j lo hi => by
      cases bit : frontRows high phase origin line rows j
      · exact False.elim (none ⟨j,by omega,by omega,bit⟩)
      · rfl)
    rw [dead] at alive
    contradiction
  · rintro ⟨j,left,right,dead⟩
    let i := min (stop-1) (max lo j)
    have ilo : lo ≤ i := by dsimp [i]; omega
    have ihi : i < stop := by dsimp [i]; omega
    refine ⟨i,ilo,ihi,?_⟩
    cases bit : frontRows high (phase+elapsed) origin line rows i
    · rfl
    · have nearLo : i-elapsed ≤ j := by dsimp [i]; omega
      have nearHi : j ≤ i+elapsed := by dsimp [i]; omega
      have live := (early i ilo ihi).mp bit j nearLo nearHi
      rw [dead] at live
      contradiction

theorem deadRange_later_rank (high : Bool) (phase elapsed : Nat) (origin : Int)
    (line : Int → Bool) (rows : Int → Row width) (lo cut : Nat)
    (fits : elapsed ≤ lo) (nonempty : lo < cut)
    (clear : ∀ i : Nat, lo-elapsed ≤ i → i < cut+elapsed →
      clearAt high phase line rows (origin+(i : Int)) = true) :
    deadRange (frontRows high (phase+elapsed) origin line rows) lo cut ↔
      lo-elapsed+2 ≤ QuietProbe.latestDead (frontRows high phase origin line rows) (cut+elapsed) := by
  rw [deadRange_later_iff high phase elapsed origin line rows lo cut fits nonempty clear,
    QuietProbe.latestDead_iff]
  rfl


def extendDead (front : Nat → Bool) (cut rank : Nat) : Nat → Nat
  | 0 => rank
  | elapsed+1 => if front (cut+elapsed) then extendDead front cut rank elapsed else cut+elapsed+2

theorem extendDead_latest (front : Nat → Bool) (cut elapsed : Nat) :
    extendDead front cut (QuietProbe.latestDead front cut) elapsed =
      QuietProbe.latestDead front (cut+elapsed) := by
  induction elapsed with
  | zero => rfl
  | succ elapsed earlier =>
    change (if front (cut+elapsed) then extendDead front cut (QuietProbe.latestDead front cut) elapsed
      else cut+elapsed+2) = QuietProbe.latestDead front (cut+elapsed+1)
    rw [earlier,QuietProbe.latestDead]

/-- A typed crossing observation whose early interval can start within the
    seam. `elapsed` measures the difference between its cut and the shared
    early cut. -/
structure CrossingQuery (span cut : Nat) where
  elapsed : Nat
  query : QuietProbe.Observation span
  starts : elapsed ≤ query.lo
  past : query.lo < cut
  future : cut ≤ query.hi

def CrossingQuery.CoveredPrefix (q : CrossingQuery span cut) (high : Bool) (phase : Nat)
    (origin : Int) (line : Int → Bool) (rows : Int → Row width) : Prop :=
  ∀ i : Nat, q.query.lo-q.elapsed ≤ i → i < cut+q.elapsed →
    clearAt high phase line rows (origin+(i : Int)) = true

/-- Read the continuation using one early rank. The only reads to the
    earlier front are the `elapsed` rows at or after the scan cut. -/
def CrossingQuery.resume (q : CrossingQuery span cut) (high : Bool) (phase : Nat)
    (origin : Int) (line : Int → Bool) (rows : Int → Row width) (earlyRank : Nat) : Bool :=
  let remaining := List.range' cut (q.query.hi+1-cut)
  let rank := extendDead (frontRows high phase origin line rows) cut earlyRank q.elapsed
  let died := decide (q.query.lo-q.elapsed+2 ≤ rank) ||
    remaining.any (fun i => !frontRows high (phase+q.elapsed) origin line rows i)
  remaining.all (fun i => clearAt high (phase+q.elapsed) line rows (origin+(i : Int))) &&
    (q.query.live == !died)

theorem CrossingQuery.resume_exact (q : CrossingQuery span cut) (high : Bool) (phase : Nat)
    (origin : Int) (line : Int → Bool) (rows : Int → Row width)
    (covered : q.CoveredPrefix high phase origin line rows) :
    q.resume high phase origin line rows (QuietProbe.latestDead (frontRows high phase origin line rows) cut) = true ↔
      physical q.query high (phase+q.elapsed) origin line rows := by
  let late := frontRows high (phase+q.elapsed) origin line rows
  let clear := fun i : Nat => clearAt high (phase+q.elapsed) line rows (origin+(i : Int))
  let remaining := List.range' cut (q.query.hi+1-cut)
  let pastRank := QuietProbe.latestDead (frontRows high phase origin line rows) (cut+q.elapsed)
  have bounds : ∀ i, i ∈ remaining ↔ cut ≤ i ∧ i ≤ q.query.hi := by
    intro i
    simp only [remaining,List.mem_range'_1]
    have future := q.future
    omega
  have cleared (i : Nat) (lo : q.query.lo ≤ i) (hi : i < cut) : clear i = true := by
    have starts := q.starts
    apply clearAt_later
    intro j withinLo withinHi
    have cast : ((j-origin).toNat : Int) = j-origin := Int.toNat_of_nonneg (by omega)
    have place : origin+((j-origin).toNat : Int) = j := by omega
    simpa only [place] using covered (j-origin).toNat (by omega) (by omega)
  have lateClear : remaining.all clear = true ↔ ∀ i, q.query.lo ≤ i → i ≤ q.query.hi → clear i = true := by
    rw [List.all_eq_true]
    constructor
    · intro checks i lo hi
      by_cases before : i < cut
      · exact cleared i lo before
      · exact checks i ((bounds i).mpr ⟨by omega,hi⟩)
    · intro checks i listed
      have inside := (bounds i).mp listed
      have past := q.past
      exact checks i (by omega) inside.2
  let died := decide (q.query.lo-q.elapsed+2 ≤ pastRank) || remaining.any (fun i => !late i)
  have died_exact : died = true ↔ deadRange late q.query.lo (q.query.hi+1) := by
    change (decide (q.query.lo-q.elapsed+2 ≤ pastRank) || remaining.any (fun i => !late i)) = true ↔ _
    simp only [Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true,Bool.not_eq_true',bounds]
    rw [deadRange_split late q.query.lo cut (q.query.hi+1) (Nat.le_of_lt q.past) (by have := q.future; omega),
      deadRange_later_rank high phase q.elapsed origin line rows q.query.lo cut q.starts q.past covered]
    apply or_congr Iff.rfl
    unfold deadRange
    simp only [Nat.lt_succ_iff,and_assoc]
  unfold CrossingQuery.resume
  rw [extendDead_latest,physical_exact]
  change (remaining.all clear && (q.query.live == !died)) = true ↔
    q.query.satisfied clear late
  rw [Bool.and_eq_true,lateClear]
  apply and_congr Iff.rfl
  have diedIff : died = true ↔ ∃ i, q.query.lo ≤ i ∧ i ≤ q.query.hi ∧ late i = false := by
    simpa only [deadRange,Nat.lt_succ_iff] using died_exact
  cases answer : q.query.live
  · have agrees : (false == !died) = true ↔ died = true := by cases died <;> decide
    exact agrees.trans diedIff
  · have agrees : (true == !died) = true ↔ ¬ died = true := by cases died <;> decide
    refine agrees.trans ?_
    rw [diedIff,← QuietProbe.false_in_interval]
    exact Classical.not_not


/-- Agreement on the initial rows available to the right continuation. -/
def SameSuffix {A : Type} (rows other : Int → A) (first : Int) : Prop :=
  ∀ y, first ≤ y → rows y = other y

private theorem window_sameSuffix (rows other : Int → A) (first y : Int)
    (phase : Nat) (same : SameSuffix rows other first) (fits : first ≤ y-(phase : Int)) :
    window phase rows y = window phase other y := by
  funext j
  apply same
  have nonneg : 0 ≤ (j.val : Int) := by omega
  omega

private theorem extendDead_compare (a b : Nat → Bool) (cut elapsed rank other k : Nat)
    (later : ∀ i, cut ≤ i → i < cut+elapsed → a i = b i)
    (past : k ≤ rank ↔ k ≤ other) :
    k ≤ extendDead a cut rank elapsed ↔ k ≤ extendDead b cut other elapsed := by
  induction elapsed with
  | zero => exact past
  | succ elapsed earlier =>
    rw [extendDead,extendDead,later (cut+elapsed) (by omega) (by omega)]
    split
    · exact earlier (fun i lo hi => later i lo (by omega))
    · rfl

/-- The earlier rank is used only through this one threshold. -/
def CrossingQuery.earlyKey (q : CrossingQuery span cut) : Nat :=
  q.query.lo-q.elapsed+2

theorem CrossingQuery.resume_congr (q : CrossingQuery span cut) (high : Bool) (phase : Nat)
    (origin : Int) (line : Int → Bool) (rows other : Int → Row width) (rank otherRank : Nat)
    (same : SameSuffix rows other (origin+(cut : Int)-(phase : Int)-(q.elapsed : Int)))
    (past : q.earlyKey ≤ rank ↔ q.earlyKey ≤ otherRank) :
    q.resume high phase origin line rows rank = q.resume high phase origin line other otherRank := by
  have windows (stage : Nat) (fits : stage ≤ phase+q.elapsed) (i : Nat) (after : cut ≤ i) :
      window stage rows (origin+(i : Int)) = window stage other (origin+(i : Int)) :=
    window_sameSuffix _ _ _ _ _ same (by omega)
  have frontEq (stage : Nat) (fits : stage ≤ phase+q.elapsed) (i : Nat) (after : cut ≤ i) :
      frontRows high stage origin line rows i = frontRows high stage origin line other i := by
    simp only [frontRows,frontAt,windows stage fits i after]
  let remaining := List.range' cut (q.query.hi+1-cut)
  have clearEq : (remaining.all fun i => clearAt high (phase+q.elapsed) line rows (origin+(i : Int))) =
      (remaining.all fun i => clearAt high (phase+q.elapsed) line other (origin+(i : Int))) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true]
    constructor
    · intro all i member
      have after := ((List.mem_range'_1).mp member).1
      simpa only [clearAt,windows _ (Nat.le_refl _) i after] using all i member
    · intro all i member
      have after := ((List.mem_range'_1).mp member).1
      simpa only [clearAt,windows _ (Nat.le_refl _) i after] using all i member
  have deadEq : (remaining.any fun i => !frontRows high (phase+q.elapsed) origin line rows i) =
      (remaining.any fun i => !frontRows high (phase+q.elapsed) origin line other i) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true]
    constructor
    · rintro ⟨i,member,dead⟩
      exact ⟨i,member,by rwa [← frontEq _ (Nat.le_refl _) i ((List.mem_range'_1.mp member).1)]⟩
    · rintro ⟨i,member,dead⟩
      exact ⟨i,member,by rwa [frontEq _ (Nat.le_refl _) i ((List.mem_range'_1.mp member).1)]⟩
  have rankEq := extendDead_compare (frontRows high phase origin line rows)
    (frontRows high phase origin line other) cut q.elapsed rank otherRank q.earlyKey
    (fun i lo _ => frontEq _ (by omega) i lo) past
  have decisions : decide (q.earlyKey ≤ extendDead (frontRows high phase origin line rows) cut rank q.elapsed) =
      decide (q.earlyKey ≤ extendDead (frontRows high phase origin line other) cut otherRank q.elapsed) := by
    apply Bool.eq_iff_iff.mpr
    simpa only [decide_eq_true_eq] using rankEq
  unfold CrossingQuery.resume
  dsimp only
  rw [show q.query.lo-q.elapsed+2 = q.earlyKey from rfl,decisions,clearEq,deadEq]

/-- Coverage of only the prefix by a collection of verified early slots
    is sufficient. The test depends on interval endpoints alone. -/
def CrossingQuery.coveredBy (q : CrossingQuery span cut) (earlier : List (QuietProbe.Observation span)) : Bool :=
  (List.range' (q.query.lo-q.elapsed) (cut+q.elapsed-(q.query.lo-q.elapsed))).all (QuietProbe.coverage earlier)

theorem CrossingQuery.coveredBy_sound (q : CrossingQuery span cut) (earlier : List (QuietProbe.Observation span))
    (high : Bool) (phase : Nat) (origin : Int) (line : Int → Bool) (rows : Int → Row width)
    (covered : q.coveredBy earlier = true)
    (checked : ∀ obs ∈ earlier, physical obs high phase origin line rows) :
    q.CoveredPrefix high phase origin line rows := by
  intro i lo hi
  have known := List.all_eq_true.mp covered i (List.mem_range'_1.mpr ⟨lo,by omega⟩)
  obtain ⟨obs,member,left,right⟩ := (QuietProbe.coverage_iff earlier i).mp known
  exact (checked obs member).1 _ ((obs.inCone_index origin i).mpr ⟨left,right⟩)

/-- A family of late slots on one seam can share the same early code.
    The code needs to distinguish only the comparisons queried by that
    family. Each observation can have its own late cut. -/
theorem exactSharedCode {Port Left Index Code : Type} (left : Left → Port → Prop)
    (q : Index → CrossingQuery span cut) (encode : Port → Code) (rows : Port → Int → Row width)
    (high : Bool) (phase : Nat) (origin : Int) (line : Int → Bool)
    (covered : ∀ k p, (q k).CoveredPrefix high phase origin line (rows p))
    (same : ∀ k a b, SameSuffix (rows a) (rows b) (origin+(cut : Int)-(phase : Int)-((q k).elapsed : Int)))
    (depends : ∀ k a b, encode a = encode b →
      ((q k).earlyKey ≤ QuietProbe.latestDead (frontRows high phase origin line (rows a)) cut ↔
        (q k).earlyKey ≤ QuietProbe.latestDead (frontRows high phase origin line (rows b)) cut)) :
    ExactCutCode left (fun k p => physical (q k).query high (phase+(q k).elapsed) origin line (rows p)) encode := by
  intro l k
  constructor
  · rintro ⟨a,b,accepted,observed,code⟩
    refine ⟨a,accepted,((q k).resume_exact high phase origin line (rows a) (covered k a)).mp ?_⟩
    rw [(q k).resume_congr high phase origin line (rows a) (rows b) _ _ (same k a b) (depends k a b code)]
    exact ((q k).resume_exact high phase origin line (rows b) (covered k b)).mpr observed
  · rintro ⟨p,accepted,observed⟩
    exact ⟨p,p,accepted,observed,rfl⟩

end CVLab.CausalColumnSeam.ExteriorCut
