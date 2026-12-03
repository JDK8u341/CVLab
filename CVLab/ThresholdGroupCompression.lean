import CVLab.ThresholdGroupBalance

namespace CVLab.ThresholdSeamClosure.GroupBudget

open EndpointSignatures
open Fiber (Geometry Matches)
open Projection (Range)
open IndependentChainConditionalBudget (Port Layout)
open IndependentGliderQueries (Thresholds)
open ManySpacing (Budget)

variable {m : Nat} {widths : Fin m → Nat} {seams : List (Seam widths)} {n : Nat}

/-- The second key is chosen after the first response and must solve its entire legal fiber. -/
def FiberKey (seams : List (Seam widths)) (first : List (Fiber.Observation widths)) (budget : Nat) : Prop :=
  ∃ key : List (Port widths), key.length ≤ budget ∧ ∀ a b, Legal seams a → Legal seams b →
    Matches first a → Matches first b → readPorts key a = readPorts key b → a = b

theorem budget_iff_key (g : Geometry seams) (first : List (Fiber.Observation widths)) (b : Nat)
    (t : Thresholds widths) (legal : Legal seams t) (seen : Matches first t) :
    Budget g b first ↔ FiberKey seams first b := by
  obtain ⟨plan,compiled⟩ := Option.isSome_iff_exists.mp ((g.compile_some first).mpr ⟨t,legal,seen⟩)
  let names := Fiber.expand plan.runs
  have fits (a : {a // a ∈ names}) := ((g.compiled_classes first compiled).2.1 a.val a.property).1
  let port (a : {a // a ∈ names}) : Port widths := ⟨a.val.1,⟨a.val.2,fits a⟩⟩
  constructor
  · intro bound
    let key := names.attach.map port
    refine ⟨key,by simpa [key,names,Fiber.length_expand] using bound plan compiled,?_⟩
    intro u v legalU legalV seenU seenV eq
    apply g.determines first compiled legalU legalV seenU seenV
    apply List.map_congr_left
    intro a found
    let entry : {a // a ∈ names} := ⟨a,found⟩
    have c := List.map_inj_left.mp eq (port entry) (List.mem_map_of_mem (List.mem_attach ..))
    exact congrArg Prod.snd c
  · rintro ⟨key,small,solves⟩ other found
    have fit := g.minimal first found key (fun u v legalU legalV seenU seenV equal =>
      solves u v legalU legalV seenU seenV (by
        apply List.map_congr_left
        intro p listed
        exact Prod.ext rfl (List.map_inj_left.mp equal p listed)))
    exact Nat.le_trans fit small

/-- Give the fiber budget denotation directly in terms of a set of possible threshold inputs. -/
def FiberBound (legal : Thresholds widths → Prop) (fiber : Thresholds widths → Prop) (budget : Nat) : Prop :=
  ∃ key : List (Port widths), key.length ≤ budget ∧ ∀ a b, legal a → legal b → fiber a → fiber b →
    readPorts key a = readPorts key b → a = b

theorem fiberBound_congr (legalA legalB fiberA fiberB : Thresholds widths → Prop)
    (same : ∀ u, (legalA u ∧ fiberA u) ↔ (legalB u ∧ fiberB u)) (budget : Nat) :
    FiberBound legalA fiberA budget ↔ FiberBound legalB fiberB budget := by
  constructor <;> rintro ⟨key,small,determines⟩
  · refine ⟨key,small,fun a b al bl af bf eq => ?_⟩
    have ha := (same a).mpr ⟨al,af⟩
    have hb := (same b).mpr ⟨bl,bf⟩
    exact determines a b ha.1 hb.1 ha.2 hb.2 eq
  · refine ⟨key,small,fun a b al bl af bf eq => ?_⟩
    have ha := (same a).mp ⟨al,af⟩
    have hb := (same b).mp ⟨bl,bf⟩
    exact determines a b ha.1 hb.1 ha.2 hb.2 eq

theorem width_le_iff_keys (seams : List (Seam widths)) (layout : Layout widths) (first : List (Port widths))
    (budget : Nat) :
    width seams first ≤ budget ↔
      ∀ t, Legal seams t → FiberBound (Legal seams) (Matches (readPorts first t)) budget := by
  rw [width_le_iff (Fiber.geometry seams) layout]
  constructor
  · intro all t legal
    exact (budget_iff_key _ _ _ t legal ((readPorts_matches first t t).mpr rfl)).mp (all t legal)
  · intro all t legal
    exact (budget_iff_key _ _ _ t legal ((readPorts_matches first t t).mpr rfl)).mpr (all t legal)

def keepEnds {r : Range} (a : Placement r n) (lane : Fin m) (valid : r ∈ supported seams [] lane) : List (Port widths) :=
  [(a.ends lane valid).1,(a.ends lane valid).2]

/-- Two extra seams omit all internal brackets except the widest representative. -/
def gapSeams {r : Range} (a : Placement r n) (lane : Fin m) (valid : r ∈ supported seams [] lane)
    (w : Fin n) : List (Seam widths) :=
  [⟨lane,(a.port lane valid w.castSucc).2,lane,(a.ends lane valid).1.2⟩,
   ⟨lane,(a.ends lane valid).2.2,lane,(a.port lane valid w.succ).2⟩]

theorem gapSeams_exact {r : Range} (a : Placement r n) (lane : Fin m) (valid : r ∈ supported seams [] lane)
    (w : Fin n) (t : Thresholds widths) :
    Legal (gapSeams a lane valid w) t ↔
      ((t lane).val ≤ a.coord 0 ∨
        (a.coord w.val < (t lane).val ∧ (t lane).val ≤ a.coord (w.val+1)) ∨
        a.coord n < (t lane).val) := by
  have order := ManySpacing.adjacent_mono a.coord n a.adjacent
  have left := order 0 w.val (Nat.zero_le _) (Nat.le_of_lt w.isLt)
  have middle := a.adjacent w.val w.isLt
  have right := order (w.val+1) n w.isLt (Nat.le_refl _)
  simp only [Legal,gapSeams,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,Seam.fits]
  change ((t lane).val ≤ a.coord w.val → (t lane).val ≤ a.coord 0) ∧
    ((t lane).val ≤ a.coord n → (t lane).val ≤ a.coord (w.val+1)) ↔ _
  omega

theorem gapSeams_of_match {r : Range} (a : Placement r n) (lane : Fin m) (valid : r ∈ supported seams [] lane)
    (w : Fin n) (t u : Thresholds widths)
    (same : Matches (readPorts (a.markers lane valid) t) u) (kept : Legal (gapSeams a lane valid w) t) :
    Legal (gapSeams a lane valid w) u := by
  have seen : Matches (ManySpacing.transcript (a.port lane valid) t) u := by
    simpa only [readPorts,Placement.markers,List.map_map,ManySpacing.transcript,Function.comp_def] using same
  have all := (ManySpacing.transcript_exact (a.port lane valid) t u).mp seen
  intro e listed
  rcases List.mem_cons.mp listed with first | tail
  · subst e
    have impl := kept _ List.mem_cons_self
    intro on
    have h : SingleProbe.bit u (a.port lane valid w.castSucc) = true := decide_eq_true on
    have fact := impl (of_decide_eq_true ((all w.castSucc).symm.trans h))
    exact of_decide_eq_true ((all 0).trans (decide_eq_true fact))
  · obtain rfl : e = _ := List.mem_singleton.mp tail
    have impl := kept _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro on
    have h : SingleProbe.bit u (a.port lane valid (Fin.last n)) = true := decide_eq_true on
    have fact := impl (of_decide_eq_true ((all (Fin.last n)).symm.trans h))
    exact of_decide_eq_true ((all w.succ).trans (decide_eq_true fact))

private theorem endpoints_fiber {r : Range} (a : Placement r n) (lane : Fin m) (valid : r ∈ supported seams [] lane)
    (w : Fin n) (t u : Thresholds widths) (okT : Legal (gapSeams a lane valid w) t)
    (okU : Legal (gapSeams a lane valid w) u)
    (same : Matches (readPorts (keepEnds a lane valid) t) u) :
    Matches (readPorts (a.markers lane valid) t) u := by
  let p := a.port lane valid
  have bits := (TwoProbe.matches_pair (p 0) (p (Fin.last n)) ..).mp same
  have splitT := (gapSeams_exact a lane valid w t).mp okT
  have splitU := (gapSeams_exact a lane valid w u).mp okU
  have first (t : Thresholds widths) : SingleProbe.bit t (p 0) = decide ((t lane).val ≤ a.coord 0) := rfl
  have last (t : Thresholds widths) : SingleProbe.bit t (p (Fin.last n)) = decide ((t lane).val ≤ a.coord n) := rfl
  change SingleProbe.bit u (p 0) = SingleProbe.bit t (p 0) ∧
    SingleProbe.bit u (p (Fin.last n)) = SingleProbe.bit t (p (Fin.last n)) at bits
  simp only [first,last] at bits
  obtain ⟨sameFirst,sameLast⟩ := bits
  have f := (Bool.eq_iff_iff.mp sameFirst)
  have l := (Bool.eq_iff_iff.mp sameLast)
  simp only [decide_eq_true_eq] at f l
  have order := ManySpacing.adjacent_mono a.coord n a.adjacent
  have low := order 0 w.val (Nat.zero_le _) (Nat.le_of_lt w.isLt)
  have hi := order (w.val+1) n w.isLt (Nat.le_refl _)
  have mid := a.adjacent w.val w.isLt
  simp only [readPorts,Placement.markers,List.map_map]
  change Matches (ManySpacing.transcript p t) u
  apply (ManySpacing.transcript_exact p t u).mpr
  intro i
  have lower := order 0 i.val (Nat.zero_le _) (Nat.le_of_lt_succ i.isLt)
  have upper := order i.val n (Nat.le_of_lt_succ i.isLt) (Nat.le_refl _)
  change decide ((u lane).val ≤ a.coord i.val) = decide ((t lane).val ≤ a.coord i.val)
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  by_cases earlier : i.val ≤ w.val
  · have limit := order i.val w.val earlier (Nat.le_of_lt w.isLt)
    omega
  · have start := order (w.val+1) i.val (by omega) (Nat.le_of_lt_succ i.isLt)
    omega

private theorem matches_ends {r : Range} (a : Placement r n) (lane : Fin m) (valid : r ∈ supported seams [] lane)
    (t u : Thresholds widths) (same : Matches (readPorts (a.markers lane valid) t) u) :
    Matches (readPorts (keepEnds a lane valid) t) u := by
  have seen : Matches (ManySpacing.transcript (a.port lane valid) t) u := by
    simpa only [readPorts,Placement.markers,List.map_map,ManySpacing.transcript,Function.comp_def] using same
  have all := (ManySpacing.transcript_exact (a.port lane valid) t u).mp seen
  exact (TwoProbe.matches_pair ..).mpr ⟨all 0,all (Fin.last n)⟩

theorem legal_append (a b : List (Seam widths)) (t : Thresholds widths) : Legal (a++b) t ↔ Legal a t ∧ Legal b t := by
  simp [Legal,List.mem_append,or_imp,forall_and]

@[simp] theorem readPorts_append (first rest : List (Port widths)) (t : Thresholds widths) :
    readPorts (first ++ rest) t = readPorts first t ++ readPorts rest t := List.map_append

/-- On retained seeds the old and new problems have precisely the same first-response fiber. -/
theorem compressed_fiber (lane : Fin m) {r : Range} (valid : r ∈ supported seams [] lane)
    (a : Placement r n) (w : Fin n) (outer : List (Port widths))
    (t u : Thresholds widths) (permitted : Legal (gapSeams a lane valid w) t) :
    Legal seams u ∧ Matches (readPorts (a.markers lane valid ++ outer) t) u ↔
      Legal (seams ++ gapSeams a lane valid w) u ∧ Matches (readPorts (keepEnds a lane valid ++ outer) t) u := by
  rw [legal_append,readPorts_append,readPorts_append,Fiber.matches_append,Fiber.matches_append]
  constructor
  · rintro ⟨legal,seen,rest⟩
    exact ⟨⟨legal,gapSeams_of_match a lane valid w t u seen permitted⟩,matches_ends a lane valid t u seen,rest⟩
  · rintro ⟨⟨legal,ok⟩,seen,rest⟩
    exact ⟨legal,endpoints_fiber a lane valid w t u permitted ok seen,rest⟩

/-- One group can be evaluated with two first reads plus two extra seam constraints.
    The maximum over first answers is exactly the original width. -/
theorem width_compress (g : Geometry seams) (layout : Layout widths) (lane : Fin m) {r : Range}
    (valid : r ∈ supported seams [] lane) (a : Placement r n) (w : Fin n)
    (maximal : ∀ i, (a.gapAt i).gap ≤ (a.gapAt w).gap) (outer : List (Port widths))
    (outside : OutsidePorts lane r outer) :
    width (seams ++ gapSeams a lane valid w) (keepEnds a lane valid ++ outer) =
      width seams (a.markers lane valid ++ outer) := by
  let extra := gapSeams a lane valid w
  let old := a.markers lane valid ++ outer
  let small := keepEnds a lane valid ++ outer
  have exactAt (b : Nat) : width (seams++extra) small ≤ b ↔ width seams old ≤ b := by
    constructor
    · intro bound
      have solves := (width_le_iff_keys (seams++extra) layout small b).mp bound
      apply (width_ends_widest g layout lane valid a outer outside w maximal b).mpr
      intro t _
      let obs := readPorts outer t
      let p := a.port lane valid
      have close (branch : List (Fiber.Observation widths))
          (admitted : ∀ u, Matches branch u → Legal extra u)
          (holds : ∀ u, Matches branch u → ∀ v, Matches (readPorts (a.markers lane valid) u) v ↔ Matches branch v) :
          Budget g b (branch++obs) := by
        intro plan compiled
        obtain ⟨legal,seen⟩ := (Fiber.prepare_exact _ _ (g.compile_exact _ compiled).1).1
        obtain ⟨read,rest⟩ := (Fiber.matches_append ..).mp seen
        let u := plan.ends.least
        have allowed := admitted u read
        have right := solves u ((legal_append seams extra u).mpr ⟨legal,allowed⟩)
        have translated := (fiberBound_congr _ _ _ _ (compressed_fiber lane valid a w outer u · allowed) b).mpr right
        have invariant (v : Thresholds widths) : Matches (readPorts old u) v ↔ Matches (branch++obs) v := by
          have common := (readPorts_matches outer t u).mp rest
          change Matches (readPorts (a.markers lane valid ++ outer) u) v ↔ _
          rw [readPorts_append,common,Fiber.matches_append,Fiber.matches_append,holds u read]
        have key : FiberKey seams (branch++obs) b :=
          (fiberBound_congr (Legal seams) (Legal seams) _ _ (fun v => by rw [invariant v]) b).mp translated
        exact (budget_iff_key g _ b u legal seen).mpr key plan compiled
      have convert (u v : Thresholds widths) :
          Matches (readPorts (a.markers lane valid) u) v ↔ Matches (ManySpacing.transcript p u) v := by
        simp only [readPorts,Placement.markers,List.map_map,ManySpacing.transcript,Function.comp_def,p]
      refine ⟨⟨close [(p 0,true)] ?_ ?_,close [(p (Fin.last n),false)] ?_ ?_⟩,
        close [(p w.castSucc,false),(p w.succ,true)] ?_ ?_⟩
      · intro u h
        exact (gapSeams_exact ..).mpr (.inl (of_decide_eq_true ((SingleProbe.matches_one ..).mp h)))
      · intro u h v
        exact (convert u v).trans (ManySpacing.first_fiber p (a.bits_mono lane valid) u ((SingleProbe.matches_one ..).mp h) v)
      · intro u h
        exact (gapSeams_exact ..).mpr (.inr (.inr (Nat.lt_of_not_ge (of_decide_eq_false ((SingleProbe.matches_one ..).mp h)))))
      · intro u h v
        exact (convert u v).trans (ManySpacing.last_fiber p (a.bits_mono lane valid) u ((SingleProbe.matches_one ..).mp h) v)
      · intro u h
        obtain ⟨off,on⟩ := (TwoProbe.matches_pair ..).mp h
        exact (gapSeams_exact ..).mpr (.inr (.inl ⟨Nat.lt_of_not_ge (of_decide_eq_false off),of_decide_eq_true on⟩))
      · intro u h v
        obtain ⟨off,on⟩ := (TwoProbe.matches_pair ..).mp h
        exact (convert u v).trans (ManySpacing.middle_fiber p (a.bits_mono lane valid) u w off on v)
    · intro bound
      have solves := (width_le_iff_keys seams layout old b).mp bound
      apply (width_le_iff_keys (seams++extra) layout small b).mpr
      intro t legal
      obtain ⟨good,held⟩ := (legal_append ..).mp legal
      exact (fiberBound_congr _ _ _ _ (compressed_fiber lane valid a w outer t · held) b).mp (solves t good)
  exact Nat.le_antisymm ((exactAt _).mpr (Nat.le_refl _)) ((exactAt _).mp (Nat.le_refl _))

/-- Evaluate a balanced group by its endpoints and two constraints, regardless of its quota. -/
def balancedWidth (seams : List (Seam widths)) (lane : Fin m) {r : Range}
    (valid : r ∈ supported seams [] lane) (n f l : Nat) (positive : 0 < n) (capacity : n ≤ l-f)
    (left : EndpointSignatures.Range.Internal r f) (right : EndpointSignatures.Range.Internal r l)
    (outer : List (Port widths)) : Nat :=
  let placed := balanced n f l positive capacity left right
  width (seams ++ gapSeams placed lane valid ⟨0,positive⟩) (keepEnds placed lane valid ++ outer)

theorem balancedWidth_exact (g : Geometry seams) (layout : Layout widths) (lane : Fin m) {r : Range}
    (valid : r ∈ supported seams [] lane) (n f l : Nat) (positive : 0 < n) (capacity : n ≤ l-f)
    (left : EndpointSignatures.Range.Internal r f) (right : EndpointSignatures.Range.Internal r l)
    (outer : List (Port widths)) (outside : OutsidePorts lane r outer) :
    balancedWidth seams lane valid n f l positive capacity left right outer =
      width seams ((balanced n f l positive capacity left right).markers lane valid ++ outer) := by
  apply width_compress g layout lane valid (balanced n f l positive capacity left right) ⟨0,positive⟩ _ outer outside
  intro i
  have small := balanced_gap n f l positive capacity left right i
  have exactSize := first_gap_max n f l positive capacity left right
  omega

end CVLab.ThresholdSeamClosure.GroupBudget
