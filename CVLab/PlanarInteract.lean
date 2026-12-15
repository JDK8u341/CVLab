import CVLab.PlanarTimeCone
import CVLab.PlanarSynth

namespace CVLab.PlanarCompose

open CVLab PlanarSupport PlanarRaster PlanarIndex PlanarResidual PlanarSchedule

/-! ### Closed Interacting Compositional Algebra (`IExpr`, `ValidIExpr`, `bowtie` `A ⋈ B`)

Implements interacting composition `C = A ⋈ B` where two already-compiled
expressions `A` and `B` undergo real local 2D cellular-automaton interaction
producing emergent dynamics absent from either substructure alone (new glider
directions, stationary ash, annihilation, nonlinear logic switching, cascading
multi-stage reactions), while returning a first-class composable `ValidIExpr` `C`
of the EXACT SAME TYPE:

- **Exact initial semantics**: `∀ env, C.eval env = merge (A.eval env) (B.eval env)`.
- **Exact all-time infinite-plane query**:
  `∀ env t p, (C.query env t p).1 = evolve (rasterRule high) t (merge (A.eval env) (B.eval env)) p`.
- **Closed under re-composition**: `C = A ⋈ B` immediately participates in
  Stage-2/3 cascading `C ⋈ E`, `C₁ ⋈ C₂`, `trans`, `sym` ($D_4$), `advance`,
  `par`, `cond`, `array1D` ($10^{15}$ copies of an interacting circuit!), and
  `binaryDouble` ($2^{40}$ shared copies).
- **Avoids re-expanding non-interacting substructures**:
  - `extractNonInteracting` automatically peels off untouched `AdmittedDAG`s
    ($10^{30}$ lattices, $2^{40}$ binary-doubling DAGs, $2^{256}$ `indexBank`s),
    `par` sibling subtrees, and **$O(\log n)$ surgical slices of $10^{15}$-element
    `array1D`s** (leaving uncolliding prefixes & suffixes completely unexpanded!).
- **Avoids re-evolving pre-collision & prior-stage history**:
  - `TimeCone.safeHorizon` computes the symbolic pre-collision jump `t_enter`
    (up to $10^{50}$) in $O(1)$ and skips `[0, t_enter)` via `IExpr.splitAt`.
  - `ValidIExpr.advanceNorm` peels settled Stage-1 `splitAt`/`localEvent` prefixes
    in $O(1)$ to expose Stage-1's emergent `par`-tree directly for Stage-2
    factorization — zero Stage-1 re-simulation!
  - Emergent secondary feedback back into untouched background `bg` is
    automatically detected and resolved via bounded-fuel `bowtie bg core`.
-/

/-! ### Core Closed Expression Syntax (`IExpr`) -/

inductive IExpr (high : Bool) where
  | empty : IExpr high
  | dag : AdmittedDAG high → IExpr high
  | carrier : DynPlaced (rasterRule high) → Array Mask → IExpr high
  | trans : Point → IExpr high → IExpr high
  | sym : Frame → IExpr high → IExpr high
  | advance : Nat → IExpr high → IExpr high
  | par : IExpr high → IExpr high → IExpr high
  | array1D : ConeAxis → Nat → Point → Nat → IExpr high → IExpr high
  | cond : Nat → IExpr high → IExpr high → IExpr high
  | localEvent : Mask → Nat → Array Mask → ConeBox → IExpr high → IExpr high
  | splitAt : Nat → IExpr high → IExpr high → IExpr high → IExpr high

namespace IExpr

/-- Total deterministic infinite-plane decoding `D(e)` at `t = 0`. -/
def eval {high : Bool} (env : Nat → Bool) : IExpr high → Config
  | .empty => emptyConfig
  | .dag A => A.eval env
  | .carrier c _ => c.eval
  | .trans d e => shift d (e.eval env)
  | .sym f e => (e.eval env) ∘ f.read
  | .advance dt e => evolve (rasterRule high) dt (e.eval env)
  | .par a b => merge (a.eval env) (b.eval env)
  | .array1D _ n step phaseStep base => arrayConfig (rasterRule high) n step phaseStep (base.eval env)
  | .cond v tE fE => if env v then tE.eval env else fE.eval env
  | .localEvent init _ _ _ _ => maskConfig init
  | .splitAt _ preL preR _ => merge (preL.eval env) (preR.eval env)

/-- Piecewise-in-time causal envelope of an `IExpr`. -/
def timeCone {high : Bool} : IExpr high → TimeCone
  | .empty => TimeCone.empty
  | .dag A => TimeCone.ofBox A.rootBox
  | .carrier c _ => TimeCone.ofBox c.coneBox
  | .trans d e => e.timeCone.translate d
  | .sym f e => e.timeCone.transform f
  | .advance dt e => e.timeCone.advance dt
  | .par a b => a.timeCone.union b.timeCone
  | .array1D ax n step phaseStep base =>
      match ConeBox.arrayAdmit ax n step phaseStep base.timeCone.globalCone with
      | some B => TimeCone.ofBox B
      | none => TimeCone.empty
  | .cond _ tE fE => tE.timeCone.union fE.timeCone
  | .localEvent _ dur _ preBox post =>
      TimeCone.spliceAt dur (TimeCone.ofBox preBox) post.timeCone
  | .splitAt tSplit preL preR post =>
      TimeCone.spliceAt tSplit (preL.timeCone.union preR.timeCone) post.timeCone

/-- Structural node count (for explicit cost accounting, separate from query visits). -/
def nodeCount {high : Bool} : IExpr high → Nat
  | .empty => 1
  | .dag A => A.dag.nodes.size
  | .carrier _ _ => 1
  | .trans _ e => 1 + e.nodeCount
  | .sym _ e => 1 + e.nodeCount
  | .advance _ e => 1 + e.nodeCount
  | .par a b => 1 + a.nodeCount + b.nodeCount
  | .array1D _ _ _ _ base => 1 + base.nodeCount
  | .cond _ tE fE => 1 + tE.nodeCount + fE.nodeCount
  | .localEvent _ _ _ _ post => 1 + post.nodeCount
  | .splitAt _ preL preR post => 1 + preL.nodeCount + preR.nodeCount + post.nodeCount

/-- Exact all-time point query `Q(e, env, t, p)` returning `(alive, nodeVisits)`. -/
def query {high : Bool} (env : Nat → Bool) (t : Nat) (p : Point) : IExpr high → Bool × Nat
  | .empty => (false, 1)
  | .dag A =>
    let (r, v) := A.queryPoint env t p
    (r, v + 1)
  | .carrier c frames =>
    if !c.coneBox.containsAt t p then (false, 1)
    else (c.queryWithFrames frames t p, 1)
  | .trans d e =>
    let (r, v) := e.query env t (sub p d)
    (r, v + 1)
  | .sym f e =>
    let (r, v) := e.query env t (f.read p)
    (r, v + 1)
  | .advance dt e =>
    let (r, v) := e.query env (dt + t) p
    (r, v + 1)
  | .par a b =>
    if !a.timeCone.containsAt t p then
      if !b.timeCone.containsAt t p then (false, 1)
      else
        let (r, v) := b.query env t p
        (r, v + 1)
    else
      let (r1, v1) := a.query env t p
      if r1 then (true, v1 + 1)
      else if !b.timeCone.containsAt t p then (false, v1 + 1)
      else
        let (r2, v2) := b.query env t p
        (r2, v1 + v2 + 1)
  | .array1D ax n step phaseStep base =>
    let B := base.timeCone.globalCone
    match ConeBox.arrayInvertIndex ax n step phaseStep B t p with
    | none => (false, 1)
    | some k =>
      let (r, v) := base.query env (k * phaseStep + t) (sub p ((k : Int) * step.1, (k : Int) * step.2))
      (r, v + 1)
  | .cond v tE fE =>
    let (r, vis) := if env v then tE.query env t p else fE.query env t p
    (r, vis + 1)
  | .localEvent _ dur frames preBox post =>
    if t < dur then
      if !preBox.containsAt t p then (false, 1)
      else if hfr : t < frames.size then (frames[t].contains p, 1)
      else (false, 1)
    else
      let (r, v) := post.query env (t - dur) p
      (r, v + 1)
  | .splitAt tSplit preL preR post =>
    if t < tSplit then
      if !preL.timeCone.containsAt t p then
        if !preR.timeCone.containsAt t p then (false, 1)
        else
          let (r, v) := preR.query env t p
          (r, v + 1)
      else
        let (r1, v1) := preL.query env t p
        if r1 then (true, v1 + 1)
        else if !preR.timeCone.containsAt t p then (false, v1 + 1)
        else
          let (r2, v2) := preR.query env t p
          (r2, v1 + v2 + 1)
    else
      let (r, v) := post.query env (t - tSplit) p
      (r, v + 1)

/-- Kernel validity invariant guaranteeing causal soundness of every node. -/
def Valid {high : Bool} : IExpr high → Prop
  | .empty => True
  | .dag _ => True
  | .carrier c frames =>
      ∀ (s : Nat) (hs : s < frames.size),
        maskConfig frames[s] = evolve (rasterRule high) s (maskConfig c.carrier.seed)
  | .trans _ e => e.Valid
  | .sym _ e => e.Valid
  | .advance _ e => e.Valid
  | .par a b => a.Valid ∧ b.Valid ∧ a.timeCone.disjointForever b.timeCone = true
  | .array1D ax n step phaseStep base =>
      base.Valid ∧ (ConeBox.arrayAdmit ax n step phaseStep base.timeCone.globalCone).isSome = true
  | .cond _ tE fE => tE.Valid ∧ fE.Valid
  | .localEvent init dur frames preBox post =>
      post.Valid ∧
      frames.size = dur ∧
      (∀ (s : Nat) (hs : s < frames.size),
        maskConfig frames[s] = evolve (rasterRule high) s (maskConfig init)) ∧
      (∀ s < dur, ∀ p, evolve (rasterRule high) s (maskConfig init) p = true →
        preBox.containsAt s p = true) ∧
      (∀ env, post.eval env = evolve (rasterRule high) dur (maskConfig init))
  | .splitAt tSplit preL preR post =>
      preL.Valid ∧ preR.Valid ∧ post.Valid ∧
      TimeCone.safeAtLeast tSplit preL.timeCone preR.timeCone = true ∧
      (∀ env, post.eval env =
        merge (evolve (rasterRule high) tSplit (preL.eval env))
              (evolve (rasterRule high) tSplit (preR.eval env)))

/-- Every valid `IExpr` stays inside its `TimeCone` for ALL external environments and ALL ticks `t ∈ ℕ`. -/
theorem valid_inTimeCone {high : Bool} {e : IExpr high} (hv : e.Valid) (env : Nat → Bool) :
    TimeCone.InTimeCone (rasterRule high) e.timeCone (e.eval env) := by
  induction e with
  | empty => exact TimeCone.inTimeCone_empty (quiet high)
  | dag A =>
    exact TimeCone.inTimeCone_ofBox (quiet high) (A.inCone env)
  | carrier c frames =>
    exact TimeCone.inTimeCone_ofBox (quiet high) c.inCone
  | trans d e ih =>
    exact TimeCone.inTimeCone_translate d (ih hv)
  | sym f e ih =>
    exact TimeCone.inTimeCone_transform f (ih hv)
  | advance dt e ih =>
    exact TimeCone.inTimeCone_advance dt (ih hv)
  | par a b iha ihb =>
    rcases hv with ⟨hva,hvb,hdisj⟩
    exact (TimeCone.disjointForever_sound (quiet high) (iha hva) (ihb hvb) hdisj).2.2
  | array1D ax n step phaseStep base ih =>
    rcases hv with ⟨hvb,hadm⟩
    unfold timeCone eval
    cases hres : ConeBox.arrayAdmit ax n step phaseStep base.timeCone.globalCone with
    | none => rw [hres] at hadm; contradiction
    | some B =>
      have hG := TimeCone.inTimeCone_globalCone (quiet high) (ih hvb)
      exact TimeCone.inTimeCone_ofBox (quiet high)
        (ConeBox.arrayAdmit_sound (quiet high) ax n step phaseStep hG hres).2
  | cond v tE fE iht ihf =>
    rcases hv with ⟨hvt,hvf⟩
    unfold eval timeCone
    cases env v
    · exact TimeCone.inTimeCone_union_right (ihf hvf)
    · exact TimeCone.inTimeCone_union_left (iht hvt)
  | localEvent init dur frames preBox post ih =>
    rcases hv with ⟨hvp,_,_,hpre,hlink⟩
    apply TimeCone.inTimeCone_spliceAt dur _ (ih hvp) (hlink env).symm
    intro s hs p hp
    have hc := hpre s hs p hp
    have hne : preBox.isEmpty = false := ((ConeBox.containsAt_iff preBox s p).mp hc).1
    change (if preBox.isEmpty then TimeCone.empty else ⟨[], [preBox]⟩).containsAt s p = true
    rw [hne,if_neg (by decide),TimeCone.containsAt_iff]
    exact ⟨preBox, List.Mem.head _, hc⟩
  | splitAt tSplit preL preR post ihl ihr ihp =>
    rcases hv with ⟨hvl,hvr,hvp,hsafe,hlink⟩
    have hse := TimeCone.safeAtLeast_sound (quiet high) (ihl hvl) (ihr hvr) hsafe
    unfold eval timeCone
    apply TimeCone.inTimeCone_spliceAt tSplit _ (ihp hvp)
      (by rw [hse.2 tSplit (Nat.le_refl tSplit),hlink env])
    intro s hs p hp
    rw [hse.2 s (Nat.le_of_lt hs),merge,Bool.or_eq_true] at hp
    rw [TimeCone.containsAt_union,Bool.or_eq_true]
    rcases hp with h1 | h2
    · exact Or.inl (ihl hvl s p h1)
    · exact Or.inr (ihr hvr s p h2)

/-- Master query exactness theorem: for EVERY valid `IExpr`, EVERY environment `env`,
    EVERY tick `t ∈ ℕ`, and EVERY point `p ∈ ℤ²`, `query` matches exact infinite-plane
    evolution! -/
theorem query_exact {high : Bool} {e : IExpr high} (hv : e.Valid) (env : Nat → Bool)
    (t : Nat) (p : Point) :
    (e.query env t p).1 = evolve (rasterRule high) t (e.eval env) p := by
  induction e generalizing t p with
  | empty =>
    simp [query,eval,steady (rasterRule high) emptyConfig (step_empty _ (quiet high)) t,emptyConfig]
  | dag A =>
    simp [query,eval,AdmittedDAG.queryPoint_exact]
  | carrier c frames =>
    unfold query eval
    by_cases hc : c.coneBox.containsAt t p = true
    · simp only [hc,Bool.not_true,Bool.false_eq_true,ite_false]
      exact DynPlaced.queryWithFrames_exact (quiet high) frames c hv t p
    · have hcf : c.coneBox.containsAt t p = false := Bool.eq_false_iff.mpr hc
      simp only [hcf,Bool.not_false,ite_true]
      exact (ConeBox.containsAt_false_not_live (quiet high) c.inCone t p hcf).symm
  | trans d e ih =>
    unfold query eval
    dsimp only
    rw [ih hv t (sub p d),evolve_shift,shift]
  | sym f e ih =>
    unfold query eval
    dsimp only
    rw [ih hv t (f.read p),evolve_reindex (rasterRule high) f.read (frameRead_add f) (frameRead_moore f)]
    rfl
  | advance dt e ih =>
    unfold query eval
    dsimp only
    rw [ih hv (dt + t) p,evolve_add]
  | par a b iha ihb =>
    rcases hv with ⟨hva,hvb,hdisj⟩
    have ha := valid_inTimeCone hva env
    have hb := valid_inTimeCone hvb env
    have hev := (TimeCone.disjointForever_sound (quiet high) ha hb hdisj).2.1 t
    unfold query eval
    rw [hev,merge]
    by_cases hca : a.timeCone.containsAt t p = true
    · simp only [hca,Bool.not_true,Bool.false_eq_true,ite_false]
      rw [iha hva t p]
      cases evolve (rasterRule high) t (a.eval env) p
      · simp only [Bool.false_eq_true,ite_false,Bool.false_or]
        by_cases hcb : b.timeCone.containsAt t p = true
        · simp only [hcb,Bool.not_true,Bool.false_eq_true,ite_false]
          exact ihb hvb t p
        · have hcbf : b.timeCone.containsAt t p = false := Bool.eq_false_iff.mpr hcb
          simp only [hcbf,Bool.not_false,ite_true]
          exact (TimeCone.containsAt_false_not_live hb t p hcbf).symm
      · simp
    · have hcaf : a.timeCone.containsAt t p = false := Bool.eq_false_iff.mpr hca
      have haf : evolve (rasterRule high) t (a.eval env) p = false :=
        TimeCone.containsAt_false_not_live ha t p hcaf
      simp only [hcaf,Bool.not_false,ite_true,haf,Bool.false_or]
      by_cases hcb : b.timeCone.containsAt t p = true
      · simp only [hcb,Bool.not_true,Bool.false_eq_true,ite_false]
        exact ihb hvb t p
      · have hcbf : b.timeCone.containsAt t p = false := Bool.eq_false_iff.mpr hcb
        simp only [hcbf,Bool.not_false,ite_true]
        exact (TimeCone.containsAt_false_not_live hb t p hcbf).symm
  | array1D ax n step phaseStep base ih =>
    rcases hv with ⟨hvb,hadm⟩
    cases hres : ConeBox.arrayAdmit ax n step phaseStep base.timeCone.globalCone with
    | none => rw [hres] at hadm; contradiction
    | some B =>
      have hG := TimeCone.inTimeCone_globalCone (quiet high) (valid_inTimeCone hvb env)
      have hinv := ConeBox.arrayInvertIndex_exact (quiet high) ax n step phaseStep hG hres t p
      unfold query eval
      dsimp only
      rw [hinv]
      cases hidx : ConeBox.arrayInvertIndex ax n step phaseStep base.timeCone.globalCone t p with
      | none => rfl
      | some k =>
        dsimp only
        rw [ih hvb (k * phaseStep + t) (sub p ((k : Int) * step.1, (k : Int) * step.2)),
            evolve_shift,shift]
  | cond v tE fE iht ihf =>
    rcases hv with ⟨hvt,hvf⟩
    unfold query eval
    cases env v
    · simp only [Bool.false_eq_true,ite_false]; exact ihf hvf t p
    · simp only [ite_true]; exact iht hvt t p
  | localEvent init dur frames preBox post ih =>
    rcases hv with ⟨hvp,hsz,hfr,hpre,hlink⟩
    unfold query eval
    by_cases ht : t < dur
    · rw [if_pos ht]
      by_cases hc : preBox.containsAt t p = true
      · simp only [hc,Bool.not_true,Bool.false_eq_true,ite_false]
        have hlt : t < frames.size := by omega
        rw [dif_pos hlt]
        have hfe := hfr t hlt
        exact congrFun hfe p
      · have hcf : preBox.containsAt t p = false := Bool.eq_false_iff.mpr hc
        simp only [hcf,Bool.not_false,ite_true]
        apply Eq.symm; apply Bool.eq_false_iff.mpr
        intro hp; have := hpre t ht p hp; rw [hcf] at this; contradiction
    · rw [if_neg ht]
      dsimp only
      rw [ih hvp (t - dur) p,hlink env,← evolve_add,show dur + (t - dur) = t by omega]
  | splitAt tSplit preL preR post ihl ihr ihp =>
    rcases hv with ⟨hvl,hvr,hvp,hsafe,hlink⟩
    have hl := valid_inTimeCone hvl env
    have hr := valid_inTimeCone hvr env
    have hse := TimeCone.safeAtLeast_sound (quiet high) hl hr hsafe
    unfold query eval
    by_cases ht : t < tSplit
    · rw [if_pos ht,hse.2 t (Nat.le_of_lt ht),merge]
      by_cases hcl : preL.timeCone.containsAt t p = true
      · simp only [hcl,Bool.not_true,Bool.false_eq_true,ite_false]
        rw [ihl hvl t p]
        cases evolve (rasterRule high) t (preL.eval env) p
        · simp only [Bool.false_eq_true,ite_false,Bool.false_or]
          by_cases hcr : preR.timeCone.containsAt t p = true
          · simp only [hcr,Bool.not_true,Bool.false_eq_true,ite_false]
            exact ihr hvr t p
          · have hcrf : preR.timeCone.containsAt t p = false := Bool.eq_false_iff.mpr hcr
            simp only [hcrf,Bool.not_false,ite_true]
            exact (TimeCone.containsAt_false_not_live hr t p hcrf).symm
        · simp
      · have hclf : preL.timeCone.containsAt t p = false := Bool.eq_false_iff.mpr hcl
        have hlf : evolve (rasterRule high) t (preL.eval env) p = false :=
          TimeCone.containsAt_false_not_live hl t p hclf
        simp only [hclf,Bool.not_false,ite_true,hlf,Bool.false_or]
        by_cases hcr : preR.timeCone.containsAt t p = true
        · simp only [hcr,Bool.not_true,Bool.false_eq_true,ite_false]
          exact ihr hvr t p
        · have hcrf : preR.timeCone.containsAt t p = false := Bool.eq_false_iff.mpr hcr
          simp only [hcrf,Bool.not_false,ite_true]
          exact (TimeCone.containsAt_false_not_live hr t p hcrf).symm
    · rw [if_neg ht]
      dsimp only
      rw [ihp hvp (t - tSplit) p,hlink env,← hse.2 tSplit (Nat.le_refl tSplit),
          ← evolve_add,show tSplit + (t - tSplit) = t by omega]

/-- Finite window query over `[x0, x0 + w) × [y0, y0 + h)` with total `nodeVisits`. -/
private def queryRowLoop {high : Bool} (e : IExpr high) (env : Nat → Bool) (t : Nat)
    (x0 y : Int) : Nat → Mask × Nat → Mask × Nat
  | 0, acc => acc
  | w + 1, (m, visits) =>
    let p : Point := (x0 + (w : Int), y)
    let (bit, v) := e.query env t p
    let m' := if bit then m.insert p else m
    queryRowLoop e env t x0 y w (m', visits + v)

private theorem queryRowLoop_mem {high : Bool} {e : IExpr high} (hv : e.Valid)
    (env : Nat → Bool) (t : Nat) (x0 y : Int) (w : Nat) (m : Mask) (visits : Nat) (p : Point) :
    p ∈ (queryRowLoop e env t x0 y w (m, visits)).1 ↔
      p ∈ m ∨ (p.2 = y ∧ x0 ≤ p.1 ∧ p.1 < x0 + (w : Int) ∧
        evolve (rasterRule high) t (e.eval env) p = true) := by
  induction w generalizing m visits with
  | zero =>
    simp only [queryRowLoop,Int.natCast_zero,Int.add_zero]
    constructor
    · intro h; exact Or.inl h
    · rintro (h | ⟨_,h1,h2,_⟩)
      · exact h
      · omega
  | succ w ih =>
    unfold queryRowLoop
    dsimp only
    rw [ih]
    have hq := query_exact hv env t (x0 + (w : Int), y)
    constructor
    · rintro (hins | ⟨hy,hx1,hx2,hlive⟩)
      · by_cases hb : (e.query env t (x0 + (w : Int), y)).1 = true
        · rw [if_pos hb] at hins
          rw [Std.TreeSet.mem_insert,Std.compare_eq_iff_eq] at hins
          rcases hins with heq | hm
          · subst heq
            right
            rw [hq] at hb
            exact ⟨rfl,by omega,by omega,hb⟩
          · exact Or.inl hm
        · rw [if_neg hb] at hins
          exact Or.inl hins
      · exact Or.inr ⟨hy,hx1,by omega,hlive⟩
    · rintro (hm | ⟨hy,hx1,hx2,hlive⟩)
      · left
        by_cases hb : (e.query env t (x0 + (w : Int), y)).1 = true
        · rw [if_pos hb,Std.TreeSet.mem_insert]; exact Or.inr hm
        · rw [if_neg hb]; exact hm
      · by_cases hlt : p.1 < x0 + (w : Int)
        · exact Or.inr ⟨hy,hx1,hlt,hlive⟩
        · have hpEq : p = (x0 + (w : Int), y) := by apply Prod.ext <;> omega
          subst hpEq
          left
          have hb : (e.query env t (x0 + (w : Int), y)).1 = true := by rw [hq]; exact hlive
          rw [if_pos hb,Std.TreeSet.mem_insert,Std.compare_eq_iff_eq]
          exact Or.inl rfl

private def queryWinLoop {high : Bool} (e : IExpr high) (env : Nat → Bool) (t : Nat)
    (x0 y0 : Int) (w : Nat) : Nat → Mask × Nat → Mask × Nat
  | 0, acc => acc
  | h + 1, acc =>
    let acc' := queryRowLoop e env t x0 (y0 + (h : Int)) w acc
    queryWinLoop e env t x0 y0 w h acc'

private theorem queryWinLoop_mem {high : Bool} {e : IExpr high} (hv : e.Valid)
    (env : Nat → Bool) (t : Nat) (x0 y0 : Int) (w h : Nat) (m : Mask) (visits : Nat) (p : Point) :
    p ∈ (queryWinLoop e env t x0 y0 w h (m, visits)).1 ↔
      p ∈ m ∨ (x0 ≤ p.1 ∧ p.1 < x0 + (w : Int) ∧ y0 ≤ p.2 ∧ p.2 < y0 + (h : Int) ∧
        evolve (rasterRule high) t (e.eval env) p = true) := by
  induction h generalizing m visits with
  | zero =>
    simp only [queryWinLoop,Int.natCast_zero,Int.add_zero]
    constructor
    · intro h; exact Or.inl h
    · rintro (h | ⟨_,_,h1,h2,_⟩)
      · exact h
      · omega
  | succ h ih =>
    unfold queryWinLoop
    dsimp only
    rw [ih,queryRowLoop_mem hv]
    constructor
    · rintro ((hm | ⟨hy,hx1,hx2,hlive⟩) | ⟨hx1,hx2,hy1,hy2,hlive⟩)
      · exact Or.inl hm
      · exact Or.inr ⟨hx1,hx2,by omega,by omega,hlive⟩
      · exact Or.inr ⟨hx1,hx2,hy1,by omega,hlive⟩
    · rintro (hm | ⟨hx1,hx2,hy1,hy2,hlive⟩)
      · exact Or.inl (Or.inl hm)
      · by_cases hlt : p.2 < y0 + (h : Int)
        · exact Or.inr ⟨hx1,hx2,hy1,hlt,hlive⟩
        · exact Or.inl (Or.inr ⟨by omega,hx1,hx2,hlive⟩)

def queryWindow {high : Bool} (e : IExpr high) (env : Nat → Bool) (t : Nat)
    (x0 y0 : Int) (w h : Nat) : Mask × Nat :=
  queryWinLoop e env t x0 y0 w h (maskEmpty, 0)

theorem queryWindow_exact {high : Bool} {e : IExpr high} (hv : e.Valid)
    (env : Nat → Bool) (t : Nat) (x0 y0 : Int) (w h : Nat) (p : Point) :
    maskConfig (e.queryWindow env t x0 y0 w h).1 p = true ↔
      (x0 ≤ p.1 ∧ p.1 < x0 + (w : Int) ∧ y0 ≤ p.2 ∧ p.2 < y0 + (h : Int) ∧
        evolve (rasterRule high) t (e.eval env) p = true) := by
  unfold queryWindow
  change p ∈ (queryWinLoop e env t x0 y0 w h (maskEmpty, 0)).1 ↔ _
  rw [queryWinLoop_mem hv]
  simp only [mem_maskEmpty,false_or]

/-- When `e.timeCone.windowAt t = some (x0, y0, w, h)`, `queryWindow` captures 100%
    of ALL live cells on the ENTIRE infinite plane! -/
theorem queryWindow_full_exact {high : Bool} {e : IExpr high} (hv : e.Valid)
    (env : Nat → Bool) (t : Nat) {x0 y0 : Int} {w h : Nat}
    (hwin : e.timeCone.windowAt t = some (x0, y0, w, h)) :
    maskConfig (e.queryWindow env t x0 y0 w h).1 = evolve (rasterRule high) t (e.eval env) := by
  funext p
  apply Bool.eq_iff_iff.mpr
  rw [queryWindow_exact hv env t x0 y0 w h p]
  constructor
  · exact fun h => h.2.2.2.2
  · intro hp
    have hc := valid_inTimeCone hv env t p hp
    obtain ⟨x0',y0',w',h',hw',hx1,hx2,hy1,hy2⟩ := TimeCone.windowAt_covers hc
    rw [hwin] at hw'
    injection hw' with hEq
    have h1 : x0' = x0 := by cases hEq; rfl
    have h2 : y0' = y0 := by cases hEq; rfl
    have h3 : w' = w := by cases hEq; rfl
    have h4 : h' = h := by cases hEq; rfl
    subst h1; subst h2; subst h3; subst h4
    exact ⟨hx1,hx2,hy1,hy2,hp⟩

/-- Environment-independence test: when `isClosed = true`, `eval env` is independent of `env`. -/
def isClosed {high : Bool} : IExpr high → Bool
  | .empty => true
  | .dag A => A.dag.vars.isEmpty
  | .carrier _ _ => true
  | .trans _ e => e.isClosed
  | .sym _ e => e.isClosed
  | .advance _ e => e.isClosed
  | .par a b => a.isClosed && b.isClosed
  | .array1D _ _ _ _ base => base.isClosed
  | .cond _ _ _ => false
  | .localEvent _ _ _ _ _ => true
  | .splitAt _ preL preR _ => preL.isClosed && preR.isClosed

theorem eval_eq_of_isClosed {high : Bool} {e : IExpr high} (hc : e.isClosed = true)
    (env1 env2 : Nat → Bool) : e.eval env1 = e.eval env2 := by
  induction e with
  | empty => rfl
  | dag A =>
    unfold isClosed at hc
    unfold eval AdmittedDAG.eval
    apply PlanarDAG.eval_congr_vars
    intro v hv
    have hnil : A.dag.vars = [] := List.isEmpty_iff.mp hc
    rw [hnil] at hv; simp at hv
  | carrier _ _ => rfl
  | trans d e ih => exact congrArg (shift d) (ih hc)
  | sym f e ih => exact congrArg (· ∘ f.read) (ih hc)
  | advance dt e ih => exact congrArg (evolve (rasterRule high) dt) (ih hc)
  | par a b iha ihb =>
    simp only [isClosed,Bool.and_eq_true] at hc
    unfold eval
    exact congr (congrArg merge (iha hc.1)) (ihb hc.2)
  | array1D _ n step phaseStep base ih =>
    exact congrArg (arrayConfig (rasterRule high) n step phaseStep) (ih hc)
  | cond _ _ _ => simp [isClosed] at hc
  | localEvent _ _ _ _ _ => rfl
  | splitAt _ preL preR _ ihl ihr _ =>
    simp only [isClosed,Bool.and_eq_true] at hc
    unfold eval
    exact congr (congrArg merge (ihl hc.1)) (ihr hc.2)

end IExpr

/-! ### Certified Composable Expressions (`ValidIExpr`) & Smart Constructors -/

/-- Certified composable interacting 2D expression: pairs an `IExpr` with its
    erased kernel proof of `IExpr.Valid`. Closed under `trans`, `sym`, `advance`,
    `par`, `array1D`, `binaryDouble`, `cond`, AND interacting `bowtie` (`A ⋈ B`)! -/
structure ValidIExpr (high : Bool) where
  expr : IExpr high
  valid : expr.Valid

namespace ValidIExpr

def eval {high : Bool} (e : ValidIExpr high) (env : Nat → Bool) : Config := e.expr.eval env
def timeCone {high : Bool} (e : ValidIExpr high) : TimeCone := e.expr.timeCone
def nodeCount {high : Bool} (e : ValidIExpr high) : Nat := e.expr.nodeCount
def query {high : Bool} (e : ValidIExpr high) (env : Nat → Bool) (t : Nat) (p : Point) : Bool × Nat :=
  e.expr.query env t p
def queryWindow {high : Bool} (e : ValidIExpr high) (env : Nat → Bool) (t : Nat)
    (x0 y0 : Int) (w h : Nat) : Mask × Nat :=
  e.expr.queryWindow env t x0 y0 w h

theorem inTimeCone {high : Bool} (e : ValidIExpr high) (env : Nat → Bool) :
    TimeCone.InTimeCone (rasterRule high) e.timeCone (e.eval env) :=
  IExpr.valid_inTimeCone e.valid env

theorem query_exact {high : Bool} (e : ValidIExpr high) (env : Nat → Bool) (t : Nat) (p : Point) :
    (e.query env t p).1 = evolve (rasterRule high) t (e.eval env) p :=
  IExpr.query_exact e.valid env t p

theorem queryWindow_exact {high : Bool} (e : ValidIExpr high) (env : Nat → Bool) (t : Nat)
    (x0 y0 : Int) (w h : Nat) (p : Point) :
    maskConfig (e.queryWindow env t x0 y0 w h).1 p = true ↔
      (x0 ≤ p.1 ∧ p.1 < x0 + (w : Int) ∧ y0 ≤ p.2 ∧ p.2 < y0 + (h : Int) ∧
        evolve (rasterRule high) t (e.eval env) p = true) :=
  IExpr.queryWindow_exact e.valid env t x0 y0 w h p

/-- Direct bridge to Round 2's `PlanarResidual.CertifiedTile` (zero defects at all ticks
    on EVERY adaptive `Mesh` with arbitrary `stepDur : Nat → Nat`). -/
def toCertifiedTile {high : Bool} (e : ValidIExpr high) (env : Nat → Bool) (stepDur : Nat → Nat) :
    CertifiedTile ⟨rasterRule high, stepDur⟩ where
  trace := fun z =>
    (e.query env ((Mesh.mk (rasterRule high) stepDur).time z.1) z.2).1
  defects := fun _ => maskEmpty
  exact := by
    have hlayer (k : Nat) :
        CVLab.layer (fun z =>
          (e.query env ((Mesh.mk (rasterRule high) stepDur).time z.1) z.2).1) k =
        evolve (rasterRule high) ((Mesh.mk (rasterRule high) stepDur).time k) (e.eval env) := by
      funext p
      exact e.query_exact env ((Mesh.mk (rasterRule high) stepDur).time k) p
    intro n p
    have hfire : (Mesh.mk (rasterRule high) stepDur).fire n
        (CVLab.layer (fun z =>
          (e.query env ((Mesh.mk (rasterRule high) stepDur).time z.1) z.2).1) n) p =
        CVLab.layer (fun z =>
          (e.query env ((Mesh.mk (rasterRule high) stepDur).time z.1) z.2).1) (n + 1) p := by
      rw [hlayer n,hlayer (n + 1),Mesh.fire,← evolve_add]
      rfl
    simp [mem_maskEmpty,defect,hfire,CVLab.layer]

def empty (high : Bool) : ValidIExpr high := ⟨.empty, trivial⟩

def ofDAG {high : Bool} (A : AdmittedDAG high) : ValidIExpr high := ⟨.dag A, trivial⟩

def ofCarrier {high : Bool} (c : DynPlaced (rasterRule high)) : ValidIExpr high :=
  let fr := c.buildPhaseFrames (quiet high)
  ⟨.carrier c fr.1, fr.2⟩

def trans {high : Bool} (d : Point) (e : ValidIExpr high) : ValidIExpr high :=
  ⟨.trans d e.expr, e.valid⟩

def sym {high : Bool} (f : Frame) (e : ValidIExpr high) : ValidIExpr high :=
  ⟨.sym f e.expr, e.valid⟩

def advance {high : Bool} (dt : Nat) (e : ValidIExpr high) : ValidIExpr high :=
  ⟨.advance dt e.expr, e.valid⟩

def cond {high : Bool} (v : Nat) (tE fE : ValidIExpr high) : ValidIExpr high :=
  ⟨.cond v tE.expr fE.expr, ⟨tE.valid, fE.valid⟩⟩

def gated {high : Bool} (v : Nat) (e : ValidIExpr high) : ValidIExpr high :=
  cond v e (empty high)

def par? {high : Bool} (a b : ValidIExpr high) : Option (ValidIExpr high) :=
  if h : a.timeCone.disjointForever b.timeCone = true then
    some ⟨.par a.expr b.expr, ⟨a.valid, b.valid, h⟩⟩
  else none

def array1D? {high : Bool} (ax : ConeAxis) (n : Nat) (step : Point) (phaseStep : Nat)
    (base : ValidIExpr high) : Option (ValidIExpr high) :=
  if h : (ConeBox.arrayAdmit ax n step phaseStep base.timeCone.globalCone).isSome = true then
    some ⟨.array1D ax n step phaseStep base.expr, ⟨base.valid, h⟩⟩
  else none

/-- Binary-doubling constructor building `2^depth` shared copies in `O(depth)` nodes! -/
def binaryDouble? {high : Bool} (step : Point) : Nat → ValidIExpr high → Option (ValidIExpr high)
  | 0, cur => some cur
  | d + 1, cur =>
    match par? cur (trans step cur) with
    | none => none
    | some nxt => binaryDouble? (2 * step.1, 2 * step.2) d nxt

/-- Symbolic advance normalization: pushes `dt` past settled `localEvent` and `splitAt`
    stages in O(1), exposing Stage-1's settled emergent `par`-tree directly for Stage-2
    factorization WITHOUT re-evolving Stage-1 history! -/
private def advanceNormAux {high : Bool} : (dt : Nat) → (e : IExpr high) → e.Valid →
    { r : ValidIExpr high // ∀ env, r.eval env = evolve (rasterRule high) dt (e.eval env) }
  | 0, e, hv => ⟨⟨e, hv⟩, fun _ => rfl⟩
  | dt, .empty, _ =>
    ⟨empty high, fun _ => (steady (rasterRule high) emptyConfig (step_empty _ (quiet high)) dt).symm⟩
  | dt, .dag A, _ =>
    ⟨ofDAG (A.stepSymbolic dt), fun env => AdmittedDAG.eval_stepSymbolic dt A env⟩
  | dt, .carrier c frames, hfr =>
    ⟨⟨.carrier (c.jumpTicks dt) frames, hfr⟩,
      fun _ => (DynPlaced.eval_jumpTicks c dt).symm⟩
  | dt, .trans d e, hv =>
    let r := advanceNormAux dt e hv
    ⟨trans d r.1, fun env => by
      change shift d (r.1.eval env) = evolve (rasterRule high) dt (shift d (e.eval env))
      rw [r.2 env,evolve_shift]⟩
  | dt, .sym f e, hv =>
    let r := advanceNormAux dt e hv
    ⟨sym f r.1, fun env => by
      change (r.1.eval env) ∘ f.read = evolve (rasterRule high) dt ((e.eval env) ∘ f.read)
      rw [r.2 env,evolve_reindex (rasterRule high) f.read (frameRead_add f) (frameRead_moore f)]⟩
  | dt, .advance dt0 e, hv =>
    let r := advanceNormAux (dt0 + dt) e hv
    ⟨r.1, fun env => by
      rw [r.2 env,evolve_add]; rfl⟩
  | dt, .par a b, ⟨hva,hvb,hdisj⟩ =>
    let ra := advanceNormAux dt a hva
    let rb := advanceNormAux dt b hvb
    if h : ra.1.timeCone.disjointForever rb.1.timeCone = true then
      ⟨⟨.par ra.1.expr rb.1.expr, ⟨ra.1.valid, rb.1.valid, h⟩⟩, fun env => by
        have hev := (TimeCone.disjointForever_sound (quiet high) (IExpr.valid_inTimeCone hva env)
          (IExpr.valid_inTimeCone hvb env) hdisj).2.1 dt
        change merge (ra.1.eval env) (rb.1.eval env) = evolve (rasterRule high) dt (merge (a.eval env) (b.eval env))
        rw [ra.2 env,rb.2 env,hev]⟩
    else
      ⟨advance dt ⟨.par a b, ⟨hva,hvb,hdisj⟩⟩, fun _ => rfl⟩
  | dt, .cond v tE fE, ⟨hvt,hvf⟩ =>
    let rt := advanceNormAux dt tE hvt
    let rf := advanceNormAux dt fE hvf
    ⟨cond v rt.1 rf.1, fun env => by
      change (if env v then rt.1.eval env else rf.1.eval env) =
        evolve (rasterRule high) dt (if env v then tE.eval env else fE.eval env)
      cases env v <;> simp [rt.2 env,rf.2 env]⟩
  | dt, .localEvent init dur frames preBox post, hv =>
    if hle : dur ≤ dt then
      let r := advanceNormAux (dt - dur) post hv.1
      ⟨r.1, fun env => by
        rw [r.2 env,hv.2.2.2.2 env,← evolve_add,show dur + (dt - dur) = dt by omega]; rfl⟩
    else
      ⟨advance dt ⟨.localEvent init dur frames preBox post, hv⟩, fun _ => rfl⟩
  | dt, .splitAt tSplit preL preR post, hv =>
    if hle : tSplit ≤ dt then
      let r := advanceNormAux (dt - tSplit) post hv.2.2.1
      ⟨r.1, fun env => by
        have hse := TimeCone.safeAtLeast_sound (quiet high)
          (IExpr.valid_inTimeCone hv.1 env) (IExpr.valid_inTimeCone hv.2.1 env) hv.2.2.2.1
        rw [r.2 env,hv.2.2.2.2 env,← hse.2 tSplit (Nat.le_refl tSplit),
            ← evolve_add,show tSplit + (dt - tSplit) = dt by omega]; rfl⟩
    else
      ⟨advance dt ⟨.splitAt tSplit preL preR post, hv⟩, fun _ => rfl⟩
  | dt, .array1D ax n step phaseStep base, hv =>
    ⟨advance dt ⟨.array1D ax n step phaseStep base, hv⟩, fun _ => rfl⟩

def advanceNorm {high : Bool} (dt : Nat) (e : ValidIExpr high) :
    { r : ValidIExpr high // ∀ env, r.eval env = evolve (rasterRule high) dt (e.eval env) } :=
  advanceNormAux dt e.expr e.valid

/-! ### Explicit Cost & Activity Accounting for `bowtie` (`A ⋈ B`) -/

structure BowtieConfig where
  maxPeriod : Nat := 16
  maxSettleTicks : Nat := 160
  settleChunk : Nat := 16
  maxBoxDim : Nat := 220
  maxCondVars : Nat := 6
  maxArraySlice : Nat := 8
  maxFuel : Nat := 24

structure BowtieStats where
  unexpandedBgNodes : Nat := 0
  skippedTicks : Nat := 0
  simulatedTicks : Nat := 0
  simulatedCells : Nat := 0
  localRuleProbes : Nat := 0
  condBranches : Nat := 0
  arraySplits : Nat := 0
  secondaryFeedbacks : Nat := 0

def BowtieStats.add (a b : BowtieStats) : BowtieStats where
  unexpandedBgNodes := a.unexpandedBgNodes + b.unexpandedBgNodes
  skippedTicks := a.skippedTicks + b.skippedTicks
  simulatedTicks := a.simulatedTicks + b.simulatedTicks
  simulatedCells := max a.simulatedCells b.simulatedCells
  localRuleProbes := a.localRuleProbes + b.localRuleProbes
  condBranches := a.condBranches + b.condBranches
  arraySplits := a.arraySplits + b.arraySplits
  secondaryFeedbacks := a.secondaryFeedbacks + b.secondaryFeedbacks

/-! ### Automatic Background Factorization & Surgical $O(\log n)$ `array1D` Splitting -/

private def evalOpt {high : Bool} (o : Option (ValidIExpr high)) (env : Nat → Bool) : Config :=
  match o with
  | none => emptyConfig
  | some e => e.eval env

private def tcOpt {high : Bool} (o : Option (ValidIExpr high)) : TimeCone :=
  match o with
  | none => TimeCone.empty
  | some e => e.timeCone

private theorem inTimeCone_opt {high : Bool} (o : Option (ValidIExpr high)) (env : Nat → Bool) :
    TimeCone.InTimeCone (rasterRule high) (tcOpt o) (evalOpt o env) := by
  cases o with
  | none => exact TimeCone.inTimeCone_empty (quiet high)
  | some e => exact e.inTimeCone env

private def parOpt {high : Bool} (a b : Option (ValidIExpr high)) :
    Option (Option (ValidIExpr high)) :=
  match a, b with
  | none, y => some y
  | x, none => some x
  | some ea, some eb => (par? ea eb).map some

private theorem parOpt_eval {high : Bool} {a b r : Option (ValidIExpr high)}
    (h : parOpt a b = some r) (env : Nat → Bool) :
    evalOpt r env = merge (evalOpt a env) (evalOpt b env) := by
  cases a <;> cases b
  · injection h with hEq; subst hEq; funext p; simp [evalOpt,merge,emptyConfig]
  · injection h with hEq; subst hEq; funext p; simp [evalOpt,merge,emptyConfig]
  · injection h with hEq; subst hEq; funext p; simp [evalOpt,merge,emptyConfig]
  · rename_i ea eb
    dsimp only [parOpt,par?] at h
    split at h
    · dsimp only [Option.map] at h
      injection h with hEq; subst hEq; rfl
    · dsimp only [Option.map] at h; contradiction

private structure FactorRes (high : Bool) (X : ValidIExpr high) where
  bg : Option (ValidIExpr high)
  act : Option (ValidIExpr high)
  stats : BowtieStats
  heval : ∀ env, X.eval env = merge (evalOpt bg env) (evalOpt act env)

private def shiftAdvanceExpr {high : Bool} (lo : Nat) (step : Point) (phaseStep : Nat)
    (base : ValidIExpr high) : ValidIExpr high :=
  let a := if lo * phaseStep == 0 then base else advance (lo * phaseStep) base
  if lo == 0 then a else trans ((lo : Int) * step.1, (lo : Int) * step.2) a

private theorem shiftAdvanceExpr_eval {high : Bool} (lo : Nat) (step : Point) (phaseStep : Nat)
    (base : ValidIExpr high) (env : Nat → Bool) :
    (shiftAdvanceExpr lo step phaseStep base).eval env =
      shift ((lo : Int) * step.1, (lo : Int) * step.2)
        (evolve (rasterRule high) (lo * phaseStep) (base.eval env)) := by
  unfold shiftAdvanceExpr
  have ha : (if lo * phaseStep == 0 then base else advance (lo * phaseStep) base).eval env =
      evolve (rasterRule high) (lo * phaseStep) (base.eval env) := by
    by_cases h0 : (lo * phaseStep == 0) = true
    · rw [if_pos h0]
      have hmul : lo * phaseStep = 0 := beq_iff_eq.mp h0
      rw [hmul]; rfl
    · rw [if_neg h0]; rfl
  by_cases hlo : (lo == 0) = true
  · rw [if_pos hlo,ha]
    have h0 : lo = 0 := beq_iff_eq.mp hlo
    subst h0
    funext p; simp [shift,sub]
  · rw [if_neg hlo]
    change shift ((lo : Int) * step.1, (lo : Int) * step.2)
      ((if lo * phaseStep == 0 then base else advance (lo * phaseStep) base).eval env) = _
    rw [ha]

private def arraySliceExpr {high : Bool} (ax : ConeAxis) (lo len : Nat) (step : Point)
    (phaseStep : Nat) (base : ValidIExpr high) : Option (ValidIExpr high) :=
  if len == 0 then some (empty high)
  else
    let bShift := shiftAdvanceExpr lo step phaseStep base
    array1D? ax len step phaseStep bShift

private theorem arraySliceExpr_eval {high : Bool} {ax : ConeAxis} {lo len : Nat}
    {step : Point} {phaseStep : Nat} {base res : ValidIExpr high}
    (h : arraySliceExpr ax lo len step phaseStep base = some res) (env : Nat → Bool) :
    res.eval env = arrayConfig (rasterRule high) len step phaseStep
      (shift ((lo : Int) * step.1, (lo : Int) * step.2) (evolve (rasterRule high) (lo * phaseStep) (base.eval env))) := by
  unfold arraySliceExpr at h
  by_cases h0 : (len == 0) = true
  · rw [if_pos h0] at h
    have hlen : len = 0 := beq_iff_eq.mp h0
    subst hlen
    injection h with hEq; subst hEq
    exact (arrayConfig_zero ..).symm
  · rw [if_neg h0] at h
    dsimp only [array1D?] at h
    split at h
    · injection h with hEq; subst hEq
      change arrayConfig (rasterRule high) len step phaseStep
        ((shiftAdvanceExpr lo step phaseStep base).eval env) = _
      rw [shiftAdvanceExpr_eval]
    · contradiction

private def arraySliceDisj {high : Bool} (other : TimeCone) (ax : ConeAxis) (lo len : Nat)
    (step : Point) (phaseStep : Nat) (base : ValidIExpr high) : Bool :=
  match arraySliceExpr ax lo len step phaseStep base with
  | none => false
  | some s => s.timeCone.disjointForever other

/-- Binary search for largest `lo ≤ n` whose prefix `[0, lo)` is forever disjoint from `other`. -/
private def bsearchPrefixLo {high : Bool} (other : TimeCone) (ax : ConeAxis) (step : Point)
    (phaseStep : Nat) (base : ValidIExpr high) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
    if lo ≥ hi then lo
    else
      let mid := (lo + hi + 1) / 2
      if arraySliceDisj other ax 0 mid step phaseStep base then
        bsearchPrefixLo other ax step phaseStep base fuel mid hi
      else
        bsearchPrefixLo other ax step phaseStep base fuel lo (mid - 1)

/-- Binary search for smallest `hi ∈ [loMin, n]` whose suffix `[hi, n)` is forever disjoint from `other`. -/
private def bsearchSuffixHi {high : Bool} (other : TimeCone) (ax : ConeAxis) (n : Nat)
    (step : Point) (phaseStep : Nat) (base : ValidIExpr high) : Nat → Nat → Nat → Nat
  | 0, _, hi => hi
  | fuel + 1, lo, hi =>
    if lo ≥ hi then hi
    else
      let mid := (lo + hi) / 2
      if arraySliceDisj other ax mid (n - mid) step phaseStep base then
        bsearchSuffixHi other ax n step phaseStep base fuel lo mid
      else
        bsearchSuffixHi other ax n step phaseStep base fuel (mid + 1) hi

/-- Unroll a tiny colliding slice `[lo, lo + len)` into a certified `par`-tree of single copies. -/
private def unrollSlice {high : Bool} (step : Point) (phaseStep : Nat) (base : ValidIExpr high) :
    (lo len : Nat) →
    Option { e : ValidIExpr high // ∀ env, e.eval env =
      arrayConfig (rasterRule high) len step phaseStep
        (shift ((lo : Int) * step.1, (lo : Int) * step.2) (evolve (rasterRule high) (lo * phaseStep) (base.eval env))) }
  | _, 0 => some ⟨empty high, fun _ => (arrayConfig_zero ..).symm⟩
  | lo, 1 =>
    let item := shiftAdvanceExpr lo step phaseStep base
    some ⟨item, fun env => by rw [shiftAdvanceExpr_eval,arrayConfig_one]⟩
  | lo, len + 2 =>
    let item := shiftAdvanceExpr lo step phaseStep base
    match unrollSlice step phaseStep base (lo + 1) (len + 1) with
    | none => none
    | some rest =>
      match hpar : par? item rest.1 with
      | none => none
      | some combined =>
        some ⟨combined, fun env => by
          have hpe : combined.eval env = merge (item.eval env) (rest.1.eval env) := by
            unfold par? at hpar; split at hpar
            · injection hpar with hEq; subst hEq; rfl
            · contradiction
          rw [hpe,shiftAdvanceExpr_eval,rest.2 env]
          have hsp := arrayConfig_split (rasterRule high) 1 (len + 1) step phaseStep
            (shift ((lo : Int) * step.1, (lo : Int) * step.2) (evolve (rasterRule high) (lo * phaseStep) (base.eval env)))
          rw [show 1 + (len + 1) = len + 2 by omega,arrayConfig_one] at hsp
          rw [hsp]
          congr 1
          congr 1
          have hsh : shift (((1 : Nat) : Int) * step.1, ((1 : Nat) : Int) * step.2)
              (evolve (rasterRule high) (1 * phaseStep)
                (shift ((lo : Int) * step.1, (lo : Int) * step.2)
                  (evolve (rasterRule high) (lo * phaseStep) (base.eval env)))) =
              shift (((lo + 1 : Nat) : Int) * step.1, ((lo + 1 : Nat) : Int) * step.2)
                (evolve (rasterRule high) ((lo + 1) * phaseStep) (base.eval env)) := by
            rw [evolve_shift]
            have hss : ∀ (d1 d2 : Point) (X : Config),
                shift d1 (shift d2 X) = shift (d1.1 + d2.1, d1.2 + d2.2) X := by
              intro d1 d2 X; funext p; simp only [shift]
              have : sub (sub p d1) d2 = sub p (d1.1 + d2.1, d1.2 + d2.2) := by
                apply Prod.ext <;> simp [sub] <;> omega
              rw [this]
            rw [hss,← evolve_add]
            have hx : ((1 : Nat) : Int) * step.1 + (lo : Int) * step.1 = ((lo + 1 : Nat) : Int) * step.1 := by
              rw [Int.natCast_add,Int.add_mul]; omega
            have hy : ((1 : Nat) : Int) * step.2 + (lo : Int) * step.2 = ((lo + 1 : Nat) : Int) * step.2 := by
              rw [Int.natCast_add,Int.add_mul]; omega
            have ht : lo * phaseStep + 1 * phaseStep = (lo + 1) * phaseStep := by
              rw [Nat.add_mul]
            rw [hx,hy,ht]
          rw [hsh]⟩

private theorem eval_merge_assoc (a b c : Config) :
    merge (merge a b) c = merge a (merge b c) := by
  funext p; simp [merge,Bool.or_assoc]

private theorem eval_merge_comm (a b : Config) :
    merge a b = merge b a := by
  funext p; simp [merge,Bool.or_comm]

private theorem eval_merge_empty_left (a : Config) : merge emptyConfig a = a := by
  funext p; simp [merge,emptyConfig]

private theorem eval_merge_empty_right (a : Config) : merge a emptyConfig = a := by
  funext p; simp [merge,emptyConfig]

private theorem arrayConfig_three_split (r : Rule) (lo midLen hiLen : Nat)
    (step : Point) (phaseStep : Nat) (X : Config) :
    arrayConfig r (lo + midLen + hiLen) step phaseStep X =
      merge
        (merge (arrayConfig r lo step phaseStep X)
               (arrayConfig r hiLen step phaseStep
                 (shift (((lo + midLen : Nat) : Int) * step.1, ((lo + midLen : Nat) : Int) * step.2)
                   (evolve r ((lo + midLen) * phaseStep) X))))
        (arrayConfig r midLen step phaseStep
          (shift ((lo : Int) * step.1, (lo : Int) * step.2) (evolve r (lo * phaseStep) X))) := by
  rw [arrayConfig_split r (lo + midLen) hiLen step phaseStep X,
      arrayConfig_split r lo midLen step phaseStep X]
  funext p; simp only [merge]
  cases arrayConfig r lo step phaseStep X p <;>
    cases arrayConfig r midLen step phaseStep (shift ((lo : Int) * step.1, (lo : Int) * step.2) (evolve r (lo * phaseStep) X)) p <;>
    cases arrayConfig r hiLen step phaseStep (shift (((lo + midLen : Nat) : Int) * step.1, ((lo + midLen : Nat) : Int) * step.2) (evolve r ((lo + midLen) * phaseStep) X)) p <;> rfl

/-- Recursive background factorization: splits ANY `ValidIExpr` `X` into
    `(bg?, act?)` where `bg?` stays completely UNEXPANDED and disjoint from
    `other`, handling `par`, `trans`, `sym` ($D_4$), `advance`, AND surgical
    $O(\log n)$ splitting of $10^{15}$-element (and nested $10^{30}$) `array1D`s! -/
private def extractNonInteracting {high : Bool} (maxSlice : Nat) :
    (fuel : Nat) → (other : TimeCone) → (X : ValidIExpr high) → FactorRes high X
  | 0, _, X =>
    ⟨none, some X, {}, fun env => (eval_merge_empty_left (X.eval env)).symm⟩
  | fuel + 1, other, X =>
    match hX : X.expr with
    | .empty =>
      ⟨none, none, {}, fun env => by
        change IExpr.eval env X.expr = _
        rw [hX]; funext p; simp [IExpr.eval,evalOpt,merge,emptyConfig]⟩
    | _ =>
      if X.timeCone.disjointForever other then
        ⟨some X, none, { unexpandedBgNodes := X.nodeCount },
          fun env => (eval_merge_empty_right (X.eval env)).symm⟩
      else
        match hX2 : X.expr with
        | .par a b =>
          have hvX : IExpr.Valid (.par a b) := by have hv := X.valid; rw [hX2] at hv; exact hv
          have hva : a.Valid := hvX.1
          have hvb : b.Valid := hvX.2.1
          let r1 := extractNonInteracting maxSlice fuel other ⟨a, hva⟩
          let r2 := extractNonInteracting maxSlice fuel other ⟨b, hvb⟩
          match hbg : parOpt r1.bg r2.bg, hact : parOpt r1.act r2.act with
          | some bgM, some actM =>
            ⟨bgM, actM, r1.stats.add r2.stats, fun env => by
              have he1 := r1.heval env
              have he2 := r2.heval env
              rw [parOpt_eval hbg env,parOpt_eval hact env]
              change (IExpr.eval env X.expr) = _
              rw [hX2]
              change merge (a.eval env) (b.eval env) = _
              change a.eval env = _ at he1
              change b.eval env = _ at he2
              rw [he1,he2]
              funext p; simp only [merge]
              cases evalOpt r1.bg env p <;> cases evalOpt r1.act env p <;>
                cases evalOpt r2.bg env p <;> cases evalOpt r2.act env p <;> rfl⟩
          | _, _ =>
            ⟨none, some X, {}, fun env => (eval_merge_empty_left (X.eval env)).symm⟩
        | .trans d e =>
          have hve : e.Valid := by have hv := X.valid; rw [hX2] at hv; exact hv
          let r := extractNonInteracting maxSlice fuel (other.translate (-d.1, -d.2)) ⟨e, hve⟩
          let bg' := r.bg.map (trans d)
          let act' := r.act.map (trans d)
          ⟨bg', act', r.stats, fun env => by
            have he := r.heval env
            change (IExpr.eval env X.expr) = _
            rw [hX2]
            change shift d (e.eval env) = _
            change e.eval env = _ at he
            rw [he]
            have hmo : ∀ (o : Option (ValidIExpr high)), evalOpt (o.map (trans d)) env = shift d (evalOpt o env) := by
              intro o; cases o
              · funext p; simp [evalOpt,shift,emptyConfig]
              · rfl
            rw [hmo r.bg,hmo r.act]
            funext p; simp [shift,merge]⟩
        | .sym f e =>
          have hve : e.Valid := by have hv := X.valid; rw [hX2] at hv; exact hv
          let r := extractNonInteracting maxSlice fuel (other.transform (frameInv f)) ⟨e, hve⟩
          let bg' := r.bg.map (sym f)
          let act' := r.act.map (sym f)
          ⟨bg', act', r.stats, fun env => by
            have he := r.heval env
            change (IExpr.eval env X.expr) = _
            rw [hX2]
            change (e.eval env) ∘ f.read = _
            change e.eval env = _ at he
            rw [he]
            have hmo : ∀ (o : Option (ValidIExpr high)), evalOpt (o.map (sym f)) env = (evalOpt o env) ∘ f.read := by
              intro o; cases o
              · funext p; simp [evalOpt,emptyConfig]
              · rfl
            rw [hmo r.bg,hmo r.act]
            funext p; simp [merge]⟩
        | .advance dt e =>
          have hve : e.Valid := by have hv := X.valid; rw [hX2] at hv; exact hv
          let rNorm := advanceNorm dt ⟨e, hve⟩
          match rNorm.1.expr with
          | .advance _ _ =>
            ⟨none, some X, {}, fun env => (eval_merge_empty_left (X.eval env)).symm⟩
          | _ =>
            let r := extractNonInteracting maxSlice fuel other rNorm.1
            ⟨r.bg, r.act, r.stats, fun env => by
              change (IExpr.eval env X.expr) = _
              rw [hX2]
              have hrn : rNorm.1.eval env = evolve (rasterRule high) dt (e.eval env) := rNorm.2 env
              change evolve (rasterRule high) dt (e.eval env) = _
              rw [← hrn,r.heval env]⟩
        | .array1D ax n step phaseStep base =>
          have hvb : base.Valid := by have hv := X.valid; rw [hX2] at hv; exact hv.1
          let baseV : ValidIExpr high := ⟨base, hvb⟩
          let lo := bsearchPrefixLo other ax step phaseStep baseV 128 0 n
          let hi := bsearchSuffixHi other ax n step phaseStep baseV 128 lo n
          if hbounds : lo ≤ hi ∧ hi ≤ n ∧ hi - lo ≤ maxSlice ∧ (lo > 0 ∨ hi < n) then
            let midLen := hi - lo
            let hiLen := n - hi
            let prefOpt : Option (Option (ValidIExpr high)) :=
              if lo == 0 then some none else (arraySliceExpr ax 0 lo step phaseStep baseV).map some
            let suffOpt : Option (Option (ValidIExpr high)) :=
              if hiLen == 0 then some none else (arraySliceExpr ax hi hiLen step phaseStep baseV).map some
            match hpO : prefOpt, hsO : suffOpt, hmO : unrollSlice step phaseStep baseV lo midLen with
            | some pO, some sO, some midRes =>
              match hbg : parOpt pO sO with
              | some bgM =>
                let rMid := extractNonInteracting maxSlice fuel other midRes.1
                match hbg2 : parOpt bgM rMid.bg with
                | some bgFinal =>
                  ⟨bgFinal, rMid.act,
                    { unexpandedBgNodes := (match bgM with | none => 0 | some b => b.nodeCount) + rMid.stats.unexpandedBgNodes,
                      arraySplits := 1 + rMid.stats.arraySplits },
                    fun env => by
                      have hPref : evalOpt pO env = arrayConfig (rasterRule high) lo step phaseStep (base.eval env) := by
                        dsimp only [prefOpt] at hpO
                        by_cases hlo0 : (lo == 0) = true
                        · rw [if_pos hlo0] at hpO
                          injection hpO with hEq; subst hEq
                          have h0 : lo = 0 := beq_iff_eq.mp hlo0
                          rw [h0]; exact (arrayConfig_zero ..).symm
                        · rw [if_neg hlo0] at hpO
                          cases hsl : arraySliceExpr ax 0 lo step phaseStep baseV with
                          | none => rw [hsl] at hpO; dsimp only [Option.map] at hpO; contradiction
                          | some sl =>
                            rw [hsl] at hpO; dsimp only [Option.map] at hpO
                            injection hpO with hEq; subst hEq
                            have hse := arraySliceExpr_eval hsl env
                            have hsh0 : shift (((0 : Nat) : Int) * step.1, ((0 : Nat) : Int) * step.2)
                                (evolve (rasterRule high) (0 * phaseStep) (baseV.eval env)) = base.eval env := by
                              funext p; simp [shift,sub,evolve,eval,baseV]
                            rw [hsh0] at hse; exact hse
                      have hSuff : evalOpt sO env =
                          arrayConfig (rasterRule high) hiLen step phaseStep
                            (shift (((lo + midLen : Nat) : Int) * step.1, ((lo + midLen : Nat) : Int) * step.2)
                              (evolve (rasterRule high) ((lo + midLen) * phaseStep) (base.eval env))) := by
                        have hhiEq : lo + midLen = hi := by omega
                        rw [hhiEq]
                        dsimp only [suffOpt] at hsO
                        by_cases hh0 : (hiLen == 0) = true
                        · rw [if_pos hh0] at hsO
                          injection hsO with hEq; subst hEq
                          have h0 : hiLen = 0 := beq_iff_eq.mp hh0
                          rw [h0]; exact (arrayConfig_zero ..).symm
                        · rw [if_neg hh0] at hsO
                          cases hsl : arraySliceExpr ax hi hiLen step phaseStep baseV with
                          | none => rw [hsl] at hsO; dsimp only [Option.map] at hsO; contradiction
                          | some sl =>
                            rw [hsl] at hsO; dsimp only [Option.map] at hsO
                            injection hsO with hEq; subst hEq
                            exact arraySliceExpr_eval hsl env
                      have hMid : midRes.1.eval env =
                          arrayConfig (rasterRule high) midLen step phaseStep
                            (shift ((lo : Int) * step.1, (lo : Int) * step.2)
                              (evolve (rasterRule high) (lo * phaseStep) (base.eval env))) := midRes.2 env
                      have hnEq : lo + midLen + hiLen = n := by omega
                      change (IExpr.eval env X.expr) = _
                      rw [hX2]
                      change arrayConfig (rasterRule high) n step phaseStep (base.eval env) = _
                      rw [← hnEq,arrayConfig_three_split,← hPref,← hSuff,
                          ← hMid,← parOpt_eval hbg env,rMid.heval env,
                          ← eval_merge_assoc,← parOpt_eval hbg2 env]⟩
                | none => ⟨none, some X, {}, fun env => (eval_merge_empty_left (X.eval env)).symm⟩
              | none => ⟨none, some X, {}, fun env => (eval_merge_empty_left (X.eval env)).symm⟩
            | _, _, _ => ⟨none, some X, {}, fun env => (eval_merge_empty_left (X.eval env)).symm⟩
          else
            ⟨none, some X, {}, fun env => (eval_merge_empty_left (X.eval env)).symm⟩
        | _ =>
          ⟨none, some X, {}, fun env => (eval_merge_empty_left (X.eval env)).symm⟩

/-! ### Local Conditional Variable Substitution & Peeling (`substVar`, `peelCond`) -/

private def substVarAux {high : Bool} (v : Nat) (val : Bool) :
    (e : IExpr high) → e.Valid →
    { r : ValidIExpr high // ∀ env, env v = val → r.eval env = e.eval env }
  | .cond w tE fE, ⟨hvt,hvf⟩ =>
    if hw : (w == v) = true then
      have hweq : w = v := beq_iff_eq.mp hw
      if hval : val = true then
        let rt := substVarAux v val tE hvt
        ⟨rt.1, fun env henv => by
          have h1 : env w = true := by rw [hweq,henv,hval]
          rw [rt.2 env henv]; simp [IExpr.eval,h1]⟩
      else
        let rf := substVarAux v val fE hvf
        ⟨rf.1, fun env henv => by
          have hvf0 : val = false := Bool.eq_false_iff.mpr hval
          have h1 : env w = false := by rw [hweq,henv,hvf0]
          rw [rf.2 env henv]; simp [IExpr.eval,h1]⟩
    else
      let rt := substVarAux v val tE hvt
      let rf := substVarAux v val fE hvf
      ⟨cond w rt.1 rf.1, fun env henv => by
        change (if env w then rt.1.eval env else rf.1.eval env) =
          if env w then tE.eval env else fE.eval env
        cases env w <;> simp [rt.2 env henv,rf.2 env henv]⟩
  | .trans d e, hv =>
    let r := substVarAux v val e hv
    ⟨trans d r.1, fun env henv => by
      change shift d (r.1.eval env) = shift d (e.eval env)
      rw [r.2 env henv]⟩
  | .sym f e, hv =>
    let r := substVarAux v val e hv
    ⟨sym f r.1, fun env henv => by
      change (r.1.eval env) ∘ f.read = (e.eval env) ∘ f.read
      rw [r.2 env henv]⟩
  | .advance dt e, hv =>
    let r := substVarAux v val e hv
    ⟨advance dt r.1, fun env henv => by
      change evolve (rasterRule high) dt (r.1.eval env) = evolve (rasterRule high) dt (e.eval env)
      rw [r.2 env henv]⟩
  | .par a b, ⟨hva,hvb,hdisj⟩ =>
    let ra := substVarAux v val a hva
    let rb := substVarAux v val b hvb
    match hpar : par? ra.1 rb.1 with
    | some comb =>
      ⟨comb, fun env henv => by
        have hpe : comb.eval env = merge (ra.1.eval env) (rb.1.eval env) := by
          unfold par? at hpar; split at hpar
          · injection hpar with hEq; subst hEq; rfl
          · contradiction
        rw [hpe,ra.2 env henv,rb.2 env henv]; rfl⟩
    | none => ⟨⟨.par a b, ⟨hva,hvb,hdisj⟩⟩, fun _ _ => rfl⟩
  | e, hv => ⟨⟨e, hv⟩, fun _ _ => rfl⟩

private def substVar {high : Bool} (v : Nat) (val : Bool) (X : ValidIExpr high) :
    { r : ValidIExpr high // ∀ env, env v = val → r.eval env = X.eval env } :=
  substVarAux v val X.expr X.valid

private structure PeelRes (high : Bool) (X : ValidIExpr high) where
  var : Nat
  tBranch : ValidIExpr high
  fBranch : ValidIExpr high
  heval : ∀ env, X.eval env = if env var then tBranch.eval env else fBranch.eval env

private def peelCondAux {high : Bool} : (e : IExpr high) → (hv : e.Valid) →
    Option (PeelRes high ⟨e, hv⟩)
  | .cond v tE fE, ⟨hvt,hvf⟩ =>
    let rt := substVarAux v true tE hvt
    let rf := substVarAux v false fE hvf
    some ⟨v, rt.1, rf.1, fun env => by
      change (if env v then tE.eval env else fE.eval env) =
        if env v then rt.1.eval env else rf.1.eval env
      cases h : env v
      · simp [rf.2 env h]
      · simp [rt.2 env h]⟩
  | .trans d e, hv =>
    match peelCondAux e hv with
    | none => none
    | some p =>
      some ⟨p.var, trans d p.tBranch, trans d p.fBranch, fun env => by
        have h := p.heval env
        change shift d (e.eval env) = _
        change e.eval env = _ at h
        rw [h]
        cases env p.var <;> rfl⟩
  | .sym f e, hv =>
    match peelCondAux e hv with
    | none => none
    | some p =>
      some ⟨p.var, sym f p.tBranch, sym f p.fBranch, fun env => by
        have h := p.heval env
        change (e.eval env) ∘ f.read = _
        change e.eval env = _ at h
        rw [h]
        cases env p.var <;> rfl⟩
  | .advance dt e, hv =>
    match peelCondAux e hv with
    | none => none
    | some p =>
      some ⟨p.var, advance dt p.tBranch, advance dt p.fBranch, fun env => by
        have h := p.heval env
        change evolve (rasterRule high) dt (e.eval env) = _
        change e.eval env = _ at h
        rw [h]
        cases env p.var <;> rfl⟩
  | .par a b, ⟨hva,hvb,hdisj⟩ =>
    match peelCondAux a hva with
    | some pa =>
      let bT := substVarAux pa.var true b hvb
      let bF := substVarAux pa.var false b hvb
      match ht : par? pa.tBranch bT.1, hf : par? pa.fBranch bF.1 with
      | some combT, some combF =>
        some ⟨pa.var, combT, combF, fun env => by
          have hpt : combT.eval env = merge (pa.tBranch.eval env) (bT.1.eval env) := by
            unfold par? at ht; split at ht
            · injection ht with hEq; subst hEq; rfl
            · contradiction
          have hpf : combF.eval env = merge (pa.fBranch.eval env) (bF.1.eval env) := by
            unfold par? at hf; split at hf
            · injection hf with hEq; subst hEq; rfl
            · contradiction
          have ha := pa.heval env
          change merge (a.eval env) (b.eval env) = _
          change a.eval env = _ at ha
          rw [ha]
          cases h : env pa.var
          · simp [hpf,bF.2 env h]
          · simp [hpt,bT.2 env h]⟩
      | _, _ => none
    | none =>
      match peelCondAux b hvb with
      | none => none
      | some pb =>
        let aT := substVarAux pb.var true a hva
        let aF := substVarAux pb.var false a hva
        match ht : par? aT.1 pb.tBranch, hf : par? aF.1 pb.fBranch with
        | some combT, some combF =>
          some ⟨pb.var, combT, combF, fun env => by
            have hpt : combT.eval env = merge (aT.1.eval env) (pb.tBranch.eval env) := by
              unfold par? at ht; split at ht
              · injection ht with hEq; subst hEq; rfl
              · contradiction
            have hpf : combF.eval env = merge (aF.1.eval env) (pb.fBranch.eval env) := by
              unfold par? at hf; split at hf
              · injection hf with hEq; subst hEq; rfl
              · contradiction
            have hb := pb.heval env
            change merge (a.eval env) (b.eval env) = _
            change b.eval env = _ at hb
            rw [hb]
            cases h : env pb.var
            · simp [hpf,aF.2 env h]
            · simp [hpt,aT.2 env h]⟩
        | _, _ => none
  | _, _ => none

private def peelCond {high : Bool} (X : ValidIExpr high) : Option (PeelRes high X) :=
  peelCondAux X.expr X.valid

/-! ### Exact Closed-Core Materialization & Incremental Local Settlement -/

private def materializeClosed {high : Bool} (maxDim : Nat) (X : ValidIExpr high) :
    Except String { m : Mask // ∀ env, maskConfig m = X.eval env } :=
  if hc : X.expr.isClosed = true then
    let env0 : Nat → Bool := fun _ => false
    match hwin : X.timeCone.windowAt 0 with
    | none =>
      .ok ⟨maskEmpty, fun env => by
        change maskConfig maskEmpty = X.expr.eval env
        rw [IExpr.eval_eq_of_isClosed hc env env0]
        funext p
        have htc := X.inTimeCone env0
        have hfalse := TimeCone.windowAt_none_empty hwin p
        have hnl := TimeCone.containsAt_false_not_live htc 0 p hfalse
        have hne : maskConfig maskEmpty p = false := by
          apply Bool.eq_false_iff.mpr; exact mem_maskEmpty
        rw [hne,← hnl]; rfl⟩
    | some (x0, y0, w, h) =>
      if w ≤ maxDim && h ≤ maxDim then
        let qr := X.queryWindow env0 0 x0 y0 w h
        .ok ⟨qr.1, fun env => by
          have hq := IExpr.queryWindow_full_exact X.valid env0 0 hwin
          change maskConfig qr.1 = X.expr.eval env
          rw [IExpr.eval_eq_of_isClosed hc env env0]
          exact hq⟩
      else
        .error s!"bowtie: colliding core window ({w}x{h}) exceeds maxBoxDim ({maxDim})"
  else
    .error "bowtie: unresolved external variables inside colliding core"

private theorem maskConfig_maskUnion (a b : Mask) :
    maskConfig (maskUnion a b) = merge (maskConfig a) (maskConfig b) := by
  funext p
  apply Bool.eq_iff_iff.mpr
  simp only [merge,Bool.or_eq_true]
  exact mem_maskUnion

private def maskAxisBounds (m : Mask) : (ConeAxis → Int) × (ConeAxis → Int) :=
  match maskBounds m with
  | none => (fun _ => 0, fun _ => 0)
  | some (lo, hi) => (fun ax => boxMinDot ax lo hi, fun ax => boxMaxDot ax lo hi)

private theorem maskAxisBounds_sound (m : Mask) (p : Point) (hp : maskConfig m p = true) (ax : ConeAxis) :
    (maskAxisBounds m).1 ax ≤ ax.dot p ∧ ax.dot p ≤ (maskAxisBounds m).2 ax := by
  unfold maskAxisBounds
  cases hb : maskBounds m with
  | none =>
    have hnone : ∀ q ∈ m.toList, False := by
      have hfold : ∀ (ps : List Point),
          ps.foldl (fun acc q =>
            match acc with
            | none => some (q, q)
            | some (l, u) => some ((min l.1 q.1, min l.2 q.2), (max u.1 q.1, max u.2 q.2))) none = none →
          ps = [] := by
        intro ps h
        cases ps with
        | nil => rfl
        | cons q rest =>
          exfalso
          have hsome : ∀ (rs : List Point) (lu : Point × Point),
              rs.foldl (fun acc r =>
                match acc with
                | none => some (r, r)
                | some (l, u) => some ((min l.1 r.1, min l.2 r.2), (max u.1 r.1, max u.2 r.2))) (some lu) ≠ none := by
            intro rs
            induction rs with
            | nil => intro lu h'; contradiction
            | cons r rs ih => intro lu; exact ih _
          exact hsome rest (q, q) h
      have hnil := hfold m.toList hb
      intro q hq; rw [hnil] at hq; cases hq
    exact False.elim (hnone p (Std.TreeSet.mem_toList.mpr hp))
  | some lh =>
    rcases lh with ⟨lo,hi⟩
    have hm := maskBounds_sound m lo hi hb p hp
    exact boxDot_bound ax lo hi p hm.1 hm.2.1 hm.2.2.1 hm.2.2.2

private structure PreSweepRes (high : Bool) (init : Mask) (bound : Nat) where
  preBox : ConeBox
  frames : Array Mask
  peakCells : Nat
  hfsz : frames.size = bound
  hframes : ∀ (s : Nat) (hs : s < frames.size),
    maskConfig frames[s] = evolve (rasterRule high) s (maskConfig init)
  hbox : ∀ s < bound, ∀ p, evolve (rasterRule high) s (maskConfig init) p = true →
    preBox.containsAt s p = true

private def preSweepLoop (high : Bool) (init : Mask) :
    (rem t : Nat) → (cur : Mask) →
    (hcur : maskConfig cur = evolve (rasterRule high) t (maskConfig init)) →
    (lo hi : ConeAxis → Int) → (peak : Nat) →
    (frames : Array Mask) → (hfsz : frames.size = t) →
    (hprev : ∀ s < t, ∀ p, evolve (rasterRule high) s (maskConfig init) p = true →
      ∀ ax, lo ax ≤ ax.dot p ∧ ax.dot p ≤ hi ax) →
    (hfprev : ∀ (s : Nat) (hs : s < frames.size),
      maskConfig frames[s] = evolve (rasterRule high) s (maskConfig init)) →
    PreSweepRes high init (t + rem)
  | 0, t, _, _, lo, hi, peak, frames, hfsz, hprev, hfprev =>
    ⟨ConeBox.staticFromLoHi lo hi, frames, peak, by simpa [Nat.add_zero] using hfsz, hfprev,
      fun s hs p hp => by
        have h0 := hprev s (by omega) p hp
        rw [ConeBox.containsAt_iff]
        refine ⟨rfl, fun ax => ?_⟩
        simp only [ConeBox.staticFromLoHi,ConeBox.loOf_mkOf,ConeBox.hiOf_mkOf,
          ConeBox.vLoOf_mkOf,ConeBox.vHiOf_mkOf,ConeBox.denom_mkOf]
        have := h0 ax
        omega⟩
  | rem + 1, t, cur, hcur, lo, hi, peak, frames, hfsz, hprev, hfprev =>
    let ab := maskAxisBounds cur
    let lX := min (lo .axX) (ab.1 .axX)
    let lY := min (lo .axY) (ab.1 .axY)
    let lP := min (lo .axDiagP) (ab.1 .axDiagP)
    let lM := min (lo .axDiagM) (ab.1 .axDiagM)
    let hX := max (hi .axX) (ab.2 .axX)
    let hY := max (hi .axY) (ab.2 .axY)
    let hP := max (hi .axDiagP) (ab.2 .axDiagP)
    let hM := max (hi .axDiagM) (ab.2 .axDiagM)
    let lo' : ConeAxis → Int := fun | .axX => lX | .axY => lY | .axDiagP => lP | .axDiagM => lM
    let hi' : ConeAxis → Int := fun | .axX => hX | .axY => hY | .axDiagP => hP | .axDiagM => hM
    have hprev' : ∀ s < t + 1, ∀ p, evolve (rasterRule high) s (maskConfig init) p = true →
        ∀ ax, lo' ax ≤ ax.dot p ∧ ax.dot p ≤ hi' ax := by
      intro s hs p hp ax
      by_cases hlt : s < t
      · have h0 := hprev s hlt p hp ax
        cases ax <;> dsimp only [lo',hi',lX,lY,lP,lM,hX,hY,hP,hM] <;> omega
      · have heq : s = t := by omega
        subst heq
        rw [← hcur] at hp
        have h0 := maskAxisBounds_sound cur p hp ax
        cases ax <;> dsimp only [lo',hi',lX,lY,lP,lM,hX,hY,hP,hM,ab] <;> omega
    let frames' := frames.push cur
    have hfsz' : frames'.size = t + 1 := by rw [Array.size_push,hfsz]
    have hfprev' : ∀ (s : Nat) (hs : s < frames'.size),
        maskConfig frames'[s] = evolve (rasterRule high) s (maskConfig init) := by
      intro s hs
      rw [Array.size_push] at hs
      by_cases hlt : s < frames.size
      · rw [Array.getElem_push_lt hlt]
        exact hfprev s hlt
      · have heq : s = frames.size := by omega
        have hst : s = t := by omega
        subst heq
        rw [Array.getElem_push_eq,hcur,hst]
    let next := stepSparse (rasterRule high) cur
    have hnext : maskConfig next = evolve (rasterRule high) (t + 1) (maskConfig init) := by
      rw [stepSparse_exact (rasterRule high) (quiet high) cur,hcur]
      exact (evolve_add (rasterRule high) t 1 (maskConfig init)).symm
    let res := preSweepLoop high init rem (t + 1) next hnext lo' hi' (max peak cur.size) frames' hfsz' hprev' hfprev'
    ⟨res.preBox, res.frames, res.peakCells, by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using res.hfsz,
      res.hframes, fun s hs => res.hbox s (by omega)⟩

private def buildPreSweep (high : Bool) (init : Mask) (dur : Nat) : PreSweepRes high init dur :=
  let ab0 := maskAxisBounds init
  let res := preSweepLoop high init dur 0 init rfl ab0.1 ab0.2 init.size #[] rfl
    (fun _ hs => False.elim (Nat.not_lt_zero _ hs))
    (fun _ hs => False.elim (Nat.not_lt_zero _ hs))
  ⟨res.preBox, res.frames, res.peakCells, by simpa [Nat.zero_add] using res.hfsz,
    res.hframes, fun s hs => res.hbox s (by omega)⟩

/-- Fold a list of settled `DynPlaced` carriers into a pairwise-forever-disjoint `par`-tree. -/
private def carriersToIExpr {high : Bool} :
    (cs : List (DynPlaced (rasterRule high))) →
    Option { e : ValidIExpr high // ∀ env, e.eval env = PlanarIndex.layer cs (fun c => c.eval) }
  | [] => some ⟨empty high, fun _ => by funext p; simp [empty,eval,IExpr.eval,PlanarIndex.layer,emptyConfig]⟩
  | [c] => some ⟨ofCarrier c, fun _ => by
      funext p; simp [ofCarrier,eval,IExpr.eval,PlanarIndex.layer]⟩
  | c :: rest =>
    match carriersToIExpr rest with
    | none => none
    | some rRest =>
      match hpar : par? (ofCarrier c) rRest.1 with
      | none => none
      | some comb =>
        some ⟨comb, fun env => by
          have hpe : comb.eval env = merge ((ofCarrier c).eval env) (rRest.1.eval env) := by
            unfold par? at hpar; split at hpar
            · injection hpar with hEq; subst hEq; rfl
            · contradiction
          rw [hpe,rRest.2 env]
          funext p; simp [ofCarrier,eval,IExpr.eval,PlanarIndex.layer,merge]⟩

private structure SettleRes (high : Bool) (init : Mask) where
  expr : ValidIExpr high
  stats : BowtieStats
  heval : ∀ env, expr.eval env = maskConfig init

private def settleLoop (high : Bool) (cfg : BowtieConfig) (init : Mask) :
    (stepsLeft elapsed : Nat) → (curW : DynWorld high) →
    (hcur : curW.eval = evolve (rasterRule high) elapsed (maskConfig init)) →
    (memo : MemoState high) → (probes : Nat) →
    Except String (SettleRes high init)
  | stepsLeft, elapsed, curW, hcur, memo, probes =>
    match hcl : curW.clusters with
    | [] =>
      match carriersToIExpr curW.carriers with
      | some post =>
        have hpost : ∀ env, post.1.eval env = evolve (rasterRule high) elapsed (maskConfig init) := by
          intro env
          rw [post.2 env,← hcur]
          unfold DynWorld.eval
          rw [hcl]
          funext p; simp [PlanarIndex.layer,merge]
        if h0 : elapsed = 0 then
          .ok ⟨post.1,
            { simulatedTicks := 0, simulatedCells := init.size, localRuleProbes := probes },
            fun env => by rw [hpost env,h0]; rfl⟩
        else
          let sw := buildPreSweep high init elapsed
          let loc : ValidIExpr high :=
            ⟨.localEvent init elapsed sw.frames sw.preBox post.1.expr,
              ⟨post.1.valid, sw.hfsz, sw.hframes, sw.hbox, hpost⟩⟩
          .ok ⟨loc,
            { simulatedTicks := elapsed, simulatedCells := sw.peakCells, localRuleProbes := probes },
            fun _ => rfl⟩
      | none =>
        match stepsLeft with
        | 0 => .error s!"bowtie: local collision carriers still interacting after {elapsed} ticks (maxSettleTicks={cfg.maxSettleTicks})"
        | rem + 1 =>
          let dt := max 1 cfg.settleChunk
          let stepRes := DynWorld.runMemoTicks high cfg.maxPeriod dt elapsed memo curW
          have hw' : stepRes.1.eval = evolve (rasterRule high) (elapsed + dt) (maskConfig init) := by
            have he := DynWorld.runMemoTicks_exact high cfg.maxPeriod dt elapsed memo curW
            rw [he,hcur,← evolve_add]
          settleLoop high cfg init rem (elapsed + dt) stepRes.1 hw' stepRes.2.1
            (probes + stepRes.2.2.evolveProbes + stepRes.2.2.detectProbes)
    | _ :: _ =>
      match stepsLeft with
      | 0 => .error s!"bowtie: local collision did not settle within {elapsed} ticks (maxSettleTicks={cfg.maxSettleTicks})"
      | rem + 1 =>
        let dt := max 1 cfg.settleChunk
        let stepRes := DynWorld.runMemoTicks high cfg.maxPeriod dt elapsed memo curW
        have hw' : stepRes.1.eval = evolve (rasterRule high) (elapsed + dt) (maskConfig init) := by
          have he := DynWorld.runMemoTicks_exact high cfg.maxPeriod dt elapsed memo curW
          rw [he,hcur,← evolve_add]
        settleLoop high cfg init rem (elapsed + dt) stepRes.1 hw' stepRes.2.1
          (probes + stepRes.2.2.evolveProbes + stepRes.2.2.detectProbes)

private def settleCore {high : Bool} (cfg : BowtieConfig) (init : Mask) :
    Except String (SettleRes high init) :=
  let chunk := max 1 cfg.settleChunk
  let maxChunks := (cfg.maxSettleTicks + chunk - 1) / chunk
  let w0 := DynWorld.fromMask high init
  have hw0 : w0.eval = evolve (rasterRule high) 0 (maskConfig init) := by
    rw [DynWorld.eval_fromMask]; rfl
  settleLoop high cfg init maxChunks 0 w0 hw0 (MemoState.empty high) 0

/-! ### Closed Interacting Composition `bowtie` (`C = A ⋈ B`) -/

private structure BowtieRes (high : Bool) (A B : ValidIExpr high) where
  expr : ValidIExpr high
  stats : BowtieStats
  heval : ∀ env, expr.eval env = merge (A.eval env) (B.eval env)

private theorem merge_four_rearrange (bgA actA bgB actB : Config) :
    merge (merge bgA bgB) (merge actA actB) = merge (merge bgA actA) (merge bgB actB) := by
  funext p; simp only [merge]
  cases bgA p <;> cases actA p <;> cases bgB p <;> cases actB p <;> rfl

private theorem merge_bg_actA (bgA bgB actA : Config) :
    merge (merge bgA bgB) actA = merge (merge bgA actA) (merge bgB emptyConfig) := by
  funext p; simp only [merge,emptyConfig]
  cases bgA p <;> cases bgB p <;> cases actA p <;> rfl

private theorem merge_bg_actB (bgA bgB actB : Config) :
    merge (merge bgA bgB) actB = merge (merge bgA emptyConfig) (merge bgB actB) := by
  funext p; simp only [merge,emptyConfig]
  cases bgA p <;> cases bgB p <;> cases actB p <;> rfl

private def bowtieAux {high : Bool} (cfg : BowtieConfig) :
    (fuel condBudget : Nat) → (A B : ValidIExpr high) → Except String (BowtieRes high A B)
  | 0, _, _, _ =>
    .error "bowtie: fuel exhausted (possible unbounded cascade or secondary feedback)"
  | fuel + 1, condBudget, A, B =>
    -- Fast path 0: empty operands
    match hA : A.expr, hB : B.expr with
    | .empty, _ =>
      .ok ⟨B, {}, fun env => by
        change B.eval env = merge (IExpr.eval env A.expr) (B.eval env)
        rw [hA]; exact (eval_merge_empty_left (B.eval env)).symm⟩
    | _, .empty =>
      .ok ⟨A, {}, fun env => by
        change A.eval env = merge (A.eval env) (IExpr.eval env B.expr)
        rw [hB]; exact (eval_merge_empty_right (A.eval env)).symm⟩
    | _, _ =>
      -- Fast path 1: already forever disjoint — zero expansion, zero simulation!
      if hdisj : A.timeCone.disjointForever B.timeCone = true then
        .ok ⟨⟨.par A.expr B.expr, ⟨A.valid, B.valid, hdisj⟩⟩,
          { unexpandedBgNodes := A.nodeCount + B.nodeCount },
          fun _ => rfl⟩
      else
        -- Step 2: automatic non-interacting background factorization (including O(log n) array1D splits)
        let fA := extractNonInteracting cfg.maxArraySlice 64 B.timeCone A
        let otherB := match fA.act with | none => TimeCone.empty | some a => a.timeCone
        let fB := extractNonInteracting cfg.maxArraySlice 64 otherB B
        match hBgPair : (if fA.bg.isSome || fB.bg.isSome then parOpt fA.bg fB.bg else none) with
        | some (some bg) =>
          have hparBg : parOpt fA.bg fB.bg = some (some bg) := by
            by_cases hfl : (fA.bg.isSome || fB.bg.isSome) = true
            · rw [if_pos hfl] at hBgPair; exact hBgPair
            · rw [if_neg hfl] at hBgPair; contradiction
          let bgStats := fA.stats.add fB.stats
          match hactA : fA.act, hactB : fB.act with
          | none, none =>
            .ok ⟨bg, bgStats, fun env => by
              have h1 := parOpt_eval hparBg env
              have ha := fA.heval env
              have hb := fB.heval env
              rw [hactA] at ha; rw [hactB] at hb
              rw [ha,hb]
              change evalOpt (some bg) env = _
              rw [h1]
              funext p; simp [evalOpt,merge,emptyConfig]⟩
          | some actA, none =>
            match hfin : par? bg actA with
            | some comb =>
              .ok ⟨comb, bgStats, fun env => by
                have hpe : comb.eval env = merge (bg.eval env) (actA.eval env) := by
                  unfold par? at hfin; split at hfin
                  · injection hfin with hEq; subst hEq; rfl
                  · contradiction
                have h1 := parOpt_eval hparBg env
                have ha := fA.heval env
                have hb := fB.heval env
                rw [hactA] at ha; rw [hactB] at hb
                rw [hpe,ha,hb]
                change merge (evalOpt (some bg) env) (actA.eval env) = _
                rw [h1]
                exact merge_bg_actA ..⟩
            | none =>
              match bowtieAux cfg fuel condBudget bg actA with
              | .error e => .error e
              | .ok fb =>
                .ok ⟨fb.expr, bgStats.add (fb.stats.add { secondaryFeedbacks := 1 }), fun env => by
                  have h1 := parOpt_eval hparBg env
                  have ha := fA.heval env
                  have hb := fB.heval env
                  rw [hactA] at ha; rw [hactB] at hb
                  rw [fb.heval env,ha,hb]
                  change merge (evalOpt (some bg) env) (actA.eval env) = _
                  rw [h1]
                  exact merge_bg_actA ..⟩
          | none, some actB =>
            match hfin : par? bg actB with
            | some comb =>
              .ok ⟨comb, bgStats, fun env => by
                have hpe : comb.eval env = merge (bg.eval env) (actB.eval env) := by
                  unfold par? at hfin; split at hfin
                  · injection hfin with hEq; subst hEq; rfl
                  · contradiction
                have h1 := parOpt_eval hparBg env
                have ha := fA.heval env
                have hb := fB.heval env
                rw [hactA] at ha; rw [hactB] at hb
                rw [hpe,ha,hb]
                change merge (evalOpt (some bg) env) (actB.eval env) = _
                rw [h1]
                exact merge_bg_actB ..⟩
            | none =>
              match bowtieAux cfg fuel condBudget bg actB with
              | .error e => .error e
              | .ok fb =>
                .ok ⟨fb.expr, bgStats.add (fb.stats.add { secondaryFeedbacks := 1 }), fun env => by
                  have h1 := parOpt_eval hparBg env
                  have ha := fA.heval env
                  have hb := fB.heval env
                  rw [hactA] at ha; rw [hactB] at hb
                  rw [fb.heval env,ha,hb]
                  change merge (evalOpt (some bg) env) (actB.eval env) = _
                  rw [h1]
                  exact merge_bg_actB ..⟩
          | some actA, some actB =>
            match bowtieAux cfg fuel condBudget actA actB with
            | .error e => .error e
            | .ok core =>
              let st1 := bgStats.add core.stats
              match hfin : par? bg core.expr with
              | some comb =>
                .ok ⟨comb, st1, fun env => by
                  have hpe : comb.eval env = merge (bg.eval env) (core.expr.eval env) := by
                    unfold par? at hfin; split at hfin
                    · injection hfin with hEq; subst hEq; rfl
                    · contradiction
                  have h1 := parOpt_eval hparBg env
                  have ha := fA.heval env
                  have hb := fB.heval env
                  rw [hactA] at ha; rw [hactB] at hb
                  rw [hpe,core.heval env,ha,hb]
                  change merge (evalOpt (some bg) env) _ = _
                  rw [h1]
                  exact merge_four_rearrange ..⟩
              | none =>
                -- Emergent secondary feedback back into untouched background `bg`!
                match bowtieAux cfg fuel condBudget bg core.expr with
                | .error e => .error e
                | .ok fb =>
                  .ok ⟨fb.expr, st1.add (fb.stats.add { secondaryFeedbacks := 1 }), fun env => by
                    have h1 := parOpt_eval hparBg env
                    have ha := fA.heval env
                    have hb := fB.heval env
                    rw [hactA] at ha; rw [hactB] at hb
                    rw [fb.heval env,core.heval env,ha,hb]
                    change merge (evalOpt (some bg) env) _ = _
                    rw [h1]
                    exact merge_four_rearrange ..⟩
        | _ =>
          -- Step 3: peel local conditional variables inside active colliding core (ONLY active vars!)
          match peelCond A with
          | some pA =>
            match condBudget with
            | 0 => .error s!"bowtie: active conditional variable budget exhausted (maxCondVars={cfg.maxCondVars})"
            | cb + 1 =>
              let bT := substVar pA.var true B
              let bF := substVar pA.var false B
              match bowtieAux cfg fuel cb pA.tBranch bT.1, bowtieAux cfg fuel cb pA.fBranch bF.1 with
              | .ok rT, .ok rF =>
                let st := rT.stats.add rF.stats
                let branches := max 1 rT.stats.condBranches + max 1 rF.stats.condBranches
                .ok ⟨cond pA.var rT.expr rF.expr, { st with condBranches := branches }, fun env => by
                  change (if env pA.var then rT.expr.eval env else rF.expr.eval env) = _
                  rw [pA.heval env]
                  cases h : env pA.var
                  · simp [rF.heval env,bF.2 env h]
                  · simp [rT.heval env,bT.2 env h]⟩
              | .error e, _ => .error e
              | _, .error e => .error e
          | none =>
            match peelCond B with
            | some pB =>
              match condBudget with
              | 0 => .error s!"bowtie: active conditional variable budget exhausted (maxCondVars={cfg.maxCondVars})"
              | cb + 1 =>
                let aT := substVar pB.var true A
                let aF := substVar pB.var false A
                match bowtieAux cfg fuel cb aT.1 pB.tBranch, bowtieAux cfg fuel cb aF.1 pB.fBranch with
                | .ok rT, .ok rF =>
                  let st := rT.stats.add rF.stats
                  let branches := max 1 rT.stats.condBranches + max 1 rF.stats.condBranches
                  .ok ⟨cond pB.var rT.expr rF.expr, { st with condBranches := branches }, fun env => by
                    change (if env pB.var then rT.expr.eval env else rF.expr.eval env) = _
                    rw [pB.heval env]
                    cases h : env pB.var
                    · simp [rF.heval env,aF.2 env h]
                    · simp [rT.heval env,aT.2 env h]⟩
                | .error e, _ => .error e
                | _, .error e => .error e
            | none =>
              -- Step 4: O(1) symbolic pre-collision jump via `TimeCone.safeHorizon` + `advanceNorm`!
              match hSafe : TimeCone.safeHorizon A.timeCone B.timeCone with
              | none =>
                have hdisj : A.timeCone.disjointForever B.timeCone = true := by
                  simp [TimeCone.disjointForever,hSafe]
                .ok ⟨⟨.par A.expr B.expr, ⟨A.valid, B.valid, hdisj⟩⟩,
                  { unexpandedBgNodes := A.nodeCount + B.nodeCount },
                  fun _ => rfl⟩
              | some H =>
                if hPos : H > 0 then
                  let aAdv := advanceNorm H A
                  let bAdv := advanceNorm H B
                  match bowtieAux cfg fuel condBudget aAdv.1 bAdv.1 with
                  | .error e => .error e
                  | .ok post =>
                    have hSafeAt : TimeCone.safeAtLeast H A.timeCone B.timeCone = true := by
                      simp [TimeCone.safeAtLeast,hSafe,optLe]
                    have hLink : ∀ env, post.expr.eval env =
                        merge (evolve (rasterRule high) H (A.eval env))
                              (evolve (rasterRule high) H (B.eval env)) := fun env => by
                      rw [post.heval env,aAdv.2 env,bAdv.2 env]
                    let sp : ValidIExpr high :=
                      ⟨.splitAt H A.expr B.expr post.expr.expr,
                        ⟨A.valid, B.valid, post.expr.valid, hSafeAt, hLink⟩⟩
                    .ok ⟨sp, post.stats.add { skippedTicks := H }, fun _ => rfl⟩
                else
                  -- Step 5: immediate local collision (`H = 0`) — materialize finite core & settle!
                  match materializeClosed cfg.maxBoxDim A, materializeClosed cfg.maxBoxDim B with
                  | .error e, _ => .error e
                  | _, .error e => .error e
                  | .ok mA, .ok mB =>
                    let initMask := maskUnion mA.1 mB.1
                    match settleCore cfg initMask with
                    | .error e => .error e
                    | .ok sres =>
                      .ok ⟨sres.expr, sres.stats, fun env => by
                        rw [sres.heval env,maskConfig_maskUnion,mA.2 env,mB.2 env]⟩

/-- Public closed interacting composition operator **`C = A ⋈ B`**:
    allows real local 2D cellular-automaton interaction between `A` and `B`,
    automatically avoiding background re-expansion and pre-collision/prior-stage
    history re-evolution, and returning a new certified `ValidIExpr` `C` of the
    EXACT SAME TYPE! -/
def bowtie {high : Bool} (cfg : BowtieConfig) (A B : ValidIExpr high) :
    Except String (ValidIExpr high × BowtieStats) :=
  match bowtieAux cfg cfg.maxFuel cfg.maxCondVars A B with
  | .error e => .error e
  | .ok r => .ok (r.expr, r.stats)

/-- Master soundness theorem for interacting composition `C = A ⋈ B`:
    1. Exact initial decoding `D(C) = D(A) ∪ D(B)` for ALL `env`.
    2. Exact all-time infinite-plane query `∀ env t p, Q(C, env, t, p) = T^t(D(A) ∪ D(B))(p)`. -/
theorem bowtie_sound {high : Bool} {cfg : BowtieConfig} {A B C : ValidIExpr high}
    {st : BowtieStats} (h : bowtie cfg A B = .ok (C, st)) :
    (∀ env, C.eval env = merge (A.eval env) (B.eval env)) ∧
    (∀ env t p, (C.query env t p).1 =
      evolve (rasterRule high) t (merge (A.eval env) (B.eval env)) p) := by
  unfold bowtie at h
  cases haux : bowtieAux cfg cfg.maxFuel cfg.maxCondVars A B with
  | error e => rw [haux] at h; contradiction
  | ok r =>
    rw [haux] at h
    injection h with hEq
    have hC : C = r.expr := (Prod.mk.inj hEq).1.symm
    subst hC
    refine ⟨r.heval, fun env t p => ?_⟩
    rw [r.expr.query_exact env t p,r.heval env]

/-- Zero-defect `PlanarResidual.CertifiedTile` directly induced by any successful `C = A ⋈ B`. -/
def bowtie_toCertifiedTile {high : Bool} {cfg : BowtieConfig} {A B C : ValidIExpr high}
    {st : BowtieStats} (_h : bowtie cfg A B = .ok (C, st))
    (env : Nat → Bool) (stepDur : Nat → Nat) :
    CertifiedTile ⟨rasterRule high, stepDur⟩ :=
  C.toCertifiedTile env stepDur

theorem bowtie_toCertifiedTile_init {high : Bool} {cfg : BowtieConfig} {A B C : ValidIExpr high}
    {st : BowtieStats} (h : bowtie cfg A B = .ok (C, st))
    (env : Nat → Bool) (stepDur : Nat → Nat) :
    CVLab.layer (bowtie_toCertifiedTile h env stepDur).trace 0 =
      merge (A.eval env) (B.eval env) := by
  funext p
  simp only [CVLab.layer,bowtie_toCertifiedTile,toCertifiedTile,Mesh.time]
  rw [C.query_exact env 0 p,(bowtie_sound h).1 env]; rfl

/-- Default-config interacting composition `A ⋈ B`. -/
def bowtieDefault {high : Bool} (A B : ValidIExpr high) :
    Except String (ValidIExpr high × BowtieStats) :=
  bowtie {} A B

end ValidIExpr

abbrev BowtieConfig := ValidIExpr.BowtieConfig
abbrev BowtieStats := ValidIExpr.BowtieStats
abbrev bowtie := @ValidIExpr.bowtie
abbrev bowtie_sound := @ValidIExpr.bowtie_sound
abbrev bowtie_toCertifiedTile := @ValidIExpr.bowtie_toCertifiedTile

infixl:65 " ⋈ " => ValidIExpr.bowtieDefault

end CVLab.PlanarCompose

