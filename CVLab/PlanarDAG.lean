import CVLab.PlanarExpr

namespace CVLab.PlanarCompose

open CVLab PlanarSupport PlanarRaster PlanarIndex PlanarResidual PlanarSchedule

/-! ### Shared Recursive 2D Structural DAGs (`PlanarDAG` & `AdmittedDAG`)

Realizes the Computational Expression Extension of `DESC.md` on top of
`PlanarExpr`:

- **Explicit sharing (`PlanarDAG`)**: topological array of `DagOp high` nodes
  referencing strictly earlier indices `< i`, allowing exponential reuse (e.g.,
  a depth-40 binary-doubling DAG of 81 nodes representing $2^{40} \approx
  1.1 \times 10^{12}$ copies, or nested $10^{15} \times 10^{15} = 10^{30}$
  lattices in $< 10$ nodes) while proving exact sharing preservation
  (`PlanarDAG.eval_eq_unroll`).
- **Linear-time symbolic causal admission (`PlanarDAG.admit`)**: verifies
  acyclicity and 4-axis octagonal `ConeBox` isolation in a single pass
  $O(|\text{nodes}|)$ — independent of unrolled size and universally across all
  $2^k$ external Boolean environments — returning `none` cleanly when isolation
  fails.
- **$O(1)$ symbolic time advance (`AdmittedDAG.stepSymbolic`)**: advances any
  admitted DAG by arbitrary `dt : Nat` (e.g. $10^{50}$) in 1 new node, proved
  exact (`AdmittedDAG.eval_stepSymbolic`).
- **Terminating $O(\text{depth})$ point & finite-window readout**:
  `AdmittedDAG.queryPoint` and `AdmittedDAG.queryWindow` combine per-node
  `ConeBox.containsAt` early pruning with `ConeBox.arrayInvertIndex` $O(1)$
  unique Euclidean division, proved exact (`queryPoint_exact`,
  `queryWindow_exact`) while returning explicit `nodeVisits` counts alongside
  structural `DagCost` metrics.
- **Universal `PlanarResidual.CertifiedTile` bridge (`AdmittedDAG.toCertifiedTile`)**.
-/

/-! ### Shared DAG syntax and sharing-preserving decoding -/

inductive DagOp (high : Bool) where
  | empty : DagOp high
  | carrier : DynPlaced (rasterRule high) → DagOp high
  | reaction : Reaction high → DagOp high
  | trans : Point → Nat → DagOp high
  | sym : Frame → Nat → DagOp high
  | advance : Nat → Nat → DagOp high
  | par : Nat → Nat → DagOp high
  | array1D : ConeAxis → Nat → Point → Nat → Nat → DagOp high
  | cond : Nat → Nat → Nat → DagOp high

/-- Shared topological DAG of 2D structural operations. Every node at index `i`
    may reference only strictly earlier nodes `< i`. -/
structure PlanarDAG (high : Bool) where
  nodes : Array (DagOp high)
  root : Nat

namespace PlanarDAG

/-- Unroll DAG node `i` into its mathematically equivalent `PlanarExpr`. -/
def unrollAt {high : Bool} (dag : PlanarDAG high) : Nat → PlanarExpr high
  | i =>
    if hi : i < dag.nodes.size then
      match dag.nodes[i] with
      | .empty => .empty
      | .carrier c => .carrier c
      | .reaction R => .reaction R
      | .trans d a =>
        if ha : a < i then .trans d (unrollAt dag a) else .empty
      | .sym f a =>
        if ha : a < i then .sym f (unrollAt dag a) else .empty
      | .advance dt a =>
        if ha : a < i then .advance dt (unrollAt dag a) else .empty
      | .par a b =>
        if hab : a < i ∧ b < i then .par (unrollAt dag a) (unrollAt dag b) else .empty
      | .array1D ax n step phaseStep a =>
        if ha : a < i then .array1D ax n step phaseStep (unrollAt dag a) else .empty
      | .cond v a b =>
        if hab : a < i ∧ b < i then .cond v (unrollAt dag a) (unrollAt dag b) else .empty
    else .empty
termination_by i => i

def unroll {high : Bool} (dag : PlanarDAG high) : PlanarExpr high :=
  dag.unrollAt dag.root

/-- Direct total deterministic decoding on DAG nodes without unrolling. -/
def evalAt {high : Bool} (env : Nat → Bool) (dag : PlanarDAG high) : Nat → Config
  | i =>
    if hi : i < dag.nodes.size then
      match dag.nodes[i] with
      | .empty => emptyConfig
      | .carrier c => c.eval
      | .reaction R => R.eval
      | .trans d a =>
        if ha : a < i then shift d (evalAt env dag a) else emptyConfig
      | .sym f a =>
        if ha : a < i then (evalAt env dag a) ∘ f.read else emptyConfig
      | .advance dt a =>
        if ha : a < i then evolve (rasterRule high) dt (evalAt env dag a) else emptyConfig
      | .par a b =>
        if hab : a < i ∧ b < i then merge (evalAt env dag a) (evalAt env dag b) else emptyConfig
      | .array1D _ n step phaseStep a =>
        if ha : a < i then arrayConfig (rasterRule high) n step phaseStep (evalAt env dag a) else emptyConfig
      | .cond v a b =>
        if hab : a < i ∧ b < i then
          if env v then evalAt env dag a else evalAt env dag b
        else emptyConfig
    else emptyConfig
termination_by i => i

def eval {high : Bool} (env : Nat → Bool) (dag : PlanarDAG high) : Config :=
  dag.evalAt env dag.root

/-- Sharing preservation: evaluating the shared DAG directly is extensionally
    identical to evaluating its unrolled `PlanarExpr` tree. -/
theorem evalAt_eq_unroll {high : Bool} (env : Nat → Bool) (dag : PlanarDAG high) (i : Nat) :
    dag.evalAt env i = (dag.unrollAt i).eval env := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    rw [evalAt,unrollAt]
    by_cases hi : i < dag.nodes.size
    · rw [dif_pos hi,dif_pos hi]
      cases hop : dag.nodes[i] with
      | empty => rfl
      | carrier c => rfl
      | reaction R => rfl
      | trans d a =>
        dsimp only
        by_cases ha : a < i
        · rw [dif_pos ha,dif_pos ha,PlanarExpr.eval,ih a ha]
        · rw [dif_neg ha,dif_neg ha]; rfl
      | sym f a =>
        dsimp only
        by_cases ha : a < i
        · rw [dif_pos ha,dif_pos ha,PlanarExpr.eval,ih a ha]
        · rw [dif_neg ha,dif_neg ha]; rfl
      | advance dt a =>
        dsimp only
        by_cases ha : a < i
        · rw [dif_pos ha,dif_pos ha,PlanarExpr.eval,ih a ha]
        · rw [dif_neg ha,dif_neg ha]; rfl
      | par a b =>
        dsimp only
        by_cases hab : a < i ∧ b < i
        · rw [dif_pos hab,dif_pos hab,PlanarExpr.eval,ih a hab.1,ih b hab.2]
        · rw [dif_neg hab,dif_neg hab]; rfl
      | array1D ax n step phaseStep a =>
        dsimp only
        by_cases ha : a < i
        · rw [dif_pos ha,dif_pos ha,PlanarExpr.eval,ih a ha]
        · rw [dif_neg ha,dif_neg ha]; rfl
      | cond v a b =>
        dsimp only
        by_cases hab : a < i ∧ b < i
        · rw [dif_pos hab,dif_pos hab,PlanarExpr.eval,ih a hab.1,ih b hab.2]
        · rw [dif_neg hab,dif_neg hab]; rfl
    · rw [dif_neg hi,dif_neg hi]; rfl

theorem eval_eq_unroll {high : Bool} (env : Nat → Bool) (dag : PlanarDAG high) :
    dag.eval env = dag.unroll.eval env :=
  dag.evalAt_eq_unroll env dag.root

/-- Collect all external variable IDs referenced anywhere in the DAG (linear
    in DAG node count, not unrolled tree size!). -/
def vars {high : Bool} (dag : PlanarDAG high) : List Nat :=
  dag.nodes.toList.foldl (fun acc op =>
    match op with
    | .cond v _ _ => if acc.contains v then acc else v :: acc
    | _ => acc) []

private theorem mem_vars_of_cond {high : Bool} (dag : PlanarDAG high)
    (i : Nat) (hi : i < dag.nodes.size) (v a b : Nat) (hop : dag.nodes[i] = .cond v a b) :
    v ∈ dag.vars := by
  have hmemList : DagOp.cond v a b ∈ dag.nodes.toList := by
    rw [← hop]
    exact Array.getElem_mem_toList hi
  have hfold : ∀ (ops : List (DagOp high)) (acc : List Nat),
      (v ∈ acc ∨ ∃ a' b', DagOp.cond v a' b' ∈ ops) →
      v ∈ ops.foldl (fun s op =>
        match op with
        | .cond w _ _ => if s.contains w then s else w :: s
        | _ => s) acc := by
    intro ops
    induction ops with
    | nil =>
      intro acc h
      rcases h with h1 | ⟨_,_,h2⟩
      · exact h1
      · cases h2
    | cons op rest ih =>
      intro acc h
      simp only [List.foldl_cons]
      apply ih
      rcases h with h1 | ⟨a',b',h2⟩
      · left
        cases op with
        | cond w _ _ =>
          dsimp only
          by_cases hc : acc.contains w = true
          · rw [if_pos hc]; exact h1
          · rw [if_neg hc]; exact List.mem_cons_of_mem w h1
        | _ => exact h1
      · rcases List.mem_cons.mp h2 with heq | hrest
        · rw [← heq]
          left
          dsimp only
          by_cases hc : acc.contains v = true
          · rw [if_pos hc]; exact List.contains_iff_mem.mp hc
          · rw [if_neg hc]; exact List.mem_cons_self
        · exact Or.inr ⟨a',b',hrest⟩
  exact hfold dag.nodes.toList [] (Or.inr ⟨a,b,hmemList⟩)

/-- External input identity preservation for shared DAGs. -/
theorem evalAt_congr_vars {high : Bool} (dag : PlanarDAG high) (env₁ env₂ : Nat → Bool)
    (h : ∀ v ∈ dag.vars, env₁ v = env₂ v) (i : Nat) :
    dag.evalAt env₁ i = dag.evalAt env₂ i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    rw [evalAt,evalAt]
    by_cases hi : i < dag.nodes.size
    · rw [dif_pos hi,dif_pos hi]
      cases hop : dag.nodes[i] with
      | empty => rfl
      | carrier _ => rfl
      | reaction _ => rfl
      | trans d a =>
        dsimp only
        by_cases ha : a < i
        · rw [dif_pos ha,dif_pos ha,ih a ha]
        · rw [dif_neg ha,dif_neg ha]
      | sym f a =>
        dsimp only
        by_cases ha : a < i
        · rw [dif_pos ha,dif_pos ha,ih a ha]
        · rw [dif_neg ha,dif_neg ha]
      | advance dt a =>
        dsimp only
        by_cases ha : a < i
        · rw [dif_pos ha,dif_pos ha,ih a ha]
        · rw [dif_neg ha,dif_neg ha]
      | par a b =>
        dsimp only
        by_cases hab : a < i ∧ b < i
        · rw [dif_pos hab,dif_pos hab,ih a hab.1,ih b hab.2]
        · rw [dif_neg hab,dif_neg hab]
      | array1D ax n step phaseStep a =>
        dsimp only
        by_cases ha : a < i
        · rw [dif_pos ha,dif_pos ha,ih a ha]
        · rw [dif_neg ha,dif_neg ha]
      | cond v a b =>
        dsimp only
        by_cases hab : a < i ∧ b < i
        · rw [dif_pos hab,dif_pos hab]
          have hv : env₁ v = env₂ v := h v (mem_vars_of_cond dag i hi v a b hop)
          rw [hv,ih a hab.1,ih b hab.2]
        · rw [dif_neg hab,dif_neg hab]
    · rw [dif_neg hi,dif_neg hi]

theorem eval_congr_vars {high : Bool} (dag : PlanarDAG high) (env₁ env₂ : Nat → Bool)
    (h : ∀ v ∈ dag.vars, env₁ v = env₂ v) :
    dag.eval env₁ = dag.eval env₂ :=
  dag.evalAt_congr_vars env₁ env₂ h dag.root

end PlanarDAG

/-! ### Linear-time symbolic causal admission (`AdmittedDAG`) -/

/-- Single-node causal admission step against previously certified `boxes`. -/
def boxStep {high : Bool} (boxes : Array ConeBox) (i : Nat) : DagOp high → Option ConeBox
  | .empty => some ConeBox.empty
  | .carrier c => some c.coneBox
  | .reaction R => some R.coneBox
  | .trans d a =>
    if h : a < i ∧ a < boxes.size then some (boxes[a].translate d) else none
  | .sym f a =>
    if h : a < i ∧ a < boxes.size then some (boxes[a].transform f) else none
  | .advance dt a =>
    if h : a < i ∧ a < boxes.size then some (boxes[a].advance dt) else none
  | .par a b =>
    if h : a < i ∧ b < i ∧ a < boxes.size ∧ b < boxes.size then
      let Ba := boxes[a]
      let Bb := boxes[b]
      if ConeBox.disjointForever Ba Bb then some (Ba.union Bb) else none
    else none
  | .array1D ax n step phaseStep a =>
    if h : a < i ∧ a < boxes.size then
      ConeBox.arrayAdmit ax n step phaseStep boxes[a]
    else none
  | .cond _ a b =>
    if h : a < i ∧ b < i ∧ a < boxes.size ∧ b < boxes.size then
      some (boxes[a].union boxes[b])
    else none

private theorem boxStep_push {high : Bool} (boxes : Array ConeBox) (B : ConeBox)
    (i : Nat) (hi : i ≤ boxes.size) (op : DagOp high) :
    boxStep (boxes.push B) i op = boxStep boxes i op := by
  cases op with
  | empty => rfl
  | carrier _ => rfl
  | reaction _ => rfl
  | trans d a =>
    dsimp only [boxStep]
    by_cases ha : a < i
    · have h1 : a < boxes.size := Nat.lt_of_lt_of_le ha hi
      have h2 : a < (boxes.push B).size := by rw [Array.size_push]; omega
      rw [dif_pos ⟨ha,h2⟩,dif_pos ⟨ha,h1⟩,Array.getElem_push_lt h1]
    · rw [dif_neg (fun h => ha h.1),dif_neg (fun h => ha h.1)]
  | sym f a =>
    dsimp only [boxStep]
    by_cases ha : a < i
    · have h1 : a < boxes.size := Nat.lt_of_lt_of_le ha hi
      have h2 : a < (boxes.push B).size := by rw [Array.size_push]; omega
      rw [dif_pos ⟨ha,h2⟩,dif_pos ⟨ha,h1⟩,Array.getElem_push_lt h1]
    · rw [dif_neg (fun h => ha h.1),dif_neg (fun h => ha h.1)]
  | advance dt a =>
    dsimp only [boxStep]
    by_cases ha : a < i
    · have h1 : a < boxes.size := Nat.lt_of_lt_of_le ha hi
      have h2 : a < (boxes.push B).size := by rw [Array.size_push]; omega
      rw [dif_pos ⟨ha,h2⟩,dif_pos ⟨ha,h1⟩,Array.getElem_push_lt h1]
    · rw [dif_neg (fun h => ha h.1),dif_neg (fun h => ha h.1)]
  | par a b =>
    dsimp only [boxStep]
    by_cases hab : a < i ∧ b < i
    · have ha1 : a < boxes.size := Nat.lt_of_lt_of_le hab.1 hi
      have hb1 : b < boxes.size := Nat.lt_of_lt_of_le hab.2 hi
      have ha2 : a < (boxes.push B).size := by rw [Array.size_push]; omega
      have hb2 : b < (boxes.push B).size := by rw [Array.size_push]; omega
      rw [dif_pos ⟨hab.1,hab.2,ha2,hb2⟩,dif_pos ⟨hab.1,hab.2,ha1,hb1⟩,
          Array.getElem_push_lt ha1,Array.getElem_push_lt hb1]
    · rw [dif_neg (fun h => hab ⟨h.1,h.2.1⟩),dif_neg (fun h => hab ⟨h.1,h.2.1⟩)]
  | array1D ax n step phaseStep a =>
    dsimp only [boxStep]
    by_cases ha : a < i
    · have h1 : a < boxes.size := Nat.lt_of_lt_of_le ha hi
      have h2 : a < (boxes.push B).size := by rw [Array.size_push]; omega
      rw [dif_pos ⟨ha,h2⟩,dif_pos ⟨ha,h1⟩,Array.getElem_push_lt h1]
    · rw [dif_neg (fun h => ha h.1),dif_neg (fun h => ha h.1)]
  | cond v a b =>
    dsimp only [boxStep]
    by_cases hab : a < i ∧ b < i
    · have ha1 : a < boxes.size := Nat.lt_of_lt_of_le hab.1 hi
      have hb1 : b < boxes.size := Nat.lt_of_lt_of_le hab.2 hi
      have ha2 : a < (boxes.push B).size := by rw [Array.size_push]; omega
      have hb2 : b < (boxes.push B).size := by rw [Array.size_push]; omega
      rw [dif_pos ⟨hab.1,hab.2,ha2,hb2⟩,dif_pos ⟨hab.1,hab.2,ha1,hb1⟩,
          Array.getElem_push_lt ha1,Array.getElem_push_lt hb1]
    · rw [dif_neg (fun h => hab ⟨h.1,h.2.1⟩),dif_neg (fun h => hab ⟨h.1,h.2.1⟩)]

/-- A causally admitted shared 2D structural DAG, storing a precomputed
    certified `ConeBox` and O(1) carrier phase-frame cache per node. -/
structure AdmittedDAG (high : Bool) where
  dag : PlanarDAG high
  boxes : Array ConeBox
  size_eq : boxes.size = dag.nodes.size
  root_lt : dag.root < dag.nodes.size
  valid : ∀ (i : Nat) (hi : i < dag.nodes.size),
    boxStep boxes i dag.nodes[i] = some (boxes[i]'(size_eq ▸ hi))
  carrierCache : Array (Array Mask)
  cache_size : carrierCache.size = dag.nodes.size
  cache_exact : ∀ (i : Nat) (hi : i < dag.nodes.size) (c : DynPlaced (rasterRule high)),
    dag.nodes[i] = .carrier c →
    ∀ (s : Nat) (hs : s < (carrierCache[i]'(cache_size ▸ hi)).size),
      maskConfig (carrierCache[i]'(cache_size ▸ hi))[s] =
        evolve (rasterRule high) s (maskConfig c.carrier.seed)

private structure AdmitRes {high : Bool} (nodes : Array (DagOp high)) where
  bs : Array ConeBox
  hsz : bs.size = nodes.size
  hval : ∀ (j : Nat) (hj : j < nodes.size), boxStep bs j nodes[j] = some (bs[j]'(hsz ▸ hj))

private def nodeFrames {high : Bool} : (op : DagOp high) →
    { arr : Array Mask // ∀ c, op = .carrier c →
      ∀ (s : Nat) (hs : s < arr.size),
        maskConfig arr[s] = evolve (rasterRule high) s (maskConfig c.carrier.seed) }
  | .carrier c =>
    let fr := c.buildPhaseFrames (quiet high)
    ⟨fr.1, fun c' heq => by injection heq with hc; subst hc; exact fr.2⟩
  | .empty => ⟨#[], fun _ h => by contradiction⟩
  | .reaction _ => ⟨#[], fun _ h => by contradiction⟩
  | .trans _ _ => ⟨#[], fun _ h => by contradiction⟩
  | .sym _ _ => ⟨#[], fun _ h => by contradiction⟩
  | .advance _ _ => ⟨#[], fun _ h => by contradiction⟩
  | .par _ _ => ⟨#[], fun _ h => by contradiction⟩
  | .array1D _ _ _ _ _ => ⟨#[], fun _ h => by contradiction⟩
  | .cond _ _ _ => ⟨#[], fun _ h => by contradiction⟩

private def admitLoop {high : Bool} (nodes : Array (DagOp high)) :
    (i : Nat) → (hi : i ≤ nodes.size) →
    (acc : Array ConeBox) → (hsz : acc.size = i) →
    (hval : ∀ (j : Nat) (hj : j < i),
      boxStep acc j (nodes[j]'(Nat.lt_of_lt_of_le hj hi)) = some (acc[j]'(hsz ▸ hj))) →
    Option (AdmitRes nodes)
  | i, hi, acc, hsz, hval =>
    if hlt : i < nodes.size then
      match hstep : boxStep acc i nodes[i] with
      | none => none
      | some B =>
        let acc' := acc.push B
        have hsz' : acc'.size = i + 1 := by rw [Array.size_push,hsz]
        have hval' : ∀ (j : Nat) (hj : j < i + 1),
            boxStep acc' j (nodes[j]'(by omega)) = some (acc'[j]'(hsz' ▸ hj)) := by
          intro j hj
          by_cases hji : j < i
          · have h1 : j < acc.size := hsz ▸ hji
            rw [boxStep_push acc B j (by omega),Array.getElem_push_lt h1]
            exact hval j hji
          · have hjeq : j = i := by omega
            subst hjeq
            have hlast : acc'[j]'(hsz' ▸ hj) = B := by
              simp [acc',Array.getElem_push,hsz]
            rw [boxStep_push acc B j (by omega),hlast]
            exact hstep
        admitLoop nodes (i + 1) (by omega) acc' hsz' hval'
    else
      have heq : i = nodes.size := by omega
      some ⟨acc, by rw [hsz,heq], fun j hj => by
        have hji : j < i := by omega
        exact hval j hji⟩
termination_by i => nodes.size - i

/-- Linear-time $O(|\text{nodes}|)$ symbolic causal admission for a `PlanarDAG`.
    Returns `none` cleanly if acyclicity, root validity, or causal cone
    isolation fails at any node. -/
def PlanarDAG.admit {high : Bool} (dag : PlanarDAG high) : Option (AdmittedDAG high) :=
  if hroot : dag.root < dag.nodes.size then
    match admitLoop dag.nodes 0 (Nat.zero_le _) #[] rfl
        (fun _ hj => False.elim (Nat.not_lt_zero _ hj)) with
    | none => none
    | some res =>
      let cache := dag.nodes.map (fun op => (nodeFrames op).1)
      have hcsz : cache.size = dag.nodes.size := Array.size_map ..
      have hce : ∀ (i : Nat) (hi : i < dag.nodes.size) (c : DynPlaced (rasterRule high)),
          dag.nodes[i] = .carrier c →
          ∀ (s : Nat) (hs : s < (cache[i]'(hcsz ▸ hi)).size),
            maskConfig (cache[i]'(hcsz ▸ hi))[s] =
              evolve (rasterRule high) s (maskConfig c.carrier.seed) := by
        intro i hi c hop s hs
        have hget : cache[i]'(hcsz ▸ hi) = (nodeFrames dag.nodes[i]).1 := Array.getElem_map ..
        have hs' : s < (nodeFrames dag.nodes[i]).1.size := hget ▸ hs
        simpa [hget] using (nodeFrames dag.nodes[i]).2 c hop s hs'
      some ⟨dag, res.bs, res.hsz, hroot, res.hval, cache, hcsz, hce⟩
  else none

namespace AdmittedDAG

def eval {high : Bool} (env : Nat → Bool) (A : AdmittedDAG high) : Config :=
  A.dag.eval env

def rootBox {high : Bool} (A : AdmittedDAG high) : ConeBox :=
  A.boxes[A.dag.root]'(A.size_eq ▸ A.root_lt)

/-- Every node of an `AdmittedDAG` stays inside its certified `ConeBox` for ALL
    external environments `env : Nat → Bool` and ALL time `t ∈ ℕ`. -/
theorem inConeAt {high : Bool} (A : AdmittedDAG high) (env : Nat → Bool) :
    ∀ (i : Nat) (hi : i < A.dag.nodes.size),
      ConeBox.InCone (rasterRule high) (A.boxes[i]'(A.size_eq ▸ hi)) (A.dag.evalAt env i) := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    have hv := A.valid i hi
    rw [PlanarDAG.evalAt,dif_pos hi]
    cases hop : A.dag.nodes[i] with
    | empty =>
      rw [hop] at hv; simp only [boxStep] at hv
      injection hv with hEq; rw [← hEq]
      exact ConeBox.inCone_empty (rasterRule high)
    | carrier c =>
      rw [hop] at hv; simp only [boxStep] at hv
      injection hv with hEq; rw [← hEq]
      exact c.inCone
    | reaction R =>
      rw [hop] at hv; simp only [boxStep] at hv
      injection hv with hEq; rw [← hEq]
      exact R.inCone
    | trans d a =>
      dsimp only
      rw [hop] at hv; simp only [boxStep] at hv
      by_cases ha : a < i ∧ a < A.boxes.size
      · rw [dif_pos ha] at hv; injection hv with hEq; rw [← hEq]
        rw [dif_pos ha.1]
        exact ConeBox.inCone_translate d (ih a ha.1 (Nat.lt_trans ha.1 hi))
      · rw [dif_neg ha] at hv; contradiction
    | sym f a =>
      dsimp only
      rw [hop] at hv; simp only [boxStep] at hv
      by_cases ha : a < i ∧ a < A.boxes.size
      · rw [dif_pos ha] at hv; injection hv with hEq; rw [← hEq]
        rw [dif_pos ha.1]
        exact ConeBox.inCone_transform f (ih a ha.1 (Nat.lt_trans ha.1 hi))
      · rw [dif_neg ha] at hv; contradiction
    | advance dt a =>
      dsimp only
      rw [hop] at hv; simp only [boxStep] at hv
      by_cases ha : a < i ∧ a < A.boxes.size
      · rw [dif_pos ha] at hv; injection hv with hEq; rw [← hEq]
        rw [dif_pos ha.1]
        exact ConeBox.inCone_advance (quiet high) dt (ih a ha.1 (Nat.lt_trans ha.1 hi))
      · rw [dif_neg ha] at hv; contradiction
    | par a b =>
      dsimp only
      rw [hop] at hv; simp only [boxStep] at hv
      by_cases hab : a < i ∧ b < i ∧ a < A.boxes.size ∧ b < A.boxes.size
      · rw [dif_pos hab] at hv
        by_cases hdisj : ConeBox.disjointForever (A.boxes[a]'hab.2.2.1) (A.boxes[b]'hab.2.2.2) = true
        · rw [if_pos hdisj] at hv; injection hv with hEq; rw [← hEq]
          rw [dif_pos ⟨hab.1,hab.2.1⟩]
          exact (ConeBox.disjointForever_sound (quiet high)
            (ih a hab.1 (Nat.lt_trans hab.1 hi))
            (ih b hab.2.1 (Nat.lt_trans hab.2.1 hi)) hdisj).2.2
        · rw [if_neg hdisj] at hv; contradiction
      · rw [dif_neg hab] at hv; contradiction
    | array1D ax n step phaseStep a =>
      dsimp only
      rw [hop] at hv; simp only [boxStep] at hv
      by_cases ha : a < i ∧ a < A.boxes.size
      · rw [dif_pos ha] at hv
        rw [dif_pos ha.1]
        exact (ConeBox.arrayAdmit_sound (quiet high) ax n step phaseStep
          (ih a ha.1 (Nat.lt_trans ha.1 hi)) hv).2
      · rw [dif_neg ha] at hv; contradiction
    | cond v a b =>
      dsimp only
      rw [hop] at hv; simp only [boxStep] at hv
      by_cases hab : a < i ∧ b < i ∧ a < A.boxes.size ∧ b < A.boxes.size
      · rw [dif_pos hab] at hv; injection hv with hEq; rw [← hEq]
        rw [dif_pos ⟨hab.1,hab.2.1⟩]
        cases env v
        · exact ConeBox.inCone_union_right (quiet high) (ih b hab.2.1 (Nat.lt_trans hab.2.1 hi))
        · exact ConeBox.inCone_union_left (quiet high) (ih a hab.1 (Nat.lt_trans hab.1 hi))
      · rw [dif_neg hab] at hv; contradiction

theorem inCone {high : Bool} (A : AdmittedDAG high) (env : Nat → Bool) :
    ConeBox.InCone (rasterRule high) A.rootBox (A.eval env) :=
  A.inConeAt env A.dag.root A.root_lt

/-- Linear-time DAG admission agrees identically with unrolled `PlanarExpr.admit`. -/
theorem unrollAt_admit {high : Bool} (A : AdmittedDAG high) :
    ∀ (i : Nat) (hi : i < A.dag.nodes.size),
      (A.dag.unrollAt i).admit = some (A.boxes[i]'(A.size_eq ▸ hi)) := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    have hv := A.valid i hi
    rw [PlanarDAG.unrollAt,dif_pos hi]
    cases hop : A.dag.nodes[i] with
    | empty =>
      rw [hop] at hv; simp only [boxStep] at hv
      injection hv with hEq; rw [← hEq]; rfl
    | carrier c =>
      rw [hop] at hv; simp only [boxStep] at hv
      injection hv with hEq; rw [← hEq]; rfl
    | reaction R =>
      rw [hop] at hv; simp only [boxStep] at hv
      injection hv with hEq; rw [← hEq]; rfl
    | trans d a =>
      dsimp only
      rw [hop] at hv; simp only [boxStep] at hv
      by_cases ha : a < i ∧ a < A.boxes.size
      · rw [dif_pos ha] at hv; injection hv with hEq; rw [← hEq]
        rw [dif_pos ha.1,PlanarExpr.admit,ih a ha.1 (Nat.lt_trans ha.1 hi)]; rfl
      · rw [dif_neg ha] at hv; contradiction
    | sym f a =>
      dsimp only
      rw [hop] at hv; simp only [boxStep] at hv
      by_cases ha : a < i ∧ a < A.boxes.size
      · rw [dif_pos ha] at hv; injection hv with hEq; rw [← hEq]
        rw [dif_pos ha.1,PlanarExpr.admit,ih a ha.1 (Nat.lt_trans ha.1 hi)]; rfl
      · rw [dif_neg ha] at hv; contradiction
    | advance dt a =>
      dsimp only
      rw [hop] at hv; simp only [boxStep] at hv
      by_cases ha : a < i ∧ a < A.boxes.size
      · rw [dif_pos ha] at hv; injection hv with hEq; rw [← hEq]
        rw [dif_pos ha.1,PlanarExpr.admit,ih a ha.1 (Nat.lt_trans ha.1 hi)]; rfl
      · rw [dif_neg ha] at hv; contradiction
    | par a b =>
      dsimp only
      rw [hop] at hv; simp only [boxStep] at hv
      by_cases hab : a < i ∧ b < i ∧ a < A.boxes.size ∧ b < A.boxes.size
      · rw [dif_pos hab] at hv
        by_cases hdisj : ConeBox.disjointForever (A.boxes[a]'hab.2.2.1) (A.boxes[b]'hab.2.2.2) = true
        · rw [if_pos hdisj] at hv; injection hv with hEq; rw [← hEq]
          rw [dif_pos ⟨hab.1,hab.2.1⟩,PlanarExpr.admit,
              ih a hab.1 (Nat.lt_trans hab.1 hi),
              ih b hab.2.1 (Nat.lt_trans hab.2.1 hi)]
          simp only [hdisj,ite_true]
        · rw [if_neg hdisj] at hv; contradiction
      · rw [dif_neg hab] at hv; contradiction
    | array1D ax n step phaseStep a =>
      dsimp only
      rw [hop] at hv; simp only [boxStep] at hv
      by_cases ha : a < i ∧ a < A.boxes.size
      · rw [dif_pos ha] at hv
        rw [dif_pos ha.1,PlanarExpr.admit,ih a ha.1 (Nat.lt_trans ha.1 hi)]
        exact hv
      · rw [dif_neg ha] at hv; contradiction
    | cond v a b =>
      dsimp only
      rw [hop] at hv; simp only [boxStep] at hv
      by_cases hab : a < i ∧ b < i ∧ a < A.boxes.size ∧ b < A.boxes.size
      · rw [dif_pos hab] at hv; injection hv with hEq; rw [← hEq]
        rw [dif_pos ⟨hab.1,hab.2.1⟩,PlanarExpr.admit,
            ih a hab.1 (Nat.lt_trans hab.1 hi),
            ih b hab.2.1 (Nat.lt_trans hab.2.1 hi)]
      · rw [dif_neg hab] at hv; contradiction

/-! ### O(1) symbolic time advance (`stepSymbolic`) -/

private theorem evalAt_push_lt {high : Bool} (env : Nat → Bool) (nodes : Array (DagOp high))
    (op : DagOp high) (r1 r2 : Nat) :
    ∀ (i : Nat), i < nodes.size →
      (⟨nodes.push op, r2⟩ : PlanarDAG high).evalAt env i = (⟨nodes, r1⟩ : PlanarDAG high).evalAt env i := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    have hi' : i < (nodes.push op).size := by rw [Array.size_push]; omega
    rw [PlanarDAG.evalAt,PlanarDAG.evalAt,dif_pos hi',dif_pos hi,Array.getElem_push_lt hi]
    cases nodes[i] with
    | empty => rfl
    | carrier _ => rfl
    | reaction _ => rfl
    | trans d a =>
      dsimp only
      by_cases ha : a < i
      · rw [dif_pos ha,dif_pos ha,ih a ha (Nat.lt_trans ha hi)]
      · rw [dif_neg ha,dif_neg ha]
    | sym f a =>
      dsimp only
      by_cases ha : a < i
      · rw [dif_pos ha,dif_pos ha,ih a ha (Nat.lt_trans ha hi)]
      · rw [dif_neg ha,dif_neg ha]
    | advance dt a =>
      dsimp only
      by_cases ha : a < i
      · rw [dif_pos ha,dif_pos ha,ih a ha (Nat.lt_trans ha hi)]
      · rw [dif_neg ha,dif_neg ha]
    | par a b =>
      dsimp only
      by_cases hab : a < i ∧ b < i
      · rw [dif_pos hab,dif_pos hab,ih a hab.1 (Nat.lt_trans hab.1 hi),ih b hab.2 (Nat.lt_trans hab.2 hi)]
      · rw [dif_neg hab,dif_neg hab]
    | array1D ax n step phaseStep a =>
      dsimp only
      by_cases ha : a < i
      · rw [dif_pos ha,dif_pos ha,ih a ha (Nat.lt_trans ha hi)]
      · rw [dif_neg ha,dif_neg ha]
    | cond v a b =>
      dsimp only
      by_cases hab : a < i ∧ b < i
      · rw [dif_pos hab,dif_pos hab,ih a hab.1 (Nat.lt_trans hab.1 hi),ih b hab.2 (Nat.lt_trans hab.2 hi)]
      · rw [dif_neg hab,dif_neg hab]

/-- Advance an `AdmittedDAG` symbolically by arbitrary `dt : Nat` in O(1)
    structural growth (+1 node, +1 `ConeBox`, 0 rule probes). -/
def stepSymbolic {high : Bool} (dt : Nat) (A : AdmittedDAG high) : AdmittedDAG high where
  dag := ⟨A.dag.nodes.push (.advance dt A.dag.root), A.dag.nodes.size⟩
  boxes := A.boxes.push (A.rootBox.advance dt)
  size_eq := by rw [Array.size_push,Array.size_push,A.size_eq]
  root_lt := by dsimp only; rw [Array.size_push]; omega
  valid := by
    intro i hi
    rw [Array.size_push] at hi
    by_cases hlt : i < A.dag.nodes.size
    · have hb : i < A.boxes.size := A.size_eq ▸ hlt
      rw [Array.getElem_push_lt hlt,Array.getElem_push_lt hb,
          boxStep_push A.boxes (A.rootBox.advance dt) i (by omega)]
      exact A.valid i hlt
    · have heq : i = A.dag.nodes.size := by omega
      subst heq
      rw [Array.getElem_push_eq]
      simp only [boxStep]
      have hr1 : A.dag.root < A.dag.nodes.size := A.root_lt
      have hr2 : A.dag.root < (A.boxes.push (A.rootBox.advance dt)).size := by
        rw [Array.size_push,A.size_eq]; omega
      rw [dif_pos ⟨hr1,hr2⟩,Array.getElem_push_lt (A.size_eq ▸ hr1)]
      have heqB : (A.boxes.push (A.rootBox.advance dt))[A.dag.nodes.size]'(by rw [Array.size_push,A.size_eq]; omega) =
          A.rootBox.advance dt := by
        simp [Array.getElem_push,A.size_eq]
      rw [heqB]; rfl
  carrierCache := A.carrierCache.push #[]
  cache_size := by rw [Array.size_push,Array.size_push,A.cache_size]
  cache_exact := by
    intro i hi c hop s hs
    rw [Array.size_push] at hi
    by_cases hlt : i < A.dag.nodes.size
    · have hc : i < A.carrierCache.size := A.cache_size ▸ hlt
      rw [Array.getElem_push_lt hlt] at hop
      have hget : (A.carrierCache.push #[])[i]'(by rw [Array.size_push,A.cache_size]; omega) =
          A.carrierCache[i]'hc := Array.getElem_push_lt hc
      have hs' : s < (A.carrierCache[i]'hc).size := hget ▸ hs
      simpa [hget] using A.cache_exact i hlt c hop s hs'
    · have heq : i = A.dag.nodes.size := by omega
      subst heq
      rw [Array.getElem_push_eq] at hop
      contradiction

theorem eval_stepSymbolic {high : Bool} (dt : Nat) (A : AdmittedDAG high) (env : Nat → Bool) :
    (A.stepSymbolic dt).eval env = evolve (rasterRule high) dt (A.eval env) := by
  unfold eval PlanarDAG.eval stepSymbolic
  dsimp only
  have hlt : A.dag.nodes.size < (A.dag.nodes.push (.advance dt A.dag.root)).size := by
    rw [Array.size_push]; omega
  rw [PlanarDAG.evalAt,dif_pos hlt,Array.getElem_push_eq]
  simp only [dif_pos A.root_lt]
  rw [evalAt_push_lt env A.dag.nodes (.advance dt A.dag.root) A.dag.root A.dag.nodes.size
      A.dag.root A.root_lt]

/-! ### Exact O(depth) point query & terminating finite-window decoding -/

/-- Exact O(depth) point query at arbitrary generation `t : Nat` and spatial
    coordinate `p : Point`, returning `(bit, nodeVisits)`.
    Combines per-node `ConeBox.containsAt` early rejection, O(1) precomputed
    carrier phase-frame lookup, short-circuit `par`, branch-selecting `cond`,
    and `ConeBox.arrayInvertIndex` O(1) unique Euclidean index inversion. -/
def queryAt {high : Bool} (env : Nat → Bool) (A : AdmittedDAG high) :
    Nat → Nat → Point → Bool × Nat
  | i, t, p =>
    if hi : i < A.dag.nodes.size then
      let B := A.boxes[i]'(A.size_eq ▸ hi)
      if B.containsAt t p then
        match A.dag.nodes[i] with
        | .empty => (false, 1)
        | .carrier c => (c.queryWithFrames (A.carrierCache[i]'(A.cache_size ▸ hi)) t p, 1)
        | .reaction R => (R.queryDirect t p, 1)
        | .trans d a =>
          if ha : a < i then
            let (b, v) := queryAt env A a t (sub p d)
            (b, 1 + v)
          else (false, 1)
        | .sym f a =>
          if ha : a < i then
            let (b, v) := queryAt env A a t (f.read p)
            (b, 1 + v)
          else (false, 1)
        | .advance dt a =>
          if ha : a < i then
            let (b, v) := queryAt env A a (dt + t) p
            (b, 1 + v)
          else (false, 1)
        | .par a b =>
          if hab : a < i ∧ b < i then
            let (b1, v1) := queryAt env A a t p
            if b1 then (true, 1 + v1)
            else
              let (b2, v2) := queryAt env A b t p
              (b2, 1 + v1 + v2)
          else (false, 1)
        | .array1D ax n step phaseStep a =>
          if ha : a < i then
            let Ba := A.boxes[a]'(A.size_eq ▸ Nat.lt_trans ha hi)
            match ConeBox.arrayInvertIndex ax n step phaseStep Ba t p with
            | none => (false, 1)
            | some k =>
              let (b, v) := queryAt env A a (k * phaseStep + t)
                (sub p ((k : Int) * step.1, (k : Int) * step.2))
              (b, 1 + v)
          else (false, 1)
        | .cond v a b =>
          if hab : a < i ∧ b < i then
            if env v then
              let (res, vis) := queryAt env A a t p
              (res, 1 + vis)
            else
              let (res, vis) := queryAt env A b t p
              (res, 1 + vis)
          else (false, 1)
      else (false, 1)
    else (false, 1)
termination_by i => i

theorem queryAt_exact {high : Bool} (env : Nat → Bool) (A : AdmittedDAG high) :
    ∀ (i : Nat), i < A.dag.nodes.size → ∀ (t : Nat) (p : Point),
      (A.queryAt env i t p).1 = evolve (rasterRule high) t (A.dag.evalAt env i) p := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi t p
    have hcone := A.inConeAt env i hi
    have hv := A.valid i hi
    rw [queryAt,dif_pos hi]
    dsimp only
    cases hbox : (A.boxes[i]'(A.size_eq ▸ hi)).containsAt t p with
    | false =>
      exact (ConeBox.containsAt_false_not_live (quiet high) hcone t p hbox).symm
    | true =>
      rw [if_pos rfl,PlanarDAG.evalAt,dif_pos hi]
      cases hop : A.dag.nodes[i] with
      | empty =>
        rw [steady (rasterRule high) emptyConfig (step_empty _ (quiet high)) t]; rfl
      | carrier c =>
        exact c.queryWithFrames_exact (quiet high) (A.carrierCache[i]'(A.cache_size ▸ hi))
          (A.cache_exact i hi c hop) t p
      | reaction R =>
        exact R.queryDirect_exact t p
      | trans d a =>
        dsimp only
        rw [hop] at hv; simp only [boxStep] at hv
        by_cases ha : a < i ∧ a < A.boxes.size
        · rw [dif_pos ha.1,dif_pos ha.1]
          rw [evolve_shift,shift]
          exact ih a ha.1 (Nat.lt_trans ha.1 hi) t (sub p d)
        · rw [dif_neg ha] at hv; contradiction
      | sym f a =>
        dsimp only
        rw [hop] at hv; simp only [boxStep] at hv
        by_cases ha : a < i ∧ a < A.boxes.size
        · rw [dif_pos ha.1,dif_pos ha.1]
          rw [evolve_reindex (rasterRule high) f.read (frameRead_add f) (frameRead_moore f)]
          exact ih a ha.1 (Nat.lt_trans ha.1 hi) t (f.read p)
        · rw [dif_neg ha] at hv; contradiction
      | advance dt a =>
        dsimp only
        rw [hop] at hv; simp only [boxStep] at hv
        by_cases ha : a < i ∧ a < A.boxes.size
        · rw [dif_pos ha.1,dif_pos ha.1]
          rw [← evolve_add]
          exact ih a ha.1 (Nat.lt_trans ha.1 hi) (dt + t) p
        · rw [dif_neg ha] at hv; contradiction
      | par a b =>
        dsimp only
        rw [hop] at hv; simp only [boxStep] at hv
        by_cases hab : a < i ∧ b < i ∧ a < A.boxes.size ∧ b < A.boxes.size
        · rw [dif_pos hab] at hv
          by_cases hdisj : ConeBox.disjointForever (A.boxes[a]'hab.2.2.1) (A.boxes[b]'hab.2.2.2) = true
          · rw [dif_pos ⟨hab.1,hab.2.1⟩,dif_pos ⟨hab.1,hab.2.1⟩]
            have hmerge := (ConeBox.disjointForever_sound (quiet high)
              (A.inConeAt env a (Nat.lt_trans hab.1 hi))
              (A.inConeAt env b (Nat.lt_trans hab.2.1 hi)) hdisj).2.1 t
            rw [hmerge]
            have haEq := ih a hab.1 (Nat.lt_trans hab.1 hi) t p
            have hbEq := ih b hab.2.1 (Nat.lt_trans hab.2.1 hi) t p
            cases hq1 : (A.queryAt env a t p).1
            · rw [hq1] at haEq
              simp only [Bool.false_eq_true,ite_false,merge,← haEq,Bool.false_or]
              exact hbEq
            · rw [hq1] at haEq
              simp only [ite_true,merge,← haEq,Bool.true_or]
          · rw [if_neg hdisj] at hv; contradiction
        · rw [dif_neg hab] at hv; contradiction
      | array1D ax n step phaseStep a =>
        dsimp only
        rw [hop] at hv; simp only [boxStep] at hv
        by_cases ha : a < i ∧ a < A.boxes.size
        · rw [dif_pos ha] at hv
          rw [dif_pos ha.1,dif_pos ha.1]
          have hinv := ConeBox.arrayInvertIndex_exact (quiet high) ax n step phaseStep
            (A.inConeAt env a (Nat.lt_trans ha.1 hi)) hv t p
          rw [hinv]
          cases ConeBox.arrayInvertIndex ax n step phaseStep (A.boxes[a]'(A.size_eq ▸ Nat.lt_trans ha.1 hi)) t p with
          | none => rfl
          | some k =>
            dsimp only
            rw [evolve_shift,shift]
            exact ih a ha.1 (Nat.lt_trans ha.1 hi) (k * phaseStep + t)
              (sub p ((k : Int) * step.1, (k : Int) * step.2))
        · rw [dif_neg ha] at hv; contradiction
      | cond v a b =>
        dsimp only
        rw [hop] at hv; simp only [boxStep] at hv
        by_cases hab : a < i ∧ b < i ∧ a < A.boxes.size ∧ b < A.boxes.size
        · rw [dif_pos ⟨hab.1,hab.2.1⟩,dif_pos ⟨hab.1,hab.2.1⟩]
          cases hvB : env v
          · simp only [Bool.false_eq_true,ite_false]
            exact ih b hab.2.1 (Nat.lt_trans hab.2.1 hi) t p
          · simp only [ite_true]
            exact ih a hab.1 (Nat.lt_trans hab.1 hi) t p
        · rw [dif_neg hab] at hv; contradiction

/-- Root point query at arbitrary generation `t : Nat` and coordinate `p : Point`. -/
def queryPoint {high : Bool} (env : Nat → Bool) (A : AdmittedDAG high)
    (t : Nat) (p : Point) : Bool × Nat :=
  A.queryAt env A.dag.root t p

theorem queryPoint_exact {high : Bool} (env : Nat → Bool) (A : AdmittedDAG high)
    (t : Nat) (p : Point) :
    (A.queryPoint env t p).1 = evolve (rasterRule high) t (A.eval env) p :=
  A.queryAt_exact env A.dag.root A.root_lt t p

private def queryRowLoop {high : Bool} (env : Nat → Bool) (A : AdmittedDAG high)
    (t : Nat) (x0 y : Int) : Nat → Mask × Nat → Mask × Nat
  | 0, acc => acc
  | w + 1, (m, visits) =>
    let p : Point := (x0 + (w : Int), y)
    let (bit, v) := A.queryPoint env t p
    let m' := if bit then m.insert p else m
    queryRowLoop env A t x0 y w (m', visits + v)

private theorem queryRowLoop_mem {high : Bool} (env : Nat → Bool) (A : AdmittedDAG high)
    (t : Nat) (x0 y : Int) (w : Nat) (m : Mask) (visits : Nat) (p : Point) :
    p ∈ (queryRowLoop env A t x0 y w (m, visits)).1 ↔
      p ∈ m ∨ (p.2 = y ∧ x0 ≤ p.1 ∧ p.1 < x0 + (w : Int) ∧
        evolve (rasterRule high) t (A.eval env) p = true) := by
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
    have hq := A.queryPoint_exact env t (x0 + (w : Int), y)
    constructor
    · rintro (hins | ⟨hy,hx1,hx2,hlive⟩)
      · by_cases hb : (A.queryPoint env t (x0 + (w : Int), y)).1 = true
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
        by_cases hb : (A.queryPoint env t (x0 + (w : Int), y)).1 = true
        · rw [if_pos hb,Std.TreeSet.mem_insert]; exact Or.inr hm
        · rw [if_neg hb]; exact hm
      · by_cases hlt : p.1 < x0 + (w : Int)
        · exact Or.inr ⟨hy,hx1,hlt,hlive⟩
        · have hpEq : p = (x0 + (w : Int), y) := by
            apply Prod.ext <;> omega
          subst hpEq
          left
          have hb : (A.queryPoint env t (x0 + (w : Int), y)).1 = true := by
            rw [hq]; exact hlive
          rw [if_pos hb,Std.TreeSet.mem_insert,Std.compare_eq_iff_eq]
          exact Or.inl rfl

private def queryWindowLoop {high : Bool} (env : Nat → Bool) (A : AdmittedDAG high)
    (t : Nat) (x0 y0 : Int) (w : Nat) : Nat → Mask × Nat → Mask × Nat
  | 0, acc => acc
  | h + 1, acc =>
    let acc' := queryRowLoop env A t x0 (y0 + (h : Int)) w acc
    queryWindowLoop env A t x0 y0 w h acc'

private theorem queryWindowLoop_mem {high : Bool} (env : Nat → Bool) (A : AdmittedDAG high)
    (t : Nat) (x0 y0 : Int) (w h : Nat) (m : Mask) (visits : Nat) (p : Point) :
    p ∈ (queryWindowLoop env A t x0 y0 w h (m, visits)).1 ↔
      p ∈ m ∨ (x0 ≤ p.1 ∧ p.1 < x0 + (w : Int) ∧ y0 ≤ p.2 ∧ p.2 < y0 + (h : Int) ∧
        evolve (rasterRule high) t (A.eval env) p = true) := by
  induction h generalizing m visits with
  | zero =>
    simp only [queryWindowLoop,Int.natCast_zero,Int.add_zero]
    constructor
    · intro h; exact Or.inl h
    · rintro (h | ⟨_,_,h1,h2,_⟩)
      · exact h
      · omega
  | succ h ih =>
    unfold queryWindowLoop
    dsimp only
    rw [ih,queryRowLoop_mem]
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

/-- Terminating finite-window decoder: returns `(mask, totalNodeVisits)` for
    the exact live cells inside `[x0, x0 + w) × [y0, y0 + h)` at arbitrary tick `t`. -/
def queryWindow {high : Bool} (env : Nat → Bool) (A : AdmittedDAG high)
    (t : Nat) (x0 y0 : Int) (w h : Nat) : Mask × Nat :=
  queryWindowLoop env A t x0 y0 w h (maskEmpty, 0)

theorem queryWindow_exact {high : Bool} (env : Nat → Bool) (A : AdmittedDAG high)
    (t : Nat) (x0 y0 : Int) (w h : Nat) (p : Point) :
    p ∈ (A.queryWindow env t x0 y0 w h).1 ↔
      x0 ≤ p.1 ∧ p.1 < x0 + (w : Int) ∧ y0 ≤ p.2 ∧ p.2 < y0 + (h : Int) ∧
      evolve (rasterRule high) t (A.eval env) p = true := by
  unfold queryWindow
  rw [queryWindowLoop_mem]
  simp only [mem_maskEmpty,false_or]

/-! ### Universal `PlanarResidual.CertifiedTile` bridge -/

/-- Any causally admitted shared 2D DAG induces a zero-defect `CertifiedTile`
    on EVERY adaptive `Mesh` with arbitrary step durations `stepDur : Nat → Nat`
    and EVERY external environment `env : Nat → Bool`. -/
def toCertifiedTile {high : Bool} (A : AdmittedDAG high) (env : Nat → Bool)
    (stepDur : Nat → Nat) :
    CertifiedTile ⟨rasterRule high, stepDur⟩ where
  trace := fun z =>
    (A.queryPoint env ((Mesh.mk (rasterRule high) stepDur).time z.1) z.2).1
  defects := fun _ => maskEmpty
  exact := by
    have hlayer (k : Nat) :
        CVLab.layer (fun z =>
          (A.queryPoint env ((Mesh.mk (rasterRule high) stepDur).time z.1) z.2).1) k =
        evolve (rasterRule high) ((Mesh.mk (rasterRule high) stepDur).time k) (A.eval env) := by
      funext p
      exact A.queryPoint_exact env ((Mesh.mk (rasterRule high) stepDur).time k) p
    intro n p
    have hfire : (Mesh.mk (rasterRule high) stepDur).fire n
        (CVLab.layer (fun z =>
          (A.queryPoint env ((Mesh.mk (rasterRule high) stepDur).time z.1) z.2).1) n) p =
        CVLab.layer (fun z =>
          (A.queryPoint env ((Mesh.mk (rasterRule high) stepDur).time z.1) z.2).1) (n + 1) p := by
      rw [hlayer n,hlayer (n + 1),Mesh.fire,← evolve_add]
      rfl
    simp [mem_maskEmpty,defect,hfire,CVLab.layer]

end AdmittedDAG

/-! ### Explicit separate cost accounting (`DagCost`) and DAG builder utilities -/

private def natBits (n : Nat) : Nat :=
  if n == 0 then 1 else Nat.log2 n + 1

private def intBits (z : Int) : Nat :=
  1 + natBits z.natAbs

/-- Explicit structural representation cost metrics (kept strictly separate
    from query/readout `nodeVisits` and leaf evolution work). -/
structure DagCost where
  nodeCount : Nat
  edgeCount : Nat
  varCount : Nat
  carrierNodes : Nat
  reactionNodes : Nat
  arrayNodes : Nat
  paramBits : Nat
  maxDenominator : Nat
  deriving Repr

def AdmittedDAG.cost {high : Bool} (A : AdmittedDAG high) : DagCost :=
  let (edges, carriers, reactions, arrays, pBits) :=
    A.dag.nodes.foldl (fun (e, c, r, a, b) op =>
      match op with
      | .empty => (e, c, r, a, b)
      | .carrier p =>
        (e, c + 1, r, a, b + intBits p.origin.1 + intBits p.origin.2 + natBits p.phase + natBits p.carrier.period)
      | .reaction R =>
        (e, c, r + 1, a, b + natBits R.settleTicks + R.init.size)
      | .trans d _ => (e + 1, c, r, a, b + intBits d.1 + intBits d.2)
      | .sym _ _ => (e + 1, c, r, a, b + 3)
      | .advance dt _ => (e + 1, c, r, a, b + natBits dt)
      | .par _ _ => (e + 2, c, r, a, b)
      | .array1D _ n step phaseStep _ =>
        (e + 1, c, r, a + 1, b + natBits n + intBits step.1 + intBits step.2 + natBits phaseStep)
      | .cond v _ _ => (e + 2, c, r, a, b + natBits v)) (0, 0, 0, 0, 0)
  let maxDen := A.boxes.foldl (fun acc B => max acc B.denom) 1
  ⟨A.dag.nodes.size, edges, A.dag.vars.length, carriers, reactions, arrays, pBits, maxDen⟩

/-- Ergonomic topological DAG builder guaranteeing strict `< i` references. -/
structure DagBuilder (high : Bool) where
  nodes : Array (DagOp high)

namespace DagBuilder

def empty (high : Bool) : DagBuilder high := ⟨#[]⟩

def push {high : Bool} (b : DagBuilder high) (op : DagOp high) : DagBuilder high × Nat :=
  (⟨b.nodes.push op⟩, b.nodes.size)

def addEmpty {high : Bool} (b : DagBuilder high) : DagBuilder high × Nat :=
  b.push .empty

def addCarrier {high : Bool} (b : DagBuilder high) (c : DynPlaced (rasterRule high)) : DagBuilder high × Nat :=
  b.push (.carrier c)

def addReaction {high : Bool} (b : DagBuilder high) (R : Reaction high) : DagBuilder high × Nat :=
  b.push (.reaction R)

def addTrans {high : Bool} (b : DagBuilder high) (d : Point) (a : Nat) : DagBuilder high × Nat :=
  b.push (.trans d a)

def addSym {high : Bool} (b : DagBuilder high) (f : Frame) (a : Nat) : DagBuilder high × Nat :=
  b.push (.sym f a)

def addAdvance {high : Bool} (b : DagBuilder high) (dt : Nat) (a : Nat) : DagBuilder high × Nat :=
  b.push (.advance dt a)

def addPar {high : Bool} (b : DagBuilder high) (a c : Nat) : DagBuilder high × Nat :=
  b.push (.par a c)

def addArray1D {high : Bool} (b : DagBuilder high) (ax : ConeAxis) (n : Nat)
    (step : Point) (phaseStep : Nat) (a : Nat) : DagBuilder high × Nat :=
  b.push (.array1D ax n step phaseStep a)

def addCond {high : Bool} (b : DagBuilder high) (v a c : Nat) : DagBuilder high × Nat :=
  b.push (.cond v a c)

/-- Build a depth-`depth` binary-doubling shared DAG representing $2^{\text{depth}}$
    copies of node `base` spaced by `step` along `0, 1, ..., 2^depth - 1`
    using only `2 * depth` extra nodes! -/
def addBinaryDouble {high : Bool} (b : DagBuilder high) (step : Point) :
    Nat → Nat → DagBuilder high × Nat
  | 0, cur => (b, cur)
  | depth + 1, cur =>
    let (b1, shifted) := b.addTrans step cur
    let (b2, paired) := b1.addPar cur shifted
    b2.addBinaryDouble (2 * step.1, 2 * step.2) depth paired

def finish {high : Bool} (b : DagBuilder high) (root : Nat) : PlanarDAG high :=
  ⟨b.nodes, root⟩

/-- Compile any `PlanarExpr` into a `PlanarDAG`. -/
def addExpr {high : Bool} (b : DagBuilder high) : PlanarExpr high → DagBuilder high × Nat
  | .empty => b.addEmpty
  | .carrier c => b.addCarrier c
  | .reaction R => b.addReaction R
  | .trans d e =>
    let (b1, i) := b.addExpr e
    b1.addTrans d i
  | .sym f e =>
    let (b1, i) := b.addExpr e
    b1.addSym f i
  | .advance dt e =>
    let (b1, i) := b.addExpr e
    b1.addAdvance dt i
  | .par e1 e2 =>
    let (b1, i1) := b.addExpr e1
    let (b2, i2) := b1.addExpr e2
    b2.addPar i1 i2
  | .array1D ax n step phaseStep e =>
    let (b1, i) := b.addExpr e
    b1.addArray1D ax n step phaseStep i
  | .cond v eT eF =>
    let (b1, iT) := b.addExpr eT
    let (b2, iF) := b1.addExpr eF
    b2.addCond v iT iF

end DagBuilder

def PlanarDAG.ofExpr {high : Bool} (e : PlanarExpr high) : PlanarDAG high :=
  let (b, r) := (DagBuilder.empty high).addExpr e
  b.finish r

end CVLab.PlanarCompose
