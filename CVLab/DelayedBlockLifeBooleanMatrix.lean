import CVLab.DelayedBlockLifeHistoryIndex
import CVLab.MiddleRowInterface

namespace CVLab.DelayedBlocks.Dense.Named.LifeHistory.BooleanMatrix

open NamedDownwardFactors
open LifeIndependent (Edges LifeProgram)
open IndependentEncoding (Independent)

variable {l r n : Nat}

private def askOn (g : Edges n) (vs : List (Fin n)) : List Observation :=
  vs.map fun v => probe g (.inl v) true

private theorem matches_on {g : Edges n} (p : LifeProgram g) (vs : List (Fin n)) :
    p.Matches (askOn g vs) ↔ ∀ v ∈ vs, reading p (.inl v) = true := by
  constructor
  · exact fun h v mem => (probe_exact ..).mp (h _ (List.mem_map_of_mem mem))
  · intro h o mem
    obtain ⟨v,inVs,rfl⟩ := List.mem_map.mp mem
    exact (probe_exact ..).mpr (h v inVs)

private theorem feasible_on (g : Edges n) (vs : List (Fin n)) :
    Feasible g (askOn g vs) ↔ Independent g.toList vs.contains := by
  constructor
  · rintro ⟨p,ok⟩ e mem
    obtain ⟨k,h,rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList.mp mem)
    let j : Fin g.size := ⟨k,h⟩
    have valid := legal_reading p j
    change sideRule (reading p (.inl g[k].1)) (reading p (.inl g[k].2)) (reading p (.inr j)) = true at valid
    by_cases u : g[k].1 ∈ vs <;> by_cases v : g[k].2 ∈ vs <;> simp_all [List.contains_iff_mem]
    have on_ := (matches_on ..).mp ok
    simp [sideRule,on_ _ u,on_ _ v] at valid
  · intro valid
    let p := LifeIndependent.program g vs.contains (fun _ => false) valid
    refine ⟨p,(matches_on ..).mpr (fun v listed => ?_)⟩
    change ((LifeIndependent.program g _ _ _).values.get (LifeIndependent.vertex g.size v)).above = true
    rw [LifeIndependent.program_values,LifeIndependent.extend_vertex,List.contains_iff_mem.mpr listed]
    rfl

abbrev Arcs (l r : Nat) := List (Fin l × Fin r)

/-- Left and right vertices occupy distinct names. Repeated arcs remain
    distinct auxiliary names in the physical graph. -/
def layout (arcs : Arcs l r) : Edges (l+r) :=
  (arcs.map fun e => (e.1.castAdd r,e.2.natAdd l)).toArray

private def vertices (us : List (Fin l)) (vs : List (Fin r)) :=
  us.map (Fin.castAdd r) ++ vs.map (Fin.natAdd l)

def history (arcs : Arcs l r) (us : List (Fin l)) (vs : List (Fin r)) :=
  askOn (layout arcs) (vertices us vs)

private theorem separate (u : Fin l) (v : Fin r) : u.castAdd r ≠ v.natAdd l := by
  intro eq
  have h := congrArg Fin.val eq
  change u.val = l+v.val at h
  omega

private theorem left_mem (us : List (Fin l)) (vs : List (Fin r)) (u : Fin l) :
    u.castAdd r ∈ vertices us vs ↔ u ∈ us := by
  have inj (a b : Fin l) : a.castAdd r = b.castAdd r ↔ a = b := by simp [Fin.ext_iff,Fin.castAdd]
  simp [vertices,List.mem_map,inj,separate,fun v => Ne.symm (separate u v)]

private theorem right_mem (us : List (Fin l)) (vs : List (Fin r)) (v : Fin r) :
    v.natAdd l ∈ vertices us vs ↔ v ∈ vs := by
  have inj (a b : Fin r) : a.natAdd l = b.natAdd l ↔ a = b := by simp [Fin.ext_iff,Fin.natAdd]
  simp [vertices,List.mem_map,inj,separate]

/-- One physical program meets all selected row and column probes exactly
    when their Cartesian product misses the support of the binary matrix. -/
theorem feasible_iff (arcs : Arcs l r) (us : List (Fin l)) (vs : List (Fin r)) :
    Feasible (layout arcs) (history arcs us vs) ↔ ∀ u ∈ us, ∀ v ∈ vs, (u,v) ∉ arcs := by
  rw [history,feasible_on]
  simp only [Independent,layout,List.toList_toArray,List.mem_map]
  constructor
  · intro h u hu v hv edge
    have invalid := h _ ⟨(u,v),edge,rfl⟩
    simp [left_mem,right_mem,hu,hv] at invalid
  · rintro h _ ⟨⟨u,v⟩,edge,rfl⟩
    by_cases hu : u ∈ us <;> by_cases hv : v ∈ vs
    · exact (h u hu v hv edge).elim
    all_goals simp_all [List.contains_iff_mem,left_mem,right_mem]

def productBit (arcs : Arcs l r) (us : List (Fin l)) (v : Fin r) : Bool :=
  arcs.any fun e => us.contains e.1 && e.2 == v

theorem productBit_exact (arcs : Arcs l r) (us : List (Fin l)) (v : Fin r) :
    productBit arcs us v = false ↔ Feasible (layout arcs) (history arcs us [v]) := by
  rw [feasible_iff]
  simp only [List.mem_singleton,forall_eq]
  constructor
  · intro clear u hu mem
    have overlap : productBit arcs us v = true := List.any_eq_true.mpr ⟨(u,v),mem,by simp [hu]⟩
    simp [clear] at overlap
  · intro disjoint
    cases found : productBit arcs us v with
    | false => rfl
    | true =>
      obtain ⟨⟨u,x⟩,mem,yes⟩ := List.any_eq_true.mp found
      obtain ⟨hu,rfl⟩ : u ∈ us ∧ x = v := by simpa using yes
      exact (disjoint u hu mem).elim

/-- The same cached prefix serves all columns of the Boolean vector-matrix product. -/
theorem product_read (arcs : Arcs l r) (us : List (Fin l)) (v : Fin r) (atlas : Atlas false) :
    response (summary (layout arcs) atlas (history arcs us [])) (.inl (v.natAdd l)) true =
      !(productBit arcs us v) := by
  apply Bool.eq_iff_iff.mpr
  rw [summary_probe,Bool.not_eq_true']
  have append : history arcs us [] ++ [probe (layout arcs) (.inl (v.natAdd l)) true] = history arcs us [v] := by
    simp [history,askOn,vertices]
  rw [append,productBit_exact]

/-- Reuse one version of the reverse index for each coordinate of the output. -/
def column (arcs : Arcs l r) {ix : ReverseIndex.Index (layout arcs)}
    (state : ReverseIndex.State ix) (v : Fin r) :=
  !(response (ReverseIndex.decode state) (.inl (v.natAdd l)) true)

theorem cached_product (arcs : Arcs l r) (us : List (Fin l)) (v : Fin r)
    (prepared : Incremental.Prepared (layout arcs)) (ix : ReverseIndex.Index (layout arcs))
    (atlas : Atlas false) (prior : ReverseIndex.State ix)
    (base : ReverseIndex.decode prior = summary (layout arcs) atlas []) :
    column arcs (ReverseIndex.replay prepared ix atlas prior (history arcs us [])) v = productBit arcs us v := by
  unfold column
  rw [ReverseIndex.replay_summary prepared ix atlas prior [] _ base,List.nil_append,product_read,Bool.not_not]

abbrev Matrix (l r : Nat) := Fin l → Fin r → Bool

private def cells (l r : Nat) : List (Fin l × Fin r) :=
  (List.finRange l).flatMap fun u => (List.finRange r).map (u,·)

private theorem cells_length (l r : Nat) : (cells l r).length = l*r := by
  have count (us : List (Fin l)) : (us.flatMap (fun u => (List.finRange r).map (u,·))).length = us.length*r := by
    induction us with
    | nil => simp
    | cons u us ih => simp [List.flatMap_cons,ih,Nat.succ_mul,Nat.add_comm]
  simp [cells,count]

/-- One edge slot per input bit. A zero sends its edge to two unobserved
    dummy vertices so every matrix of this shape has identical probe addresses. -/
def padded (m : Matrix l r) : Arcs (l+1) (r+1) :=
  (cells l r).map fun (u,v) =>
    if m u v then (u.castSucc,v.castSucc) else (Fin.last l,Fin.last r)

private theorem padded_mem (m : Matrix l r) (u : Fin l) (v : Fin r) :
    (u.castSucc,v.castSucc) ∈ padded m ↔ m u v = true := by
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,_,eq⟩ := List.mem_map.mp h
    change (if m a b then _ else _) = _ at eq
    split at eq
    · rename_i yes
      obtain ⟨left,right⟩ := Prod.mk.inj eq
      have e₁ : a = u := Fin.ext (congrArg (Fin.val (n := l+1)) left)
      have e₂ : b = v := Fin.ext (congrArg (Fin.val (n := r+1)) right)
      simpa [e₁,e₂] using yes
    · have bad := congrArg (fun p : Fin (l+1) × Fin (r+1) => p.1.val) eq
      change l = u.val at bad
      omega
  · intro yes
    apply List.mem_map.mpr
    exact ⟨(u,v),List.mem_flatMap.mpr ⟨u,mem_finRange u,List.mem_map.mpr ⟨v,mem_finRange v,rfl⟩⟩,by simp [yes]⟩

private def addressProbe (edges name : Nat) : Observation :=
  ⟨0,add (0,2) (IndexedStrips.Tight2.translation (dx false) (dy false)
      (((3*(2*edges+name) : Nat) : Int),0)),true⟩

def pairQuery (u : Fin l) (v : Fin r) : List Observation :=
  [addressProbe (l*r) u.val,addressProbe (l*r) (l+1+v.val)]

theorem shared_query (m : Matrix l r) (u : Fin l) (v : Fin r) :
    history (padded m) [u.castSucc] [v.castSucc] = pairQuery u v := by
  simp [pairQuery,addressProbe,history,askOn,vertices,probe,LifeIndependent.address,layout,padded,cells_length,Fin.natAdd]

theorem pair_exact (m : Matrix l r) (u : Fin l) (v : Fin r) :
    Feasible (layout (padded m)) (pairQuery u v) ↔ m u v = false := by
  rw [← shared_query m,feasible_iff]
  simp [padded_mem]

def unpack (l r : Nat) (w : Fin (2^(l*r))) : Matrix l r :=
  fun u v => w.val.testBit (u.val*r+v.val)

/-- Capacity for variable layouts, with one shared decoder and genuinely
    identical physical queries. The rule, dimensions and addressing are shared. -/
theorem layout_capacity (l r labels : Nat) (atlas : Atlas false) :
    (∃ (encode : Fin (2^(l*r)) → Fin labels) (answer : Fin labels → List Observation → Bool),
      ∀ w (u : Fin l) (v : Fin r), answer (encode w) (pairQuery u v) = true ↔
        Feasible (layout (padded (unpack l r w))) (pairQuery u v)) ↔ 2^(l*r) ≤ labels := by
  constructor
  · rintro ⟨encode,answer,correct⟩
    apply finCode_card_le encode
    intro a b same
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases inside : k < l*r
    · have pos : 0 < r := by cases r <;> simp_all
      let u : Fin l := ⟨k/r,(Nat.div_lt_iff_lt_mul pos).mpr inside⟩
      let v : Fin r := ⟨k%r,Nat.mod_lt _ pos⟩
      have index : u.val*r+v.val = k := by
        change k/r*r+k%r = k
        rw [Nat.mul_comm]; exact Nat.div_add_mod k r
      have ha := (correct a u v).trans (pair_exact ..)
      have hb := (correct b u v).trans (pair_exact ..)
      rw [same] at ha
      have eq := ha.symm.trans hb
      simp only [unpack,index] at eq
      cases x : a.val.testBit k <;> cases y : b.val.testBit k <;> simp_all
    · have le := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt inside)
      exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le a.isLt le)).trans
        (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b.isLt le)).symm
  · intro enough
    let encode := fun w : Fin (2^(l*r)) => Fin.castLE enough w
    let answer := fun (key : Fin labels) (qs : List Observation) =>
      if valid : key.val < 2^(l*r) then
        (summary (layout (padded (unpack l r ⟨key.val,valid⟩))) atlas qs).isSome
      else false
    refine ⟨encode,answer,fun w u v => ?_⟩
    have bound : (encode w).val < 2^(l*r) := w.isLt
    simp only [answer,dif_pos bound]
    apply summary_present (Sum.inl 0)

end CVLab.DelayedBlocks.Dense.Named.LifeHistory.BooleanMatrix
