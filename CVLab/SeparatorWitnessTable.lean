import CVLab.SeparatorTree
import CVLab.PatchFeedback

namespace CVLab.SeparatorTree

private def free (sites boundary : List Point) : List Point :=
  sites.filter fun point => !boundary.contains point

private theorem mem_free {sites boundary : List Point} {point : Point} :
    point ∈ free sites boundary ↔ point ∈ sites ∧ point ∉ boundary := by simp [free]

private def agreesAt (boundary : List Point) (pin witness : Config) : Prop :=
  ∀ point ∈ boundary, witness point = pin point

structure WitnessTableWork where
  rows : Nat
  attempts : Nat
  deriving Repr

private def scan (test : Config → Option Config) : List Config → Option Config × Nat
  | [] => (none,0)
  | choice::rest =>
    match test choice with
    | some witness => (some witness,1)
    | none =>
      let (answer,count) := scan test rest
      (answer,count+1)

private theorem scan_eq (test : Config → Option Config) (choices : List Config) :
    (scan test choices).1 = choices.findSome? test := by
  induction choices with
  | nil => rfl
  | cons choice rest ih =>
    rw [scan,List.findSome?_cons]
    cases hit : test choice <;> simp [hit,ih]

private theorem scan_le (test : Config → Option Config) (choices : List Config) :
    (scan test choices).2 ≤ choices.length := by
  induction choices with
  | nil => exact Nat.le_refl 0
  | cons choice rest ih =>
    rw [scan]
    cases hit : test choice with
    | none => exact Nat.succ_le_succ ih
    | some value => exact Nat.succ_le_succ (Nat.zero_le _)

private def rowWork (rows : Vector (Option Config × Nat) n) : WitnessTableWork :=
  ⟨n,rows.toArray.foldl (fun sum entry => sum+entry.2) 0⟩

private theorem foldWork_le (rows : List (Option Config × Nat)) (limit initial : Nat)
    (bound : ∀ row ∈ rows, row.2 ≤ limit) : rows.foldl (fun sum row => sum+row.2) initial ≤
      initial+rows.length*limit := by
  induction rows generalizing initial with
  | nil => simp
  | cons row rest ih =>
    have head := bound row List.mem_cons_self
    have tail := ih (initial+row.2) (fun x found => bound x (List.mem_cons_of_mem _ found))
    simp only [List.foldl_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

private theorem rowWork_le (test : Fin n → Config → Option Config) (choices : List Config) :
    (rowWork (Vector.ofFn fun i => scan (test i) choices)).attempts ≤ n*choices.length := by
  let rows := Vector.ofFn fun i => scan (test i) choices
  change (rowWork rows).attempts ≤ _
  unfold rowWork
  rw [← Array.foldl_toList]
  have all (row : Option Config × Nat) (found : row ∈ rows.toArray.toList) : row.2 ≤ choices.length := by
    obtain ⟨i,small,atI⟩ := List.mem_iff_getElem.mp found
    rw [Array.getElem_toList,Vector.getElem_toArray,Vector.getElem_ofFn] at atI
    exact atI ▸ scan_le (test ⟨i,by simpa [rows] using small⟩) choices
  simpa [rows] using foldWork_le rows.toArray.toList choices.length 0 all

/-- Each boundary word stores either absence or one closed witness. The
table is local to the given tree and the ordered boundary coordinates. -/
structure WitnessTable (tree : SeparatorTree Point) (boundary : List Point) where
  private mk ::
  private keys : List Point
  private rows : Vector (Option Config) (2^keys.length)
  work : WitnessTableWork
  private keys_eq : keys = boundary
  private sound : ∀ code : SiteBits keys, ∀ seed, rows[code.val] = some seed →
    tree.accepts seed = true ∧ agreesAt keys (decodeSites keys code) seed
  private complete : ∀ code : SiteBits keys, tree.realizes keys (decodeSites keys code) →
    rows[code.val].isSome = true

def WitnessTable.read (table : WitnessTable tree boundary) (pin : Config) : Option Config :=
  table.rows[(encodeSites table.keys pin).val]

theorem WitnessTable.read_congr (table : WitnessTable tree boundary) {a b : Config}
    (same : ∀ point ∈ boundary, a point = b point) : table.read a = table.read b := by
  have agrees : ∀ point ∈ table.keys, a point = b point := table.keys_eq.symm ▸ same
  simp only [WitnessTable.read,encodeSites_congr table.keys agrees]

theorem WitnessTable.read_sound (table : WitnessTable tree boundary) (pin seed : Config)
    (hit : table.read pin = some seed) :
    tree.accepts seed = true ∧ ∀ point ∈ boundary, seed point = pin point := by
  obtain ⟨good,pins⟩ := table.sound (encodeSites table.keys pin) seed hit
  refine ⟨good,?_⟩
  rw [← table.keys_eq]
  exact fun point member => (pins point member).trans (decodeSites_encode_at table.keys pin member)

theorem WitnessTable.read_exact (table : WitnessTable tree boundary) (pin : Config) :
    (table.read pin).isSome = true ↔ tree.realizes boundary pin := by
  constructor
  · intro found
    cases hit : table.read pin with
    | none => simp [hit] at found
    | some seed => exact ⟨seed,table.read_sound pin seed hit⟩
  · rintro ⟨seed,good,pins⟩
    have fixed : ∀ point ∈ table.keys, seed point = pin point := table.keys_eq.symm ▸ pins
    exact table.complete (encodeSites table.keys pin)
      ⟨seed,good,fun point member => (fixed point member).trans (decodeSites_encode_at table.keys pin member).symm⟩

private def leafCandidate (clause : LocalClause Point) (boundary : List Point) (pin row : Config) : Option Config :=
  let witness := pasteRegion boundary pin row
  if clause.accepts witness then some witness else none

private def leafAnswer (clause : LocalClause Point) (boundary : List Point) (pin : Config)
    (choices : List Config) : Option Config := choices.findSome? (leafCandidate clause boundary pin)

private theorem leaf_sound (clause : LocalClause Point) (boundary : List Point) (pin : Config)
    (choices : List Config) {seed : Config} (found : leafAnswer clause boundary pin choices = some seed) :
    clause.accepts seed = true ∧ agreesAt boundary pin seed := by
  obtain ⟨row,_,hit⟩ := List.exists_of_findSome?_eq_some found
  unfold leafCandidate at hit
  dsimp only at hit
  split at hit
  · rename_i good
    cases hit
    exact ⟨good,pasteRegion_left _ _ _⟩
  · cases hit

private theorem leaf_complete (clause : LocalClause Point) (boundary : List Point) (pin : Config)
    (found : (leaf clause).realizes boundary pin) :
    (leafAnswer clause boundary pin (assignments (free clause.sites boundary))).isSome = true := by
  obtain ⟨seed,good,ends⟩ := found
  obtain ⟨row,member,reads⟩ := assignments_cover (free clause.sites boundary) seed
  have same : ∀ p ∈ clause.sites, pasteRegion boundary pin row p = seed p := by
    intro point used
    by_cases fixed : point ∈ boundary
    · exact (pasteRegion_left _ _ _ _ fixed).trans (ends point fixed).symm
    · exact (if_neg fixed).trans (reads point (mem_free.mpr ⟨used,fixed⟩))
  have accepts : clause.accepts (pasteRegion boundary pin row) = true :=
    (clause.localCongr _ _ same).trans good
  unfold leafAnswer
  exact List.findSome?_isSome_iff.mpr ⟨row,member,by simp [leafCandidate,accepts]⟩

private def shared (left right : SeparatorTree Point) : List Point := restrict left.scope right.scope

private def joinCandidate {left right : SeparatorTree Point} (boundary leftScope : List Point)
    (lo : WitnessTable left (childBoundary boundary left.scope right.scope))
    (hi : WitnessTable right (childBoundary boundary right.scope left.scope)) (pin : Config)
    (row : Config) : Option Config :=
  let ports := pasteRegion boundary pin row
  (lo.read ports).bind fun a => (hi.read ports).map fun b => pasteRegion leftScope a b

private def joinAnswer (left right : SeparatorTree Point) (boundary : List Point)
    (lo : WitnessTable left (childBoundary boundary left.scope right.scope))
    (hi : WitnessTable right (childBoundary boundary right.scope left.scope)) (pin : Config)
    (choices : List Config) : Option Config := choices.findSome? (joinCandidate boundary left.scope lo hi pin)

private theorem join_sound (left right : SeparatorTree Point) (boundary : List Point)
    (lo : WitnessTable left (childBoundary boundary left.scope right.scope))
    (hi : WitnessTable right (childBoundary boundary right.scope left.scope))
    (within : ∀ point ∈ boundary, point ∈ (join left right).scope) (pin : Config)
    (choices : List Config) {seed : Config} (found : joinAnswer left right boundary lo hi pin choices = some seed) :
    (join left right).accepts seed = true ∧ agreesAt boundary pin seed := by
  unfold joinAnswer at found
  obtain ⟨row,_,hit⟩ := List.exists_of_findSome?_eq_some found
  let ports := pasteRegion boundary pin row
  change ((lo.read ports).bind fun a => (hi.read ports).map fun b => pasteRegion left.scope a b) = some seed at hit
  cases leftHit : lo.read ports with
  | none => simp [leftHit] at hit
  | some a =>
    cases rightHit : hi.read ports with
    | none => simp [leftHit,rightHit] at hit
    | some b =>
      have sameSeed : pasteRegion left.scope a b = seed := by simpa [leftHit,rightHit] using hit
      subst seed
      obtain ⟨goodA,pinA⟩ := lo.read_sound ports a leftHit
      obtain ⟨goodB,pinB⟩ := hi.read_sound ports b rightHit
      have common : compatibleRegions left.scope right.scope a b := fun point ha hb =>
        (pinA point (mem_childBoundary.mpr ⟨ha,.inr hb⟩)).trans (pinB point (mem_childBoundary.mpr ⟨hb,.inr ha⟩)).symm
      refine ⟨pasteRegion_accepts left.localCongr right.localCongr goodA goodB common,?_⟩
      intro point fixed
      have value : ports point = pin point := pasteRegion_left _ _ _ _ fixed
      rcases (mem_join_scope ..).mp (within point fixed) with ha | hb
      · exact (pasteRegion_left _ _ _ _ ha).trans ((pinA point (mem_childBoundary.mpr ⟨ha,.inl fixed⟩)).trans value)
      · exact (pasteRegion_right common point hb).trans ((pinB point (mem_childBoundary.mpr ⟨hb,.inl fixed⟩)).trans value)

private theorem join_complete (left right : SeparatorTree Point) (boundary : List Point)
    (lo : WitnessTable left (childBoundary boundary left.scope right.scope))
    (hi : WitnessTable right (childBoundary boundary right.scope left.scope)) (pin : Config)
    (found : (join left right).realizes boundary pin) :
    (joinAnswer left right boundary lo hi pin (assignments (free (shared left right) boundary))).isSome = true := by
  obtain ⟨seed,good,ends⟩ := found
  obtain ⟨row,member,reads⟩ := assignments_cover (free (shared left right) boundary) seed
  let ports := pasteRegion boundary pin row
  have agree (point : Point) (used : point ∈ boundary ∨ point ∈ shared left right) : seed point = ports point := by
    by_cases fixed : point ∈ boundary
    · exact (ends point fixed).trans (pasteRegion_left _ _ _ _ fixed).symm
    · exact (reads point (mem_free.mpr ⟨used.resolve_left fixed,fixed⟩)).symm.trans (if_neg fixed).symm
  have both := Bool.and_eq_true_iff.mp good
  have feasibleA := (lo.read_exact ports).mpr ⟨seed,both.1,fun point inside => agree point (by
    obtain ⟨ha,fixed|hb⟩ := mem_childBoundary.mp inside
    · exact .inl fixed
    · exact .inr ((mem_restrict ..).mpr ⟨ha,hb⟩))⟩
  have feasibleB := (hi.read_exact ports).mpr ⟨seed,both.2,fun point inside => agree point (by
    obtain ⟨hb,fixed|ha⟩ := mem_childBoundary.mp inside
    · exact .inl fixed
    · exact .inr ((mem_restrict ..).mpr ⟨ha,hb⟩))⟩
  unfold joinAnswer
  apply List.findSome?_isSome_iff.mpr
  refine ⟨row,member,?_⟩
  change ((lo.read ports).bind fun a => (hi.read ports).map fun b => pasteRegion left.scope a b).isSome = true
  cases hA : lo.read ports <;> cases hB : hi.read ports <;> simp_all

/-- Compute each child table once, then directly index it for each
compatible separator assignment across all parent rows. -/
@[nospecialize] def witnessTable : (tree : SeparatorTree Point) → (boundary : List Point) →
    (∀ point ∈ boundary, point ∈ tree.scope) → WitnessTable tree boundary
  | .leaf clause, boundary, _ =>
    let choices := assignments (free clause.sites boundary)
    let evaluate := fun code : SiteBits boundary => scan (leafCandidate clause boundary (decodeSites boundary code)) choices
    let rows := Vector.ofFn evaluate
    ⟨boundary,rows.map Prod.fst,rowWork rows,rfl, by
      intro i seed hit
      exact leaf_sound _ _ _ _ (by simpa only [Vector.getElem_map,Vector.getElem_ofFn,rows,evaluate,scan_eq] using hit), by
      intro i hit
      simpa only [Vector.getElem_map,Vector.getElem_ofFn,rows,evaluate,scan_eq] using leaf_complete clause boundary (decodeSites boundary i) hit⟩
  | .join left right, boundary, within =>
    let leftScope := left.scope
    let rightScope := right.scope
    let lo := witnessTable left (childBoundary boundary leftScope rightScope) (childBoundary_subset _ _ _)
    let hi := witnessTable right (childBoundary boundary rightScope leftScope) (childBoundary_subset _ _ _)
    let choices := assignments (free (shared left right) boundary)
    let evaluate := fun code : SiteBits boundary => scan (joinCandidate boundary leftScope lo hi (decodeSites boundary code)) choices
    let rows := Vector.ofFn evaluate
    let work := rowWork rows
    ⟨boundary,rows.map Prod.fst,⟨work.rows+lo.work.rows+hi.work.rows,work.attempts+lo.work.attempts+hi.work.attempts⟩,rfl, by
      intro i seed hit
      exact join_sound left right boundary lo hi within _ _
        (by simpa only [Vector.getElem_map,Vector.getElem_ofFn,rows,evaluate,scan_eq] using hit), by
      intro i hit
      simpa only [Vector.getElem_map,Vector.getElem_ofFn,rows,evaluate,scan_eq] using
        join_complete left right boundary lo hi (decodeSites boundary i) hit⟩

/-- Logical row slots and an upper bound for leaf or join attempts.
Each join attempt performs at most two indexed child reads. -/
def witnessTableBudget : SeparatorTree Point → List Point → WitnessTableWork
  | .leaf clause, boundary => ⟨2^boundary.length,2^boundary.length*2^(free clause.sites boundary).length⟩
  | .join left right, boundary =>
    let a := witnessTableBudget left (childBoundary boundary left.scope right.scope)
    let b := witnessTableBudget right (childBoundary boundary right.scope left.scope)
    let rows := 2^boundary.length
    ⟨rows+a.rows+b.rows,rows*2^(free (shared left right) boundary).length+a.attempts+b.attempts⟩

theorem witnessTable_work (tree : SeparatorTree Point) (boundary : List Point)
    (inside : ∀ point ∈ boundary, point ∈ tree.scope) :
    (tree.witnessTable boundary inside).work.rows = (tree.witnessTableBudget boundary).rows ∧
    (tree.witnessTable boundary inside).work.attempts ≤ (tree.witnessTableBudget boundary).attempts := by
  induction tree generalizing boundary with
  | leaf clause =>
    constructor
    · rfl
    · simpa only [witnessTable,witnessTableBudget,← assignments_length (free clause.sites boundary)] using
        rowWork_le (fun code : SiteBits boundary => leafCandidate clause boundary (decodeSites boundary code))
          (assignments (free clause.sites boundary))
  | join left right ihLeft ihRight =>
    let lo := left.witnessTable (childBoundary boundary left.scope right.scope) (childBoundary_subset _ _ _)
    let hi := right.witnessTable (childBoundary boundary right.scope left.scope) (childBoundary_subset _ _ _)
    obtain ⟨rowsA,countsA⟩ := ihLeft _ (childBoundary_subset boundary left.scope right.scope)
    obtain ⟨rowsB,countsB⟩ := ihRight _ (childBoundary_subset boundary right.scope left.scope)
    constructor
    · simp only [witnessTable,witnessTableBudget,rowWork,rowsA,rowsB]
    · have localCount := rowWork_le (fun code : SiteBits boundary =>
          joinCandidate boundary left.scope lo hi (decodeSites boundary code))
          (assignments (free (shared left right) boundary))
      rw [assignments_length] at localCount
      exact Nat.add_le_add (Nat.add_le_add localCount countsA) countsB

end CVLab.SeparatorTree
