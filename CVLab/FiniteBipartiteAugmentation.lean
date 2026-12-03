import CVLab.SlotInteraction

namespace CVLab.BipartiteAugmentation

variable {n : Nat}

structure Graph (n : Nat) where
  vertices : List (Fin n)
  distinct : vertices.Nodup
  edge : Fin n → Fin n → Bool

structure Matching (g : Graph n) where
  owners : Vector (Option (Fin n)) n
  sound : ∀ r l, owners.get r = some l → r ∈ g.vertices ∧ l ∈ g.vertices ∧ g.edge l r = true
  unique : ∀ {r t l}, owners.get r = some l → owners.get t = some l → r = t

abbrev Matching.owner {g : Graph n} (m : Matching g) := m.owners.get

def Matching.empty (g : Graph n) : Matching g :=
  let owners := Vector.replicate n (none : Option (Fin n))
  have unassigned (r : Fin n) : owners.get r = none := Vector.getElem_replicate r.isLt
  ⟨owners, fun r _ hit => by
    rw [unassigned r] at hit
    contradiction,
    fun {r _ _} hit _ => by
      rw [unassigned r] at hit
      contradiction⟩

def Matching.leftFree {g : Graph n} (m : Matching g) (l : Fin n) : Bool :=
  !(g.vertices.any fun r => m.owner r == some l)

theorem Matching.leftFree_exact {g : Graph n} (m : Matching g) (l : Fin n) :
    m.leftFree l = true ↔ ∀ r, m.owner r ≠ some l := by
  simp only [leftFree,Bool.not_eq_true',List.any_eq_false,beq_iff_eq]
  exact ⟨fun h r eq => h r (m.sound r l eq).1 eq,fun h r _ => h r⟩

private theorem owner_set (v : Vector (Option (Fin n)) n) (r l i : Fin n) :
    (v.set r (some l)).get i = if i = r then some l else v.get i := by
  by_cases same : i = r
  · subst i
    simp [Vector.get]
  · have diff : i.val ≠ r.val := fun equal => same (Fin.ext equal)
    simp [Vector.get,Vector.getElem_set,diff,Ne.symm diff,same]

/-- Redirect a right vertex to a free left vertex. This also inserts an edge at a free right vertex. -/
def Matching.put {g : Graph n} (m : Matching g) (l r : Fin n) (lIn : l ∈ g.vertices) (rIn : r ∈ g.vertices)
    (edge : g.edge l r = true) (free : m.leftFree l = true) : Matching g :=
  ⟨m.owners.set r (some l), fun i j hit => by
    rw [owner_set] at hit
    split at hit
    · rename_i equal
      subst i
      have eq := Option.some.inj hit
      subst j
      exact ⟨rIn,lIn,edge⟩
    · exact m.sound _ _ hit,
    fun {i j a} left right => by
      rw [owner_set] at left right
      split at left <;> split at right
      · rename_i hi hj
        exact hi.trans hj.symm
      · have eq := Option.some.inj left
        subst a
        exact ((m.leftFree_exact l).mp free _ right).elim
      · have eq := Option.some.inj right
        subst a
        exact ((m.leftFree_exact l).mp free _ left).elim
      · exact m.unique left right⟩

theorem Matching.put_owner {g : Graph n} (m : Matching g) (l r : Fin n) (lIn rIn edge free) (i : Fin n) :
    (m.put l r lIn rIn edge free).owner i = if i = r then some l else m.owner i :=
  owner_set m.owners r l i

def Matching.used {g : Graph n} (m : Matching g) : Nat :=
  (g.vertices.filter fun r => (m.owner r).isSome).length

private theorem filter_count_one {α : Type} [DecidableEq α] (xs : List α) (x : α) (p : α → Bool)
    (distinct : xs.Nodup) (listed : x ∈ xs) (later : p x = false) :
    (xs.filter (fun a => (a == x) || p a)).length = (xs.filter p).length+1 := by
  induction xs with
  | nil => simp at listed
  | cons a as ih =>
    obtain ⟨notTail,tailDistinct⟩ := List.nodup_cons.mp distinct
    rcases List.mem_cons.mp listed with rfl | inside
    · have noChange : as.filter (fun a => (a == x) || p a) = as.filter p := by
        apply List.filter_congr
        intro a mem
        have diff : a ≠ x := fun eq => notTail (eq ▸ mem)
        simp [diff]
      simp [later,noChange]
    · have diff : a ≠ x := fun eq => notTail (eq ▸ inside)
      cases mark : p a <;> simp [mark,diff,ih tailDistinct inside,Nat.add_comm]

theorem Matching.put_increases {g : Graph n} (m : Matching g) (l r : Fin n) (lIn rIn edge free)
    (fresh : m.owner r = none) : (m.put l r lIn rIn edge free).used = m.used+1 := by
  unfold used
  have same : (fun i => ((m.put l r lIn rIn edge free).owner i).isSome) =
      fun i => (i == r) || (m.owner i).isSome := by
    funext i
    by_cases equal : i = r <;> simp [Matching.put_owner,equal]
  rw [same]
  exact filter_count_one _ _ _ g.distinct rIn (by simp [fresh])

theorem Matching.used_le {g : Graph n} (m : Matching g) : m.used ≤ g.vertices.length := List.length_filter_le ..

/-- A matching and a set of left vertices closed under alternating expansion. -/
structure Saturated {g : Graph n} (m : Matching g) where
  seen : List (Fin n)
  distinct : seen.Nodup
  inside : ∀ l ∈ seen, l ∈ g.vertices
  roots : ∀ l ∈ g.vertices, m.leftFree l = true → l ∈ seen
  follows : ∀ l ∈ seen, ∀ r ∈ g.vertices, g.edge l r = true →
    ∃ a ∈ seen, m.owner r = some a

private structure Shadow {g : Graph n} (m : Matching g) where
  left : Fin n
  rearranged : Matching g
  inside : left ∈ g.vertices
  free : rearranged.leftFree left = true
  rightSame : ∀ r, (rearranged.owner r).isSome = (m.owner r).isSome

private structure SearchState {g : Graph n} (m : Matching g) where
  entries : List (Shadow m)
  distinct : (entries.map Shadow.left).Nodup
  roots : ∀ l ∈ g.vertices, m.leftFree l = true → l ∈ entries.map Shadow.left
  untouched : ∀ sh ∈ entries, ∀ r l, l ∉ entries.map Shadow.left → m.owner r = some l →
    sh.rearranged.owner r = some l

private def SearchState.start {g : Graph n} (m : Matching g) : SearchState m :=
  let roots := g.vertices.filter m.leftFree
  let entries := roots.attach.map fun l =>
    have proper := List.mem_filter.mp l.property
    (⟨l.val,m,proper.1,proper.2,fun _ => rfl⟩ : Shadow m)
  have listed : entries.map Shadow.left = roots := by
    simp [entries,List.map_map,Function.comp_def]
  ⟨entries,listed.symm ▸ (g.distinct.filter _),fun l vl openL => listed.symm ▸ List.mem_filter.mpr ⟨vl,openL⟩,
    fun _ part _ _ _ hit => by
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp part
      exact hit⟩

private def markBits (seen : List (Fin n)) : Vector Bool n :=
  seen.foldl (fun bits (i : Fin n) => bits.set i true) (Vector.replicate n false)

private theorem markBits_get (seen : List (Fin n)) (i : Fin n) :
    (markBits seen).get i = seen.contains i := by
  have added (xs : List (Fin n)) (bits : Vector Bool n) :
      (xs.foldl (fun acc j => acc.set j true) bits).get i = (xs.contains i || bits.get i) := by
    induction xs generalizing bits with
    | nil => rfl
    | cons a tail ih =>
      simp only [List.foldl_cons,ih,List.contains_cons]
      by_cases same : i = a
      · subst a
        simp [Vector.get]
      · have different : a.val ≠ i.val := fun eq => same (Fin.ext eq.symm)
        have test : (i == a) = false := Bool.eq_false_iff.mpr (fun hit => same (beq_iff_eq.mp hit))
        simp [test,Vector.get,Vector.getElem_set,different]
  unfold markBits
  rw [added]
  simp [Vector.get]

/-- Search two finite lists in order, without materializing their product. -/
private def findAcross (left : List α) (right : List β) (test : α × β → Bool) : Option (α × β) :=
  left.findSome? fun l => (right.find? (fun r => test (l,r))).map (fun r => (l,r))

private theorem findAcross_eq (left : List α) (right : List β) (test : α × β → Bool) :
    findAcross left right test = (left.flatMap (fun l => right.map fun r => (l,r))).find? test := by
  induction left with
  | nil => rfl
  | cons l rest ih =>
    unfold findAcross at ih ⊢
    rw [List.findSome?_cons,List.flatMap_cons,List.find?_append,List.find?_map,← ih]
    simp only [Function.comp_def]
    cases right.find? (fun r => test (l,r)) <;> rfl

private def pending {g : Graph n} (m : Matching g) (seen : Vector Bool n) (l r : Fin n) : Bool :=
  g.edge l r && match m.owner r with
  | none => true
  | some a => !seen.get a

private def SearchState.step {g : Graph n} {m : Matching g} (st : SearchState m) :
    Saturated m ⊕ ({next : SearchState m // st.entries.length < next.entries.length} ⊕ {more : Matching g // more.used = m.used+1}) :=
  let seen := st.entries.map Shadow.left
  let marks := markBits seen
  let work := st.entries.flatMap (fun sh => g.vertices.map (fun r => (sh,r)))
  let test := fun (sh,r) => pending m marks sh.left r
  have asProduct : findAcross st.entries g.vertices test = work.find? test := findAcross_eq ..
  match picked : findAcross st.entries g.vertices test with
  | none =>
    have found := asProduct.symm.trans picked
    .inl ⟨seen,st.distinct,fun l used => by
      obtain ⟨sh,_,same⟩ := List.mem_map.mp used
      exact same ▸ sh.inside,st.roots,fun l reached r rIn edge => by
        obtain ⟨sh,listed,rfl⟩ := List.mem_map.mp reached
        have pair : (sh,r) ∈ work :=
          List.mem_flatMap.mpr ⟨sh,listed,List.mem_map_of_mem rIn⟩
        have skip := (List.find?_eq_none.mp found) _ pair
        cases hit : m.owner r with
        | none => simp [test,pending,edge,hit] at skip
        | some a =>
          refine ⟨a, ?_, rfl⟩
          simpa [test,pending,edge,hit,marks,markBits_get,List.contains_iff_mem] using skip⟩
  | some (sh,r) =>
    have found := asProduct.symm.trans picked
    have listed : sh ∈ st.entries ∧ r ∈ g.vertices := by
      obtain ⟨which,stored,possible⟩ := List.mem_flatMap.mp (List.mem_of_find?_eq_some found)
      obtain ⟨r',inGraph,equal⟩ := List.mem_map.mp possible
      obtain ⟨sameSh,sameR⟩ := Prod.mk.inj equal
      exact ⟨sameSh ▸ stored,sameR ▸ inGraph⟩
    have due := List.find?_some found
    have edge : g.edge sh.left r = true := (Bool.and_eq_true_iff.mp due).1
    let changed := sh.rearranged.put sh.left r sh.inside listed.2 edge sh.free
    match hit : m.owner r with
    | none =>
      have didNotHave : sh.rearranged.owner r = none := by
        have equal := sh.rightSame r
        rw [hit] at equal
        cases haveIt : sh.rearranged.owner r with
        | none => rfl
        | some a => simp [haveIt] at equal
      .inr (.inr ⟨changed, by
        rw [Matching.put_increases _ _ _ _ _ _ _ didNotHave]
        have same : sh.rearranged.used = m.used := by
          unfold Matching.used
          rw [List.filter_congr (fun i _ => sh.rightSame i)]
        rw [same]⟩)
    | some other =>
      have added : other ∉ seen := by
        have test := (Bool.and_eq_true_iff.mp due).2
        simpa [hit,marks,markBits_get,List.contains_iff_mem] using test
      have occupied := st.untouched sh listed.1 r other added hit
      have different : sh.left ≠ other := fun same =>
        added (List.mem_map.mpr ⟨sh,listed.1,same⟩)
      have rightSame (i : Fin n) : (changed.owner i).isSome = (m.owner i).isSome := by
        rw [Matching.put_owner]
        split
        · rename_i same
          subst i
          rw [hit]
          rfl
        · exact sh.rightSame i
      have nowFree : changed.leftFree other = true := (changed.leftFree_exact _).mpr (fun i matched => by
        rw [Matching.put_owner] at matched
        split at matched
        · exact different (Option.some.inj matched)
        · exact ‹i ≠ r› (sh.rearranged.unique matched occupied))
      let new : Shadow m := ⟨other,changed,(m.sound r other hit).2.1,nowFree,rightSame⟩
      .inr (.inl ⟨⟨new::st.entries,List.nodup_cons.mpr ⟨added,st.distinct⟩,
        fun l inGraph openL => List.mem_cons_of_mem _ (st.roots l inGraph openL),fun sample kept old l apart value => by
          simp only [List.map_cons,List.mem_cons,not_or] at apart
          rcases List.mem_cons.mp kept with rfl | previous
          · change changed.owner old = some l
            rw [Matching.put_owner]
            split
            · rename_i same
              subst old
              exact (apart.1 (Option.some.inj (value.symm.trans hit))).elim
            · exact st.untouched sh listed.1 old l apart.2 value
          · exact st.untouched sample previous old l apart.2 value⟩,Nat.lt_succ_self _⟩)

private theorem SearchState.length_le {g : Graph n} {m : Matching g} (st : SearchState m) :
    st.entries.length ≤ g.vertices.length := by
  have small := nodup_length_of_subset (st.entries.map Shadow.left) g.vertices st.distinct (by
    intro l part
    obtain ⟨sh,_,rfl⟩ := List.mem_map.mp part
    exact sh.inside)
  simpa only [List.length_map] using small

private def SearchState.finish {g : Graph n} {m : Matching g} (st : SearchState m) :
    Saturated m ⊕ { more : Matching g // more.used = m.used+1 } :=
  match st.step with
  | .inl done => .inl done
  | .inr (.inr bigger) => .inr bigger
  | .inr (.inl next) => SearchState.finish next.val
termination_by g.vertices.length-st.entries.length
decreasing_by
  have within := next.val.length_le
  omega

structure Completion {g : Graph n} (initial : Matching g) where
  matching : Matching g
  saturation : Saturated matching
  rounds : Nat
  count_exact : initial.used + rounds = matching.used

private def Completion.prepend {g : Graph n} {m : Matching g}
    (more : { more : Matching g // more.used = m.used+1 }) (completed : Completion more.val) :
    Completion m :=
  ⟨completed.matching,completed.saturation,completed.rounds+1,by
    have grows := more.property
    have exactSize := completed.count_exact
    omega⟩

/-- Each recursive round increases the matching by one edge. The final failed search is separate. -/
def Matching.complete {g : Graph n} (m : Matching g) : Completion m :=
  match (SearchState.start m).finish with
  | .inl done => ⟨m,done,0,Nat.add_zero _⟩
  | .inr more => Completion.prepend more more.val.complete
termination_by g.vertices.length-m.used
decreasing_by
  have nextBound := more.val.used_le
  omega

/-- Certified search until alternating expansion closes with no free right endpoint. -/
def Matching.saturate {g : Graph n} (m : Matching g) : Σ next : Matching g, Saturated next :=
  let done := m.complete
  ⟨done.matching,done.saturation⟩

def maximum (g : Graph n) : Σ m : Matching g, Saturated m := (Matching.empty g).saturate

end CVLab.BipartiteAugmentation
