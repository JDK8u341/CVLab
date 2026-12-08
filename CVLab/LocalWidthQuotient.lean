import CVLab.WidthPartitions

namespace CVLab.LocalWidthQuotient

/-- Responses to queries on a left arc, a central arc and a right arc. -/
abbrev Read (n : Nat) (α : Type u) := Fin (n+1) → Fin (n+1) → Fin (n+1) → α

def Equivalent (read : Read n α) (a b : Fin (n+1)) : Prop :=
  ∀ x y, read a x y = read b x y ∧ read x a y = read x b y ∧ read x y a = read x y b

@[nospecialize] def equivalent [BEq α] (read : Read n α) (a b : Fin (n+1)) : Bool :=
  (List.finRange (n+1)).all fun x => (List.finRange (n+1)).all fun y =>
    (read a x y == read b x y) && ((read x a y == read x b y) && (read x y a == read x y b))

theorem equivalent_exact [BEq α] [LawfulBEq α] (read : Read n α) (a b : Fin (n+1)) :
    equivalent read a b = true ↔ Equivalent read a b := by
  have all (i : Fin (n+1)) : i ∈ List.finRange (n+1) := List.mem_iff_getElem.mpr ⟨i.val,by simp,by simp⟩
  simp only [equivalent,Equivalent,List.all_eq_true,all,true_implies,Bool.and_eq_true,beq_iff_eq]

theorem Equivalent.symm {read : Read n α} {a b : Fin (n+1)} (agree : Equivalent read a b) : Equivalent read b a :=
  fun x y => ⟨(agree x y).1.symm,(agree x y).2.1.symm,(agree x y).2.2.symm⟩

theorem Equivalent.trans {read : Read n α} {a b c : Fin (n+1)}
    (ab : Equivalent read a b) (bc : Equivalent read b c) : Equivalent read a c :=
  fun x y => ⟨(ab x y).1.trans (bc x y).1,(ab x y).2.1.trans (bc x y).2.1,(ab x y).2.2.trans (bc x y).2.2⟩

theorem read_congr {read : Read n α} {a b c a' b' c' : Fin (n+1)}
    (left : Equivalent read a a') (middle : Equivalent read b b') (right : Equivalent read c c') :
    read a b c = read a' b' c' :=
  (left b c).1.trans (((middle a' c).2.1).trans (right a' b').2.2)

/-- The first width with the same responses in all three positions. Its class
can include separate intervals in the original width order. -/
@[nospecialize] def representative [BEq α] (read : Read n α) (a : Fin (n+1)) : Fin (n+1) :=
  ((List.finRange (n+1)).find? (equivalent read a)).getD a

theorem representative_sound [BEq α] [LawfulBEq α] (read : Read n α) (a : Fin (n+1)) :
    Equivalent read a (representative read a) := by
  unfold representative
  cases hit : (List.finRange (n+1)).find? (equivalent read a) with
  | none => exact fun _ _ => ⟨rfl,rfl,rfl⟩
  | some leader => exact (equivalent_exact ..).mp (List.find?_some hit)

theorem representative_exact [BEq α] [LawfulBEq α] (read : Read n α) (a b : Fin (n+1)) :
    representative read a = representative read b ↔ Equivalent read a b := by
  constructor
  · intro same
    have left := representative_sound read a
    rw [same] at left
    exact left.trans (representative_sound read b).symm
  · intro good
    have same : equivalent read a = equivalent read b := by
      funext w
      apply Bool.eq_iff_iff.mpr
      simp only [equivalent_exact]
      exact ⟨fun aw => good.symm.trans aw,good.trans⟩
    have member : a ∈ List.finRange (n+1) := List.mem_iff_getElem.mpr ⟨a.val,by simp,by simp⟩
    have selfMatch : equivalent read a a = true := (equivalent_exact ..).mpr (fun _ _ => ⟨rfl,rfl,rfl⟩)
    cases found : (List.finRange (n+1)).find? (equivalent read a) with
    | none => exact False.elim ((List.find?_eq_none.mp found) a member selfMatch)
    | some leader => simp [representative,← same,found]

@[nospecialize] def representatives [BEq α] (read : Read n α) : List (Fin (n+1)) :=
  (List.finRange (n+1)).filter fun a => representative read a == a

theorem mem_representatives [BEq α] [LawfulBEq α] (read : Read n α) (a : Fin (n+1)) :
    representative read a ∈ representatives read := by
  have same := (representative_exact read a _).mpr (representative_sound read a)
  exact List.mem_filter.mpr ⟨List.mem_iff_getElem.mpr ⟨(representative read a).val,by simp,by simp⟩,
    beq_iff_eq.mpr same.symm⟩

theorem representatives_injective [BEq α] [LawfulBEq α] (read : Read n α) (encode : Fin (n+1) → κ)
    (sound : ∀ a b, encode a = encode b → Equivalent read a b) {a b : Fin (n+1)}
    (ha : a ∈ representatives read) (hb : b ∈ representatives read) (same : encode a = encode b) : a = b := by
  have first := beq_iff_eq.mp (List.mem_filter.mp ha).2
  have last := beq_iff_eq.mp (List.mem_filter.mp hb).2
  exact first.symm.trans (((representative_exact read a b).mpr (sound a b same)).trans last)

/-- Keep exactly the boundaries where adjacent widths have different local responses. -/
@[nospecialize] def tests [BEq α] (read : Read n α) : List WidthPartitions.Atom :=
  ((List.finRange n).filter fun i => !equivalent read i.castSucc i.succ).map fun i => .below (i.val+2)

theorem test_exact [BEq α] [LawfulBEq α] (read : Read n α) (i : Fin n) :
    .below (i.val+2) ∈ tests read ↔ ¬Equivalent read i.castSucc i.succ := by
  have used : i ∈ List.finRange n := List.mem_iff_getElem.mpr ⟨i.val,by simp,by simp⟩
  constructor
  · intro found
    obtain ⟨j,listed,same⟩ := List.mem_map.mp found
    have sums := WidthPartitions.Atom.below.inj same
    have eq : j = i := Fin.ext (by omega)
    subst j
    have different := (List.mem_filter.mp listed).2
    rw [Bool.not_eq_true'] at different
    exact fun all => Bool.false_ne_true (different.symm.trans ((equivalent_exact _ _ _).mpr all))
  · intro distinct
    refine List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨used,?_⟩,rfl⟩
    rw [Bool.not_eq_true']
    exact Bool.eq_false_iff.mpr (fun same => distinct ((equivalent_exact _ _ _).mp same))

/-- An exact interval code must distinguish all the generated interval representatives. -/
theorem interval_injective [BEq α] [LawfulBEq α] (read : Read n α) (encode : Nat → κ)
    (sound : ∀ a b : Fin (n+1), encode (a.val+1) = encode (b.val+1) → Equivalent read a b)
    (interval : ∀ {x y z}, x ≤ y → y ≤ z → encode x = encode z → encode y = encode x)
    (a b : Fin (WidthPartitions.generate (tests read)).size)
    (same : encode ((WidthPartitions.generate (tests read)).lower a) =
      encode ((WidthPartitions.generate (tests read)).lower b)) : a = b := by
  let d := WidthPartitions.generate (tests read)
  have separated (i j : Fin d.size) (before : i.val < j.val) (eq : encode (d.lower i) = encode (d.lower j)) : False := by
    obtain ⟨cut,upper,atMost⟩ := d.upper_before i j before
    have entry : cut ∈ d.cuts := Array.mem_iff_getElem?.mpr ⟨i.val,upper⟩
    obtain ⟨_,atom,declared,point⟩ := (WidthPartitions.mem_generate _ _).mp entry
    obtain ⟨w,listed,rfl⟩ := List.mem_map.mp declared
    have placed : cut = w.val+2 := by simpa [WidthPartitions.Atom.cuts] using point
    have lower := (d.lower_contained i).2 cut upper
    have first := interval (y := w.val+1) (by omega) (by omega) eq
    have last := interval (y := w.val+2) (by omega) (by omega) eq
    have different := (test_exact read w).mp (List.mem_map.mpr ⟨w,listed,rfl⟩)
    exact different (sound w.castSucc w.succ (first.trans last.symm))
  apply Fin.ext
  exact Nat.le_antisymm (Nat.le_of_not_gt (fun before => separated b a before same.symm))
    (Nat.le_of_not_gt (fun before => separated a b before same))

private theorem walk {read : Read n α} (first distance : Nat) (inside : first+distance < n+1)
    (next : ∀ i : Fin n, first ≤ i.val → i.val < first+distance → Equivalent read i.castSucc i.succ) :
    Equivalent read ⟨first,by omega⟩ ⟨first+distance,inside⟩ := by
  induction distance with
  | zero => exact fun _ _ => ⟨rfl,rfl,rfl⟩
  | succ distance ih =>
    let i : Fin n := ⟨first+distance,by omega⟩
    exact (ih (by omega) (fun j lo hi => next j lo (by omega))).trans (next i (by dsimp [i]; omega) (by dsimp [i]; omega))

theorem labels_sound [BEq α] [LawfulBEq α] (read : Read n α) (a b : Fin (n+1))
    (same : (WidthPartitions.generate (tests read)).label (a.val+1) =
      (WidthPartitions.generate (tests read)).label (b.val+1)) : Equivalent read a b := by
  have increasing (first last : Fin (n+1)) (order : first.val ≤ last.val)
      (sameLabel : (WidthPartitions.generate (tests read)).label (first.val+1) =
        (WidthPartitions.generate (tests read)).label (last.val+1)) : Equivalent read first last := by
    let distance := last.val-first.val
    have sum : first.val+distance = last.val := by dsimp [distance]; omega
    have bounded : first.val+distance < n+1 := by rw [sum]; exact last.isLt
    have adjacent (i : Fin n) (lo : first.val ≤ i.val) (hi : i.val < first.val+distance) :
        Equivalent read i.castSucc i.succ := by
      by_cases good : Equivalent read i.castSucc i.succ
      · exact good
      · have mark := (test_exact read i).mpr good
        have equal := WidthPartitions.atom_agrees (tests read) _ mark (by omega) (by omega) sameLabel
        simp only [WidthPartitions.Atom.test,decide_eq_true (by omega : first.val+1 < i.val+2),
          decide_eq_false (by omega : ¬ last.val+1 < i.val+2)] at equal
        contradiction
    have lastEq : (⟨first.val+distance,bounded⟩ : Fin (n+1)) = last := Fin.ext sum
    rw [← lastEq]
    exact walk first.val distance bounded adjacent
  by_cases order : a.val ≤ b.val
  · exact increasing a b order same
  · exact (increasing b a (by omega) same.symm).symm

structure Samples (n : Nat) (α : Type u) where
  values : Vector (Vector (Vector α (n+1)) (n+1)) (n+1)

def Samples.read (table : Samples n α) (a b c : Fin (n+1)) : α := table.values[a.val][b.val][c.val]

/-- Materialize the local table once, sharing its entries across tests. -/
@[nospecialize] def cache (read : Read n α) : Samples n α :=
  ⟨Vector.ofFn fun a => Vector.ofFn fun b => Vector.ofFn (read a b)⟩

theorem cache_exact (read : Read n α) : (cache read).read = read := by
  funext a b c
  simp [cache,Samples.read,Vector.getElem_ofFn]

/-- Only class indices and their response cube survive preparation. -/
structure Packed (n : Nat) (α : Type u) where
  size : Nat
  codes : Vector (Fin size) (n+1)
  values : Vector (Vector (Vector α size) size) size

def Packed.read (table : Packed n α) (a b c : Fin (n+1)) : α :=
  table.values[table.codes[a.val].val][table.codes[b.val].val][table.codes[c.val].val]

private theorem get_idxOf {xs : List (Fin (n+1))} {a : Fin (n+1)} (found : a ∈ xs) :
    xs[xs.idxOf a]'(List.idxOf_lt_length found) = a := by
  induction xs with
  | nil => simp at found
  | cons first rest ih =>
    by_cases same : first = a
    · subst a
      simp [List.idxOf_cons]
    · have listed := (List.mem_cons.mp found).resolve_left (Ne.symm same)
      simpa only [List.idxOf_cons,beq_eq_false_iff_ne.mpr same,Bool.false_eq_true,if_false,
        List.getElem_cons_succ] using ih listed

@[nospecialize] def pack [BEq α] [LawfulBEq α] (read : Read n α) : Packed n α :=
  let table := cache read
  let input := table.read
  let leaders := Vector.ofFn (representative input)
  let states := (List.finRange (n+1)).filter fun a => leaders[a.val] == a
  let codes := Vector.ofFn fun a =>
    ⟨states.idxOf leaders[a.val],List.idxOf_lt_length (by
      simpa only [states,leaders,Vector.getElem_ofFn,representatives] using mem_representatives input a)⟩
  let selected := states.toArray
  let values := Vector.ofFn fun a : Fin states.length => Vector.ofFn fun b : Fin states.length =>
    Vector.ofFn fun c : Fin states.length =>
      input (selected[a.val]'(by simpa only [selected,List.size_toArray] using a.isLt))
        (selected[b.val]'(by simpa only [selected,List.size_toArray] using b.isLt))
        (selected[c.val]'(by simpa only [selected,List.size_toArray] using c.isLt))
  ⟨states.length,codes,values⟩

theorem pack_size [BEq α] [LawfulBEq α] (read : Read n α) : (pack read).size = (representatives read).length := by
  simp only [pack,Vector.getElem_ofFn,cache_exact,representatives]

theorem pack_exact [BEq α] [LawfulBEq α] (read : Read n α) (a b c : Fin (n+1)) :
    (pack read).read a b c = read a b c := by
  let input := (cache read).read
  let states := representatives input
  let selected (w : Fin (n+1)) : Fin (n+1) :=
    states[states.idxOf (representative input w)]'(List.idxOf_lt_length (mem_representatives input w))
  have exactIndex (w : Fin (n+1)) : selected w = representative input w := get_idxOf (mem_representatives input w)
  have hit : (pack read).read a b c = input (selected a) (selected b) (selected c) := by
    simp only [Packed.read,pack,Vector.getElem_ofFn,List.getElem_toArray]
    rfl
  rw [hit,exactIndex a,exactIndex b,exactIndex c]
  have same := (read_congr (representative_sound input a) (representative_sound input b) (representative_sound input c)).symm
  exact same.trans (congrFun (congrFun (congrFun (cache_exact read) a) b) c)

end CVLab.LocalWidthQuotient
