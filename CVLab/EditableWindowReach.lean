import CVLab.WindowCacheReach

namespace CVLab.EditableWindowReach

open PersistentRangeMaximum

private theorem double (d : Nat) : 2^(d+1) = 2^d+2^d := by rw [Nat.pow_succ,Nat.mul_two]

/-- Each start subtree stores counts of its active pairs by right endpoint. -/
private inductive Starts (rightDepth : Nat) : Nat → Type where
  | empty (depth : Nat) : Starts rightDepth depth
  | leaf (rights : Root rightDepth) : Starts rightDepth 0
  | branch {d : Nat} (rights : Root rightDepth) (left right : Starts rightDepth d) : Starts rightDepth (d+1)

private def Starts.rights : {d : Nat} → Starts r d → Root r
  | _, .empty _ => .empty r
  | _, .leaf rights | _, .branch rights _ _ => rights

private def Starts.parts : Starts r (d+1) → Starts r d × Starts r d
  | .empty _ => (.empty d,.empty d)
  | .branch _ l r => (l,r)

private def Starts.slot : {d : Nat} → Starts r d → Nat → Nat → Nat
  | _, .empty _, _, _ => 0
  | _, .leaf rights, _, e => rights.get e
  | d+1, .branch _ left right, s, e => if s < 2^d then slot left s e else slot right (s-2^d) e

private theorem Starts.slot_parts (t : Starts r (d+1)) (s e : Nat) :
    t.slot s e = if s < 2^d then t.parts.1.slot s e else t.parts.2.slot (s-2^d) e := by
  cases t <;> simp [slot,parts]

private def Starts.Valid {r : Nat} : {d : Nat} → Starts r d → Prop
  | _, .empty _ => True
  | _, .leaf weights => ∀ i, i < 2^r → weights.get i ≤ 1
  | _, .branch weights left right =>
    Valid left ∧ Valid right ∧ ∀ i, i < 2^r → weights.get i = left.rights.get i+right.rights.get i

private theorem Starts.valid_leaf (t : Starts r 0) (valid : t.Valid) (e : Nat) (fits : e < 2^r) :
    t.slot 0 e ≤ 1 := by
  cases t with
  | empty => simp [slot]
  | leaf weights => exact valid e fits

private theorem Starts.slot_leaf (t : Starts r 0) (s e : Nat) : t.slot s e = t.rights.get e := by
  cases t <;> simp [slot,rights,Root.get,Root.empty,Tree.get]

private theorem Starts.valid_parts (t : Starts r (d+1)) (valid : t.Valid) :
    t.parts.1.Valid ∧ t.parts.2.Valid ∧
      ∀ e, e < 2^r → t.rights.get e = t.parts.1.rights.get e+t.parts.2.rights.get e := by
  cases t with
  | empty => simp [parts,Valid,rights,Root.empty,Root.get,Tree.get]
  | branch => exact valid

private theorem Starts.slot_le_rights (t : Starts r d) (valid : t.Valid)
    (s e : Nat) (within : s < 2^d) (fits : e < 2^r) :
    t.slot s e ≤ t.rights.get e := by
  induction t generalizing s with
  | empty => simp [slot]
  | leaf => exact Nat.le_refl _
  | @branch d weights l r il ir =>
    have ⟨validL,validR,exactAt⟩ := valid
    have eq := exactAt e fits
    change weights.get e = _ at eq
    simp only [slot,rights]
    rw [eq]
    rw [double] at within
    split
    · next inLeft => exact Nat.le_trans (il validL s inLeft) (Nat.le_add_right ..)
    · exact Nat.le_trans (ir validR (s-2^d) (by omega)) (Nat.le_add_left ..)

private def Starts.edit : {d : Nat} → Starts r d → Nat → Nat → (Nat → Nat) → Starts r d
  | 0, t, _, e, update => .leaf (t.rights.modify e update)
  | d+1, t, s, e, update =>
    let rights := t.rights.modify e update
    let (left,right) := t.parts
    if s < 2^d then .branch rights (edit left s e update) right
    else .branch rights left (edit right (s-2^d) e update)

private theorem Starts.edit_rights (t : Starts r d) (s e : Nat) (update : Nat → Nat) :
    (t.edit s e update).rights = t.rights.modify e update := by
  cases d with
  | zero => rfl
  | succ d =>
    unfold edit
    dsimp
    split <;> rfl

private theorem Starts.edit_slot (t : Starts r d) (s e i j : Nat) (update : Nat → Nat)
    (editStart : s < 2^d) (readStart : i < 2^d) (editRight : e < 2^r) (readRight : j < 2^r) :
    (t.edit s e update).slot i j = if s = i ∧ e = j then update (t.slot i j) else t.slot i j := by
  induction d generalizing s i with
  | zero =>
    have index : s = i := by simp at editStart readStart; omega
    simp only [edit,slot,slot_leaf,rights,index,true_and,Root.get_modify _ _ _ _ editRight readRight]
  | succ d ih =>
    rw [double] at editStart readStart
    simp only [edit,slot_parts t]
    by_cases changesLeft : s < 2^d
    · rw [if_pos changesLeft]
      simp only [slot]
      by_cases readsLeft : i < 2^d
      · simp only [readsLeft,if_true,ih t.parts.1 s i changesLeft readsLeft]
      · have distinct : s ≠ i := by omega
        simp only [readsLeft,distinct,false_and,if_false]
    · rw [if_neg changesLeft]
      simp only [slot]
      by_cases readsLeft : i < 2^d
      · have distinct : s ≠ i := by omega
        simp only [readsLeft,distinct,false_and,if_true,if_false]
      · have same : (s-2^d = i-2^d) ↔ s = i := by omega
        rw [if_neg readsLeft,ih t.parts.2 _ _ (by omega) (by omega)]
        simp only [readsLeft,if_false,same]

private theorem Starts.edit_valid (t : Starts r d) (valid : t.Valid) (s e next : Nat) (bit : next ≤ 1)
    (inside : s < 2^d) (ends : e < 2^r) :
    (t.edit s e (fun prior => prior-t.slot s e+next)).Valid := by
  induction d generalizing s with
  | zero =>
    have same : s = 0 := by simpa using inside
    subst s
    intro j fits
    change (t.rights.modify e (fun prior => prior-t.slot 0 e+next)).get j ≤ 1
    rw [Root.get_modify _ _ _ _ ends fits]
    by_cases hit : e = j
    · subst j
      simpa [slot_leaf] using bit
    · simpa [hit,slot_leaf] using t.valid_leaf valid j fits
  | succ d ih =>
    let old := t.slot s e
    let update (n : Nat) := n-old+next
    change (t.edit s e update).Valid
    have ⟨validL,validR,sum⟩ := t.valid_parts valid
    have full : s < 2^d+2^d := by simpa only [double] using inside
    by_cases left : s < 2^d
    · have oldIn : old = t.parts.1.slot s e := by unfold old; rw [slot_parts,if_pos left]
      have leftEdit : (t.parts.1.edit s e update).Valid := by
        unfold update
        rw [oldIn]
        exact ih t.parts.1 validL s left
      simp only [edit,left,if_true,Valid]
      refine ⟨leftEdit,validR,fun j fits => ?_⟩
      rw [edit_rights,Root.get_modify _ _ _ _ ends fits,Root.get_modify _ _ _ _ ends fits,sum j fits]
      by_cases hit : e = j
      · subst j
        have safe := t.parts.1.slot_le_rights validL s e left ends
        rw [← oldIn] at safe
        simp only [if_true,update]
        omega
      · simp only [hit,if_false]
    · have right : s-2^d < 2^d := by omega
      have oldIn : old = t.parts.2.slot (s-2^d) e := by unfold old; rw [slot_parts,if_neg left]
      have rightEdit : (t.parts.2.edit (s-2^d) e update).Valid := by
        unfold update
        rw [oldIn]
        exact ih t.parts.2 validR (s-2^d) right
      simp only [edit,left,if_false,Valid]
      refine ⟨validL,rightEdit,fun j fits => ?_⟩
      rw [edit_rights,Root.get_modify _ _ _ _ ends fits,Root.get_modify _ _ _ _ ends fits,sum j fits]
      by_cases hit : e = j
      · subst j
        have safe := t.parts.2.slot_le_rights validR (s-2^d) e right ends
        rw [← oldIn] at safe
        simp only [if_true,update]
        omega
      · simp only [hit,if_false]

private theorem Starts.live_iff (t : Starts r d) (valid : t.Valid) (e : Nat) (fits : e < 2^r) :
    0 < t.rights.get e ↔ ∃ i, i < 2^d ∧ 0 < t.slot i e := by
  induction t with
  | empty => simp [rights,Root.empty,Root.get,Tree.get,slot]
  | leaf => exact ⟨fun h => ⟨0,by decide,h⟩,fun ⟨_,_,h⟩ => h⟩
  | @branch d weights l r il ir =>
    obtain ⟨validL,validR,sum⟩ := valid
    simp only [rights,slot,double]
    rw [sum e fits]
    constructor
    · intro positive
      by_cases left : 0 < l.rights.get e
      · obtain ⟨i,within,live⟩ := (il validL).mp left
        exact ⟨i,by omega,by simpa only [within,if_true] using live⟩
      · have right : 0 < r.rights.get e := by omega
        obtain ⟨i,within,live⟩ := (ir validR).mp right
        have later : ¬ 2^d+i < 2^d := by omega
        exact ⟨2^d+i,by omega,by simpa only [later,if_false,Nat.add_sub_cancel_left] using live⟩
    · rintro ⟨i,inside,positive⟩
      by_cases side : i < 2^d
      · rw [if_pos side] at positive
        have seen := (il validL).mpr ⟨i,side,positive⟩
        omega
      · rw [if_neg side] at positive
        have seen := (ir validR).mpr ⟨i-2^d,by omega,positive⟩
        omega

private def Starts.query : {d : Nat} → Starts r d → Nat → Nat → Nat → Nat
  | d, t, lo, hi, cap =>
    if hi ≤ lo ∨ 2^d ≤ lo ∨ t.rights.1 = 0 then 0
    else if lo = 0 ∧ 2^d ≤ hi then t.rights.endAtMost cap
    else match d with
      | 0 => t.rights.endAtMost cap
      | child+1 =>
        let half := 2^child
        max (query t.parts.1 lo hi cap) (query t.parts.2 (lo-half) (hi-half) cap)

private theorem Starts.whole_le (t : Starts r d) (valid : t.Valid) (cap bound : Nat) :
    t.rights.endAtMost cap ≤ bound ↔
      ∀ i, i < 2^d → ∀ j, j < 2^r → j ≤ cap → 0 < t.slot i j → j ≤ bound := by
  rw [t.rights.endAtMost_le]
  constructor
  · intro all i inside j fits limit hit
    exact all j fits limit ((t.live_iff valid j fits).mpr ⟨i,inside,hit⟩)
  · intro all j fits limit hit
    obtain ⟨i,inside,on⟩ := (t.live_iff valid j fits).mp hit
    exact all i inside j fits limit on

private theorem Starts.zero_no_hit (t : Starts r d) (valid : t.Valid)
    (empty : t.rights.1 = 0) (i : Nat) (within : i < 2^d) (j : Nat) (fits : j < 2^r)
    (hit : 0 < t.slot i j) : False := by
  have upper := (t.rights.2.peak_le 0).mp (by omega) j fits
  have lower := t.slot_le_rights valid i j within fits
  change t.rights.get j ≤ 0 at upper
  omega

private theorem Starts.query_le (t : Starts r d) (valid : t.Valid) (lo hi cap bound : Nat) :
    t.query lo hi cap ≤ bound ↔
      ∀ i, i < 2^d → lo ≤ i → i < hi → ∀ j, j < 2^r → j ≤ cap → 0 < t.slot i j → j ≤ bound := by
  induction d generalizing lo hi with
  | zero =>
    have whole := t.whole_le valid cap bound
    have none := t.zero_no_hit valid
    simp only [query,Nat.pow_zero] at whole none ⊢
    by_cases disjoint : hi ≤ lo ∨ 1 ≤ lo ∨ t.rights.1 = 0
    · rw [if_pos disjoint]
      exact ⟨fun _ i within l h j fits _ live => by
        rcases disjoint with after | outside | empty
        · omega
        · omega
        · exact (none empty i within j fits live).elim,fun _ => Nat.zero_le _⟩
    · have covers : lo = 0 ∧ 1 ≤ hi := by omega
      rw [if_neg disjoint,if_pos covers,whole]
      exact ⟨fun all i within _ _ => all i within,fun all i within => all i within (by omega) (by omega)⟩
  | succ d ih =>
    have whole := t.whole_le valid cap bound
    have none := t.zero_no_hit valid
    simp only [query,double] at whole none ⊢
    by_cases disjoint : hi ≤ lo ∨ 2^d+2^d ≤ lo ∨ t.rights.1 = 0
    · rw [if_pos disjoint]
      exact ⟨fun _ i within l h j fits _ live => by
        rcases disjoint with after | outside | empty
        · omega
        · omega
        · exact (none empty i within j fits live).elim,fun _ => Nat.zero_le _⟩
    · rw [if_neg disjoint]
      by_cases full : lo = 0 ∧ 2^d+2^d ≤ hi
      · rw [if_pos full,whole]
        exact ⟨fun all i within _ _ => all i within,fun all i within => all i within (by omega) (by omega)⟩
      · have ⟨validL,validR,_⟩ := t.valid_parts valid
        rw [if_neg full,Nat.max_le,ih t.parts.1 validL,ih t.parts.2 validR]
        constructor
        · rintro ⟨allL,allR⟩ i within lower upper j fits limit positive
          rw [slot_parts] at positive
          by_cases side : i < 2^d
          · rw [if_pos side] at positive
            exact allL i side lower upper j fits limit positive
          · rw [if_neg side] at positive
            exact allR (i-2^d) (by omega) (by omega) (by omega) j fits limit positive
        · intro all
          constructor
          · intro i within lower upper j fits limit positive
            apply all i (by omega) lower upper j fits limit
            simpa only [slot_parts,within,if_true] using positive
          · intro i within lower upper j fits limit positive
            apply all (2^d+i) (by omega) (by omega) (by omega) j fits limit
            have notLeft : ¬2^d+i < 2^d := by omega
            simpa only [slot_parts,notLeft,if_false,Nat.add_sub_cancel_left] using positive

/-- A persistent index for cache spans. The two axes use the same capacity,
including the final right boundary. -/
structure _root_.CVLab.EditableWindowReach (slots : Nat) where
  private tree : Starts (slots.log2+1) (slots.log2+1)
  private valid : tree.Valid

def empty (slots : Nat) : EditableWindowReach slots := ⟨.empty _,trivial⟩

def Recorded (index : EditableWindowReach slots) (start stop : Nat) : Prop :=
  start ≤ slots ∧ stop ≤ slots ∧ 0 < index.tree.slot start stop

theorem not_recorded_empty (slots s e : Nat) : ¬ (empty slots).Recorded s e := by simp [empty,Recorded,Starts.slot]

private theorem inCapacity {s slots : Nat} (fits : s ≤ slots) : s < 2^(slots.log2+1) :=
  Nat.lt_of_le_of_lt fits Nat.lt_log2_self

/-- Set one span's presence, leaving the original snapshot available. -/
def edit (index : EditableWindowReach slots) (s e : Nat) (present : Bool) : EditableWindowReach slots :=
  if fits : s ≤ slots ∧ e ≤ slots then
    let previous := index.tree.slot s e
    if previous == present.toNat then index
    else
      ⟨index.tree.edit s e (fun total => total-previous+present.toNat),
        index.tree.edit_valid index.valid s e _ (by cases present <;> decide)
          (inCapacity fits.1) (inCapacity fits.2)⟩
  else index

theorem recorded_edit (index : EditableWindowReach slots) (s e i j : Nat) (present : Bool)
    (fits : s ≤ slots ∧ e ≤ slots) :
    (index.edit s e present).Recorded i j ↔
      if s = i ∧ e = j then present = true else index.Recorded i j := by
  unfold edit
  rw [dif_pos fits]
  by_cases same : s = i ∧ e = j
  · obtain ⟨rfl,rfl⟩ := same
    simp only [true_and,true_implies,if_true]
    by_cases keep : index.tree.slot s e = present.toNat
    · have sameBit : (index.tree.slot s e == present.toNat) = true := beq_iff_eq.mpr keep
      have slot := keep
      cases present <;> simp [sameBit,Recorded,fits.1,fits.2,slot]
    · have changed : ¬ (index.tree.slot s e == present.toNat) = true := fun equal => keep (beq_iff_eq.mp equal)
      rw [if_neg changed]
      unfold Recorded
      dsimp only
      rw [Starts.edit_slot _ _ _ _ _ _ (inCapacity fits.1) (inCapacity fits.1) (inCapacity fits.2) (inCapacity fits.2)]
      cases present <;> simp [fits.1,fits.2]
  · rw [if_neg same]
    dsimp only
    by_cases indices : i ≤ slots ∧ j ≤ slots
    · split
      · rfl
      · unfold Recorded
        dsimp only
        rw [Starts.edit_slot _ _ _ _ _ _ (inCapacity fits.1) (inCapacity indices.1)
          (inCapacity fits.2) (inCapacity indices.2),if_neg same]
    · split
      · rfl
      · by_cases onLeft : i ≤ slots
        · have bad : ¬ j ≤ slots := fun ok => indices ⟨onLeft,ok⟩
          simp [Recorded,bad]
        · simp [Recorded,onLeft]

/-- Maximum right end within the start corridor and the right boundary. -/
def query (index : EditableWindowReach slots) (s a e : Nat) : Nat :=
  if a < slots ∧ e ≤ slots then index.tree.query s (a+1) e else 0

theorem query_le (index : EditableWindowReach slots) (s a e bound : Nat)
    (mark : a < slots) (stop : e ≤ slots) :
    index.query s a e ≤ bound ↔
      ∀ i j, s ≤ i → i ≤ a → j ≤ e → index.Recorded i j → j ≤ bound := by
  simp only [query,mark,stop,and_self,if_true,Starts.query_le _ index.valid]
  constructor
  · rintro limits i j lo upper last ⟨_,_,hit⟩
    exact limits i (inCapacity (by omega : i ≤ slots)) lo (by omega)
      j (inCapacity (by omega : j ≤ slots)) last hit
  · intro limits i _ lo upper j _ last hit
    exact limits i j lo (by omega) last ⟨by omega,by omega,hit⟩

/-- Bind a dynamic index to the same list semantics as the sweep index. -/
theorem query_le_of_exact (index : EditableWindowReach slots) {spans : List (Nat × Nat)}
    (exactSpans : ∀ i j, index.Recorded i j ↔ (i,j) ∈ spans)
    (s a e bound : Nat) (mark : a < slots) (stop : e ≤ slots) :
    index.query s a e ≤ bound ↔
      ∀ span ∈ spans, s ≤ span.1 → span.1 ≤ a → span.2 ≤ e → span.2 ≤ bound := by
  rw [index.query_le s a e bound mark stop]
  constructor
  · intro h span present lo hi fits
    exact h span.1 span.2 lo hi fits ((exactSpans _ _).mpr (by simpa using present))
  · intro h i j lo hi fits present
    exact h (i,j) ((exactSpans i j).mp present) lo hi fits

end CVLab.EditableWindowReach
