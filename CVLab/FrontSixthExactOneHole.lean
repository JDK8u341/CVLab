import CVLab.FrontSixthExactPhase

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.ExactOne.Diagram.Bucket.Sliding.OneHole

variable {l r z : Nat}

/-- l windows on the left, the missing window at l, then r windows.
    The slot l+1 belongs to both chains. -/
abbrev Index (l r : Nat) := Fin (l+1+r+2)

def clauses (l r : Nat) : List (Clause (l+1+r+2)) :=
  (sliding (l+1+r)).filter fun c => decide (c.i.val ≠ l)

theorem rows_iff (l r : Nat) (x : Index l r → Bool) :
    Satisfies (clauses l r) x ↔
      ∀ t : Fin (l+1+r), t.val ≠ l → (row t).TrueAt x := by
  constructor
  · exact fun ok t ne => ok _ (List.mem_filter.mpr ⟨row_mem t,decide_eq_true ne⟩)
  · intro ok c mem
    obtain ⟨listed,ne⟩ := List.mem_filter.mp mem
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp listed
    exact ok t (of_decide_eq_true ne)

def left (l r : Nat) (x : Index l r → Bool) (i : Fin (l+2)) :=
  x ⟨i.val,by omega⟩

def right (l r : Nat) (x : Index l r → Bool) (i : Fin (r+2)) :=
  x ⟨l+1+i.val,by omega⟩

theorem split_iff (l r : Nat) (x : Index l r → Bool) :
    Satisfies (clauses l r) x ↔
      Satisfies (sliding l) (left l r x) ∧ Satisfies (sliding r) (right l r x) := by
  rw [rows_iff,row_iff,row_iff]
  constructor
  · intro h
    exact ⟨fun t => h ⟨t.val,by omega⟩ (by dsimp; omega),
      fun t => h ⟨l+1+t.val,by omega⟩ (by dsimp; omega)⟩
  · rintro ⟨lo,hi⟩ t ne
    by_cases lt : t.val < l
    · exact lo ⟨t.val,lt⟩
    let j : Fin r := ⟨t.val-(l+1),by omega⟩
    have eq : t = (⟨l+1+j.val,by omega⟩ : Fin (l+1+r)) := Fin.ext (by dsimp [j]; omega)
    rw [eq]
    exact hi j

def residue (l : Nat) : Fin 3 := ⟨(l+1)%3,by omega⟩

/-- Both arguments are global residues. Shifting the right chain to
    start at zero subtracts the residue of the shared slot. -/
def Matches (l r : Nat) (x : Index l r → Bool) (p q : Fin 3) :=
  left l r x = phase p ∧ right l r x = phase (q - residue l)

def Compatible (l : Nat) (p q : Fin 3) :=
  decide ((l+1)%3 = p.val) = decide ((l+1)%3 = q.val)

def glue (l r : Nat) (p q : Fin 3) (i : Index l r) :=
  if i.val ≤ l+1 then phase p i else phase q i

private theorem shift (l : Nat) (q : Fin 3) (i : Nat) :
    decide ((l+1+i)%3 = q.val) = decide (i%3 = (q - residue l).val) := by
  apply decide_eq_decide.mpr
  rw [Fin.sub_def]
  simp only [residue]
  omega

theorem matches_compatible {x : Index l r → Bool} {p q : Fin 3}
    (hit : Matches l r x p q) : Compatible l p q := by
  have lo := congrFun hit.1 ⟨l+1,by omega⟩
  have hi := congrFun hit.2 ⟨0,by omega⟩
  unfold Compatible
  rw [shift l q 0]
  exact lo.symm.trans hi

theorem glue_matches (r : Nat) {p q : Fin 3} (ok : Compatible l p q) :
    Matches l r (glue l r p q) p q := by
  constructor
  · funext i
    exact if_pos (by change i.val ≤ l+1; omega)
  · funext i
    obtain ⟨i,inside⟩ := i
    simp only [right,glue,phase,← shift]
    split
    · have zero : i = 0 := by omega
      subst i
      exact ok
    · rfl

theorem glue_iff (l r : Nat) (p q : Fin 3) :
    (∃ x, Matches l r x p q) ↔ Compatible l p q :=
  ⟨fun ⟨_,ok⟩ => matches_compatible ok,fun ok => ⟨_,glue_matches r ok⟩⟩

theorem glue_unique {x : Index l r → Bool} {p q : Fin 3} (hit : Matches l r x p q) :
    x = glue l r p q := by
  funext i
  rw [glue]
  split
  · exact congrFun hit.1 ⟨i.val,by omega⟩
  · let j : Fin (r+2) := ⟨i.val-(l+1),by omega⟩
    have eq : i = (⟨l+1+j.val,by omega⟩ : Index l r) := Fin.ext (by dsimp [j]; omega)
    rw [eq,phase,shift]
    exact congrFun hit.2 j

private theorem shift_back : ∀ a b : Fin 3, a+b-b = a ∧ a-b+b = a := by decide +kernel

theorem by_phases (hl : 0 < l) (hr : 0 < r) (x : Index l r → Bool) :
    Satisfies (clauses l r) x ↔ ∃ p q, Matches l r x p q := by
  rw [split_iff,Sliding.classify hl,Sliding.classify hr]
  constructor
  · rintro ⟨⟨p,left⟩,⟨q,right⟩⟩
    exact ⟨p,q+residue l,left,by rw [(shift_back _ _).1]; exact right⟩
  · rintro ⟨p,q,a,b⟩
    exact ⟨⟨p,a⟩,⟨_,b⟩⟩

/-- Label 0 lights the common slot. The other four labels choose
    either of the two remaining residues independently on each side. -/
def pair (s : Fin 3) (c : Fin 5) : Fin 3 × Fin 3 :=
  match c.val with
  | 0 => (s,s)
  | 1 => (s+1,s+1)
  | 2 => (s+1,s+2)
  | 3 => (s+2,s+1)
  | _ => (s+2,s+2)

def label (s p q : Fin 3) : Fin 5 :=
  if p = s then 0
  else if p = s+1 then if q = s+1 then 1 else 2
  else if q = s+1 then 3 else 4

theorem label_pair : ∀ s : Fin 3, ∀ c : Fin 5,
    label s (pair s c).1 (pair s c).2 = c := by decide +kernel

private theorem table : ∀ s p q : Fin 3,
    pair s (label s p q) = (p,q) ↔ decide (s.val = p.val) = decide (s.val = q.val) := by
  decide +kernel

theorem pair_label (l : Nat) (p q : Fin 3) :
    pair (residue l) (label (residue l) p q) = (p,q) ↔ Compatible l p q :=
  table (residue l) p q

theorem pair_compatible (l : Nat) (c : Fin 5) :
    Compatible l (pair (residue l) c).1 (pair (residue l) c).2 := by
  rw [← pair_label,label_pair]

/-- A total point decoder consulting only the label and the two indices. -/
def decode (l r : Nat) (c : Fin 5) : Index l r → Bool :=
  let pq := pair (residue l) c
  glue l r pq.1 pq.2

/-- Two probes per segment. Correct on legal words, with arbitrary
    behavior on invalid words. This function does not check validity. -/
def encode (l r : Nat) (x : Index l r → Bool) : Fin 5 :=
  label (residue l) (tag (left l r x)) (tag (right l r x) + residue l)

private theorem encode_matches {x : Index l r → Bool} {p q : Fin 3} (ok : Matches l r x p q) :
    encode l r x = label (residue l) p q := by
  rw [encode,ok.1,ok.2,tag_phase,tag_phase,(shift_back _ _).2]

theorem decode_sat (l r : Nat) (c : Fin 5) : Satisfies (clauses l r) (decode l r c) := by
  have ok := glue_matches r (pair_compatible l c)
  rw [split_iff,decode]
  rw [ok.1,ok.2]
  exact ⟨phase_sat _,phase_sat _⟩

theorem encode_decode (l r : Nat) (c : Fin 5) : encode l r (decode l r c) = c :=
  (encode_matches (glue_matches r (pair_compatible l c))).trans (label_pair _ _)

theorem decode_encode (hl : 0 < l) (hr : 0 < r) {x : Index l r → Bool}
    (ok : Satisfies (clauses l r) x) : decode l r (encode l r x) = x := by
  obtain ⟨p,q,hit⟩ := (by_phases hl hr x).mp ok
  rw [encode_matches hit,decode,(pair_label _ _ _).mpr (matches_compatible hit)]
  exact (glue_unique hit).symm

theorem decode_injective (l r : Nat) {a b : Fin 5}
    (same : decode l r a = decode l r b) : a = b := by
  rw [← encode_decode l r a,same,encode_decode]

theorem classify (hl : 0 < l) (hr : 0 < r) (x : Index l r → Bool) :
    Satisfies (clauses l r) x ↔ ∃ c : Fin 5, decode l r c = x :=
  ⟨fun h => ⟨_,decode_encode hl hr h⟩,fun ⟨c,eq⟩ => eq ▸ decode_sat l r c⟩

theorem lower (l r : Nat) {m : Nat} (save : (Index l r → Bool) → Fin m)
    (get : Fin m → Index l r → Bool)
    (exact : ∀ x, Satisfies (clauses l r) x → get (save x) = x) : 5 ≤ m := by
  apply finCode_card_le (fun c => save (decode l r c))
  intro a b same
  exact decode_injective l r (by rw [← exact _ (decode_sat l r a),same,exact _ (decode_sat l r b)])

theorem labels_iff (hl : 0 < l) (hr : 0 < r) (m : Nat) :
    (∃ save : (Index l r → Bool) → Fin m, ∃ get : Fin m → Index l r → Bool,
      ∀ x, Satisfies (clauses l r) x → get (save x) = x) ↔ 5 ≤ m := by
  constructor
  · rintro ⟨save,get,ok⟩
    exact lower l r save get ok
  · intro large
    refine ⟨fun x => Fin.castLE large (encode l r x),
      fun i => decode l r ⟨i.val%5,by omega⟩,fun x ok => ?_⟩
    change decode l r ⟨(encode l r x).val % 5,_⟩ = x
    apply Eq.trans _ (decode_encode hl hr ok)
    exact congrArg (decode l r) (Fin.ext (Nat.mod_eq_of_lt (encode l r x).isLt))

/-- Labels 2 and 3 are the extra solutions. Restoring the omitted
    window exposes respectively zero and two selected identities. -/
private theorem seam_table : ∀ (s : Fin 3) (c : Fin 5),
    (decide ((s+2).val = (pair s c).1.val)).toNat +
    (decide (s.val = (pair s c).1.val)).toNat +
    (decide ((s+1).val = (pair s c).2.val)).toNat =
      if c = 2 then 0 else if c = 3 then 2 else 1 := by decide +kernel

def missing (l r : Nat) := row (n := l+1+r) ⟨l,by omega⟩

theorem missing_sum (l r : Nat) (c : Fin 5) :
    (decode l r c (missing l r).i).toNat +
    (decode l r c (missing l r).j).toNat +
    (decode l r c (missing l r).k).toNat =
      if c = 2 then 0 else if c = 3 then 2 else 1 := by
  have first : l%3 = (residue l + 2).val := by
    rw [Fin.add_def]
    simp only [residue,show (2 : Fin 3).val = 2 from rfl]
    omega
  have last : (l+2)%3 = (residue l + 1).val := by
    rw [Fin.add_def]
    simp only [residue,show (1 : Fin 3).val = 1 from rfl]
    omega
  simp only [decode,missing,row,glue,phase,if_pos (Nat.le_succ l),if_pos (Nat.le_refl _),
    if_neg (by omega : ¬l+2 ≤ l+1)]
  rw [first,last]
  exact seam_table (residue l) c

theorem full_iff (l r : Nat) (c : Fin 5) :
    Satisfies (sliding (l+1+r)) (decode l r c) ↔ c ≠ 2 ∧ c ≠ 3 := by
  have test : Satisfies (sliding (l+1+r)) (decode l r c) ↔
      (missing l r).TrueAt (decode l r c) := by
    rw [row_iff]
    refine ⟨fun ok => ok ⟨l,by omega⟩,fun h t => ?_⟩
    by_cases cut : t.val = l
    · rw [show t = ⟨l,by omega⟩ from Fin.ext cut]
      exact h
    exact (rows_iff ..).mp (decode_sat l r c) t cut
  rw [test,Clause.TrueAt,missing_sum]
  clear test
  revert c
  decide +kernel

open Universal (RightZero locate)
open FrontStream (span)

/-- Replay just one slot, without constructing the chain or its payload. -/
def read (l r z : Nat) (c : Fin 5) (i : Index l r) : Input :=
  PairMeasure.replay (PairMeasure.atIndex z (decode l r c i).toNat)

theorem read_eq (l r z : Nat) (c : Fin 5) : read l r z c = inputs z (decode l r c) := by
  funext i
  simp only [read,inputs,payload,materialize,Vector.getElem_ofFn,BitVec.toNat_ofNat]
  cases decode l r c i <;> rfl

theorem read_size (l r z : Nat) (c : Fin 5) (i : Index l r) :
    (read l r z c i).length ≤ 9 := PairMeasure.replay_size _

theorem read_joint (l r : Nat) (zero : RightZero z) (len : locate z = 8) (c : Fin 5) :
    Joint ((clauses l r).map Clause.request) (fun _ => z) (read l r z c) := by
  rw [read_eq]
  exact (verify_iff _ _ _).mp ((verify_exact zero len _ _).mpr (decode_sat l r c))

theorem read_width (l r : Nat) (zero : RightZero z) (len : locate z = 8)
    (c : Fin 5) (i : Index l r) :
    span (read l r z c i) = 8 + (decode l r c i).toNat := by
  rw [read_eq,width zero len]

private theorem clause_span {n : Nat} (c : Clause n) (x : Fin n → Input) :
    span (c.request.expand x) = span (x c.i) + span (x c.j) + span (x c.k) := by
  change span ((x c.i ++ x c.j) ++ x c.k) = _
  rw [span_append,span_append]

theorem missing_span (l r : Nat) (zero : RightZero z) (len : locate z = 8) (c : Fin 5) :
    span ((missing l r).request.expand (read l r z c)) =
      if c = 2 then 24 else if c = 3 then 26 else 25 := by
  have add (a b c : Nat) : 8+a+(8+b)+(8+c) = 24+(a+b+c) := by omega
  have targets : ∀ d : Fin 5, 24 + (if d = 2 then 0 else if d = 3 then 2 else 1) =
      if d = 2 then 24 else if d = 3 then 26 else 25 := by decide +kernel
  simp only [clause_span,read_width l r zero len,add,missing_sum,targets]

/-- Every identity still occurs in at least one surviving window. -/
private theorem covered (hl : 0 < l) (hr : 0 < r) (i : Index l r) :
    ∃ c ∈ clauses l r, i = c.i ∨ i = c.j ∨ i = c.k := by
  let t : Fin (l+1+r) := ⟨if i.val ≤ l+1 then min i.val (l-1) else min i.val (l+r),by
    split <;> omega⟩
  refine ⟨row t,List.mem_filter.mpr ⟨row_mem t,decide_eq_true ?_⟩,?_⟩
  · change t.val ≠ l
    unfold t
    dsimp
    split <;> omega
  · have h : i.val = t.val ∨ i.val = t.val+1 ∨ i.val = t.val+2 := by
      dsimp [t]
      split <;> omega
    exact h.imp Fin.ext (Or.imp Fin.ext Fin.ext)

theorem profile (hl : 0 < l) (hr : 0 < r) (len : locate z = 8)
    {y : Index l r → Input} (ok : Joint ((clauses l r).map Clause.request) (fun _ => z) y)
    (i : Index l r) : span (y i) = 8 + (decode l r (encode l r (bits y)) i).toNat := by
  rw [decode_encode hl hr (extract len ok)]
  have lo (j : Index l r) : 8 ≤ span (y j) := by
    have h := Universal.locate_le (Dense.Layout.compile (y j))
    rwa [Universal.forget_compile,ok.1 j,len,Universal.distance,Dense.Layout.compile_span] at h
  obtain ⟨c,mem,occurs⟩ := covered hl hr i
  have sum := (holds c y).mp (ok.2 _ (List.mem_map_of_mem mem))
  have hi : span (y i) ≤ 9 := by
    have := lo c.i
    have := lo c.j
    have := lo c.k
    rcases occurs with h|h|h <;> rw [h] <;> omega
  have := lo i
  by_cases nine : span (y i) = 9 <;> simp [bits,nine] <;> omega

/-- The recovered quantity is the layout action including its actual
    displacement. Distinct raw inputs may have the same layout code. -/
theorem roundtrip (hl : 0 < l) (hr : 0 < r) (zero : RightZero z) (len : locate z = 8)
    {y : Index l r → Input} (ok : Joint ((clauses l r).map Clause.request) (fun _ => z) y)
    (i : Index l r) :
    Dense.Layout.compile (read l r z (encode l r (bits y)) i) = Dense.Layout.compile (y i) := by
  apply Universal.joint_injective
  · rw [Universal.forget_compile,Universal.forget_compile,(read_joint l r zero len _).1 i,ok.1 i]
  · rw [Universal.distance,Universal.distance,Dense.Layout.compile_span,Dense.Layout.compile_span,
      read_width l r zero len,profile hl hr len ok i]

theorem layout_lower (l r : Nat) (zero : RightZero z) (len : locate z = 8) {m : Nat}
    (save : (Index l r → Input) → Fin m) (get : Fin m → Index l r → Nat)
    (exact : ∀ y, Joint ((clauses l r).map Clause.request) (fun _ => z) y →
      ∀ i, get (save y) i = Dense.Layout.compile (y i)) : 5 ≤ m := by
  apply finCode_card_le (fun c => save (read l r z c))
  intro a b same
  apply decode_injective l r
  funext i
  have eq : Dense.Layout.compile (read l r z a i) = Dense.Layout.compile (read l r z b i) := by
    rw [← exact _ (read_joint l r zero len a),same,exact _ (read_joint l r zero len b)]
  have sizes := congrArg Universal.distance eq
  rw [Universal.distance,Universal.distance,Dense.Layout.compile_span,Dense.Layout.compile_span,
    read_width l r zero len,read_width l r zero len] at sizes
  apply Bool.eq_iff_iff.mpr
  rw [← Bool.toNat_eq_one,← Bool.toNat_eq_one,Nat.add_left_cancel sizes]

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.ExactOne.Diagram.Bucket.Sliding.OneHole
