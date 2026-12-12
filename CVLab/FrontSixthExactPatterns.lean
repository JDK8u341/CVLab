import CVLab.FrontSixthManyExactOne
import CVLab.NamedSeparatorGlue

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.ExactOne.Patterns

open Universal (RightZero locate)
open Dense

variable {n z : Nat} {c : Clause n} {ports : List (Fin n)} {p : Option (Fin n)}

/-- Keep all three occurrences while checking the clause. -/
def slots (c : Clause n) := [c.i,c.j,c.k]

def single (i : Fin n) (j : Fin n) : Bool := decide (j = i)

/-- Project the selected identity, using none when it is hidden. -/
def mark (ports : List (Fin n)) (i : Fin n) : Option (Fin n) :=
  if i ∈ ports then some i else none

def encode (ports : List (Fin n)) (b : Fin n → Bool) := ports.find? b

def picks (c : Clause n) : List (Fin n) :=
  (slots c).filter (fun i => decide ((single i c.i).toNat +
    (single i c.j).toNat + (single i c.k).toNat = 1))

/-- At most three candidate assignments are examined, even if the
    surrounding problem contains arbitrarily many variables. -/
def patterns (c : Clause n) (ports : List (Fin n)) : List (Option (Fin n)) :=
  ((picks c).map (mark ports)).eraseDups

theorem pick_iff (i : Fin n) : i ∈ picks c ↔ i ∈ slots c ∧ c.TrueAt (single i) := by
  simp only [picks,List.mem_filter,decide_eq_true_eq,Clause.TrueAt]

theorem distinct (c : Clause n) (ports : List (Fin n)) : (patterns c ports).Nodup :=
  eraseDupsLoop_distinct _ [] List.Pairwise.nil

theorem member :
    p ∈ patterns c ports ↔ ∃ i ∈ slots c, c.TrueAt (single i) ∧ mark ports i = p := by
  simp only [patterns,List.eraseDups,eraseDupsLoop_member,List.not_mem_nil,or_false,
    List.mem_map,pick_iff,and_assoc]

private theorem unique {b : Fin n → Bool} (ok : c.TrueAt b)
    {i j : Fin n} (hi : i ∈ slots c) (hj : j ∈ slots c) (bi : b i) (bj : b j) : i = j := by
  have ti := Bool.toNat_eq_one.mpr bi
  have tj := Bool.toNat_eq_one.mpr bj
  simp only [slots,List.mem_cons,List.not_mem_nil,or_false] at hi hj
  unfold Clause.TrueAt at ok
  rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;> omega

/-- Change the unused variables to false. Shared occurrences still
    receive one common value. -/
theorem localize {b : Fin n → Bool} (ok : c.TrueAt b) :
    ∃ i ∈ slots c, c.TrueAt (single i) ∧ ∀ j ∈ slots c, b j = single i j := by
  have found : ∃ i ∈ slots c, b i = true := by
    by_cases a : b c.i = true
    · exact ⟨_,by simp [slots],a⟩
    by_cases d : b c.j = true
    · exact ⟨_,by simp [slots],d⟩
    refine ⟨c.k,by simp [slots],?_⟩
    simpa [Clause.TrueAt,Bool.eq_false_iff.mpr a,Bool.eq_false_iff.mpr d] using ok
  obtain ⟨i,hi,bi⟩ := found
  have agree (j : Fin n) (hj : j ∈ slots c) : b j = single i j := by
    apply Bool.eq_iff_iff.mpr
    rw [single,decide_eq_true_eq]
    exact ⟨fun bj => unique ok hj hi bj bi,fun h => h.symm ▸ bi⟩
  refine ⟨i,hi,?_,agree⟩
  rw [Clause.TrueAt,← agree c.i (by simp [slots]),← agree c.j (by simp [slots]),
    ← agree c.k (by simp [slots])]
  exact ok

private theorem project {i : Fin n} {b : Fin n → Bool}
    (agree : ∀ j ∈ ports, b j = single i j) : encode ports b = mark ports i := by
  unfold encode mark
  cases hit : ports.find? b with
  | none =>
    rw [if_neg (by
      intro mem
      exact List.find?_eq_none.mp hit _ mem (by rw [agree _ mem]; simp [single]))]
  | some j =>
    have mem := List.mem_of_find?_eq_some hit
    have yes := List.find?_some hit
    rw [agree _ mem,single,decide_eq_true_eq] at yes
    subst j
    rw [if_pos mem]

theorem exact (inside : ports ⊆ slots c) :
    p ∈ patterns c ports ↔ ∃ b, c.TrueAt b ∧ encode ports b = p := by
  rw [member]
  constructor
  · rintro ⟨i,_,ok,rfl⟩
    exact ⟨single i,ok,project (i := i) (fun _ _ => rfl)⟩
  · rintro ⟨b,ok,rfl⟩
    obtain ⟨i,mem,hit,agree⟩ := localize ok
    exact ⟨i,mem,hit,(project (fun j hj => agree j (inside hj))).symm⟩

theorem decode (inside : ports ⊆ slots c) {b : Fin n → Bool}
    (ok : c.TrueAt b) {j : Fin n} (hj : j ∈ ports) :
    encode ports b = some j ↔ b j = true := by
  obtain ⟨i,_,_,agree⟩ := localize ok
  rw [project (fun k mem => agree k (inside mem)),agree j (inside hj),single,decide_eq_true_eq,mark]
  split
  · simp [eq_comm]
  · rename_i off
    simp [show j ≠ i from fun h => off (h ▸ hj)]

private theorem exposed (c : Clause n) (ports cover : List (Fin n)) (sub : ports ⊆ cover) :
    (patterns c ports).length ≤ cover.length+1 := by
  have image : ∀ x ∈ patterns c ports, x ∈ none :: cover.map some := by
    intro x mem
    obtain ⟨i,_,_,rfl⟩ := member.mp mem
    rw [mark]
    split
    · exact List.mem_cons_of_mem _ (List.mem_map_of_mem (sub (by assumption)))
    · exact List.mem_cons_self
  simpa only [List.length_cons,List.length_map] using
    nodup_length_of_subset _ _ (distinct c ports) image

theorem bound (c : Clause n) (ports : List (Fin n)) :
    (patterns c ports).length ≤ min 3 (ports.length+1) := by
  rw [Nat.le_min]
  constructor
  · have sub : ∀ x ∈ patterns c ports, x ∈ (picks c).map (mark ports) := by
      intro x mem
      obtain ⟨i,hi,ok,e⟩ := member.mp mem
      exact List.mem_map.mpr ⟨i,(pick_iff _).mpr ⟨hi,ok⟩,e⟩
    have le := nodup_length_of_subset _ _ (distinct c ports) sub
    rw [List.length_map] at le
    exact Nat.le_trans le (List.length_filter_le _ (slots c))
  · exact exposed c ports ports (fun _ h => h)

/-- Repeating a boundary identity never increases the capacity bound. -/
theorem identity_bound (c : Clause n) (ports : List (Fin n)) :
    (patterns c ports).length ≤ min 3 (ports.eraseDups.length+1) := by
  refine Nat.le_min.mpr ⟨(Nat.le_min.mp (bound c ports)).1,exposed _ _ _ ?_⟩
  intro i mem
  exact (eraseDupsLoop_member _ _ []).mpr (.inl mem)

/-- The three maxima are attained by the very same clause. -/
theorem sharp :
    patterns (⟨0,1,2⟩ : Clause 4) [0] = [some 0,none] ∧
    patterns (⟨0,1,2⟩ : Clause 4) [0,1] = [some 0,some 1,none] ∧
    patterns (⟨0,1,2⟩ : Clause 4) [0,1,2] = [some 0,some 1,some 2] := by decide +kernel

theorem repeated (i j : Fin n) (ports : List (Fin n)) :
    patterns ⟨i,i,j⟩ ports = if i = j then [] else [mark ports j] := by
  by_cases eq : i = j
  · subst j
    simp [patterns,picks,slots,single]; rfl
  · simp [patterns,picks,slots,single,eq,Ne.symm eq]; rfl

/-- A boundary value is realizable if the original requests have one
    joint physical witness with precisely that exposed assignment. -/
def Supports (z : Nat) (c : Clause n) (ports : List (Fin n)) (p : Option (Fin n))
    (extra : List (Clause n)) : Prop :=
  ∃ x, Joint (([c] ++ extra).map Clause.request) (fun _ => z) x ∧ encode ports (bits x) = p

private theorem supports_iff (zero : RightZero z) (len : locate z = 8) (extra : List (Clause n)) :
    Supports z c ports p extra ↔
      ∃ b, Satisfies ([c] ++ extra) b ∧ encode ports b = p := by
  constructor
  · rintro ⟨x,ok,eq⟩
    exact ⟨_,extract len ok,eq⟩
  · rintro ⟨b,ok,eq⟩
    exact ⟨inputs z b,(verify_iff _ _ _).mp ((verify_exact zero len _ b).mpr ok),
      by rw [roundtrip zero len,eq]⟩

theorem physical (zero : RightZero z) (len : locate z = 8) (inside : ports ⊆ slots c) :
    Supports z c ports p [] ↔ p ∈ patterns c ports := by
  rw [supports_iff zero len,exact inside]
  simp [Satisfies]

/-- Fix both the relative output and its absolute placement code.
    Neither records which boundary pattern was used. -/
theorem common_output (zero : RightZero z) {x : Fin n → Input} {extra : List (Clause n)}
    (ok : Joint (([c] ++ extra).map Clause.request) (fun _ => z) x) :
    c.request.relative (fun _ => z) = z ∧
    Universal.lift? z 25 = some (Layout.compile (c.request.expand x)) :=
  ⟨identical_output zero c,placement zero ok (by simp)⟩

/-- A fresh identity appears twice. This forces it false and tests
    exactly one exposed variable using another request of target 25. -/
def probe (i aux : Fin n) : Clause n := ⟨i,aux,aux⟩

theorem probe_iff (i aux : Fin n) (b : Fin n → Bool) :
    (probe i aux).TrueAt b ↔ b i = true ∧ b aux = false := by
  rw [probe,Clause.TrueAt]
  dsimp only
  cases b i <;> cases b aux <;> decide

theorem append_probe (zero : RightZero z) (len : locate z = 8) (inside : ports ⊆ slots c)
    (valid : p ∈ patterns c ports) {i aux : Fin n} (mem : i ∈ ports) (fresh : aux ∉ slots c) :
    Supports z c ports p [probe i aux] ↔ p = some i := by
  rw [supports_iff zero len]
  constructor
  · rintro ⟨b,ok,rfl⟩
    exact (decode inside (ok c (by simp)) mem).mpr
      ((probe_iff i aux b).mp (ok _ (by simp))).1
  · intro eq
    obtain ⟨j,hit,on,rfl⟩ := member.mp valid
    have lit : single j i = true := (decode inside on mem).mp
      ((project (i := j) (b := single j) (fun _ _ => rfl)).trans eq)
    have unused : single j aux = false := decide_eq_false (fun e => fresh (e.symm ▸ hit))
    refine ⟨single j,?_,project (i := j) (fun _ _ => rfl)⟩
    simp [Satisfies,on,probe_iff,lit,unused]

/-- Equality of answers to the single-clause continuations is already
    enough to recover the entire projected pattern. -/
theorem distinguish (zero : RightZero z) (len : locate z = 8) (inside : ports ⊆ slots c)
    {p q : Option (Fin n)} (a : p ∈ patterns c ports) (b : q ∈ patterns c ports)
    {aux : Fin n} (fresh : aux ∉ slots c)
    (same : ∀ i ∈ ports, Supports z c ports p [probe i aux] ↔ Supports z c ports q [probe i aux]) :
    p = q := by
  have agree (i : Fin n) (mem : i ∈ ports) : p = some i ↔ q = some i :=
    (append_probe zero len inside a mem fresh).symm.trans
      ((same i mem).trans (append_probe zero len inside b mem fresh))
  have used {i : Fin n} (yes : some i ∈ patterns c ports) : i ∈ ports := by
    obtain ⟨_,_,eq⟩ := (exact inside).mp yes
    exact List.mem_of_find?_eq_some eq
  cases p with
  | some i => exact ((agree i (used a)).mp rfl).symm
  | none =>
    cases q with
    | none => rfl
    | some i => exact (agree i (used b)).mpr rfl

namespace Family

variable {k : Nat}

/-- Each independent group uses three identities and a private auxiliary.
    Its first two identities may be referenced by the continuation. -/
def slot (i : Fin k) (d : Fin 3) : Fin (4*k+1) := ⟨4*i.val+d.val,by omega⟩
def aux (i : Fin k) : Fin (4*k+1) := ⟨4*i.val+3,by omega⟩
def fresh (k : Nat) : Fin (4*k+1) := ⟨4*k,by omega⟩

def triple (i : Fin k) : Clause (4*k+1) := ⟨slot i 0,slot i 1,slot i 2⟩

def group (i : Fin k) (d : Fin 3) := [triple i,probe (slot i d) (aux i)]

/-- Linear-size prefixes. Every request has the same output code and
    target. A private constraint chooses one of the three legal patterns. -/
def history (w : Fin k → Fin 3) : List (Clause (4*k+1)) :=
  (List.finRange k).flatMap (fun i => group i (w i))

def query (i : Fin k) (d : Fin 2) := probe (slot i d.castSucc) (fresh k)

theorem length (w : Fin k → Fin 3) : (history w).length = 2*k := by
  have count (is : List (Fin k)) : (is.flatMap (fun i => group i (w i))).length = 2*is.length := by
    induction is with
    | nil => rfl
    | cons i is ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons]
      change 2+_ = _
      omega
  rw [history,count,List.length_finRange]

theorem disjoint (i j : Fin k) (diff : i ≠ j) (d e : Fin 3)
    {x y : Clause (4*k+1)} (a : x ∈ group i d) (b : y ∈ group j e) :
    ∀ v ∈ slots x, v ∉ slots y := by
  have position (i : Fin k) (d : Fin 3) {x : Clause (4*k+1)} (a : x ∈ group i d)
      {v : Fin (4*k+1)} (mem : v ∈ slots x) : v.val/4 = i.val := by
    simp only [group,List.mem_cons,List.not_mem_nil,or_false] at a
    rcases a with rfl|rfl <;>
      simp only [slots,triple,probe,List.mem_cons,List.not_mem_nil,or_false] at mem <;>
      rcases mem with rfl|rfl|rfl <;> simp only [slot,aux] <;> omega
  intro v left right
  exact diff (Fin.ext ((position i d a left).symm.trans (position j e b right)))

def assignment (w : Fin k → Fin 3) (x : Fin (4*k+1)) : Bool :=
  if within : x.val/4 < k then decide (x.val%4 = (w ⟨x.val/4,within⟩).val) else false

private theorem at_slot (w : Fin k → Fin 3) (i : Fin k) (d : Fin 3) :
    assignment w (slot i d) = decide (w i = d) := by
  have pos : (slot i d).val/4 = i.val := by unfold slot; dsimp; omega
  have low : (slot i d).val%4 = d.val := by unfold slot; dsimp; omega
  simp only [assignment,pos,low,dif_pos i.isLt,Fin.mk_val]
  apply decide_eq_decide.mpr
  omega

private theorem at_aux (w : Fin k → Fin 3) (i : Fin k) : assignment w (aux i) = false := by
  rw [assignment]
  split
  · apply decide_eq_false
    unfold aux
    dsimp
    omega
  · rfl

private theorem at_fresh (w : Fin k → Fin 3) : assignment w (fresh k) = false := by
  rw [assignment,dif_neg (by simp [fresh])]

private theorem third (d : Fin 3) :
    (decide (d = 0)).toNat + (decide (d = 1)).toNat + (decide (d = 2)).toNat = 1 := by
  revert d
  decide

theorem satisfies (w : Fin k → Fin 3) : Satisfies (history w) (assignment w) := by
  intro c mem
  obtain ⟨i,_,localMem⟩ := List.mem_flatMap.mp mem
  simp only [group,List.mem_cons,List.not_mem_nil,or_false] at localMem
  rcases localMem with rfl|rfl
  · simp only [triple,Clause.TrueAt,at_slot,third]
  · rw [probe_iff,at_slot,at_aux]
    simp

private theorem forced {w : Fin k → Fin 3} {b : Fin (4*k+1) → Bool}
    (ok : Satisfies (history w) b) (i : Fin k) (d : Fin 3) :
    b (slot i d) = true ↔ w i = d := by
  have both (c : Clause (4*k+1)) (h : c ∈ group i (w i)) := ok c
    (List.mem_flatMap.mpr ⟨i,mem_finRange i,h⟩)
  have on := ((probe_iff (slot i (w i)) (aux i) b).mp (both _ (by simp [group]))).1
  have live (e : Fin 3) : slot i e ∈ slots (triple i) := by
    have opts : e = 0 ∨ e = 1 ∨ e = 2 := by revert e; decide
    rcases opts with rfl|rfl|rfl <;> simp [slots,triple]
  constructor
  · intro yes
    have eq := unique (both (triple i) (by simp [group])) (live (w i)) (live d) on yes
    have pos := congrArg Fin.val eq
    simp only [slot] at pos
    omega
  · intro eq
    rwa [← eq]

theorem append_iff (zero : RightZero z) (len : locate z = 8)
    (w : Fin k → Fin 3) (i : Fin k) (d : Fin 2) :
    Feasible (((history w) ++ [query i d]).map Clause.request) (fun _ => z) ↔
      w i = d.castSucc := by
  rw [reduction zero len]
  constructor
  · rintro ⟨b,ok⟩
    have left : Satisfies (history w) b := fun c mem => ok c (List.mem_append_left _ mem)
    exact (forced left i d.castSucc).mp
      ((probe_iff _ _ b).mp (ok (query i d) (by simp))).1
  · intro yes
    refine ⟨assignment w,?_⟩
    intro c mem
    rcases List.mem_append.mp mem with h|h
    · exact satisfies w _ h
    · obtain rfl := List.mem_singleton.mp h
      rw [query,probe_iff,at_slot,at_fresh]
      simp [yes]

private theorem two_tests (x y : Fin 3)
    (same : ∀ d : Fin 2, x = d.castSucc ↔ y = d.castSucc) : x = y := by
  revert x y
  decide

/-- Even if every allowed continuation is a single clause probing one
    of two exposed identities, no exact summary can use fewer than 3^k
    labels on this family. The proof uses ternary coding, not a search
    over assignments. -/
theorem lower (zero : RightZero z) (len : locate z = 8)
    (store : List (Clause (4*k+1)) → Fin labels)
    (answer : Fin labels → Fin k → Fin 2 → Bool)
    (correct : ∀ (w : Fin k → Fin 3) i d, answer (store (history w)) i d = true ↔
      Feasible (((history w) ++ [query i d]).map Clause.request) (fun _ => z)) :
    3^k ≤ labels := by
  let code := NamedSeparatorGlue.boundaryCode 3 k
  apply finCode_card_le (fun x => store (history (code.unrank x)))
  intro x y eq
  have same : code.unrank x = code.unrank y := by
    funext i
    apply two_tests
    intro d
    rw [← append_iff zero len,← append_iff zero len,← correct,← correct,eq]
  exact (code.right_inv x).symm.trans ((congrArg code.rank same).trans (code.right_inv y))

/-- All prefixes are feasible. Every request in every feasible prefix
    has one common output at both levels of coding. -/
theorem same_output (zero : RightZero z) (len : locate z = 8) (k : Nat) :
    ∃ code, ∀ w : Fin k → Fin 3,
      Feasible ((history w).map Clause.request) (fun _ => z) ∧
      ∀ x, Joint ((history w).map Clause.request) (fun _ => z) x → ∀ c ∈ history w,
        c.request.relative (fun _ => z) = z ∧ Layout.compile (c.request.expand x) = code := by
  have lift : (Universal.lift? z 25).isSome := by
    rw [Universal.lift_iff,if_pos zero,len]
    decide
  obtain ⟨code,hit⟩ := Option.isSome_iff_exists.mp lift
  refine ⟨code,fun w => ⟨(reduction zero len _).mpr ⟨_,satisfies w⟩,?_⟩⟩
  intro x ok c mem
  exact ⟨identical_output zero c,Option.some.inj ((placement zero ok mem).symm.trans hit)⟩

private def tag (c : Clause n) : Option (Fin 3) :=
  if c.j = c.k then some ⟨(c.i.val%4)%3,by omega⟩ else none

private theorem tags (w : Fin k → Fin 3) :
    (history w).filterMap tag = (List.finRange k).map w := by
  have group_tag (i : Fin k) : (group i (w i)).filterMap tag = [w i] := by
    have diff : slot i 1 ≠ slot i 2 := by
      intro eq
      have := congrArg Fin.val eq
      simp [slot] at this
    have pos : (⟨((slot i (w i)).val%4)%3,by omega⟩ : Fin 3) = w i := by
      apply Fin.ext
      dsimp only [slot]
      omega
    simp [group,triple,probe,tag,diff,pos]
  have collect (is : List (Fin k)) :
      (is.flatMap (fun i => group i (w i))).filterMap tag = is.map w := by
    induction is with
    | nil => rfl
    | cons i is ih => rw [List.flatMap_cons,List.filterMap_append,group_tag,ih]; rfl
  exact collect _

/-- Read one ternary digit per group from the local constraints. No list
    of global assignments is constructed. Correctness is for this family. -/
def store (cs : List (Clause (4*k+1))) : Fin (3^k) :=
  let digits := (cs.filterMap tag).toArray
  (NamedSeparatorGlue.boundaryCode 3 k).rank (fun i => digits[i.val]?.getD 0)

open NamedSeparatorGlue (boundaryCode)

theorem digit {k : Nat} (w : Fin k → Fin 3) (i : Fin k) :
    ((boundaryCode 3 k).rank w).val / 3^(k-1-i.val) % 3 = (w i).val := by
  induction k with
  | zero => exact i.elim0
  | succ k ih =>
    let tail := fun j : Fin k => w j.castSucc
    let head := w (Fin.last k)
    let r := ((boundaryCode 3 k).rank tail).val
    have step : ((boundaryCode 3 (k+1)).rank w).val = r*3 + head.val := rfl
    rw [step]
    cases i using Fin.lastCases with
    | last =>
      rw [Fin.val_last,show k+1-1-k = 0 by omega,Nat.pow_zero,Nat.div_one,Nat.add_comm,
        Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt head.isLt]
    | cast i =>
      have q : (r*3 + head.val) / 3 = r := by
        rw [Nat.add_comm,Nat.add_mul_div_right _ _ (by decide : 0 < 3),
          Nat.div_eq_of_lt head.isLt,Nat.zero_add]
      rw [show i.castSucc.val = i.val from rfl,show k+1-1-i.val = k-1-i.val+1 by omega,Nat.pow_succ,
        Nat.mul_comm (3^(k-1-i.val)) 3,← Nat.div_div_eq_div_mul,q]
      exact ih tail i

/-- Query a single ternary digit directly, without recursively constructing
    the function of all boundary values. -/
def answer (label : Fin (3^k)) (i : Fin k) (d : Fin 2) : Bool :=
  decide (label.val / 3^(k-1-i.val) % 3 = d.val)

theorem store_history (w : Fin k → Fin 3) :
    store (history w) = (NamedSeparatorGlue.boundaryCode 3 k).rank w := by
  rw [store,tags]
  apply congrArg (NamedSeparatorGlue.boundaryCode 3 k).rank
  funext i
  rw [List.getElem?_toArray,List.getElem?_map,List.getElem?_eq_getElem (by simp),List.getElem_finRange]
  rfl

theorem upper (zero : RightZero z) (len : locate z = 8) (w : Fin k → Fin 3) (i : Fin k) (d : Fin 2) :
    answer (store (history w)) i d = true ↔
      Feasible ((history w ++ [query i d]).map Clause.request) (fun _ => z) := by
  rw [append_iff zero len,store_history,answer,digit,decide_eq_true_eq]
  exact ⟨fun h => Fin.ext h,fun h => congrArg Fin.val h⟩

end Family

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.ExactOne.Patterns
