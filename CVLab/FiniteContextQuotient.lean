import Std

namespace CVLab.FiniteContextQuotient

/-- A finite deterministic interface with a response on every outgoing label. Response
types may encode which guarded channels are applicable. -/
structure Machine (states labels : Nat) (Response : Type u) where
  read : Fin states → Fin labels → Response
  next : Fin states → Fin labels → Fin states

variable {states labels : Nat} {Response : Type u}

def Machine.trace (machine : Machine states labels Response) (s : Fin states) :
    List (Fin labels) → List Response
  | [] => []
  | input::rest => machine.read s input :: machine.trace (machine.next s input) rest

private theorem listed (i : Fin n) : i ∈ List.finRange n :=
  List.mem_iff_getElem.mpr ⟨i.val,by simp,by simp⟩

abbrev Pairs (states : Nat) := Vector (Vector Bool states) states

def Pairs.same (table : Pairs states) (a b : Fin states) : Bool := table[a.val][b.val]

@[nospecialize] def Machine.refine [BEq Response] (machine : Machine states labels Response)
    (previous : Pairs states) : Pairs states :=
  Vector.ofFn fun a => Vector.ofFn fun b =>
    (List.finRange labels).all fun input =>
      (machine.read a input == machine.read b input) &&
        previous.same (machine.next a input) (machine.next b input)

/-- Compare bounded traces by reusing the preceding pair table. No words are enumerated. -/
def Machine.compare [BEq Response] (machine : Machine states labels Response) : Nat → Pairs states
  | 0 => Vector.replicate states (Vector.replicate states true)
  | depth+1 => machine.refine (machine.compare depth)

theorem Machine.refine_exact [BEq Response] [LawfulBEq Response] (machine : Machine states labels Response)
    (previous : Pairs states) (a b : Fin states) :
    (machine.refine previous).same a b = true ↔
      ∀ input, machine.read a input = machine.read b input ∧
        previous.same (machine.next a input) (machine.next b input) = true := by
  simp only [Machine.refine,Pairs.same,Vector.getElem_ofFn,List.all_eq_true,listed,true_implies,
    Bool.and_eq_true,beq_iff_eq]

theorem Machine.compare_exact [BEq Response] [LawfulBEq Response] (machine : Machine states labels Response)
    (depth : Nat) (a b : Fin states) :
    (machine.compare depth).same a b = true ↔
      ∀ word, word.length ≤ depth → machine.trace a word = machine.trace b word := by
  induction depth generalizing a b with
  | zero =>
    simp only [Machine.compare,Pairs.same,Vector.getElem_replicate,true_iff,Nat.le_zero_eq,List.length_eq_zero_iff]
    rintro _ rfl
    rfl
  | succ depth ih =>
    rw [Machine.compare,machine.refine_exact]
    constructor
    · intro same word bounded
      cases word with
      | nil => rfl
      | cons input rest =>
        obtain ⟨head,tail⟩ := same input
        simp only [Machine.trace,List.cons.injEq]
        exact ⟨head,(ih _ _).mp tail rest (by simpa using bounded)⟩
    · intro same input
      have one := List.cons.inj (same [input] (by simp))
      refine ⟨one.1,(ih _ _).mpr ?_⟩
      intro rest bounded
      exact (List.cons.inj (same (input::rest) (by simpa using bounded))).2

/-- A checked fixed point makes bounded agreement sufficient for every finite continuation. -/
theorem Machine.stable_exact [BEq Response] [LawfulBEq Response] (machine : Machine states labels Response)
    (depth : Nat) (stable : machine.compare (depth+1) = machine.compare depth) (a b : Fin states) :
    (machine.compare depth).same a b = true ↔ ∀ word, machine.trace a word = machine.trace b word := by
  constructor
  · intro same word
    induction word generalizing a b with
    | nil => rfl
    | cons input rest ih =>
      rw [← stable,Machine.compare,machine.refine_exact] at same
      simp only [Machine.trace,List.cons.injEq]
      exact ⟨(same input).1,ih _ _ (same input).2⟩
  · intro same
    exact (machine.compare_exact ..).mpr (fun word _ => same word)

/-- A stable pair table together with a certificate of how it was obtained. -/
structure Certificate [BEq Response] (machine : Machine states labels Response) where
  depth : Nat
  table : Pairs states
  exactTable : table = machine.compare depth
  stable : machine.refine table = table

private def Machine.seek [BEq Response] (machine : Machine states labels Response)
    (depth : Nat) (table : Pairs states) (exactTable : table = machine.compare depth) :
    Nat → Option (Certificate machine)
  | 0 => none
  | fuel+1 =>
    let updated := machine.refine table
    if stable : updated = table then some ⟨depth,table,exactTable,stable⟩
    else machine.seek (depth+1) updated (congrArg machine.refine exactTable) fuel

/-- Each unit of budget computes one round and tests for stability. Exhaustion is
reported during construction. -/
def Machine.certify [BEq Response] (machine : Machine states labels Response) (budget : Nat) :
    Option (Certificate machine) := machine.seek 0 (machine.compare 0) rfl budget

private def allPairs (n : Nat) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun a => (List.finRange n).map fun b => (a,b)

private def Pairs.agreements (table : Pairs states) : Nat :=
  (allPairs states).countP fun (a,b) => table.same a b

private theorem count_drop {p q : α → Bool} {xs : List α}
    (included : ∀ x ∈ xs, p x = true → q x = true)
    (different : ∃ x ∈ xs, p x = false ∧ q x = true) : xs.countP p < xs.countP q := by
  induction xs with
  | nil => simp at different
  | cons x rest ih =>
    have smaller := fun y used => included y (List.mem_cons_of_mem x used)
    by_cases last : p x = false ∧ q x = true
    · simp only [List.countP_cons,last.1,last.2,Bool.false_eq_true,if_false,if_true,Nat.zero_add,Nat.lt_succ_iff]
      exact List.countP_mono_left smaller
    · have same : p x = q x := by
        cases left : p x <;> cases right : q x <;> simp_all
      obtain ⟨y,used,sep⟩ := different
      have inTail := (List.mem_cons.mp used).resolve_left (fun equal => last (equal ▸ sep))
      have drop := ih smaller ⟨y,inTail,sep⟩
      simp only [List.countP_cons,same,Nat.add_lt_add_iff_right,drop]

private theorem Machine.refine_drops [BEq Response] [LawfulBEq Response] (machine : Machine states labels Response)
    (depth : Nat) (different : machine.compare (depth+1) ≠ machine.compare depth) :
    (machine.compare (depth+1)).agreements < (machine.compare depth).agreements := by
  let smaller := machine.compare (depth+1)
  let larger := machine.compare depth
  have included (a b : Fin states) (included : smaller.same a b = true) : larger.same a b = true :=
    (machine.compare_exact ..).mpr (fun w short => (machine.compare_exact ..).mp included w (by omega))
  have drop : ∃ a b, smaller.same a b = false ∧ larger.same a b = true := by
    apply Classical.byContradiction
    intro none
    apply different
    apply Vector.ext
    intro i hi
    apply Vector.ext
    intro j hj
    change smaller.same ⟨i,hi⟩ ⟨j,hj⟩ = larger.same ⟨i,hi⟩ ⟨j,hj⟩
    apply Bool.eq_iff_iff.mpr
    exact ⟨included _ _,fun large => by
      cases actual : smaller.same ⟨i,hi⟩ ⟨j,hj⟩
      · exact False.elim (none ⟨_,_,actual,large⟩)
      · rfl⟩
  obtain ⟨a,b,spot⟩ := drop
  apply count_drop (fun (a,b) _ => included a b)
  exact ⟨(a,b),List.mem_flatMap.mpr ⟨a,listed a,List.mem_map.mpr ⟨b,listed b,rfl⟩⟩,spot⟩

private theorem Machine.seek_succeeds [BEq Response] [LawfulBEq Response] (machine : Machine states labels Response)
    (budget depth : Nat) (table : Pairs states) (exactTable : table = machine.compare depth)
    (enough : table.agreements < budget) : (machine.seek depth table exactTable budget).isSome = true := by
  induction budget generalizing depth table with
  | zero => omega
  | succ fuel ih =>
    simp only [Machine.seek]
    split
    · rfl
    · rename_i unstable
      have drop : (machine.refine table).agreements < table.agreements := by
        rw [exactTable] at unstable ⊢
        exact machine.refine_drops depth unstable
      exact ih (depth+1) (machine.refine table) (congrArg machine.refine exactTable) (by omega)

/-- Each strict refinement removes at least one state pair, so a quadratic budget suffices. -/
theorem Machine.certify_succeeds [BEq Response] [LawfulBEq Response] (machine : Machine states labels Response) :
    (machine.certify (states*states+1)).isSome = true := by
  apply machine.seek_succeeds
  have count : (allPairs states).length = states*states := by
    simp [allPairs,List.map_const']
  have bound : (machine.compare 0).agreements ≤ states*states :=
    count ▸ List.countP_le_length
  omega

/-- Obtain a stable comparison table using the certified finite bound. -/
@[noinline, nospecialize] def Machine.certifyAll [BEq Response] [LawfulBEq Response]
    (machine : Machine states labels Response) :
    Certificate machine := (machine.certify (states*states+1)).get machine.certify_succeeds

theorem Certificate.trace_exact [BEq Response] [LawfulBEq Response] {machine : Machine states labels Response}
    (certificate : Certificate machine) (a b : Fin states) :
    certificate.table.same a b = true ↔ ∀ word, machine.trace a word = machine.trace b word := by
  rw [certificate.exactTable]
  exact machine.stable_exact certificate.depth
    (by simpa only [certificate.exactTable] using certificate.stable) a b

def Pairs.leader (table : Pairs states) (a : Fin states) : Fin states :=
  ((List.finRange states).find? (table.same a)).getD a

def Pairs.leaders (table : Pairs states) : List (Fin states) :=
  (List.finRange states).filter fun a => table.leader a == a

private theorem Machine.leader_same [BEq Response] [LawfulBEq Response] (machine : Machine states labels Response)
    (depth : Nat) (s : Fin states) : (machine.compare depth).same s ((machine.compare depth).leader s) = true := by
  unfold Pairs.leader
  cases hit : (List.finRange states).find? ((machine.compare depth).same s) with
  | none => exact (machine.compare_exact depth s s).mpr (fun _ _ => rfl)
  | some leader => exact List.find?_some hit

theorem Machine.leader_exact [BEq Response] [LawfulBEq Response] (machine : Machine states labels Response)
    (depth : Nat) (a b : Fin states) :
    (machine.compare depth).leader a = (machine.compare depth).leader b ↔
      (machine.compare depth).same a b = true := by
  let table := machine.compare depth
  have exactTrace := machine.compare_exact depth
  change table.leader a = table.leader b ↔ table.same a b = true
  have leaderWorks := machine.leader_same depth
  constructor
  · intro same
    exact (exactTrace a b).mpr fun word bound =>
      ((exactTrace a _).mp (leaderWorks a) word bound).trans
        (by rw [same]; exact ((exactTrace b _).mp (leaderWorks b) word bound).symm)
  · intro same
    have rows : table.same a = table.same b := by
      funext s
      apply Bool.eq_iff_iff.mpr
      rw [exactTrace,exactTrace]
      have context := (exactTrace a b).mp same
      exact ⟨fun left word bound => (context word bound).symm.trans (left word bound),
        fun right word bound => (context word bound).trans (right word bound)⟩
    have self : table.same a a = true := (exactTrace a a).mpr (fun _ _ => rfl)
    cases hit : (List.finRange states).find? (table.same a) with
    | none => exact False.elim ((List.find?_eq_none.mp hit) a (listed a) self)
    | some leader => simp only [Pairs.leader,← rows,hit,Option.getD_some]

private theorem Certificate.mem_leaders [BEq Response] [LawfulBEq Response] {machine : Machine states labels Response}
    (certificate : Certificate machine) (s : Fin states) : certificate.table.leader s ∈ certificate.table.leaders := by
  rw [certificate.exactTable]
  let table := machine.compare certificate.depth
  apply List.mem_filter.mpr
  refine ⟨listed _,beq_iff_eq.mpr ?_⟩
  exact ((machine.leader_exact certificate.depth s (table.leader s)).mpr
    (machine.leader_same certificate.depth s)).symm

theorem getElem_idxOf [BEq α] [LawfulBEq α] (xs : List α) (a : α) (used : a ∈ xs) :
    xs[xs.idxOf a]'(List.idxOf_lt_length used) = a := by
  induction xs with
  | nil => simp at used
  | cons head rest ih =>
    by_cases equal : head = a
    · subst head
      simp [List.idxOf_cons]
    · have inTail := (List.mem_cons.mp used).resolve_left (Ne.symm equal)
      simpa only [List.idxOf_cons,beq_eq_false_iff_ne.mpr equal,Bool.false_eq_true,if_false,
        List.getElem_cons_succ] using ih inTail

structure Classes (states : Nat) where
  size : Nat
  representatives : Vector (Fin states) size
  codes : Vector (Fin size) states

/-- Assign dense codes in order of the first original state in each equivalence class. -/
@[nospecialize] def Certificate.classes [BEq Response] [LawfulBEq Response] {machine : Machine states labels Response}
    (certificate : Certificate machine) : Classes states :=
  let table := certificate.table
  let representatives := table.leaders
  let codes := Vector.ofFn fun s => ⟨representatives.idxOf (table.leader s),
    List.idxOf_lt_length (certificate.mem_leaders s)⟩
  ⟨representatives.length,⟨representatives.toArray,by simp⟩,codes⟩

theorem Certificate.representative_exact [BEq Response] [LawfulBEq Response] {machine : Machine states labels Response}
    (certificate : Certificate machine) (s : Fin states) :
    certificate.classes.representatives[certificate.classes.codes[s.val].val] = certificate.table.leader s := by
  simp only [Certificate.classes,Vector.getElem_ofFn,Vector.getElem_mk,List.getElem_toArray]
  exact getElem_idxOf _ _ (certificate.mem_leaders s)

theorem Certificate.codes_exact [BEq Response] [LawfulBEq Response] {machine : Machine states labels Response}
    (certificate : Certificate machine) (a b : Fin states) :
    certificate.classes.codes[a.val] = certificate.classes.codes[b.val] ↔
      ∀ word, machine.trace a word = machine.trace b word := by
  have leader : certificate.table.leader a = certificate.table.leader b ↔ certificate.table.same a b = true := by
    simpa only [certificate.exactTable] using machine.leader_exact certificate.depth a b
  rw [← certificate.trace_exact,← leader]
  constructor
  · intro equal
    rw [← certificate.representative_exact a,← certificate.representative_exact b,equal]
  · intro equal
    apply Fin.ext
    simp only [Certificate.classes,Vector.getElem_ofFn,equal]

/-- Materialize a certified machine, with a dense state index and the original label alphabet. -/
@[noinline, nospecialize] def Certificate.pack [BEq Response] [LawfulBEq Response]
    {machine : Machine states labels Response}
    (certificate : Certificate machine) : Machine certificate.classes.size labels Response :=
  let classes := certificate.classes
  let observations := Vector.ofFn fun s : Fin classes.size => Vector.ofFn (machine.read classes.representatives[s.val])
  let transitions := Vector.ofFn fun s : Fin classes.size => Vector.ofFn fun input : Fin labels =>
    classes.codes[(machine.next classes.representatives[s.val] input).val]
  ⟨fun s input => observations[s.val][input.val],fun s input => transitions[s.val][input.val]⟩

theorem Certificate.pack_step [BEq Response] [LawfulBEq Response] {machine : Machine states labels Response}
    (certificate : Certificate machine) (s : Fin states) (input : Fin labels) :
    certificate.pack.read certificate.classes.codes[s.val] input = machine.read s input ∧
      certificate.pack.next certificate.classes.codes[s.val] input = certificate.classes.codes[(machine.next s input).val] := by
  have same : certificate.table.same s (certificate.table.leader s) = true := by
    simpa only [certificate.exactTable] using machine.leader_same certificate.depth s
  have traces := (certificate.trace_exact ..).mp same
  simp only [Certificate.pack,Vector.getElem_ofFn,certificate.representative_exact]
  refine ⟨(List.cons.inj (traces [input])).1.symm,(certificate.codes_exact ..).mpr ?_⟩
  intro rest
  exact (List.cons.inj (traces (input::rest))).2.symm

/-- A packed machine computes the same responses to an arbitrary finite sequence. -/
theorem Certificate.pack_trace [BEq Response] [LawfulBEq Response] {machine : Machine states labels Response}
    (certificate : Certificate machine) (s : Fin states) (word : List (Fin labels)) :
    certificate.pack.trace certificate.classes.codes[s.val] word = machine.trace s word := by
  induction word generalizing s with
  | nil => rfl
  | cons input rest ih =>
    rw [Machine.trace,Machine.trace,(certificate.pack_step s input).1,(certificate.pack_step s input).2,ih]

/-- Any deterministic encoding sufficient for every continuation separates the representatives
at each comparison depth. -/
theorem Machine.leaders_injective [BEq Response] [LawfulBEq Response] (machine : Machine states labels Response)
    (depth : Nat) (encode : Fin states → Code)
    (sound : ∀ a b, encode a = encode b → ∀ word, machine.trace a word = machine.trace b word)
    {a b : Fin states} (ha : a ∈ (machine.compare depth).leaders) (hb : b ∈ (machine.compare depth).leaders)
    (equal : encode a = encode b) : a = b := by
  have first := beq_iff_eq.mp (List.mem_filter.mp ha).2
  have last := beq_iff_eq.mp (List.mem_filter.mp hb).2
  have agrees := (machine.compare_exact depth a b).mpr (fun word _ => sound a b equal word)
  exact first.symm.trans (((machine.leader_exact depth a b).mpr agrees).trans last)

end CVLab.FiniteContextQuotient
