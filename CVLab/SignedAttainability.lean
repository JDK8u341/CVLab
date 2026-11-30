import CVLab.SignedPorts

namespace CVLab

universe u

structure SignedWeight (Name : Type u) where
  key : Name
  low : Nat
  high : Nat

namespace SignedWeight

variable {Name : Type u}

def amount (group : SignedWeight Name) (value : Bool) : Nat :=
  if value then group.high else group.low

def total (bits : Name → Bool) (groups : List (SignedWeight Name)) : Nat :=
  (groups.map fun group => group.amount (bits group.key)).sum

def Admits (pins : Name → Option Bool) (bits : Name → Bool) : Prop :=
  ∀ name value, pins name = some value → bits name = value

/-- Bit n records that a total of n can be attained. A new independent
    variable shifts by its two contributions, then takes the union. -/
def reachable (pins : Name → Option Bool) : List (SignedWeight Name) → Nat
  | [] => 1
  | group :: tail =>
    let rest := reachable pins tail
    match pins group.key with
    | some value => rest <<< group.amount value
    | none => (rest <<< group.low) ||| (rest <<< group.high)

private theorem reachable_cons (pins : Name → Option Bool) (head : SignedWeight Name)
    (tail : List (SignedWeight Name)) (n : Nat) :
    (reachable pins (head :: tail)).testBit n = true ↔
      ∃ value, (∀ b, pins head.key = some b → value = b) ∧ head.amount value ≤ n ∧
        (reachable pins tail).testBit (n-head.amount value) = true := by
  cases choice : pins head.key with
  | some b =>
    simp only [reachable,choice,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · rintro ⟨bound,hit⟩
      exact ⟨b,fun _ equal => Option.some.inj equal,bound,hit⟩
    · rintro ⟨value,same,bound,hit⟩
      rw [same b rfl] at bound hit
      exact ⟨bound,hit⟩
  | none =>
    simp only [reachable,choice,Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,
      Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · rintro (⟨bound,hit⟩ | ⟨bound,hit⟩)
      · exact ⟨false,by simp,bound,hit⟩
      · exact ⟨true,by simp,bound,hit⟩
    · rintro ⟨value,_,bound,hit⟩
      cases value
      · exact Or.inl ⟨bound,hit⟩
      · exact Or.inr ⟨bound,hit⟩

private theorem total_congr {first second : Name → Bool} (groups : List (SignedWeight Name))
    (agree : ∀ group ∈ groups, first group.key = second group.key) :
    total first groups = total second groups := by
  unfold total
  apply congrArg List.sum
  exact List.map_congr_left (fun group listed => congrArg group.amount (agree group listed))

theorem reachable_iff [DecidableEq Name] (pins : Name → Option Bool)
    (groups : List (SignedWeight Name)) (distinct : (groups.map SignedWeight.key).Nodup) (n : Nat) :
    (reachable pins groups).testBit n = true ↔ ∃ bits, Admits pins bits ∧ total bits groups = n := by
  induction groups generalizing n with
  | nil =>
    simp only [reachable,Nat.testBit_one_eq_true_iff_self_eq_zero,total,List.map_nil,List.sum_nil]
    constructor
    · intro zero
      exact ⟨fun k => (pins k).getD false,fun k b known => by simp [known],zero.symm⟩
    · rintro ⟨_,_,zero⟩
      exact zero.symm
  | cons group tail ih =>
    have separate := List.nodup_cons.mp distinct
    rw [reachable_cons]
    constructor
    · rintro ⟨value,allowed,bound,reachableTail⟩
      obtain ⟨bits,pinned,count⟩ := (ih separate.2 _).mp reachableTail
      let extend (name : Name) := if name = group.key then value else bits name
      refine ⟨extend,?_,?_⟩
      · intro name b specified
        by_cases equal : name = group.key
        · subst name
          exact (if_pos rfl).trans (allowed b specified)
        · exact (if_neg equal).trans (pinned name b specified)
      · have tailSame : total extend tail = total bits tail := by
          apply total_congr
          intro entry member
          have other : entry.key ≠ group.key := fun equal =>
            separate.1 (List.mem_map.mpr ⟨entry,member,equal⟩)
          exact if_neg other
        change group.amount (extend group.key) + total extend tail = n
        rw [tailSame,count,show extend group.key = value from if_pos rfl]
        omega
    · rintro ⟨bits,pinned,count⟩
      refine ⟨bits group.key,pinned group.key,?_,(ih separate.2 _).mpr ⟨bits,pinned,?_⟩⟩
      all_goals
        change group.amount (bits group.key) + total bits tail = n at count
        omega

end SignedWeight

namespace SignedPort

variable {Name : Type u} [DecidableEq Name]

private def keys : List (SignedPort Name × Nat) → List Name
  | [] => []
  | (port,_) :: tail =>
    let rest := keys tail
    match port.key with
    | none => rest
    | some name => if name ∈ rest then rest else name :: rest

private theorem mem_keys (terms : List (SignedPort Name × Nat)) (name : Name) :
    name ∈ keys terms ↔ ∃ term ∈ terms, term.1.key = some name := by
  induction terms generalizing name with
  | nil => simp [keys]
  | cons term tail ih =>
    rcases term with ⟨port,value⟩
    cases options : port.key with
    | none => simpa [keys,options] using ih name
    | some other =>
      by_cases duplicate : other ∈ keys tail
      · constructor
        · intro included
          obtain ⟨entry,present,related⟩ := (ih name).mp (by simpa [keys,options,duplicate] using included)
          exact ⟨entry,List.mem_cons_of_mem _ present,related⟩
        · rintro ⟨entry,present,related⟩
          rcases List.mem_cons.mp present with rfl | outside
          · have equal := Option.some.inj (options.symm.trans related)
            simp [keys,options,duplicate,← equal]
          · simpa [keys,options,duplicate] using (ih name).mpr ⟨entry,outside,related⟩
      · simp only [keys,options,duplicate,if_false,List.mem_cons,ih]
        constructor
        · rintro (rfl | ⟨entry,present,related⟩)
          · exact ⟨(port,value),Or.inl rfl,options⟩
          · exact ⟨entry,Or.inr present,related⟩
        · rintro ⟨entry,rfl | present,related⟩
          · exact Or.inl (Option.some.inj (related.symm.trans options))
          · exact Or.inr ⟨entry,present,related⟩

private theorem keys_nodup (terms : List (SignedPort Name × Nat)) : (keys terms).Nodup := by
  induction terms with
  | nil => simp [keys]
  | cons term tail ih =>
    rcases term with ⟨port,value⟩
    cases choice : port.key with
    | none => simpa [keys,choice] using ih
    | some name =>
      by_cases duplicate : name ∈ keys tail
      · simpa [keys,choice,duplicate] using ih
      · simpa [keys,choice,duplicate] using List.nodup_cons.mpr ⟨duplicate,ih⟩

def tally (bits : Name → Bool) (terms : List (SignedPort Name × Nat)) : Nat :=
  (terms.map fun term => if term.1.eval bits then term.2 else 0).sum

private def termsAt (name : Name) (terms : List (SignedPort Name × Nat)) : List (SignedPort Name × Nat) :=
  terms.filter fun term => decide (term.1.key = some name)

private def termsExcept (name : Name) (terms : List (SignedPort Name × Nat)) : List (SignedPort Name × Nat) :=
  terms.filter fun term => decide (term.1.key ≠ some name)

private theorem tally_split (bits : Name → Bool) (name : Name) (terms : List (SignedPort Name × Nat)) :
    tally bits terms = tally bits (termsAt name terms) + tally bits (termsExcept name terms) := by
  induction terms with
  | nil => rfl
  | cons term tail ih =>
    by_cases same : term.1.key = some name <;>
      simp [termsAt,termsExcept,tally,same] at ih ⊢ <;> omega

private theorem tally_termsAt (bits : Name → Bool) (name : Name) (terms : List (SignedPort Name × Nat)) :
    tally bits (termsAt name terms) = tally (fun _ => bits name) (termsAt name terms) := by
  unfold tally
  apply congrArg List.sum
  apply List.map_congr_left
  intro term listed
  have related := of_decide_eq_true (List.mem_filter.mp listed).2
  rcases term with ⟨port,weight⟩
  cases port with
  | const _ => contradiction
  | lit actual flip =>
    have equal : actual = name := Option.some.inj related
    rw [equal]
    rfl

private def collect (terms : List (SignedPort Name × Nat)) : List Name → Nat × List (SignedWeight Name)
  | [] => (tally (fun _ => false) terms,[])
  | name :: tail =>
    let group := termsAt name terms
    let rest := collect (termsExcept name terms) tail
    (rest.1,⟨name,tally (fun _ => false) group,tally (fun _ => true) group⟩ :: rest.2)

def weights (terms : List (SignedPort Name × Nat)) : Nat × List (SignedWeight Name) :=
  collect terms (keys terms)

private theorem collect_names (terms : List (SignedPort Name × Nat)) (names : List Name) :
    (collect terms names).2.map SignedWeight.key = names := by
  induction names generalizing terms with
  | nil => rfl
  | cons name tail ih => simp [collect,ih]

theorem weights_nodup (terms : List (SignedPort Name × Nat)) : ((weights terms).2.map SignedWeight.key).Nodup := by
  unfold weights
  rw [collect_names]
  exact keys_nodup terms

theorem mem_weights {term : SignedPort Name × Nat} (terms : List (SignedPort Name × Nat))
    (listed : term ∈ terms) {name : Name} (related : term.1.key = some name) :
    name ∈ (weights terms).2.map SignedWeight.key := by
  unfold weights
  rw [collect_names]
  exact (mem_keys terms name).mpr ⟨term,listed,related⟩

private theorem collect_total (bits : Name → Bool) (terms : List (SignedPort Name × Nat))
    (names : List Name) (cover : ∀ term ∈ terms, ∀ name, term.1.key = some name → name ∈ names) :
    (collect terms names).1 + SignedWeight.total bits (collect terms names).2 = tally bits terms := by
  induction names generalizing terms with
  | nil =>
    simp only [collect,SignedWeight.total,List.map_nil,List.sum_nil,Nat.add_zero]
    unfold tally
    apply congrArg List.sum
    apply List.map_congr_left
    rintro ⟨port,weight⟩ member
    cases port with
    | const _ => rfl
    | lit k _ => exact False.elim (List.not_mem_nil (cover _ member k rfl))
  | cons name tail ih =>
    have remaining : ∀ term ∈ termsExcept name terms, ∀ k, term.1.key = some k → k ∈ tail := by
      intro term listed k linked
      have both := List.mem_filter.mp listed
      rcases List.mem_cons.mp (cover term both.1 k linked) with rfl | included
      · exact False.elim ((of_decide_eq_true both.2) linked)
      · exact included
    have peeled := ih (termsExcept name terms) remaining
    have weight : (SignedWeight.amount
        ⟨name,tally (fun _ => false) (termsAt name terms),tally (fun _ => true) (termsAt name terms)⟩ (bits name)) =
          tally bits (termsAt name terms) := by
      rw [tally_termsAt bits name terms]
      cases bits name <;> rfl
    rw [tally_split bits name terms]
    change (collect (termsExcept name terms) tail).1 +
        ((SignedWeight.amount
          ⟨name,tally (fun _ => false) (termsAt name terms),tally (fun _ => true) (termsAt name terms)⟩ (bits name)) +
          SignedWeight.total bits (collect (termsExcept name terms) tail).2) = _
    rw [weight]
    omega

theorem weights_total (bits : Name → Bool) (terms : List (SignedPort Name × Nat)) :
    (weights terms).1 + SignedWeight.total bits (weights terms).2 = tally bits terms :=
  collect_total bits terms (keys terms) (fun term listed name linked => (mem_keys terms name).mpr ⟨term,listed,linked⟩)

def reachableWeight (pins : Name → Option Bool) (grouped : Nat × List (SignedWeight Name)) : Nat :=
  (SignedWeight.reachable pins grouped.2) <<< grouped.1

theorem reachableWeight_iff (pins : Name → Option Bool) (terms : List (SignedPort Name × Nat)) (n : Nat) :
    (reachableWeight pins (weights terms)).testBit n = true ↔
      ∃ bits, SignedWeight.Admits pins bits ∧ tally bits terms = n := by
  rw [reachableWeight,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
    SignedWeight.reachable_iff pins _ (weights_nodup terms)]
  constructor
  · rintro ⟨bound,bits,pinned,count⟩
    refine ⟨bits,pinned,?_⟩
    rw [← weights_total bits terms,count]
    omega
  · rintro ⟨bits,pinned,count⟩
    refine ⟨?_,bits,pinned,?_⟩
    all_goals
      rw [← weights_total bits terms] at count
      omega

end SignedPort

end CVLab
