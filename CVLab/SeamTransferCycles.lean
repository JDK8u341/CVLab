import CVLab.SeamCountTransfer

namespace CVLab.ContiguousSeam.CountTransfer

/-- Relation powers count whole segments, keeping each intermediate pair existential. -/
def power (table : Transfer) : Nat → Transfer
  | 0 => identity
  | n+1 => join table (power table n)

def Cycles (table : Transfer) (n : Nat) : Prop := ∃ p, read (power table n) p p = true

def Walk (table : Transfer) (n : Nat) (start finish : Pair) : Prop :=
  read (power table n) start finish = true

theorem walk_zero (t : Transfer) (a b : Pair) : Walk t 0 a b ↔ a = b := by
  simp [Walk,power,identity]

theorem walk_next (t : Transfer) (n : Nat) (a b : Pair) :
    Walk t (n+1) a b ↔ ∃ c, read t a c = true ∧ Walk t n c b := by
  exact read_join t _ a b

theorem walk_one (t : Transfer) (a b : Pair) : Walk t 1 a b ↔ read t a b = true := by
  rw [walk_next]
  constructor
  · rintro ⟨c,fits,last⟩
    rwa [(walk_zero ..).mp last] at fits
  · exact fun h => ⟨b,h,(walk_zero ..).mpr rfl⟩

private theorem walk_add (t : Transfer) (m n : Nat) (a b c : Pair)
    (left : Walk t m a b) (right : Walk t n b c) : Walk t (m+n) a c := by
  induction m generalizing a with
  | zero => simpa only [Nat.zero_add,(walk_zero ..).mp left] using right
  | succ m ih =>
    obtain ⟨d,e,tail⟩ := (walk_next ..).mp left
    rw [show m+1+n = (m+n)+1 by omega]
    exact (walk_next ..).mpr ⟨d,e,ih _ tail⟩

private theorem find_repeat (a b c d e : Pair) :
    a=b ∨ a=c ∨ a=d ∨ a=e ∨ b=c ∨ b=d ∨ b=e ∨ c=d ∨ c=e ∨ d=e := by
  rcases a with ⟨a₀,a₁⟩
  rcases b with ⟨b₀,b₁⟩
  rcases c with ⟨c₀,c₁⟩
  rcases d with ⟨d₀,d₁⟩
  rcases e with ⟨e₀,e₁⟩
  exact (by decide +kernel : ∀ a₀ a₁ b₀ b₁ c₀ c₁ d₀ d₁ e₀ e₁ : Bool,
    (a₀,a₁)=(b₀,b₁) ∨ (a₀,a₁)=(c₀,c₁) ∨ (a₀,a₁)=(d₀,d₁) ∨ (a₀,a₁)=(e₀,e₁) ∨
    (b₀,b₁)=(c₀,c₁) ∨ (b₀,b₁)=(d₀,d₁) ∨ (b₀,b₁)=(e₀,e₁) ∨ (c₀,c₁)=(d₀,d₁) ∨
    (c₀,c₁)=(e₀,e₁) ∨ (d₀,d₁)=(e₀,e₁)) a₀ a₁ b₀ b₁ c₀ c₁ d₀ d₁ e₀ e₁

private theorem all_four (a b c d p : Pair)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    p=a ∨ p=b ∨ p=c ∨ p=d := by
  rcases find_repeat a b c d p with h|h|h|h|h|h|h|h|h|h
  · exact (ab h).elim
  · exact (ac h).elim
  · exact (ad h).elim
  · exact .inl h.symm
  · exact (bc h).elim
  · exact (bd h).elim
  · exact .inr (.inl h.symm)
  · exact (cd h).elim
  · exact .inr (.inr (.inl h.symm))
  · exact .inr (.inr (.inr h.symm))

theorem short_cycle_of_four {t : Transfer} {a e : Pair} (path : Walk t 4 a e) :
    Cycles t 1 ∨ Cycles t 2 ∨ Cycles t 3 ∨ Cycles t 4 := by
  obtain ⟨b,ab,remaining⟩ := (walk_next t 3 a e).mp path
  obtain ⟨c,bc,remaining⟩ := (walk_next t 2 b e).mp remaining
  obtain ⟨d,cd,de⟩ := (walk_next t 1 c e).mp remaining
  have ab' := (walk_one ..).mpr ab
  have bc' := (walk_one ..).mpr bc
  have cd' := (walk_one ..).mpr cd
  have ac := walk_add t 1 1 a b c ab' bc'
  have bd := walk_add t 1 1 b c d bc' cd'
  have ce := walk_add t 1 1 c d e cd' de
  have ad := walk_add t 2 1 a c d ac cd'
  have be := walk_add t 2 1 b d e bd de
  rcases find_repeat a b c d e with h|h|h|h|h|h|h|h|h|h
  · exact .inl ⟨a,h.symm ▸ ab'⟩
  · exact .inr (.inl ⟨a,h.symm ▸ ac⟩)
  · exact .inr (.inr (.inl ⟨a,h.symm ▸ ad⟩))
  · exact .inr (.inr (.inr ⟨a,h.symm ▸ path⟩))
  · exact .inl ⟨b,h.symm ▸ bc'⟩
  · exact .inr (.inl ⟨b,h.symm ▸ bd⟩)
  · exact .inr (.inr (.inl ⟨b,h.symm ▸ be⟩))
  · exact .inl ⟨c,h.symm ▸ cd'⟩
  · exact .inr (.inl ⟨c,h.symm ▸ ce⟩)
  · exact .inl ⟨d,h.symm ▸ de⟩

/-- The table is the graph of an injective function on four two-bit states. -/
def Graph (t : Transfer) (f : Pair → Pair) : Prop :=
  ∀ a b, read t a b = true ↔ f a = b

def Permutes (t : Transfer) : Prop := ∃ f, Graph t f ∧ ∀ a b, f a = f b → a = b

private theorem onto_pair (f : Pair → Pair) (inj : ∀ a b, f a = f b → a = b) (value : Pair) :
    ∃ a, f a = value := by
  let a : Pair := (false,false)
  let b : Pair := (true,false)
  let c : Pair := (false,true)
  let d : Pair := (true,true)
  rcases all_four (f a) (f b) (f c) (f d) value
      (fun h => (by decide : a ≠ b) (inj _ _ h)) (fun h => (by decide : a ≠ c) (inj _ _ h))
      (fun h => (by decide : a ≠ d) (inj _ _ h)) (fun h => (by decide : b ≠ c) (inj _ _ h))
      (fun h => (by decide : b ≠ d) (inj _ _ h)) (fun h => (by decide : c ≠ d) (inj _ _ h))
    with h|h|h|h
  · exact ⟨a,h.symm⟩
  · exact ⟨b,h.symm⟩
  · exact ⟨c,h.symm⟩
  · exact ⟨d,h.symm⟩

theorem graph_join {a b : Transfer} {f g : Pair → Pair}
    (left : Graph a f) (right : Graph b g) : Graph (join a b) (g ∘ f) := by
  intro x z
  rw [read_join]
  change (∃ mid, read a x mid = true ∧ read b mid z = true) ↔ g (f x) = z
  constructor
  · rintro ⟨mid,found,last⟩
    rw [(left x mid).mp found]
    exact (right mid z).mp last
  · exact fun h => ⟨f x,(left ..).mpr rfl,(right ..).mpr h⟩

/-- For a permutation output, each witness at the join is required and
    every intermediate state is used exactly once. -/
theorem permutation_factors (a b : Transfer) (perm : Permutes (join a b)) :
    Permutes a ∧ Permutes b := by
  obtain ⟨f,graph,inj⟩ := perm
  have existsMid (x : Pair) : ∃ m, read a x m = true ∧ read b m (f x) = true :=
    (read_join ..).mp ((graph x (f x)).mpr rfl)
  let middle (x : Pair) := Classical.choose (existsMid x)
  have reads (x : Pair) : read a x (middle x) = true ∧ read b (middle x) (f x) = true :=
    Classical.choose_spec (existsMid x)
  have middleInj (x y : Pair) (equal : middle x = middle y) : x = y := by
    apply inj
    apply (graph x (f y)).mp
    apply (read_join ..).mpr
    exact ⟨middle y,equal ▸ (reads x).1,(reads y).2⟩
  have left : Graph a middle := by
    intro x u
    constructor
    · intro seen
      obtain ⟨y,atU⟩ := onto_pair middle middleInj u
      have outcome : f x = f y := (graph x (f y)).mp ((read_join ..).mpr ⟨u,seen,atU ▸ (reads y).2⟩)
      rw [inj x y outcome,atU]
    · rintro rfl
      exact (reads x).1
  let preimage (m : Pair) := Classical.choose (onto_pair middle middleInj m)
  have pre (m : Pair) : middle (preimage m) = m := Classical.choose_spec (onto_pair middle middleInj m)
  have right : Graph b (f ∘ preimage) := by
    intro m z
    constructor
    · intro seen
      have arrives : read a (preimage m) m = true :=
        (congrArg (read a (preimage m)) (pre m)).symm.trans (reads (preimage m)).1
      exact (graph (preimage m) z).mp ((read_join ..).mpr ⟨m,arrives,seen⟩)
    · intro found
      change f (preimage m) = z at found
      have depart := congrArg (fun q => read b q (f (preimage m))) (pre m)
      exact found ▸ (depart.symm.trans (reads (preimage m)).2)
  refine ⟨⟨middle,left,middleInj⟩,⟨f ∘ preimage,right,?_⟩⟩
  intro x y equal
  have eq := congrArg middle (inj _ _ equal)
  rwa [pre,pre] at eq

private theorem forced_successor (t : Transfer) (start next turn last : Pair)
    (cover : ∀ p, p = start ∨ p = next ∨ p = turn ∨ p = last)
    (closing : read t last start = true) (prior : read t turn last = true)
    (one : ¬ Cycles t 1) (two : ¬ Cycles t 2) (three : ¬ Cycles t 3)
    (p : Pair) (edge : read t start p = true) : next = p := by
  have final := (walk_one ..).mpr closing
  rcases cover p with h | h | h | h
  · subst p
    exact (one ⟨start,(walk_one ..).mpr edge⟩).elim
  · exact h.symm
  · subst p
    exact (three ⟨start,(walk_next ..).mpr ⟨turn,edge,(walk_next ..).mpr ⟨last,prior,final⟩⟩⟩).elim
  · subst p
    exact (two ⟨start,(walk_next ..).mpr ⟨last,edge,final⟩⟩).elim

/-- On four states, a shortest closed walk of length four uses every
    vertex. Every other edge would give a shorter closed walk. -/
theorem permutation_of_only_four (t : Transfer) (loop : Cycles t 4)
    (one : ¬ Cycles t 1) (two : ¬ Cycles t 2) (three : ¬ Cycles t 3) : Permutes t := by
  obtain ⟨a,route⟩ := loop
  obtain ⟨b,ab,rest⟩ := (walk_next t 3 a a).mp route
  obtain ⟨c,bc,rest⟩ := (walk_next t 2 b a).mp rest
  obtain ⟨d,cd,finish⟩ := (walk_next t 1 c a).mp rest
  have da := (walk_one ..).mp finish
  have different {p q : Pair} (sense : read t p q = true) : p ≠ q := by
    rintro rfl
    exact one ⟨p,(walk_one ..).mpr sense⟩
  have ac : a ≠ c := by
    intro eq
    exact two ⟨a,(walk_next ..).mpr ⟨b,ab,(walk_one ..).mpr (eq.symm ▸ bc)⟩⟩
  have bd : b ≠ d := by
    intro eq
    exact two ⟨b,(walk_next ..).mpr ⟨c,bc,(walk_one ..).mpr (eq.symm ▸ cd)⟩⟩
  have cover (p : Pair) := all_four a b c d p (different ab) ac (different da).symm (different bc) bd (different cd)
  have coverB (p : Pair) : p=b ∨ p=c ∨ p=d ∨ p=a := by simpa [or_comm,or_left_comm,or_assoc] using cover p
  have coverC (p : Pair) : p=c ∨ p=d ∨ p=a ∨ p=b := by simpa [or_comm,or_left_comm,or_assoc] using cover p
  have coverD (p : Pair) : p=d ∨ p=a ∨ p=b ∨ p=c := by simpa [or_comm,or_left_comm,or_assoc] using cover p
  let next (p : Pair) : Pair := if p=a then b else if p=b then c else if p=c then d else a
  have atA : next a = b := by simp [next]
  have atB : next b = c := by simp [next,(different ab).symm]
  have atC : next c = d := by simp [next,ac.symm,(different bc).symm]
  have atD : next d = a := by simp [next,different da,bd.symm,(different cd).symm]
  have graph : Graph t next := by
    intro p q
    rcases cover p with h | h | h | h
    · subst p
      rw [atA]
      exact ⟨forced_successor t a b c d cover da cd one two three q,fun h => h ▸ ab⟩
    · subst p
      rw [atB]
      exact ⟨forced_successor t b c d a coverB ab da one two three q,fun h => h ▸ bc⟩
    · subst p
      rw [atC]
      exact ⟨forced_successor t c d a b coverC bc ab one two three q,fun h => h ▸ cd⟩
    · subst p
      rw [atD]
      exact ⟨forced_successor t d a b c coverD cd bc one two three q,fun h => h ▸ da⟩
  let previous (p : Pair) : Pair := if p=b then a else if p=c then b else if p=d then c else d
  have inverse (p : Pair) : previous (next p) = p := by
    rcases cover p with h | h | h | h
    · subst p
      simp [previous,atA]
    · subst p
      simp [previous,atB,(different bc).symm]
    · subst p
      simp [previous,atC,bd.symm,(different cd).symm]
    · subst p
      simp [previous,atD,different ab,ac,(different da).symm]
  exact ⟨next,graph,fun x y h => (inverse x).symm.trans ((congrArg previous h).trans (inverse y))⟩

end CVLab.ContiguousSeam.CountTransfer
