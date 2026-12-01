import CVLab.QuietSeamRankTranslation

namespace CVLab.CausalColumnSeam.QuietProbe.RankFunction

private def fires (cut : Option Nat) (rank : Nat) : Prop := ∃ k, cut = some k ∧ k < rank

private theorem fires_min (keys : List Nat) (rank : Nat) :
    fires keys.min? rank ↔ ∃ key ∈ keys, key < rank := by
  cases answer : keys.min? with
  | none =>
    have empty := List.min?_eq_none_iff.mp answer
    simp [fires,empty]
  | some cut =>
    obtain ⟨mem,least⟩ := List.min?_eq_some_iff'.mp answer
    constructor
    · rintro ⟨_,h,small⟩
      exact ⟨cut,mem,Option.some.inj h ▸ small⟩
    · rintro ⟨key,h,small⟩
      exact ⟨cut,rfl,Nat.lt_of_le_of_lt (least _ h) small⟩

/-- Pulling a cutoff through a clause can only use the original cutoff
    or the clause's own key. -/
private def pullKey (clause : RankClause) (target : Nat) : Nat :=
  if target < clause.floor then clause.key else max clause.key target

private theorem pullKey_choice (clause : RankClause) (target : Nat) :
    pullKey clause target = clause.key ∨ pullKey clause target = target := by
  unfold pullKey
  split
  · exact .inl rfl
  · cases Nat.le_total clause.key target with
    | inl h => exact .inr (Nat.max_eq_right h)
    | inr h => exact .inl (Nat.max_eq_left h)

private def firstAbove (f : RankFunction) (target : Nat) : Option Nat :=
  (f.map fun clause => pullKey clause target).min?

private theorem firstAbove_fires (f : RankFunction) (target rank : Nat) :
    fires (firstAbove f target) rank ↔ target < eval f rank := by
  rw [firstAbove,fires_min]
  change _ ↔ target+1 ≤ eval f rank
  rw [le_eval _ _ _ (Nat.succ_pos _)]
  constructor
  · rintro ⟨key,mem,hit⟩
    obtain ⟨clause,within,rfl⟩ := List.mem_map.mp mem
    refine ⟨clause,within,?_⟩
    unfold pullKey at hit
    split at hit <;> omega
  · rintro ⟨clause,within,hit,large⟩
    refine ⟨pullKey clause target,List.mem_map.mpr ⟨clause,within,rfl⟩,?_⟩
    unfold pullKey
    split <;> omega

private theorem firstAbove_key (f : RankFunction) (target key : Nat) (found : firstAbove f target = some key) :
    key ∈ keys f ∨ key = target := by
  obtain ⟨clause,inside,equal⟩ := List.mem_map.mp (List.min?_eq_some_iff'.mp found).1
  rcases pullKey_choice clause target with inherited | fixed
  · exact .inl (List.mem_map.mpr ⟨clause,inside,inherited.symm.trans equal⟩)
  · exact .inr (equal.symm.trans fixed)

private def restrict (f : RankFunction) (cut : Option Nat) : RankFunction :=
  cut.elim [] (fun low => f.map fun clause => ⟨max clause.key low,clause.floor⟩)

private theorem le_restrict (f : RankFunction) (cut : Option Nat) (rank k : Nat) (pos : 0 < k) :
    k ≤ eval (restrict f cut) rank ↔ fires cut rank ∧ k ≤ eval f rank := by
  cases cut with
  | none => simp [restrict,fires,Nat.not_le.mpr pos]
  | some low =>
    rw [le_eval _ _ _ pos,le_eval _ _ _ pos]
    simp only [restrict,Option.elim_some,List.mem_map,fires,Option.some.injEq]
    constructor
    · rintro ⟨_,⟨clause,mem,rfl⟩,bound,large⟩
      change max clause.key low < rank at bound
      exact ⟨⟨low,rfl,by omega⟩,clause,mem,by omega,large⟩
    · rintro ⟨⟨_,rfl,hit⟩,clause,mem,bound,large⟩
      exact ⟨_,⟨clause,mem,rfl⟩,(show max clause.key low < rank by omega),large⟩

private def pull (f g : RankFunction) : RankFunction :=
  g.filterMap fun clause => (firstAbove f clause.key).map fun cut => ⟨cut,clause.floor⟩

private theorem mem_pull (f g : RankFunction) (clause : RankClause) :
    clause ∈ pull f g ↔ ∃ orig ∈ g, ∃ cut, firstAbove f orig.key = some cut ∧ clause = ⟨cut,orig.floor⟩ := by
  simp only [pull,List.mem_filterMap]
  constructor
  · rintro ⟨orig,inside,got⟩
    cases h : firstAbove f orig.key with
    | none => simp [h] at got
    | some cut =>
      rw [h] at got
      change some (⟨cut,orig.floor⟩ : RankClause) = some clause at got
      exact ⟨orig,inside,cut,h,(Option.some.inj got).symm⟩
  · rintro ⟨orig,inside,cut,got,rfl⟩
    exact ⟨orig,inside,by simp [got]⟩

private theorem le_pull (f g : RankFunction) (rank k : Nat) (positive : 0 < k) :
    k ≤ eval (pull f g) rank ↔ ∃ clause ∈ g, clause.key < eval f rank ∧ k ≤ max rank clause.floor := by
  rw [le_eval _ _ _ positive]
  constructor
  · rintro ⟨clause,mem,on,bound⟩
    obtain ⟨orig,within,cut,found,rfl⟩ := (mem_pull f g clause).mp mem
    exact ⟨orig,within,(firstAbove_fires f _ _).mp ⟨cut,found,on⟩,bound⟩
  · rintro ⟨orig,within,on,bound⟩
    obtain ⟨cut,found,allowed⟩ := (firstAbove_fires f _ _).mpr on
    exact ⟨⟨cut,orig.floor⟩,(mem_pull f g _).mpr ⟨orig,within,cut,found,rfl⟩,allowed,bound⟩

private def continuation (f g : RankFunction) : Option Nat := (keys g).min?.bind (firstAbove f)

private theorem continuation_fires (f g : RankFunction) (rank : Nat) :
    fires (continuation f g) rank ↔ ∃ clause ∈ g, clause.key < eval f rank := by
  have memEquivalent : (∃ cut ∈ keys g, cut < eval f rank) ↔ ∃ clause ∈ g, clause.key < eval f rank := by
    simp only [keys,List.mem_map]
    constructor
    · rintro ⟨_,⟨c,within,rfl⟩,hit⟩
      exact ⟨c,within,hit⟩
    · rintro ⟨c,within,hit⟩
      exact ⟨c.key,⟨c,within,rfl⟩,hit⟩
  rw [← memEquivalent,← fires_min]
  cases least : (keys g).min? with
  | none => simp [continuation,least,fires]
  | some cut =>
    simp only [continuation,least,Option.bind_some,firstAbove_fires]
    simp [fires]
    exact firstAbove_fires f cut rank

/-- Composition retains the first function on inputs accepted by the
    second and pulls back each floor of the second. -/
def compose (f g : RankFunction) : RankFunction := normalize (restrict f (continuation f g) ++ pull f g)

theorem eval_compose (f g : RankFunction) (rank : Nat) : eval (compose f g) rank = eval g (eval f rank) := by
  apply eq_of_positive_le
  intro k positive
  rw [compose,eval_normalize,eval_append]
  have split : k ≤ max (eval (restrict f (continuation f g)) rank) (eval (pull f g) rank) ↔
      k ≤ eval (restrict f (continuation f g)) rank ∨ k ≤ eval (pull f g) rank := by omega
  rw [split,le_restrict _ _ _ _ positive,continuation_fires,le_pull _ _ _ _ positive,le_eval g k (eval f rank) positive]
  constructor
  · rintro (⟨⟨c,mem,hit⟩,bound⟩ | ⟨c,mem,hit,bound⟩)
    · exact ⟨c,mem,hit,Nat.le_trans bound (Nat.le_max_left _ _)⟩
    · have ordered : rank ≤ eval f rank := rank_le_eval f _ (by omega)
      exact ⟨c,mem,hit,by omega⟩
  · rintro ⟨c,mem,hit,bound⟩
    by_cases carry : k ≤ eval f rank
    · exact .inl ⟨⟨c,mem,hit⟩,carry⟩
    · exact .inr ⟨c,mem,hit,by omega⟩

private theorem continuation_key (f g : RankFunction) (k : Nat) (found : continuation f g = some k) :
    k ∈ keys f ∨ k ∈ keys g := by
  cases least : (keys g).min? with
  | none => simp [continuation,least] at found
  | some t =>
    simp only [continuation,least,Option.bind_some] at found
    rcases firstAbove_key f t k found with inF | rfl
    · exact .inl inF
    · exact .inr (List.min?_eq_some_iff'.mp least).1

theorem keys_compose (f g : RankFunction) (k : Nat) (mem : k ∈ keys (compose f g)) :
    k ∈ keys f ∨ k ∈ keys g := by
  rw [compose,keys_normalize] at mem
  obtain ⟨c,placed,rfl⟩ := List.mem_map.mp mem
  rcases List.mem_append.mp placed with carry | next
  · cases hit : continuation f g with
    | none => simp [restrict,hit] at carry
    | some cut =>
      simp only [restrict,hit,Option.elim_some] at carry
      obtain ⟨orig,within,rfl⟩ := List.mem_map.mp carry
      change max orig.key cut ∈ keys f ∨ max orig.key cut ∈ keys g
      cases Nat.le_total orig.key cut with
      | inl order => rw [Nat.max_eq_right order]; exact continuation_key f g cut hit
      | inr order => rw [Nat.max_eq_left order]; exact .inl (List.mem_map.mpr ⟨orig,within,rfl⟩)
  · obtain ⟨orig,within,cut,found,rfl⟩ := (mem_pull f g c).mp next
    rcases firstAbove_key f orig.key cut found with inF | rfl
    · exact .inl inF
    · exact .inr (List.mem_map.mpr ⟨orig,within,rfl⟩)

theorem keys_compose_nodup (f g : RankFunction) : (keys (compose f g)).Nodup :=
  keys_normalize_nodup _

theorem noUnit_compose (f g : RankFunction) (left : NoUnitFloor f) (right : NoUnitFloor g) :
    NoUnitFloor (compose f g) := by
  unfold compose
  apply noUnit_normalize
  intro c mem
  rcases List.mem_append.mp mem with first | last
  · cases cutoff : continuation f g with
    | none => simp [restrict,cutoff] at first
    | some cut =>
      simp only [restrict,cutoff,Option.elim_some] at first
      obtain ⟨prior,atSource,rfl⟩ := List.mem_map.mp first
      exact left prior atSource
  · obtain ⟨after,atSource,_,_,rfl⟩ := (mem_pull f g c).mp last
    exact right after atSource

private theorem min_shift (offset : Nat) (values : List Nat) :
    (values.map (shiftIndex offset)).min? = values.min?.map (shiftIndex offset) := by
  cases chosen : values.min? with
  | none =>
    have empty := List.min?_eq_none_iff.mp chosen
    simp [empty]
  | some key =>
    change (values.map (shiftIndex offset)).min? = some (shiftIndex offset key)
    obtain ⟨inList,least⟩ := List.min?_eq_some_iff'.mp chosen
    apply List.min?_eq_some_iff'.mpr
    refine ⟨List.mem_map.mpr ⟨key,inList,rfl⟩,?_⟩
    intro other mem
    obtain ⟨i,has,rfl⟩ := List.mem_map.mp mem
    exact (shiftIndex_le ..).mpr (least i has)

private theorem pullKey_shift (offset : Nat) (clause : RankClause) (target : Nat) :
    pullKey (shiftClause offset clause) (shiftIndex offset target) = shiftIndex offset (pullKey clause target) := by
  unfold pullKey
  simp only [shiftClause,shiftIndex_lt,shiftIndex_max]
  split
  · rfl
  · exact (shiftIndex_max offset clause.key target).symm

private theorem firstAbove_shift (offset : Nat) (f : RankFunction) (target : Nat) :
    firstAbove (shift offset f) (shiftIndex offset target) = (firstAbove f target).map (shiftIndex offset) := by
  unfold firstAbove shift
  have mapped : (List.map (shiftClause offset) f).map (fun c => pullKey c (shiftIndex offset target)) =
      (f.map (fun c => pullKey c target)).map (shiftIndex offset) := by
    simp only [List.map_map,Function.comp_def,pullKey_shift]
  rw [mapped,min_shift]

private theorem continuation_shift (offset : Nat) (f g : RankFunction) :
    continuation (shift offset f) (shift offset g) = (continuation f g).map (shiftIndex offset) := by
  unfold continuation
  rw [shift_keys,min_shift]
  cases chosen : (keys g).min? with
  | none => rfl
  | some key => exact firstAbove_shift offset f key

private theorem restrict_shift (offset : Nat) (f : RankFunction) (cut : Option Nat) :
    shift offset (restrict f cut) = restrict (shift offset f) (cut.map (shiftIndex offset)) := by
  cases cut with
  | none => rfl
  | some key =>
    simp only [restrict,Option.map_some,Option.elim_some,shift,List.map_map,Function.comp_def,shiftClause,shiftIndex_max]
    rfl

private theorem pull_shift (offset : Nat) (f g : RankFunction) :
    shift offset (pull f g) = pull (shift offset f) (shift offset g) := by
  induction g with
  | nil => rfl
  | cons c rest ih =>
    have starts : firstAbove (shift offset f) (shiftClause offset c).key =
        (firstAbove f c.key).map (shiftIndex offset) := firstAbove_shift offset f c.key
    simp only [shift] at starts
    simp only [shift,pull,List.filterMap_cons,List.map_cons] at ih ⊢
    rw [starts]
    simp only [Option.map] at ih
    cases selected : firstAbove f c.key <;>
      simp only [Option.map,ih,List.map_cons,shiftClause]

/-- Relocating a transfer commutes with scalar composition, including
    histories whose last dead row lies before the relocated segment. -/
theorem shift_compose (offset : Nat) (f g : RankFunction) :
    shift offset (compose f g) = compose (shift offset f) (shift offset g) := by
  unfold compose
  rw [shift_normalize,shift_append,restrict_shift,pull_shift,continuation_shift]

end CVLab.CausalColumnSeam.QuietProbe.RankFunction
