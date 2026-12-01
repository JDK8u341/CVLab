import CVLab.QuietSeamRankFunction

namespace CVLab.CausalColumnSeam.ConditionalRanks

open QuietProbe (advanceRank advanceRank_mono advanceRank_zero advanceRank_max)
open QuietProbe.RankFunction (le_foldMax eq_of_positive_le)

structure Gate where
  pulse : Option Bool
  deadline : Nat

private def Gate.monitor (gate : Gate) (i : Nat) : QuietProbe.MonitorRow :=
  ⟨fun _ _ _ => gate.pulse,i+2,gate.deadline⟩

def Gate.advance (gate : Gate) (i rank : Nat) : Nat := advanceRank (gate.monitor i) 0 0 0 rank

@[simp] theorem Gate.advance_zero (gate : Gate) (i : Nat) : gate.advance i 0 = 0 := advanceRank_zero _ _ _ _

theorem Gate.advance_mono (gate : Gate) (i : Nat) {a b : Nat} (order : a ≤ b) :
    gate.advance i a ≤ gate.advance i b := advanceRank_mono _ _ _ _ order

theorem Gate.advance_max (gate : Gate) (i a b : Nat) :
    gate.advance i (max a b) = max (gate.advance i a) (gate.advance i b) := advanceRank_max _ _ _ _ _ _

theorem Gate.advance_bound (gate : Gate) (i rank : Nat) : gate.advance i rank ≤ max rank (i+2) := by
  cases result : gate.pulse with
  | none => simp [Gate.advance,Gate.monitor,advanceRank,result]
  | some pulse =>
    cases pulse <;> simp only [Gate.advance,Gate.monitor,advanceRank,result,Bool.false_eq_true,if_true,if_false] <;>
      split <;> omega

/-- A failed gate uses an out-of-range cutoff. Otherwise the cutoff is the
    minimum admissible incoming rank for the requested output. -/
def Gate.cutoff (gate : Gate) (i cap out : Nat) : Nat :=
  let need := max 1 (max gate.deadline out)
  match gate.pulse with
  | none => cap
  | some live => if !live && decide (need ≤ i+2) then 1 else need

theorem Gate.cutoff_exact (gate : Gate) (i cap out rank : Nat) (below : rank < cap) :
    (0 < gate.advance i rank ∧ out ≤ gate.advance i rank) ↔ gate.cutoff i cap out ≤ rank := by
  cases hit : gate.pulse with
  | none => simp [Gate.advance,Gate.monitor,advanceRank,Gate.cutoff,hit,Nat.not_le.mpr below]
  | some live =>
    let need := max 1 (max gate.deadline out)
    cases live
    · simp only [Gate.advance,Gate.monitor,advanceRank,Gate.cutoff,hit,Bool.false_eq_true,if_false,
        Bool.not_false,Bool.true_and,decide_eq_true_eq]
      change (0 < (if 0 < rank ∧ gate.deadline ≤ max rank (i+2) then max rank (i+2) else 0) ∧
        out ≤ (if 0 < rank ∧ gate.deadline ≤ max rank (i+2) then max rank (i+2) else 0)) ↔
        (if need ≤ i+2 then 1 else need) ≤ rank
      by_cases guard : 0 < rank ∧ gate.deadline ≤ max rank (i+2) <;>
        by_cases floor : need ≤ i+2 <;>
        simp only [guard,floor,true_and,and_true,false_and,and_false,if_true,if_false] <;>
        dsimp only [need] at floor ⊢ <;> omega
    · simp only [Gate.advance,Gate.monitor,advanceRank,Gate.cutoff,hit,if_true,Bool.not_true,
        Bool.false_and,Bool.false_eq_true,if_false]
      by_cases guard : 0 < rank ∧ gate.deadline ≤ rank <;>
        simp only [guard,true_and,and_true,false_and,and_false,if_true,if_false] <;> omega

abbrev Word (base dim : Nat) := Fin dim → Fin base

/-- A direct-access table indexed by a fixed number of finite digits. -/
def Table (A : Type) (base : Nat) : Nat → Type
  | 0 => A
  | dim+1 => Vector (Table A base dim) base

namespace Table

def make {A : Type} {base : Nat} : {dim : Nat} → (Word base dim → A) → Table A base dim
  | 0, f => f Fin.elim0
  | _+1, f => Vector.ofFn (fun head => make (fun tail => f (Fin.cases head tail)))

def get {A : Type} {base : Nat} : {dim : Nat} → Table A base dim → Word base dim → A
  | 0, values, _ => values
  | _+1, values, key => get ((show Vector (Table A base _) base from values).get (key 0)) (fun i => key i.succ)

theorem get_make {A : Type} {base dim : Nat} (f : Word base dim → A) (key : Word base dim) :
    (make f).get key = f key := by
  induction dim with
  | zero =>
    change f Fin.elim0 = f key
    congr 1
    funext i
    exact Fin.elim0 i
  | succ dim earlier =>
    change (((Vector.ofFn fun head : Fin base => make (fun tail => f (Fin.cases head tail)))[(key 0).val]).get
      (fun i => key i.succ)) = _
    rw [Vector.getElem_ofFn,earlier]
    congr 1
    funext i
    exact Fin.cases rfl (fun _ => rfl) i

theorem ext {A : Type} {base dim : Nat} {a b : Table A base dim}
    (same : ∀ key, a.get key = b.get key) : a = b := by
  induction dim with
  | zero => exact same Fin.elim0
  | succ dim earlier =>
    apply Vector.ext
    intro i fits
    apply earlier
    intro tail
    exact same (Fin.cases ⟨i,fits⟩ tail)

end Table

abbrev Thresholds (dim : Nat) := Fin dim → Nat
abbrev State (base cells : Nat) := Word base cells
abbrev Envelope (base cells cap dim : Nat) := Table (Table Nat cap dim) base cells

def lookup (table : Envelope base cells cap dim) (target : State base cells) (out : Thresholds dim) : Nat :=
  if fits : ∀ j, out j < cap then (table.get target).get (fun j => ⟨out j,fits j⟩) else 0

theorem lookup_make {f : State base cells → Word cap dim → Nat} (target : State base cells) (out : Thresholds dim)
    (fits : ∀ j, out j < cap) :
    lookup (Table.make fun p => Table.make (f p)) target out = f target (fun j => ⟨out j,fits j⟩) := by
  simp only [lookup,dif_pos fits,Table.get_make]

abbrev Gates (dim : Nat) := (Fin dim → Gate) × Gate

structure Geometry (base cells : Nat) where
  prior : State base cells → Fin base → State base cells

abbrev Script (base cells dim : Nat) := Nat → State base cells → Fin base → Gates dim

inductive Walk (geometry : Geometry base cells) (script : Script base cells dim) :
    Nat → State base cells → Thresholds dim → Nat → Prop where
  | start (p) : Walk geometry script 0 p (fun _ => 1) 1
  | step {i target tag previous last} :
      Walk geometry script i (geometry.prior target tag) previous last →
      Walk geometry script (i+1) target
        (fun j => ((script i target tag).1 j).advance i (previous j)) ((script i target tag).2.advance i last)

theorem Walk.early_bound {geometry : Geometry base cells} {script : Script base cells dim}
    (seen : Walk geometry script n target ranks last) (j : Fin dim) :
    ranks j ≤ n+1 := by
  induction seen with
  | start => exact Nat.le_refl _
  | @step i target tag ranks last seen earlier =>
    change ((script i target tag).1 j).advance i (ranks j) ≤ i+1+1
    have bound := ((script i target tag).1 j).advance_bound i (ranks j)
    omega

private def needed (gates : Gates dim) (i cap : Nat) (out : Thresholds dim) : Thresholds dim :=
  fun j => (gates.1 j).cutoff i cap (out j)

private def contribution (geometry : Geometry base cells) (old : Envelope base cells cap dim)
    (i : Nat) (target : State base cells) (out : Thresholds dim) (tag : Fin base) (gates : Gates dim) : Nat :=
  gates.2.advance i (lookup old (geometry.prior target tag) (needed gates i cap out))

private def cacheGates (gates : Gates dim) : Gates dim :=
  let early := Vector.ofFn gates.1
  (fun j => early[j.val],gates.2)

private theorem cacheGates_eq (gates : Gates dim) : cacheGates gates = gates := by
  apply Prod.ext
  · funext j
    simp [cacheGates]
  · rfl

def stepAt (geometry : Geometry base cells) (script : Script base cells dim)
    (read : State base cells → Thresholds dim → Nat) (i cap : Nat) (target : State base cells) :
    Thresholds dim → Nat :=
  let gates := Vector.ofFn fun tag : Fin base => cacheGates (script i target tag)
  fun out => ((List.finRange base).map fun tag =>
    let test := gates[tag.val]
    test.2.advance i (read (geometry.prior target tag) (needed test i cap out))).foldr max 0

theorem stepAt_eq (geometry : Geometry base cells) (script : Script base cells dim)
    (read : State base cells → Thresholds dim → Nat) (i cap : Nat) (target : State base cells) (out : Thresholds dim) :
    stepAt geometry script read i cap target out =
      ((List.finRange base).map fun tag =>
        let gates := script i target tag
        gates.2.advance i (read (geometry.prior target tag) (fun j => (gates.1 j).cutoff i cap (out j)))).foldr max 0 := by
  simp only [stepAt,Vector.getElem_ofFn,cacheGates_eq,needed]
  rfl

def next (geometry : Geometry base cells) (script : Script base cells dim)
    (old : Envelope base cells cap dim) (i : Nat) : Envelope base cells cap dim :=
  Table.make fun target =>
    let step := stepAt geometry script (lookup old) i cap target
    Table.make fun out => step (fun j => (out j).val)

theorem lookup_next (geometry : Geometry base cells) (script : Script base cells dim)
    (old : Envelope base cells cap dim) (i : Nat) (target : State base cells) (out : Thresholds dim)
    (fits : ∀ j, out j < cap) :
    lookup (next geometry script old i) target out = stepAt geometry script (lookup old) i cap target out := by
  rw [next,lookup_make _ _ fits]

def scan (geometry : Geometry base cells) (script : Script base cells dim) (cap : Nat) :
    Nat → Envelope base cells cap dim
  | 0 => Table.make fun _ => Table.make fun k => if ∀ j, (k j).val ≤ 1 then 1 else 0
  | i+1 => next geometry script (scan geometry script cap i) i

private theorem next_exact (geometry : Geometry base cells) (script : Script base cells dim)
    (old : Envelope base cells cap dim) (i : Nat) (target : State base cells) (out : Thresholds dim)
    (k : Nat) (fits : ∀ j, out j < cap) (positive : 0 < k) :
    k ≤ lookup (next geometry script old i) target out ↔
      ∃ tag, k ≤ contribution geometry old i target out tag (script i target tag) := by
  rw [lookup_next _ _ _ _ _ _ fits,stepAt_eq,le_foldMax _ _ positive]
  simp only [List.mem_map,mem_finRange,true_and,contribution,needed]
  exact ⟨fun ⟨_,⟨tag,rfl⟩,bound⟩ => ⟨tag,bound⟩,fun ⟨tag,bound⟩ => ⟨_,⟨tag,rfl⟩,bound⟩⟩

/-- An entry is a simultaneous bound on one walk. The last rank is
    maximized conditionally on all of the other requested ranks. -/
theorem scan_exact (geometry : Geometry base cells) (script : Script base cells dim)
    (n cap : Nat) (room : n+1 < cap) (target : State base cells) (out : Thresholds dim) (k : Nat) (positive : 0 < k) :
    k ≤ lookup (scan geometry script cap n) target out ↔
      ∃ ranks last, Walk geometry script n target ranks last ∧
        (∀ j, 0 < ranks j ∧ out j ≤ ranks j) ∧ k ≤ last := by
  induction n generalizing target out k with
  | zero =>
    by_cases fits : ∀ j, out j < cap
    · rw [scan,lookup_make _ _ fits]
      constructor
      · intro allowed
        have small : ∀ j, out j ≤ 1 := by
          by_cases small : ∀ j, out j ≤ 1
          · exact small
          · simp only [if_neg small] at allowed
            omega
        exact ⟨fun _ => 1,1,.start target,fun j => ⟨Nat.zero_lt_succ 0,small j⟩,by simpa only [if_pos small] using allowed⟩
      · rintro ⟨_,_,path,small,good⟩
        cases path
        simpa only [if_pos (fun j => (small j).2)] using good
    · simp only [lookup,dif_neg fits]
      constructor
      · omega
      · rintro ⟨_,_,path,small,_⟩
        cases path
        exact False.elim (fits (fun j => Nat.lt_of_le_of_lt (small j).2 room))
  | succ n earlier =>
    by_cases fits : ∀ j, out j < cap
    · rw [scan,next_exact _ _ _ _ _ _ _ fits positive]
      constructor
      · rintro ⟨tag,good⟩
        let gates := script n target tag
        let wants := needed gates n cap out
        let old := lookup (scan geometry script cap n) (geometry.prior target tag) wants
        change k ≤ gates.2.advance n old at good
        have live : 0 < old := by
          by_cases zero : old = 0
          · rw [zero,Gate.advance_zero] at good
            omega
          · omega
        obtain ⟨ranks,last,path,meets,best⟩ := (earlier (by omega) _ _ _ live).mp (show old ≤ old from Nat.le_refl _)
        refine ⟨_,_,Walk.step (tag := tag) path,?_,Nat.le_trans good (gates.2.advance_mono n best)⟩
        intro j
        have roomBefore : ranks j < cap := Nat.lt_of_le_of_lt (path.early_bound j) (by omega)
        exact ((gates.1 j).cutoff_exact n cap (out j) (ranks j) roomBefore).mpr (meets j).2
      · rintro ⟨_,_,path,meets,good⟩
        cases path with
        | @step _ _ tag ranks last old =>
          let gates := script n target tag
          let wants := needed gates n cap out
          have incoming : 0 < last := by
            by_cases zero : last = 0
            · change k ≤ gates.2.advance n last at good
              rw [zero,Gate.advance_zero] at good
              omega
            · omega
          have bounds (j : Fin dim) : ranks j < cap := Nat.lt_of_le_of_lt (old.early_bound j) (by omega)
          have limits (j : Fin dim) : 0 < ranks j ∧ wants j ≤ ranks j := by
            have earlyK := ((gates.1 j).cutoff_exact n cap (out j) (ranks j) (bounds j)).mp (meets j)
            refine ⟨?_,earlyK⟩
            by_cases zero : ranks j = 0
            · have forbidden := (meets j).1
              change 0 < (gates.1 j).advance n (ranks j) at forbidden
              rw [zero,Gate.advance_zero] at forbidden
              omega
            · omega
          have best := (earlier (by omega) _ wants last incoming).mpr ⟨ranks,last,old,limits,Nat.le_refl _⟩
          exact ⟨tag,Nat.le_trans good (gates.2.advance_mono n best)⟩
    · simp only [lookup,dif_neg fits]
      constructor
      · omega
      · rintro ⟨ranks,last,path,meets,_⟩
        exact False.elim (fits (fun j => Nat.lt_of_le_of_lt (Nat.le_trans (meets j).2 (path.early_bound j)) room))

def merge (a b : Envelope base cells cap dim) : Envelope base cells cap dim :=
  Table.make fun p => Table.make fun k => max (lookup a p (fun j => (k j).val)) (lookup b p (fun j => (k j).val))

theorem lookup_merge (a b : Envelope base cells cap dim) (p : State base cells) (key : Thresholds dim) :
    lookup (merge a b) p key = max (lookup a p key) (lookup b p key) := by
  by_cases fits : ∀ j, key j < cap
  · rw [merge,lookup_make _ _ fits]
  · simp only [lookup,dif_neg fits,Nat.max_self]

private theorem envelope_ext {a b : Envelope base cells cap dim}
    (same : ∀ p key, lookup a p key = lookup b p key) : a = b := by
  apply Table.ext
  intro p
  apply Table.ext
  intro key
  have fits : ∀ j, (key j).val < cap := fun j => (key j).isLt
  exact (by simpa only [lookup,dif_pos fits] using same p (fun j => (key j).val))

theorem next_merge (geometry : Geometry base cells) (script : Script base cells dim)
    (a b : Envelope base cells cap dim) (i : Nat) :
    next geometry script (merge a b) i = merge (next geometry script a i) (next geometry script b i) := by
  apply envelope_ext
  intro p key
  rw [lookup_merge]
  by_cases fits : ∀ j, key j < cap
  · apply eq_of_positive_le
    intro k positive
    have leMax (x y : Nat) : k ≤ max x y ↔ k ≤ x ∨ k ≤ y := by omega
    rw [leMax]
    simp only [next_exact _ _ _ _ _ _ _ fits positive,contribution,lookup_merge,Gate.advance_max,leMax,exists_or]
  · simp only [lookup,dif_neg fits,Nat.max_self]

def execute (geometry : Geometry base cells) (script : Script base cells dim)
    (initial : Envelope base cells cap dim) (rows : List Nat) : Envelope base cells cap dim :=
  rows.foldl (next geometry script) initial

theorem execute_append (geometry : Geometry base cells) (script : Script base cells dim)
    (initial : Envelope base cells cap dim) (first last : List Nat) :
    execute geometry script initial (first++last) =
      execute geometry script (execute geometry script initial first) last := List.foldl_append

theorem execute_merge (geometry : Geometry base cells) (script : Script base cells dim)
    (a b : Envelope base cells cap dim) (rows : List Nat) :
    execute geometry script (merge a b) rows = merge (execute geometry script a rows) (execute geometry script b rows) := by
  induction rows generalizing a b with
  | nil => rfl
  | cons i rest previous =>
    simp only [execute,List.foldl_cons,next_merge] at previous ⊢
    exact previous _ _

theorem scan_execute (geometry : Geometry base cells) (script : Script base cells dim) (cap n : Nat) :
    scan geometry script cap n = execute geometry script (scan geometry script cap 0) (List.range n) := by
  induction n with
  | zero => rfl
  | succ n previous =>
    rw [List.range_succ,execute_append,← previous]
    rfl

end CVLab.CausalColumnSeam.ConditionalRanks
