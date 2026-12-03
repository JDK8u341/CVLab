import CVLab.HighLifeLeastEvidence
import Std.Data.TreeSet

namespace CVLab.HighLifeRowBlocks.Clause.Summary

variable {q k : Nat} {s : Summary q} {root : Fin k → Fin q}

/-- Precompute the roots that can contribute to each projected bit. -/
structure EvidenceIndex (s : Summary q) (root : Fin k → Fin q) where
  supporters : Vector (List (Fin k)) q
  mem_supporters : ∀ r p, r ∈ supporters.get p ↔
    s.negative.get (root r) = false ∧ s.reaches (root r) p = true
  consistent : Bool
  check : consistent = s.consistent

def EvidenceIndex.build (s : Summary q) (root : Fin k → Fin q) : EvidenceIndex s root where
  supporters := Vector.ofFn fun p => (List.finRange k).filter
    (fun r => !s.negative.get (root r) && s.reaches (root r) p)
  mem_supporters := by
    intro r p
    change r ∈ (Vector.ofFn fun j : Fin q => (List.finRange k).filter
      (fun i => !s.negative.get (root i) && s.reaches (root i) j))[p.val] ↔ _
    simp [mem_finRange]
  consistent := s.consistent
  check := rfl

/-- The tree stores only roots disabled by evidence. Old versions can be reused. -/
structure EvidenceCache (index : EvidenceIndex s root) where
  blocked : Std.TreeSet (Fin k)
  required : List (Fin q)
  clear : Bool

namespace EvidenceCache

variable {index : EvidenceIndex s root}

def empty (index : EvidenceIndex s root) : EvidenceCache index := ⟨∅,[],index.consistent⟩

def withOn (cache : EvidenceCache index) (key : Fin q) : EvidenceCache index :=
  {cache with required := key :: cache.required}

def withOff (cache : EvidenceCache index) (key : Fin q) : EvidenceCache index :=
  ⟨cache.blocked.insertMany (index.supporters.get key),cache.required,cache.clear && !s.positive.get key⟩

@[simp] theorem required_on (cache : EvidenceCache index) (key : Fin q) :
    (cache.withOn key).required = key :: cache.required := rfl

@[simp] theorem required_off (cache : EvidenceCache index) (key : Fin q) :
    (cache.withOff key).required = cache.required := rfl

def observe (cache : EvidenceCache index) (key : Fin q) (value : Bool) : EvidenceCache index :=
  if value then cache.withOn key else cache.withOff key

def replay (cache : EvidenceCache index) (observations : List (Fin q × Bool)) : EvidenceCache index :=
  observations.foldl (fun snapshot (key,value) => snapshot.observe key value) cache

def Matches (cache : EvidenceCache index) (off : List (Fin q)) : Prop :=
  (∀ r, r ∈ cache.blocked ↔ ∃ p ∈ off, r ∈ index.supporters.get p) ∧
    cache.clear = (s.consistent && off.all (fun key => !s.positive.get key))

theorem empty_matches (index : EvidenceIndex s root) : (empty index).Matches [] := by
  simp [Matches,empty,index.check]

theorem Matches.withOn {cache : EvidenceCache index} {off : List (Fin q)}
    (fits : cache.Matches off) (key : Fin q) : (cache.withOn key).Matches off := fits

theorem Matches.withOff {cache : EvidenceCache index} {off : List (Fin q)}
    (fits : cache.Matches off) (key : Fin q) : (cache.withOff key).Matches (key :: off) := by
  refine ⟨fun r => ?_,?_⟩
  · simp [EvidenceCache.withOff,Std.TreeSet.mem_insertMany_list,List.contains_iff_mem,fits.1 r,
      or_comm,or_left_comm]
  · simp [EvidenceCache.withOff,fits.2,Bool.and_assoc,Bool.and_comm,Bool.and_left_comm]

private def observed (value : Bool) (observations : List (Fin q × Bool)) : List (Fin q) :=
  observations.filterMap (fun (key,sign) => if sign == value then some key else none)

theorem replay_exact (cache : EvidenceCache index) (off : List (Fin q)) (fits : cache.Matches off)
    (observations : List (Fin q × Bool)) :
    (cache.replay observations).Matches ((observed false observations).reverse ++ off) ∧
      (cache.replay observations).required = (observed true observations).reverse ++ cache.required := by
  induction observations generalizing off cache with
  | nil => exact ⟨fits,rfl⟩
  | cons pair tail ih =>
    obtain ⟨key,value⟩ := pair
    cases value
    · simpa [replay,observe,observed,List.reverse_cons,List.append_assoc] using
        ih (cache.withOff key) (key :: off) (fits.withOff key)
    · simpa [replay,observe,observed,List.reverse_cons,List.append_assoc] using
        ih (cache.withOn key) off (fits.withOn key)

def load (index : EvidenceIndex s root) (on off : List (Fin q)) : EvidenceCache index :=
  off.foldr (fun key cache => cache.withOff key) {empty index with required := on}

theorem load_matches (index : EvidenceIndex s root) (on off : List (Fin q)) :
    (load index on off).Matches off := by
  induction off with
  | nil => exact empty_matches index
  | cons key _ ih => exact ih.withOff key

@[simp] theorem load_required (index : EvidenceIndex s root) (on off : List (Fin q)) :
    (load index on off).required = on := by
  induction off <;> simp_all [load,EvidenceCache.withOff]

def maximalBit (cache : EvidenceCache index) (key : Fin q) : Bool :=
  s.positive.get key || (index.supporters.get key).any (fun r => !cache.blocked.contains r)

theorem maximalBit_exact {cache : EvidenceCache index} {off : List (Fin q)}
    (fits : cache.Matches off) (key : Fin q) : cache.maximalBit key = s.maxLeast root off key := by
  rw [s.maxLeast_eq root off]
  apply Bool.eq_iff_iff.mpr
  have blocked (r : Fin k) : cache.blocked.contains r = false ↔
      ∀ p ∈ off, r ∉ index.supporters.get p := by
    have contains : cache.blocked.contains r = true ↔ r ∈ cache.blocked := Iff.rfl
    simp [Bool.eq_false_iff,contains,fits.1 r]
  simp only [maximalBit,Summary.choose,Function.comp_apply,Bool.or_eq_true,List.any_eq_true,
    mem_finRange,true_and,Bool.and_eq_true,Summary.available,Bool.not_eq_true',List.any_eq_false]
  apply or_congr_right
  constructor
  · rintro ⟨r,witness,active⟩
    obtain ⟨viable,path⟩ := (index.mem_supporters r key).mp witness
    refine ⟨r,⟨viable,fun p used => ?_⟩,path⟩
    intro reach
    exact (blocked r).mp active p used
      ((index.mem_supporters r p).mpr ⟨viable,reach⟩)
  · rintro ⟨r,⟨viable,avoids⟩,path⟩
    exact ⟨r,(index.mem_supporters r key).mpr ⟨viable,path⟩,(blocked r).mpr
      (fun p used witness => avoids p used ((index.mem_supporters r p).mp witness).2)⟩

def feasible (cache : EvidenceCache index) : Bool :=
  cache.clear && cache.required.all cache.maximalBit

theorem feasible_eq {cache : EvidenceCache index} {off : List (Fin q)} (fits : cache.Matches off) :
    cache.feasible = s.feasible root cache.required off := by
  unfold EvidenceCache.feasible Summary.feasible
  rw [fits.2,funext (maximalBit_exact fits)]

theorem feasible_exact {cache : EvidenceCache index} {off : List (Fin q)} (fits : cache.Matches off)
    (closed : s.Closed) :
    cache.feasible = true ↔ ∃ input, s.Explains root cache.required off input :=
  (congrArg (· = true) (cache.feasible_eq fits)).to_iff.trans (closed.feasible_exact root cache.required off)

def possibleCell (cache : EvidenceCache index) : CellRecipe (Fin q) → Bool → Bool
  | .literal fixed, value => (fixed == value) && cache.feasible
  | .bit key flip, value => (cache.observe key (value != flip)).feasible
  | .implication src dst, true => (cache.withOff src).feasible || (cache.withOn dst).feasible
  | .implication src dst, false => ((cache.withOn src).withOff dst).feasible

theorem possibleCell_eq {cache : EvidenceCache index} {off : List (Fin q)}
    (fits : cache.Matches off) (recipe : CellRecipe (Fin q)) (value : Bool) :
    cache.possibleCell recipe value = s.possibleCell root cache.required off recipe value := by
  cases recipe with
  | literal fixed => simp [EvidenceCache.possibleCell,Summary.possibleCell,feasible_eq fits]
  | bit key flip =>
    by_cases hit : (value != flip) = true <;>
      simp [EvidenceCache.possibleCell,Summary.possibleCell,observe,hit,
        feasible_eq (fits.withOn key),feasible_eq (fits.withOff key)]
  | implication src dst =>
    cases value <;> simp [EvidenceCache.possibleCell,Summary.possibleCell,feasible_eq (fits.withOff src),
      feasible_eq (fits.withOn dst),feasible_eq ((fits.withOn src).withOff dst)]

end EvidenceCache

end CVLab.HighLifeRowBlocks.Clause.Summary
