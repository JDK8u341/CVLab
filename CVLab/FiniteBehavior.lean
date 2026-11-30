import CVLab.BoundaryBehavior
import CVLab.FiniteBoard
import CVLab.InteractionExamples

namespace CVLab.BoundaryMachine

variable {n inputs classes : Nat} {Output : Type}

structure Tables (n inputs outputs : Nat) where
  emissions : Array (Fin outputs)
  transitions : Array (Array (Fin n))

def Tables.machine {outputs : Nat} [NeZero outputs] (table : Tables n inputs outputs) :
    BoundaryMachine (Fin n) (Fin inputs) (Fin outputs) where
  emit s := table.emissions[s.val]!
  advance command s := table.transitions[command.val]!.getD s.val s

theorem Tables.machine_eq {outputs : Nat} [NeZero outputs] (table : Tables n inputs outputs)
    (physical : BoundaryMachine (Fin n) (Fin inputs) (Fin outputs))
    (emits : ∀ s, table.machine.emit s = physical.emit s)
    (advances : ∀ command s, table.machine.advance command s = physical.advance command s) :
    table.machine = physical := by
  cases physical
  exact BoundaryMachine.mk.injEq .. |>.mpr ⟨funext fun u => funext (advances u), funext emits⟩

def tableCode {classes : Nat} [NeZero classes] (table : Array (Fin classes)) (s : Fin n) : Fin classes :=
  table[s.val]!

def refinementKey (machine : BoundaryMachine (Fin n) (Fin inputs) Output) (label : Fin n → Fin classes)
    (state : Fin n) : Output × List (Fin classes) :=
  (machine.emit state, (List.finRange inputs).map fun command => label (machine.advance command state))

theorem refine_exact (machine : BoundaryMachine (Fin n) (Fin inputs) Output)
    (depth : Nat) {label : Fin n → Fin classes} {next : Fin n → Fin k}
    (prior : ∀ a b, label a = label b ↔ machine.SameUpTo depth a b)
    (split : ∀ a b, next a = next b ↔ machine.refinementKey label a = machine.refinementKey label b)
    (a b : Fin n) : next a = next b ↔ machine.SameUpTo (depth + 1) a b := by
  rw [split, SameUpTo]
  simp only [refinementKey, Prod.mk.injEq, List.map_inj_left, mem_finRange, true_implies, prior]

/-- A split certificate checks each state's key and distinct keys for the class representatives. -/
theorem classes_of_keys {Key : Type} (key : Fin n → Key) (code : Fin n → Fin classes)
    (choose : Fin classes → Fin n)
    (representativeKey : ∀ s, key (choose (code s)) = key s)
    (distinct : ((List.finRange classes).map (key ∘ choose)).Nodup)
    (a b : Fin n) : code a = code b ↔ key a = key b := by
  constructor
  · intro same
    rw [← representativeKey a, ← representativeKey b, same]
  · intro same
    have equal := (representativeKey a).trans (same.trans (representativeKey b).symm)
    have ordered (i j : Fin classes) (lt : i.val < j.val) : key (choose i) ≠ key (choose j) := by
      have separate := List.pairwise_iff_getElem.mp distinct
      have lt' : j.val < ((List.finRange classes).map (key ∘ choose)).length := by simp [j.isLt]
      simpa only [List.getElem_map, List.getElem_finRange, Fin.eta, Function.comp_apply] using
        separate i.val j.val (Nat.lt_trans lt lt') lt' lt
    apply Fin.ext
    rcases Nat.lt_trichotomy (code a).val (code b).val with lt | eq | gt
    · exact False.elim (ordered _ _ lt equal)
    · exact eq
    · exact False.elim (ordered _ _ gt equal.symm)

structure FiniteBehavior (machine : BoundaryMachine (Fin n) (Fin inputs) Output) (classes : Nat) where
  code : Fin n → Fin classes
  choose : Fin classes → Fin n
  covers : ∀ i, code (choose i) = i
  exactClass : ∀ a b, code a = code b ↔ machine.Equivalent a b

def finiteBehaviorOfStable (machine : BoundaryMachine (Fin n) (Fin inputs) Output)
    (code : Fin n → Fin classes) (choose : Fin classes → Fin n) (covers : ∀ i, code (choose i) = i)
    (depth : Nat) (throughDepth : ∀ a b, code a = code b ↔ machine.SameUpTo depth a b)
    (closed : ∀ s command, code (machine.advance command (choose (code s))) = code (machine.advance command s)) :
    machine.FiniteBehavior classes where
  code := code
  choose := choose
  covers := covers
  exactClass a b := by
    rw [throughDepth]
    apply machine.sameUpTo_stabilizes depth
    intro x y same
    have emits := (machine.sameUpTo_iff_words depth x y).mp same [] (by simp)
    have sameCode := (throughDepth x y).mpr same
    refine ⟨emits, fun command => (throughDepth _ _).mp ?_⟩
    rw [← closed x command, ← closed y command, sameCode]

def FiniteBehavior.machine {source : BoundaryMachine (Fin n) (Fin inputs) Output}
    (quotient : source.FiniteBehavior classes) : BoundaryMachine (Fin classes) (Fin inputs) Output where
  emit label := source.emit (quotient.choose label)
  advance command label := quotient.code (source.advance command (quotient.choose label))

def FiniteBehavior.encoding {source : BoundaryMachine (Fin n) (Fin inputs) Output}
    (quotient : source.FiniteBehavior classes) : source.Encoding quotient.machine where
  encode := quotient.code
  emit_preserved s := ((quotient.exactClass (quotient.choose (quotient.code s)) s).mp
    (quotient.covers (quotient.code s))).now
  advance_preserved command s := (quotient.exactClass _ _).mpr
    (((quotient.exactClass (quotient.choose (quotient.code s)) s).mp (quotient.covers (quotient.code s))).after command)

/-- Exact deterministic encodings need at least one state for each verified behavior class. -/
theorem FiniteBehavior.lower_bound {source : BoundaryMachine (Fin n) (Fin inputs) Output}
    (quotient : source.FiniteBehavior classes) {target : BoundaryMachine (Fin m) (Fin inputs) Output}
    (encoding : source.Encoding target) : classes ≤ m := by
  let f := encoding.encode ∘ quotient.choose
  have injective : ∀ a b, f a = f b → a = b := by
    intro a b same
    have matchCode := (quotient.exactClass _ _).mpr (encoding.equal_implies same)
    exact (quotient.covers a).symm.trans (matchCode.trans (quotient.covers b))
  have distinct : ((List.finRange classes).map f).Nodup := by
    apply List.pairwise_map.mpr
    exact (finRange_distinct classes).imp (fun different same => different (injective _ _ same))
  have bound := nodup_length_of_subset _ (List.finRange m) distinct (fun i _ => mem_finRange i)
  simpa only [List.length_map, List.length_finRange] using bound

end CVLab.BoundaryMachine
