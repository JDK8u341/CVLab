import CVLab.ExteriorCutSparse

namespace CVLab.CausalColumnSeam.ExteriorCut

open QuietProbe (coverage coverage_iff)

def Bank.lastGap (bank : Bank depth (groups+1) span) (into : Fin (groups+1)) : Nat :=
  (bank.time (Fin.last (groups+1))).val-(bank.time into.castSucc).val

/-- The early group already certifies every row of each enlarged
    backward interval. The last group can then use that early cut. -/
structure Bank.LastTransfer (bank : Bank depth (groups+1) span) (into : Fin (groups+1)) where
  ordered : (bank.time into.castSucc).val ≤ (bank.time (Fin.last (groups+1))).val
  leftFits : ∀ q ∈ bank.requests (Fin.last (groups+1)), q.delay+bank.lastGap into ≤ q.center
  rightFits : ∀ q ∈ bank.requests (Fin.last (groups+1)), q.center+(q.delay+bank.lastGap into) < span
  covered : ∀ q ∈ bank.requests (Fin.last (groups+1)), ∀ i,
    q.center-(q.delay+bank.lastGap into) ≤ i → i ≤ q.center+(q.delay+bank.lastGap into) →
      coverage (bank.requests into.castSucc) i = true

variable {bank : Bank depth (groups+1) span} {into : Fin (groups+1)}

def Bank.LastTransfer.promoted (choice : bank.LastTransfer into)
    (q : QuietProbe.Observation span) (member : q ∈ bank.requests (Fin.last (groups+1))) : QuietProbe.Observation span :=
  earlierObservation q (bank.lastGap into) (choice.leftFits q member) (choice.rightFits q member)

def Bank.LastTransfer.extra (choice : bank.LastTransfer into) : List (QuietProbe.Observation span) :=
  (bank.requests (Fin.last (groups+1))).attach.map (fun q => choice.promoted q.val q.property)

def Bank.LastTransfer.absorb (choice : bank.LastTransfer into) : Bank depth groups span :=
  ⟨fun stage => bank.time stage.castSucc,
    fun stage => bank.requests stage.castSucc ++ if stage = into then choice.extra else []⟩

private theorem promoted_exact (choice : bank.LastTransfer into) (high : Bool) (origin : Int)
    (line : Int → Bool) (rows : Int → Row width)
    (early : ∀ q ∈ bank.requests into.castSucc, physical q high (bank.time into.castSucc).val origin line rows)
    (q : QuietProbe.Observation span) (member : q ∈ bank.requests (Fin.last (groups+1))) :
    physical (choice.promoted q member) high (bank.time into.castSucc).val origin line rows ↔
      physical q high (bank.time (Fin.last (groups+1))).val origin line rows := by
  have earlier : ∀ j, (choice.promoted q member).inCone origin j →
      clearAt high (bank.time into.castSucc).val line rows j = true := by
    apply ((choice.promoted q member).quantify_cone origin
      (fun j => clearAt high (bank.time into.castSucc).val line rows j = true)).mpr
    intro i lo hi
    have covers := choice.covered q member i lo hi
    obtain ⟨old,mem,beginning,ending⟩ := (coverage_iff _ _).mp covers
    exact (early old mem).1 _ ((old.inCone_index origin i).mpr ⟨beginning,ending⟩)
  have agreement := physical_earlier_iff q high (bank.time into.castSucc).val (bank.lastGap into) origin line rows
    (choice.leftFits q member) (choice.rightFits q member) earlier
  have aligned : (bank.time into.castSucc).val+bank.lastGap into = (bank.time (Fin.last (groups+1))).val := by
    have sorted := choice.ordered
    unfold Bank.lastGap
    omega
  rw [aligned] at agreement
  exact agreement

theorem Bank.LastTransfer.holds_iff (choice : bank.LastTransfer into) (high : Bool) (origin : Int)
    (line : Int → Bool) (rows : Int → Row width) :
    choice.absorb.Holds high origin line rows ↔ bank.Holds high origin line rows := by
  constructor
  · intro reduced
    have kept (s : Fin (groups+1)) (q : QuietProbe.Observation span) (mem : q ∈ bank.requests s.castSucc) :=
      reduced s q (List.mem_append_left _ mem)
    intro stage
    cases stage using Fin.lastCases with
    | last =>
      intro q mem
      have transferred : choice.promoted q mem ∈ choice.extra :=
        List.mem_map.mpr ⟨⟨q,mem⟩,List.mem_attach _ _,rfl⟩
      have checked : physical (choice.promoted q mem) high (bank.time into.castSucc).val origin line rows := by
        apply reduced into
        change choice.promoted q mem ∈ bank.requests into.castSucc ++ (if into = into then choice.extra else [])
        exact List.mem_append_right _ (by simpa only [if_pos rfl] using transferred)
      exact (promoted_exact choice high origin line rows (kept into) q mem).mp checked
    | cast stage => exact kept stage
  · intro complete stage q mem
    change q ∈ bank.requests stage.castSucc ++ (if stage = into then choice.extra else []) at mem
    rcases List.mem_append.mp mem with old|added
    · exact complete stage.castSucc q old
    · by_cases moved : stage = into
      · subst stage
        have inExtra : q ∈ choice.extra := by simpa only [if_pos rfl] using added
        obtain ⟨item,_,rfl⟩ := List.mem_map.mp inExtra
        exact (promoted_exact choice high origin line rows (complete into.castSucc) item.val item.property).mpr
          (complete (Fin.last (groups+1)) item.val item.property)
      · simp only [if_neg moved,List.not_mem_nil] at added

theorem Bank.LastTransfer.acceptsSparse_eq (choice : bank.LastTransfer into) (high : Bool)
    (origin : Int) (line : Int → Bool) (width : Nat) :
    choice.absorb.acceptsSparse high origin line width = bank.acceptsSparse high origin line width := by
  apply Bool.eq_iff_iff.mpr
  rw [Bank.acceptsSparse_exact,Bank.acceptsSparse_exact]
  exact exists_congr (choice.holds_iff high origin line)

def Bank.rebound (bank : Bank depth tracked span) (newDepth : Nat) (fits : ∀ stage, (bank.time stage).val ≤ newDepth) :
    Bank newDepth tracked span :=
  ⟨fun stage => ⟨(bank.time stage).val,by have bound := fits stage; omega⟩,bank.requests⟩

theorem Bank.rebound_acceptsSparse (bank : Bank depth tracked span) (newDepth : Nat)
    (fits : ∀ stage, (bank.time stage).val ≤ newDepth) (high : Bool) (origin : Int) (line : Int → Bool) (width : Nat) :
    (bank.rebound newDepth fits).acceptsSparse high origin line width = bank.acceptsSparse high origin line width := by
  apply Bool.eq_iff_iff.mpr
  rw [Bank.acceptsSparse_exact,Bank.acceptsSparse_exact]
  rfl

end CVLab.CausalColumnSeam.ExteriorCut
