import CVLab.DelayedBlockLifeHistoryUpdate

namespace CVLab.DelayedBlocks.Dense.Named.LifeHistory.Incremental

open NamedDownwardFactors
open NamedLiteralClosure (digit)
open LifeIndependent (Edges)

variable {n : Nat} {g : Edges n}

private def rebase (s : Store g) (base : Word n g.size) : Store g := {s with base}

private theorem fold_rebase (ps : List (Pin g)) (s : Store g) (base : Word n g.size) :
    ps.foldl Store.put (rebase s base) = rebase (ps.foldl Store.put s) base := by
  induction ps generalizing s with
  | nil => rfl
  | cons p ps ih => exact ih (s.put p)

private theorem fold_read_congr (ps : List (Pin g)) (s t : Store g) (h : s.read = t.read) :
    (ps.foldl Store.put s).read = (ps.foldl Store.put t).read := by
  induction ps generalizing s t with
  | nil => exact h
  | cons p ps ih =>
    apply ih
    funext i
    rw [read_put,read_put,h]

private def rooted (idx : Incidence g) (a : Pin g) : Store g := patch idx ⟨fun _ => 0,∅⟩ a

/-- One immutable map can serve many possible previous histories. -/
structure CompiledPin (idx : Incidence g) (a : Pin g) where
  pins : Std.TreeMap Nat Bool
  certified : pins = (rooted idx a).pins

def compilePin (idx : Incidence g) (a : Pin g) : CompiledPin idx a := ⟨(rooted idx a).pins,rfl⟩

def layer {idx : Incidence g} {a : Pin g} (compiled : CompiledPin idx a) (s : Store g) : Store g :=
  ⟨s.read,compiled.pins⟩

theorem layer_read {idx : Incidence g} {a : Pin g} (compiled : CompiledPin idx a) (s : Store g) :
    (layer compiled s).read = (patch idx s a).read := by
  unfold layer
  rw [compiled.certified]
  change (rebase ((writes idx a).foldl Store.put ⟨fun _ => 0,∅⟩) s.read).read = _
  rw [← fold_rebase]
  apply fold_read_congr
  funext i
  simp [rebase,Store.read]

/-- A newly forced precompiled literal adds one layer. Repeated or rejected
    requests only inspect the current requested digit. -/
def pushCompiled {idx : Incidence g} {a : Pin g} (p : CompiledPin idx a) : State g → State g
  | none => none
  | some c =>
    let old := c.data.read a.1
    if h : allows old a.2 then
      if old = digit a.2 then some c
      else some ⟨layer p c.data,by rw [layer_read]; exact (patch_correct idx c.data a c.normal h).1⟩
    else none

theorem pushCompiled_eq {idx : Incidence g} {a : Pin g} (p : CompiledPin idx a) (state : State g) :
    decode (pushCompiled p state) = decode (step idx state a) := by
  cases state with
  | none => rfl
  | some c =>
    by_cases ok : allows (c.data.read a.1) a.2 = true
    · by_cases done : c.data.read a.1 = digit a.2
      · simp only [pushCompiled,step,dif_pos ok,if_pos done]
      · simp only [pushCompiled,step,dif_pos ok,if_neg done,decode,Option.map]
        exact congrArg some (Subtype.ext (layer_read ..))
    · simp only [pushCompiled,step,dif_neg ok]

/-- Compile the positive pins of vertices above the degree cutoff, once. -/
structure LayerPlan (idx : Incidence g) where
  maps : Vector (Option (Std.TreeMap Nat Bool)) n
  valid : ∀ v t, maps.get v = some t → t = (rooted idx (.inl v,true)).pins

def planLayers (idx : Incidence g) (cutoff : Nat) : LayerPlan idx :=
  let row v := if cutoff < (idx.rows.get v).length then some (compilePin idx (.inl v,true)).pins else none
  ⟨Vector.ofFn row,fun v t h => by
    rw [show (Vector.ofFn row).get v = row v from Vector.getElem_ofFn v.isLt] at h
    unfold row at h
    split at h
    · exact (Option.some.inj h).symm
    · cases h⟩

theorem planned_iff (idx : Incidence g) (cutoff : Nat) (v : Fin n) :
    ((planLayers idx cutoff).maps.get v).isSome = true ↔ cutoff < (idx.rows.get v).length := by
  unfold planLayers
  rw [show (Vector.ofFn _).get v = _ from Vector.getElem_ofFn v.isLt]
  split <;> simp_all

def LayerPlan.find? {idx : Incidence g} (plan : LayerPlan idx) (a : Pin g) : Option (CompiledPin idx a) :=
  match a with
  | (.inl v,true) =>
    match h : plan.maps.get v with
    | some t => some ⟨t,plan.valid v t h⟩
    | none => none
  | _ => none

def LayerPlan.push {idx : Incidence g} (plan : LayerPlan idx) (state : State g) (a : Pin g) : State g :=
  match plan.find? a with
  | some p => pushCompiled p state
  | none => step idx state a

theorem LayerPlan.push_eq {idx : Incidence g} (plan : LayerPlan idx) (state : State g) (a : Pin g) :
    decode (plan.push state a) = decode (step idx state a) := by
  unfold LayerPlan.push
  cases plan.find? a with
  | none => rfl
  | some p => exact pushCompiled_eq p state

theorem LayerPlan.exactPush {idx : Incidence g} (plan : LayerPlan idx) : ExactPush plan.push := by
  intro state req w
  rw [plan.push_eq,step_exact]

theorem layered_summary (r : Prepared g) (plan : LayerPlan r.index)
    (atlas : Atlas false) (state : State g) (xs ys : List Observation) (past : decode state = summary g atlas xs) :
    decode (replayUsing plan.push r atlas state ys) = summary g atlas (xs ++ ys) := by
  apply residual_ext_programs
  intro p
  rw [replayUsing_exact _ plan.exactPush,past,summary_exact,summary_exact]
  simp [Program.Matches,List.mem_append,or_imp,forall_and]

/-- Record exactly the branch of pushCompiled which links a new map. -/
def installed {idx : Incidence g} (plan : LayerPlan idx) (state : State g) (a : Pin g) : Option (Fin n) :=
  match state,a with
  | some c,(.inl v,true) => if (plan.maps.get v).isSome && c.data.read (.inl v) == 0 then some v else none
  | _,_ => none

theorem free_iff_layer_branch (old : Fin 3) :
    old = 0 ↔ allows old true = true ∧ old ≠ digit true := by decide +revert

private theorem installed_spec {idx : Incidence g} {plan : LayerPlan idx} {state : State g} {a : Pin g}
    {v : Fin n} (hit : installed plan state a = some v) :
    a = (.inl v,true) ∧ (plan.maps.get v).isSome = true ∧ response (decode state) (.inl v) false = true := by
  cases state with
  | none => cases hit
  | some c =>
    rcases a with ⟨i|j,b⟩ <;> cases b <;> try cases hit
    change (if _ then some i else none) = some v at hit
    split at hit
    · rename_i guard
      obtain rfl := Option.some.inj hit
      obtain ⟨planned,free⟩ := Bool.and_eq_true_iff.mp guard
      refine ⟨rfl,planned,?_⟩
      change allows (c.data.read (.inl i)) false = true
      rw [beq_iff_eq.mp free]; rfl
    · cases hit

/-- A proof trace of allocations. The executable decoder does not store it. -/
def installations {idx : Incidence g} (plan : LayerPlan idx) (state : State g) : List (Pin g) → List (Fin n)
  | [] => []
  | a::as =>
    (installed plan state a).toList ++ installations plan (plan.push state a) as

private theorem installable_before {idx : Incidence g} (plan : LayerPlan idx) (state : State g)
    (as : List (Pin g)) {v : Fin n} (hit : v ∈ installations plan state as) :
    (plan.maps.get v).isSome = true ∧ response (decode state) (.inl v) false = true := by
  induction as generalizing state with
  | nil => cases hit
  | cons a as ih =>
    rcases List.mem_append.mp hit with now|later
    · exact (installed_spec (Option.mem_toList.mp now)).2
    · obtain ⟨yes,future⟩ := ih (plan.push state a) later
      obtain ⟨w,ok,bit⟩ := (response_exact ..).mp future
      exact ⟨yes,(response_exact ..).mpr ⟨w,(plan.exactPush state a w |>.mp ok).1,bit⟩⟩

theorem installations_nodup {idx : Incidence g} (plan : LayerPlan idx) (state : State g) (as : List (Pin g)) :
    (installations plan state as).Nodup := by
  induction as generalizing state with
  | nil => exact .nil
  | cons a as ih =>
    unfold installations
    cases seen : installed plan state a with
    | none => exact ih _
    | some v =>
      apply List.nodup_cons.mpr
      refine ⟨?_,ih _⟩
      intro later
      obtain ⟨w,ok,off⟩ := (response_exact ..).mp (installable_before plan _ _ later).2
      have on_ := (plan.exactPush state a w |>.mp ok).2
      rw [(installed_spec seen).1] at on_
      change w (.inl v) = true at on_
      simp [on_] at off

/-- Depth depends on the graph and cutoff, independently of history length. -/
theorem installation_budget (idx : Incidence g) (cutoff : Nat) (state : State g) (as : List (Pin g)) :
    (installations (planLayers idx cutoff) state as).length * (cutoff+1) ≤ 2*g.size := by
  apply degree_budget idx _ _ (installations_nodup ..)
  intro v mem
  exact (planned_iff ..).mp (installable_before _ _ _ mem).1

end CVLab.DelayedBlocks.Dense.Named.LifeHistory.Incremental
