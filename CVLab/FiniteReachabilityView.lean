import CVLab.FiniteReachabilityAppend

namespace CVLab.FiniteReachability

variable {n : Nat}

/-- A checkpoint or one vertex added to a previous version, with its closed incoming and outgoing links. -/
inductive View : Nat → Type where
  | dense {n : Nat} (paths : Matrix n) : View n
  | node {n : Nat} (old : View n) (into out : Vector Bool n) : View (n+1)

private def changed (into out : Vector Bool n) (i j : Fin (n+1)) : Sum Bool (Fin n × Fin n) :=
  Fin.lastCases (Fin.lastCases (.inl true) (fun b => .inl (out.get b)) j)
    (fun a => Fin.lastCases (.inl (into.get a))
      (fun b => if into.get a && out.get b then .inl true else .inr (a,b)) j) i

def View.read : {n : Nat} → View n → Fin n → Fin n → Bool
  | _, .dense paths, i, j => paths.read i j
  | _, .node old into out, i, j =>
    match changed into out i j with
    | .inl bit => bit
    | .inr (a,b) => old.read a b

/-- Report the value and the number of version nodes visited, counting a checkpoint as one. -/
def View.probe : {n : Nat} → View n → Fin n → Fin n → Bool × Nat
  | _, .dense paths, i, j => (paths.read i j,1)
  | _, .node old into out, i, j =>
    match changed into out i j with
    | .inl bit => (bit,1)
    | .inr (a,b) =>
      let prior := old.probe a b
      (prior.1,prior.2+1)

def View.depth : {n : Nat} → View n → Nat
  | _, .dense _ => 0
  | _, .node old _ _ => old.depth+1

/-- Number of Boolean entries in the current checkpoint and the linked updates. -/
def View.bits : {n : Nat} → View n → Nat
  | n, .dense _ => n*n
  | _, @node m old _ _ => old.bits+2*m

theorem View.probe_spec (view : View n) (i j : Fin n) :
    (view.probe i j).1 = view.read i j ∧ (view.probe i j).2 ≤ view.depth+1 := by
  induction view with
  | dense paths => simp [probe,read,depth]
  | node old into out ih =>
    simp only [probe,read,depth]
    split
    · exact ⟨rfl,by omega⟩
    · rename_i a b hit
      obtain ⟨value,bound⟩ := ih a b
      exact ⟨value,Nat.succ_le_succ bound⟩

private theorem getOfFn (f : Fin n → α) (i : Fin n) : (Vector.ofFn f).get i = f i := by
  simp [Vector.get]

@[simp] theorem View.node_last (view : View n) (into out : Vector Bool n) :
    (view.node into out).read (Fin.last n) (Fin.last n) = true := by
  simp [read,changed]

@[simp] theorem View.node_into (view : View n) (into out : Vector Bool n) (i : Fin n) :
    (view.node into out).read i.castSucc (Fin.last n) = into.get i := by
  simp [read,changed]

@[simp] theorem View.node_out (view : View n) (into out : Vector Bool n) (j : Fin n) :
    (view.node into out).read (Fin.last n) j.castSucc = out.get j := by
  simp [read,changed]

theorem View.node_old (view : View n) (into out : Vector Bool n) (i j : Fin n) :
    (view.node into out).read i.castSucc j.castSucc = (view.read i j || (into.get i && out.get j)) := by
  cases hit : (into.get i && out.get j) <;>
    simp only [read,changed,Fin.lastCases_castSucc,hit,Bool.false_eq_true,if_false,if_true,Bool.or_false,Bool.or_true]

private def View.fullRow : {n : Nat} → View n → Fin n → Vector Bool n
  | _, .dense paths, i => paths.get i
  | _, @node m old into out, i =>
    if h : i.val < m then
      let a : Fin m := ⟨i.val,h⟩
      let prior := old.fullRow a
      if into.get a then
        (Vector.ofFn fun b => prior.get b || out.get b).push true
      else prior.push false
    else out.push true

private theorem getPush (row : Vector Bool n) (b : Bool) (i : Fin n) :
    (row.push b).get i.castSucc = row.get i := Vector.getElem_push_lt i.isLt

private theorem getPushLast (row : Vector Bool n) (b : Bool) :
    (row.push b).get (Fin.last n) = b := Vector.getElem_push_eq

private theorem View.fullRow_exact (view : View n) (i j : Fin n) :
    (view.fullRow i).get j = view.read i j := by
  induction view with
  | dense paths => rfl
  | @node m old into out ih =>
    induction i using Fin.lastCases with
    | last =>
      have outside : ¬ (Fin.last m).val < m := Nat.lt_irrefl m
      induction j using Fin.lastCases <;>
        simp only [fullRow,dif_neg outside,getPush,getPushLast,node_last,node_out]
    | cast i =>
      have inside : i.castSucc.val < m := i.isLt
      have lower : (⟨i.castSucc.val,inside⟩ : Fin m) = i := Fin.ext rfl
      induction j using Fin.lastCases with
      | last =>
        cases bit : into.get i <;>
          simp only [fullRow,dif_pos inside,lower,bit,Bool.false_eq_true,if_false,if_true,
            getPushLast,node_into]
      | cast j =>
        cases bit : into.get i <;>
          simp only [fullRow,dif_pos inside,lower,bit,Bool.false_eq_true,if_false,if_true,getPush,node_old,
            Bool.false_and,Bool.true_and,Bool.or_false,getOfFn,ih]

def View.materialize : View n → Matrix n
  | .dense paths => paths
  | .node old into out => Vector.ofFn (old.node into out).fullRow

@[simp] theorem View.materialize_read (view : View n) (i j : Fin n) :
    view.materialize.read i j = view.read i j := by
  cases view
  · rfl
  · simp only [materialize,Matrix.read,getOfFn,fullRow_exact]

private def orient (reverse : Bool) (read : Fin n → Fin n → Bool) (i j : Fin n) : Bool :=
  if reverse then read j i else read i j

/-- Apply the relation, or its transpose, to a Boolean vector by sharing work across all rows. -/
def View.act (reverse : Bool) : {n : Nat} → View n → Vector Bool n → Vector Bool n
  | _, .dense paths, seed => Vector.ofFn fun i =>
    (List.finRange _).any fun j => orient reverse paths.read i j && seed.get j
  | _, @node m old into out, seed =>
    let entry := if reverse then out else into
    let exit := if reverse then into else out
    let atLast := seed.get (Fin.last m) || (List.finRange m).any (fun j => exit.get j && seed.get j.castSucc)
    let before := old.act reverse (Vector.ofFn fun i => seed.get i.castSucc)
    Vector.ofFn (Fin.lastCases atLast (fun i => before.get i || (entry.get i && atLast)))

private theorem any_last (test : Fin (n+1) → Bool) :
    (List.finRange (n+1)).any test = ((List.finRange n).any (fun i => test i.castSucc) || test (Fin.last n)) := by
  simp [List.finRange_succ_last,Function.comp_def]

private theorem any_distribute {α : Type} (keys : List α) (a b c : α → Bool) (bit : Bool) :
    keys.any (fun j => (a j || (bit && b j)) && c j) =
      (keys.any (fun j => a j && c j) || (bit && keys.any (fun j => b j && c j))) := by
  induction keys with
  | nil => simp
  | cons j rest ih =>
    simp only [List.any_cons,ih]
    generalize a j = a'
    generalize b j = b'
    generalize c j = c'
    generalize rest.any (fun x => a x && c x) = prior
    generalize rest.any (fun x => b x && c x) = extra
    cases a' <;> cases b' <;> cases c' <;> cases bit <;> cases prior <;> cases extra <;> rfl

theorem View.act_exact (reverse : Bool) (view : View n) (seed : Vector Bool n) (i : Fin n) :
    (view.act reverse seed).get i = (List.finRange n).any (fun j => orient reverse view.read i j && seed.get j) := by
  induction view with
  | dense paths => simp [act,read,getOfFn]
  | @node m old into out ih =>
    induction i using Fin.lastCases with
    | last =>
      cases reverse <;>
        simp [act,getOfFn,any_last,orient,Bool.or_comm]
    | cast i =>
      cases reverse
      · simp only [act,if_false,Bool.false_eq_true,getOfFn,Fin.lastCases_castSucc,any_last,orient,ih,
          node_old,node_into,any_distribute]
        simp [Bool.and_or_distrib_left,Bool.or_assoc,Bool.or_left_comm,Bool.or_comm]
      · have commute (j : Fin m) : (into.get j && out.get i) = (out.get i && into.get j) :=
          Bool.and_comm _ _
        simp only [act,if_true,getOfFn,Fin.lastCases_castSucc,any_last,orient,ih,
          node_old,node_out,commute,any_distribute]
        simp [Bool.and_or_distrib_left,Bool.or_assoc,Bool.or_left_comm,Bool.or_comm]

theorem View.act_reverse (view : View n) (seed : Vector Bool n) (i : Fin n) :
    (view.act true seed).get i = (List.finRange n).any (fun j => view.read j i && seed.get j) :=
  view.act_exact true seed i

theorem View.act_materialize (view : View n) (reverse : Bool) (seed : Vector Bool n) :
    (View.dense view.materialize).act reverse seed = view.act reverse seed := by
  apply Vector.ext
  intro i hi
  change ((View.dense view.materialize).act reverse seed).get ⟨i,hi⟩ = (view.act reverse seed).get ⟨i,hi⟩
  rw [View.act_exact,View.act_exact]
  simp only [read,orient,materialize_read]

private def View.closeSeed (view : View n) (reverse : Bool) (seed : Vector Bool n) : Vector Bool n :=
  if (List.finRange n).any seed.get then view.act reverse seed else seed

private theorem View.closeSeed_exact (view : View n) (reverse : Bool) (seed : Vector Bool n) :
    view.closeSeed reverse seed = view.act reverse seed := by
  unfold closeSeed
  split
  · rfl
  · rename_i inactive
    have zero (i : Fin n) : seed.get i = false := Bool.eq_false_iff.mpr fun on =>
      inactive (List.any_eq_true.mpr ⟨i,List.mem_ofFn.mpr ⟨i,rfl⟩,on⟩)
    apply Vector.ext
    intro i hi
    change seed.get ⟨i,hi⟩ = (view.act reverse seed).get ⟨i,hi⟩
    simp [View.act_exact,zero]

/-- Closing one more vertex retains only the two new vectors. -/
def View.push (view : View n) (enter leave : Vector Bool n) : View (n+1) :=
  view.node (view.closeSeed false enter) (view.closeSeed true leave)

theorem View.push_read (view : View n) (enter leave : Vector Bool n) (i j : Fin (n+1)) :
    (view.push enter leave).read i j = (view.materialize.append enter leave).read i j := by
  have into (i : Fin n) :
      (view.act false enter).get i = (view.materialize.append enter leave).read i.castSucc (Fin.last n) := by
    apply Bool.eq_iff_iff.mpr
    rw [view.act_exact,view.materialize.append_in]
    simp [orient,List.any_eq_true,Bool.and_eq_true_iff,List.finRange,List.mem_ofFn]
  have out (j : Fin n) :
      (view.act true leave).get j = (view.materialize.append enter leave).read (Fin.last n) j.castSucc := by
    apply Bool.eq_iff_iff.mpr
    rw [view.act_exact,view.materialize.append_out]
    simp [orient,List.any_eq_true,Bool.and_eq_true_iff,List.finRange,List.mem_ofFn,and_comm]
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => simp [push]
    | cast j => simpa only [push,node_out,closeSeed_exact] using out j
  | cast i =>
    induction j using Fin.lastCases with
    | last => simpa only [push,node_into,closeSeed_exact] using into i
    | cast j =>
      apply Bool.eq_iff_iff.mpr
      rw [push,closeSeed_exact,closeSeed_exact,node_old,Bool.or_eq_true_iff,Bool.and_eq_true_iff,into,out,
        ← view.materialize_read,view.materialize.append_old]

end CVLab.FiniteReachability
