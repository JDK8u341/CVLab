import CVLab.FiniteReachabilityAppend

namespace CVLab.FiniteReachability

variable {n : Nat}

/-- An empty set needs no vector payload. -/
inductive Border (n : Nat) where
  | zero
  | bits (values : Vector Bool n)

def Border.get : Border n → Fin n → Bool
  | .zero, _ => false
  | .bits values, i => values.get i

def Border.slots : Border n → Nat
  | .zero => 0
  | .bits _ => n

def Border.toVector : Border n → Vector Bool n
  | .zero => Vector.replicate n false
  | .bits values => values

@[simp] theorem Border.get_toVector (border : Border n) (i : Fin n) :
    border.toVector.get i = border.get i := by cases border <;> simp [toVector,get,Vector.get]

/-- A checkpoint or one vertex added to a previous version, with its closed incoming and outgoing links. -/
inductive View : Nat → Type where
  | dense {n : Nat} (paths : Matrix n) : View n
  | node {n : Nat} (old : View n) (into out : Border n) : View (n+1)

private def changed (into out : Border n) (i j : Fin (n+1)) : Sum Bool (Fin n × Fin n) :=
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
  | _, .node old into out => old.bits+into.slots+out.slots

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

@[simp] theorem View.node_last (view : View n) (into out : Border n) :
    (view.node into out).read (Fin.last n) (Fin.last n) = true := by
  simp [read,changed]

@[simp] theorem View.node_into (view : View n) (into out : Border n) (i : Fin n) :
    (view.node into out).read i.castSucc (Fin.last n) = into.get i := by
  simp [read,changed]

@[simp] theorem View.node_out (view : View n) (into out : Border n) (j : Fin n) :
    (view.node into out).read (Fin.last n) j.castSucc = out.get j := by
  simp [read,changed]

theorem View.node_old (view : View n) (into out : Border n) (i j : Fin n) :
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
    else out.toVector.push true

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
        simp only [fullRow,dif_neg outside,getPush,getPushLast,node_last,node_out,Border.get_toVector]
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

private def Border.anyWith (border : Border n) (selected : Fin n → Bool) : Bool :=
  match border with
  | .zero => false
  | .bits entries => (List.finRange n).any fun i => entries.get i && selected i

private theorem Border.anyWith_exact (border : Border n) (selected : Fin n → Bool) :
    border.anyWith selected = (List.finRange n).any (fun i => border.get i && selected i) := by
  cases border <;> simp [Border.anyWith,Border.get]

private def pushAct (prior : Vector Bool n) (entry : Border n) (last : Bool) : Vector Bool (n+1) :=
  if last then
    match entry with
    | .zero => prior.push true
    | .bits bits => (Vector.ofFn fun i => prior.get i || bits.get i).push true
  else prior.push false

private theorem pushAct_last (prior : Vector Bool n) (entry : Border n) (last : Bool) :
    (pushAct prior entry last).get (Fin.last n) = last := by
  cases last <;> cases entry <;> simp [pushAct,getPushLast]

private theorem pushAct_old (prior : Vector Bool n) (entry : Border n) (last : Bool) (i : Fin n) :
    (pushAct prior entry last).get i.castSucc = (prior.get i || (entry.get i && last)) := by
  cases last <;> cases entry <;> simp [pushAct,getPush,getOfFn,Border.get]

private def seedRead (seed : Array Bool) (fits : n ≤ seed.size) (i : Fin n) : Bool :=
  seed[i.val]'(Nat.lt_of_lt_of_le i.isLt fits)

/-- Recursion retains one array of seed bits and extends the answer by one bit per isolated layer. -/
private def View.actFrom (reverse : Bool) (seed : Array Bool) : {n : Nat} →
    View n → n ≤ seed.size → Vector Bool n
  | _, .dense paths, fits => Vector.ofFn fun i =>
    (List.finRange _).any fun j => orient reverse paths.read i j && seedRead seed fits j
  | _, @node m old into out, fits =>
    let entry := if reverse then out else into
    let exit := if reverse then into else out
    let atLast := seedRead seed fits (Fin.last m) || exit.anyWith (fun j => seedRead seed fits j.castSucc)
    let before := old.actFrom reverse seed (Nat.le_of_succ_le fits)
    pushAct before entry atLast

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

private theorem View.actFrom_exact (reverse : Bool) (view : View n) (seed : Array Bool)
    (fits : n ≤ seed.size) (i : Fin n) :
    (view.actFrom reverse seed fits).get i =
      (List.finRange n).any (fun j => orient reverse view.read i j && seedRead seed fits j) := by
  induction view with
  | dense paths => simp [actFrom,read,getOfFn]
  | @node m old into out ih =>
    have prefixRead (i : Fin m) :
        seedRead seed (Nat.le_of_succ_le fits) i = seedRead seed fits i.castSucc := rfl
    induction i using Fin.lastCases with
    | last =>
      cases reverse <;> simp [actFrom,pushAct_last,Border.anyWith_exact,any_last,orient,Bool.or_comm]
    | cast i =>
      cases reverse
      · simp only [actFrom,if_false,Bool.false_eq_true,pushAct_old,Border.anyWith_exact,any_last,orient,ih,
          prefixRead,node_old,node_into,any_distribute]
        simp [Bool.and_or_distrib_left,Bool.or_assoc,Bool.or_left_comm,Bool.or_comm]
      · have commute (j : Fin m) : (into.get j && out.get i) = (out.get i && into.get j) :=
          Bool.and_comm _ _
        simp only [actFrom,if_true,pushAct_old,Border.anyWith_exact,any_last,orient,ih,prefixRead,
          node_old,node_out,commute,any_distribute]
        simp [Bool.and_or_distrib_left,Bool.or_assoc,Bool.or_left_comm,Bool.or_comm]

/-- Apply the relation, or its transpose, to a Boolean vector by sharing work across all rows. -/
def View.act (reverse : Bool) (view : View n) (seed : Vector Bool n) : Vector Bool n :=
  view.actFrom reverse seed.toArray (Nat.le_of_eq seed.size_toArray.symm)

theorem View.act_exact (reverse : Bool) (view : View n) (seed : Vector Bool n) (i : Fin n) :
    (view.act reverse seed).get i = (List.finRange n).any (fun j => orient reverse view.read i j && seed.get j) :=
  view.actFrom_exact reverse seed.toArray _ i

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

private def View.closeSeed (view : View n) (reverse : Bool) : Border n → Border n
  | .zero => .zero
  | .bits seed =>
    if (List.finRange n).any seed.get then .bits (view.act reverse seed) else .zero

private theorem View.closeSeed_exact (view : View n) (reverse : Bool) (seed : Border n) (i : Fin n) :
    (view.closeSeed reverse seed).get i = (view.act reverse seed.toVector).get i := by
  cases seed with
  | zero => simp [closeSeed,View.act_exact,Border.get]
  | bits seed =>
    simp only [closeSeed,Border.toVector]
    split
    · rfl
    · rename_i inactive
      have zero (j : Fin n) : seed.get j = false := Bool.eq_false_iff.mpr fun on =>
        inactive (List.any_eq_true.mpr ⟨j,List.mem_ofFn.mpr ⟨j,rfl⟩,on⟩)
      simp [View.act_exact,Border.get,Border.toVector,zero]

/-- Closing one more vertex retains only the two new vectors. -/
def View.pushBorders (view : View n) (enter leave : Border n) : View (n+1) :=
  view.node (view.closeSeed false enter) (view.closeSeed true leave)

theorem View.pushBorders_read (view : View n) (enter leave : Border n) (i j : Fin (n+1)) :
    (view.pushBorders enter leave).read i j =
      (view.materialize.append enter.toVector leave.toVector).read i j := by
  have into (i : Fin n) :
      (view.act false enter.toVector).get i =
        (view.materialize.append enter.toVector leave.toVector).read i.castSucc (Fin.last n) := by
    apply Bool.eq_iff_iff.mpr
    rw [view.act_exact,view.materialize.append_in]
    simp [orient,List.any_eq_true,Bool.and_eq_true_iff,List.finRange,List.mem_ofFn]
  have out (j : Fin n) :
      (view.act true leave.toVector).get j =
        (view.materialize.append enter.toVector leave.toVector).read (Fin.last n) j.castSucc := by
    apply Bool.eq_iff_iff.mpr
    rw [view.act_exact,view.materialize.append_out]
    simp [orient,List.any_eq_true,Bool.and_eq_true_iff,List.finRange,List.mem_ofFn,and_comm]
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => simp [pushBorders]
    | cast j => simpa only [pushBorders,node_out,closeSeed_exact] using out j
  | cast i =>
    induction j using Fin.lastCases with
    | last => simpa only [pushBorders,node_into,closeSeed_exact] using into i
    | cast j =>
      apply Bool.eq_iff_iff.mpr
      rw [pushBorders,node_old,closeSeed_exact,closeSeed_exact,Bool.or_eq_true_iff,Bool.and_eq_true_iff,into,out,
        ← view.materialize_read,view.materialize.append_old]

def View.push (view : View n) (enter leave : Vector Bool n) : View (n+1) :=
  view.pushBorders (.bits enter) (.bits leave)

theorem View.push_read (view : View n) (enter leave : Vector Bool n) (i j : Fin (n+1)) :
    (view.push enter leave).read i j = (view.materialize.append enter leave).read i j :=
  view.pushBorders_read (.bits enter) (.bits leave) i j

theorem Border.slots_le (border : Border n) : border.slots ≤ n := by cases border <;> simp [slots]

theorem View.pushBorders_bits_le (view : View n) (enter leave : Border n) :
    (view.pushBorders enter leave).bits ≤ view.bits + enter.slots + leave.slots := by
  have size (reverse : Bool) (seed : Border n) : (view.closeSeed reverse seed).slots ≤ seed.slots := by
    cases seed with
    | zero => exact Nat.le_refl _
    | bits raw => exact Border.slots_le _
  have left := size false enter
  have right := size true leave
  change view.bits + (view.closeSeed false enter).slots + (view.closeSeed true leave).slots ≤ _
  omega

@[simp] theorem View.pushBorders_zero_bits (view : View n) :
    (view.pushBorders .zero .zero).bits = view.bits := by simp [pushBorders,bits,closeSeed,Border.slots]

end CVLab.FiniteReachability
