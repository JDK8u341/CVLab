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

/-- A checkpoint, a vertex with closed borders, or a suffix of mutually isolated vertices. -/
inductive View : Nat → Type where
  | dense {n : Nat} (paths : Matrix n) : View n
  | node {n : Nat} (old : View n) (into out : Border n) : View (n+1)
  | isolated {n : Nat} (old : View n) (extra : Nat) : View (n+extra+1)

@[inline] private def changed (into out : Fin n → Bool) (i j : Fin (n+1)) : Sum Bool (Fin n × Fin n) :=
  if hi : i.val < n then
    let a : Fin n := ⟨i.val,hi⟩
    if hj : j.val < n then
      let b : Fin n := ⟨j.val,hj⟩
      if into a && out b then .inl true else .inr (a,b)
    else .inl (into a)
  else if hj : j.val < n then .inl (out ⟨j.val,hj⟩)
  else .inl true

private def isolatedStep (start : Nat) (i j : Fin n) : Sum Bool (Fin start × Fin start) :=
  if hi : i.val < start then
    if hj : j.val < start then .inr (⟨i.val,hi⟩,⟨j.val,hj⟩) else .inl false
  else .inl (i == j)

/-- Extend a reader with an interval of isolated ordinals, without enumerating that interval. -/
def readIsolated {width : Nat} (old : Fin n → Fin n → Bool) (i j : Fin width) : Bool :=
  match isolatedStep n i j with
  | .inl bit => bit
  | .inr (a,b) => old a b

theorem readIsolated_eq {width : Nat} (old : Fin n → Fin n → Bool) (i j : Fin width) :
    readIsolated old i j =
      (if hi : i.val < n then if hj : j.val < n then old ⟨i.val,hi⟩ ⟨j.val,hj⟩ else false else i == j) := by
  by_cases hi : i.val < n
  · by_cases hj : j.val < n <;> simp [readIsolated,isolatedStep,hi,hj]
  · simp [readIsolated,isolatedStep,hi]

theorem readIsolated_join {mid width : Nat} (fits : n ≤ mid) (old : Fin n → Fin n → Bool)
    (i j : Fin width) :
    readIsolated (readIsolated (width := mid) old) i j = readIsolated old i j := by
  rw [readIsolated_eq,readIsolated_eq (i := i) (j := j) (old := old)]
  by_cases hi : i.val < mid
  · rw [dif_pos hi]
    by_cases hj : j.val < mid
    · rw [dif_pos hj,readIsolated_eq]
      have same : ((⟨i.val,hi⟩ : Fin mid) == ⟨j.val,hj⟩) = (i == j) := by
        apply Bool.eq_iff_iff.mpr
        simp only [beq_iff_eq]
        exact ⟨fun eq => Fin.ext (congrArg (fun a : Fin mid => a.val) eq),
          fun eq => Fin.ext (congrArg (fun a : Fin width => a.val) eq)⟩
      by_cases ai : i.val < n <;> by_cases aj : j.val < n <;> simp [ai,aj,same]
    · rw [dif_neg hj]
      have outside : ¬ j.val < n := fun h => hj (Nat.lt_of_lt_of_le h fits)
      by_cases ai : i.val < n
      · simp [ai,outside]
      · have distinct : i ≠ j := fun eq => hj (eq ▸ hi)
        simp [ai,distinct]
  · rw [dif_neg hi,dif_neg (fun h => hi (Nat.lt_of_lt_of_le h fits))]

def View.read : {n : Nat} → View n → Fin n → Fin n → Bool
  | _, .dense paths, i, j => paths.read i j
  | _, .node old into out, i, j =>
    match changed into.get out.get i j with
    | .inl bit => bit
    | .inr (a,b) => old.read a b
  | _, @isolated m old _, i, j =>
    match isolatedStep m i j with
    | .inl bit => bit
    | .inr (a,b) => old.read a b

/-- Report the value and the number of version nodes visited, counting a checkpoint as one. -/
def View.probe : {n : Nat} → View n → Fin n → Fin n → Bool × Nat
  | _, .dense paths, i, j => (paths.read i j,1)
  | _, .node old into out, i, j =>
    match changed into.get out.get i j with
    | .inl bit => (bit,1)
    | .inr (a,b) =>
      let prior := old.probe a b
      (prior.1,prior.2+1)
  | _, @isolated m old _, i, j =>
    match isolatedStep m i j with
    | .inl bit => (bit,1)
    | .inr (a,b) =>
      let prior := old.probe a b
      (prior.1,prior.2+1)

def View.depth : {n : Nat} → View n → Nat
  | _, .dense _ => 0
  | _, .node old _ _ => old.depth+1
  | _, .isolated old _ => old.depth+1

/-- Number of Boolean entries in the current checkpoint and the linked updates. -/
def View.bits : {n : Nat} → View n → Nat
  | n, .dense _ => n*n
  | _, .node old into out => old.bits+into.slots+out.slots
  | _, .isolated old _ => old.bits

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
  | isolated old extra ih =>
    simp only [probe,read,depth]
    split
    · exact ⟨rfl,by omega⟩
    · rename_i a b hit
      obtain ⟨value,bound⟩ := ih a b
      exact ⟨value,Nat.succ_le_succ bound⟩

theorem View.isolated_read (old : View n) (extra : Nat) (i j : Fin (n+extra+1)) :
    (old.isolated extra).read i j =
      (if hi : i.val < n then if hj : j.val < n then old.read ⟨i.val,hi⟩ ⟨j.val,hj⟩ else false else i == j) :=
  readIsolated_eq old.read i j

theorem View.isolated_read_true (old : View n) (extra : Nat) (i j : Fin (n+extra+1)) :
    (old.isolated extra).read i j = true ↔
      (∃ (hi : i.val < n) (hj : j.val < n), old.read ⟨i.val,hi⟩ ⟨j.val,hj⟩ = true) ∨
        (n ≤ i.val ∧ i = j) := by
  rw [isolated_read]
  by_cases hi : i.val < n
  · by_cases hj : j.val < n <;> simp [hi,hj,Nat.not_le.mpr hi]
  · simp [hi,Nat.le_of_not_lt hi]

/-- Coalesce independently specified adjacent runs without identifying any ordinals. -/
theorem View.isolated_concat (old : View n) (a b : Nat) (i j : Fin (n+a+1+b+1)) :
    ((old.isolated a).isolated b).read i j =
      (old.isolated (a+1+b)).read (i.cast (by omega)) (j.cast (by omega)) := by
  apply Bool.eq_iff_iff.mpr
  rw [isolated_read_true,isolated_read_true]
  have inMiddle (value : Nat) (hi : value < n) : value < n+a+1 := by omega
  constructor
  · rintro (⟨hi,hj,hit⟩ | ⟨after,same⟩)
    · rcases (old.isolated_read_true a _ _).mp hit with ⟨u,v,oldPath⟩ | ⟨after,same⟩
      · exact .inl ⟨u,v,oldPath⟩
      · exact .inr ⟨after,Fin.ext (congrArg (fun q : Fin (n+a+1) => q.val) same)⟩
    · exact .inr ⟨Nat.le_trans (Nat.le_add_right n (a+1)) after,congrArg _ same⟩
  · rintro (⟨hi,hj,hit⟩ | ⟨after,same⟩)
    · exact .inl ⟨inMiddle i.val hi,inMiddle j.val hj,(old.isolated_read_true a _ _).mpr (.inl ⟨hi,hj,hit⟩)⟩
    · have equal : i = j := Fin.ext (congrArg (fun q : Fin (n+(a+1+b)+1) => q.val) same)
      subst j
      by_cases inside : i.val < n+a+1
      · exact .inl ⟨inside,inside,(old.isolated_read_true a _ _).mpr (.inr ⟨after,rfl⟩)⟩
      · exact .inr ⟨Nat.le_of_not_lt inside,rfl⟩

theorem View.isolated_probe_old (old : View n) (extra : Nat) (i j : Fin (n+extra+1))
    (hi : i.val < n) (hj : j.val < n) :
    (old.isolated extra).probe i j =
      let prior := old.probe ⟨i.val,hi⟩ ⟨j.val,hj⟩
      (prior.1,prior.2+1) := by simp [probe,isolatedStep,hi,hj]

theorem View.isolated_probe_tail (old : View n) (extra : Nat) (i j : Fin (n+extra+1))
    (hi : n ≤ i.val) : (old.isolated extra).probe i j = (i == j,1) := by
  simp [probe,isolatedStep,Nat.not_lt.mpr hi]

theorem View.isolated_probe_cross (old : View n) (extra : Nat) (i j : Fin (n+extra+1))
    (hi : i.val < n) (hj : n ≤ j.val) : (old.isolated extra).probe i j = (false,1) := by
  simp [probe,isolatedStep,hi,Nat.not_lt.mpr hj]

private theorem getOfFn (f : Fin n → α) (i : Fin n) : (Vector.ofFn f).get i = f i := by
  simp [Vector.get]

@[simp] theorem View.node_last (view : View n) (into out : Border n) :
    (view.node into out).read (Fin.last n) (Fin.last n) = true := by
  simp [read,changed]

@[simp] theorem View.node_into (view : View n) (into out : Border n) (i : Fin n) :
    (view.node into out).read i.castSucc (Fin.last n) = into.get i := by
  simp [read,changed,i.isLt]

@[simp] theorem View.node_out (view : View n) (into out : Border n) (j : Fin n) :
    (view.node into out).read (Fin.last n) j.castSucc = out.get j := by
  simp [read,changed,j.isLt]

theorem View.node_old (view : View n) (into out : Border n) (i j : Fin n) :
    (view.node into out).read i.castSucc j.castSucc = (view.read i j || (into.get i && out.get j)) := by
  cases hit : (into.get i && out.get j) <;>
    simp [read,changed,i.isLt,j.isLt,hit]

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
  | _, @isolated m old _, i =>
    if hi : i.val < m then
      let prior := old.fullRow ⟨i.val,hi⟩
      Vector.ofFn fun j => if hj : j.val < m then prior.get ⟨j.val,hj⟩ else false
    else Vector.ofFn fun j => i == j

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
  | @isolated m old extra ih =>
    rw [isolated_read]
    by_cases hi : i.val < m
    · by_cases hj : j.val < m <;> simp [fullRow,hi,hj,getOfFn,ih]
    · simp [fullRow,hi,getOfFn]

def View.materialize : View n → Matrix n
  | .dense paths => paths
  | .node old into out => Vector.ofFn (old.node into out).fullRow
  | .isolated old extra => Vector.ofFn (old.isolated extra).fullRow

@[simp] theorem View.materialize_read (view : View n) (i j : Fin n) :
    view.materialize.read i j = view.read i j := by
  cases view
  · rfl
  · simp only [materialize,Matrix.read,getOfFn,fullRow_exact]
  · simp only [materialize,Matrix.read,getOfFn,fullRow_exact]

private def orient (reverse : Bool) (read : Fin n → Fin n → Bool) (i j : Fin n) : Bool :=
  if reverse then read j i else read i j

private theorem isolated_orient (reverse : Bool) (old : View n) (extra : Nat) (i j : Fin (n+extra+1)) :
    orient reverse (old.isolated extra).read i j =
      (if hi : i.val < n then
        if hj : j.val < n then orient reverse old.read ⟨i.val,hi⟩ ⟨j.val,hj⟩ else false
        else i == j) := by
  cases reverse
  · exact old.isolated_read extra i j
  · by_cases hi : i.val < n <;> by_cases hj : j.val < n <;>
      simp only [orient,if_true,View.isolated_read,hi,hj,dif_pos,dif_neg]
    · apply Bool.eq_false_iff.mpr
      intro equal
      exact hj ((congrArg Fin.val (beq_iff_eq.mp equal : j = i)).symm ▸ hi)
    · symm
      apply Bool.eq_false_iff.mpr
      intro equal
      exact hi ((congrArg Fin.val (beq_iff_eq.mp equal : i = j)).symm ▸ hj)
    · apply Bool.eq_iff_iff.mpr
      exact ⟨fun equal => beq_iff_eq.mpr (beq_iff_eq.mp equal).symm,
        fun equal => beq_iff_eq.mpr (beq_iff_eq.mp equal).symm⟩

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
  | _, @isolated m old extra, fits =>
    let prior := old.actFrom reverse seed (Nat.le_trans (Nat.le_add_right m (extra+1)) fits)
    Vector.ofFn fun i => if hi : i.val < m then prior.get ⟨i.val,hi⟩ else seedRead seed fits i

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
  | @isolated m old extra ih =>
    have allFin {a : Nat} (j : Fin a) : j ∈ List.finRange a := List.mem_ofFn.mpr ⟨j,rfl⟩
    let incl : m ≤ m+extra+1 := Nat.le_add_right m (extra+1)
    by_cases hi : i.val < m
    · rw [actFrom,getOfFn,dif_pos hi,ih]
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true,allFin,true_and,Bool.and_eq_true_iff,isolated_orient,hi,dif_pos]
      constructor
      · rintro ⟨j,path,selected⟩
        let j' := j.castLE incl
        have lower : j'.val < m := j.isLt
        exact ⟨j',by simpa only [dif_pos lower] using path,selected⟩
      · rintro ⟨j,path,selected⟩
        by_cases hj : j.val < m
        · exact ⟨⟨j.val,hj⟩,by simpa only [dif_pos hj] using path,selected⟩
        · simp [hj] at path
    · rw [actFrom,getOfFn,dif_neg hi]
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true,allFin,true_and,Bool.and_eq_true_iff,isolated_orient,dif_neg hi,beq_iff_eq]
      exact ⟨fun selected => ⟨i,rfl,selected⟩,fun ⟨_,rfl,selected⟩ => selected⟩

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

/-- Extend the rightmost isolated interval, or start it at the next ordinal. -/
def View.addIsolated : {n : Nat} → View n → View (n+1)
  | _, .isolated old extra => old.isolated (extra+1)
  | _, old => old.isolated 0

private theorem View.addIsolated_old (view : View n) (i j : Fin n) :
    view.addIsolated.read i.castSucc j.castSucc = view.read i j := by
  have insideI : i.castSucc.val < n := i.isLt
  have insideJ : j.castSucc.val < n := j.isLt
  cases view with
  | dense paths =>
    change ((View.dense paths).isolated 0).read i.castSucc j.castSucc = _
    rw [isolated_read,dif_pos insideI,dif_pos insideJ]
    rfl
  | node old into out =>
    change ((old.node into out).isolated 0).read i.castSucc j.castSucc = _
    rw [isolated_read,dif_pos insideI,dif_pos insideJ]
    rfl
  | @isolated m old extra =>
    simp only [addIsolated,isolated_read]
    have eq : (i.castSucc == j.castSucc) = (i == j) := Bool.eq_iff_iff.mpr
      ⟨fun same => beq_iff_eq.mpr (Fin.ext
          (congrArg (fun a : Fin (m+extra+1+1) => a.val) (beq_iff_eq.mp same))),
        fun same => beq_iff_eq.mpr (congrArg Fin.castSucc (beq_iff_eq.mp same))⟩
    have hi : i.castSucc.val = i.val := rfl
    have hj : j.castSucc.val = j.val := rfl
    simp only [hi,hj,eq]

private theorem View.isolated_lastBit (reverse : Bool) (old : View n) (extra : Nat) (i : Fin (n+extra+1)) :
    orient reverse (old.isolated extra).read i (Fin.last (n+extra)) = (i == Fin.last (n+extra)) := by
  have final : ¬ (Fin.last (n+extra)).val < n := Nat.not_lt.mpr (Nat.le_add_right n extra)
  rw [isolated_orient]
  by_cases hi : i.val < n
  · rw [dif_pos hi,dif_neg final]
    symm
    apply Bool.eq_false_iff.mpr
    intro same
    exact final ((congrArg Fin.val (beq_iff_eq.mp same : i = Fin.last (n+extra))) ▸ hi)
  · rw [dif_neg hi]

private theorem View.addIsolated_lastBit (reverse : Bool) (view : View n) (i : Fin (n+1)) :
    orient reverse view.addIsolated.read i (Fin.last n) = (i == Fin.last n) := by
  cases view with
  | dense paths => exact isolated_lastBit reverse (.dense paths) 0 i
  | node old into out => exact isolated_lastBit reverse (.node old into out) 0 i
  | isolated old extra => exact isolated_lastBit reverse old (extra+1) i

private theorem View.addIsolated_exact (view : View n) (i j : Fin (n+1)) :
    view.addIsolated.read i j = (view.node .zero .zero).read i j := by
  have different (i : Fin n) : (i.castSucc == Fin.last n) = false := Bool.eq_false_iff.mpr fun same =>
    (Nat.ne_of_lt i.isLt) (congrArg Fin.val (beq_iff_eq.mp same : i.castSucc = Fin.last n))
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => simpa only [node_last,beq_self_eq_true] using view.addIsolated_lastBit false (Fin.last n)
    | cast j => simpa only [node_out,Border.get,different] using view.addIsolated_lastBit true j.castSucc
  | cast i =>
    induction j using Fin.lastCases with
    | last => simpa only [node_into,Border.get,different] using view.addIsolated_lastBit false i.castSucc
    | cast j => simpa only [node_old,Border.get,Bool.false_and,Bool.or_false] using view.addIsolated_old i j

private def View.joinBorders (view : View n) (into out : Border n) : View (n+1) :=
  match into,out with
  | .zero,.zero => view.addIsolated
  | _,_ => view.node into out

private theorem View.joinBorders_read (view : View n) (into out : Border n) (i j : Fin (n+1)) :
    (view.joinBorders into out).read i j = (view.node into out).read i j := by
  cases into <;> cases out <;> simp only [joinBorders,addIsolated_exact]

theorem View.addIsolated_bits (view : View n) : view.addIsolated.bits = view.bits := by
  cases view <;> rfl

theorem View.addIsolated_depth (view : View n) (extra : Nat) :
    (view.isolated extra).addIsolated.depth = (view.isolated extra).depth := rfl

private theorem View.joinBorders_bits (view : View n) (into out : Border n) :
    (view.joinBorders into out).bits = view.bits+into.slots+out.slots := by
  cases into <;> cases out <;> simp [joinBorders,addIsolated_bits,bits,Border.slots]

/-- Add one ordinal, merging contiguous isolated ordinals. -/
def View.pushBorders (view : View n) (enter leave : Border n) : View (n+1) :=
  view.joinBorders (view.closeSeed false enter) (view.closeSeed true leave)

theorem View.pushBorders_depth_le (view : View n) (enter leave : Border n) :
    (view.pushBorders enter leave).depth ≤ view.depth+1 := by
  unfold pushBorders
  generalize view.closeSeed false enter = left
  generalize view.closeSeed true leave = right
  cases left <;> cases right <;> simp only [joinBorders,depth,Nat.le_refl]
  cases view <;> simp [addIsolated,depth]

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
    | last => simp [pushBorders,joinBorders_read]
    | cast j => simpa only [pushBorders,joinBorders_read,node_out,closeSeed_exact] using out j
  | cast i =>
    induction j using Fin.lastCases with
    | last => simpa only [pushBorders,joinBorders_read,node_into,closeSeed_exact] using into i
    | cast j =>
      apply Bool.eq_iff_iff.mpr
      rw [pushBorders,joinBorders_read,node_old,closeSeed_exact,closeSeed_exact,Bool.or_eq_true_iff,Bool.and_eq_true_iff,into,out,
        ← view.materialize_read,view.materialize.append_old]

def View.push (view : View n) (enter leave : Vector Bool n) : View (n+1) :=
  view.pushBorders (.bits enter) (.bits leave)

theorem View.push_read (view : View n) (enter leave : Vector Bool n) (i j : Fin (n+1)) :
    (view.push enter leave).read i j = (view.materialize.append enter leave).read i j :=
  view.pushBorders_read (.bits enter) (.bits leave) i j

private def setHit (vec : Vector Bool n) (i : Fin n) : Vector Bool n :=
  vec.set i.val true i.isLt

private theorem foldHits_get (hits : List (Fin n)) (vec : Vector Bool n) (i : Fin n) :
    (hits.foldl setHit vec).get i = true ↔ vec.get i = true ∨ i ∈ hits := by
  induction hits generalizing vec with
  | nil => simp
  | cons j hits ih =>
    rw [List.foldl_cons,ih,List.mem_cons]
    by_cases same : i = j
    · subst j
      change (vec.set i.val true i.isLt)[i.val] = true ∨ i ∈ hits ↔
        vec.get i = true ∨ i = i ∨ i ∈ hits
      simp
    · have different : i.val ≠ j.val := fun eq => same (Fin.ext eq)
      change (vec.set j.val true j.isLt)[i.val] = true ∨ i ∈ hits ↔
        vec.get i = true ∨ i = j ∨ i ∈ hits
      simp [Vector.getElem_set_ne j.isLt i.isLt different.symm,same,Vector.get]

/-- Materialize a support list by setting its entries in one zero vector. -/
def supportVector (support : List (Fin n)) : Vector Bool n :=
  support.foldl setHit (Vector.replicate n false)

theorem supportVector_get (support : List (Fin n)) (i : Fin n) :
    (supportVector support).get i = support.contains i := by
  apply Bool.eq_iff_iff.mpr
  rw [supportVector,foldHits_get,List.contains_iff_mem]
  have empty : (Vector.replicate n false).get i = false := by
    change (Vector.replicate n false)[i.val] = false
    exact Vector.getElem_replicate i.isLt
  simp only [empty,Bool.false_eq_true,false_or]

theorem supportVector_eq (support : List (Fin n)) :
    supportVector support = Vector.ofFn (fun i => support.contains i) := by
  apply Vector.ext
  intro i bound
  change (supportVector support).get ⟨i,bound⟩ = (Vector.ofFn (fun j => support.contains j)).get ⟨i,bound⟩
  rw [supportVector_get,getOfFn]

/-- Read the Boolean action at one ordinal by probing only the selected ordinals. -/
def supportBit (read : Fin n → Fin n → Bool) (reverse : Bool) (support : List (Fin n)) (i : Fin n) : Bool :=
  support.any fun j => orient reverse read i j

theorem supportBit_cons (read : Fin n → Fin n → Bool) (reverse : Bool) (j : Fin n)
    (support : List (Fin n)) (i : Fin n) :
    supportBit read reverse (j :: support) i =
      ((if reverse then read j i else read i j) || supportBit read reverse support i) := rfl

def View.readSupport (view : View n) (reverse : Bool) (support : List (Fin n)) (i : Fin n) : Bool :=
  supportBit view.read reverse support i

theorem View.readSupport_exact (view : View n) (reverse : Bool) (support : List (Fin n)) (i : Fin n) :
    view.readSupport reverse support i =
      (view.act reverse (Vector.ofFn (fun j => support.contains j))).get i := by
  rw [view.act_exact]
  apply Bool.eq_iff_iff.mpr
  have allFin (j : Fin n) : j ∈ List.finRange n := List.mem_ofFn.mpr ⟨j,rfl⟩
  simp only [readSupport,supportBit,List.any_eq_true,allFin,true_and,Bool.and_eq_true_iff,
    getOfFn,List.contains_iff_mem]
  exact ⟨fun ⟨j,member,bit⟩ => ⟨j,bit,member⟩,fun ⟨j,bit,member⟩ => ⟨j,member,bit⟩⟩

theorem View.readSupport_singleton (view : View n) (support i : Fin n) :
    view.readSupport false [support] i = view.read i support ∧
    view.readSupport true [support] i = view.read support i := by
  simp [readSupport,supportBit,orient]

theorem View.readSupport_isolated (old : View n) (extra : Nat) (reverse : Bool)
    (support : List (Fin (n+extra+1))) (i : Fin (n+extra+1)) (tail : n ≤ i.val) :
    (old.isolated extra).readSupport reverse support i = support.contains i := by
  apply Bool.eq_iff_iff.mpr
  simp only [readSupport,supportBit,List.any_eq_true,isolated_orient,dif_neg (Nat.not_lt.mpr tail),beq_iff_eq,
    List.contains_iff_mem]
  exact ⟨fun ⟨_,found,rfl⟩ => found,fun found => ⟨i,found,rfl⟩⟩

structure SupportProbe where
  value : Bool
  pairs : Nat
  visits : Nat

/-- Count actual pair probes and old version visits until the first true result. -/
def View.probeSupport (view : View n) (reverse : Bool) (i : Fin n) :
    List (Fin n) → SupportProbe
  | [] => ⟨false,0,0⟩
  | j :: support =>
    let visit := if reverse then view.probe j i else view.probe i j
    if visit.1 then ⟨true,1,visit.2⟩
    else
      let tail := view.probeSupport reverse i support
      ⟨tail.value,tail.pairs+1,tail.visits+visit.2⟩

theorem View.probeSupport_spec (view : View n) (reverse : Bool) (i : Fin n) (support : List (Fin n)) :
    let found := view.probeSupport reverse i support
    found.value = view.readSupport reverse support i ∧
      found.pairs ≤ support.length ∧ found.visits ≤ found.pairs*(view.depth+1) := by
  induction support with
  | nil => simp [probeSupport,readSupport,supportBit]
  | cons j rest ih =>
    let visit := if reverse then view.probe j i else view.probe i j
    have spec : visit.1 = orient reverse view.read i j ∧ visit.2 ≤ view.depth+1 := by
      cases reverse
      · exact view.probe_spec i j
      · exact view.probe_spec j i
    have step : view.probeSupport reverse i (j :: rest) =
        if visit.1 then ⟨true,1,visit.2⟩ else
          let tail := view.probeSupport reverse i rest
          ⟨tail.value,tail.pairs+1,tail.visits+visit.2⟩ := rfl
    dsimp only
    rw [step]
    simp only [readSupport,supportBit,List.any_cons,List.length_cons]
    rcases ih with ⟨value,pairs,visits⟩
    cases observed : visit.1
    · have first : orient reverse view.read i j = false := spec.1.symm.trans observed
      simp only [observed,Bool.false_eq_true,if_false,first,Bool.false_or,Nat.add_mul,Nat.one_mul]
      exact ⟨value,Nat.succ_le_succ pairs,Nat.add_le_add visits spec.2⟩
    · have first : orient reverse view.read i j = true := spec.1.symm.trans observed
      simpa [observed,first] using spec.2

/-- One deferred append over a shared closure, storing only direct hit ordinals. -/
structure SupportAppend (n : Nat) where
  old : View n
  enter : List (Fin n)
  leave : List (Fin n)

def readAppended (old : Fin n → Fin n → Bool) (enter leave : List (Fin n)) (i j : Fin (n+1)) : Bool :=
  match changed (supportBit old false enter) (supportBit old true leave) i j with
  | .inl bit => bit
  | .inr (a,b) => old a b

def SupportAppend.read (p : SupportAppend n) (i j : Fin (n+1)) : Bool :=
  readAppended p.old.read p.enter p.leave i j

theorem readAppended_old (old : Fin n → Fin n → Bool) (enter leave : List (Fin n)) (i j : Fin n) :
    readAppended old enter leave i.castSucc j.castSucc =
      (old i j || (supportBit old false enter i && supportBit old true leave j)) := by
  cases hit : (supportBit old false enter i && supportBit old true leave j) <;>
    simp [readAppended,changed,i.isLt,j.isLt,hit]

@[simp] theorem readAppended_into (old : Fin n → Fin n → Bool) (enter leave : List (Fin n)) (i : Fin n) :
    readAppended old enter leave i.castSucc (Fin.last n) = supportBit old false enter i := by
  simp [readAppended,changed,i.isLt]

@[simp] theorem readAppended_out (old : Fin n → Fin n → Bool) (enter leave : List (Fin n)) (j : Fin n) :
    readAppended old enter leave (Fin.last n) j.castSucc = supportBit old true leave j := by
  simp [readAppended,changed,j.isLt]

@[simp] theorem readAppended_last (old : Fin n → Fin n → Bool) (enter leave : List (Fin n)) :
    readAppended old enter leave (Fin.last n) (Fin.last n) = true := by simp [readAppended,changed]

theorem readAppended_empty (old : Fin n → Fin n → Bool) (i j : Fin (n+1)) :
    readAppended old [] [] i j = readIsolated old i j := by
  have fresh (a : Fin (n+1)) (outside : ¬ a.val < n) : a = Fin.last n := by
    apply Fin.ext
    have bound := a.isLt
    simp
    omega
  unfold readAppended changed
  rw [readIsolated_eq]
  by_cases hi : i.val < n
  · by_cases hj : j.val < n <;> simp [hi,hj,supportBit]
  · by_cases hj : j.val < n
    · have distinct : i ≠ j := fun eq => hi (eq ▸ hj)
      simp [hi,hj,supportBit,distinct]
    · simp [hi,hj,fresh i hi,fresh j hj]

/-- The lazy append has the same entries as the existing dense append. -/
theorem SupportAppend.read_eq_append (p : SupportAppend n) (i j : Fin (n+1)) :
    p.read i j = (p.old.materialize.append (Vector.ofFn (fun t => p.enter.contains t))
      (Vector.ofFn (fun t => p.leave.contains t))).read i j := by
  rw [← p.old.push_read]
  simp only [View.push,View.pushBorders,View.joinBorders_read,View.read,SupportAppend.read,readAppended]
  have enter : supportBit p.old.read false p.enter =
      (p.old.closeSeed false (.bits (Vector.ofFn (fun t => p.enter.contains t)))).get := by
    funext t
    change p.old.readSupport false p.enter t = _
    rw [p.old.closeSeed_exact,p.old.readSupport_exact]
    rfl
  have leave : supportBit p.old.read true p.leave =
      (p.old.closeSeed true (.bits (Vector.ofFn (fun t => p.leave.contains t)))).get := by
    funext t
    change p.old.readSupport true p.leave t = _
    rw [p.old.closeSeed_exact,p.old.readSupport_exact]
    rfl
  rw [enter,leave]

@[simp] theorem SupportAppend.read_last (p : SupportAppend n) :
    p.read (Fin.last n) (Fin.last n) = true := readAppended_last _ _ _

@[simp] theorem SupportAppend.read_into (p : SupportAppend n) (i : Fin n) :
    p.read i.castSucc (Fin.last n) = p.old.readSupport false p.enter i := readAppended_into _ _ _ i

@[simp] theorem SupportAppend.read_out (p : SupportAppend n) (j : Fin n) :
    p.read (Fin.last n) j.castSucc = p.old.readSupport true p.leave j := readAppended_out _ _ _ j

theorem SupportAppend.read_old (p : SupportAppend n) (i j : Fin n) :
    p.read i.castSucc j.castSucc =
      (p.old.read i j || (p.old.readSupport false p.enter i && p.old.readSupport true p.leave j)) :=
  readAppended_old _ _ _ i j

/-- Switch to the eager border representation when many reads or another append are needed. -/
def SupportAppend.toView (p : SupportAppend n) : View (n+1) :=
  p.old.push (supportVector p.enter) (supportVector p.leave)

@[simp] theorem SupportAppend.toView_read (p : SupportAppend n) (i j : Fin (n+1)) :
    p.toView.read i j = p.read i j := by
  rw [toView,p.old.push_read,supportVector_eq,supportVector_eq,p.read_eq_append]

theorem Border.slots_le (border : Border n) : border.slots ≤ n := by cases border <;> simp [slots]

theorem View.pushBorders_bits_le (view : View n) (enter leave : Border n) :
    (view.pushBorders enter leave).bits ≤ view.bits + enter.slots + leave.slots := by
  have size (reverse : Bool) (seed : Border n) : (view.closeSeed reverse seed).slots ≤ seed.slots := by
    cases seed with
    | zero => exact Nat.le_refl _
    | bits raw => exact Border.slots_le _
  have left := size false enter
  have right := size true leave
  rw [pushBorders,joinBorders_bits]
  omega

@[simp] theorem View.pushBorders_zero_bits (view : View n) :
    (view.pushBorders .zero .zero).bits = view.bits := by simp [pushBorders,joinBorders_bits,closeSeed,Border.slots]

end CVLab.FiniteReachability
