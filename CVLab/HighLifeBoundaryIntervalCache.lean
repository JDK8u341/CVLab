import CVLab.HighLifeBoundaryHistory

namespace CVLab.HighLifeRowBlocks.Clause.BoundaryRectangles

variable {k w : Nat}
variable {base : ClosedView k} {classify : Fin k → Nat}

/-- A saved directory uses local ordinals relative to a fixed start in the original history. -/
private structure SavedInterval (p : ClassDirectory.History base classify w) (start : Nat)
    (saved : Sigma (ClassDirectory base classify)) : Prop where
  within : start+saved.1 ≤ w
  exact : ∀ (i : Fin saved.1) (bound : start+i.val < w),
    saved.2.index.edges.get i = p.current.index.edges.get ⟨start+i.val,bound⟩

/-- Each retained start has one certified local directory for an already compiled initial interval. -/
structure ClassDirectory.History.Session (p : History base classify w) where
  private table : Std.TreeMap Nat (Sigma (ClassDirectory base classify))
  private sound : ∀ start saved, table[start]? = some saved → SavedInterval p start saved

def ClassDirectory.History.Session.empty (p : History base classify w) : p.Session :=
  ⟨∅,by intro start saved found; simp at found⟩

def ClassDirectory.History.Session.size {p : History base classify w} (session : p.Session) : Nat :=
  session.table.size

/-- Read the available interval length at this start, without compiling another interval. -/
def ClassDirectory.History.Session.retainedWidth {p : History base classify w} (session : p.Session)
    (start : Nat) : Option Nat :=
  session.table[start]?.map Sigma.fst

private def ClassDirectory.History.Session.lookup {p : History base classify w} (session : p.Session)
    (start : Nat) : Option {saved : Sigma (ClassDirectory base classify) // SavedInterval p start saved} :=
  match found : session.table[start]? with
  | some saved => some ⟨saved,session.sound start saved found⟩
  | none => none

private theorem ClassDirectory.History.Session.retainedWidth_lookup {p : History base classify w}
    (session : p.Session) (start : Nat) :
    session.retainedWidth start = (session.lookup start).map (fun saved => saved.val.1) := by
  unfold retainedWidth lookup
  split <;> rename_i found <;> simp [found]

/-- Appending preserves each old interval and shares the entire cache table. -/
def ClassDirectory.History.Session.advance {p : History base classify w} (session : p.Session)
    (stays : base.PreservesClasses classify) (edge : Edge k) : (p.push stays edge).Session :=
  ⟨session.table,fun start saved found => by
    have old := session.sound start saved found
    refine ⟨Nat.le_trans old.within (Nat.le_succ _),?_⟩
    intro i _
    have bound : start+i.val < w := by have member := i.isLt; have fits := old.within; omega
    exact (old.exact i bound).trans (p.current.push_old stays edge ⟨start+i.val,bound⟩).symm⟩

@[simp] theorem ClassDirectory.History.Session.advance_size {p : History base classify w} (session : p.Session)
    (stays : base.PreservesClasses classify) (edge : Edge k) :
    (session.advance stays edge).size = session.size := rfl

@[simp] theorem ClassDirectory.History.Session.advance_retainedWidth {p : History base classify w} (session : p.Session)
    (stays : base.PreservesClasses classify) (edge : Edge k) (start : Nat) :
    (session.advance stays edge).retainedWidth start = session.retainedWidth start := rfl

private def ClassDirectory.History.Session.record {p : History base classify w} (session : p.Session)
    (start : Nat) (saved : Sigma (ClassDirectory base classify)) (fit : SavedInterval p start saved) : p.Session :=
  ⟨session.table.insert start saved,fun key entry found => by
    rw [Std.TreeMap.getElem?_insert] at found
    split at found
    · rename_i compare
      have same : start = key := Std.compare_eq_iff_eq.mp compare
      subst key
      cases Option.some.inj found
      exact fit
    · exact session.sound key entry found⟩

private theorem ClassDirectory.History.Session.record_retainedWidth {p : History base classify w}
    (session : p.Session) (start : Nat) (saved : Sigma (ClassDirectory base classify))
    (fit : SavedInterval p start saved) (key : Nat) :
    (session.record start saved fit).retainedWidth key =
      if start = key then some saved.1 else session.retainedWidth key := by
  simp [record,retainedWidth,Std.TreeMap.getElem?_insert,Std.compare_eq_iff_eq]
  split <;> rfl

/-- Release one retained interval. Earlier snapshots still own their old table. -/
def ClassDirectory.History.Session.drop {p : History base classify w} (session : p.Session)
    (start : Nat) : p.Session :=
  ⟨session.table.erase start,fun key entry found => by
    rw [Std.TreeMap.getElem?_erase] at found
    split at found
    · contradiction
    · exact session.sound key entry found⟩

@[simp] theorem ClassDirectory.History.Session.drop_retainedWidth {p : History base classify w} (session : p.Session)
    (start : Nat) : (session.drop start).retainedWidth start = none := by
  simp [drop,retainedWidth]

theorem ClassDirectory.History.Session.size_le {p : History base classify w} (session : p.Session) :
    session.size ≤ w+1 := by
  have distinct : session.table.keys.Nodup := Std.TreeMap.distinct_keys.imp fun different same =>
    different (Std.compare_eq_iff_eq.mpr same)
  have covers (a : Nat) (member : a ∈ session.table.keys) : a ∈ List.range (w+1) := by
    have present := Std.TreeMap.mem_keys.mp member
    obtain ⟨saved,found⟩ := Option.isSome_iff_exists.mp (Std.TreeMap.mem_iff_isSome_getElem?.mp present)
    have bound := (session.sound a saved found).within
    exact List.mem_range.mpr (by omega)
  simpa [size] using CVLab.nodup_length_of_subset session.table.keys (List.range (w+1)) distinct covers

structure ClassDirectory.History.Session.Access {p : History base classify w}
    (session : p.Session) (cut : Fin (w+1)) (memo : BridgeMemo base) where
  parts : Cut p.current cut memo
  next : p.Session
  reused : Nat
  reused_exact : reused = (session.retainedWidth cut.val).getD 0
  bounded : reused ≤ w-cut.val
  savedWidth : next.retainedWidth cut.val = some (w-cut.val)
  sameAtOther : ∀ key, key ≠ cut.val → next.retainedWidth key = session.retainedWidth key
  completeHit : session.retainedWidth cut.val = some (w-cut.val) →
    parts.suffix.reads = 0 ∧ parts.suffix.scheduled = 0 ∧ parts.suffix.next = memo ∧ next = session

/-- Length of the still uncompiled portion of this suffix. -/
def ClassDirectory.History.Session.Access.appends {p : History base classify w}
    {session : p.Session} {cut : Fin (w+1)} {memo : BridgeMemo base}
    (access : session.Access cut memo) : Nat :=
  w-cut.val-access.reused

private theorem fitted_suffix {p : ClassDirectory.History base classify w} (cut : Fin (w+1))
    (suffix : ClassDirectory.Replay classify (ClassDirectory.History.suffixEdges p.current cut) memo) :
    SavedInterval p cut.val ⟨w-cut.val,suffix.directory⟩ := by
  refine ⟨?_,?_⟩
  · change cut.val+(w-cut.val) ≤ w
    have bound := cut.isLt
    omega
  · intro i _
    exact suffix.exact i

/-- Keep an aligned interval at its original start. Resume its construction only at the
first missing ordinal. A complete entry shares both its directory and the cache table. -/
def ClassDirectory.History.Session.cutAt {p : History base classify w} (session : p.Session)
    (cut : Fin (w+1)) (stays : base.PreservesClasses classify) (memo : BridgeMemo base) :
    session.Access cut memo :=
  match found : session.lookup cut.val with
  | none =>
    let parts := p.cutAt cut stays memo
    let next := session.record cut.val ⟨w-cut.val,parts.suffix.directory⟩ (fitted_suffix cut parts.suffix)
    have absent : session.retainedWidth cut.val = none := by rw [session.retainedWidth_lookup,found]; rfl
    ⟨parts,next,0,by simp [absent],Nat.zero_le _,
      by simp [next,record_retainedWidth],
      fun key different => by simp [next,record_retainedWidth,Ne.symm different],
      fun complete => by rw [absent] at complete; contradiction⟩
  | some saved =>
    have fits : saved.val.1 ≤ w-cut.val := by have bound := saved.property.within; omega
    have present : session.retainedWidth cut.val = some saved.val.1 := by
      rw [session.retainedWidth_lookup,found]
      rfl
    let suffix := ClassDirectory.replayAfter (suffixEdges p.current cut) stays memo saved.val.2 fits
      (fun i => saved.property.exact i _)
    let next := if saved.val.1 = w-cut.val then session
      else session.record cut.val ⟨w-cut.val,suffix.directory⟩ (fitted_suffix cut suffix)
    ⟨⟨p.atPrefix cut,suffix,fun i _ => p.prefix_edge cut i⟩,next,saved.val.1,by simp [present],fits,
      by
        unfold next
        split
        · rename_i full
          exact present.trans (congrArg some full)
        · simp [record_retainedWidth],
      fun key different => by unfold next; split <;> simp [record_retainedWidth,Ne.symm different],
      fun complete => by
        have full := Option.some.inj (present.symm.trans complete)
        have zero := ClassDirectory.replayAfter_complete (suffixEdges p.current cut) stays memo saved.val.2 fits
          (fun i => saved.property.exact i _) full
        exact ⟨zero.2.2.1,zero.2.2.2,zero.2.1,by simp [next,full]⟩⟩

theorem ClassDirectory.History.Session.Access.appends_eq_zero {p : History base classify w}
    {session : p.Session} {cut : Fin (w+1)} {memo : BridgeMemo base} (access : session.Access cut memo)
    (full : session.retainedWidth cut.val = some (w-cut.val)) : access.appends = 0 := by
  simp [appends,access.reused_exact,full]

/-- A current interval survives the next append with exactly one edge still to replay. -/
theorem ClassDirectory.History.Session.advance_appends_one {p : History base classify w} (session : p.Session)
    (stays : base.PreservesClasses classify) (edge : Edge k) (cut : Fin (w+1)) (memo : BridgeMemo base)
    (full : session.retainedWidth cut.val = some (w-cut.val)) :
    ((session.advance stays edge).cutAt cut.castSucc stays memo).appends = 1 := by
  let access := (session.advance stays edge).cutAt cut.castSucc stays memo
  have reused := access.reused_exact
  change access.reused = ((session.advance stays edge).retainedWidth cut.val).getD 0 at reused
  rw [advance_retainedWidth,full] at reused
  simp only [Option.getD_some] at reused
  change w+1-cut.val-access.reused = 1
  have bound := cut.isLt
  omega

end CVLab.HighLifeRowBlocks.Clause.BoundaryRectangles
