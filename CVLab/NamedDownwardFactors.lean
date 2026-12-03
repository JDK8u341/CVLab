import CVLab.FiniteBoard

namespace CVLab.NamedDownwardFactors

def fixed (s : Fin 3) : Option Bool :=
  if s.val = 0 then none else some (s.val = 2)

def allows (s : Fin 3) (b : Bool) : Bool := (fixed s).all (· == b)

theorem fixed_distinct (a b : Fin 3) (h : ∀ v, allows a v = allows b v) : a = b := by
  have u := h false
  have v := h true
  clear h
  revert u v
  decide +revert

abbrev Name (n m : Nat) := Fin n ⊕ Fin m
abbrev Band (n m : Nat) := Name n m → Bool → Bool
abbrev Word (n m : Nat) := Name n m → Fin 3

/-- Each private Boolean belongs to one factor. The same shared Boolean may
    appear at any number of ports, including both endpoints of a factor. -/
structure System (n m : Nat) where
  ends : Fin m → Fin n × Fin n
  rule : Fin m → Bool → Bool → Bool → Bool
  lower : ∀ j x y a x' y', (x' = true → x = true) → (y' = true → y = true) →
    rule j x y a = true → rule j x' y' a = true

def Accepts (s : System n m) (p : Band n m) (w : Name n m → Bool) : Prop :=
  (∀ i, p i (w i) = true) ∧ ∀ j, s.rule j (w (.inl (s.ends j).1)) (w (.inl (s.ends j).2)) (w (.inr j)) = true

def Row (s : System n m) (p : Band n m) (j : Fin m) (x y a : Bool) : Prop :=
  p (.inl (s.ends j).1) x = true ∧ p (.inl (s.ends j).2) y = true ∧ p (.inr j) a = true ∧
    ((s.ends j).1 = (s.ends j).2 → x = y) ∧ s.rule j x y a = true

def least (p : Band n m) (i : Fin n) := !p (.inl i) false

private theorem least_le (p : Band n m) (i : Fin n) (v : Bool) (ok : p (.inl i) v = true)
    (yes : least p i = true) : v = true := by
  cases v <;> simp_all [least]

private def sideOK (s : System n m) (p : Band n m) (j : Fin m) (a : Bool) :=
  p (.inr j) a && s.rule j (least p (s.ends j).1) (least p (s.ends j).2) a

/-- One least shared assignment and a separate private choice at each factor. -/
def choose (s : System n m) (p : Band n m) : Name n m → Bool :=
  Sum.elim (least p) (fun j => !sideOK s p j false)

def feasible (s : System n m) (p : Band n m) : Bool :=
  (List.finRange n).all (fun i => p (.inl i) (least p i)) &&
  (List.finRange m).all (fun j => sideOK s p j false || sideOK s p j true)

private theorem pickBool (f : Bool → Bool) : f (!f false) = true ↔ ∃ b, f b = true := by
  cases h : f false <;> cases g : f true <;> simp [h,g,Bool.exists_bool]

theorem feasible_choose (s : System n m) (p : Band n m) :
    feasible s p = true ↔ Accepts s p (choose s p) := by
  simp only [feasible,Bool.and_eq_true,List.all_eq_true]
  have mem {k} (i : Fin k) := CVLab.mem_finRange i
  have side (j : Fin m) : (sideOK s p j false || sideOK s p j true) = true ↔
      sideOK s p j (choose s p (.inr j)) = true := by
    change _ ↔ sideOK s p j (!(sideOK s p j false)) = true
    rw [pickBool]
    simp [Bool.exists_bool]
  constructor
  · intro ⟨vertices,edges⟩
    have ok (j : Fin m) := Bool.and_eq_true_iff.mp ((side j).mp (edges j (mem j)))
    exact ⟨fun i => by cases i with | inl v => exact vertices v (mem v) | inr j => exact (ok j).1,
      fun j => (ok j).2⟩
  · rintro ⟨names,rules⟩
    exact ⟨fun i _ => names (.inl i),fun j _ => (side j).mpr (Bool.and_eq_true_iff.mpr ⟨names (.inr j),rules j⟩)⟩

theorem local_exact (s : System n m) (p : Band n m) :
    feasible s p = true ↔ (∀ i : Fin n, ∃ b, p (.inl i) b = true) ∧
      ∀ j, ∃ x y a, Row s p j x y a := by
  constructor
  · intro good
    let w := choose s p
    have ⟨domains,rules⟩ := (feasible_choose s p).mp good
    exact ⟨fun _ => ⟨_,domains _⟩,fun j => ⟨_,_,_,domains _,domains _,domains _,fun eq =>
      congrArg (fun i => w (.inl i)) eq,rules j⟩⟩
  · rintro ⟨names,rows⟩
    apply Bool.and_eq_true_iff.mpr
    refine ⟨List.all_eq_true.mpr fun i _ => (pickBool (p (.inl i))).mpr (names i),List.all_eq_true.mpr fun j _ => ?_⟩
    obtain ⟨x,y,a,hx,hy,ha,_,ok⟩ := rows j
    have down := s.lower j x y a _ _ (least_le _ _ _ hx) (least_le _ _ _ hy) ok
    have hit : sideOK s p j a = true := Bool.and_eq_true_iff.mpr ⟨ha,down⟩
    cases a <;> simp [hit]

theorem feasible_exact (s : System n m) (p : Band n m) :
    feasible s p = true ↔ ∃ w, Accepts s p w := by
  refine ⟨fun ok => ⟨_,(feasible_choose ..).mp ok⟩,?_⟩
  rintro ⟨w,domains,rules⟩
  exact (local_exact ..).mpr ⟨fun i => ⟨_,domains _⟩,fun j => ⟨_,_,_,domains _,domains _,domains _,
    fun eq => congrArg (fun i => w (.inl i)) eq,rules j⟩⟩

def pin (p : Band n m) (i : Name n m) (b : Bool) : Band n m :=
  fun j a => p j a && (decide (j ≠ i) || a == b)

theorem pin_exact (s : System n m) (p : Band n m) (i : Name n m) (b : Bool) (w : Name n m → Bool) :
    Accepts s (pin p i b) w ↔ Accepts s p w ∧ w i = b := by
  constructor
  · rintro ⟨h,ok⟩
    exact ⟨⟨fun j => (Bool.and_eq_true_iff.mp (h j)).1,ok⟩,by simpa [pin] using (Bool.and_eq_true_iff.mp (h i)).2⟩
  · rintro ⟨⟨h,ok⟩,hit⟩
    refine ⟨fun j => Bool.and_eq_true_iff.mpr ⟨h j,?_⟩,ok⟩
    by_cases eq : j = i <;> simp [eq,hit]

def room (p : Word n m) : Band n m := fun i => allows (p i)

def fullDigit (a b : Bool) : Fin 3 := if a then (if b then 0 else 1) else 2

private theorem fullDigit_exact (a b v : Bool) (someBit : a || b) :
    allows (fullDigit a b) v = (if v then b else a) := by decide +revert

/-- Exactly the local rows must supply both projections of every permitted bit.
    The loop identity is tested before a row can supply a projection. -/
def Tight (s : System n m) (p : Word n m) : Prop :=
  ∀ j, (∀ b, room p (.inl (s.ends j).1) b = true → ∃ y a, Row s (room p) j b y a) ∧
       (∀ b, room p (.inl (s.ends j).2) b = true → ∃ x a, Row s (room p) j x b a) ∧
       (∀ b, room p (.inr j) b = true → ∃ x y, Row s (room p) j x y b)

private def first (d : Fin 3) := d.val == 2
private theorem first_ok (d : Fin 3) : allows d (first d) = true := by decide +revert

theorem tight_exact (s : System n m) (p : Word n m) : Tight s p ↔
    ∀ i b, room p i b = true → ∃ w, Accepts s (room p) w ∧ w i = b := by
  constructor
  · intro localRows i b permitted
    suffices ok : feasible s (pin (room p) i b) = true by
      obtain ⟨w,valid⟩ := (feasible_exact ..).mp ok
      exact ⟨w,(pin_exact ..).mp valid⟩
    apply (local_exact ..).mpr
    constructor
    · intro v
      by_cases eq : Sum.inl v = i
      · exact ⟨b,by simp [pin,eq,permitted]⟩
      · exact ⟨_,by simpa [pin,eq,room] using first_ok (p (.inl v))⟩
    · intro j
      let u := (s.ends j).1
      let v := (s.ends j).2
      have lift (x y a : Bool) (row : Row s (room p) j x y a)
          (hu : Sum.inl u = i → x = b) (hv : Sum.inl v = i → y = b) (ha : Sum.inr j = i → a = b) :
          ∃ x y a, Row s (pin (room p) i b) j x y a := by
        refine ⟨x,y,a,?_,?_,?_,row.2.2.2⟩
        · change pin (room p) i b (.inl u) x = true
          by_cases e : Sum.inl u = i <;> simp_all [pin,show room p (.inl u) x = true from row.1]
        · change pin (room p) i b (.inl v) y = true
          by_cases e : Sum.inl v = i <;> simp_all [pin,show room p (.inl v) y = true from row.2.1]
        · by_cases e : Sum.inr j = i <;> simp_all [pin,row.2.2.1]
      by_cases hu : Sum.inl u = i
      · obtain ⟨y,a,row⟩ := (localRows j).1 b (hu.symm ▸ permitted)
        exact lift b y a row (fun _ => rfl) (fun hv => (row.2.2.2.1 (Sum.inl.inj (hu.trans hv.symm))).symm)
          (fun ha => nomatch hu.trans ha.symm)
      by_cases hv : Sum.inl v = i
      · obtain ⟨x,a,row⟩ := (localRows j).2.1 b (hv.symm ▸ permitted)
        exact lift x b a row (fun h => (hu h).elim) (fun _ => rfl) (fun ha => nomatch hv.trans ha.symm)
      by_cases ha : Sum.inr j = i
      · obtain ⟨x,y,row⟩ := (localRows j).2.2 b (ha.symm ▸ permitted)
        exact lift x y b row (fun h => (hu h).elim) (fun h => (hv h).elim) (fun _ => rfl)
      · obtain ⟨x,y,row⟩ := (localRows j).2.2 _ (first_ok _)
        exact lift x y _ row (fun h => (hu h).elim) (fun h => (hv h).elim) (fun h => (ha h).elim)
  · intro complete j
    have get {i b} (h : room p i b = true) := complete i b h
    have row {w} (h : Accepts s (room p) w) :
        Row s (room p) j (w (.inl (s.ends j).1)) (w (.inl (s.ends j).2)) (w (.inr j)) :=
      ⟨h.1 _,h.1 _,h.1 _,fun eq => congrArg (fun v => w (.inl v)) eq,h.2 j⟩
    refine ⟨fun b h => ?_,fun b h => ?_,fun b h => ?_⟩
    all_goals obtain ⟨w,ok,hit⟩ := get h
    · exact ⟨_,_,hit ▸ row ok⟩
    · exact ⟨_,_,hit ▸ row ok⟩
    · exact ⟨_,_,hit ▸ row ok⟩

private def reachable (s : System n m) (p : Band n m) (i : Name n m) (b : Bool) :=
  feasible s (pin p i b)

private theorem reachable_exact (s : System n m) (p : Band n m) (i : Name n m) (b : Bool) :
    reachable s p i b = true ↔ ∃ w, Accepts s p w ∧ w i = b :=
  (feasible_exact ..).trans (exists_congr (pin_exact s p i b))

private def projected (s : System n m) (p : Band n m) (i : Name n m) :=
  fullDigit (reachable s p i false) (reachable s p i true)

private theorem projected_exact (s : System n m) (p : Band n m) (ok : feasible s p = true) (i : Name n m) (b : Bool) :
    room (projected s p) i b = true ↔ ∃ w, Accepts s p w ∧ w i = b := by
  obtain ⟨w,h⟩ := (feasible_exact ..).mp ok
  have someBit := (reachable_exact s p i (w i)).mpr ⟨w,h,rfl⟩
  have nonempty : reachable s p i false || reachable s p i true := by
    cases eq : w i <;> simp_all
  simp only [room,projected,fullDigit_exact _ _ _ nonempty]
  cases b <;> exact reachable_exact ..

private theorem projected_models (s : System n m) (p : Band n m) (ok : feasible s p = true) (w : Name n m → Bool) :
    Accepts s (room (projected s p)) w ↔ Accepts s p w := by
  constructor
  · rintro ⟨h,rules⟩
    refine ⟨fun i => ?_,rules⟩
    obtain ⟨other,model,eq⟩ := (projected_exact s p ok i _).mp (h i)
    simpa [eq] using model.1 i
  · intro h
    exact ⟨fun i => (projected_exact s p ok i _).mpr ⟨w,h,rfl⟩,h.2⟩

private def edgeOK (s : System n m) (p : Band n m) (j : Fin m) := sideOK s p j false || sideOK s p j true

private theorem edges_ok (s : System n m) (p : Band n m) (good : feasible s p = true) (j : Fin m) :
    edgeOK s p j = true :=
  List.all_eq_true.mp (Bool.and_eq_true_iff.mp good).2 j (mem_finRange j)

private theorem vertex_false (s : System n m) (p : Band n m) (good : feasible s p = true) (i : Fin n) :
    reachable s p (.inl i) false = p (.inl i) false := by
  apply Bool.eq_iff_iff.mpr
  rw [reachable_exact]
  constructor
  · rintro ⟨w,h,eq⟩
    simpa [eq] using h.1 (.inl i)
  · intro low
    exact ⟨_,(feasible_choose ..).mp good,by simp [choose,least,low]⟩

private theorem private_bit (s : System n m) (p : Band n m) (good : feasible s p = true) (j : Fin m) (b : Bool) :
    reachable s p (.inr j) b = sideOK s p j b := by
  apply Bool.eq_iff_iff.mpr
  rw [reachable_exact]
  constructor
  · rintro ⟨w,ok,hit⟩
    rw [← hit]
    exact Bool.and_eq_true_iff.mpr ⟨ok.1 _,s.lower j _ _ _ _ _ (least_le _ _ _ (ok.1 _))
      (least_le _ _ _ (ok.1 _)) (ok.2 j)⟩
  · intro valid
    let w := choose s p
    have base := (feasible_choose s p).mp good
    let v : Name n m → Bool := fun k => if k = .inr j then b else w k
    refine ⟨v,⟨fun k => ?_,fun k => ?_⟩,by simp [v]⟩
    · by_cases eq : k = .inr j
      · subst k; simpa only [v,if_pos rfl] using (Bool.and_eq_true_iff.mp valid).1
      · simpa only [v,if_neg eq] using base.1 k
    · by_cases eq : k = j
      · subst k; simpa [v,w,choose] using (Bool.and_eq_true_iff.mp valid).2
      · simpa [v,w,eq] using base.2 k

private theorem vertex_true (s : System n m) (p : Band n m) (good : feasible s p = true) (i : Fin n) :
    reachable s p (.inl i) true = (p (.inl i) true &&
      (List.finRange m).all fun j => edgeOK s (pin p (.inl i) true) j) := by
  apply Bool.eq_iff_iff.mpr
  simp only [reachable,feasible,Bool.and_eq_true,List.all_eq_true]
  apply and_congr_left
  intro _
  constructor
  · intro h
    simpa [pin,least] using h i (mem_finRange i)
  · intro allowed v _
    by_cases eq : v = i
    · subst v; simp [least,pin,allowed]
    · have real := List.all_eq_true.mp (Bool.and_eq_true_iff.mp good).1 v (mem_finRange v)
      simpa [pin,least,eq] using real

private def strike (mask : Vector Bool n) (i : Fin n) (keep : Bool) :=
  if keep then mask else mask.set i.val false i.isLt

private theorem strike_get (mask : Vector Bool n) (i v : Fin n) (keep : Bool) :
    (strike mask i keep).get v = (mask.get v && (decide (v ≠ i) || keep)) := by
  cases keep <;> by_cases eq : v = i
  all_goals first | subst v; simp [strike,Vector.get] | simp [strike,Vector.get,Vector.getElem_set,eq,Fin.ext_iff,Ne.symm (fun h => eq (Fin.ext h))]

private def screenEdge (s : System n m) (p : Band n m) (mask : Vector Bool n) (j : Fin m) :=
  let (u,v) := s.ends j
  strike (strike mask u (edgeOK s (pin p (.inl u) true) j)) v (edgeOK s (pin p (.inl v) true) j)

private theorem screen_get (s : System n m) (p : Band n m) (good : feasible s p = true)
    (mask : Vector Bool n) (j : Fin m) (i : Fin n) :
    (screenEdge s p mask j).get i = (mask.get i && edgeOK s (pin p (.inl i) true) j) := by
  by_cases u : i = (s.ends j).1 <;> by_cases v : i = (s.ends j).2
  · simp [screenEdge,strike_get,← u,← v,Bool.and_assoc]
  · simp [screenEdge,strike_get,← u,v]
  · simp [screenEdge,strike_get,← v,u]
  · have same : edgeOK s (pin p (.inl i) true) j = edgeOK s p j := by
      simp [edgeOK,sideOK,pin,least,Ne.symm u,Ne.symm v]
    simp [screenEdge,strike_get,u,v,same,edges_ok s p good]

private theorem screen_fold (s : System n m) (p : Band n m) (good : feasible s p = true)
    (js : List (Fin m)) (mask : Vector Bool n) (i : Fin n) :
    (js.foldl (screenEdge s p) mask).get i =
      (mask.get i && js.all (fun j => edgeOK s (pin p (.inl i) true) j)) := by
  induction js generalizing mask with
  | nil => simp
  | cons j js ih => simp only [List.foldl_cons,ih,screen_get s p good,List.all_cons,Bool.and_assoc]

/-- Visit the two incidences of each factor to screen shared true bits.
    Private projections only need the two rows at the least shared assignment. -/
private def screened (s : System n m) (p : Band n m) : Vector (Fin 3) n × Vector (Fin 3) m :=
  let hi := (List.finRange m).foldl (screenEdge s p) (Vector.ofFn fun i => p (.inl i) true)
  (Vector.ofFn fun i => fullDigit (p (.inl i) false) (hi.get i),
   Vector.ofFn fun j => fullDigit (sideOK s p j false) (sideOK s p j true))

def readTables (tables : Vector α n × Vector α m) : Name n m → α := Sum.elim tables.1.get tables.2.get

private theorem screened_eq (s : System n m) (p : Band n m) (ok : feasible s p = true) :
    readTables (screened s p) = projected s p := by
  have get {k} (f : Fin k → Fin 3) (v : Fin k) : (Vector.ofFn f).get v = f v := Vector.getElem_ofFn v.isLt
  funext i
  cases i with
  | inl v =>
    simp only [readTables,screened,projected,Sum.elim_inl,get,screen_fold s p ok,vertex_false s p ok,vertex_true s p ok]
    rw [show (Vector.ofFn (fun i => p (.inl i) true)).get v = _ from Vector.getElem_ofFn v.isLt]
  | inr j => simp only [readTables,screened,projected,Sum.elim_inr,get,private_bit s p ok]

abbrev Normal (s : System n m) := {p : Word n m // Tight s p}
abbrev Residual (s : System n m) := Option (Normal s)

def Fits (s : System n m) (w : Name n m → Bool) : Residual s → Prop
  | none => False
  | some p => Accepts s (room p.val) w

def tables (p : Name n m → α) : Vector α n × Vector α m :=
  (Vector.ofFn fun i => p (.inl i),Vector.ofFn fun j => p (.inr j))

theorem readTables_tables (p : Name n m → α) : readTables (tables p) = p := by
  funext i
  cases i with
  | inl i => exact Vector.getElem_ofFn i.isLt
  | inr j => exact Vector.getElem_ofFn j.isLt

/-- Compile all marginal answers once, retaining direct indexed access. -/
def normalize (s : System n m) (p : Band n m) : Residual s :=
  if ok : feasible s p then
    let result := screened s p
    some ⟨readTables result,by
      rw [show readTables result = projected s p from screened_eq s p ok, tight_exact]
      intro i b yes
      obtain ⟨w,h,hit⟩ := (projected_exact s p ok i b).mp yes
      exact ⟨w,(projected_models s p ok w).mpr h,hit⟩⟩
  else none

theorem normalize_exact (s : System n m) (p : Band n m) (w : Name n m → Bool) :
    Fits s w (normalize s p) ↔ Accepts s p w := by
  unfold normalize
  split
  · rename_i ok
    simp only [Fits,screened_eq s p ok]
    exact projected_models s p ok w
  · rename_i no
    exact ⟨False.elim,fun h => no ((feasible_exact ..).mpr ⟨w,h⟩)⟩

def response {s : System n m} (r : Residual s) (i : Name n m) (b : Bool) :=
  match r with
  | none => false
  | some p => room p.val i b

theorem response_exact {s : System n m} (r : Residual s) (i : Name n m) (b : Bool) :
    response r i b = true ↔ ∃ w, Fits s w r ∧ w i = b := by
  cases r with
  | none => simp [response,Fits]
  | some p =>
    refine ⟨(tight_exact ..).mp p.property i b,?_⟩
    rintro ⟨w,h,eq⟩
    simpa [eq] using h.1 i

theorem response_injective {s : System n m} (i₀ : Name n m) (a b : Residual s) (eq : response a = response b) :
    a = b := by
  cases a <;> cases b
  · rfl
  · rename_i p
    have impossible := congrFun (congrFun eq i₀) (first (p.val i₀))
    simp [response,room,first_ok] at impossible
  · rename_i p
    have impossible := congrFun (congrFun eq i₀) (first (p.val i₀))
    simp [response,room,first_ok] at impossible
  · apply congrArg some
    apply Subtype.ext
    exact funext fun i => fixed_distinct _ _ (fun b => congrFun (congrFun eq i) b)

namespace Limits
/-- Removing downward closure admits a directed odd cycle of disequalities.
    Every value at either endpoint or at the private bit has a supporting row. -/
private def cycle : Fin 3 → Fin 3 × Fin 3 := (#v[(0,1),(1,2),(2,0)] : Vector (Fin 3 × Fin 3) 3).get

private def localSupport (i : Fin 3) (b : Bool) : Prop :=
  ∃ x y z : Bool, x ≠ y ∧ ((#v[x,y,z]).get i = b)

theorem odd_cycle : (∀ i b, localSupport i b) ∧
    ¬ ∃ sharedBits : Fin 3 → Bool, ∀ j, sharedBits (cycle j).1 ≠ sharedBits (cycle j).2 := by
  constructor
  · simp only [localSupport,Bool.exists_bool]
    decide
  · rintro ⟨v,h⟩
    have h₀ : v 0 ≠ v 1 := h 0
    have h₁ : v 1 ≠ v 2 := h 1
    have h₂ : v 2 ≠ v 0 := h 2
    cases a : v 0 <;> cases b : v 1 <;> cases c : v 2 <;> simp_all

/-- Independent private names are essential even for downward-closed rules.
    If these two names are identified, the first factor requires low and the
    second requires high. -/
theorem shared_auxiliary_conflict :
    ((∃ a : Bool, a = false) ∧ (∃ a : Bool, a = true)) ∧
      ¬ ∃ a : Bool, a = false ∧ a = true := by decide

end Limits

end CVLab.NamedDownwardFactors
