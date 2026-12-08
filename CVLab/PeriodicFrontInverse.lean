import CVLab.PeriodicFrontProgram

namespace CVLab.PeriodicColumns.FrontInverse

/-- A reading at absolute age on either outer moving line of a single
periodic seed row. The column is an ordinary planar coordinate. -/
structure Reading where
  column : Int
  age : Nat
  live : Bool
  upper : Bool := false

def Reading.site (origin : Int) (q : Reading) : Point :=
  (q.column,if q.upper then origin+q.age else origin-q.age)

/-- A non-wrapping half-open interval of natural addresses. -/
structure Span where
  lo : Nat
  hi : Nat

def Span.has (span : Span) (i : Nat) : Prop :=
  span.lo ≤ i ∧ i < span.hi

def cyclicSpans (start : Fin (p+1)) (width : Nat) : List Span :=
  let stop := start.val + min (p+1) width
  if stop ≤ p+1 then [⟨start.val,stop⟩] else [⟨0,stop-(p+1)⟩,⟨start.val,p+1⟩]

private theorem span_bounds (start : Fin (p+1)) (width : Nat) (s : Span)
    (listed : s ∈ cyclicSpans start width) : s.hi ≤ p+1 := by
  have fits := start.isLt
  have short := Nat.min_le_left (p+1) width
  simp only [cyclicSpans] at listed
  split at listed
  · rename_i within
    simp only [List.mem_singleton] at listed
    subst s
    exact within
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
    rcases listed with rfl | rfl
    · dsimp only
      omega
    · exact Nat.le_refl _

private theorem translate_val (start : Fin (p+1)) (j : Nat) (inside : j < p+1) :
    (translate p start j).val = if start.val+j < p+1 then start.val+j else start.val+j-(p+1) := by
  have starts := start.isLt
  have value := residue_value p ((start.val : Int)+(j : Int))
  rw [← Int.natCast_add,← Int.ofNat_emod] at value
  unfold translate
  rw [← Int.natCast_add,Int.ofNat.inj value]
  split
  · exact Nat.mod_eq_of_lt (by assumption)
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]

private theorem in_spans (start : Fin (p+1)) (width : Nat) (i : Fin (p+1)) :
    (∃ s ∈ cyclicSpans start width, s.has i.val) ↔
      ∃ j < min (p+1) width, translate p start (j : Nat) = i := by
  let length := min (p+1) width
  let stop := start.val+length
  have starts := start.isLt
  have ends := i.isLt
  have short : length ≤ p+1 := Nat.min_le_left ..
  have coord (j : Nat) (inside : j < length) :=
    translate_val start j (Nat.lt_of_lt_of_le inside short)
  change (∃ (s : Span), s ∈ (if stop ≤ p+1 then [⟨start.val,stop⟩] else [⟨0,stop-(p+1)⟩,⟨start.val,p+1⟩]) ∧
    s.has i.val) ↔ _
  by_cases within : stop ≤ p+1
  · rw [if_pos within]
    simp only [List.mem_singleton,exists_eq_left,Span.has]
    constructor
    · intro ⟨lo,hi⟩
      let j := i.val-start.val
      have room : j < length := by dsimp [j,stop] at *; omega
      have before : start.val+j < p+1 := by dsimp [j]; omega
      have value := coord j room
      rw [if_pos before] at value
      exact ⟨j,room,Fin.ext (by dsimp [j] at *; omega)⟩
    · rintro ⟨j,room,rfl⟩
      have before : start.val+j < p+1 := by dsimp [stop] at *; omega
      rw [coord j room,if_pos before]
      exact ⟨by omega,by dsimp [stop]; omega⟩
  · rw [if_neg within]
    constructor
    · rintro ⟨s,listed,inside⟩
      simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
      rcases listed with rfl | rfl
      · obtain ⟨_,hi⟩ := inside
        let j := i.val+(p+1)-start.val
        have room : j < length := by dsimp [j,stop] at *; omega
        have after : ¬start.val+j < p+1 := by dsimp [j]; omega
        have value := coord j room
        rw [if_neg after] at value
        exact ⟨j,room,Fin.ext (by dsimp [j] at *; omega)⟩
      · obtain ⟨lo,hi⟩ := inside
        let j := i.val-start.val
        have room : j < length := by dsimp [j,stop] at *; omega
        have before : start.val+j < p+1 := by dsimp [j]; omega
        have value := coord j room
        rw [if_pos before] at value
        exact ⟨j,room,Fin.ext (by dsimp [j] at *; omega)⟩
    · rintro ⟨j,room,rfl⟩
      by_cases before : start.val+j < p+1
      · refine ⟨⟨start.val,p+1⟩,by simp,?_⟩
        rw [Span.has,coord j room,if_pos before]
        dsimp only
        exact ⟨by omega,before⟩
      · refine ⟨⟨0,stop-(p+1)⟩,by simp,?_⟩
        rw [Span.has,coord j room,if_neg before]
        dsimp only
        exact ⟨by omega,by dsimp [stop]; omega⟩

def Reading.spans (p : Nat) (q : Reading) : List Span :=
  cyclicSpans (residue p (q.column-q.age)) (2*q.age+1)

/-- Residue-level dependence of a physical reading, independent of the side. -/
def Reading.Uses (p : Nat) (q : Reading) (i : Fin (p+1)) : Prop :=
  i ∈ intervalResidues p (q.column-q.age) (2*q.age+1)

theorem Reading.uses_spans (q : Reading) (i : Fin (p+1)) :
    (∃ s ∈ q.spans p, s.has i.val) ↔ q.Uses p i := by
  unfold spans Uses
  rw [in_spans,intervalResidues]
  simp only [List.mem_map]
  constructor
  · rintro ⟨j,fit,equal⟩
    exact ⟨⟨j,fit⟩,by simp [List.finRange],by simpa only [translate_residue] using equal⟩
  · rintro ⟨j,_,rfl⟩
    exact ⟨j.val,j.isLt,translate_residue ..⟩

def Fits (requests : List Reading) (row : Row p) : Prop :=
  ∀ q ∈ requests, leadingRow row q.age q.column = q.live

theorem fits_constraints (requests : List Reading) (row : Row p) :
    Fits requests row ↔
      (∀ q ∈ requests, q.live = true → ∀ i, q.Uses p i → row i = true) ∧
      (∀ q ∈ requests, q.live = false → ∃ i, q.Uses p i ∧ row i = false) := by
  constructor
  · intro fits
    constructor
    · intro q listed live
      exact List.all_eq_true.mp ((fits q listed).trans live)
    · intro q listed dead
      have has : (intervalResidues p (q.column-q.age) (2*q.age+1)).all row = false :=
        (fits q listed).trans dead
      rw [List.all_eq_false] at has
      simpa only [Reading.Uses,Bool.not_eq_true] using has
  · rintro ⟨alive,dead⟩ q listed
    cases bit : q.live with
    | true => exact List.all_eq_true.mpr (alive q listed bit)
    | false =>
      apply List.all_eq_false.mpr
      simpa only [Reading.Uses,Bool.not_eq_true] using dead q listed bit

/-- The linear pieces of the live readings, ordered by their left endpoints. -/
def blocked (p : Nat) (requests : List Reading) : List Span :=
  ((requests.filter Reading.live).flatMap (Reading.spans p)).mergeSort (fun a b => decide (a.lo ≤ b.lo))

theorem blocked_ordered (p : Nat) (requests : List Reading) :
    (blocked p requests).Pairwise (fun a b => a.lo ≤ b.lo) := by
  unfold blocked
  exact (List.sorted_mergeSort (le := fun a b : Span => decide (a.lo ≤ b.lo))
    (fun _ _ _ => by simp; omega) (fun _ _ => by simp; omega) _).imp of_decide_eq_true

def Permitted (p : Nat) (requests : List Reading) (i : Fin (p+1)) : Prop :=
  ∀ q ∈ requests, q.live = true → ¬q.Uses p i

theorem not_blocked (requests : List Reading) (i : Fin (p+1)) :
    (∀ s ∈ blocked p requests, ¬ s.has i.val) ↔ Permitted p requests i := by
  simp only [blocked,List.mem_mergeSort,List.mem_flatMap,List.mem_filter]
  constructor
  · intro free q listed live inside
    obtain ⟨s,found,uses⟩ := q.uses_spans i |>.mpr inside
    exact free s ⟨q,⟨listed,live⟩,found⟩ uses
  · rintro free s ⟨q,⟨listed,live⟩,found⟩ inside
    exact free q listed live ((q.uses_spans i).mp ⟨s,found,inside⟩)

private def Gap (blocked : List Span) (lo hi i : Nat) : Prop :=
  lo ≤ i ∧ i < hi ∧ ∀ s ∈ blocked, ¬s.has i

-- A cursor jumps across each forbidden interval at most once.
private def firstGap (hi : Nat) : List Span → Nat → Option Nat
  | [], cursor => if cursor < hi then some cursor else none
  | s::rest, cursor =>
    if hi ≤ cursor then none
    else if cursor < s.lo then some cursor
    else firstGap hi rest (max cursor s.hi)

private theorem firstGap_spec (hi : Nat) (blocked : List Span)
    (sorted : blocked.Pairwise (fun a b => a.lo ≤ b.lo)) (lo : Nat) :
    match firstGap hi blocked lo with
    | none => ∀ i, ¬Gap blocked lo hi i
    | some i => Gap blocked lo hi i ∧ ∀ j, Gap blocked lo hi j → i ≤ j := by
  induction blocked generalizing lo with
  | nil =>
    by_cases fits : lo < hi
    · simp [firstGap,fits,Gap]
      exact fun _ lower _ => lower
    · simp [firstGap,fits,Gap]
      intro i before
      omega
  | cons s rest ih =>
    obtain ⟨following,ordered⟩ := List.pairwise_cons.mp sorted
    by_cases finished : hi ≤ lo
    · rw [firstGap,if_pos finished]
      intro i found
      exact (Nat.not_lt_of_ge (Nat.le_trans finished found.1)) found.2.1
    · rw [firstGap,if_neg finished]
      by_cases before : lo < s.lo
      · rw [if_pos before]
        refine ⟨⟨Nat.le_refl _,by omega,?_⟩,fun j found => found.1⟩
        intro seg listed inside
        rcases List.mem_cons.mp listed with rfl | later
        · exact (Nat.not_le_of_gt before) inside.1
        · exact (Nat.not_le_of_gt (Nat.lt_of_lt_of_le before (following seg later))) inside.1
      · rw [if_neg before]
        have same (i : Nat) : Gap rest (max lo s.hi) hi i ↔ Gap (s::rest) lo hi i := by
          constructor
          · intro found
            refine ⟨Nat.le_trans (Nat.le_max_left ..) found.1,found.2.1,?_⟩
            intro seg listed
            rcases List.mem_cons.mp listed with rfl | later
            · exact fun h => (Nat.not_lt_of_ge (Nat.le_trans (Nat.le_max_right ..) found.1)) h.2
            · exact found.2.2 seg later
          · intro found
            refine ⟨Nat.max_le.mpr ⟨found.1,?_⟩,found.2.1,?_⟩
            · apply Nat.le_of_not_gt
              intro smaller
              exact found.2.2 s List.mem_cons_self ⟨Nat.le_trans (by omega) found.1,smaller⟩
            · exact fun seg listed => found.2.2 seg (List.mem_cons_of_mem _ listed)
        have spec := ih ordered (max lo s.hi)
        cases hit : firstGap hi rest (max lo s.hi) with
        | none => simpa only [hit,same] using spec
        | some i => simpa only [hit,same] using spec

private def pickSpan (p : Nat) (blocked : List Span) (s : Span) : Option (Fin (p+1)) := do
  let i ← firstGap s.hi blocked s.lo
  if fits : i < p+1 then some ⟨i,fits⟩ else none

private theorem pickSpan_sound (p : Nat) (blocked : List Span) (ordered : blocked.Pairwise (fun a b => a.lo ≤ b.lo))
    (s : Span) (i : Fin (p+1)) (found : pickSpan p blocked s = some i) : Gap blocked s.lo s.hi i.val := by
  obtain ⟨j,hit,typed⟩ := Option.bind_eq_some.mp found
  have spec := firstGap_spec s.hi blocked ordered s.lo
  rw [hit] at spec
  split at typed
  · cases Option.some.inj typed
    exact spec.1
  · contradiction

private theorem pickSpan_complete (p : Nat) (blocked : List Span) (ordered : blocked.Pairwise (fun a b => a.lo ≤ b.lo))
    (s : Span) (fits : s.hi ≤ p+1) (i : Nat) (possible : Gap blocked s.lo s.hi i) :
    (pickSpan p blocked s).isSome = true := by
  have spec := firstGap_spec s.hi blocked ordered s.lo
  cases hit : firstGap s.hi blocked s.lo with
  | none =>
    rw [hit] at spec
    exact (spec i possible).elim
  | some j =>
    rw [hit] at spec
    simp [pickSpan,hit,Nat.lt_of_lt_of_le spec.1.2.1 fits]

private def pick (p : Nat) (forbidden : List Span) (q : Reading) :
    Option (Fin (p+1)) :=
  (q.spans p).findSome? (pickSpan p forbidden)

private theorem pick_sound (requests : List Reading) (q : Reading) (i : Fin (p+1))
    (found : pick p (blocked p requests) q = some i) : q.Uses p i ∧ Permitted p requests i := by
  obtain ⟨s,listed,hit⟩ := List.exists_of_findSome?_eq_some found
  obtain ⟨lo,hi,free⟩ := pickSpan_sound p _ (blocked_ordered p requests) s i hit
  exact ⟨(q.uses_spans i).mp ⟨s,listed,lo,hi⟩,(not_blocked requests i).mp free⟩

private theorem pick_exact (requests : List Reading) (p : Nat) (q : Reading) :
    (pick p (blocked p requests) q).isSome = true ↔ ∃ i, q.Uses p i ∧ Permitted p requests i := by
  constructor
  · intro found
    obtain ⟨i,hit⟩ := Option.isSome_iff_exists.mp found
    exact ⟨i,pick_sound requests q i hit⟩
  · rintro ⟨i,uses,free⟩
    obtain ⟨s,listed,inside⟩ := (q.uses_spans i).mpr uses
    apply List.findSome?_isSome_iff.mpr
    exact ⟨s,listed,pickSpan_complete p _ (blocked_ordered p requests) s
      (span_bounds (residue p (q.column-q.age)) (2*q.age+1) s listed)
      i.val ⟨inside.1,inside.2,(not_blocked requests i).mpr free⟩⟩

private theorem optionMapM_spec (choose : α → Option β) (inputs : List α) :
    ((inputs.mapM choose : Option (List β))).isSome = true ↔
      ∀ q ∈ inputs, (choose q).isSome = true := by
  induction inputs with
  | nil => simp
  | cons q rest ih =>
    rw [List.mapM_cons]
    cases hit : choose q with
    | none => simp [hit]
    | some v =>
      cases later : (rest.mapM choose : Option (List β)) <;> simp_all [pure,bind,Option.bind]

private theorem optionMapM_eq (choose : α → Option β) (inputs : List α) (outputs : List β)
    (found : (inputs.mapM choose : Option (List β)) = some outputs) :
    inputs.map choose = outputs.map some := by
  induction inputs generalizing outputs with
  | nil =>
    cases Option.some.inj found
    rfl
  | cons q rest ih =>
    rw [List.mapM_cons] at found
    cases hit : choose q with
    | none => simp [hit] at found
    | some v =>
      cases later : (rest.mapM choose : Option (List β)) with
      | none => simp [hit,later,bind,Option.bind] at found
      | some tail =>
        have same : v :: tail = outputs := by simpa [hit,later,pure,bind,Option.bind] using found
        subst outputs
        rw [List.map_cons,List.map_cons,hit,ih tail later]

/-- Construct a sparse list of zero residues. Each requested dead reading
contributes one representative, and two readings may use the same zero. -/
def solve (p : Nat) (requests : List Reading) : Option (List (Fin (p+1))) :=
  let forbidden := blocked p requests
  (requests.filter fun q => !q.live).mapM (pick p forbidden)

theorem solve_possible (p : Nat) (requests : List Reading) :
    (solve p requests).isSome = true ↔
      ∀ q ∈ requests, q.live = false → ∃ i, q.Uses p i ∧ Permitted p requests i := by
  rw [solve,optionMapM_spec,List.forall_mem_filter]
  simp only [Bool.not_eq_true',pick_exact]

theorem solve_sound {p : Nat} {requests : List Reading} {holes : List (Fin (p+1))}
    (found : solve p requests = some holes) : Fits requests (SparseRow.ofZeros p holes).alive := by
  have mapEq := optionMapM_eq (pick p (blocked p requests)) (requests.filter fun q => !q.live) holes found
  apply (fits_constraints ..).mpr
  constructor
  · intro q listed live i uses
    apply (SparseRow.ofZeros_alive p holes i).mpr
    intro inHoles
    have mapped : some i ∈ holes.map some := List.mem_map.mpr ⟨i,inHoles,rfl⟩
    rw [← mapEq] at mapped
    obtain ⟨other,_,hit⟩ := List.mem_map.mp mapped
    exact (pick_sound requests other i hit).2 q listed live uses
  · intro q listed dead
    have inFilter : q ∈ requests.filter fun q => !q.live := List.mem_filter.mpr ⟨listed,by simp [dead]⟩
    have mapped := List.mem_map_of_mem (f := pick p (blocked p requests)) inFilter
    rw [mapEq] at mapped
    obtain ⟨i,inside,key⟩ := List.mem_map.mp mapped
    refine ⟨i,(pick_sound requests q i key.symm).1,?_⟩
    exact Bool.eq_false_iff.mpr (fun live => ((SparseRow.ofZeros_alive p holes i).mp live) inside)

theorem solve_size {p : Nat} {requests : List Reading} {holes : List (Fin (p+1))}
    (found : solve p requests = some holes) : holes.length = (requests.filter fun q => !q.live).length := by
  simpa only [List.length_map] using (congrArg List.length
    (optionMapM_eq (pick p (blocked p requests)) (requests.filter fun q => !q.live) holes found)).symm

theorem solve_complete (p : Nat) (requests : List Reading) :
    (solve p requests).isSome = true ↔ ∃ row : Row p, Fits requests row := by
  constructor
  · intro found
    obtain ⟨holes,hit⟩ := Option.isSome_iff_exists.mp found
    exact ⟨_,solve_sound hit⟩
  · rintro ⟨row,fit⟩
    obtain ⟨alive,dead⟩ := (fits_constraints requests row).mp fit
    apply (solve_possible p requests).mpr
    intro q listed target
    obtain ⟨i,uses,zero⟩ := dead q listed target
    exact ⟨i,uses,fun other inList live input => Bool.noConfusion ((alive other inList live i input).symm.trans zero)⟩

/-- Failure has a local obstruction: every residue of one observed dead
arc is forced live by the union of the observed live arcs. -/
theorem solve_conflict (p : Nat) (requests : List Reading) :
    solve p requests = none ↔ ∃ q ∈ requests, q.live = false ∧
      ∀ i, q.Uses p i → ∃ r ∈ requests, r.live = true ∧ r.Uses p i := by
  classical
  constructor
  · intro failed
    apply Classical.byContradiction
    intro noConflict
    have possible : (solve p requests).isSome = true := (solve_possible p requests).mpr (by
      intro q listed dead
      apply Classical.byContradiction
      intro impossible
      apply noConflict
      refine ⟨q,listed,dead,fun i uses => ?_⟩
      apply Classical.byContradiction
      intro noCover
      exact impossible ⟨i,uses,fun r found on inside => noCover ⟨r,found,on,inside⟩⟩)
    simp [failed] at possible
  · rintro ⟨q,listed,dead,covered⟩
    cases result : solve p requests with
    | none => rfl
    | some holes =>
      have possible : (solve p requests).isSome = true := by simp [result]
      obtain ⟨i,uses,free⟩ := (solve_possible p requests).mp possible q listed dead
      obtain ⟨r,found,on,inside⟩ := covered i uses
      exact (free r found on inside).elim

/-- The witness decodes over the entire plane. Its initial row is live
except at the zero residues returned by the endpoint solver. -/
def compile (p : Nat) (origin : Int) (requests : List Reading) : Option (FrontProgram p) :=
  (solve p requests).map fun holes => ⟨SparseRow.ofZeros p holes,origin,0⟩

def Holds (rule : Rule) (origin : Int) (requests : List Reading) (initial : Config) : Prop :=
  ∀ q ∈ requests, evolve rule q.age initial (q.site origin) = q.live

theorem fits_physical (rule : Rule) (supported : rule = life ∨ rule = highLife) (origin : Int)
    (requests : List Reading) (row : Row p) :
    Fits requests row ↔ Holds rule origin requests (rowSeed origin (fun x => row (residue p x))) := by
  have exactAt (q : Reading) : leadingRow row q.age q.column =
      evolve rule q.age (rowSeed origin (fun x => row (residue p x))) (q.site origin) := by
    cases side : q.upper
    · simpa [Reading.site,side] using leadingRow_exact rule supported row origin q.age q.column
    · simpa [Reading.site,side] using leadingRow_above_exact rule supported row origin q.age q.column
  simp only [Fits,Holds,exactAt]

theorem compile_sound (rule : Rule) (supported : rule = life ∨ rule = highLife) {p : Nat} {origin : Int}
    {requests : List Reading} {program : FrontProgram p} (found : compile p origin requests = some program) :
    program.origin = origin ∧ program.time = 0 ∧ Holds rule origin requests program.initial := by
  obtain ⟨holes,hit,rfl⟩ := Option.map_eq_some'.mp found
  exact ⟨rfl,rfl,(fits_physical rule supported origin requests _).mp (solve_sound hit)⟩

theorem compile_complete (rule : Rule) (supported : rule = life ∨ rule = highLife) (p : Nat) (origin : Int)
    (requests : List Reading) : (compile p origin requests).isSome = true ↔
      ∃ row : Row p, Holds rule origin requests (rowSeed origin (fun x => row (residue p x))) := by
  simp only [compile,Option.isSome_map',solve_complete,fits_physical rule supported origin]

/-- Read any further finite list of absolute ages on the moving lines
from the same indexed seed, without evolving to each age. -/
def replay (program : FrontProgram p) (requests : List Reading) : List Bool :=
  requests.map fun q => program.row.front q.age q.column

theorem replay_exact (program : FrontProgram p) (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (requests : List Reading) :
    replay program requests = requests.map (fun q => evolve rule q.age program.initial (q.site program.origin)) := by
  unfold replay
  apply List.map_congr_left
  intro q _
  rw [program.row.front_exact]
  cases side : q.upper
  · simpa [Reading.site,side,FrontProgram.initial] using
      leadingRow_exact rule supported program.row.alive program.origin q.age q.column
  · simpa [Reading.site,side,FrontProgram.initial] using
      leadingRow_above_exact rule supported program.row.alive program.origin q.age q.column

end CVLab.PeriodicColumns.FrontInverse
