import CVLab.NamedDownwardFactors
import CVLab.DelayedBlockGraphHistory

namespace CVLab.DelayedBlocks.Dense.Named.LifeHistory

open NamedDownwardFactors
open LifeIndependent (Edges LifeProgram vertex auxiliary)

/-- A selected source requires low and a selected target requires up. -/
def sideRule (source target up : Bool) := (!source || !up) && (!target || up)

def system (g : Edges n) : System n g.size where
  ends j := g[j.val]
  rule _ := sideRule
  lower _ := by decide +revert

def factor (loop : Bool) (source target side : Fin 3) :=
  (!loop || source == 1) && (source != 2 || side == 1) && (target != 2 || side == 2) &&
    (side != 2 || source == 1) && (side != 1 || target == 1)

private def localRow (loop : Bool) (s t a : Fin 3) (x y z : Bool) : Prop :=
  allows s x = true ∧ allows t y = true ∧ allows a z = true ∧ (loop = true → x = y) ∧ sideRule x y z = true

set_option synthInstance.maxSize 4096 in
private theorem factor_exact (loop : Bool) (s t a : Fin 3) (identity : loop = true → s = t) :
    ((∀ b, allows s b = true → ∃ y z, localRow loop s t a b y z) ∧
     (∀ b, allows t b = true → ∃ x z, localRow loop s t a x b z) ∧
     (∀ b, allows a b = true → ∃ x y, localRow loop s t a x y b)) ↔ factor loop s t a = true := by
  simp [localRow,Bool.exists_bool,Bool.forall_bool,sideRule]
  decide +revert

theorem tight_factor (g : Edges n) (p : Word n g.size) :
    Tight (system g) p ↔ ∀ j : Fin g.size, factor (g[j.val].1 == g[j.val].2)
      (p (.inl g[j.val].1)) (p (.inl g[j.val].2)) (p (.inr j)) = true := by
  apply forall_congr'
  intro j
  have eq := factor_exact (g[j.val].1 == g[j.val].2) (p (.inl g[j.val].1)) (p (.inl g[j.val].2)) (p (.inr j))
    (fun h => congrArg (fun v => p (.inl v)) (beq_iff_eq.mp h))
  simpa only [room,Row,system,localRow,beq_iff_eq] using eq

def flat : Name n m → Fin (n+m) := Sum.elim (Fin.castAdd m) (Fin.natAdd n)

private def sideGlyph (b : Bool) := if b then up else low

def glyph : Name n m → Bool → Glyph :=
  Sum.elim (fun _ => IndependentEncoding.glyphOf) (fun _ => sideGlyph)

def reading {g : Edges n} (p : LifeProgram g) (i : Name n g.size) := (p.values.get (flat i)).above

theorem glyph_reading {g : Edges n} (p : LifeProgram g) (i : Name n g.size) :
    glyph i (reading p i) = p.values.get (flat i) := by
  obtain ⟨v,a⟩ := (LifeIndependent.pins_exact _ _).mp p.pins
  cases i with
  | inl i =>
    change IndependentEncoding.glyphOf ((p.values.get (vertex g.size i)).above) = p.values.get (vertex g.size i)
    rcases v i with eq|eq <;> rw [eq] <;> rfl
  | inr j =>
    change sideGlyph ((p.values.get (auxiliary n j)).above) = p.values.get (auxiliary n j)
    rcases a j with eq|eq <;> rw [eq] <;> rfl

private theorem sides_exact (x y z : Bool) :
    (horizontal false (sideGlyph z) (IndependentEncoding.glyphOf x) = true ∧
      vertical false (IndependentEncoding.glyphOf y) (sideGlyph z) = true) ↔ sideRule x y z = true := by
  decide +revert

theorem legal_reading {g : Edges n} (p : LifeProgram g) (j : Fin g.size) :
    (system g).rule j (reading p (.inl g[j.val].1)) (reading p (.inl g[j.val].2)) (reading p (.inr j)) = true := by
  apply (sides_exact ..).mp
  have h := ((LifeIndependent.seams_exact g _).mp ⟨p.pins,p.legal⟩).2 j
  change horizontal false (glyph (n := n) (m := g.size) (.inr j) _) (glyph (n := n) (m := g.size) (.inl g[j.val].1) _) = true ∧
    vertical false (glyph (n := n) (m := g.size) (.inl g[j.val].2) _) (glyph (n := n) (m := g.size) (.inr j) _) = true
  simpa only [glyph_reading] using h

private def values (g : Edges n) (w : Name n g.size → Bool) : Fin (n+g.size) → Glyph :=
  Fin.addCases (fun i => IndependentEncoding.glyphOf (w (.inl i))) (fun j => sideGlyph (w (.inr j)))

private theorem values_flat (g : Edges n) (w : Name n g.size → Bool) (i : Name n g.size) :
    values g w (flat i) = glyph i (w i) := by cases i <;> simp [values,flat,glyph]

def realize (g : Edges n) (w : Name n g.size → Bool)
    (ok : ∀ j : Fin g.size, sideRule (w (.inl g[j.val].1)) (w (.inl g[j.val].2)) (w (.inr j)) = true) :
    LifeProgram g :=
  let out := Vector.ofFn (values g w)
  have equal : out.get = values g w := funext fun i => Vector.getElem_ofFn i.isLt
  have vertices (i : Fin n) : out.get (vertex g.size i) = IndependentEncoding.glyphOf (w (.inl i)) :=
    (congrFun equal _).trans (values_flat g w (.inl i))
  have sides (j : Fin g.size) : out.get (auxiliary n j) = sideGlyph (w (.inr j)) :=
    (congrFun equal _).trans (values_flat g w (.inr j))
  have legal := (LifeIndependent.seams_exact g out.get).mpr (And.intro ((LifeIndependent.pins_exact g _).mpr
    ⟨fun i => by rw [vertices]; cases w (.inl i) <;> decide,
     fun j => by rw [sides]; cases w (.inr j) <;> decide⟩)
    (fun j => by rw [sides,vertices,vertices]; exact (sides_exact ..).mpr (ok j)))
  ⟨out,legal.1,legal.2⟩

theorem reading_realize (g : Edges n) (w : Name n g.size → Bool) (ok) : reading (realize g w ok) = w := by
  funext i
  change ((Vector.ofFn (values g w)).get (flat i)).above = w i
  rw [show (Vector.ofFn (values g w)).get (flat i) = _ from Vector.getElem_ofFn (flat i).isLt,values_flat]
  cases i with
  | inl i => cases w (.inl i) <;> rfl
  | inr j => cases w (.inr j) <;> rfl

private def auxBlock (j : Fin m) : IndexedStrips.Tight2.Block := (((3*j.val : Nat) : Int),0)

private theorem auxBlock_read (g : Edges n) (j : Fin g.size) :
    (LifeIndependent.embed g).placements.get none (auxBlock j) = some (auxiliary n j) := by
  let pieces := LifeIndependent.pieces g
  have bound : j.val < pieces.size := by simp [pieces,LifeIndependent.pieces]; omega
  have item : pieces[j.val] = .east (auxiliary n j) (vertex g.size g[j.val].1) := by
    unfold pieces LifeIndependent.pieces
    rw [Array.getElem_append_left (by simp; omega),Array.getElem_append_left (by simp),Array.getElem_ofFn]
  change (Motifs.placements pieces).get none (((3*j.val : Nat) : Int),0) = _
  rw [← show ((0 : Nat) : Int) = 0 from rfl,Motifs.read_nat _ _ 0 (by omega) (by decide)]
  simp [show 3*j.val/3 = j.val by omega,show 3*j.val%3 = 0 by omega,item,Motifs.Piece.row]

/-- The upper template cell reads the same Boolean convention on vertices and
    auxiliaries. Each parallel edge has its own address in the initial plane. -/
def probe (g : Edges n) (i : Name n g.size) (b : Bool) : Observation :=
  let block := Sum.elim (LifeIndependent.address g) auxBlock i
  ⟨0,add (0,2) (IndexedStrips.Tight2.translation (dx false) (dy false) block),b⟩

theorem probe_exact {g : Edges n} (p : LifeProgram g) (i : Name n g.size) (b : Bool) :
    evolve (rule false) (probe g i b).time p.decode (probe g i b).site = (probe g i b).value ↔ reading p i = b := by
  let block := Sum.elim (LifeIndependent.address g) auxBlock i
  have found : (LifeIndependent.embed g).placements.get none block = some (flat i) := by
    cases i with
    | inl i => exact LifeIndependent.address_read g i
    | inr j => exact auxBlock_read g j
  have cell := congrArg Glyph.above (LifeIndependent.readInitial_exact p block)
  change p.decode _ = (Placement.render p.values.get ((LifeIndependent.embed g).placements.get none block)).above at cell
  rw [found] at cell
  exact Iff.of_eq (congrArg (· = b) cell)

private def names (n m : Nat) : List (Name n m) :=
  (List.finRange n).map Sum.inl ++ (List.finRange m).map Sum.inr

private theorem names_mem (i : Name n m) : i ∈ names n m := by
  cases i <;> simp [names,mem_finRange]

def historyOf (g : Edges n) (p : Word n g.size) : List Observation :=
  (names n g.size).filterMap fun i => (fixed (p i)).map (probe g i)

theorem historyOf_exact {g : Edges n} (w : LifeProgram g) (p : Word n g.size) :
    w.Matches (historyOf g p) ↔ ∀ i, room p i (reading w i) = true := by
  constructor
  · intro h i
    cases eq : fixed (p i) with
    | none => simp [room,allows,eq]
    | some b =>
      have listed : probe g i b ∈ historyOf g p := List.mem_filterMap.mpr ⟨i,names_mem i,by simp [eq]⟩
      have hit := (probe_exact w i b).mp (h _ (listed : probe g i b ∈ historyOf g p))
      simp [room,allows,eq,hit]
  · intro h obs listed
    obtain ⟨i,_,eq⟩ := List.mem_filterMap.mp listed
    cases d : fixed (p i) with
    | none => simp [d] at eq
    | some b =>
      have hit : probe g i b = obs := by simpa [d] using eq
      subst obs
      have agree : b = reading w i := by simpa [room,allows,d] using h i
      exact (probe_exact w i b).mpr agree.symm

def band (g : Edges n) (masks : Vector Mask (n+g.size)) : Band n g.size :=
  fun i b => (masks.get (flat i)).allows (glyph i b)

def summary (g : Edges n) (atlas : Atlas false) (xs : List Observation) : Residual (system g) :=
  ((LifeIndependent.embed g).observationMasks atlas xs).bind fun masks => normalize (system g) (band g masks)

private theorem all_names (g : Edges n) (f : Fin (n+g.size) → Prop) :
    (∀ i : Name n g.size, f (flat i)) ↔ ∀ j, f j := by
  constructor
  · intro h j
    cases j using Fin.addCases with
    | left i => exact h (.inl i)
    | right j => exact h (.inr j)
  · exact fun h i => h _

theorem summary_exact {g : Edges n} (atlas : Atlas false) (w : LifeProgram g) (xs : List Observation) :
    Fits (system g) (reading w) (summary g atlas xs) ↔ w.Matches xs := by
  rw [w.matches_iff,← (LifeIndependent.embed g).observationMasks_exact atlas xs]
  unfold summary
  cases eq : (LifeIndependent.embed g).observationMasks atlas xs with
  | none => rfl
  | some masks =>
    change Fits _ _ (normalize (system g) (band g masks)) ↔ _
    rw [normalize_exact]
    simp only [Accepts,band,glyph_reading]
    exact ⟨fun h => (all_names g _).mp h.1,fun h => ⟨(all_names g _).mpr h,legal_reading w⟩⟩

def Feasible (g : Edges n) (xs : List Observation) := ∃ p : LifeProgram g, p.Matches xs

theorem summary_probe {g : Edges n} (atlas : Atlas false) (xs : List Observation) (i : Name n g.size) (b : Bool) :
    response (summary g atlas xs) i b = true ↔ Feasible g (xs ++ [probe g i b]) := by
  rw [response_exact]
  constructor
  · rintro ⟨w,h,eq⟩
    have valid : ∀ j, (system g).rule j (w (.inl g[j.val].1)) (w (.inl g[j.val].2)) (w (.inr j)) = true := by
      cases hsum : summary g atlas xs with
      | none => rw [hsum] at h; exact h.elim
      | some p => rw [hsum] at h; exact h.2
    let p := realize g w valid
    have same : reading p = w := reading_realize ..
    have past : p.Matches xs := (summary_exact atlas p xs).mp (same.symm ▸ h)
    refine ⟨p,fun obs member => ?_⟩
    rcases List.mem_append.mp member with earlier|last
    · exact past obs earlier
    · obtain rfl := List.mem_singleton.mp last
      exact (probe_exact p i b).mpr (same.symm ▸ eq)
  · rintro ⟨p,h⟩
    exact ⟨reading p,(summary_exact ..).mpr (fun obs member => h _ (List.mem_append_left _ member)),
      (probe_exact p i b).mp (h _ (by simp))⟩

theorem suffix_equivalence {g : Edges n} (i₀ : Name n g.size) (atlas : Atlas false) (xs ys : List Observation) :
    summary g atlas xs = summary g atlas ys ↔ ∀ next, Feasible g (xs ++ next) ↔ Feasible g (ys ++ next) := by
  constructor
  · intro eq next
    apply exists_congr
    intro p
    have same := (summary_exact atlas p xs).symm.trans (eq ▸ summary_exact atlas p ys)
    simpa only [Program.Matches,List.mem_append,or_imp,forall_and] using and_congr same (Iff.rfl : p.Matches next ↔ _)
  · intro same
    apply response_injective i₀
    funext i b
    exact Bool.eq_iff_iff.mpr ((summary_probe atlas xs i b).trans ((same _).trans (summary_probe atlas ys i b).symm))

open HistoryResidual (overlap common common_bit overlap_of_bit)

private theorem common_factor (loop : Bool) (x y a u v b : Fin 3)
    (p : factor loop x y a) (q : factor loop u v b) (hu : overlap x u) (hv : overlap y v) (ha : overlap a b) :
    factor loop (common x u) (common y v) (common a b) = true := by decide +revert

/-- The Life incidence factors are closed under nonempty coordinatewise intersections. -/
def meet {g : Edges n} : Residual (system g) → Residual (system g) → Residual (system g)
  | some p,some q =>
    if ok : (names n g.size).all (fun i => overlap (p.val i) (q.val i)) then
      let merged := tables (fun i => common (p.val i) (q.val i))
      some ⟨readTables merged,by
        rw [show readTables merged = _ from readTables_tables _,tight_factor]
        have hit i := List.all_eq_true.mp ok i (names_mem i)
        exact fun j => common_factor _ _ _ _ _ _ _ ((tight_factor ..).mp p.property j)
          ((tight_factor ..).mp q.property j) (hit _) (hit _) (hit _)⟩
    else none
  | _,_ => none

theorem meet_exact {g : Edges n} (a b : Residual (system g)) (w : Name n g.size → Bool) :
    Fits _ w (meet a b) ↔ Fits _ w a ∧ Fits _ w b := by
  cases a <;> cases b <;> simp only [meet,Fits,and_false,false_and,iff_self]
  rename_i p q
  by_cases ok : (names n g.size).all (fun i => overlap (p.val i) (q.val i)) = true
  · simp only [dif_pos ok]
    have hit i := List.all_eq_true.mp ok i (names_mem i)
    simp only [Fits,Accepts,room,readTables_tables,fun i => common_bit _ _ (w i) (hit i),Bool.and_eq_true,forall_and]
    constructor
    · exact fun ⟨⟨x,y⟩,h⟩ => ⟨⟨x,h⟩,y,h⟩
    · exact fun ⟨⟨x,h⟩,y,_⟩ => ⟨⟨x,y⟩,h⟩
  · simp only [dif_neg ok]
    exact ⟨False.elim,fun ⟨p,q⟩ => ok (List.all_eq_true.mpr fun i _ =>
      overlap_of_bit _ _ _ (p.1 i) (q.1 i))⟩

private theorem fits_rules {g : Edges n} (r : Residual (system g)) {w} (ok : Fits _ w r) :
    ∀ j, (system g).rule j (w (.inl g[j.val].1)) (w (.inl g[j.val].2)) (w (.inr j)) = true := by
  cases r with
  | none => exact ok.elim
  | some _ => exact ok.2

theorem residual_ext {g : Edges n} (i₀ : Name n g.size) {a b : Residual (system g)}
    (same : ∀ w : LifeProgram g, Fits _ (reading w) a ↔ Fits _ (reading w) b) : a = b := by
  apply response_injective i₀
  funext i v
  apply Bool.eq_iff_iff.mpr
  rw [response_exact,response_exact]
  have transfer (x y : Residual (system g)) (h : ∀ p : LifeProgram g, Fits _ (reading p) x → Fits _ (reading p) y)
      {w} (hit : Fits _ w x) : Fits _ w y := by
    let p := realize g w (fits_rules x hit)
    have eq : reading p = w := reading_realize ..
    exact eq ▸ h p (eq.symm ▸ hit)
  exact exists_congr fun _ => and_congr (Iff.intro (transfer a b (fun p => (same p).mp))
    (transfer b a (fun p => (same p).mpr))) Iff.rfl

/-- On an empty layout the unique empty program still distinguishes acceptance
    from failure, even though there is no named probe. -/
theorem residual_ext_programs {g : Edges n} {a b : Residual (system g)}
    (same : ∀ w : LifeProgram g, Fits _ (reading w) a ↔ Fits _ (reading w) b) : a = b := by
  classical
  by_cases has : Nonempty (Name n g.size)
  · exact has.elim (fun i => residual_ext i same)
  have empty (i : Name n g.size) : False := has ⟨i⟩
  let p := realize g (fun _ => false) (fun j => (empty (.inr j)).elim)
  have accepts (q : Normal (system g)) : Fits _ (reading p) (some q) :=
    ⟨fun i => (empty i).elim,fun j => (empty (.inr j)).elim⟩
  cases a with
  | none => cases b with
    | none => rfl
    | some q => exact ((same p).mpr (accepts q)).elim
  | some t => cases b with
    | none => exact ((same p).mp (accepts t)).elim
    | some q => exact congrArg some (Subtype.ext (funext fun i => (empty i).elim))

theorem summary_append {g : Edges n} (i₀ : Name n g.size) (atlas : Atlas false) (xs ys : List Observation) :
    summary g atlas (xs ++ ys) = meet (summary g atlas xs) (summary g atlas ys) := by
  apply residual_ext i₀
  intro w
  rw [meet_exact,summary_exact,summary_exact,summary_exact]
  simp [Program.Matches,List.mem_append,or_imp,forall_and]

theorem meet_assoc {g : Edges n} (i₀ : Name n g.size) (a b c : Residual (system g)) :
    meet (meet a b) c = meet a (meet b c) := by
  apply residual_ext i₀
  intro w
  simp only [meet_exact,and_assoc]

def witnessHistory {g : Edges n} (i₀ : Name n g.size) : Residual (system g) → List Observation
  | some p => historyOf g p.val
  | none => [probe g i₀ false,probe g i₀ true]

theorem summary_witnessHistory {g : Edges n} (i₀ : Name n g.size) (atlas : Atlas false) (r : Residual (system g)) :
    summary g atlas (witnessHistory i₀ r) = r := by
  apply residual_ext i₀
  intro w
  rw [summary_exact]
  cases r with
  | some p =>
    rw [witnessHistory,historyOf_exact]
    exact ⟨fun h => ⟨h,legal_reading w⟩,fun h => h.1⟩
  | none =>
    refine ⟨fun h => ?_,False.elim⟩
    have f := (probe_exact w i₀ false).mp (h _ (by simp [witnessHistory]))
    have t := (probe_exact w i₀ true).mp (h _ (by simp [witnessHistory]))
    simp [f] at t

theorem summary_present {g : Edges n} (i₀ : Name n g.size) (atlas : Atlas false) (xs : List Observation) :
    (summary g atlas xs).isSome = true ↔ Feasible g xs := by
  constructor
  · intro yes
    cases eq : summary g atlas xs with
    | none => simp [eq] at yes
    | some p =>
      let val := p.val i₀
      have hit : allows val (val.val == 2) = true := (by decide : ∀ v : Fin 3, allows v (v.val == 2) = true) val
      obtain ⟨w,ok,_⟩ := (tight_exact ..).mp p.property i₀ _ hit
      let program := realize g w ok.2
      refine ⟨program,(summary_exact atlas program xs).mp ?_⟩
      rw [eq,show reading program = w from reading_realize ..]
      exact ok
  · rintro ⟨w,h⟩
    have ok := (summary_exact atlas w xs).mpr h
    cases eq : summary g atlas xs <;> simp_all [Fits]

theorem suffix_capacity {g : Edges n} (i₀ : Name n g.size) (atlas : Atlas false)
    (code : NamedTreeCounts.Code (Normal (system g)) k) (labels : Nat) :
    (∃ (encode : List Observation → Fin labels) (answer : Fin labels → List Observation → Bool),
      ∀ xs ys, answer (encode xs) ys = true ↔ Feasible g (xs ++ ys)) ↔ k+1 ≤ labels := by
  constructor
  · rintro ⟨encode,answer,valid⟩
    apply (TreeEncoding.image_capacity code.withNone response (fun _ _ => false) (response_injective i₀) labels).mp
    refine ⟨fun r => encode (witnessHistory i₀ r),fun key i b => answer key [probe g i b],fun r => ?_⟩
    funext i b
    have eq := (valid (witnessHistory i₀ r) [probe g i b]).trans (summary_probe atlas _ i b).symm
    rw [summary_witnessHistory] at eq
    exact Bool.eq_iff_iff.mpr eq
  · intro cap
    let encode xs := Fin.castLE cap (code.withNone.rank (summary g atlas xs))
    let answer (key : Fin labels) ys := if h : key.val < k+1 then
      (meet (code.withNone.unrank ⟨key.val,h⟩) (summary g atlas ys)).isSome else false
    refine ⟨encode,answer,fun xs ys => ?_⟩
    have bound : (encode xs).val < k+1 := (code.withNone.rank _).isLt
    simp only [answer,dif_pos bound]
    change (meet (code.withNone.unrank (code.withNone.rank _)) _).isSome = true ↔ _
    rw [code.withNone.left_inv,← summary_append i₀,summary_present i₀]

end CVLab.DelayedBlocks.Dense.Named.LifeHistory
