import CVLab.DelayedBlockTreeAccess
import CVLab.DelayedBlockNamedObservations
import Std.Data.HashMap.Lemmas

namespace CVLab.DelayedBlocks.Dense.Named.TreeEncoding

open IndexedStrips.Tight2 (Block)
open IndependentEncoding (glyphOf)
open NamedTreeCounts (Counted)

structure OrdinalView (high : Bool) (capacity : Nat) (initial : Fin capacity → Config) where
  nameCount : Nat
  placements : Matrix (Option (Fin nameCount))
  values : Fin capacity → Fin nameCount → Glyph
  legal : ∀ key, Legal high (Placement.glyphs placements (values key))
  decode_exact : ∀ key, forecast high (Placement.glyphs placements (values key)) 0 = initial key

def OrdinalView.layout (view : OrdinalView high capacity initial) (key : Fin capacity) : Block → Glyph :=
  Placement.glyphs view.placements (view.values key)

/-- Select the finite orbit phase once and share it across the queried sites. -/
def OrdinalView.readWindow (view : OrdinalView high capacity initial) (atlas : Atlas high)
    (key : Fin capacity) (time : Nat) (sites : List Point) : List Bool :=
  let frame := atlas.atTime time
  let read := IndexedStrips.Tight2.view (dx high) (dy high) frame.left (bottomAt high time)
    (fun b => frame.read (view.layout key b))
  sites.map read

theorem OrdinalView.readWindow_exact (view : OrdinalView high capacity initial) (atlas : Atlas high)
    (key : Fin capacity) (time : Nat) (sites : List Point) :
    view.readWindow atlas key time sites = sites.map (evolve (rule high) time (initial key)) := by
  have evolution := evolve_forecast high (view.layout key) (view.legal key) time
  show view.readWindow atlas key time sites = _
  rw [← view.decode_exact key]
  change _ = sites.map (evolve (rule high) time (forecast high (view.layout key) 0))
  rw [evolution]
  change sites.map (IndexedStrips.Tight2.view (dx high) (dy high) (leftAt high time) (bottomAt high time)
    (fun b => (atlas.atTime time).read (view.layout key b))) = sites.map (forecast high (view.layout key) time)
  unfold forecast
  congr 1
  apply congrArg (IndexedStrips.Tight2.view (dx high) (dy high) (leftAt high time) (bottomAt high time))
  funext b
  exact atlas.atTime_read time _

def OrdinalView.fromPrograms {high : Bool} {n capacity : Nat} {problem : Problem n}
    (program : Fin capacity → Program problem high) (pick : Fin capacity → Fin n → Glyph)
    (agrees : ∀ key, pick key = (program key).values.get) :
    OrdinalView high capacity (fun key => (program key).decode) where
  nameCount := n
  placements := problem.placements
  values := pick
  legal := fun key => by
    change Legal high (problem.glyphs (pick key))
    rw [agrees]
    exact (program key).legal
  decode_exact := fun key => by
    change forecast high (problem.glyphs (pick key)) 0 = _
    rw [agrees]
    rfl

/-- Full decoding and direct finite-window queries over the same ordinal space. -/
structure OrdinalCatalog (high : Bool) {W : Type} (decode : W → Config) where
  catalog : Counted W
  view : OrdinalView high catalog.count (fun key => decode (catalog.code.unrank key))

def withObservedView {W : Type} {problem : Problem n} {high : Bool}
    (physical : W → Program problem high) (atlas : Atlas high) (requests : List Observation)
    (prepare : (masks : Vector Mask n) →
      OrdinalCatalog high (fun w : {w : W // AllAllowed masks (physical w).values.get} => (physical w.val).decode)) :
    OrdinalCatalog high (fun w : {w : W // (physical w).Matches requests} => (physical w.val).decode) :=
  match compiled : problem.observationMasks atlas requests with
  | none =>
    let empty := Counted.empty (rejectedMasks physical atlas requests compiled)
    ⟨empty,
      OrdinalView.fromPrograms (problem := problem) (high := high)
        (fun key => physical (empty.code.unrank key).val) (fun key => key.elim0) (fun key => key.elim0)⟩
  | some masks =>
    let ready := prepare masks
    ⟨ready.catalog.transportWhere id id (fun _ => rfl) (fun _ => rfl)
      (compiledMasks physical atlas requests compiled), ready.view⟩

theorem withObservedView_catalog {W : Type} {problem : Problem n} {high : Bool}
    (physical : W → Program problem high) (atlas : Atlas high) (requests : List Observation)
    (prepare : (masks : Vector Mask n) →
      OrdinalCatalog high (fun w : {w : W // AllAllowed masks (physical w).values.get} => (physical w.val).decode)) :
    (withObservedView physical atlas requests prepare).catalog =
      withObservations physical atlas requests (fun masks => (prepare masks).catalog) := by
  unfold withObservedView withObservations
  split
  · rename_i rejected
    split
    · rfl
    · rename_i masks accepted
      rw [rejected] at accepted
      contradiction
  · rename_i first accepted
    split
    · rename_i rejected
      rw [rejected] at accepted
      contradiction
    · rename_i second again
      have same := Option.some.inj (accepted.symm.trans again)
      subst second
      rfl

def Access.bits (cache : Access allLife f) (key : Fin (f.tree allLife).card) (i : Fin (f.size+1)) : Bool :=
  (cache.readVertex key i).value == 1

theorem Access.bits_exact (cache : Access allLife f) (key : Fin (f.tree allLife).card) :
    cache.bits key = ((f.code allLife (f.prepare allLife)).unrank key).bits :=
  funext fun i => cache.readVertex_exact key i

def highStateView (state : Fin capacity → State false f) (bits : Fin capacity → Fin (f.size+1) → Bool)
    (exactBits : ∀ key, bits key = (state key).bits) :
    OrdinalView true capacity (fun key => (highProgram (state key)).decode) :=
  let pick := fun key i => glyphOf (bits key i)
  OrdinalView.fromPrograms (highProgram ∘ state) pick (fun key => by
    unfold pick
    rw [exactBits]
    funext i
    exact (Vector.getElem_ofFn (f := fun i => glyphOf ((state key).bits i)) i.isLt).symm)

private def lifePalette (es : LifeIndependent.Edges n) (bits : Fin n → Bool)
    (marks : Fin es.size → Bool) : LifeIndependent.Values es :=
  LifeIndependent.extend es bits (fun j => marks j.val)

private def cachedPalette (count : Nat) (same : count = n) (es : LifeIndependent.Edges n)
    (bits : Fin n → Bool) (marks : Fin es.size → Bool) : LifeIndependent.Values es :=
  let edges : LifeIndependent.Edges count := same.symm ▸ es
  have edgeCount : edges.size = es.size := by cases same; rfl
  have allNames : count+edges.size = n+es.size := by
    rw [edgeCount]
    exact congrArg (·+es.size) same
  fun i => lifePalette edges (fun j => bits (Fin.cast same j)) (fun j => marks (Fin.cast edgeCount j))
    (Fin.cast allNames.symm i)

private theorem cachedPalette_exact (count : Nat) (same : count = n) (es : LifeIndependent.Edges n)
    (bits : Fin n → Bool) (marks : Fin es.size → Bool) :
    cachedPalette count same es bits marks = lifePalette es bits marks := by
  cases same
  rfl

def lifeStateViewUsing (count : Nat) (same : count = f.size+1) (state : Fin capacity → State true f)
    (bits : Fin capacity → Fin (f.size+1) → Bool) (marks : Fin capacity → Fin f.size → Nat)
    (exactBits : ∀ key, bits key = (state key).bits)
    (exactMarks : ∀ key i, marks key i = (state key).2.marks i) :
    OrdinalView false capacity (fun key => (lifeProgram (state key)).decode) :=
  let es := f.edges
  let pick := fun key => cachedPalette count same es (bits key)
    (fun j => marks key (f.indexOfEdge j) == 1)
  OrdinalView.fromPrograms (lifeProgram ∘ state) pick (fun key => by
    unfold pick
    rw [cachedPalette_exact,exactBits]
    change _ = (LifeIndependent.program es (state key).bits (lifePayload (state key))
      (state key).independent).values.get
    rw [LifeIndependent.program_values]
    have payload : (fun j : LifeIndependent.FreeName es (state key).bits =>
        marks key (f.indexOfEdge j.val) == 1) = lifePayload (state key) := by
      funext j
      rw [exactMarks]
      rfl
    exact congrArg (LifeIndependent.extend es (state key).bits) payload)

def canonicalStateViewUsing (count : Nat) (same : count = f.size+1) (state : Fin capacity → State false f)
    (bits : Fin capacity → Fin (f.size+1) → Bool) (exactBits : ∀ key, bits key = (state key).bits) :
    OrdinalView false capacity (fun key => (canonicalProgram (highProgram (state key))).val.decode) :=
  let es := f.edges
  let pick := fun key => cachedPalette count same es (bits key) (fun _ => true)
  OrdinalView.fromPrograms (fun key => (canonicalProgram (highProgram (state key))).val) pick (fun key => by
    unfold pick
    rw [cachedPalette_exact,exactBits]
    change _ = (canonicalProgram (highProgram (state key))).val.values.get
    unfold canonicalProgram highProgram
    rw [LifeIndependent.program_values,IndependentEncoding.selected_chosen]
    rfl)

abbrev lifeStateView {capacity : Nat} (index : LocationIndex true f) :=
  lifeStateViewUsing (index.span+1) (congrArg Nat.succ index.size_exact) (capacity := capacity)

abbrev canonicalStateView {capacity : Nat} (index : LocationIndex false f) :=
  canonicalStateViewUsing (index.span+1) (congrArg Nat.succ index.size_exact) (capacity := capacity)

def highView (f : Shape) (cache : Access false f) :
    OrdinalView true (f.tree false).card (fun key => ((highCode f).unrank key).decode) :=
  highStateView (f.code false (f.prepare false)).unrank cache.bits cache.bits_exact

def lifeView (f : Shape) (cache : Access true f) :
    OrdinalView false (f.tree true).card (fun key => ((lifeCode f).unrank key).decode) :=
  lifeStateView cache.index (f.code true (f.prepare true)).unrank cache.bits
    (fun key i => (cache.readMark key i).value) cache.bits_exact cache.readMark_exact

def canonicalView (f : Shape) (cache : Access false f) :
    OrdinalView false (f.tree false).card (fun key => ((canonicalCode f).unrank key).val.decode) :=
  canonicalStateView cache.index (f.code false (f.prepare false)).unrank cache.bits cache.bits_exact

open Std (HashMap)

private abbrev Memo (n : Nat) := HashMap (Fin n) Glyph

private def Memo.Sound (table : Memo n) (pick : Fin n → Glyph) : Prop :=
  ∀ id value, table[id]? = some value → value = pick id

private def Memo.read (table : Memo n) (pick : Fin n → Glyph) (id : Option (Fin n)) : Glyph × Memo n :=
  match id with
  | none => (Glyph.blank,table)
  | some name =>
    match table[name]? with
    | some value => (value,table)
    | none => let value := pick name; (value,table.insert name value)

private theorem Memo.read_exact (table : Memo n) (pick : Fin n → Glyph)
    (sound : table.Sound pick) (id : Option (Fin n)) :
    (table.read pick id).1 = Placement.render pick id ∧ (table.read pick id).2.Sound pick := by
  cases id with
  | none => exact ⟨rfl,sound⟩
  | some name =>
    cases cached : table[name]? with
    | some value => simpa only [Memo.read,cached] using And.intro (sound name _ cached) sound
    | none =>
      simp only [Memo.read,cached]
      refine ⟨rfl,fun target value seen => ?_⟩
      rw [HashMap.getElem?_insert] at seen
      split at seen
      · rename_i equal
        have eq : name = target := beq_iff_eq.mp equal
        exact (Option.some.inj seen).symm.trans (congrArg pick eq)
      · exact sound target value seen

private theorem Memo.member_read (table : Memo n) (pick : Fin n → Glyph)
    (id : Option (Fin n)) (name : Fin n) :
    name ∈ (table.read pick id).2 ↔ name ∈ table ∨ id = some name := by
  cases id with
  | none => simp [Memo.read]
  | some i =>
    cases h : table[i]? with
    | some value =>
      simp only [Memo.read,h]
      have present : i ∈ table := by
        rw [HashMap.mem_iff_contains,HashMap.contains_eq_isSome_getElem?,h]
        rfl
      constructor
      · exact Or.inl
      · rintro (hit|same)
        · exact hit
        · cases same
          exact present
    | none =>
      simp only [Memo.read,h]
      rw [HashMap.mem_iff_contains,HashMap.contains_insert,Bool.or_eq_true,beq_iff_eq,
        ← HashMap.mem_iff_contains,Option.some.injEq]
      exact or_comm

private abbrev Request (n : Nat) (α : Type := Point) := Option (Fin n) × α

private def raw (pick : Fin n → Glyph) (cell : Glyph → α → Bool) (req : Request n α) : Bool :=
  cell (Placement.render pick req.1) req.2

private def accumulate (pick : Fin n → Glyph) (cell : Glyph → α → Bool)
    (seen : Memo n × List Bool) (req : Request n α) : Memo n × List Bool :=
  let found := seen.1.read pick req.1
  (found.2,cell found.1 req.2 :: seen.2)

private theorem accumulate_ok (pick : Fin n → Glyph) (cell : Glyph → α → Bool)
    (reqs : List (Request n α)) (seen : Memo n × List Bool) (sound : seen.1.Sound pick) :
    ((reqs.foldl (accumulate pick cell) seen).2).reverse = seen.2.reverse ++ reqs.map (raw pick cell) := by
  induction reqs generalizing seen with
  | nil => simp
  | cons req rest prior =>
    simp only [List.foldl_cons,List.map_cons]
    have read := Memo.read_exact seen.1 pick sound req.1
    rw [prior _ read.2]
    simp [accumulate,raw,read.1,List.append_assoc]

private theorem accumulate_members (pick : Fin n → Glyph) (cell : Glyph → α → Bool)
    (reqs : List (Request n α)) (seen : Memo n × List Bool) (name : Fin n) :
    name ∈ (reqs.foldl (accumulate pick cell) seen).1 ↔
      name ∈ seen.1 ∨ ∃ req ∈ reqs, req.1 = some name := by
  induction reqs generalizing seen with
  | nil => simp
  | cons req rest prior =>
    rw [List.foldl_cons,prior]
    change name ∈ (seen.1.read pick req.1).2 ∨ _ ↔ _
    rw [Memo.member_read]
    simp only [List.mem_cons]
    constructor
    · rintro ((found|head)|⟨r,far,eq⟩)
      · exact .inl found
      · exact .inr ⟨req,.inl rfl,head⟩
      · exact .inr ⟨r,.inr far,eq⟩
    · rintro (hit|⟨r,same|far,eq⟩)
      · exact .inl (.inl hit)
      · exact .inl (.inr (same ▸ eq))
      · exact .inr ⟨r,far,eq⟩

structure WindowResult where
  cells : List Bool
  names : Nat
  deriving Repr

private def runMemo (pick : Fin n → Glyph) (cell : Glyph → α → Bool) (reqs : List (Request n α)) :=
  reqs.foldl (accumulate pick cell) ((∅ : Memo n),[])

def memoWindow (pick : Fin n → Glyph) (cell : Glyph → α → Bool) (reqs : List (Request n α)) : WindowResult :=
  let done := runMemo pick cell reqs
  ⟨done.2.reverse,done.1.size⟩

theorem memoWindow_cells (pick : Fin n → Glyph) (cell : Glyph → α → Bool) (reqs : List (Request n α)) :
    (memoWindow pick cell reqs).cells = reqs.map (raw pick cell) := by
  have emptySound : Memo.Sound (∅ : Memo n) pick := by intro i v h; simp at h
  simpa [memoWindow,runMemo] using accumulate_ok pick cell reqs (∅,[]) emptySound

theorem memoWindow_names (pick : Fin n → Glyph) (cell : Glyph → α → Bool) (reqs : List (Request n α)) :
    ∃ names : List (Fin n), names.Nodup ∧ names.length = (memoWindow pick cell reqs).names ∧
      ∀ name, name ∈ names ↔ ∃ req ∈ reqs, req.1 = some name := by
  let m := (runMemo pick cell reqs).1
  refine ⟨m.keys,?_,HashMap.length_keys (m := m),fun name => ?_⟩
  · exact (HashMap.distinct_keys (m := m)).imp (fun different same => by simp [same] at different)
  · rw [HashMap.mem_keys]
    exact (accumulate_members pick cell reqs (∅,[]) name).trans (by simp)


private def slotRequest (view : OrdinalView high capacity initial) (left bottom : Int) (site : Point) :
    Request view.nameCount :=
  let b := IndexedStrips.Tight2.select (dx high) (dy high) left bottom site
  (view.placements.get none b, sub site (IndexedStrips.Tight2.translation (dx high) (dy high) b))

/-- Cache each logical name once for this ordinal and window, irrespective
    of how many distinct physical slots refer to it. -/
def OrdinalView.readWindowShared (view : OrdinalView high capacity initial) (atlas : Atlas high)
    (key : Fin capacity) (time : Nat) (sites : List Point) : WindowResult :=
  let frame := atlas.atTime time
  let requests := sites.map (slotRequest view frame.left (bottomAt high time))
  memoWindow (view.values key) frame.read requests

theorem OrdinalView.readWindowShared_cells (view : OrdinalView high capacity initial) (atlas : Atlas high)
    (key : Fin capacity) (time : Nat) (sites : List Point) :
    (view.readWindowShared atlas key time sites).cells = view.readWindow atlas key time sites := by
  unfold OrdinalView.readWindowShared OrdinalView.readWindow
  rw [memoWindow_cells,List.map_map]
  rfl

theorem OrdinalView.readWindowShared_exact (view : OrdinalView high capacity initial) (atlas : Atlas high)
    (key : Fin capacity) (time : Nat) (sites : List Point) :
    (view.readWindowShared atlas key time sites).cells = sites.map (evolve (rule high) time (initial key)) := by
  rw [view.readWindowShared_cells,view.readWindow_exact]

theorem OrdinalView.readWindowShared_names (view : OrdinalView high capacity initial) (atlas : Atlas high)
    (key : Fin capacity) (time : Nat) (sites : List Point) :
    ∃ names : List (Fin view.nameCount), names.Nodup ∧
      names.length = (view.readWindowShared atlas key time sites).names ∧
      ∀ name, name ∈ names ↔ ∃ p ∈ sites,
        view.placements.get none
          (IndexedStrips.Tight2.select (dx high) (dy high) (atlas.atTime time).left (bottomAt high time) p) =
          some name := by
  obtain ⟨names,distinct,count,exactNames⟩ := memoWindow_names (view.values key) (atlas.atTime time).read
    (sites.map (slotRequest view (atlas.atTime time).left (bottomAt high time)))
  refine ⟨names,distinct,count,?_⟩
  intro name
  rw [exactNames]
  simp only [List.mem_map,slotRequest]
  constructor
  · rintro ⟨_,⟨p,seen,rfl⟩,selected⟩
    exact ⟨p,seen,selected⟩
  · rintro ⟨p,seen,selected⟩
    exact ⟨_,⟨p,seen,rfl⟩,selected⟩

private def windowRequests (view : OrdinalView high capacity initial) (atlas : Atlas high)
    (window : Nat × List Point) : List (Request view.nameCount (Frame × Point)) :=
  let frame := atlas.atTime window.1
  let position := slotRequest view frame.left (bottomAt high window.1)
  window.2.map fun site =>
    let target := position site
    (target.1,(frame,target.2))

private def frameCell (glyph : Glyph) (atSite : Frame × Point) : Bool :=
  atSite.1.read glyph atSite.2

/-- Flatten the windows in input order. All frames for one ordinal share the name cache. -/
def OrdinalView.readWindowsShared (view : OrdinalView high capacity initial) (atlas : Atlas high)
    (key : Fin capacity) (windows : List (Nat × List Point)) : WindowResult :=
  memoWindow (view.values key) frameCell (windows.flatMap (windowRequests view atlas))

theorem OrdinalView.readWindowsShared_cells (view : OrdinalView high capacity initial) (atlas : Atlas high)
    (key : Fin capacity) (windows : List (Nat × List Point)) :
    (view.readWindowsShared atlas key windows).cells =
      windows.flatMap (fun (time,sites) => view.readWindow atlas key time sites) := by
  unfold OrdinalView.readWindowsShared
  rw [memoWindow_cells]
  induction windows with
  | nil => rfl
  | cons window rest prior =>
    simp only [List.flatMap_cons,List.map_append,prior]
    congr 1
    simp only [windowRequests,List.map_map]
    rfl

theorem OrdinalView.readWindowsShared_exact (view : OrdinalView high capacity initial) (atlas : Atlas high)
    (key : Fin capacity) (windows : List (Nat × List Point)) :
    (view.readWindowsShared atlas key windows).cells =
      windows.flatMap (fun (time,sites) => sites.map (evolve (rule high) time (initial key))) := by
  simp only [view.readWindowsShared_cells,view.readWindow_exact]

theorem OrdinalView.readWindowsShared_names (view : OrdinalView high capacity initial) (atlas : Atlas high)
    (key : Fin capacity) (windows : List (Nat × List Point)) :
    ∃ names : List (Fin view.nameCount), names.Nodup ∧
      names.length = (view.readWindowsShared atlas key windows).names ∧
      ∀ name, name ∈ names ↔ ∃ window ∈ windows, ∃ site ∈ window.2,
        (slotRequest view (atlas.atTime window.1).left (bottomAt high window.1) site).1 = some name := by
  obtain ⟨names,distinct,count,exactNames⟩ := memoWindow_names (view.values key) frameCell
    (windows.flatMap (windowRequests view atlas))
  refine ⟨names,distinct,count,fun name => ?_⟩
  rw [exactNames]
  simp only [List.mem_flatMap,windowRequests,List.mem_map]
  constructor
  · rintro ⟨_,⟨window,seen,site,inside,rfl⟩,selected⟩
    exact ⟨window,seen,site,inside,selected⟩
  · rintro ⟨window,seen,site,inside,selected⟩
    exact ⟨_,⟨window,seen,site,inside,rfl⟩,selected⟩

end CVLab.DelayedBlocks.Dense.Named.TreeEncoding
