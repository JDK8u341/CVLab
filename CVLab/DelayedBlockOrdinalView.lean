import CVLab.DelayedBlockTreeAccess
import Std.Data.HashMap.Lemmas

namespace CVLab.DelayedBlocks.Dense.Named.TreeEncoding

open IndexedStrips.Tight2 (Block)
open IndependentEncoding (glyphOf)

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

private def fromPrograms {high : Bool} {n capacity : Nat} {problem : Problem n}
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

def Access.bits (cache : Access allLife f) (key : Fin (f.tree allLife).card) (i : Fin (f.size+1)) : Bool :=
  (cache.readVertex key i).value == 1

theorem Access.bits_exact (cache : Access allLife f) (key : Fin (f.tree allLife).card) :
    cache.bits key = ((f.code allLife (f.prepare allLife)).unrank key).bits :=
  funext fun i => cache.readVertex_exact key i

def highView (f : Shape) (cache : Access false f) :
    OrdinalView true (f.tree false).card (fun key => ((highCode f).unrank key).decode) :=
  let pick := fun key i => glyphOf (cache.bits key i)
  fromPrograms (highCode f).unrank pick (fun key => by
    unfold pick
    rw [cache.bits_exact]
    let data := (f.code false (f.prepare false)).unrank key
    change (fun i => glyphOf (data.bits i)) =
      (IndependentEncoding.chosenProgram f.edges.toList data.bits data.independent).values.get
    funext i
    exact (Vector.getElem_ofFn (f := fun i => glyphOf (data.bits i)) i.isLt).symm)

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

def lifeView (f : Shape) (cache : Access true f) :
    OrdinalView false (f.tree true).card (fun key => ((lifeCode f).unrank key).decode) :=
  let es := f.edges
  let pick := fun key => cachedPalette _ (congrArg Nat.succ cache.index.size_exact) es (cache.bits key)
    (fun j => (cache.readMark key (f.indexOfEdge j)).value == 1)
  fromPrograms (lifeCode f).unrank pick (fun key => by
    unfold pick
    rw [cachedPalette_exact,cache.bits_exact]
    let data := (f.code true (f.prepare true)).unrank key
    change lifePalette es data.bits (fun j => (cache.readMark key (f.indexOfEdge j)).value == 1) =
      (LifeIndependent.program es data.bits (lifePayload data) data.independent).values.get
    rw [LifeIndependent.program_values]
    have payload : (fun j : LifeIndependent.FreeName es data.bits =>
        (cache.readMark key (f.indexOfEdge j.val)).value == 1) = lifePayload data := by
      funext j
      rw [cache.readMark_exact]
      rfl
    exact congrArg (LifeIndependent.extend es data.bits) payload)

def canonicalView (f : Shape) (cache : Access false f) :
    OrdinalView false (f.tree false).card (fun key => ((canonicalCode f).unrank key).val.decode) :=
  let es := f.edges
  let pick := fun key => cachedPalette _ (congrArg Nat.succ cache.index.size_exact) es (cache.bits key) (fun _ => true)
  fromPrograms (fun key => ((canonicalCode f).unrank key).val) pick (fun key => by
    unfold pick
    rw [cachedPalette_exact,cache.bits_exact]
    let data := (f.code false (f.prepare false)).unrank key
    change lifePalette es data.bits (fun _ => true) =
      (canonicalProgram (highProgram data)).val.values.get
    unfold canonicalProgram highProgram
    rw [LifeIndependent.program_values,IndependentEncoding.selected_chosen]
    rfl)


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

private abbrev Request (n : Nat) := Option (Fin n) × Point

private def raw (pick : Fin n → Glyph) (cell : Glyph → Config) (req : Request n) : Bool :=
  cell (Placement.render pick req.1) req.2

private def accumulate (pick : Fin n → Glyph) (cell : Glyph → Config)
    (seen : Memo n × List Bool) (req : Request n) : Memo n × List Bool :=
  let found := seen.1.read pick req.1
  (found.2,cell found.1 req.2 :: seen.2)

private theorem accumulate_ok (pick : Fin n → Glyph) (cell : Glyph → Config)
    (reqs : List (Request n)) (seen : Memo n × List Bool) (sound : seen.1.Sound pick) :
    ((reqs.foldl (accumulate pick cell) seen).2).reverse = seen.2.reverse ++ reqs.map (raw pick cell) := by
  induction reqs generalizing seen with
  | nil => simp
  | cons req rest prior =>
    simp only [List.foldl_cons,List.map_cons]
    have read := Memo.read_exact seen.1 pick sound req.1
    rw [prior _ read.2]
    simp [accumulate,raw,read.1,List.append_assoc]

private theorem accumulate_members (pick : Fin n → Glyph) (cell : Glyph → Config)
    (reqs : List (Request n)) (seen : Memo n × List Bool) (name : Fin n) :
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

private def runMemo (pick : Fin n → Glyph) (cell : Glyph → Config) (reqs : List (Request n)) :=
  reqs.foldl (accumulate pick cell) ((∅ : Memo n),[])

def memoWindow (pick : Fin n → Glyph) (cell : Glyph → Config) (reqs : List (Request n)) : WindowResult :=
  let done := runMemo pick cell reqs
  ⟨done.2.reverse,done.1.size⟩

theorem memoWindow_cells (pick : Fin n → Glyph) (cell : Glyph → Config) (reqs : List (Request n)) :
    (memoWindow pick cell reqs).cells = reqs.map (raw pick cell) := by
  have emptySound : Memo.Sound (∅ : Memo n) pick := by intro i v h; simp at h
  simpa [memoWindow,runMemo] using accumulate_ok pick cell reqs (∅,[]) emptySound

theorem memoWindow_names (pick : Fin n → Glyph) (cell : Glyph → Config) (reqs : List (Request n)) :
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

end CVLab.DelayedBlocks.Dense.Named.TreeEncoding
