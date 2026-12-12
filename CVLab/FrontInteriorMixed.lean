import CVLab.FrontFifthActionNormal

namespace CVLab.FrontFifth.History.InteriorMixed

open ChangePoints
open OrdinalAction (Long)

/-- In this range the long branch observes the full breakpoint window and
    all short input histories reach its left endpoint. -/
abbrev Leading (t : Nat) := {n : Nat // 7 ≤ n ∧ n ≤ 2*t-23}

private def start (leading : Leading t) : Nat :=
  SegmentForm.center t leading.val-15

private theorem windowFits (ordinal : OrdinalAdvance s t) (leading : Leading t) :
    start leading+15 < 2*t-6 := by
  have := ordinal.late
  have := leading.property.2
  dsimp [start,SegmentForm.center]
  omega

private def clipIndex (begin : Nat) (i : Fin n) : Fin 16 :=
  ⟨min 15 (i.val-begin),by omega⟩

private def place (begin : Nat) (fit : begin+15 < n) (j : Fin 16) : Fin n :=
  ⟨begin+j.val,by have := j.isLt; omega⟩

private theorem clip_place (begin : Nat) (fit : begin+15 < n) (j : Fin 16) :
    clipIndex begin (place begin fit j) = j := by
  apply Fin.ext
  have := j.isLt
  simp only [clipIndex,place]
  omega

private theorem clip_place_prev (begin : Nat) (fit : begin+15 < n) (j : Fin 16) (positive : 0 < j.val) :
    clipIndex begin (prev (place begin fit j)) = prev j := by
  apply Fin.ext
  have := j.isLt
  simp only [clipIndex,prev,place]
  omega

private theorem changed_at_place [DecidableEq α] (f : Fin 16 → α) (begin : Nat) (fit : begin+15 < n)
    (j : Fin 16) (positive : 0 < j.val) :
    changed (f ∘ clipIndex begin) (place begin fit j) = changed f j := by
  have placed : (place begin fit j).val ≠ 0 := by simp only [place]; omega
  simp only [changed,if_neg placed,if_neg (by omega : j.val ≠ 0),Function.comp_apply,
    clip_place,clip_place_prev _ _ _ positive]

private theorem window_positive (j : Fin 16) (mem : j ∈ window 15 15 (by decide)) : 0 < j.val := by
  obtain ⟨i,eq⟩ := List.mem_ofFn.mp mem
  have bound := i.isLt
  have values := congrArg Fin.val eq
  change 15-i.val = j.val at values
  omega

private def templateSearch [DecidableEq α] (f : Fin 16 → α) : Search f :=
  ⟨window 15 15 (by decide),window_sorted 15 15 (by decide) (by decide),fun j hit => by
    have bound := j.isLt
    have positive : 0 < j.val := by
      apply Classical.byContradiction
      intro nonpos
      simp [changed,show j.val = 0 by omega] at hit
    exact mem_window 15 15 (by decide) j (by omega) (by omega)⟩

private def shiftedSearch [DecidableEq α] (f : Fin 16 → α) (begin : Nat)
    (fit : begin+15 < n) : Search (f ∘ (clipIndex begin : Fin n → Fin 16)) := by
  let stencil := templateSearch f
  refine ⟨stencil.points.map (place begin fit),?_,?_⟩
  · apply List.pairwise_map.mpr
    apply stencil.sorted.imp
    intro a b order
    change begin+b.val < begin+a.val
    omega
  · intro i hit
    have within : begin < i.val ∧ i.val ≤ begin+15 := by
      apply Classical.byContradiction
      intro outside
      have same : clipIndex begin i = clipIndex begin (prev i) := by
        apply Fin.ext
        simp only [clipIndex,prev]
        omega
      simp [changed,Function.comp_apply,same] at hit
    let j : Fin 16 := ⟨i.val-begin,by omega⟩
    have atPoint : place begin fit j = i := Fin.ext (by dsimp [j,place]; omega)
    have positive : 0 < j.val := by dsimp [j]; omega
    rw [← atPoint,changed_at_place f begin fit j positive] at hit
    exact List.mem_map.mpr ⟨j,stencil.complete j hit,atPoint⟩

private theorem shifted_entries [DecidableEq α] (f : Fin 16 → α) (begin : Nat)
    (fit : begin+15 < n) :
    (shiftedSearch f begin fit).entries =
      (templateSearch f).entries.map (fun e => (place begin fit e.1,e.2)) := by
  have support : (shiftedSearch f begin fit).support = (templateSearch f).support.map (place begin fit) := by
    change ((templateSearch f).points.map (place begin fit)).filter (changed (f ∘ clipIndex begin)) = _
    rw [List.filter_map]
    congr 1
    apply List.filter_congr
    intro j mem
    exact changed_at_place f begin fit j (window_positive j mem)
  rw [Search.entries_eq_map,Search.entries_eq_map,support]
  simp only [List.map_map]
  apply List.map_congr_left
  intro j _
  simp only [Function.comp_apply,clip_place]

/-- The sixteen possible histories directly after the first dead cell,
    ordered from the all-dark representative to the history obtained from a capped live suffix. -/
def sample (ordinal : OrdinalAdvance s t) (tail : List FrontStream.Block)
    (j : Fin 16) : OrdinalCode s t :=
  ordinal.machine.advance (ordinal.compress (firstDeadCode t (15-j.val))) tail

def initial (ordinal : OrdinalAdvance s t) (tail : List FrontStream.Block) : OrdinalCode s t :=
  sample ordinal tail 0

theorem read_long (ordinal : OrdinalAdvance s t) (leading : Leading t)
    (tail : List FrontStream.Block) (i : Long t) :
    (SegmentForm.mixed leading.val tail).runWith ordinal.machine (.inl i) =
      sample ordinal tail (clipIndex (start leading) i) := by
  rw [SegmentForm.mixed_longWith]
  unfold sample
  have large := leading.property.2
  have residual : SegmentForm.center t leading.val-i.val =
      15-(clipIndex (start leading) i).val ∨ 15 ≤ SegmentForm.center t leading.val-i.val := by
    simp only [clipIndex,start,SegmentForm.center]
    omega
  rcases residual with same | beyond
  · rw [same]
  · have zero : (clipIndex (start leading) i).val = 0 := by
      simp only [clipIndex,start]
      omega
    rw [zero,Nat.sub_zero]
    simp only [firstDeadCode,dif_neg (Nat.not_lt.mpr beyond),dif_neg (by decide : ¬ 15 < 15)]

theorem read_short (ordinal : OrdinalAdvance s t) (leading : Leading t)
    (tail : List FrontStream.Block) (i : Fin s) :
    (SegmentForm.mixed leading.val tail).runWith ordinal.machine (.inr i) = initial ordinal tail := by
  rw [SegmentForm.mixed_shortWith ordinal i leading.val tail leading.property.1 (by have := leading.property.2; omega)]
  rfl

/-- A tail's initial output and changes measured leftward from its last change. -/
structure Shape (α : Type) where
  initial : α
  events : List (Nat × α)
  deriving DecidableEq

/-- Attach only the absolute location of the last change. A constant has no location. -/
structure Key (α : Type) where
  shape : Shape α
  lastChange : Option Nat
  deriving DecidableEq

private def entryPosition (entries : List (Nat × α)) : Option Nat :=
  entries.head?.map Prod.fst

private def rebase (offset : Nat) (initial : α) (entries : List (Nat × α)) : Key α :=
  let last := entryPosition entries
  ⟨⟨initial,entries.map (fun e => (last.getD 0-e.1,e.2))⟩,last.map (offset+·)⟩

private def Key.absoluteEvents (key : Key α) : List (Nat × α) :=
  key.shape.events.map fun e => (key.lastChange.getD 0-e.1,e.2)

private def shift (offset : Nat) (entries : List (Nat × α)) : List (Nat × α) :=
  entries.map (fun e => (offset+e.1,e.2))

private theorem rebase_shift (offset : Nat) (initial : α) (entries : List (Nat × α)) :
    rebase offset initial entries = rebase 0 initial (shift offset entries) := by
  cases entries with
  | nil => rfl
  | cons first rest =>
    dsimp [rebase,entryPosition,shift,Option.map,Option.getD]
    simp only [Nat.zero_add,Nat.sub_self,Nat.add_sub_add_left,List.map_map]
    apply congrArg (fun events => Key.mk ⟨initial,(0,first.2)::events⟩ (some (offset+first.1)))
    apply List.map_congr_left
    intro e _
    simp only [Function.comp_apply,Nat.add_sub_add_left]

private theorem absolute_rebase (offset : Nat) (initial : α) (entries : List (Nat × α))
    (bounded : ∀ e ∈ entries, e.1 ≤ (entryPosition entries).getD 0) :
    (rebase offset initial entries).absoluteEvents = shift offset entries := by
  cases entries with
  | nil => rfl
  | cons first rest =>
    simp only [Key.absoluteEvents,rebase,entryPosition,shift,List.head?_cons,Option.map_some,Option.getD_some,
      List.map_map]
    apply List.map_congr_left
    intro e mem
    have le := bounded e mem
    change e.1 ≤ first.1 at le
    change (offset+first.1-(first.1-e.1),e.2) = (offset+e.1,e.2)
    congr 1
    omega

@[nospecialize] private def relativeEntries [DecidableEq α] (f : Fin 16 → α) : List (Nat × α) :=
  (templateSearch f).entries.map fun e => (e.1.val,e.2)

private theorem relative_bounded [DecidableEq α] (f : Fin 16 → α) :
    ∀ e ∈ relativeEntries f, e.1 ≤ (entryPosition (relativeEntries f)).getD 0 := by
  unfold relativeEntries
  rw [Search.entries_eq_map]
  simp only [List.map_map,Function.comp_apply]
  have sorted := (templateSearch f).support_sorted
  generalize (templateSearch f).support = points at sorted ⊢
  cases points with
  | nil => simp
  | cons first rest =>
    intro e member
    obtain ⟨j,mem,rfl⟩ := List.mem_map.mp member
    rcases List.mem_cons.mp mem with rfl | inTail
    · exact Nat.le_refl _
    · exact Nat.le_of_lt ((List.pairwise_cons.mp sorted).1 j inTail)

structure Prepared (α : Type) where
  shape : Shape α
  lastInWindow : Option Nat

def Shape.map (f : α → β) (shape : Shape α) : Shape β :=
  ⟨f shape.initial,shape.events.map (fun e => (e.1,f e.2))⟩

theorem Shape.map_injective (f : α → β) (inj : ∀ a b, f a = f b → a = b)
    {left right : Shape α} (same : left.map f = right.map f) : left = right := by
  have initial : left.initial = right.initial := inj _ _ (congrArg Shape.initial same)
  let label (entry : Nat × α) : Nat × β := (entry.1,f entry.2)
  have label_inj (a b : Nat × α) (eq : label a = label b) : a = b :=
    Prod.ext (congrArg (fun p : Nat × β => p.1) eq)
      (inj _ _ (congrArg (fun p : Nat × β => p.2) eq))
  have atEvents : left.events.map label = right.events.map label := congrArg Shape.events same
  have events : left.events = right.events := (List.map_inj_right label_inj).mp atEvents
  cases left
  cases right
  congr

def Prepared.map (f : α → β) (prepared : Prepared α) : Prepared β :=
  ⟨prepared.shape.map f,prepared.lastInWindow⟩

theorem Prepared.map_shape (prepared : Prepared α) (f : α → β) :
    (prepared.map f).shape = prepared.shape.map f := rfl

theorem Prepared.map_last (prepared : Prepared α) (f : α → β) :
    (prepared.map f).lastInWindow = prepared.lastInWindow := rfl

@[nospecialize] def prepareResponses [DecidableEq α] (answers : Vector α 16) : Prepared α :=
  let read := fun j : Fin 16 => answers[j.val]
  let entries := relativeEntries read
  ⟨(rebase 0 (read 0) entries).shape,entryPosition entries⟩

/-- Evaluate the sixteen responses once, before computing consecutive differences. -/
def prepare (ordinal : OrdinalAdvance s t) (tail : List FrontStream.Block) :
    Prepared (OrdinalCode s t) :=
  prepareResponses (Vector.ofFn (sample ordinal tail))

private theorem relativeEntries_map [DecidableEq α] [DecidableEq β] (g : α → β)
    (inj : ∀ a b, g a = g b → a = b) (f : Fin 16 → α) :
    relativeEntries (g ∘ f) = (relativeEntries f).map (fun e => (e.1,g e.2)) := by
  have same : changed (g ∘ f) = changed f := by
    funext i
    by_cases zero : i.val = 0
    · simp only [changed,if_pos zero]
    · have diff : (g (f i) ≠ g (f (prev i))) ↔ (f i ≠ f (prev i)) :=
        ⟨fun ne same => ne (congrArg g same),fun ne same => ne (inj _ _ same)⟩
      simp only [changed,if_neg zero,Function.comp_apply,diff]
  have support : (templateSearch (g ∘ f)).support = (templateSearch f).support := by
    unfold Search.support
    change (window 15 15 (by decide)).filter (changed (g ∘ f)) =
      (window 15 15 (by decide)).filter (changed f)
    rw [same]
  simp only [relativeEntries,Search.entries_eq_map,List.map_map,support]
  rfl

private theorem position_map (g : α → β) (entries : List (Nat × α)) :
    entryPosition (entries.map (fun e => (e.1,g e.2))) = entryPosition entries := by
  cases entries <;> rfl

theorem prepareResponses_map [DecidableEq α] [DecidableEq β] (g : α → β)
    (inj : ∀ a b, g a = g b → a = b) (answers : Vector α 16) :
    prepareResponses (answers.map g) = (prepareResponses answers).map g := by
  let f := fun j : Fin 16 => answers[j.val]
  have read : (fun j : Fin 16 => (answers.map g)[j.val]) = g ∘ f := by
    funext j
    simp only [Vector.getElem_map,Function.comp_apply,f]
  unfold prepareResponses
  dsimp only
  rw [read,relativeEntries_map g inj f]
  simp only [Vector.getElem_map]
  change
    ⟨(rebase 0 (g (f 0)) ((relativeEntries f).map (fun e => (e.1,g e.2)))).shape,
      entryPosition ((relativeEntries f).map (fun e => (e.1,g e.2)))⟩ =
        (⟨(rebase 0 (f 0) (relativeEntries f)).shape,entryPosition (relativeEntries f)⟩ : Prepared α).map g
  simp only [Prepared.map,Shape.map,rebase,position_map,List.map_map]
  rfl

def Prepared.atLeading (prepared : Prepared α) (leading : Leading t) : Key α :=
  ⟨prepared.shape,prepared.lastInWindow.map (start leading+·)⟩

theorem Prepared.atLeading_moving (prepared : Prepared α) (leading : Leading t) :
    (prepared.atLeading leading).lastChange.isSome = prepared.lastInWindow.isSome :=
  Option.isSome_map

theorem Prepared.atLeading_injective (prepared : Prepared α) (present : prepared.lastInWindow.isSome = true)
    {a b : Leading t} (same : prepared.atLeading a = prepared.atLeading b) : a = b := by
  have positions := congrArg (fun key : Key α => key.lastChange) same
  change prepared.lastInWindow.map (start a+·) = prepared.lastInWindow.map (start b+·) at positions
  cases anchor : prepared.lastInWindow with
  | none => simp [anchor] at present
  | some j =>
    rw [anchor] at positions
    have eq : start a+j = start b+j := Option.some.inj positions
    have := a.property.2
    have := b.property.2
    unfold start SegmentForm.center at eq
    exact Subtype.ext (by omega)

/-- A prepared tail can be applied at different lengths without reevaluating its responses. -/
def compile (ordinal : OrdinalAdvance s t) (leading : Leading t)
    (tail : List FrontStream.Block) : Key (OrdinalCode s t) :=
  (prepare ordinal tail).atLeading leading

theorem compile_shape (ordinal : OrdinalAdvance s t) (leading : Leading t)
    (tail : List FrontStream.Block) : (compile ordinal leading tail).shape = (prepare ordinal tail).shape :=
  rfl

private theorem cached_read (ordinal : OrdinalAdvance s t) (tail : List FrontStream.Block) :
    (fun j : Fin 16 => (Vector.ofFn (sample ordinal tail))[j.val]) = sample ordinal tail := by
  funext j
  simp only [Vector.getElem_ofFn]

private theorem compile_rebase (ordinal : OrdinalAdvance s t) (leading : Leading t)
    (tail : List FrontStream.Block) :
    compile ordinal leading tail =
      rebase (start leading) (initial ordinal tail) (relativeEntries (sample ordinal tail)) := by
  unfold compile prepare prepareResponses
  dsimp only
  rw [cached_read]
  rfl

private theorem prepare_last (ordinal : OrdinalAdvance s t) (tail : List FrontStream.Block) :
    (prepare ordinal tail).lastInWindow = entryPosition (relativeEntries (sample ordinal tail)) := by
  unfold prepare prepareResponses
  dsimp only
  rw [cached_read]

theorem lastInWindow_le (ordinal : OrdinalAdvance s t) (tail : List FrontStream.Block)
    (last : (prepare ordinal tail).lastInWindow = some offset) : offset ≤ 15 := by
  rw [prepare_last,relativeEntries] at last
  generalize (templateSearch (sample ordinal tail)).entries = entries at last
  cases entries with
  | nil => contradiction
  | cons entry rest =>
    have eq : entry.1.val = offset := Option.some.inj last
    have := entry.1.isLt
    omega

theorem prepare_events_le (ordinal : OrdinalAdvance s t) (tail : List FrontStream.Block) :
    (prepare ordinal tail).shape.events.length ≤ 15 := by
  simp only [prepare,prepareResponses,rebase,List.length_map]
  let answers := Vector.ofFn (sample ordinal tail)
  let search := templateSearch (fun j : Fin 16 => answers[j.val])
  change (relativeEntries (fun j : Fin 16 => answers[j.val])).length ≤ 15
  simp only [relativeEntries,Search.entries_eq_map,List.length_map]
  exact Nat.le_trans search.support_length_le (by simp only [search,templateSearch,window,List.length_ofFn]; omega)

private def lookupNat (initial : α) (entries : List (Nat × α)) (index : Nat) : α :=
  match entries with
  | [] => initial
  | (position,value)::rest => if position ≤ index then value else lookupNat initial rest index

private theorem lookupNat_entries (initial : α) (entries : List (Fin n × α)) (i : Fin n) :
    lookupNat initial (entries.map fun e => (e.1.val,e.2)) i.val = lookup initial entries i := by
  induction entries with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨p,v⟩ := entry
    simp only [List.map_cons,lookupNat,lookup,ih]

def Key.run (key : Key (OrdinalCode s t)) : OrdinalCode s t → OrdinalCode s t
  | .inl i => lookupNat key.shape.initial key.absoluteEvents i.val
  | .inr _ => key.shape.initial

private theorem shifted_entries_values [DecidableEq α] (f : Fin 16 → α) (begin : Nat)
    (fit : begin+15 < n) :
    (shiftedSearch f begin fit).entries.map (fun e => (e.1.val,e.2)) = shift begin (relativeEntries f) := by
  rw [shifted_entries]
  simp only [relativeEntries,shift,List.map_map]
  rfl

private theorem clip_zero (begin : Nat) (i : Fin n) (atZero : i.val = 0) : clipIndex begin i = 0 := by
  apply Fin.ext
  simp [clipIndex,atZero]

theorem compile_exact (ordinal : OrdinalAdvance s t) (leading : Leading t)
    (tail : List FrontStream.Block) (input : OrdinalCode s t) :
    (compile ordinal leading tail).run input = (SegmentForm.mixed leading.val tail).runWith ordinal.machine input := by
  cases input with
  | inr i =>
    rw [compile_rebase]
    exact (read_short ordinal leading tail i).symm
  | inl i =>
    rw [compile_rebase,read_long]
    have late := ordinal.late
    let zero : Long t := ⟨0,by omega⟩
    let search := shiftedSearch (sample ordinal tail) (start leading) (windowFits ordinal leading)
    have first := clip_zero (start leading) zero rfl
    have fixed : (sample ordinal tail ∘ clipIndex (start leading)) zero = initial ordinal tail := by
      simp only [Function.comp_apply,first,initial]
    change lookupNat (initial ordinal tail)
      (rebase (start leading) (initial ordinal tail) (relativeEntries (sample ordinal tail))).absoluteEvents i.val = _
    rw [absolute_rebase _ _ _ (relative_bounded (sample ordinal tail))]
    change lookupNat (initial ordinal tail) (shift (start leading) (relativeEntries (sample ordinal tail))) i.val = _
    rw [← shifted_entries_values (sample ordinal tail) _ (windowFits ordinal leading),lookupNat_entries,← fixed]
    exact search.lookup_exact zero rfl i

/-- The absolute anchor is also visible in the general canonical action
    key, so candidate translations can be found without a length search. -/
theorem compile_sparseLast (ordinal : OrdinalAdvance s t) (leading : Leading t)
    (tail : List FrontStream.Block) :
    (OrdinalAction.compile ordinal (.mixed leading.val tail)).long.sparseLast =
      (compile ordinal leading tail).lastChange := by
  let f := sample ordinal tail
  let search := shiftedSearch f (start leading) (windowFits ordinal leading)
  rw [OrdinalAction.compile_mixed_sparseLast ordinal _ _ search (read_long ordinal leading tail),
    compile_rebase,rebase_shift]
  have positions := congrArg entryPosition (shifted_entries_values f _ (windowFits ordinal leading))
  change _ = (entryPosition (shift (start leading) (relativeEntries f))).map (0+·)
  rw [← positions]
  change _ = (entryPosition (search.entries.map _)).map (0+·)
  cases search.entries <;> simp [entryPosition]

/-- Match a placed template using stored changes, without invoking the
    history machine again at the candidate position. -/
def Key.matchesOrdinal (placed : Key (OrdinalCode s t)) (target : OrdinalAction.Key s t) : Bool :=
  decide (target.sparseDescriptor =
    some (placed.shape.initial,placed.absoluteEvents,Vector.replicate s placed.shape.initial))

theorem compile_matchesOrdinal_iff (ordinal : OrdinalAdvance s t) (leading : Leading t)
    (tail : List FrontStream.Block) (target : OrdinalAction.Key s t) :
    (compile ordinal leading tail).matchesOrdinal target = true ↔
      OrdinalAction.compile ordinal (.mixed leading.val tail) = target := by
  let f := sample ordinal tail
  let search := shiftedSearch f (start leading) (windowFits ordinal leading)
  have full := OrdinalAction.compile_mixed_descriptor ordinal leading.val tail search (read_long ordinal leading tail)
  have first : (f ∘ clipIndex (start leading)) (OrdinalAction.zeroLong ordinal.late) = initial ordinal tail := by
    change f (clipIndex (start leading) _) = _
    rw [clip_zero _ _ rfl]
    rfl
  have short : (OrdinalAction.compile ordinal (.mixed leading.val tail)).short =
      Vector.replicate s (initial ordinal tail) := by
    apply Vector.ext
    intro j fit
    simp only [OrdinalAction.compile,Vector.getElem_ofFn,Vector.getElem_replicate]
    exact read_short ordinal leading tail ⟨j,fit⟩
  have events : (compile ordinal leading tail).absoluteEvents =
      search.entries.map (fun e => (e.1.val,e.2)) := by
    rw [compile_rebase,absolute_rebase _ _ _ (relative_bounded _)]
    exact (shifted_entries_values f _ (windowFits ordinal leading)).symm
  have initialValue : (compile ordinal leading tail).shape.initial = initial ordinal tail := by
    rw [compile_rebase]; rfl
  rw [first,short,← events,← initialValue] at full
  rw [Key.matchesOrdinal,decide_eq_true_eq,← full,eq_comm]
  exact ⟨OrdinalAction.Key.sparseDescriptor_inj (by rw [full]; rfl),
    congrArg OrdinalAction.Key.sparseDescriptor⟩

/-- Invert a nonconstant prepared template's anchor within the interior window. -/
def Prepared.leadingAt (prepared : Prepared α) (late : 28 ≤ t) (position : Nat) : Option (Leading t) :=
  prepared.lastInWindow.bind fun origin =>
    if within : origin ≤ position ∧ position ≤ origin+(2*t-30) then
      some ⟨2*t-23-(position-origin),by omega,by omega⟩
    else none

theorem Prepared.leadingAt_iff (prepared : Prepared α) (late : 28 ≤ t) (position : Nat)
    (leading : Leading t) :
    prepared.leadingAt late position = some leading ↔ (prepared.atLeading leading).lastChange = some position := by
  have low := leading.property.1
  have high := leading.property.2
  cases anchor : prepared.lastInWindow with
  | none => simp only [Prepared.leadingAt,Prepared.atLeading,anchor,Option.bind,Option.map,reduceCtorEq]
  | some origin =>
    simp only [Prepared.leadingAt,Prepared.atLeading,anchor,Option.bind,Option.map]
    unfold start SegmentForm.center
    split
    · rename_i within
      simp only [Option.some.injEq]
      constructor
      · intro equal
        have values : 2*t-23-(position-origin) = leading.val := congrArg Subtype.val equal
        omega
      · intro equal
        exact Subtype.ext (by dsimp only; omega)
    · rename_i outside
      simp only [reduceCtorEq,Option.some.injEq,false_iff]
      omega

theorem compile_blocks (ordinal : OrdinalAdvance s t) (leading : Leading t)
    (tail : List FrontStream.Block) (code : OrdinalCode s t) :
    (compile ordinal leading tail).run code =
      ordinal.machine.advance code (⟨true,leading.val⟩ :: ⟨false,1⟩ :: tail) :=
  compile_exact ordinal leading tail code

/-- Interior actions agree exactly when their shapes and absolute last changes agree. -/
theorem compile_eq_iff (ordinal : OrdinalAdvance s t) (a b : Leading t)
    (left right : List FrontStream.Block) :
    compile ordinal a left = compile ordinal b right ↔ ∀ code,
      (SegmentForm.mixed a.val left).runWith ordinal.machine code =
        (SegmentForm.mixed b.val right).runWith ordinal.machine code := by
  constructor
  · intro same code
    rw [← compile_exact ordinal a left,← compile_exact ordinal b right,same]
  · intro same
    have late := ordinal.late
    let zero : Long t := ⟨0,by omega⟩
    have first := same (.inl zero)
    rw [read_long,read_long,clip_zero _ _ rfl,clip_zero _ _ rfl] at first
    have initialEq : initial ordinal left = initial ordinal right := first
    have longEq (i : Long t) :
        (sample ordinal left ∘ clipIndex (start a)) i =
          (sample ordinal right ∘ clipIndex (start b)) i := by
      rw [Function.comp_apply,Function.comp_apply,← read_long,← read_long]
      exact same (.inl i)
    have entriesEq := (shiftedSearch (sample ordinal left) (start a) (windowFits ordinal a)).entries_eq
      (shiftedSearch (sample ordinal right) (start b) (windowFits ordinal b)) longEq
    have shifts := congrArg (fun entries : List (Long t × OrdinalCode s t) =>
      entries.map (fun e => (e.1.val,e.2))) entriesEq
    dsimp only at shifts
    rw [shifted_entries_values,shifted_entries_values] at shifts
    rw [compile_rebase,compile_rebase]
    rw [rebase_shift (start a),rebase_shift (start b),initialEq,shifts]

/-- A missing anchor characterizes exactly the actions constant on all histories. -/
theorem constant_iff (ordinal : OrdinalAdvance s t) (leading : Leading t)
    (tail : List FrontStream.Block) :
    (∃ output, ∀ code, (compile ordinal leading tail).run code = output) ↔
      (prepare ordinal tail).lastInWindow = none := by
  constructor
  · rintro ⟨output,same⟩
    have values (j : Fin 16) : sample ordinal tail j = output := by
      let position := place (start leading) (windowFits ordinal leading) j
      simpa only [compile_exact,read_long,position,clip_place] using same (.inl position)
    let constant : Fin 16 → OrdinalCode s t := fun _ => output
    let quiet : Search constant := ⟨[],List.Pairwise.nil,fun j hit => by simp [changed,constant] at hit⟩
    have entries := (templateSearch (sample ordinal tail)).entries_eq quiet values
    rw [prepare_last,relativeEntries,entries]
    simp only [quiet,Search.entries,List.filterMap_nil,List.map_nil,entryPosition,List.head?_nil,Option.map]
  · intro none
    have noEvents : relativeEntries (sample ordinal tail) = [] := by
      rw [prepare_last] at none
      generalize relativeEntries (sample ordinal tail) = entries at none ⊢
      cases entries with
      | nil => rfl
      | cons entry rest => cases none
    refine ⟨initial ordinal tail,fun code => ?_⟩
    rw [compile_rebase,noEvents]
    cases code <;> rfl

/-- For one fixed interior tail a nonconstant action determines the leading length. -/
theorem fixed_tail_eq_iff (ordinal : OrdinalAdvance s t) (a b : Leading t)
    (tail : List FrontStream.Block) :
    compile ordinal a tail = compile ordinal b tail ↔
      a = b ∨ (prepare ordinal tail).lastInWindow = none := by
  cases last : (prepare ordinal tail).lastInWindow with
  | none => simp only [compile,Prepared.atLeading,last,Option.map,or_true]
  | some anchor =>
    simp only [compile,Prepared.atLeading,last,Option.map_some,Option.some.injEq,
      reduceCtorEq,or_false]
    constructor
    · intro same
      have positions := congrArg Key.lastChange same
      have startEq : start a+anchor = start b+anchor := Option.some.inj positions
      have := a.property.2
      have := b.property.2
      unfold start SegmentForm.center at startEq
      exact Subtype.ext (by omega)
    · intro same
      rw [same]

/-- The rightmost breakpoint moves across a full interval of possible indices. -/
theorem place_iff_interval (prepared : Prepared α) (late : 28 ≤ t)
    (anchor : prepared.lastInWindow = some origin) (position : Nat) :
    (∃ leading : Leading t, prepared.atLeading leading = ⟨prepared.shape,some position⟩) ↔
      origin ≤ position ∧ position ≤ origin+(2*t-30) := by
  constructor
  · rintro ⟨leading,eq⟩
    have placed := congrArg Key.lastChange eq
    change prepared.lastInWindow.map (start leading+·) = some position at placed
    rw [anchor] at placed
    have eq' : start leading+origin = position := Option.some.inj placed
    have := leading.property.1
    have := leading.property.2
    simp only [start,SegmentForm.center] at eq'
    omega
  · rintro ⟨lo,hi⟩
    let leading : Leading t := ⟨2*t-23-(position-origin),by omega,by omega⟩
    refine ⟨leading,?_⟩
    unfold Prepared.atLeading
    rw [anchor]
    change (⟨prepared.shape,some (start leading+origin)⟩ : Key α) = _
    have eq : start leading+origin = position := by
      dsimp [start,SegmentForm.center,leading]
      omega
    rw [eq]

/-- Within one nonconstant shape, extremal relative anchors suffice to
    count all attainable absolute positions, even for a large family of tails. -/
theorem family_positions (prepared : β → Prepared α) (late : 28 ≤ t)
    (allowed : β → Prop) (target : Shape α)
    (loTail hiTail : β) (loOK : allowed loTail) (hiOK : allowed hiTail)
    (loShape : (prepared loTail).shape = target) (hiShape : (prepared hiTail).shape = target)
    (loAt : (prepared loTail).lastInWindow = some lo) (hiAt : (prepared hiTail).lastInWindow = some hi)
    (hiBound : hi ≤ 15)
    (extreme : ∀ tail, allowed tail → (prepared tail).shape = target →
      ∀ j, (prepared tail).lastInWindow = some j → lo ≤ j ∧ j ≤ hi)
    (position : Nat) :
    (∃ tail, allowed tail ∧ ∃ leading : Leading t,
      (prepared tail).atLeading leading = ⟨target,some position⟩) ↔
      lo ≤ position ∧ position ≤ hi+(2*t-30) := by
  constructor
  · rintro ⟨tail,ok,leading,found⟩
    have shapeEq : (prepared tail).shape = target := congrArg Key.shape found
    have atPosition : (prepared tail).lastInWindow.map (start leading+·) = some position :=
      congrArg Key.lastChange found
    cases atRel : (prepared tail).lastInWindow with
    | none =>
      rw [atRel] at atPosition
      cases atPosition
    | some j =>
      rw [atRel] at atPosition
      have p : start leading+j = position := Option.some.inj atPosition
      have bounds := leading.property
      have ends := extreme tail ok shapeEq j atRel
      dsimp [start,SegmentForm.center] at p
      omega
  · rintro ⟨afterLo,beforeHi⟩
    by_cases below : position ≤ lo+(2*t-30)
    · obtain ⟨leading,eq⟩ :=
        (place_iff_interval (prepared loTail) late loAt position).mpr ⟨afterLo,below⟩
      exact ⟨loTail,loOK,leading,by simpa only [loShape] using eq⟩
    · obtain ⟨leading,eq⟩ :=
        (place_iff_interval (prepared hiTail) late hiAt position).mpr ⟨by omega,beforeHi⟩
      exact ⟨hiTail,hiOK,leading,by simpa only [hiShape] using eq⟩

end CVLab.FrontFifth.History.InteriorMixed
