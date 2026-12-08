import Std

namespace CVLab.BoundedOrdinalJump

/-- The greatest required endpoint and the cursor after a block of successful advances. -/
structure Block where
  last : Nat
  target : Option Nat

def Block.join (left right : Block) : Block := ⟨max left.last right.last,right.target⟩

theorem Block.join_assoc (a b c : Block) : (a.join b).join c = a.join (b.join c) := by
  simp [Block.join,Nat.max_assoc]

abbrev Table := Array (Option Block)

def Table.raw (rows : Table) (cursor : Option Nat) : Option Block :=
  cursor.bind fun i => rows[i]?.join

def Table.read (rows : Table) (limit : Nat) (cursor : Option Nat) : Option (Option Nat) :=
  ((rows.raw cursor).filter fun block => decide (block.last ≤ limit)).map Block.target

private def Table.pair (rows : Table) (first : Option Block) : Option Block := do
  let first ← first
  let second ← rows.raw first.target
  pure (first.join second)

def Table.double (rows : Table) : Table := rows.map rows.pair

private theorem Table.raw_double (rows : Table) (cursor : Option Nat) :
    rows.double.raw cursor = rows.pair (rows.raw cursor) := by
  cases cursor with
  | none => rfl
  | some i =>
    unfold Table.raw Table.double
    simp only [Option.bind_some,Array.getElem?_map]
    cases hit : rows[i]? <;> simp [hit,Table.pair,Option.join,Option.map,bind,Option.bind]

theorem Table.read_double (rows : Table) (limit : Nat) (cursor : Option Nat) :
    rows.double.read limit cursor = (rows.read limit cursor).bind (rows.read limit) := by
  simp only [Table.read,Table.raw_double]
  cases found : rows.raw cursor with
  | none => rfl
  | some first =>
    cases later : rows.raw first.target with
    | none => by_cases fits : first.last ≤ limit <;> simp [Table.read,Table.pair,Option.filter,later,fits,bind,Option.bind]
    | some second =>
      by_cases earlyFits : first.last ≤ limit <;> by_cases lateFits : second.last ≤ limit <;>
        simp [Table.read,Table.pair,Block.join,Option.filter,Option.map,later,earlyFits,lateFits,Nat.max_le,bind,Option.bind]

/-- Take exactly `n` successful advances, where an empty result means the requested prefix failed. -/
def advance (step : Option Nat → Option (Option Nat)) : Nat → Option Nat → Option (Option Nat)
  | 0, cursor => some cursor
  | n+1, cursor => (step cursor).bind (advance step n)

theorem advance_add (step : Option Nat → Option (Option Nat)) (m n : Nat) (cursor : Option Nat) :
    advance step (m+n) cursor = (advance step m cursor).bind (advance step n) := by
  induction m generalizing cursor with
  | zero => rw [Nat.zero_add,advance]; rfl
  | succ m ih =>
    rw [Nat.succ_add,advance,advance,Option.bind_assoc]
    cases first : step cursor with
    | none => rfl
    | some dest => exact ih dest

structure Layer (stepAt : Nat → Option Nat → Option (Option Nat)) where
  width : Nat
  table : Table
  exactAt : ∀ limit cursor, table.read limit cursor = advance (stepAt limit) width cursor

private def Layer.double {stepAt : Nat → Option Nat → Option (Option Nat)} (layer : Layer stepAt) : Layer stepAt :=
  ⟨layer.width+layer.width,layer.table.double,fun limit cursor => by
    rw [Table.read_double,advance_add,layer.exactAt]
    exact congrArg ((advance (stepAt limit) layer.width cursor).bind ·) (funext (layer.exactAt limit))⟩

private def descending {stepAt : Nat → Option Nat → Option (Option Nat)} : List (Layer stepAt) → Prop
  | [] => True
  | layer::rest => layer.width = 2^rest.length ∧ descending rest

private def pushLayers {stepAt : Nat → Option Nat → Option (Option Nat)} :
    Nat → Layer stepAt → List (Layer stepAt) → List (Layer stepAt)
  | 0, _, acc => acc
  | n+1, layer, acc => pushLayers n layer.double (layer::acc)

private theorem pushLayers_spec {stepAt : Nat → Option Nat → Option (Option Nat)} (height : Nat)
    (layer : Layer stepAt) (acc : List (Layer stepAt)) (valid : descending acc) (width : layer.width = 2^acc.length) :
    descending (pushLayers height layer acc) ∧ (pushLayers height layer acc).length = acc.length+height := by
  induction height generalizing layer acc with
  | zero => exact ⟨valid,by simp [pushLayers]⟩
  | succ height ih =>
    have doubled : layer.double.width = 2^(layer::acc).length := by
      simp [Layer.double,width,Nat.pow_succ,Nat.mul_two]
    obtain ⟨inOrder,size⟩ := ih layer.double (layer::acc) ⟨width,valid⟩ doubled
    exact ⟨inOrder,by simp only [pushLayers,size,List.length_cons]; omega⟩

/-- Shared tables from the largest power of two down to one successful advance. -/
structure Index (stepAt : Nat → Option Nat → Option (Option Nat)) where
  private mk ::
  private layers : List (Layer stepAt)
  private ordered : descending layers

private def Layer.one (rows : Table) : Layer rows.read := ⟨1,rows,fun limit cursor => by
  simp only [advance]
  cases rows.read limit cursor <;> rfl⟩

def Index.prepare (rows : Table) (height : Nat) : Index rows.read :=
  ⟨pushLayers height (Layer.one rows) [],(pushLayers_spec height (Layer.one rows) [] trivial rfl).1⟩

private theorem Index.prepare_length (rows : Table) (height : Nat) : (Index.prepare rows height).layers.length = height := by
  simpa only [Index.prepare,List.length_nil,Nat.zero_add] using (pushLayers_spec height (Layer.one rows) [] trivial rfl).2

def Index.capacity (index : Index stepAt) : Nat := 2^index.layers.length

theorem Index.prepare_capacity (rows : Table) (height : Nat) : (Index.prepare rows height).capacity = 2^height := by
  rw [Index.capacity,Index.prepare_length]

private def skipLayers {stepAt : Nat → Option Nat → Option (Option Nat)} (limit : Nat) :
    List (Layer stepAt) → Nat → Option Nat → Nat × Option Nat
  | [], _, cursor => (0,cursor)
  | layer::rest, bound, cursor =>
    if layer.width ≤ bound then
      match layer.table.read limit cursor with
      | some dest =>
        let more := skipLayers limit rest (bound-layer.width) dest
        (layer.width+more.1,more.2)
      | none => skipLayers limit rest (layer.width-1) cursor
    else skipLayers limit rest bound cursor

structure Longest (step : Option Nat → Option (Option Nat)) (bound : Nat) (cursor : Option Nat) where
  count : Nat
  target : Option Nat
  bounded : count ≤ bound
  exactAt : advance step count cursor = some target
  maximal : ∀ n, n ≤ bound → (advance step n cursor).isSome = true → n ≤ count

private theorem skipLayers_spec {stepAt : Nat → Option Nat → Option (Option Nat)} (limit : Nat)
    (layers : List (Layer stepAt)) (ordered : descending layers) (bound : Nat) (fits : bound < 2^layers.length)
    (cursor : Option Nat) :
    let result := skipLayers limit layers bound cursor
    result.1 ≤ bound ∧ advance (stepAt limit) result.1 cursor = some result.2 ∧
      ∀ n, n ≤ bound → (advance (stepAt limit) n cursor).isSome = true → n ≤ result.1 := by
  induction layers generalizing bound cursor with
  | nil =>
    have zero : bound = 0 := by simpa using fits
    subst bound
    exact ⟨Nat.le_refl _,rfl,fun _ le _ => le⟩
  | cons layer rest ih =>
    obtain ⟨width,inOrder⟩ := ordered
    have budget : bound < layer.width+layer.width := by
      simpa only [List.length_cons,Nat.pow_succ,Nat.mul_two,← width] using fits
    have positive : 0 < layer.width := width ▸ Nat.two_pow_pos _
    by_cases usable : layer.width ≤ bound
    · rw [skipLayers,if_pos usable]
      cases reached : layer.table.read limit cursor with
      | none =>
        dsimp only
        have fail := (layer.exactAt limit cursor).symm.trans reached
        obtain ⟨short,done,maximal⟩ := ih inOrder (layer.width-1) (by omega) cursor
        refine ⟨by omega,done,fun n nFits hit => maximal n ?_ hit⟩
        apply Nat.le_of_not_gt
        intro large
        have eq : n = layer.width+(n-layer.width) := by omega
        rw [eq,advance_add,fail] at hit
        contradiction
      | some dest =>
        dsimp only
        have reached' := (layer.exactAt limit cursor).symm.trans reached
        obtain ⟨short,done,maximal⟩ := ih inOrder (bound-layer.width) (by omega) dest
        refine ⟨by omega,?_,fun n nFits hit => ?_⟩
        · rw [advance_add,reached']
          exact done
        · by_cases large : layer.width ≤ n
          · have eq : n = layer.width+(n-layer.width) := by omega
            have tailFits : n-layer.width ≤ bound-layer.width := by omega
            rw [eq,advance_add,reached'] at hit
            have tailBound := maximal (n-layer.width) tailFits hit
            omega
          · omega
    · rw [skipLayers,if_neg usable]
      exact ih inOrder bound (by omega) cursor

/-- Find a longest successful prefix within the budget. -/
def Index.longest (index : Index stepAt) (limit bound : Nat) (fits : bound < index.capacity)
    (cursor : Option Nat) : Longest (stepAt limit) bound cursor :=
  let found := skipLayers limit index.layers bound cursor
  let spec := skipLayers_spec limit index.layers index.ordered bound fits cursor
  ⟨found.1,found.2,spec.1,spec.2.1,spec.2.2⟩

end CVLab.BoundedOrdinalJump
