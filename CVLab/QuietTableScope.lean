import CVLab.QuietTileSamples

namespace CVLab

open BoundaryMachine

/-- A compact index for retained physical histories. The reverse lookup checks its own answer. -/
structure QuietPortIndex (later count : Nat) where
  ports : Array (QuietPort later)
  positionWidth : Nat
  positions : Nat

namespace QuietPortIndex

variable {later count : Nat}

def portAt (index : QuietPortIndex later count) (k : Fin count) : QuietPort later :=
  index.ports[k.val]?.getD ⟨0, Nat.mul_pos (by decide) (Nat.pow_pos (by decide))⟩

def lookup (index : QuietPortIndex later count) (port : QuietPort later) : Option (Fin count) :=
  let ord := (index.positions >>> (index.positionWidth * port.val)) % 2 ^ index.positionWidth
  if bound : ord < count then
    if index.portAt ⟨ord,bound⟩ = port then some ⟨ord,bound⟩ else none
  else none

theorem lookup_sound (index : QuietPortIndex later count) {p : QuietPort later} {k : Fin count}
    (found : index.lookup p = some k) : index.portAt k = p := by
  dsimp only [lookup] at found
  split at found
  · split at found
    · cases found
      assumption
    · contradiction
  · contradiction

@[nospecialize] def projectColumn (index : QuietPortIndex later count) (pool : List (QuietSample later)) : PortColumn :=
  pool.filterMap fun (state,p) => (index.lookup p).map fun k => (tileSnapshot state, 2 ^ k.val)

theorem projectColumn_correct (index : QuietPortIndex later count)
    (roundtrip : ∀ k, index.lookup (index.portAt k) = some k)
    (pool : List (QuietSample later)) (left : Fin count) (label : Fin 128) :
    (readLabelMask (labelMasks (index.projectColumn pool)) label).testBit left.val = true ↔
      ∃ state, (state,index.portAt left) ∈ pool ∧ tileSnapshot state = label := by
  simp only [projectColumn, labelMasks_member, List.mem_filterMap]
  constructor
  · rintro ⟨mask,⟨⟨state,port⟩,present,projected⟩,bit⟩
    cases found : index.lookup port with
    | none => simp [found] at projected
    | some k =>
      rw [found] at projected
      change some (tileSnapshot state, 2 ^ k.val) = some (label,mask) at projected
      simp only [Option.some.injEq, Prod.mk.injEq] at projected
      have eq : k = left := Fin.ext (by simpa only [← projected.2, Nat.testBit_two_pow, decide_eq_true_eq] using bit)
      subst k
      rw [index.lookup_sound found]
      exact ⟨state,present,projected.1⟩
  · rintro ⟨state,present,reported⟩
    exact ⟨2 ^ left.val,⟨(state,index.portAt left),present,by simp [roundtrip, reported]⟩,
      by simp [Nat.testBit_two_pow]⟩

end QuietPortIndex

/-- Explore only histories reachable from the east boundary, retaining a subset that can also finish. -/
structure QuietScope (later count : Nat) where
  forward : Nat
  index : QuietPortIndex later count
  table : PortTable

namespace QuietScope

variable {later count : Nat} (scope : QuietScope later count)

@[nospecialize] def checkColumn (right : QuietPort later) (pool : List (QuietSample later)) : Bool :=
  let current := scope.index.lookup right
  (pool.all fun sample => scope.forward.testBit sample.2.val &&
    (!(scope.index.lookup sample.2).isSome || current.isSome)) &&
  match current with
  | none => true
  | some k => decide (packPortColumn count (scope.index.projectColumn pool) = packPortColumn count (portColumn scope.table k))

theorem checkColumn_keeps (right : QuietPort later) (pool : List (QuietSample later))
    (checked : scope.checkColumn right pool = true) (sample : QuietSample later) (present : sample ∈ pool) :
    scope.forward.testBit sample.2.val = true ∧
      ((scope.index.lookup sample.2).isSome = true → (scope.index.lookup right).isSome = true) := by
  have all := checked
  simp only [checkColumn, Bool.and_eq_true] at all
  have row := List.all_eq_true.mp all.1 sample present
  simp only [Bool.and_eq_true] at row
  exact ⟨row.1,fun retained => by simpa only [retained, Bool.not_true, Bool.false_or] using row.2⟩

theorem checkColumn_exact (right : Fin count) (pool : List (QuietSample later))
    (roundtrip : ∀ k, scope.index.lookup (scope.index.portAt k) = some k)
    (checked : scope.checkColumn (scope.index.portAt right) pool = true)
    (left : Fin count) (label : Fin 128) :
    (readLabelMask (labelMasks (portColumn scope.table right)) label).testBit left.val = true ↔
      ∃ state, (state,scope.index.portAt left) ∈ pool ∧ tileSnapshot state = label := by
  simp only [checkColumn, roundtrip, Bool.and_eq_true, decide_eq_true_eq] at checked
  have compare := congrArg (fun row : Nat => row.testBit (count * label.val + left.val)) checked.2
  change (packPortColumn count (scope.index.projectColumn pool)).testBit _ =
    (packPortColumn count (portColumn scope.table right)).testBit _ at compare
  rw [packPortColumn_bit _ _ _ _ left.isLt, packPortColumn_bit _ _ _ _ left.isLt] at compare
  rw [← compare]
  exact scope.index.projectColumn_correct roundtrip pool left label

theorem physical_edge (scope : QuietScope later count) (rule : Rule)
    (roundtrip : ∀ k, scope.index.lookup (scope.index.portAt k) = some k)
    (reach : ∀ k, scope.forward.testBit (scope.index.portAt k).val = true)
    (columns : ∀ right : QuietPort later, scope.forward.testBit right.val = true →
      scope.checkColumn right (quietTileSamples rule later right) = true)
    (left right : Fin count) (label : Fin 128) :
    (readLabelMask (labelMasks (portColumn scope.table right)) label).testBit left.val = true ↔
      SpatialTileEndpoint rule (· ∈ fourSlotSeeds) (fun _ _ => True)
        (quietHistory later (scope.index.portAt left)) (quietHistory later (scope.index.portAt right)) label := by
  rw [scope.checkColumn_exact _ _ roundtrip (columns _ (reach right)),
    tileEndpoint_iff_endState]
  simp only [quietTileSamples_exact]

/-- Forward closure and backward trimming suffice for exact endpoint recognition at arbitrary chain length. -/
theorem physical_language (rule : Rule)
    (roundtrip : ∀ k, scope.index.lookup (scope.index.portAt k) = some k)
    (reach : ∀ k, scope.forward.testBit (scope.index.portAt k).val = true)
    (starts : ∀ right : QuietPort later, quietRightBoundary right = true → scope.forward.testBit right.val = true)
    (lefts : ∀ left : QuietPort later, scope.forward.testBit left.val = true → quietLeftBoundary left = true →
      (scope.index.lookup left).isSome = true)
    (columns : ∀ right : QuietPort later, scope.forward.testBit right.val = true →
      scope.checkColumn right (quietTileSamples rule later right) = true)
    (word : List (Fin 128)) :
    let machine := packedEndpointMachine count scope.table
      (packedEndpointBoundary count (quietLeftBoundary ∘ scope.index.portAt))
    machine.emit (machine.run (packedEndpointBoundary count (quietRightBoundary ∘ scope.index.portAt)) word) = true ↔
      QuietPlanarRight rule later word := by
  dsimp only
  have observer := packedEndpointMachine_exact scope.table
    (quietLeftBoundary ∘ scope.index.portAt) (quietRightBoundary ∘ scope.index.portAt) word
  dsimp only at observer
  rw [observer, QuietPlanarRight, quietPlanar_ports]
  simp only [scope.physical_edge rule roundtrip reach columns, Function.comp_apply]
  constructor
  · rintro ⟨path,west,east,edges⟩
    exact ⟨scope.index.portAt ∘ path,west,east,edges⟩
  · rintro ⟨path,west,east,edges⟩
    have travels (i : Fin word.reverse.length) :
        ∃ state, (state,path i.castSucc) ∈ quietTileSamples rule later (path i.succ) := by
      obtain ⟨state,valid,_⟩ := (tileEndpoint_iff_endState _ _ _ _ _).mp (edges i)
      exact ⟨state,(quietTileSamples_exact _ _ _ _ _).mpr valid⟩
    have bounded : ∀ i, scope.forward.testBit (path i).val = true :=
      Fin.reverseInduction (starts _ east) fun i hi => by
        obtain ⟨state,valid⟩ := travels i
        exact (scope.checkColumn_keeps _ _ (columns (path i.succ) hi) (state,path i.castSucc) valid).1
    have retained : ∀ i, (scope.index.lookup (path i)).isSome = true :=
      Fin.induction (lefts _ (bounded 0) west) fun i hi => by
        obtain ⟨state,valid⟩ := travels i
        exact (scope.checkColumn_keeps _ _ (columns _ (bounded i.succ)) (state,path i.castSucc) valid).2 hi
    let coded (i : Fin (word.reverse.length + 1)) : Fin count :=
      (scope.index.lookup (path i)).get (retained i)
    have uncoded (i) : scope.index.portAt (coded i) = path i :=
      scope.index.lookup_sound (Option.some_get (retained i)).symm
    exact ⟨coded,by rw [uncoded]; exact west,by rw [uncoded]; exact east,fun i => by
      rw [uncoded, uncoded]; exact edges i⟩

end QuietScope

end CVLab
