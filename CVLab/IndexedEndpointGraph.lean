import CVLab.PackedEndpointBits

namespace CVLab

open BoundaryMachine

/-- The raw nodes store candidate masks, and the class codes choose a quotient of their transition graph. -/
structure IndexedEndpointGraph (nodes classes : Nat) where
  masks : Array Nat
  width : Nat
  targets : Array Nat
  codes : Array (Fin classes)
  representatives : Array (Fin nodes)

namespace IndexedEndpointGraph

variable {nodes classes : Nat} [NeZero nodes] [NeZero classes]

def mask (graph : IndexedEndpointGraph nodes classes) (state : Fin nodes) : Nat :=
  graph.masks[state.val]!

def code (graph : IndexedEndpointGraph nodes classes) (state : Fin nodes) : Fin classes :=
  graph.codes[state.val]!

def representative (graph : IndexedEndpointGraph nodes classes) (code : Fin classes) : Fin nodes :=
  graph.representatives[code.val]!

def next (graph : IndexedEndpointGraph nodes classes) (label : Fin 128) (state : Fin nodes) : Fin nodes :=
  let raw := (graph.targets[state.val]! >>> (graph.width * label.val)) % 2 ^ graph.width
  ⟨raw % nodes, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne nodes))⟩

def rawMachine (graph : IndexedEndpointGraph nodes classes) (left : Nat) : BoundaryMachine (Fin nodes) (Fin 128) Bool where
  emit state := packedBoundaryAccepts left (graph.mask state)
  advance := graph.next

def compressed (graph : IndexedEndpointGraph nodes classes) (left : Nat) : BoundaryMachine (Fin classes) (Fin 128) Bool where
  emit state := (graph.rawMachine left).emit (graph.representative state)
  advance label state := graph.code (graph.next label (graph.representative state))

@[nospecialize] def rowMatches (graph : IndexedEndpointGraph nodes classes) (ports : Nat) (table : PortTable)
    (state : Fin nodes) : Bool :=
  decide (packedPortStep ports table (graph.mask state) =
    packPortColumn ports ((List.finRange 128).map fun label => (label, graph.mask (graph.next label state))))

@[nospecialize] def tableBounded (ports : Nat) (table : PortTable) : Bool :=
  (List.finRange ports).all fun port => (portColumn table port).all fun entry => decide (entry.2 < 2 ^ ports)

@[nospecialize] def masksBounded (graph : IndexedEndpointGraph nodes classes) (ports : Nat) : Bool :=
  (List.finRange nodes).all fun state => decide (graph.mask state < 2 ^ ports)

@[nospecialize] def rowStable (graph : IndexedEndpointGraph nodes classes) (left : Nat) (state : Fin nodes) : Bool :=
  let rep := graph.representative (graph.code state)
  (graph.rawMachine left).emit state == (graph.rawMachine left).emit rep &&
    (List.finRange 128).all fun label => graph.code (graph.next label state) == graph.code (graph.next label rep)

def rawEncoding (graph : IndexedEndpointGraph nodes classes) (ports : Nat) (table : PortTable) (left : Nat)
    (bounded : tableBounded ports table = true) (stateBounds : graph.masksBounded ports = true)
    (checked : ∀ state, graph.rowMatches ports table state = true) :
    (graph.rawMachine left).Encoding (packedEndpointMachine ports table left) where
  encode := graph.mask
  emit_preserved _ := rfl
  advance_preserved label state :=
    packedPortStep_matches ports table (graph.mask state) (fun lab => graph.mask (graph.next lab state))
      (fun p l m found => of_decide_eq_true (List.all_eq_true.mp
        (List.all_eq_true.mp bounded p (mem_finRange p)) (l,m) found))
      (fun lab => of_decide_eq_true (List.all_eq_true.mp stateBounds _ (mem_finRange (graph.next lab state))))
      (of_decide_eq_true (checked state)) label

def quotientEncoding (graph : IndexedEndpointGraph nodes classes) (left : Nat)
    (stable : ∀ state, graph.rowStable left state = true) :
    (graph.rawMachine left).Encoding (graph.compressed left) where
  encode := graph.code
  emit_preserved state := by
    have trusted := stable state
    simp only [rowStable, Bool.and_eq_true, beq_iff_eq] at trusted
    exact trusted.1.symm
  advance_preserved label state := by
    have trusted := stable state
    simp only [rowStable, Bool.and_eq_true, beq_iff_eq] at trusted
    exact (beq_iff_eq.mp (List.all_eq_true.mp trusted.2 label (mem_finRange label))).symm

/-- An exact table replay together with stable class codes preserves every accepted word. -/
theorem compressed_correct (graph : IndexedEndpointGraph nodes classes) (ports : Nat) (table : PortTable) (left right : Nat)
    (bounded : tableBounded ports table = true) (stateBounds : graph.masksBounded ports = true)
    (checked : ∀ state, graph.rowMatches ports table state = true)
    (stable : ∀ state, graph.rowStable left state = true)
    (start : Fin nodes) (startMask : graph.mask start = right) (word : List (Fin 128)) :
    (graph.compressed left).emit ((graph.compressed left).run (graph.code start) word) =
      (packedEndpointMachine ports table left).emit ((packedEndpointMachine ports table left).run right word) := by
  let exactGraph := graph.rawEncoding ports table left bounded stateBounds checked
  let quotient := graph.quotientEncoding left stable
  have root := exactGraph.run_preserved start word
  change (packedEndpointMachine ports table left).run (graph.mask start) word = _ at root
  rw [startMask] at root
  change (graph.compressed left).emit ((graph.compressed left).run (quotient.encode start) word) = _
  rw [quotient.run_preserved, quotient.emit_preserved, root, exactGraph.emit_preserved]

end IndexedEndpointGraph

def recognitionProfileCode (profile : List Bool) : Nat :=
  profile.foldr (fun bit code => (if bit then 1 else 0) + 2 * code) 0

theorem distinct_profiles_of_codes (profiles : List (List Bool))
    (different : (profiles.map recognitionProfileCode).Nodup) : profiles.Nodup := by
  apply (List.pairwise_map.mp different).imp
  intro a b differs same
  exact differs (congrArg recognitionProfileCode same)

theorem endpoint_verify_blocks {nodes blockSize : Nat} (positive : 0 < blockSize) (check : Fin nodes → Bool)
    (verified : ∀ start : Fin ((nodes + blockSize - 1) / blockSize), ∀ offset : Fin blockSize,
      ∀ inside : blockSize * start.val + offset.val < nodes, check ⟨_, inside⟩ = true) :
    ∀ state, check state = true := by
  intro state
  have width : state.val / blockSize < (nodes + blockSize - 1) / blockSize := by
    apply Nat.lt_of_succ_le
    apply (Nat.le_div_iff_mul_le positive).mpr
    rw [Nat.succ_mul]
    have split := Nat.mod_add_div state.val blockSize
    have actual := state.isLt
    rw [Nat.mul_comm blockSize (state.val / blockSize)] at split
    omega
  let start : Fin ((nodes + blockSize - 1) / blockSize) := ⟨state.val / blockSize, width⟩
  let offset : Fin blockSize := ⟨state.val % blockSize, Nat.mod_lt _ positive⟩
  have eq : blockSize * start.val + offset.val = state.val := by
    dsimp [start, offset]
    rw [Nat.add_comm, Nat.mod_add_div]
  have inside : blockSize * start.val + offset.val < nodes := eq ▸ state.isLt
  exact (show (⟨_, inside⟩ : Fin nodes) = state from Fin.ext eq) ▸ verified start offset inside

end CVLab
