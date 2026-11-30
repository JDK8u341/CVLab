import CVLab.TwoStepSpatial
import CVLab.PackedEndpointBits

namespace CVLab

open BoundaryMachine

def indexedFinishRead (table : Array (Array (Fin 128))) (index : Array Nat)
    (mid : Fin 512) (west : Fin 4) (east : Fin 6) (drive : Fin 2) : Fin 128 :=
  table[index[mid.val]!]![12 * west.val + 2 * east.val + drive.val]!

def finishReadRow (rule : Rule) (table : Array (Array (Fin 128))) (index : Array Nat) (mid : Fin 512) : Bool :=
  (List.finRange 4).all fun west => (List.finRange 6).all fun east => (List.finRange 2).all fun drive =>
    indexedFinishRead table index mid west east drive == finishRead rule mid west east drive

theorem twoStepVerifyBlocks (check : TwoStepPort → Bool)
    (each : ∀ block : Fin 24, ∀ low : Fin 6,
      check ⟨6 * block.val + low.val, by have := block.isLt; have := low.isLt; omega⟩ = true) :
    ∀ port : TwoStepPort, check port = true := by
  intro port
  let block : Fin 24 := ⟨port.val / 6, by have := port.isLt; omega⟩
  let low : Fin 6 := ⟨port.val % 6, Nat.mod_lt _ (by decide)⟩
  have same : (⟨6 * block.val + low.val, by have := block.isLt; have := low.isLt; omega⟩ : TwoStepPort) = port := by
    apply Fin.ext
    dsimp [block, low]
    omega
  exact same ▸ each block low

def packedSamples (samples : List TwoStepSample) : PortColumn :=
  samples.map fun (label,out) => (label, 2 ^ out.val)

theorem packedSamples_exact (samples : List TwoStepSample) (label : Fin 128) (left : TwoStepPort) :
    (readLabelMask (labelMasks (packedSamples samples)) label).testBit left.val = true ↔
      (label,left) ∈ samples := by
  simp only [packedSamples, labelMasks_member, List.mem_map, Prod.exists, Prod.mk.injEq, Nat.testBit_two_pow, decide_eq_true_eq]
  constructor
  · rintro ⟨mask, ⟨value, port, present, rfl, rfl⟩, bits⟩
    have eq : port = left := Fin.ext (by simpa only [Nat.testBit_two_pow, decide_eq_true_eq] using bits)
    exact eq ▸ present
  · intro given
    exact ⟨2 ^ left.val, ⟨label, left, given, rfl, rfl⟩, by simp [Nat.testBit_two_pow]⟩

structure TwoStepSamplesCertificate where
  middle : Array (List MiddleSample)
  finish : Array (Array (Fin 128))
  index : Array Nat
  columns : PortTable

namespace TwoStepSamplesCertificate

def samples (certificate : TwoStepSamplesCertificate) (right : TwoStepPort) : List TwoStepSample :=
  finishSamplesWith (indexedFinishRead certificate.finish certificate.index)
    certificate.middle[(firstWest right).val]! right

def checkedColumn (certificate : TwoStepSamplesCertificate) (right : TwoStepPort) : Bool :=
  decide (packPortColumn 144 (packedSamples (certificate.samples right)) =
    packPortColumn 144 (portColumn certificate.columns right))

theorem exactColumn (certificate : TwoStepSamplesCertificate) (rule : Rule)
    (midExact : ∀ inp : Fin 6, middleSamples rule inp = certificate.middle[inp.val]!)
    (physical : ∀ row : MiddleSample, (∃ inp : Fin 6, row ∈ certificate.middle[inp.val]!) →
      finishReadRow rule certificate.finish certificate.index row.1 = true)
    (certified : ∀ right, certificate.checkedColumn right = true)
    (left right : TwoStepPort) (label : Fin 128) :
    (readLabelMask (labelMasks (portColumn certificate.columns right)) label).testBit left.val = true ↔
      SpatialTileEndpoint rule (· ∈ fourSlotSeeds) (fun _ _ => True)
        (twoStepHistory left) (twoStepHistory right) label := by
  have eq := congrArg (fun packed : Nat => packed.testBit (144 * label.val + left.val)) (of_decide_eq_true (certified right))
  change (packPortColumn 144 (packedSamples (certificate.samples right))).testBit _ =
    (packPortColumn 144 (portColumn certificate.columns right)).testBit _ at eq
  rw [packPortColumn_bit _ _ _ _ left.isLt, packPortColumn_bit _ _ _ _ left.isLt] at eq
  rw [← eq, packedSamples_exact]
  unfold samples
  have checked (entry : MiddleSample) (inColumn : entry ∈ certificate.middle[(firstWest right).val]!) (w : Fin 4)
      (e : Fin 6) (d : Fin 2) :
      indexedFinishRead certificate.finish certificate.index entry.1 w e d = finishRead rule entry.1 w e d := by
    have test := physical entry ⟨firstWest right,inColumn⟩
    exact beq_iff_eq.mp (List.all_eq_true.mp
      (List.all_eq_true.mp (List.all_eq_true.mp test w (mem_finRange w)) e (mem_finRange e)) d (mem_finRange d))
  rw [finishSamples_agree rule _ _ _ checked, ← midExact (firstWest right)]
  exact twoStepSamples_exact rule left right label

theorem machine_exact (certificate : TwoStepSamplesCertificate) (rule : Rule)
    (midExact : ∀ inp : Fin 6, middleSamples rule inp = certificate.middle[inp.val]!)
    (physical : ∀ row : MiddleSample, (∃ inp : Fin 6, row ∈ certificate.middle[inp.val]!) →
      finishReadRow rule certificate.finish certificate.index row.1 = true)
    (certified : ∀ right, certificate.checkedColumn right = true) (word : List (Fin 128)) :
    let model := packedEndpointMachine 144 certificate.columns (packedEndpointBoundary 144 twoStepLeftBoundary)
    model.emit (model.run (packedEndpointBoundary 144 twoStepRightBoundary) word) = true ↔ TwoStepPlanarRight rule word := by
  dsimp only
  have rows := packedEndpointMachine_exact certificate.columns twoStepLeftBoundary twoStepRightBoundary word
  dsimp only at rows
  rw [rows, TwoStepPlanarRight, twoStepPlanar_ports]
  simp only [certificate.exactColumn rule midExact physical certified]

end TwoStepSamplesCertificate

end CVLab
