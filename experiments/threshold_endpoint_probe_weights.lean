import CVLab.ThresholdWeightedProbeCertificate
import CVLab.SingleSeamConditionalBudget

open CVLab CVLab.HighLifeRowBlocks CVLab.HighLifeRowBlocks.Clause CVLab.ThresholdSeamClosure
open CVLab.ThresholdSeamClosure.EndpointSignatures
open CVLab.IndependentChainConditionalBudget (Layout Port)
open CVLab.DelayedBlocks.Dense.Named.LifeHistory.RectangleCover

private abbrev smallWidths : Fin 2 → Nat := fun _ => 2

private def edges : List (Seam smallWidths) :=
  [⟨0,0,1,0⟩,⟨0,0,1,1⟩,⟨0,1,1,0⟩,⟨0,1,1,1⟩,
   ⟨1,0,0,0⟩,⟨1,0,0,1⟩,⟨1,1,0,0⟩,⟨1,1,0,1⟩,
   ⟨0,1,0,0⟩,⟨1,1,1,0⟩]

private def small : IO Unit := do
  let layout := Layout.build smallWidths
  let ports := List.finRange layout.size
  let mut compared := 0
  for mask in [:2^edges.length] do
    let selected := edges.zipIdx.filterMap fun (e,i) => if mask.testBit i then some e else none
    let dense := denseRoot selected layout
    for probeBits in [:2^layout.size] do
      let outer := ports.filter fun i => probeBits.testBit i.val
      let named := outer.map layout.port
      let baseline := dense.signatureHistogram outer
      let compressed := weightedPieces selected named
      let all := (baseline.map Prod.fst) ++ (compressed.map Prod.fst)
      unless all.all (fun sig => pieceWeight compressed sig == ProbeSignature.weightOf baseline sig) &&
          ports.all (fun i => dense.probeSignature outer i == signature selected named (layout.name i)) do
        throw (IO.userError s!"endpoint weights diverged for seam mask {mask} and first-batch mask {probeBits}")
      compared := compared+1
  IO.println s!"Compared {compared} compressed histograms with the dense port reference, including cyclic seams and holes."

private def repeated : IO Unit := do
  let widths : Fin 1 → Nat := fun _ => 8
  let layout := Layout.build widths
  let seams : List (Seam widths) := [⟨0,6,0,2⟩]
  let port : Port widths := ⟨0,4⟩
  let out := (List.finRange layout.size).filter fun i => layout.name i == portName port
  let once := weightedPieces seams [port]
  let twice := weightedPieces seams [port,port]
  unless pieceWeight (weightedPieces seams []) [] == 4 &&
      (once.map Prod.snd).sum == 3 && (twice.map Prod.snd).sum == 3 && out.length == 1 do
    throw (IO.userError "an observed marker inside a hole did not remove its entire class")
  IO.println "A backward seam collapsed five markers into one class. Observing inside it removed that class, even with a repeated probe."

private def physical : IO Unit := do
  let layout := Layout.build smallWidths
  let selected : List (Seam smallWidths) := [⟨0,1,1,0⟩,⟨1,0,0,0⟩]
  let root := denseRoot selected layout
  for x in List.finRange 3 do
    for y in List.finRange 3 do
      let t : IndependentGliderQueries.Thresholds smallWidths := Fin.cases x fun _ => y
      let expected := selected.all fun e => (t e.src).val > e.trigger.val || (t e.dst).val ≤ e.target.val
      for rule in [life,highLife] do
        let grid := evolve rule 3 ((IndependentGliderQueries.grid smallWidths t).decode 0)
        let sample := fun i =>
          let port := layout.port i
          grid (Glider.marker 3 port.1.val port.2.val)
        unless root.check sample == expected do throw (IO.userError "physical markers did not preserve seam admission")
  IO.println "Compared all nine threshold pairs with the actual Life and HighLife markers at step three."

private abbrev big : Nat := 2^128-1
private abbrev wideWidths : Fin 2 → Nat := fun _ => big

private def markedL : Port wideWidths := ⟨0,⟨big-2,by decide⟩⟩
private def markedR : Port wideWidths := ⟨1,⟨1,by decide⟩⟩
private def wideSeams : List (Seam wideWidths) := [⟨0,markedL.2,1,markedR.2⟩]
private def wideProbes := [markedL,markedR]
private def widePieces := weightedPieces wideSeams wideProbes

private def ll : ProbeSignature := [(true,false),(true,false)]
private def lh : ProbeSignature := [(false,true),(false,false)]
private def rl : ProbeSignature := [(false,false),(true,false)]
private def rh : ProbeSignature := [(false,true),(false,true)]
private def expectedPieces := [(ll,big-2),(lh,1),(rl,1),(rh,big-2)]

private def wideCertificate : WeightedProbeCertificate :=
  ⟨[ll,rl],[⟨[ll,rh],big-3⟩,⟨[ll,lh],1⟩,⟨[rl,rh],1⟩]⟩

private theorem wide_checked : wideCertificate.check expectedPieces = true := by decide

private theorem wide_bound : wideCertificate.bound = 2^128-2 := by decide

private theorem wide_threshold_budget (b : Nat) :
    SingleSeamConditionalBudget.HasSecondBudget markedL.2 markedR.2 b ↔ 2^128-2 ≤ b := by
  rw [SingleSeamConditionalBudget.secondBudget_exact]
  have budget := SingleSeamConditionalBudget.asymmetric_worst big (by decide)
  change SingleSeamConditionalBudget.worst (⟨big-2,by decide⟩ : Fin big) (⟨1,by decide⟩ : Fin big) ≤ b ↔ _
  rw [budget]
  rfl

private def wide : IO Unit := do
  unless verifyWidth wideSeams wideProbes wideCertificate == some ((2^128 : Nat)-2) &&
      widePieces == expectedPieces &&
      (verifyWidth wideSeams wideProbes {wideCertificate with cover := wideCertificate.cover.tail}).isNone do
    throw (IO.userError "the compressed certificate failed its size, budget or rejection check")
  IO.println s!"Four weighted pieces certified worst second-batch budget {wideCertificate.bound} on two 128-bit threshold domains."

def main : IO Unit := do
  small
  repeated
  physical
  wide
