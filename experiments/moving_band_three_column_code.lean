import CVLab.MovingBandSeamQuotient

open CVLab
open CVLab.CausalColumnSeam.ExteriorCut (MovingBand)
open CVLab.CausalColumnSeam.ExteriorCut.MovingBand
open CVLab.CausalColumnSeam.ExteriorCut.MovingBand.ThreeColumnSeam

#guard codeCount false == 30
#guard codeCount true == 31

private def donor (below : Bool) (entry : CatalogueEntry) : MovingBand 2 :=
  (if below then (⟨entry.seed,entry.partner⟩ : PairSeed) else ⟨entry.partner,entry.seed⟩).donor

private def agreesOnCatalogue (high : Bool) : Bool :=
  (catalogue high).all fun l =>
    (catalogue high).all fun r =>
      let a := donor true l
      let b := donor false r
      let direct := checkContext high true a b
      decode high true (encode high true a) b == direct &&
        decode high false (encode high false b) a == direct

#guard agreesOnCatalogue false
#guard agreesOnCatalogue true

private def rejected : MovingBand 2 := fun y x => y == 0 && x.val == 0

#guard (catalogue false).all fun e => !(decode false true (encode false true rejected) (donor false e))
#guard (catalogue true).all fun e => !(decode true false (encode true false rejected) (donor true e))

private def shiftedRepresentatives (high : Bool) (cut : Int) : Nat :=
  let rule := if high then highLife else life
  let sources := rejected :: ((catalogue high).map (donor true))
  let shifted := sources.map fun band => band.reindexRows false cut
  (SeamChain.representatives rule none (some cut) shifted).length

#guard shiftedRepresentatives false (-1000000000000) == 30
#guard shiftedRepresentatives true 1000000000000 == 31
