import CVLab.CausalColumnSeam
import CVLab.FiniteBoard
import CVLab.PackedStencilCone

namespace CVLab.CausalColumnSeam


private def ruleFor (high : Bool) : Rule := if high then highLife else life

private def probe (pattern : Nat) : Config := fun p =>
  if 0 ≤ p.1 ∧ p.1 ≤ 5 ∧ -3 ≤ p.2 ∧ p.2 ≤ 3 then
    pattern.testBit (7*p.1.toNat+(p.2+3).toNat) else false

private def response (high : Bool) (word : Fin 128) (pattern : Nat) : Bool :=
  readout (ruleFor high) 2 (signal (height := 1) (delay := 2) (BitVec.ofFin word)) (probe pattern) 0

private def box : PlanarRaster := ⟨(-1,-3),7,7⟩

private def initial (word : Fin 128) (pattern : Nat) : Config :=
  selectSites (fun p => decide (p.1 < 0))
    (fun p => signal (height := 1) (delay := 2) (BitVec.ofFin word) p.2) (probe pattern)

private def packed (word : Fin 128) (pattern : Nat) : BitVec box.capacity :=
  BitVec.ofNat _ (packBits
    (fun i => initial word pattern (((i%7 : Nat) : Int)-1,((i/7 : Nat) : Int)-3)) 0 49)

private def replayPacked (high : Bool) (word : Fin 128) (pattern : Nat) : Bool :=
  box.read (StencilCompletion.runWords box high 3 (packed word pattern)) (2,0)

private theorem replay_exact (high : Bool) (word : Fin 128) (pattern : Nat) :
    replayPacked high word pattern = response high word pattern := by
  unfold replayPacked
  rw [StencilCompletion.runWords_inset box high _ 3 (2,0) (by decide)]
  change evolve (ruleFor high) 3 (box.read (packed word pattern)) (2,0) =
    evolve (ruleFor high) 3 (initial word pattern) (2,0)
  apply evolve_local
  intro site close
  have inside : box.contains site := by
    change inRect (-1,-3) 7 7 site
    omega
  have fitsBox := PlanarRaster.index_lt inside
  have fits : box.index site < 49 := fitsBox
  change box.read (packed word pattern) site = _
  simp only [PlanarRaster.read,inside,decide_true,Bool.true_and,packed,
    BitVec.getLsbD_ofNat,decide_eq_true fitsBox,testBit_packBits,fits,Nat.zero_add,Nat.zero_le,if_true,and_self]
  have x : (site.1+1).toNat < 7 := by omega
  have y : 0 ≤ site.2+3 := by omega
  have xLo : 0 ≤ site.1+1 := by omega
  change initial word pattern (((((site.1+1).toNat+7*(site.2+3).toNat)%7 : Nat) : Int)-1,
    ((((site.1+1).toNat+7*(site.2+3).toNat)/7 : Nat) : Int)-3) = _
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt x,Nat.add_mul_div_left _ _ (by decide),
    Nat.div_eq_of_lt x,Nat.zero_add,Int.toNat_of_nonneg xLo,Int.toNat_of_nonneg y]
  congr 1
  exact Prod.ext (by omega) (by omega)

private def replaySample (high : Bool) (sample : Nat × Nat) : Bool :=
  (List.finRange 128).all fun word => replayPacked high word sample.1 == sample.2.testBit word.val

private def lifeProbes0 : List (Nat × Nat) :=
  [(3786673627199,313619537180098602907179764964257693696),
   (4093767777553,276701161105643274255),
   (615030915796,5211549606977258073942579058851827),
   (1675039678185,338953117533240178748585346390621618191)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem lifeProbes0_replay : lifeProbes0.all (replaySample false) = true := by
  decide +kernel

private def lifeProbes1 : List (Nat × Nat) :=
  [(3359903390080,320592188461283230073382250411616834559),
   (4321523436024,40),
   (932000505907,1407178346705864405257698759899317120),
   (3341820492516,1188422442417884802763519426815)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem lifeProbes1_replay : lifeProbes1.all (replaySample false) = true := by
  decide +kernel

private def lifeProbes2 : List (Nat × Nat) :=
  [(2496278834705,29357692657975865966121828304830857216),
   (4045766947241,337296492069669912969737290540139937791),
   (3426863547029,255232525363069498714590312684111003660),
   (2374660036965,340204159217139173423733827401159802880)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem lifeProbes2_replay : lifeProbes2.all (replaySample false) = true := by
  decide +kernel

private def lifeProbes3 : List (Nat × Nat) :=
  [(2372056227395,309590231231499101709889094099973761255),
   (1933637263931,62632001936265467427166480598241279),
   (2096060710223,340282366841710300930663525760219742206),
   (4253239917849,29362887173250860895574686682708383260)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem lifeProbes3_replay : lifeProbes3.all (replaySample false) = true := by
  decide +kernel

private def lifeProbes4 : List (Nat × Nat) :=
  [(1472584073680,2741532741925585681246593128278786048),
   (1484267077789,255211775190703847611366013629108322304),
   (2695909423493,84988488793341983985838140560725032963),
   (4253453568005,83080553557590661753792458363175728)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem lifeProbes4_replay : lifeProbes4.all (replaySample false) = true := by
  decide +kernel

private def lifeProbes5 : List (Nat × Nat) :=
  [(2292587647001,148873554577641387158976185351303856112),
   (3934458666579,30676557927350342541084614774771423208),
   (4135932364200,5192296859744048596331779833462800),
   (619623673344,335983064070423436434645423483856617664)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem lifeProbes5_replay : lifeProbes5.all (replaySample false) = true := by
  decide +kernel

private def lifeProbes6 : List (Nat × Nat) :=
  [(1050266655256,4091592991095453884508380247341924563),
   (2405806020119,5192376089115156638891766718529537),
   (1234811125066,172215830534876513952568716434680549375),
   (3737101091215,319030296829696991167084932471479009292)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem lifeProbes6_replay : lifeProbes6.all (replaySample false) = true := by
  decide +kernel

private def lifeProbes7 : List (Nat × Nat) :=
  [(740852664071,1329226807362477882237581987053305840),
   (1483612104788,138901313021141202571712512695214238535)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem lifeProbes7_replay : lifeProbes7.all (replaySample false) = true := by
  decide +kernel

private def lifeProbes : List (Nat × Nat) :=
  lifeProbes0 ++ lifeProbes1 ++ lifeProbes2 ++ lifeProbes3 ++ lifeProbes4 ++ lifeProbes5 ++ lifeProbes6 ++ lifeProbes7

private theorem lifeProbes_replay : lifeProbes.all (replaySample false) = true := by
  simp only [lifeProbes,List.all_append,lifeProbes0_replay,lifeProbes1_replay,lifeProbes2_replay,lifeProbes3_replay,lifeProbes4_replay,lifeProbes5_replay,lifeProbes6_replay,lifeProbes7_replay,Bool.true_and]

private def highLifeProbes0 : List (Nat × Nat) :=
  [(3786673627199,313655942283080971938150212653924418327),
   (4093767777553,38230923602506082301913863841588182036),
   (615030915796,319022526760692456543218400616041431027),
   (2602209344454,340261616822845588109294797681894162428)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem highLifeProbes0_replay : highLifeProbes0.all (replaySample true) = true := by
  decide +kernel

private def highLifeProbes1 : List (Nat × Nat) :=
  [(1556414691434,1225303468039182911113264522588586016),
   (1269527167793,664613997892458158029005196768608448),
   (4321523436024,40),
   (932000505907,1407178346705864405257698759899317120)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem highLifeProbes1_replay : highLifeProbes1.all (replaySample true) = true := by
  decide +kernel

private def highLifeProbes2 : List (Nat × Nat) :=
  [(3341820492516,64467526227633181324028369637604326924),
   (2496278834705,297752385052147100865741495934424977408),
   (4045766947241,169813764600770512974778344096037601279),
   (3426863547029,330209299606341929990733729979347511404)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem highLifeProbes2_replay : highLifeProbes2.all (replaySample true) = true := by
  decide +kernel

private def highLifeProbes3 : List (Nat × Nat) :=
  [(2374660036965,1251020291985625814888340550000312320),
   (2372056227395,21266818826888442816633313027169976307),
   (1933637263931,62632001937172161791877452479320063),
   (2475716571141,1407497815722089984610202385992581120)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem highLifeProbes3_replay : highLifeProbes3.all (replaySample true) = true := by
  decide +kernel

private def highLifeProbes4 : List (Nat × Nat) :=
  [(4253239917849,85051119369167016937106003935260065778),
   (243391104565,149543610440869778982719866476196428864)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem highLifeProbes4_replay : highLifeProbes4.all (replaySample true) = true := by
  decide +kernel

private def highLifeProbes : List (Nat × Nat) :=
  highLifeProbes0 ++ highLifeProbes1 ++ highLifeProbes2 ++ highLifeProbes3 ++ highLifeProbes4

private theorem highLifeProbes_replay : highLifeProbes.all (replaySample true) = true := by
  simp only [highLifeProbes,List.all_append,highLifeProbes0_replay,highLifeProbes1_replay,highLifeProbes2_replay,highLifeProbes3_replay,highLifeProbes4_replay,Bool.true_and]

private def samples (high : Bool) : List (Nat × Nat) := if high then highLifeProbes else lifeProbes

private theorem samples_replay (high : Bool) : (samples high).all (replaySample high) = true := by
  cases high
  · exact lifeProbes_replay
  · exact highLifeProbes_replay

private def fingerprint (high : Bool) (word : Fin 128) : List Bool :=
  (samples high).map fun sample => sample.2.testBit word.val

private def counts (word : Fin 128) : List Nat :=
  (List.finRange 5).map (ContiguousSeam.signature (BitVec.ofFin word))

private def entries (high : Bool) : List (List Bool × List Nat) :=
  (List.finRange 128).map fun word => (fingerprint high word,counts word)

private def separates (high : Bool) : Bool :=
  let data := entries high
  data.all fun a => data.all fun b => !(a.1 == b.1) || (a.2 == b.2)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem separate_life : separates false = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem separate_highLife : separates true = true := by decide +kernel

private theorem count_eq (high : Bool) (a b : Fin 128) (same : fingerprint high a = fingerprint high b) :
    counts a = counts b := by
  have checked : separates high = true := by
    cases high
    · exact separate_life
    · exact separate_highLife
  have listed (w : Fin 128) : (fingerprint high w,counts w) ∈ entries high :=
    List.mem_map.mpr ⟨w,mem_finRange w,rfl⟩
  exact by simpa [same] using List.all_eq_true.mp (List.all_eq_true.mp checked _ (listed a)) _ (listed b)

private theorem unit_separation (high : Bool) (a b : Port 1 2)
    (agree : ∀ probe, readout (ruleFor high) 2 (signal (height := 1) (delay := 2) a) probe 0 =
      readout (ruleFor high) 2 (signal (height := 1) (delay := 2) b) probe 0)
    (j : Fin 5) : ContiguousSeam.signature a j = ContiguousSeam.signature b j := by
  have same : fingerprint high a.toFin = fingerprint high b.toFin := by
    apply List.map_congr_left
    intro sample listed
    have check := List.all_eq_true.mp (samples_replay high) sample listed
    have outputs (word : Fin 128) :
        response high word sample.1 = sample.2.testBit word.val :=
      (replay_exact high word _).symm.trans (beq_iff_eq.mp (List.all_eq_true.mp check word (mem_finRange word)))
    exact (outputs a.toFin).symm.trans ((agree (probe sample.1)).trans (outputs b.toFin))
  have equal := count_eq high a.toFin b.toFin same
  exact List.map_inj_left.mp equal j (mem_finRange j)

/-- At the earliest arrival after three updates, the adjacent triple counts
    form the exact semantic interface for both rules. -/
theorem three_step_code_iff (rule : Rule) (supported : rule = life ∨ rule = highLife)
    {height : Nat} (positive : 0 < height) {Code : Type} (encode : Port height 2 → Code) :
    ExactCutCode (bankAccepts rule 2) (bankAccepts rule 2) encode ↔
      ∀ a b, encode a = encode b → ∀ i, ContiguousSeam.signature a i = ContiguousSeam.signature b i := by
  rcases supported with rfl | rfl
  · exact exact_of_row_separation life 2 (unit_separation false) positive encode
  · exact exact_of_row_separation highLife 2 (unit_separation true) positive encode

theorem three_step_bits_lower (rule : Rule) (supported : rule = life ∨ rule = highLife) (height m : Nat)
    (positive : 0 < height) (encode : Port height 2 → Fin (2^m))
    (exact : ExactCutCode (bankAccepts rule 2) (bankAccepts rule 2) encode) : height+6 ≤ m :=
  ContiguousSeam.contiguous_bits_lower rule supported (height+4) m (by omega) encode
    ((ContiguousSeam.exact_code_iff rule supported _).mpr ((three_step_code_iff rule supported positive _).mp exact))

end CVLab.CausalColumnSeam
