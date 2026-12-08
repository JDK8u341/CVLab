import CVLab.PeriodicFifthThird
import CVLab.FiniteSeamReader
import CVLab.FiniteContextQuotient

namespace CVLab.PeriodicColumns.FifthThirdBatch

open FifthCenterInverse (Request)
open TrailColumns (Gap)
open FifthMixedInterfaces (label label_two seamPulse)
open FifthPulseInverse (coordinate residue_coordinate pulse_residue walk_iff_all closingEdges_sources)
open OrderedCycles.WithState (closingEdges seamTriples seamTriples_outgoing seamTriples_preceding)

/-- Identify a certified gap from the first dead cell in an integer lift. -/
private theorem width_iff (gap : Gap p) (row : Row p) (clear : gap.Clear row) (start : Int)
    (placed : residue p start = gap.start) (w : Nat) (positive : 0 < w) :
    gap.width = w ↔ row (residue p (start+w)) = false ∧
      ∀ x : Int, start < x → x < start+w → row (residue p x) = true := by
  constructor
  · intro width
    subst w
    exact ⟨by rw [gap.endpoint start placed]; exact clear.2.1,
      fun x lo hi => gap.open_live row clear start x placed lo hi⟩
  · rintro ⟨dead,interior⟩
    have bound := gap.width_bounds.1
    by_cases shorter : gap.width < w
    · have alive := interior (start+gap.width) (by omega) (by omega)
      rw [gap.endpoint start placed,clear.2.1] at alive
      contradiction
    by_cases longer : w < gap.width
    · have alive := gap.open_live row clear start (start+w) placed (by omega) (by omega)
      rw [dead] at alive
      contradiction
    omega

/-- The only two outgoing widths that can make an unannotated observation light. -/
def readAtGaps (width following : Nat) (leftPulse rightPulse : Bool) : Bool :=
  if width = 1 then following == 8 else if width = 6 then leftPulse || rightPulse else false

/-- The two consecutive arcs determine which seam supplies the age-eight result. -/
theorem readAtGaps_exact (q : Request) (row : Row p) (high : Bool) (first second : Gap p)
    (placed : residue p q.anchor = first.start) (joined : first.stop = second.start)
    (clear : first.Clear row) (nextClear : second.Clear row) :
    q.readFor row high = readAtGaps first.width second.width
      (fifthPulse (fun x => row (residue p x)) q.anchor)
      (fifthPulse (fun x => row (residue p x)) (q.anchor+6)) := by
  have anchorDead : row (residue p q.anchor) = false := placed ▸ clear.1
  by_cases adjacent : first.width = 1
  · have next := first.endpoint q.anchor placed
    rw [adjacent] at next
    have nextDead : row (residue p (q.anchor+1)) = false := next ▸ clear.2.1
    have secondStart : residue p (q.anchor+1) = second.start := next.trans joined
    have eight := width_iff second row nextClear (q.anchor+1) secondStart 8 (by decide)
    have equivalent : FifthThird.seedWidthSeven row (q.anchor+2) = true ↔ second.width = 8 := by
      rw [FifthThird.seedWidthSeven_iff,eight]
      constructor
      · rintro ⟨live,dead⟩
        refine ⟨?_,fun x lo hi => live x (by omega) (by omega)⟩
        simpa only [show q.anchor+1+(8 : Nat) = q.anchor+2+7 by omega] using dead
      · rintro ⟨dead,live⟩
        refine ⟨fun x lo hi => live x (by omega) (by omega),?_⟩
        simpa only [show q.anchor+1+(8 : Nat) = q.anchor+2+7 by omega] using dead
    rw [FifthThird.read_exact q row high anchorDead]
    simp only [readAtGaps,adjacent,if_true,nextDead,Bool.not_false]
    exact Bool.eq_iff_iff.mpr (equivalent.trans beq_iff_eq.symm)
  · have positive := first.width_bounds.1
    have nextAlive := first.open_live row clear q.anchor (q.anchor+1) placed (by omega) (by omega)
    have five : q.Guard row ↔ first.width = 6 := by
      rw [width_iff first row clear q.anchor placed 6 (by decide)]
      exact ⟨fun guard => ⟨guard.2.1,fun x lo hi => guard.2.2 x (by omega) (by omega)⟩,
        fun ⟨last,live⟩ => ⟨anchorDead,last,fun x lo hi => live x (by omega) (by omega)⟩⟩
    by_cases centered : first.width = 6
    · rw [q.read_exact row high (five.mpr centered)]
      simp [readAtGaps,adjacent,centered]
    · have dark : (leadingRow row 2 (q.anchor+3) && !row (residue p (q.anchor+6))) = false := by
        apply Bool.eq_false_iff.mpr
        intro on
        obtain ⟨live,dead⟩ := Bool.and_eq_true_iff.mp on
        have off : row (residue p (q.anchor+6)) = false := by simpa using dead
        exact centered (five.mp ⟨anchorDead,off,
          fun x lo hi => ((leadingRow_iff _ _ _).mp live) x (by omega) (by omega)⟩)
      rw [FifthThird.read_exact q row high anchorDead]
      simp [readAtGaps,adjacent,centered,nextAlive,dark]

/-- Refine the original short arc class by distinguishing width one. -/
def arcLabel (width : Nat) : Fin 7 :=
  if width = 1 then 6 else (label width).castSucc

private def coarse (arc : Fin 7) : Fin 6 :=
  if h : arc.val < 6 then ⟨arc.val,h⟩ else 0

private def carry (arc : Fin 7) (pulse : Bool) : Fin 8 :=
  if arc = 2 ∧ pulse = true then 7 else arc.castSucc

private def incomingLabel (state : Fin 8) : Fin 7 :=
  if h : state.val < 7 then ⟨state.val,h⟩ else 2

private def incomingPulse (state : Fin 8) : Bool := state == 7

private theorem incoming_carry : ∀ a pulse, incomingLabel (carry a pulse) = a := by decide +kernel

private theorem pulse_carry : ∀ a pulse, incomingPulse (carry a pulse) = (a == 2 && pulse) := by decide +kernel

private theorem coarse_label (width : Nat) : coarse (arcLabel width) = label width := by
  by_cases one : width = 1
  · subst width
    decide
  · have bound := (label width).isLt
    simp [arcLabel,one,coarse,bound]

private theorem arc_one (width : Nat) : arcLabel width = 6 ↔ width = 1 := by
  by_cases one : width = 1
  · simp [arcLabel,one]
  · have bound := (label width).isLt
    simp only [arcLabel,one,if_false,iff_false]
    intro eq
    have same := congrArg Fin.val eq
    change (label width).val = 6 at same
    omega

private theorem arc_six (width : Nat) : arcLabel width = 2 ↔ width = 6 := by
  by_cases one : width = 1
  · simp [arcLabel,one,show (6 : Fin 7) ≠ 2 by decide]
  · rw [arcLabel,if_neg one,← label_two width]
    exact ⟨fun h => Fin.ext (congrArg (fun x : Fin 7 => x.val) h),fun h => congrArg Fin.castSucc h⟩

private theorem arc_eight (width : Nat) : arcLabel width = 4 ↔ width = 8 := by
  unfold arcLabel label
  split <;> rename_i one
  · simp [show (6 : Fin 7) ≠ 4 by decide,show width ≠ 8 by omega]
  · split <;> try split <;> try split <;> try split <;> try split
    all_goals first
      | have same : width = 8 := by omega
        simp [same]
      | have different : width ≠ 8 := by omega
        simp [different] <;> decide

/-- The start determines whether a lit request has a possible delayed check. -/
private def starts (requests : List Request) (atHole : Fin (p+1)) (out : Fin 7) : Bool :=
  (requests.filter fun q => residue p q.anchor == atHole).all fun q =>
    !q.live || out == 6 || out == 2

/-- Only the arrival mode selected by the actual incoming arc is checked. -/
private def ends (requests : List Request) (atHole : Fin (p+1)) (incoming out : Fin 7)
    (leftPulse rightPulse : Bool) : Bool :=
  if incoming = 6 then
    (requests.filter fun q => residue p (q.anchor+1) == atHole).all fun q => (out == 4) == q.live
  else if incoming = 2 then
    (requests.filter fun q => residue p (q.anchor+6) == atHole).all fun q => (leftPulse || rightPulse) == q.live
  else true

private def seedProbe (q : Request) : ThreeLines.Reading :=
  (FifthPulseInverse.Request.mk q.anchor false false).seedReading

private def augment (readings : List ThreeLines.Reading) (requests : List Request) : List ThreeLines.Reading :=
  readings ++ requests.map seedProbe

/-- A single witness for the original readings and all unrestricted age-eight requests. -/
def Fits (readings : List ThreeLines.Reading) (mixed : List FifthMixedInverse.Request)
    (requests : List Request) (row : Row p) (high : Bool) : Prop :=
  FifthMixedInverse.Fits (augment readings requests) mixed row high ∧
    ∀ q ∈ requests, q.readFor row high = q.live

private theorem anchor_dead {row : Row p} {readings : List ThreeLines.Reading}
    {mixed : List FifthMixedInverse.Request} {requests : List Request} {high : Bool}
    (q : Request) (used : q ∈ requests) (fit : FifthMixedInverse.Fits (augment readings requests) mixed row high) :
    row (residue p q.anchor) = false := by
  have bit := fit.1 (seedProbe q) (List.mem_append.mpr (.inl (List.mem_append.mpr (.inr (List.mem_map_of_mem used)))))
  exact (FifthPulseInverse.seedReading_exact ⟨q.anchor,false,false⟩ row).symm.trans bit

theorem fits_iff (readings : List ThreeLines.Reading) (mixed : List FifthMixedInverse.Request)
    (requests : List Request) (row : Row p) (high : Bool) :
    Fits readings mixed requests row high ↔ FifthMixedInverse.Fits readings mixed row high ∧
      ∀ q ∈ requests, row (residue p q.anchor) = false ∧ q.readFor row high = q.live := by
  rw [Fits,FifthMixedInverse.fits_iff,FifthMixedInverse.fits_iff]
  constructor
  · rintro ⟨⟨ordinary,previous⟩,bits⟩
    refine ⟨⟨fun r used => ordinary r (List.mem_append.mpr (.inl used)),previous⟩,?_⟩
    intro q used
    have dead := ordinary (seedProbe q) (List.mem_append.mpr (.inr (List.mem_map_of_mem used)))
    exact ⟨(FifthPulseInverse.seedReading_exact ⟨q.anchor,false,false⟩ row).symm.trans dead,bits q used⟩
  · rintro ⟨⟨ordinary,previous⟩,observed⟩
    refine ⟨⟨?_,previous⟩,fun q used => (observed q used).2⟩
    intro r used
    rcases List.mem_append.mp used with regular | added
    · exact ordinary r regular
    · obtain ⟨q,listed,rfl⟩ := List.mem_map.mp added
      exact (FifthPulseInverse.seedReading_exact ⟨q.anchor,false,false⟩ row).trans (observed q listed).1

private def transition (mixed : List FifthMixedInverse.Request) (requests : List Request)
    (atHole : Fin (p+1)) (state : Fin 8) (out : Fin 7) : Option (Fin 8) :=
  let incoming := incomingLabel state
  let rightPulse := seamPulse (coarse incoming) (coarse out)
  if FifthMixedInverse.permits mixed atHole (coarse incoming) (coarse out) &&
      (starts requests atHole out && ends requests atHole incoming out (incomingPulse state) rightPulse)
  then some (carry out rightPulse) else none

private def mixedChannel (obs : FifthMixedInterfaces.Observation) (left : Bool) : Fin 6 :=
  match obs,left with
  | .firstAtSix,false => 0
  | .firstAtSix,true => 1
  | .secondAtSeven,false => 2
  | .secondAtSeven,true => 3

open WidthPartitions (Atom)

abbrev widthAtoms : List Atom := [.below 4,.below 6,.below 8,.equal 1,.equal 6,.equal 8]

def widthDirectory : WidthPartitions.Directory := WidthPartitions.generate widthAtoms

theorem width_directory_size : widthDirectory.size = 7 := by decide +kernel

private def legacyCode (i : Fin widthDirectory.size) : Fin 7 :=
  if i.val = 0 then 6 else ⟨i.val-1,by
    have bound := Nat.lt_of_lt_of_le i.isLt (Nat.le_of_eq width_directory_size)
    omega⟩

private def legacyIndex (i : Fin 7) : Fin widthDirectory.size :=
  if h : i.val = 6 then ⟨0,by simp [width_directory_size]⟩
  else ⟨i.val+1,by rw [width_directory_size]; have bound := i.isLt; omega⟩

private theorem legacy_order : ∀ i : Fin widthDirectory.size, legacyIndex (legacyCode i) = i := by decide +kernel

private def orderedIndex (i : Fin 7) : Fin widthDirectory.size :=
  ⟨i.val,Nat.lt_of_lt_of_le i.isLt (Nat.le_of_eq width_directory_size.symm)⟩

private theorem generated_width_label (width : Nat) (positive : 0 < width) :
    legacyCode (widthDirectory.label width) = arcLabel width := by
  have atBand (i : Fin 7) (fits : widthDirectory.Contains (orderedIndex i) width) :
      legacyCode (widthDirectory.label width) = legacyCode (orderedIndex i) :=
    congrArg legacyCode (widthDirectory.label_eq_of_contains _ fits)
  by_cases one : width = 1
  · rw [atBand 0 (by change 1 ≤ width ∧ (∀ v : Nat, some 2 = some v → width < v); simp [one]),arcLabel,if_pos one]
    rfl
  by_cases short : width < 4
  · rw [atBand 1 (by
      change 2 ≤ width ∧ (∀ v : Nat, some 4 = some v → width < v)
      simp only [Option.some.injEq,forall_eq']
      omega)]
    simp [arcLabel,label,one,short] <;> rfl
  by_cases middle : width < 6
  · rw [atBand 2 (by
      change 4 ≤ width ∧ (∀ v : Nat, some 6 = some v → width < v)
      simp only [Option.some.injEq,forall_eq']
      omega)]
    simp [arcLabel,label,one,short,middle] <;> rfl
  by_cases six : width < 7
  · rw [atBand 3 (by
      change 6 ≤ width ∧ (∀ v : Nat, some 7 = some v → width < v)
      simp only [Option.some.injEq,forall_eq']
      omega)]
    simp [arcLabel,label,one,short,middle,six] <;> rfl
  by_cases seven : width < 8
  · rw [atBand 4 (by
      change 7 ≤ width ∧ (∀ v : Nat, some 8 = some v → width < v)
      simp only [Option.some.injEq,forall_eq']
      omega)]
    simp [arcLabel,label,one,short,middle,six,seven] <;> rfl
  by_cases eight : width < 9
  · rw [atBand 5 (by
      change 8 ≤ width ∧ (∀ v : Nat, some 9 = some v → width < v)
      simp only [Option.some.injEq,forall_eq']
      omega)]
    simp [arcLabel,label,one,short,middle,six,seven,eight] <;> rfl
  · rw [atBand 6 (by change 9 ≤ width ∧ (∀ v : Nat, none = some v → width < v); simp; omega)]
    simp [arcLabel,label,one,short,middle,six,seven,eight] <;> rfl

private abbrev WidthBits := WidthPartitions.Profile widthAtoms

private def gapClass (width : WidthBits) : FifthInterfaces.GapClass :=
  if width (0 : Fin 6) then .short else if width (1 : Fin 6) then .middle else .long

private def sixthLabel (width : WidthBits) : Fin 4 :=
  if width (0 : Fin 6) then 0 else if width (1 : Fin 6) then 1 else if width (2 : Fin 6) then 2 else 3

private def widthPulse (a b : WidthBits) : Bool := FifthInterfaces.pulse (gapClass a) (gapClass b)

private def seventhRead (selected : WidthBits) (pulse : Bool) : Bool :=
  if selected (4 : Fin 6) then pulse else if selected (5 : Fin 6) then !pulse else false

/-- One width profile supplies the four incidence reads and two guarded arrivals. -/
def widthProgram : WidthPartitions.Program widthAtoms 6 where
  emit := widthPulse
  observe incoming out pulse channel :=
    let inSixth := sixthLabel incoming
    let outSixth := sixthLabel out
    let atSeam := widthPulse incoming out
    match channel.val with
    | 0 => some (FifthEdgeAuto.tagBit inSixth outSixth false)
    | 1 => some (FifthEdgeAuto.tagBit inSixth outSixth true)
    | 2 => some (seventhRead out atSeam)
    | 3 => some (seventhRead incoming atSeam)
    | 4 => if incoming (3 : Fin 6) then some (out (5 : Fin 6)) else none
    | _ => if incoming (4 : Fin 6) then some (pulse || atSeam) else none

def reader : FiniteSeamReader.Reader 7 6 := widthProgram.compileWith legacyIndex

theorem reader_width_exact (a b : Nat) (ha : 0 < a) (hb : 0 < b) (pulse : Bool) (channel : Fin 6) :
    reader.emit (arcLabel a) (arcLabel b) =
      widthProgram.emit (WidthPartitions.profile widthAtoms a) (WidthPartitions.profile widthAtoms b) ∧
    reader.observe (arcLabel a) (arcLabel b) pulse channel =
      widthProgram.observe (WidthPartitions.profile widthAtoms a) (WidthPartitions.profile widthAtoms b) pulse channel := by
  rw [← generated_width_label a ha,← generated_width_label b hb]
  simp only [reader,WidthPartitions.Program.compileWith_emit,WidthPartitions.Program.compileWith_observe,legacy_order]
  simp only [widthDirectory,WidthPartitions.profile_at_representative widthAtoms a ha,
    WidthPartitions.profile_at_representative widthAtoms b hb,and_self]

theorem reader_split : ∀ a : Fin 7, reader.splits a = (a == 2) := by decide +kernel

theorem reader_states : reader.descriptors.length = 8 := by decide +kernel

private def sampleWidth (a : Fin 7) : Nat := widthDirectory.lower (legacyIndex a)

private theorem sampleWidth_exact : ∀ a : Fin 7,
    0 < sampleWidth a ∧ sampleWidth a ≤ 9 ∧ arcLabel (sampleWidth a) = a := by decide +kernel

private theorem forwardWidth (a b : Fin (p+1)) (before : a.val < b.val) :
    (Gap.mk a b).width = b.val-a.val := by
  have distinct : a ≠ b := fun eq => Nat.ne_of_lt before (congrArg Fin.val eq)
  simp [Gap.width,distinct,TrailColumns.clockwise,Nat.le_of_lt before]

/-- Every triple of generated labels is present in a common period-28 seed.
The two incident-pair computations share the actual intermediate arc. -/
theorem reader_context_realized (previous incoming outgoing : Fin 7) :
    ∃ (row : Row 27) (left right : FifthInterfaces.Seam 27),
      left.outgoing = right.incoming ∧ right.outgoing.start = 0 ∧
      left.incoming.Clear row ∧ right.incoming.Clear row ∧ right.outgoing.Clear row ∧
      arcLabel left.incoming.width = previous ∧ arcLabel right.incoming.width = incoming ∧
      arcLabel right.outgoing.width = outgoing := by
  let a := sampleWidth previous
  let b := sampleWidth incoming
  let c := sampleWidth outgoing
  have ha := sampleWidth_exact previous
  have hb := sampleWidth_exact incoming
  have hc := sampleWidth_exact outgoing
  change 0 < a ∧ a ≤ 9 ∧ arcLabel a = previous at ha
  change 0 < b ∧ b ≤ 9 ∧ arcLabel b = incoming at hb
  change 0 < c ∧ c ≤ 9 ∧ arcLabel c = outgoing at hc
  let far : Fin 28 := ⟨28-b-a,by omega⟩
  let near : Fin 28 := ⟨28-b,by omega⟩
  let stop : Fin 28 := ⟨c,by omega⟩
  let holes : List (Fin 28) := [0,stop,far,near]
  let left : FifthInterfaces.Seam 27 := ⟨⟨far,near⟩,⟨near,0⟩,rfl⟩
  let right : FifthInterfaces.Seam 27 := ⟨⟨near,0⟩,⟨0,stop⟩,rfl⟩
  have sorted : holes.Pairwise (fun first last => first.val < last.val) := by
    simp [holes,far,near,stop] <;> omega
  have cert (first last : Fin 28) (used : (first,last) ∈ closingEdges 0 0 [stop,far,near]) :
      (Gap.mk first last).Clear (SparseRow.ofZeros 27 holes).alive :=
    TrailColumns.ringGaps_clear holes sorted _ (TrailColumns.closingEdges_mem_ringGaps _ _ _ _ used)
  have w₀ : (Gap.mk far near).width = a := by
    rw [forwardWidth _ _ (by change 28-b-a < 28-b; omega)]
    change 28-b-(28-b-a) = a
    omega
  have w₁ : (Gap.mk near (0 : Fin 28)).width = b := by
    have later : (0 : Fin 28).val < near.val := by change 0 < 28-b; omega
    have unequal : near ≠ 0 := fun same => Nat.ne_of_gt later (congrArg Fin.val same)
    simp only [Gap.width,if_neg unequal,TrailColumns.clockwise,if_neg (Nat.not_le_of_gt later)]
    change 28+0-(28-b) = b
    omega
  have w₂ : (Gap.mk (0 : Fin 28) stop).width = c := by
    rw [forwardWidth _ _ (by change 0 < c; omega)]
    simp [stop]
  exact ⟨_,left,right,rfl,rfl,cert far near (by simp [closingEdges]),cert near 0 (by simp [closingEdges]),
    cert 0 stop (by simp [closingEdges]),w₀ ▸ ha.2.2,w₁ ▸ hb.2.2,w₂ ▸ hc.2.2⟩

private def generatedTable : FiniteSeamReader.Reader.Table 7 6 8 := reader.table

private theorem contexts_separate : ∀ a b : Fin 8,
    (∀ out : Fin 7, ∀ channel : Fin 6,
      generatedTable.reads[a.val][out.val][channel.val] = generatedTable.reads[b.val][out.val][channel.val]) →
    a = b := by decide +kernel

/-- If all six guarded channels can be queried, even a code with no explicit
label readout must distinguish all eight states. -/
theorem channel_code_injective {Code : Type} (encode : Fin 8 → Code)
    (decode : Code → Fin 7 → Fin 6 → Option Bool)
    (exactRead : ∀ s out channel, decode (encode s) out channel = reader.table.reads[s.val][out.val][channel.val]) :
    ∀ a b, encode a = encode b → a = b := by
  intro a b same
  apply contexts_separate
  intro out channel
  exact (exactRead a out channel).symm.trans
    ((congrArg (fun code => decode code out channel) same).trans (exactRead b out channel))

private theorem generated_carry : ∀ (state : Fin 8) (out : Fin 7),
    generatedTable.next[state.val][out.val] =
      carry out (seamPulse (coarse (incomingLabel state)) (coarse out)) := by
  decide +kernel

private theorem generated_mixed (obs : FifthMixedInterfaces.Observation) (left : Bool)
    (state : Fin 8) (out : Fin 7) :
    generatedTable.reads[state.val][out.val][(mixedChannel obs left).val] =
      some (FifthMixedInterfaces.read obs (coarse (incomingLabel state)) (coarse out) left) := by
  revert state out
  cases obs <;> cases left <;> decide +kernel

private theorem generated_crossing : ∀ (state : Fin 8) (out : Fin 7),
    generatedTable.reads[state.val][out.val][4] =
      if incomingLabel state = 6 then some (out == 4) else none := by
  decide +kernel

private theorem generated_center : ∀ (state : Fin 8) (out : Fin 7),
    generatedTable.reads[state.val][out.val][5] = if incomingLabel state = 2 then
      some (incomingPulse state || seamPulse (coarse (incomingLabel state)) (coarse out)) else none := by
  decide +kernel

private def checkArrival (requests : List Request) (atHole : Fin (p+1)) (offset : Nat) : Option Bool → Bool
  | none => true
  | some bit => (requests.filter fun q => residue p (q.anchor+offset) == atHole).all fun q => bit == q.live

private def generatedTransition (table : FiniteSeamReader.Reader.Table 7 6 8)
    (mixed : List FifthMixedInverse.Request) (requests : List Request)
    (atHole : Fin (p+1)) (state : Fin 8) (out : Fin 7) : Option (Fin 8) :=
  let bits := table.reads[state.val][out.val]
  let earlier := (mixed.filter fun q => residue p q.anchor == atHole).all fun q =>
    bits[(mixedChannel q.observation q.left).val] == some q.live
  if earlier && (starts requests atHole out &&
      (checkArrival requests atHole 1 bits[4] && checkArrival requests atHole 6 bits[5]))
  then some table.next[state.val][out.val] else none

private theorem generatedTransition_exact (mixed : List FifthMixedInverse.Request) (requests : List Request)
    (atHole : Fin (p+1)) (state : Fin 8) (out : Fin 7) :
    generatedTransition generatedTable mixed requests atHole state out = transition mixed requests atHole state out := by
  have checks (q : FifthMixedInverse.Request) :
      (generatedTable.reads[state.val][out.val][(mixedChannel q.observation q.left).val] == some q.live) =
        (FifthMixedInterfaces.read q.observation (coarse (incomingLabel state)) (coarse out) q.left == q.live) := by
    rw [generated_mixed]
    rfl
  simp only [generatedTransition,transition,FifthMixedInverse.permits,checks,generated_carry,
    generated_crossing,generated_center,ends]
  by_cases first : incomingLabel state = 6
  · have other : incomingLabel state ≠ 2 := fun h => by rw [first] at h; contradiction
    simp [first,other,checkArrival]
  by_cases center : incomingLabel state = 2 <;> simp [first,center,checkArrival]

private def step (readings : List ThreeLines.Reading) (mixed : List FifthMixedInverse.Request)
    (requests : List Request) (a b : Fin (p+1)) (state : Fin 8) : Option (Fin 8) :=
  if ThreeLines.allows (FifthMixedInverse.augmented (augment readings requests) mixed) a b then
    transition mixed requests a state (arcLabel (Gap.mk a b).width)
  else none

private noncomputable def rowWidth (row : Row p) (stop : Fin (p+1)) : Nat := by
  classical
  exact if found : ∃ g : Gap p, g.stop = stop ∧ g.Clear row then (Classical.choose found).width else 0

private theorem rowWidth_exact (row : Row p) (gap : Gap p) (clear : gap.Clear row) :
    rowWidth row gap.stop = gap.width := by
  have found : ∃ g : Gap p, g.stop = gap.stop ∧ g.Clear row := ⟨gap,rfl,clear⟩
  have chosen := Classical.choose_spec found
  rw [rowWidth,dif_pos found,FifthCenterInverse.sameWidth_before row _ gap chosen.1 chosen.2 clear]

private theorem pulse_same (row : Row p) {x y : Int} (same : residue p x = residue p y) :
    fifthPulse (fun z => row (residue p z)) x = fifthPulse (fun z => row (residue p z)) y := by
  rw [← pulse_residue row x,← pulse_residue row y,same]

private theorem incomingTriple (a b : α) (head : α) (rest : List α)
    (used : (a,b) ∈ closingEdges head head rest) : ∃ prev, (prev,a,b) ∈ seamTriples head rest := by
  rw [← seamTriples_outgoing] at used
  obtain ⟨⟨prev,first,last⟩,found,same⟩ := List.mem_map.mp used
  have ea : first = a := (Prod.mk.inj same).1
  have eb : last = b := (Prod.mk.inj same).2
  subst first
  subst last
  exact ⟨prev,found⟩

private theorem cycle_fits (readings : List ThreeLines.Reading) (mixed : List FifthMixedInverse.Request)
    (requests : List Request) (head : Fin (p+1)) (rest : List (Fin (p+1)))
    (ordered : (head::rest).Pairwise (fun a b => a.val < b.val)) (high : Bool) :
    OrderedCycles.WithState.Cycle (step readings mixed requests) (head::rest) ↔
      Fits readings mixed requests (SparseRow.ofZeros p (head::rest)).alive high := by
  classical
  let row := (SparseRow.ofZeros p (head::rest)).alive
  let pulse (x : Int) := fifthPulse (fun z => row (residue p z)) x
  let outgoing (a b : Fin (p+1)) := arcLabel (Gap.mk a b).width
  let incoming (a : Fin (p+1)) := arcLabel (rowWidth row a)
  let actual (a : Fin (p+1)) := carry (incoming a) (pulse (coordinate a-6))
  let ordinary := augment readings requests
  let old (a b : Fin (p+1)) := FifthMixedInverse.allowed ordinary mixed a b (coarse (incoming a)) (coarse (outgoing a b))
  let source (a b : Fin (p+1)) := starts requests a (outgoing a b)
  let finish (a b : Fin (p+1)) := ends requests a (incoming a) (outgoing a b) (incomingPulse (actual a)) (pulse (coordinate a))
  let check (a b : Fin (p+1)) := old a b && (source a b && finish a b)
  have clear (a b : Fin (p+1)) (used : (a,b) ∈ closingEdges head head rest) : (Gap.mk a b).Clear row :=
    TrailColumns.ringGaps_clear _ ordered _ (TrailColumns.closingEdges_mem_ringGaps _ _ _ _ used)
  have successor (a : Fin (p+1)) (dead : row a = false) : ∃ b, (a,b) ∈ closingEdges head head rest := by
    have found := (TrailColumns.dead_ofZeros ..).mp dead
    rw [← closingEdges_sources head head rest] at found
    obtain ⟨⟨x,b⟩,used,same⟩ := List.mem_map.mp found
    change x = a at same
    exact ⟨b,same ▸ used⟩
  have nextLabel (a b : Fin (p+1)) (used : (a,b) ∈ closingEdges head head rest) : outgoing a b = incoming b := by
    exact (congrArg arcLabel (rowWidth_exact row _ (clear a b used))).symm
  have pulseAt (a b : Fin (p+1)) (used : (a,b) ∈ closingEdges head head rest) :
      seamPulse (coarse (incoming a)) (coarse (outgoing a b)) = pulse (coordinate a) := by
    obtain ⟨prev,found⟩ := incomingTriple a b head rest used
    have previous := seamTriples_preceding _ _ _ _ _ found
    rw [← nextLabel prev a previous]
    simp only [outgoing,coarse_label]
    exact FifthMixedInterfaces.seamPulse_exact ⟨⟨prev,a⟩,⟨a,b⟩,rfl⟩ row _ (residue_coordinate a)
      (clear prev a previous) (clear a b used)
  have normalized (a b : Fin (p+1)) (used : (a,b) ∈ closingEdges head head rest) :
      carry (outgoing a b) (pulse (coordinate a)) = actual b := by
    dsimp only [actual]
    rw [← nextLabel a b used]
    by_cases six : outgoing a b = 2
    · have width := (arc_six (Gap.mk a b).width).mp six
      have start := (Gap.mk a b).startpoint (coordinate b) (residue_coordinate b)
      rw [width] at start
      exact congrArg (carry (outgoing a b)) (pulse_same row ((residue_coordinate a).trans start.symm))
    · simp [carry,six]
  have actualStep (a b : Fin (p+1)) (used : (a,b) ∈ closingEdges head head rest) :
      step readings mixed requests a b (actual a) = if check a b then some (actual b) else none := by
    simp only [step,transition,actual,incoming_carry,pulseAt a b used,normalized a b used,
      check,old,FifthMixedInverse.allowed,source,finish,outgoing,ordinary]
    cases ThreeLines.allows (FifthMixedInverse.augmented (augment readings requests) mixed) a b <;> rfl
  have output (a b : Fin (p+1)) (s t : Fin 8) (hit : step readings mixed requests a b s = some t) :
      t = carry (outgoing a b) (seamPulse (coarse (incomingLabel s)) (coarse (outgoing a b))) := by
    unfold step transition at hit
    split at hit
    · dsimp only at hit
      split at hit
      · exact (Option.some.inj hit).symm
      · contradiction
    · contradiction
  have project (a b : Fin (p+1)) (used : (a,b) ∈ closingEdges head head rest) (s t : Fin 8)
      (hit : step readings mixed requests a b s = some t) : incomingLabel t = incomingLabel (actual b) := by
    simp only [output a b s t hit,actual,incoming_carry,nextLabel a b used]
  have dest (a b : Fin (p+1)) (used : (a,b) ∈ closingEdges head head rest) (s t : Fin 8)
      (hit : step readings mixed requests a b s = some t) (same : incomingLabel s = incomingLabel (actual a)) :
      t = actual b := by
    simp only [actual,incoming_carry] at same
    rw [output a b s t hit,same,pulseAt a b used,normalized a b used]
  have oldChecks : OrderedCycles.WithState.Cycle
      (OrderedCycles.WithState.labelledStep FifthMixedInverse.edgeLabel (FifthMixedInverse.allowed ordinary mixed))
      (head::rest) ↔ ∀ a b, (a,b) ∈ closingEdges head head rest → old a b = true := by
    rw [OrderedCycles.WithState.labelledCycle_iff]
    have localExact (x a b : Fin (p+1)) (used : (x,a,b) ∈ seamTriples head rest) :
        old a b = FifthMixedInverse.allowed ordinary mixed a b (FifthMixedInverse.edgeLabel x a) (FifthMixedInverse.edgeLabel a b) := by
      simp only [old,← nextLabel x a (seamTriples_preceding _ _ _ _ _ used),outgoing,coarse_label,FifthMixedInverse.edgeLabel]
    constructor
    · intro all a b used
      obtain ⟨x,found⟩ := incomingTriple a b head rest used
      exact (localExact x a b found).trans (all x a b found)
    · intro all x a b used
      have edge : (a,b) ∈ closingEdges head head rest := by
        rw [← seamTriples_outgoing]
        exact List.mem_map.mpr ⟨(x,a,b),used,rfl⟩
      exact (localExact x a b used).symm.trans (all a b edge)
  have oldFit := (FifthMixedInverse.cycle_fits ordinary mixed head rest ordered high).symm.trans oldChecks
  have atEnd (q : Request) (a b : Fin (p+1)) (placed : residue p q.anchor = a) {n : Nat}
      (width : (Gap.mk a b).width = n) : residue p (q.anchor+n) = b := by
    simpa only [width] using (Gap.mk a b).endpoint q.anchor placed
  have atStart (q : Request) (a b : Fin (p+1)) {n : Nat} (placed : residue p (q.anchor+n) = b)
      (width : (Gap.mk a b).width = n) : residue p q.anchor = a := by
    have start := (Gap.mk a b).startpoint (q.anchor+n) placed
    simpa only [width,Int.add_sub_cancel] using start
  have readGap (q : Request) (a b c : Fin (p+1)) (ab : (a,b) ∈ closingEdges head head rest)
      (bc : (b,c) ∈ closingEdges head head rest) (placed : residue p q.anchor = a) :
      q.readFor row high = readAtGaps (Gap.mk a b).width (Gap.mk b c).width
        (pulse q.anchor) (pulse (q.anchor+6)) :=
    readAtGaps_exact q row high _ _ placed rfl (clear a b ab) (clear b c bc)
  have centerPulses (q : Request) (a b : Fin (p+1)) (ab : (a,b) ∈ closingEdges head head rest)
      (placed : residue p q.anchor = a) (six : (Gap.mk a b).width = 6) :
      (incomingPulse (actual b) || pulse (coordinate b)) = (pulse q.anchor || pulse (q.anchor+6)) := by
    have atRight := atEnd q a b placed six
    have out : outgoing a b = 2 := (arc_six _).mpr six
    rw [← normalized a b ab,pulse_carry,out]
    simp only [beq_self_eq_true,Bool.true_and]
    have left : pulse (coordinate a) = pulse q.anchor := pulse_same row ((residue_coordinate a).trans placed.symm)
    have right : pulse (coordinate b) = pulse (q.anchor+6) := pulse_same row ((residue_coordinate b).trans atRight.symm)
    rw [left,right]
  have crossingCheck (a b : Fin (p+1)) : (outgoing a b == 4) = ((Gap.mk a b).width == 8) :=
    Bool.eq_iff_iff.mpr (by rw [beq_iff_eq,beq_iff_eq]; exact arc_eight _)
  rw [OrderedCycles.WithState.cycle_of_projected_state _ actual incomingLabel check _ _ project dest actualStep,walk_iff_all]
  constructor
  · intro all
    have base := oldFit.mpr fun a b used => (Bool.and_eq_true_iff.mp (all a b used)).1
    refine ⟨base,?_⟩
    intro q listed
    let a := residue p q.anchor
    obtain ⟨b,ab⟩ := successor a (anchor_dead q listed base)
    obtain ⟨c,bc⟩ := successor b (clear a b ab).2.1
    rw [readGap q a b c ab bc rfl]
    have arrival := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (all b c bc)).2).2
    dsimp only [finish] at arrival
    by_cases one : (Gap.mk a b).width = 1
    · have out : outgoing a b = 6 := (arc_one _).mpr one
      have atRight : residue p (q.anchor+1) = b := atEnd q a b rfl one
      rw [← nextLabel a b ab,out,ends,if_pos rfl] at arrival
      have result := List.all_eq_true.mp arrival q (List.mem_filter.mpr ⟨listed,beq_iff_eq.mpr atRight⟩)
      rw [crossingCheck] at result
      simpa only [readAtGaps,if_pos one] using beq_iff_eq.mp result
    by_cases six : (Gap.mk a b).width = 6
    · have out : outgoing a b = 2 := (arc_six _).mpr six
      have atRight : residue p (q.anchor+6) = b := atEnd q a b rfl six
      rw [← nextLabel a b ab,out,ends,if_neg (by decide : (2 : Fin 7) ≠ 6),if_pos rfl] at arrival
      have result := List.all_eq_true.mp arrival q (List.mem_filter.mpr ⟨listed,beq_iff_eq.mpr atRight⟩)
      rw [centerPulses q a b ab rfl six] at result
      simpa [readAtGaps,one,six] using beq_iff_eq.mp result
    · have dep := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (all a b ab)).2).1
      have allowed := List.all_eq_true.mp dep q (List.mem_filter.mpr ⟨listed,beq_iff_eq.mpr rfl⟩)
      have first : outgoing a b ≠ 6 := fun found => one ((arc_one _).mp found)
      have second : outgoing a b ≠ 2 := fun found => six ((arc_six _).mp found)
      simpa [readAtGaps,one,six] using (by simpa [first,second] using allowed : q.live = false).symm
  · rintro ⟨base,valid⟩ a b ab
    have oldAllowed := oldFit.mp base a b ab
    apply Bool.and_eq_true_iff.mpr
    refine ⟨oldAllowed,Bool.and_eq_true_iff.mpr ⟨?_,?_⟩⟩
    · apply List.all_eq_true.mpr
      intro q used
      obtain ⟨listed,placed⟩ := List.mem_filter.mp used
      have start := beq_iff_eq.mp placed
      obtain ⟨c,bc⟩ := successor b (clear a b ab).2.1
      have proved := (readGap q a b c ab bc start).symm.trans (valid q listed)
      by_cases one : outgoing a b = 6
      · simp [one]
      by_cases six : outgoing a b = 2
      · simp [six]
      have notOne : (Gap.mk a b).width ≠ 1 := fun h => one ((arc_one _).mpr h)
      have notSix : (Gap.mk a b).width ≠ 6 := fun h => six ((arc_six _).mpr h)
      simp only [readAtGaps,if_neg notOne,if_neg notSix] at proved
      simp [← proved]
    · obtain ⟨prev,triple⟩ := incomingTriple a b head rest ab
      have previous := seamTriples_preceding _ _ _ _ _ triple
      dsimp only [finish]
      rw [← nextLabel prev a previous,ends]
      split
      · rename_i one
        have width := (arc_one (Gap.mk prev a).width).mp one
        apply List.all_eq_true.mpr
        intro q used
        obtain ⟨listed,placed⟩ := List.mem_filter.mp used
        have start := atStart q prev a (beq_iff_eq.mp placed) width
        have bit := (readGap q prev a b previous ab start).symm.trans (valid q listed)
        rw [readAtGaps,if_pos width] at bit
        exact beq_iff_eq.mpr ((crossingCheck a b).trans bit)
      split
      · rename_i six
        have width := (arc_six (Gap.mk prev a).width).mp six
        apply List.all_eq_true.mpr
        intro q used
        obtain ⟨listed,placed⟩ := List.mem_filter.mp used
        have start := atStart q prev a (beq_iff_eq.mp placed) width
        have bit := (readGap q prev a b previous ab start).symm.trans (valid q listed)
        rw [readAtGaps,if_neg (by omega),if_pos width] at bit
        exact beq_iff_eq.mpr ((centerPulses q prev a previous start width).trans bit)
      · rfl

private def cuts (p : Nat) (readings : List ThreeLines.Reading) (mixed : List FifthMixedInverse.Request)
    (requests : List Request) : List Nat :=
  FifthMixedInverse.cuts p (augment readings requests) mixed ++ requests.flatMap (FifthCenterInverse.windowCuts p)

def candidates (p : Nat) (readings : List ThreeLines.Reading) (mixed : List FifthMixedInverse.Request)
    (requests : List Request) : List (Fin (p+1)) :=
  TrailColumns.candidatesAtCuts p (cuts p readings mixed requests)

theorem candidates_length (p : Nat) (readings : List ThreeLines.Reading) (mixed : List FifthMixedInverse.Request)
    (requests : List Request) :
    (candidates p readings mixed requests).length ≤
      2*ThreeLines.cutBudget (FifthMixedInverse.augmented (augment readings requests) mixed)+1+
      30*mixed.length+34*requests.length := by
  have samples (qs : List Request) : (qs.flatMap (FifthCenterInverse.windowCuts p)).length = 34*qs.length := by
    induction qs with
    | nil => rfl
    | cons q rest ih =>
      have size : (FifthCenterInverse.windowCuts p q).length = 34 := rfl
      simp only [List.flatMap_cons,List.length_append,List.length_cons,size,ih]
      omega
  have core := FifthMixedInverse.cuts_length p (augment readings requests) mixed
  have windows := samples requests
  exact Nat.le_trans (TrailColumns.candidatesAtCuts_length p _) (by simp only [cuts,List.length_append]; omega)

private theorem compress_fits (readings : List ThreeLines.Reading) (mixed : List FifthMixedInverse.Request)
    (requests : List Request) (holes : List (Fin (p+1))) (high : Bool)
    (fit : Fits readings mixed requests (SparseRow.ofZeros p holes).alive high) :
    Fits readings mixed requests
      (SparseRow.ofZeros p (TrailColumns.compressAtCuts p (cuts p readings mixed requests) holes)).alive high := by
  let directory := cuts p readings mixed requests
  refine ⟨FifthMixedInverse.compress_fits_of_cuts (augment readings requests) mixed directory holes high
    (fun _ used => List.mem_append.mpr (.inl used)) fit.1,?_⟩
  intro q listed
  have stable := FifthCenterInverse.compress_read_of_cuts q directory holes high (fun _ hit =>
    List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨q,listed,hit⟩)))
  exact stable.trans (fit.2 q listed)

/-- The direct-edge solver is a reference for the interval-indexed version. -/
def solveEdges (p : Nat) (readings : List ThreeLines.Reading) (mixed : List FifthMixedInverse.Request)
    (requests : List Request) : Option (List (Fin (p+1))) :=
  match requests with
  | [] => FifthMixedInverse.solveHolesByRanges p readings mixed
  | _::_ => OrderedCycles.WithState.solve (step readings mixed requests) (candidates p readings mixed requests)

theorem solveEdges_sound {p : Nat} {readings : List ThreeLines.Reading} {mixed : List FifthMixedInverse.Request}
    {requests : List Request} {holes : List (Fin (p+1))} (hit : solveEdges p readings mixed requests = some holes)
    (high : Bool) :
    holes.Pairwise (fun a b => a.val < b.val) ∧ Fits readings mixed requests (SparseRow.ofZeros p holes).alive high := by
  cases requests with
  | nil =>
    change FifthMixedInverse.solveHolesByRanges p readings mixed = _ at hit
    rw [FifthMixedInverse.solveHolesByRanges_exact] at hit
    obtain ⟨ordered,fit⟩ := FifthMixedInverse.solveHoles_sound hit high
    exact ⟨ordered,by simpa [Fits,augment] using fit⟩
  | cons q rest =>
    obtain ⟨within,closed⟩ := OrderedCycles.WithState.solve_sound _ _ _ hit
    have sorted := (TrailColumns.candidatesAtCuts_ordered p (cuts p readings mixed (q::rest))).sublist within
    cases holes with
    | nil => contradiction
    | cons head tail => exact ⟨sorted,(cycle_fits readings mixed (q::rest) head tail sorted high).mp closed⟩

theorem solveEdges_le (p : Nat) (readings : List ThreeLines.Reading) (mixed : List FifthMixedInverse.Request)
    (requests : List Request) (row : Row p) (high : Bool) (fit : Fits readings mixed requests row high) :
    ∃ holes, solveEdges p readings mixed requests = some holes ∧ holes.length ≤ FrontInverse.zeroCount row := by
  cases requests with
  | nil =>
    simp only [solveEdges,FifthMixedInverse.solveHolesByRanges_exact]
    exact FifthMixedInverse.solveHoles_le p readings mixed row high (by simpa [augment] using fit.1)
  | cons q rest =>
    let original := (List.finRange (p+1)).filter fun i => !row i
    let directory := cuts p readings mixed (q::rest)
    let smaller := TrailColumns.compressAtCuts p directory original
    have exactRow : (SparseRow.ofZeros p original).alive = row := funext (SparseRow.alive_encode p row)
    have good := compress_fits readings mixed (q::rest) original high (exactRow.symm ▸ fit)
    have zero : 0 ∈ directory := List.mem_append.mpr (.inl (List.mem_append.mpr (.inl List.mem_cons_self)))
    have sorted := TrailColumns.compressAtCuts_ordered directory original
    have within := TrailColumns.ordered_sublist smaller (candidates p readings mixed (q::rest)) sorted
      (TrailColumns.candidatesAtCuts_ordered p directory) (TrailColumns.compressAtCuts_subset directory zero original)
    have dead := anchor_dead q List.mem_cons_self good.1
    have member := (TrailColumns.dead_ofZeros ..).mp dead
    cases shape : smaller with
    | nil => rw [show TrailColumns.compressAtCuts p directory original = [] from shape] at member; contradiction
    | cons head tail =>
      change smaller.Pairwise _ at sorted
      rw [shape] at sorted within
      change Fits readings mixed (q::rest) (SparseRow.ofZeros p smaller).alive high at good
      rw [shape] at good
      obtain ⟨answer,found,bound⟩ := OrderedCycles.WithState.solve_le _ _ _ within
        ((cycle_fits readings mixed (q::rest) head tail sorted high).mpr good)
      rw [← shape] at bound
      exact ⟨answer,found,Nat.le_trans bound (TrailColumns.compressAtCuts_length directory original)⟩

def rangeLayout (p : Nat) : SeamRanges.Layout p 7 := SeamRanges.fromWidths widthDirectory legacyCode p

theorem rangeLayout_label (p width : Nat) (positive : 0 < width) :
    (rangeLayout p).label width = arcLabel width := generated_width_label width positive

/-- The generated eight-state table is shared by all candidate sites in the batch. -/
def solveEight (p : Nat) (readings : List ThreeLines.Reading) (mixed : List FifthMixedInverse.Request)
    (requests : List Request) : Option (List (Fin (p+1))) :=
  match requests with
  | [] => FifthMixedInverse.solveHolesByRanges p readings mixed
  | _::_ =>
    let table := generatedTable
    SeamRanges.solveTransitions (rangeLayout p) (candidates p readings mixed requests)
      (FifthMixedInverse.augmented (augment readings requests) mixed) (generatedTransition table mixed requests)

theorem solveEight_exact (p : Nat) (readings : List ThreeLines.Reading) (mixed : List FifthMixedInverse.Request)
    (requests : List Request) : solveEight p readings mixed requests = solveEdges p readings mixed requests := by
  cases requests with
  | nil => rfl
  | cons q rest =>
    change SeamRanges.solveTransitions (rangeLayout p) (candidates p readings mixed (q::rest))
      (FifthMixedInverse.augmented (augment readings (q::rest)) mixed)
      (generatedTransition generatedTable mixed (q::rest)) =
      OrderedCycles.WithState.solve (step readings mixed (q::rest)) (candidates p readings mixed (q::rest))
    have sorted : (candidates p readings mixed (q::rest)).Pairwise (fun a b => a.val < b.val) :=
      TrailColumns.candidatesAtCuts_ordered p _
    rw [SeamRanges.solveTransitions_exact _ _ _ _ sorted]
    apply OrderedCycles.WithState.solve_congr
    intro a b state
    simp only [step,generatedTransition_exact,rangeLayout_label p _ (Gap.width_bounds _).1]

private def stateCode (s : Fin 8) : Fin 5 :=
  match s.val with
  | 1 => 1
  | 2 => 2
  | 6 => 3
  | 7 => 4
  | _ => 0

private def stateRep (s : Fin 5) : Fin 8 :=
  match s.val with
  | 1 => 1
  | 2 => 2
  | 3 => 6
  | 4 => 7
  | _ => 0

/-- Widths in different intervals can have the same effect on an age-eight query. -/
def compactArc (a : Fin 7) : Fin 5 :=
  match a.val with
  | 1 => 1
  | 2 => 2
  | 4 => 3
  | 6 => 4
  | _ => 0

private def arcRep (a : Fin 5) : Fin 7 :=
  match a.val with
  | 1 => 1
  | 2 => 2
  | 3 => 4
  | 4 => 6
  | _ => 0

private def rightPulse (s : Fin 8) (a : Fin 7) : Bool := seamPulse (coarse (incomingLabel s)) (coarse a)

private def eighthChecks (s : Fin 8) (a : Fin 7) : Bool × Option Bool × Option Bool :=
  (a == 6 || a == 2,
    if incomingLabel s = 6 then some (a == 4) else none,
    if incomingLabel s = 2 then some (incomingPulse s || rightPulse s a) else none)

private def future (s : Fin 8) (a : Fin 7) : Fin 8 := carry a (rightPulse s a)

/-- The observed response includes the applicability of each delayed check. -/
def eighthMachine : FiniteContextQuotient.Machine 8 7 (Bool × Option Bool × Option Bool) :=
  ⟨eighthChecks,future⟩

def eighthCertificate : FiniteContextQuotient.Certificate eighthMachine :=
  eighthMachine.certifyAll

theorem eighth_refinement :
    ((eighthMachine.compare 1).leaders.map Fin.val = [0,2,6,7]) ∧
    eighthCertificate.depth = 2 ∧ eighthCertificate.classes.size = 5 := by
  decide +kernel

/-- One outgoing label does not suffice to distinguish these two incoming histories. -/
theorem eighth_two_steps :
    (eighthMachine.compare 1).same 0 1 = true ∧
    eighthMachine.trace 0 [2,0] ≠ eighthMachine.trace 1 [2,0] := by decide +kernel

private def generatedCode (s : Fin 8) : Fin 5 := eighthCertificate.classes.codes[s.val]

private theorem generatedCode_exact : ∀ s, generatedCode s = stateCode s := by decide +kernel

private theorem state_roundtrip : ∀ s, stateCode (stateRep s) = s := by decide +kernel

/-- Five distinct codes are necessary to recover the full guarded response stream for every
finite outgoing label sequence. -/
theorem eighth_state_minimum {Code : Type} (encode : Fin 8 → Code)
    (sound : ∀ a b, encode a = encode b → ∀ word, eighthMachine.trace a word = eighthMachine.trace b word) :
    ∃ embedding : Fin 5 → Code, ∀ a b, embedding a = embedding b → a = b := by
  have representatives : ∀ s : Fin 5, stateRep s ∈ (eighthMachine.compare 2).leaders := by decide +kernel
  refine ⟨fun s => encode (stateRep s),fun a b same => ?_⟩
  have agree := eighthMachine.leaders_injective 2 encode sound (representatives a) (representatives b) same
  simpa only [state_roundtrip] using congrArg stateCode agree

private def passesEighth (requests : List Request) (atHole : Fin (p+1)) (checks : Bool × Option Bool × Option Bool) :
    Bool :=
  ((requests.filter fun q => residue p q.anchor == atHole).all fun q => !q.live || checks.1) &&
    (checkArrival requests atHole 1 checks.2.1 && checkArrival requests atHole 6 checks.2.2)

private theorem eighth_exact (requests : List Request) (atHole : Fin (p+1)) (s : Fin 8) (a : Fin 7) :
    transition [] requests atHole s a =
      if passesEighth requests atHole (eighthChecks s a) then some (future s a) else none := by
  have disjoint : incomingLabel s = 6 → incomingLabel s ≠ 2 :=
    fun h => h ▸ (by decide : (6 : Fin 7) ≠ 2)
  by_cases one : incomingLabel s = 6
  · simp [transition,FifthMixedInverse.permits,starts,ends,passesEighth,eighthChecks,one,disjoint one,
      checkArrival,future,rightPulse,Bool.or_assoc]
  · by_cases six : incomingLabel s = 2 <;>
      simp [transition,FifthMixedInverse.permits,starts,ends,passesEighth,eighthChecks,one,six,
        checkArrival,future,rightPulse,Bool.or_assoc]

private theorem outgoing_projection : ∀ s a,
    eighthChecks s (arcRep (compactArc a)) = eighthChecks s a ∧
      stateCode (future s (arcRep (compactArc a))) = stateCode (future s a) := by decide +kernel

private def restore (a : Fin 7) (s : Fin 5) : Fin 8 := carry a (s == 4)

private theorem restore_future : ∀ s a, restore a (stateCode (future s a)) = future s a := by decide +kernel

private def compactNext (program : FiniteContextQuotient.Machine 5 7 (Bool × Option Bool × Option Bool))
    (requests : List Request) (atHole : Fin (p+1)) (s : Fin 5) (a : Fin 5) : Option (Fin 5) :=
  let a := arcRep a
  if passesEighth requests atHole (program.read s a) then some (program.next s a) else none

private theorem compactNext_exact (requests : List Request) (atHole : Fin (p+1)) (s : Fin 8) (a : Fin 7) :
    compactNext eighthCertificate.pack requests atHole (generatedCode s) (compactArc a) =
      (transition [] requests atHole s a).map generatedCode := by
  let rep := arcRep (compactArc a)
  have packed : eighthCertificate.pack.read (generatedCode s) rep = eighthChecks s rep ∧
      eighthCertificate.pack.next (generatedCode s) rep = generatedCode (future s rep) :=
    eighthCertificate.pack_step s rep
  have projection := outgoing_projection s a
  change eighthChecks s rep = _ ∧ stateCode (future s rep) = _ at projection
  rw [eighth_exact]
  change (if passesEighth requests atHole (eighthCertificate.pack.read (generatedCode s) rep)
    then some (eighthCertificate.pack.next (generatedCode s) rep) else none) = _
  rw [packed.1,packed.2,projection.1]
  split
  · change some (generatedCode (future s rep)) = some (generatedCode (future s a))
    exact congrArg some ((generatedCode_exact _).trans (projection.2.trans (generatedCode_exact _).symm))
  · rfl

def compactLayout (p : Nat) : SeamRanges.Layout p 5 :=
  SeamRanges.fromWidths widthDirectory (fun i => compactArc (legacyCode i)) p

theorem compactLayout_label (p width : Nat) (positive : 0 < width) :
    (compactLayout p).label width = compactArc (arcLabel width) :=
  congrArg compactArc (generated_width_label width positive)

private def reachesInitial (a b : Fin (p+1)) (initial : Fin 8) (destination : Fin 5) : Bool :=
  decide (restore (arcLabel (Gap.mk a b).width) destination = initial)

/-- Use five forward states for age-eight requests, retaining the order of all closure targets. -/
def solveFive (p : Nat) (readings : List ThreeLines.Reading) (requests : List Request) : Option (List (Fin (p+1))) :=
  match requests with
  | [] => FifthMixedInverse.solveHolesByRanges p readings []
  | _::_ =>
    let program := eighthCertificate.pack
    SeamRanges.solveProjected (compactLayout p) (candidates p readings [] requests)
      (FifthMixedInverse.augmented (augment readings requests) []) (compactNext program requests) generatedCode reachesInitial

theorem solveFive_exact (p : Nat) (readings : List ThreeLines.Reading) (requests : List Request) :
    solveFive p readings requests = solveEdges p readings [] requests := by
  cases requests with
  | nil => rfl
  | cons q rest =>
    apply SeamRanges.solveProjected_exact _ _ _ _ _ _ _ (TrailColumns.candidatesAtCuts_ordered p _)
    · intro a b s
      rw [compactLayout_label p _ (Gap.width_bounds _).1,compactNext_exact]
      unfold step
      split <;> rfl
    · intro a b s i
      unfold step
      split
      · rw [eighth_exact]
        split
        · simp [reachesInitial,generatedCode_exact,restore_future]
        · simp
      · simp

def solve (p : Nat) (readings : List ThreeLines.Reading) (mixed : List FifthMixedInverse.Request)
    (requests : List Request) : Option (List (Fin (p+1))) :=
  match mixed with
  | [] => solveFive p readings requests
  | _::_ => solveEight p readings mixed requests

theorem solve_exact (p : Nat) (readings : List ThreeLines.Reading) (mixed : List FifthMixedInverse.Request)
    (requests : List Request) : solve p readings mixed requests = solveEdges p readings mixed requests := by
  cases mixed
  · exact solveFive_exact p readings requests
  · exact solveEight_exact p readings _ requests

theorem solve_sound {p : Nat} {readings : List ThreeLines.Reading} {mixed : List FifthMixedInverse.Request}
    {requests : List Request} {holes : List (Fin (p+1))} (hit : solve p readings mixed requests = some holes)
    (high : Bool) :
    holes.Pairwise (fun a b => a.val < b.val) ∧ Fits readings mixed requests (SparseRow.ofZeros p holes).alive high :=
  solveEdges_sound ((solve_exact p readings mixed requests).symm.trans hit) high

def compile (p : Nat) (origin : Int) (readings : List ThreeLines.Reading) (mixed : List FifthMixedInverse.Request)
    (requests : List Request) : Option (FrontProgram p) :=
  (solve p readings mixed requests).map fun holes => ⟨SparseRow.ofZeros p holes,origin,0⟩

theorem compile_complete (p : Nat) (origin : Int) (readings : List ThreeLines.Reading)
    (mixed : List FifthMixedInverse.Request) (requests : List Request) (high : Bool) :
    (compile p origin readings mixed requests).isSome = true ↔ ∃ row : Row p, Fits readings mixed requests row high := by
  constructor
  · intro success
    obtain ⟨_,hit⟩ := Option.isSome_iff_exists.mp success
    obtain ⟨holes,chosen,_⟩ := Option.map_eq_some'.mp hit
    exact ⟨_,(solve_sound chosen high).2⟩
  · rintro ⟨row,fit⟩
    obtain ⟨holes,chosen,_⟩ := solveEdges_le p readings mixed requests row high fit
    simp [compile,solve_exact,chosen]

theorem compile_optimal {p : Nat} {origin : Int} {readings : List ThreeLines.Reading}
    {mixed : List FifthMixedInverse.Request} {requests : List Request} {program : FrontProgram p}
    (hit : compile p origin readings mixed requests = some program)
    (row : Row p) (high : Bool) (fit : Fits readings mixed requests row high) :
    FrontInverse.zeroCount program.row.alive ≤ FrontInverse.zeroCount row := by
  obtain ⟨holes,chosen,rfl⟩ := Option.map_eq_some'.mp hit
  obtain ⟨other,found,bound⟩ := solveEdges_le p readings mixed requests row high fit
  rw [TrailColumns.zeroCount_exact holes (solve_sound chosen high).1,
    Option.some.inj (chosen.symm.trans ((solve_exact p readings mixed requests).trans found))]
  exact bound

theorem compile_physical {p : Nat} {origin : Int} {readings : List ThreeLines.Reading}
    {mixed : List FifthMixedInverse.Request} {requests : List Request} {program : FrontProgram p}
    (hit : compile p origin readings mixed requests = some program) (high : Bool) :
    (∀ r ∈ readings, evolve (planarRule high) r.age program.initial (r.site origin) = r.live) ∧
    (∀ q ∈ mixed, program.row.alive (residue p q.anchor) = false ∧
      evolve (planarRule high) q.age program.initial (q.site origin) = q.live) ∧
    (∀ q ∈ requests, program.row.alive (residue p q.anchor) = false ∧
      evolve (planarRule high) 8 program.initial (q.site origin) = q.live) := by
  obtain ⟨holes,chosen,rfl⟩ := Option.map_eq_some'.mp hit
  let row := (SparseRow.ofZeros p holes).alive
  have fit := (solve_sound chosen high).2
  have older := (FifthMixedInverse.fits_iff (augment readings requests) mixed row high).mp fit.1
  refine ⟨?_,?_,?_⟩
  · intro read used
    rw [FrontProgram.initial,← read.readFor_physical _ (ruleChoice high),← read.rules_agree _ (ruleChoice high)]
    exact older.1 read (List.mem_append.mpr (.inl used))
  · intro q used
    obtain ⟨dead,bit⟩ := older.2 q used
    refine ⟨dead,?_⟩
    let seed := fun x => row (residue p x)
    change (fifthReplay (planarRule high) seed q.age).2 q.column = _ at bit
    cases upper : q.upper
    · rw [fifth_exact _ (ruleChoice high) seed origin q.age q.column] at bit
      simpa [FifthMixedInverse.Request.site,FifthMixedInverse.Request.column,FifthMixedInverse.Request.age,
        FifthMixedInterfaces.Observation.site,upper,FrontProgram.initial,row] using bit
    · rw [fifth_above _ (ruleChoice high) seed origin q.age q.column] at bit
      simpa [FifthMixedInverse.Request.site,FifthMixedInverse.Request.column,FifthMixedInverse.Request.age,
        FifthMixedInterfaces.Observation.site,upper,FrontProgram.initial,row] using bit
  · intro q used
    exact ⟨anchor_dead q used fit.1,(FifthThird.physical q row origin high).symm.trans (fit.2 q used)⟩

end CVLab.PeriodicColumns.FifthThirdBatch
