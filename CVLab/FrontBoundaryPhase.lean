import CVLab.FrontSixthActionRank

namespace CVLab.FrontSixth.History.BoundaryPhase

open FrontFifth.History (phaseOf OrdinalCode SegmentForm ShortCode)
open FrontFifth.History.ShortTail (Profile profile output lowOutput)
open FrontFifth.History.Segment (bitBlocks)
open FrontFifth.History.BoundaryActions (Index)

/-- Prefixes close enough to either boundary to agree with a boundary
    action. The terminal parameter is the distance to saturation minus one. -/
inductive Prefix
  | initial : Fin 22 → Prefix
  | terminal : Fin 37 → Prefix

def Prefix.length (t : Nat) : Prefix → Nat
  | .initial n => n.val
  | .terminal d => 2*t-(d.val+1)

def Prefix.boundary (slot : Fin 29) : Prefix :=
  if low : slot.val < 7 then .initial ⟨slot.val,by omega⟩
  else .terminal ⟨28-slot.val,by omega⟩

theorem Prefix.boundary_length (late : 60 ≤ t) (slot : Fin 29) :
    (boundary slot).length t = FrontFifth.History.BoundaryActions.leading t slot := by
  unfold boundary FrontFifth.History.BoundaryActions.leading
  by_cases low : slot.val < 7
  · simp only [dif_pos low,if_pos low,Prefix.length]
  · simp only [dif_neg low,if_neg low,Prefix.length]
    have := slot.isLt
    omega

/-- The two long probe windows are measured from opposite ends. -/
abbrev Probe (s : Nat) := Sum (Sum (Fin 31) (Fin 40)) (Fin s)

def atProbe (late : 60 ≤ t) : Probe s → OrdinalCode s t
  | .inl (.inl i) => .inl ⟨i.val,by have := i.isLt; omega⟩
  | .inl (.inr j) => .inl ⟨2*t-8-j.val,by omega⟩
  | .inr i => .inr i

/-- Every response is a short name, and the calculation uses only the
    phase catalog and the offsets at the two ends. -/
def responseWith (index : ShortCode → Fin s) (witness : Fin s → ShortCode) (placement : Prefix) (tail : Profile) :
    Probe s → Fin s
  | .inl (.inl i) => index (output tail (match placement with
      | .initial _ => 15
      | .terminal d => d.val+1-8-i.val))
  | .inl (.inr j) => index (output tail (match placement with
      | .initial n => j.val-n.val
      | .terminal _ => 0))
  | .inr i =>
    let prior := witness i
    index (match placement with
      | .initial n => if n.val < 7 then lowOutput prior n.val tail else output tail 15
      | .terminal d => output tail (d.val-prior.1.val))

def response (catalog : Compiled high phase) (placement : Prefix) (tail : Profile) :
    Probe (shortCount high phase) → Fin (shortCount high phase) :=
  responseWith catalog.index catalog.shortWitness placement tail

private theorem output_from_fifteen (tail : Profile) (d : Nat) (far : 15 ≤ d) :
    output tail d = output tail 15 := by
  simp only [output,dif_neg (by omega : ¬ d < 15),dif_neg (by decide : ¬ 15 < 15)]

theorem response_exact (program : BlockProgram high t) (late : 60 ≤ t) (placement : Prefix) (tail : Profile)
    (q : Probe (shortCount high (phaseOf t))) :
    (SegmentForm.mixed (placement.length t) (bitBlocks tail.bits)).runWith (program.ordinal late).machine
      (atProbe late q) = .inr (response program.catalog placement tail q) := by
  have short : tail.bits.length ≤ 6 := by rw [tail.bits_length]; exact Nat.le_of_lt_succ tail.1.isLt
  cases q with
  | inl long =>
    cases long with
    | inl i =>
      have := i.isLt
      unfold atProbe
      rw [six_mixed_long_phase program late _ tail.bits short,tail.realized]
      cases placement with
      | initial n =>
        have := n.isLt
        simp only [response,responseWith,Prefix.length,SegmentForm.center]
        rw [output_from_fifteen tail _ (by omega)]
      | terminal d =>
        have bound := d.isLt
        simp only [response,responseWith,Prefix.length,SegmentForm.center]
        rw [show 2*t-8-(2*t-(d.val+1)) - i.val = d.val+1-8-i.val by omega]
    | inr j =>
      have := j.isLt
      unfold atProbe
      rw [six_mixed_long_phase program late _ tail.bits short,tail.realized]
      cases placement with
      | initial n =>
        have := n.isLt
        simp only [response,responseWith,Prefix.length,SegmentForm.center]
        rw [show 2*t-8-n.val-(2*t-8-j.val) = j.val-n.val by omega]
      | terminal d =>
        have := d.isLt
        simp only [response,responseWith,Prefix.length,SegmentForm.center]
        rw [show 2*t-8-(2*t-(d.val+1))-(2*t-8-j.val) = 0 by omega]
  | inr i =>
    let prior := program.catalog.shortWitness i
    have raw : program.witness (.inr i) = .inr prior := by
      change program.witnesses[i.val] = _
      rw [program.witness_exact,Compiled.expand_short]
    have packed : program.catalog.compress (.inr prior) = .inr i := by
      rw [← program.catalog.expand_short,program.catalog.compress_expand]
    have count := prior.1.isLt
    cases placement with
    | initial n =>
      have := n.isLt
      by_cases small : n.val < 7
      · simp only [if_pos small,Prefix.length,atProbe,response,responseWith]
        rw [← packed,six_mixed_low_phase program late prior n.val (by omega) tail.bits short,tail.realized]
      · simp only [if_neg small,Prefix.length,atProbe,response,responseWith]
        rw [six_wide_prefix_phase program late n.val (by omega) tail.bits short,tail.realized,raw]
        simp only [FrontFifth.History.Code.suffix]
        rw [output_from_fifteen tail (2*t-1-(prior.1.val+n.val)) (by omega)]
    | terminal d =>
      have bound := d.isLt
      simp only [Prefix.length,atProbe,response,responseWith]
      rw [six_wide_prefix_phase program late _ (by omega) tail.bits short,tail.realized,raw]
      change (Sum.inr (program.catalog.index (output tail (2*t-1-(prior.1.val+(2*t-(d.val+1)))))) : CompactCode high t) = _
      rw [show 2*t-1-(prior.1.val+(2*t-(d.val+1))) = d.val-prior.1.val by omega]

def probeOf (late : 60 ≤ t) : OrdinalCode s t → Probe s
  | .inr i => .inr i
  | .inl i =>
    if first : i.val < 31 then .inl (.inl ⟨i.val,first⟩)
    else if gap : i.val < 2*t-47 then .inl (.inl 30)
    else .inl (.inr ⟨2*t-8-i.val,by omega⟩)

private theorem eval_probe (ordinal : FrontFifth.History.OrdinalAdvance s t) (late : 60 ≤ t)
    (placement : Prefix) (tail : List FrontStream.Block) (code : OrdinalCode s t) :
    (SegmentForm.mixed (placement.length t) tail).runWith ordinal.machine code =
      (SegmentForm.mixed (placement.length t) tail).runWith ordinal.machine (atProbe late (probeOf late code)) := by
  cases code with
  | inr _ => rfl
  | inl i =>
    by_cases first : i.val < 31
    · simp only [probeOf,dif_pos first,atProbe]
    · by_cases gap : i.val < 2*t-47
      · simp only [probeOf,dif_neg first,dif_pos gap,atProbe]
        cases placement with
        | initial n =>
          have size := n.isLt
          rw [SegmentForm.mixed_lowWith ordinal _ _ _ (by dsimp [Prefix.length,SegmentForm.center]; omega),
            SegmentForm.mixed_lowWith ordinal _ _ _ (by dsimp [Prefix.length,SegmentForm.center]; omega)]
        | terminal d =>
          have size := d.isLt
          rw [SegmentForm.mixed_highWith ordinal _ _ _ (by dsimp [Prefix.length,SegmentForm.center]; omega),
            SegmentForm.mixed_highWith ordinal _ _ _ (by dsimp [Prefix.length,SegmentForm.center]; omega)]
      · simp only [probeOf,dif_neg first,dif_neg gap,atProbe]
        by_cases within : i.val ≤ 2*t-8
        · have eq : 2*t-8-(2*t-8-i.val) = i.val := by omega
          have indexEq : (⟨2*t-8-(2*t-8-i.val),by omega⟩ : Fin (2*t-6)) = i := Fin.ext eq
          rw [indexEq]
        · have eq : 2*t-8-i.val = 0 := by omega
          have upper : SegmentForm.center t (placement.length t) ≤ 2*t-8 := Nat.sub_le ..
          rw [SegmentForm.mixed_highWith ordinal _ _ _ (by omega),
            SegmentForm.mixed_highWith ordinal _ _ _ (by change _ ≤ 2*t-8-(2*t-8-i.val); omega)]

/-- Responses at the two fixed long windows and at all short names. -/
structure Signature (s : Nat) where
  /-- Fast rejection only. Equal stamps still require full equality. -/
  stamp : UInt64
  first : Vector (Fin s) 31
  last : Vector (Fin s) 40
  short : Vector (Fin s) s
  deriving DecidableEq

def Signature.ofFn (f : Probe s → Fin s) : Signature s :=
  let first := Vector.ofFn (fun i => f (.inl (.inl i)))
  let last := Vector.ofFn (fun j => f (.inl (.inr j)))
  let short := Vector.ofFn (fun i => f (.inr i))
  let step := fun (h : UInt64) (v : Fin s) => 131*h + v.val.toUInt64
  let stamp := short.toArray.foldl step (last.toArray.foldl step (first.toArray.foldl step 0))
  ⟨stamp,first,last,short⟩

def Signature.run (data : Signature s) : Probe s → Fin s
  | .inl (.inl i) => data.first[i.val]
  | .inl (.inr j) => data.last[j.val]
  | .inr i => data.short[i.val]

private theorem Signature.ofFn_run (f : Probe s → Fin s) (q : Probe s) :
    (Signature.ofFn f).run q = f q := by
  rcases q with ((i | j) | k) <;> simp only [Signature.ofFn,Signature.run,Vector.getElem_ofFn]

def signature (catalog : Compiled high phase) (placement : Prefix) (tail : Profile) :
    Signature (shortCount high phase) :=
  Signature.ofFn (response catalog placement tail)

def compile (program : BlockProgram high t) (late : 60 ≤ t) (placement : Prefix) (tail : Profile) :
    FrontFifth.History.OrdinalAction.Key (shortCount high (phaseOf t)) t :=
  FrontFifth.History.OrdinalAction.compile (program.ordinal late) (.mixed (placement.length t) (bitBlocks tail.bits))

theorem compile_boundary (program : BlockProgram high t) (late : 60 ≤ t) (index : Index) :
    compile program late (Prefix.boundary index.1) index.2 =
      FrontFifth.History.BoundaryActions.compile (program.ordinal late) index := by
  unfold compile FrontFifth.History.BoundaryActions.compile FrontFifth.History.BoundaryActions.form
  rw [Prefix.boundary_length late]

private theorem compile_probes (program : BlockProgram high t) (late : 60 ≤ t) (placement : Prefix) (tail : Profile)
    (q : Probe (shortCount high (phaseOf t))) :
    (compile program late placement tail).run (atProbe late q) = .inr ((signature program.catalog placement tail).run q) := by
  rw [compile,FrontFifth.History.OrdinalAction.compile_exact,response_exact,signature,Signature.ofFn_run]

theorem compile_probeOf (program : BlockProgram high t) (late : 60 ≤ t) (placement : Prefix) (tail : Profile)
    (code : CompactCode high t) :
    (compile program late placement tail).run code = .inr ((signature program.catalog placement tail).run (probeOf late code)) := by
  rw [compile,FrontFifth.History.OrdinalAction.compile_exact,
    eval_probe (program.ordinal late) late placement,
    response_exact,signature,Signature.ofFn_run]

def keySignature (program : BlockProgram high t) (late : 60 ≤ t)
    (key : FrontFifth.History.OrdinalAction.Key (shortCount high (phaseOf t)) t) :
    Signature (shortCount high (phaseOf t)) :=
  Signature.ofFn fun q =>
    match key.run (atProbe late q) with
    | .inr label => label
    | .inl _ => program.catalog.index ⟨0,none⟩

theorem keySignature_compile (program : BlockProgram high t) (late : 60 ≤ t)
    (placement : Prefix) (tail : Profile) :
    keySignature program late (compile program late placement tail) = signature program.catalog placement tail := by
  unfold keySignature signature
  apply congrArg Signature.ofFn
  funext q
  rw [compile_probes,signature,Signature.ofFn_run]

theorem compile_eq_iff (program : BlockProgram high t) (late : 60 ≤ t)
    (a b : Prefix) (x y : Profile) :
    compile program late a x = compile program late b y ↔
      signature program.catalog a x = signature program.catalog b y := by
  constructor
  · intro same
    simpa only [keySignature_compile] using congrArg (keySignature program late) same
  · intro same
    apply (FrontFifth.History.OrdinalAction.compile_eq_iff (program.ordinal late) _ _).mpr
    intro code
    rw [← FrontFifth.History.OrdinalAction.compile_exact,← FrontFifth.History.OrdinalAction.compile_exact]
    change (compile program late a x).run code = (compile program late b y).run code
    rw [compile_probeOf,compile_probeOf,same]

private def Prefix.inside : Prefix → Bool
  | .initial n => decide (7 ≤ n.val)
  | .terminal d => decide (22 ≤ d.val)

private theorem Prefix.inside_iff (late : 60 ≤ t) (placement : Prefix) :
    placement.inside = true ↔ 7 ≤ placement.length t ∧ placement.length t ≤ 2*t-23 := by
  cases placement with
  | initial n =>
    have := n.isLt
    simp only [inside,Prefix.length,decide_eq_true_eq]
    omega
  | terminal d =>
    have := d.isLt
    simp only [inside,Prefix.length,decide_eq_true_eq]
    omega

private def interiorPrefixes : List Prefix :=
  (((List.finRange 22).map Prefix.initial) ++ ((List.finRange 37).map Prefix.terminal)).filter Prefix.inside

private theorem mem_interiorPrefixes (placement : Prefix) :
    placement ∈ interiorPrefixes ↔ placement.inside = true := by
  rw [interiorPrefixes,List.mem_filter,and_iff_right_iff_imp]
  intro _
  cases placement with
  | initial n =>
    exact List.mem_append_left _ (List.mem_map.mpr ⟨n,mem_finRange n,rfl⟩)
  | terminal d =>
    exact List.mem_append_right _ (List.mem_map.mpr ⟨d,mem_finRange d,rfl⟩)

open FrontFifth.History.BoundaryActions (Nonconstant Interior moving_short)
open FrontFifth.History.OrdinalAction (compile_exact compile_mixed_anchor_bounds)

private theorem interior_anchor (program : BlockProgram high t) (late : 60 ≤ t)
    (leading : FrontFifth.History.InteriorMixed.Leading t) (tail : List FrontStream.Block)
    (moving : Nonconstant (FrontFifth.History.OrdinalAction.compile (program.ordinal late) (.mixed leading.val tail))) :
    ∃ pos, (FrontFifth.History.OrdinalAction.compile (program.ordinal late) (.mixed leading.val tail)).long.sparseLast =
      some pos := by
  rw [FrontFifth.History.InteriorMixed.compile_sparseLast]
  let prepared := FrontFifth.History.InteriorMixed.prepare (program.ordinal late) tail
  cases last : prepared.lastInWindow with
  | none =>
    obtain ⟨value,same⟩ := (FrontFifth.History.InteriorMixed.constant_iff (program.ordinal late) leading tail).mpr last
    exact False.elim (moving ⟨value,fun code => by
      rw [compile_exact,← FrontFifth.History.InteriorMixed.compile_exact]
      exact same code⟩)
  | some pos =>
    change ∃ p, (prepared.atLeading leading).lastChange = some p
    simp only [FrontFifth.History.InteriorMixed.Prepared.atLeading,last,Option.map_some]
    exact ⟨_,rfl⟩

/-- A nonconstant interior action agreeing with a boundary action has
    a physical representative in the same fixed probe windows. -/
theorem interior_iff (program : BlockProgram high t) (late : 60 ≤ t) (index : Index)
    (moving : Nonconstant (compile program late (Prefix.boundary index.1) index.2)) :
    Interior (program.ordinal late) (compile program late (Prefix.boundary index.1) index.2) ↔
      ∃ placement ∈ interiorPrefixes, ∃ tail : Profile,
        signature program.catalog placement tail = signature program.catalog (Prefix.boundary index.1) index.2 := by
  let ordinal := program.ordinal late
  let boundary := Prefix.boundary index.1
  let key := compile program late boundary index.2
  constructor
  · rintro ⟨n,tail,matched⟩
    change FrontFifth.History.OrdinalAction.compile ordinal (.mixed n.val tail) = key at matched
    have found : Nonconstant (FrontFifth.History.OrdinalAction.compile ordinal (.mixed n.val tail)) :=
      matched ▸ moving
    obtain ⟨pos,anchor⟩ := interior_anchor program late n tail found
    have interiorBounds := compile_mixed_anchor_bounds ordinal n.val tail pos anchor
    have boundaryAnchor : key.long.sparseLast = some pos := by
      rw [← matched]
      exact anchor
    have boundaryBounds := compile_mixed_anchor_bounds ordinal (boundary.length t) (bitBlocks index.2.bits) pos boundaryAnchor
    have lowN := n.property.1
    have highN := n.property.2
    obtain ⟨placement,chosen⟩ : ∃ p : Prefix, p.length t = n.val := by
      by_cases low : index.1.val < 7
      · have edge : boundary.length t = index.1.val := by
          rw [show boundary.length t = _ from Prefix.boundary_length late index.1]
          exact if_pos low
        rw [edge] at boundaryBounds
        refine ⟨.initial ⟨n.val,?_⟩,rfl⟩
        simp only [SegmentForm.center] at interiorBounds boundaryBounds
        omega
      · have edge : boundary.length t = 2*t-22+(index.1.val-7) := by
          rw [show boundary.length t = _ from Prefix.boundary_length late index.1]
          exact if_neg low
        rw [edge] at boundaryBounds
        let d : Fin 37 := ⟨2*t-n.val-1,by
          simp only [SegmentForm.center] at interiorBounds boundaryBounds
          omega⟩
        exact ⟨.terminal d,by dsimp [Prefix.length,d]; omega⟩
    have fits := moving_short ordinal n.val tail matched moving
    let shape := profile (FrontFifth.History.Segment.blockBits tail)
      (by rwa [FrontFifth.History.Segment.blockBits_length])
    have normalized : compile program late placement shape = key := by
      unfold compile
      rw [chosen,← matched]
      exact (FrontFifth.History.OrdinalAction.compile_eq_iff ordinal _ _).mpr
        (fun code => (six_mixed_profile program late n.val tail fits code).symm)
    refine ⟨placement,(mem_interiorPrefixes placement).mpr ((Prefix.inside_iff late placement).mpr ?_),shape,
      (compile_eq_iff program late ..).mp normalized⟩
    rw [chosen]
    exact n.property
  · rintro ⟨placement,appears,tail,same⟩
    have inside := (Prefix.inside_iff late placement).mp ((mem_interiorPrefixes placement).mp appears)
    exact ⟨⟨placement.length t,inside⟩,bitBlocks tail.bits,(compile_eq_iff program late ..).mpr same⟩

private def Signature.base (sig : Signature s) : Fin s := sig.run (.inl (.inl 0))

private def Signature.varying (sig : Signature s) : Bool :=
  decide (sig ≠ Signature.ofFn (fun _ => sig.base))

private theorem varying_iff (program : BlockProgram high t) (late : 60 ≤ t)
    (placement : Prefix) (tail : Profile) :
    (signature program.catalog placement tail).varying = true ↔
      Nonconstant (compile program late placement tail) := by
  let sig := signature program.catalog placement tail
  change sig.varying = true ↔ _
  rw [Signature.varying,decide_eq_true_eq]
  constructor
  · intro varies
    rintro ⟨value,same⟩
    have atZero := (compile_probes program late placement tail (.inl (.inl 0))).symm.trans
      (same (atProbe late (.inl (.inl 0))))
    change (Sum.inr sig.base : CompactCode high t) = value at atZero
    apply varies
    change signature program.catalog placement tail = _
    rw [← keySignature_compile program late placement tail]
    unfold keySignature
    apply congrArg Signature.ofFn
    funext q
    rw [same (atProbe late q),← atZero]
  · intro moving constant
    apply moving
    refine ⟨.inr sig.base, fun code => ?_⟩
    rw [compile_probeOf]
    have eq := congrArg (fun data : Signature _ => data.run (probeOf late code)) constant
    dsimp only at eq
    rw [Signature.ofFn_run] at eq
    exact congrArg Sum.inr eq

private def interiorNamesWith (build : Prefix → Profile → Signature s) : List (Signature s) :=
  interiorPrefixes.flatMap fun placement =>
    FrontFifth.History.ShortTail.profiles.map (build placement)

private def interiorNames (catalog : Compiled high phase) : List (Signature (shortCount high phase)) :=
  interiorNamesWith (signature catalog)

private theorem mem_interiorNames (catalog : Compiled high phase) (sig : Signature (shortCount high phase)) :
    sig ∈ interiorNames catalog ↔
      ∃ placement ∈ interiorPrefixes, ∃ tail : Profile, signature catalog placement tail = sig := by
  simp only [interiorNames,interiorNamesWith,List.mem_flatMap,List.mem_map,FrontFifth.History.ShortTail.profiles_complete,true_and]

private instance : BEq (Signature s) where
  beq a b := a.stamp == b.stamp && decide (a = b)

private instance : LawfulBEq (Signature s) where
  eq_of_beq h := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp h).2
  rfl := by
    intro a
    change (a.stamp == a.stamp && decide (a = a)) = true
    simp

open FrontFifth.History.BoundaryActions (novel indices indices_complete)
open FrontSixth.History.BoundaryActions (six_mem_candidates_iff six_mem_novel_iff)

private abbrev ShortTable (α : Type) := Vector (α × Vector (Vector α 15) 7) 7

/-- Cache the 7 empty and 420 two-endpoint short codes. The unused
    rows are padded with the empty code for their suffix length. -/
private def rememberShort (f : ShortCode → α) : ShortTable α :=
  Vector.ofFn fun count : Fin 7 =>
    let empty := f ⟨count,none⟩
    (empty,Vector.ofFn fun right : Fin 7 =>
      if valid : right.val < 7-count.val then
        Vector.ofFn fun left : Fin 15 => f ⟨count,some (left,⟨right.val,valid⟩)⟩
      else Vector.replicate 15 empty)

private def readShort (table : ShortTable α) : ShortCode → α
  | ⟨count,none⟩ => table[count.val].1
  | ⟨count,some (left,right)⟩ =>
    have ok : right.val < 7 := by have := right.isLt; omega
    table[count.val].2[right.val][left.val]

private theorem rememberShort_eq (f : ShortCode → α) : readShort (rememberShort f) = f := by
  funext code
  obtain ⟨count,_ | ⟨left,right⟩⟩ := code
  · simp only [readShort,rememberShort,Vector.getElem_ofFn]
  · simp only [readShort,rememberShort,Vector.getElem_ofFn,dif_pos right.isLt]

private def selectNovel (build : Prefix → Profile → Signature s) : List (Signature s) :=
  let inside := interiorNamesWith build
  ((indices.map fun i => build (Prefix.boundary i.1) i.2).filter
    (fun data => data.varying && !inside.contains data)).eraseDups

/-- The boundary correction in phase coordinates. Interior comparisons
    use only prefix lengths close to either of the two ends. -/
def phaseNovel (catalog : Compiled high phase) : List (Signature (shortCount high phase)) :=
  let index := rememberShort catalog.index
  let witness := Vector.ofFn catalog.shortWitness
  selectNovel fun placement tail => Signature.ofFn (responseWith (readShort index) (fun i => witness[i.val]) placement tail)

private theorem phaseNovel_eq (catalog : Compiled high phase) :
    phaseNovel catalog = selectNovel (signature catalog) := by
  simp only [phaseNovel,rememberShort_eq,Vector.getElem_ofFn]
  rfl

private theorem candidate_novel_iff (program : BlockProgram high t) (late : 60 ≤ t) (index : Index) :
    compile program late (Prefix.boundary index.1) index.2 ∈ novel (program.ordinal late) ↔
      (signature program.catalog (Prefix.boundary index.1) index.2).varying = true ∧
      signature program.catalog (Prefix.boundary index.1) index.2 ∉ interiorNames program.catalog := by
  rw [six_mem_novel_iff]
  let data := signature program.catalog (Prefix.boundary index.1) index.2
  constructor
  · rintro ⟨moving,_,outside⟩
    refine ⟨(varying_iff program late ..).mpr moving,fun member => outside ?_⟩
    exact (interior_iff program late index moving).mpr ((mem_interiorNames program.catalog data).mp member)
  · rintro ⟨varying,outside⟩
    have moving := (varying_iff program late ..).mp varying
    have candidate : compile program late (Prefix.boundary index.1) index.2 ∈ FrontFifth.History.BoundaryActions.candidates (program.ordinal late) := by
      rw [compile_boundary]
      exact List.mem_map.mpr ⟨index,indices_complete index,rfl⟩
    refine ⟨moving,(six_mem_candidates_iff program late _ moving).mp candidate,fun would => outside ?_⟩
    exact (mem_interiorNames program.catalog data).mpr ((interior_iff program late index moving).mp would)

/-- Deduplication visits the same indices in the same order when two
    labelings induce exactly the same equality relation. -/
private theorem map_distinct_loop [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (f : γ → α) (g : γ → β) (convert : α → β) (read : ∀ x, convert (f x) = g x)
    (same : ∀ x y, f x = f y ↔ g x = g y) (todo seen : List γ) :
    (List.eraseDups.loop (todo.map f) (seen.map f)).map convert =
      List.eraseDups.loop (todo.map g) (seen.map g) := by
  induction todo generalizing seen with
  | nil =>
    simp only [List.map_nil,List.eraseDups.loop,List.map_reverse,List.map_map]
    exact congrArg List.reverse (List.map_congr_left fun x _ => read x)
  | cons x xs ih =>
    have member : List.elem (f x) (seen.map f) = List.elem (g x) (seen.map g) := by
      rw [Bool.eq_iff_iff,List.elem_iff,List.elem_iff,List.mem_map,List.mem_map]
      simp only [same]
    rw [List.map_cons,List.map_cons,List.eraseDups.loop,List.eraseDups.loop,member]
    cases List.elem (g x) (seen.map g) with
    | true => exact ih seen
    | false => exact ih (x :: seen)

/-- Even the order of the boundary ranks is preserved by the change
    of coordinates. This permits one directory per phase. -/
theorem novel_signatures (program : BlockProgram high t) (late : 60 ≤ t) :
    (novel (program.ordinal late)).map (keySignature program late) = phaseNovel program.catalog := by
  let ordinal := program.ordinal late
  let f := FrontFifth.History.BoundaryActions.compile ordinal
  let g := fun i : Index => signature program.catalog (Prefix.boundary i.1) i.2
  let keep := fun data : Signature (shortCount high (phaseOf t)) =>
    data.varying && !(interiorNames program.catalog).contains data
  have asCompile (i : Index) : f i = compile program late (Prefix.boundary i.1) i.2 :=
    (compile_boundary program late i).symm
  have read (i : Index) : keySignature program late (f i) = g i := by
    rw [asCompile,keySignature_compile]
  have same (i j : Index) : f i = f j ↔ g i = g j := by
    rw [asCompile,asCompile]
    exact compile_eq_iff program late ..
  obtain ⟨accept,recipe⟩ := FrontFifth.History.BoundaryActions.novel_as_filter ordinal
  have equivalent (i : Index) : accept (f i) = keep (g i) := by
    have member : f i ∈ FrontFifth.History.BoundaryActions.candidates ordinal :=
      List.mem_map.mpr ⟨i,indices_complete i,rfl⟩
    have chosen : f i ∈ novel ordinal ↔ accept (f i) = true := by
      simp only [recipe,List.eraseDups,eraseDupsLoop_member,List.not_mem_nil,or_false,List.mem_filter,member,true_and]
    rw [Bool.eq_iff_iff,← chosen,asCompile]
    simp only [keep,g,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,List.contains_iff_mem]
    exact candidate_novel_iff program late i
  rw [phaseNovel_eq,recipe]
  change (((indices.map f).filter accept).eraseDups).map (keySignature program late) =
    ((indices.map g).filter keep).eraseDups
  have accepted : indices.filter (accept ∘ f) = indices.filter (keep ∘ g) :=
    List.filter_congr fun i _ => equivalent i
  rw [List.filter_map,List.filter_map,accepted]
  exact map_distinct_loop f g _ read same _ []

theorem novel_realized (program : BlockProgram high t) (late : 60 ≤ t)
    (key : FrontFifth.History.OrdinalAction.Key (shortCount high (phaseOf t)) t)
    (mem : key ∈ novel (program.ordinal late)) :
    ∃ index : Index, compile program late (Prefix.boundary index.1) index.2 = key := by
  obtain ⟨moving,realized,_⟩ := (six_mem_novel_iff program late key).mp mem
  obtain ⟨index,_,eq⟩ := List.mem_map.mp ((six_mem_candidates_iff program late key moving).mpr realized)
  exact ⟨index,(compile_boundary program late index).trans eq⟩

/-- The full boundary correction factors through the four age phases. -/
theorem length_phaseNovel (program : BlockProgram high t) (late : 60 ≤ t) :
    (novel (program.ordinal late)).length = (phaseNovel program.catalog).length := by
  rw [← novel_signatures program late,List.length_map]

def correction (high : Bool) (phase : Fin 4) : Nat :=
  (phaseNovel (Compiled.prepare high phase)).length

theorem length_correction (program : BlockProgram high t) (late : 60 ≤ t) :
    (novel (program.ordinal late)).length = correction high (phaseOf t) := by
  rw [length_phaseNovel program late,Compiled.unique program.catalog (Compiled.prepare high (phaseOf t))]
  rfl

theorem same_phase (program : BlockProgram high t) (late : 60 ≤ t)
    (other : BlockProgram high u) (otherLate : 60 ≤ u) (same : phaseOf t = phaseOf u) :
    (novel (program.ordinal late)).length = (novel (other.ordinal otherLate)).length := by
  rw [length_correction program late,length_correction other otherLate,same]

/-- A phase table can be reused for all later ages of the same rule. -/
def countFrom (high : Bool) (t : Nat) (boundary : Nat) : Nat :=
  minimumCount high t + (2*t + (ActionRank.InteriorSize high t + boundary))

theorem count_phase (program : BlockProgram high t) (late : 60 ≤ t) :
    ActionRank.count program late = countFrom high t (correction high (phaseOf t)) := by
  unfold ActionRank.count ActionRank.boundarySize countFrom
  rw [length_correction program late]

/-- Each phase has its own affine growth law. This increment needs no
    computation of the boundary table, even for the starting age. -/
theorem count_add_four_mul (program : BlockProgram high t) (late : 60 ≤ t) (k : Nat)
    (later : BlockProgram high (t+4*k)) :
    ActionRank.count later (by omega) = ActionRank.count program late +
      (16*k + ShortTailCount.shapeCount high (phaseOf t) * (8*k)) := by
  have same : phaseOf (t+4*k) = phaseOf t := by
    apply Fin.ext
    simp only [phaseOf]
    omega
  rw [count_phase later,count_phase program]
  unfold countFrom minimumCount ActionRank.InteriorSize
  rw [same,show 2*(t+4*k)-29 = (2*t-29)+8*k by omega,
    Nat.mul_add (ShortTailCount.shapeCount high (phaseOf t))]
  omega

end CVLab.FrontSixth.History.BoundaryPhase
