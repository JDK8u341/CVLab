import CVLab.MovingBandSeamCandidates
import CVLab.MovingBandTwoColumnCode
import CVLab.MovingBandThreeColumnShift
import Std.Data.TreeMap.Lemmas

namespace CVLab.CausalColumnSeam.ExteriorCut.MovingBand

/-- A failed quietness check rejects any partner. An accepted key retains
    just the counts facing the partner, in the compact column order. -/
abbrev DirectionKey := Option (Array (Array Nat))

def CompactSeamProfile.directionKey (p : CompactSeamProfile width) (above : Bool) : DirectionKey :=
  if p.quiet then
    some (Array.ofFn fun d : Fin (width+1) =>
      Array.ofFn fun t : Fin (directionalLength width d.val) =>
        let counts := p.counts t.val d
        if above then counts.2 else counts.1)
  else none

private theorem has_directionKey (p : CompactSeamProfile width) (above : Bool) :
    (p.directionKey above).isSome = p.quiet := by
  unfold CompactSeamProfile.directionKey
  cases p.quiet <;> rfl

private theorem directionKey_counts (a b : CompactSeamProfile width) (above : Bool)
    (okA : a.quiet = true) (okB : b.quiet = true)
    (same : a.directionKey above = b.directionKey above)
    (d : Fin (width+1)) (t : Nat) (retained : t < directionalLength width d.val) :
    (if above then (a.counts t d).2 else (a.counts t d).1) =
      (if above then (b.counts t d).2 else (b.counts t d).1) := by
  have equal := same
  simp only [CompactSeamProfile.directionKey,okA,okB,if_true,Option.some.injEq] at equal
  have reads := congrArg (fun columns : Array (Array Nat) => (columns[d.val]?.getD #[])[t]?) equal
  simpa [Array.getElem?_eq_getElem,Array.size_ofFn,d.isLt,retained] using reads

private theorem key_quiet (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (cut : Int) (above : Bool) (a b : MovingBand width)
    (same : (makeCompactSeamProfile rule a cut).directionKey above =
      (makeCompactSeamProfile rule b cut).directionKey above) :
    a.checkSeparator rule cut = b.checkSeparator rule cut := by
  have flag := congrArg Option.isSome same
  simpa only [has_directionKey,compact_quiet,profile_quiet rule supported] using flag

private theorem key_read (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (cut : Int) (above : Bool) (a b : MovingBand width)
    (same : (makeCompactSeamProfile rule a cut).directionKey above =
      (makeCompactSeamProfile rule b cut).directionKey above)
    (okA : a.checkSeparator rule cut = true) (okB : b.checkSeparator rule cut = true)
    (t : Nat) (before : t < separatorHorizon width) (x : Fin (width+1)) :
    (a.run rule t).contribution (if above then cut+1 else cut-1) x.val =
      (b.run rule t).contribution (if above then cut+1 else cut-1) x.val := by
  let distance : Fin (width+1) := ⟨width-x.val,by omega⟩
  have address : width-distance.val = x.val := by dsimp [distance]; have := x.isLt; omega
  let pa := makeCompactSeamProfile rule a cut
  let pb := makeCompactSeamProfile rule b cut
  have agree : (if above then (pa.counts t distance).2 else (pa.counts t distance).1) =
      (if above then (pb.counts t distance).2 else (pb.counts t distance).1) := by
    by_cases kept : t < directionalLength width distance.val
    · apply directionKey_counts pa pb above
        (by simpa only [pa,compact_quiet,profile_quiet rule supported] using okA)
        (by simpa only [pb,compact_quiet,profile_quiet rule supported] using okB) same distance t kept
    · simp only [pa,pb,CompactSeamProfile.counts,compactColumn_size,dif_neg kept]
  rw [show pa.counts t distance = _ from compact_counts_exact rule supported a cut okA t before distance,
    show pb.counts t distance = _ from compact_counts_exact rule supported b cut okB t before distance,address] at agree
  cases above <;> exact agree

theorem directionKey_incoming (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (cut : Int) (a b : MovingBand width)
    (same : (makeCompactSeamProfile rule a cut).directionKey true =
      (makeCompactSeamProfile rule b cut).directionKey true) : SameIncoming rule cut a b := by
  intro lower
  have flag := key_quiet rule supported cut true a b same
  apply Bool.eq_iff_iff.mpr
  simp only [checkPair_iff_contributions rule supported]
  constructor
  · rintro ⟨low,okA,checks⟩
    have okB := flag.symm.trans okA
    refine ⟨low,okB,fun t before x => ?_⟩
    have equal := key_read rule supported cut true a b same okA okB t before x
    simp only [if_true] at equal
    rw [← equal]
    exact checks t before x
  · rintro ⟨low,okB,checks⟩
    have okA := flag.trans okB
    refine ⟨low,okA,fun t before x => ?_⟩
    have equal := key_read rule supported cut true a b same okA okB t before x
    simp only [if_true] at equal
    rw [equal]
    exact checks t before x

theorem directionKey_outgoing (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (cut : Int) (a b : MovingBand width)
    (same : (makeCompactSeamProfile rule a cut).directionKey false =
      (makeCompactSeamProfile rule b cut).directionKey false) : SameOutgoing rule cut a b := by
  intro upper
  have flag := key_quiet rule supported cut false a b same
  apply Bool.eq_iff_iff.mpr
  simp only [checkPair_iff_contributions rule supported]
  constructor
  · rintro ⟨okA,high,checks⟩
    have okB := flag.symm.trans okA
    refine ⟨okB,high,fun t before x => ?_⟩
    have equal := key_read rule supported cut false a b same okA okB t before x
    simp only [Bool.false_eq_true,if_false] at equal
    rw [← equal]
    exact checks t before x
  · rintro ⟨okB,high,checks⟩
    have okA := flag.trans okB
    refine ⟨okA,high,fun t before x => ?_⟩
    have equal := key_read rule supported cut false a b same okA okB t before x
    simp only [Bool.false_eq_true,if_false] at equal
    rw [equal]
    exact checks t before x

/-- The two- and three-column cases use their minimal behavior codes.
    Wider bands retain the directional projection of the compact profile. -/
def boundaryKey (rule : Rule) (cut : Int) (above : Bool) (donor : MovingBand width) : DirectionKey :=
  if size : width = 1 then
    (twoColumnCode rule cut above (size ▸ donor)).map fun n => #[#[n.val]]
  else if size : width = 2 then
    some #[#[(ThreeColumnSeam.encodeAt (rule false 6) (!above) cut (size ▸ donor)).val]]
  else (makeCompactSeamProfile rule donor cut).directionKey above

private theorem twoColumnKey_injective (a b : TwoColumnCode)
    (same : (a.map fun n => #[#[n.val]]) = (b.map fun n => #[#[n.val]])) : a = b := by
  cases a with
  | none => cases b <;> simp at same ⊢
  | some a =>
    cases b with
    | none => simp at same
    | some b =>
      have keys := Option.some.inj same
      have address := congrArg (fun rows : Array (Array Nat) => (rows[0]?.getD #[])[0]?) keys
      have equal : a.val = b.val := by simpa using address
      exact congrArg some (Fin.ext equal)

private theorem encodedSingleton_eq {n : Nat} {a b : Fin n}
    (same : (some #[#[a.val]] : DirectionKey) = some #[#[b.val]]) : a = b := by
  have keys := Option.some.inj same
  have first := congrArg (fun rows : Array (Array Nat) => (rows[0]?.getD #[])[0]?) keys
  apply Fin.ext
  simpa using first

private theorem rule_of_six (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    (if rule false 6 then highLife else life) = rule := by
  rcases supported with rfl|rfl <;> rfl

theorem boundaryKey_incoming (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (cut : Int) (a b : MovingBand width) (same : boundaryKey rule cut true a = boundaryKey rule cut true b) :
    SameIncoming rule cut a b := by
  by_cases size : width = 1
  · subst width
    have code := twoColumnKey_injective _ _ (by simpa only [boundaryKey,dif_pos rfl] using same)
    intro lower
    rw [← twoColumn_compatible_exact rule supported cut lower a,
      ← twoColumn_compatible_exact rule supported cut lower b,code]
  · by_cases three : width = 2
    · subst width
      have code := encodedSingleton_eq (by simpa only [boundaryKey,dif_neg size,dif_pos rfl,Bool.not_true] using same)
      intro lower
      have aExact := ThreeColumnSeam.decodeAt_exact (rule false 6) false cut a lower
      have bExact := ThreeColumnSeam.decodeAt_exact (rule false 6) false cut b lower
      simp only [Bool.false_eq_true,if_false,rule_of_six rule supported] at aExact bExact
      rw [← aExact,← bExact,code]
    · exact directionKey_incoming rule supported cut a b
        (by simpa only [boundaryKey,dif_neg size,dif_neg three] using same)

theorem boundaryKey_outgoing (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (cut : Int) (a b : MovingBand width) (same : boundaryKey rule cut false a = boundaryKey rule cut false b) :
    SameOutgoing rule cut a b := by
  by_cases size : width = 1
  · subst width
    have code := twoColumnKey_injective _ _ (by simpa only [boundaryKey,dif_pos rfl] using same)
    intro upper
    rw [← twoColumn_compatible_exact rule supported cut a upper,
      ← twoColumn_compatible_exact rule supported cut b upper,code]
  · by_cases three : width = 2
    · subst width
      have code := encodedSingleton_eq (by simpa only [boundaryKey,dif_neg size,dif_pos rfl,Bool.not_false] using same)
      intro upper
      have aExact := ThreeColumnSeam.decodeAt_exact (rule false 6) true cut a upper
      have bExact := ThreeColumnSeam.decodeAt_exact (rule false 6) true cut b upper
      simp only [if_true,rule_of_six rule supported] at aExact bExact
      rw [← aExact,← bExact,code]
    · exact directionKey_outgoing rule supported cut a b
        (by simpa only [boundaryKey,dif_neg size,dif_neg three] using same)

namespace SeamChain

/-- The absent end of a chain contributes no key. A middle donor contributes
    both directional keys as one ordered key. -/
def donorKey (rule : Rule) (incoming outgoing : Option Int) (donor : MovingBand width) :
    List DirectionKey :=
  (incoming.toList.map fun row => boundaryKey rule row true donor) ++
  (outgoing.toList.map fun row => boundaryKey rule row false donor)

private theorem donorKey_incoming (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (cut : Int) (outgoing : Option Int) (a b : MovingBand width)
    (same : donorKey rule (some cut) outgoing a = donorKey rule (some cut) outgoing b) :
    SameIncoming rule cut a b := by
  exact boundaryKey_incoming rule supported cut a b (by simpa only [donorKey,Option.toList,List.map_cons,
    List.map_nil,List.cons_append,List.nil_append,List.cons.injEq] using (List.cons.inj same).1)

private theorem donorKey_outgoing (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (incoming : Option Int) (cut : Int) (a b : MovingBand width)
    (same : donorKey rule incoming (some cut) a = donorKey rule incoming (some cut) b) :
    SameOutgoing rule cut a b := by
  apply boundaryKey_outgoing rule supported cut a b
  cases incoming with
  | none => simpa [donorKey,Option.toList] using same
  | some row =>
    change _ :: [_] = _ :: [_] at same
    simpa only [List.cons.injEq,and_true] using (List.cons.inj same).2

private abbrev DonorMap (width : Nat) := Std.TreeMap (List DirectionKey) (MovingBand width)

private def donorMap (key : MovingBand width → List DirectionKey) :
    List (MovingBand width) → DonorMap width
  | [] => ∅
  | donor::rest => (donorMap key rest).insert (key donor) donor

private theorem donorMap_some (key : MovingBand width → List DirectionKey)
    (pool : List (MovingBand width)) (k : List DirectionKey) (donor : MovingBand width)
    (found : (donorMap key pool)[k]? = some donor) : donor ∈ pool ∧ key donor = k := by
  induction pool with
  | nil => simp [donorMap] at found
  | cons first rest prior =>
    rw [donorMap,Std.TreeMap.getElem?_insert] at found
    split at found
    · rename_i equal
      cases Option.some.inj found
      exact ⟨List.mem_cons_self,Std.LawfulEqCmp.eq_of_compare equal⟩
    · have ⟨present,equal⟩ := prior found
      exact ⟨List.mem_cons_of_mem _ present,equal⟩

private theorem donorMap_find (key : MovingBand width → List DirectionKey)
    (pool : List (MovingBand width)) (donor : MovingBand width) (present : donor ∈ pool) :
    ∃ selected, (donorMap key pool)[key donor]? = some selected := by
  induction pool with
  | nil => simp at present
  | cons first rest prior =>
    rw [donorMap,Std.TreeMap.getElem?_insert]
    split
    · exact ⟨first,rfl⟩
    · rename_i apart
      rcases List.mem_cons.mp present with same|inside
      · subst first
        exact False.elim (apart (Std.ReflCmp.compare_self))
      · exact prior inside

private theorem donorMap_size (key : MovingBand width → List DirectionKey) (pool : List (MovingBand width)) :
    (donorMap key pool).size ≤ pool.length := by
  induction pool with
  | nil => exact Nat.le_refl _
  | cons first rest prior =>
    exact Nat.le_trans Std.TreeMap.size_insert_le (Nat.succ_le_succ prior)

def representatives (rule : Rule) (incoming outgoing : Option Int) (pool : List (MovingBand width)) :
    List (MovingBand width) :=
  (donorMap (donorKey rule incoming outgoing) pool).toList.map Prod.snd

theorem representatives_subset (rule : Rule) (incoming outgoing : Option Int)
    (pool : List (MovingBand width)) {donor : MovingBand width}
    (kept : donor ∈ representatives rule incoming outgoing pool) : donor ∈ pool := by
  obtain ⟨⟨key,representative⟩,present,rfl⟩ := List.mem_map.mp kept
  exact (donorMap_some _ pool key representative (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp present)).1

theorem representatives_cover (rule : Rule) (incoming outgoing : Option Int)
    (pool : List (MovingBand width)) {donor : MovingBand width} (present : donor ∈ pool) :
    ∃ kept ∈ representatives rule incoming outgoing pool,
      donorKey rule incoming outgoing donor = donorKey rule incoming outgoing kept := by
  let key := donorKey (width := width) rule incoming outgoing
  obtain ⟨kept,found⟩ := donorMap_find key pool donor present
  exact ⟨kept,List.mem_map.mpr ⟨(key donor,kept),Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found,rfl⟩,
    (donorMap_some key pool _ _ found).2.symm⟩

theorem representatives_size (rule : Rule) (incoming outgoing : Option Int)
    (pool : List (MovingBand width)) : (representatives rule incoming outgoing pool).length ≤ pool.length := by
  simpa only [representatives,List.length_map,Std.TreeMap.length_toList] using
    donorMap_size (donorKey rule incoming outgoing) pool

theorem representatives_unique (rule : Rule) (incoming outgoing : Option Int)
    (pool : List (MovingBand width)) :
    ((representatives rule incoming outgoing pool).map (donorKey rule incoming outgoing)).Nodup := by
  let key := donorKey (width := width) rule incoming outgoing
  let table := donorMap key pool
  change ((table.toList.map Prod.snd).map key).Nodup
  rw [List.map_map]
  have law : table.toList.map (key ∘ Prod.snd) = table.toList.map Prod.fst := by
    apply List.map_congr_left
    intro entry found
    exact (donorMap_some key pool entry.1 entry.2
      (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp found)).2
  rw [law]
  apply List.pairwise_map.mpr
  refine Std.TreeMap.distinct_keys_toList.imp ?_
  intro a b apart same
  apply apart
  rw [same]
  exact Std.ReflCmp.compare_self

private def nextCut (stages : List (CandidateStage width)) : Option Int :=
  stages.head?.map CandidateStage.cut

private def OutgoingAt (rule : Rule) (atCut : Option Int) (a b : MovingBand width) : Prop :=
  ∀ row, atCut = some row → SameOutgoing rule row a b

private theorem same_join (rule : Rule) (cut : Int) (lower : MovingBand width) (a b : SeamChain width)
    (sameCut : a.firstCut = b.firstCut)
    (sameHead : checkPair rule cut lower a.first = checkPair rule cut lower b.first) :
    verifyJoin rule (.last lower) cut a = verifyJoin rule (.last lower) cut b := by
  simp only [verifyJoin,joinOrder,lastCut,lastDonor,sameCut,sameHead]

private theorem Choice.replaceFirst {rule : Rule} {a : MovingBand width}
    {stages : List (CandidateStage width)} {chain : SeamChain width} (chosen : Choice rule a stages chain)
    (b : MovingBand width) (edges : OutgoingAt rule (nextCut stages) a b) :
    ∃ changed, Choice rule b stages changed := by
  cases chosen with
  | last => exact ⟨.last b,.last b⟩
  | @cons _ next stage rest suffix present path edge =>
    have outgoing := edges stage.cut rfl suffix.first
    have step : verifyJoin rule (.last b) stage.cut suffix = true := by
      simpa only [verifyJoin,joinOrder,lastCut,lastDonor,outgoing] using edge
    exact ⟨.cons b stage.cut suffix,.cons present path step⟩

/-- A representative covers both incident contexts at once and is a member
    of the original finite pool. Positions and seam coordinates are kept. -/
inductive PoolReduction (rule : Rule) : List (CandidateStage width) → List (CandidateStage width) → Prop
  | nil : PoolReduction rule [] []
  | cons {cut : Int} {pool kept : List (MovingBand width)} {stages reduced : List (CandidateStage width)} :
    (∀ donor ∈ pool, ∃ substitute ∈ kept, SameIncoming rule cut donor substitute ∧
      OutgoingAt rule (nextCut stages) donor substitute) →
    (∀ donor ∈ kept, donor ∈ pool) →
    PoolReduction rule stages reduced →
    PoolReduction rule (⟨cut,pool⟩::stages) (⟨cut,kept⟩::reduced)

private theorem PoolReduction.headCut {rule : Rule} {stages reduced : List (CandidateStage width)}
    (cover : PoolReduction rule stages reduced) : nextCut stages = nextCut reduced := by
  cases cover <;> rfl

theorem PoolReduction.sound {rule : Rule} {stages reduced : List (CandidateStage width)}
    (cover : PoolReduction rule stages reduced) {a : MovingBand width} {chain : SeamChain width}
    (chosen : Choice rule a reduced chain) : Choice rule a stages chain := by
  induction cover generalizing a chain with
  | nil => exact chosen
  | cons _ subset _ prior =>
    cases chosen with
    | cons present path edge => exact .cons (subset _ present) (prior path) edge

theorem PoolReduction.complete {rule : Rule} {stages reduced : List (CandidateStage width)}
    (cover : PoolReduction rule stages reduced) {a : MovingBand width} {chain : SeamChain width}
    (chosen : Choice rule a stages chain) : ∃ replacement, Choice rule a reduced replacement := by
  induction cover generalizing a chain with
  | nil => exact ⟨chain,chosen⟩
  | @cons cut pool kept stages reduced representatives subset tail prior =>
    cases chosen with
    | @cons _ next _ _ suffix present path edge =>
      obtain ⟨substitute,member,incoming,outgoing⟩ := representatives next present
      obtain ⟨_,moved⟩ := path.replaceFirst substitute outgoing
      obtain ⟨replacement,remains⟩ := prior moved
      have atCut : suffix.firstCut = replacement.firstCut :=
        path.firstCut_eq.trans (tail.headCut.trans remains.firstCut_eq.symm)
      have headEdge : checkPair rule cut a suffix.first = checkPair rule cut a replacement.first := by
        rw [path.first_eq,remains.first_eq]
        exact incoming a
      have verified := (same_join rule cut a suffix replacement atCut headEdge).symm.trans edge
      exact ⟨_,.cons member remains verified⟩

def reduceStages (rule : Rule) : List (CandidateStage width) → List (CandidateStage width)
  | [] => []
  | stage::rest =>
    ⟨stage.cut,representatives rule (some stage.cut) (nextCut rest) stage.donors⟩ :: reduceStages rule rest

theorem reduceStages_exact (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (stages : List (CandidateStage width)) : PoolReduction rule stages (reduceStages rule stages) := by
  induction stages with
  | nil => exact .nil
  | cons stage rest prior =>
    obtain ⟨cut,pool⟩ := stage
    apply PoolReduction.cons _ _ prior
    · intro donor present
      obtain ⟨kept,listed,equal⟩ := representatives_cover rule (some cut) (nextCut rest) pool present
      refine ⟨kept,listed,donorKey_incoming rule supported cut (nextCut rest) donor kept equal,?_⟩
      intro row same
      rw [same] at equal
      exact donorKey_outgoing rule supported (some cut) row donor kept equal
    · intro donor present
      exact representatives_subset rule _ _ _ present

def solveReduced (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (donors : List (MovingBand width)) (stages : List (CandidateStage width)) : Option (Checked rule width) :=
  solveCandidates rule supported (representatives rule none (nextCut stages) donors) (reduceStages rule stages)

theorem solveReduced_sound (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (donors : List (MovingBand width)) (stages : List (CandidateStage width)) (value : Checked rule width)
    (found : solveReduced rule supported donors stages = some value) :
    ∃ donor ∈ donors, Choice rule donor stages value.val := by
  obtain ⟨head,kept,path⟩ := solveCandidates_sound rule supported _ _ value found
  exact ⟨head,representatives_subset rule _ _ _ kept,(reduceStages_exact rule supported stages).sound path⟩

theorem solveReduced_exact (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (donors : List (MovingBand width)) (stages : List (CandidateStage width)) :
    (solveReduced rule supported donors stages).isSome = true ↔
      ∃ head ∈ donors, ∃ result, Choice rule head stages result := by
  constructor
  · intro success
    obtain ⟨value,found⟩ := Option.isSome_iff_exists.mp success
    obtain ⟨head,present,path⟩ := solveReduced_sound rule supported donors stages value found
    exact ⟨head,present,value.val,path⟩
  · rintro ⟨head,present,chain,chosen⟩
    obtain ⟨representative,kept,key⟩ := representatives_cover rule none (nextCut stages) donors present
    have outgoing : OutgoingAt rule (nextCut stages) head representative := by
      intro row same
      rw [same] at key
      exact donorKey_outgoing rule supported none row head representative key
    obtain ⟨_,changed⟩ := chosen.replaceFirst representative outgoing
    obtain ⟨replacement,path⟩ := (reduceStages_exact rule supported stages).complete changed
    exact (solveCandidates_exact rule supported _ _).mpr ⟨representative,kept,replacement,path⟩

end SeamChain
end CVLab.CausalColumnSeam.ExteriorCut.MovingBand
