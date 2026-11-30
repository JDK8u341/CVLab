import CVLab.StencilCompletion

namespace CVLab.StencilCompletion

def clearsCenter (high : Bool) (code : Mask) : Bool :=
  !high && neighborBits code == 3

def requiredBit (high : Bool) (code : Mask) (i : Fin 9) : Option Bool :=
  if code = 511 then none
  else if i.val = 8 && clearsCenter high code then none
  else some (code.val.testBit i.val)

set_option maxRecDepth 16000 in
private theorem requiredBit_sound (high : Bool) (raw : Mask) (i : Fin 9) :
    requiredBit high (representative high raw) i = none ∨
      requiredBit high (representative high raw) i = some (raw.val.testBit i.val) :=
  (by decide +kernel : ∀ (high : Bool) (raw : Mask) (i : Fin 9),
    requiredBit high (representative high raw) i = none ∨
      requiredBit high (representative high raw) i = some (raw.val.testBit i.val)) high raw i

set_option maxRecDepth 16000 in
private theorem clearsCenter_sound (high : Bool) (raw : Mask) :
    clearsCenter high (representative high raw) = true → high = false ∧ neighborBits raw = 3 :=
  (by decide +kernel : ∀ (high : Bool) (raw : Mask),
    clearsCenter high (representative high raw) = true → high = false ∧ neighborBits raw = 3) high raw

private theorem explicit_code {high : Bool} {raw target : Mask}
    (explicit : representative high raw ≠ 511)
    (agrees : ∀ (i : Fin 9) b, requiredBit high (representative high raw) i = some b →
      target.val.testBit i.val = b) :
    representative high target = representative high raw := by
  have bits (i : Fin 9) (kept : ¬ (i.val = 8 ∧ clearsCenter high (representative high raw) = true)) :
      target.val.testBit i.val = raw.val.testBit i.val := by
    have fixed : requiredBit high (representative high raw) i =
        some ((representative high raw).val.testBit i.val) := by
      simp only [requiredBit,if_neg explicit,Bool.and_eq_true_iff,decide_eq_true_eq,if_neg kept]
    rcases requiredBit_sound high raw i with erased | present
    · rw [fixed] at erased
      cases erased
    · exact agrees i _ present
  have count : neighborBits target = neighborBits raw := by
    apply List.countP_congr
    intro i member
    have small : i < 8 := List.mem_range.mp member
    exact Iff.of_eq (congrArg (fun b : Bool => b = true)
      (bits ⟨i,by omega⟩ (fun bad => (Nat.ne_of_lt small) bad.1)))
  cases clear : clearsCenter high (representative high raw) with
  | false =>
    have same : target = raw := by
      apply Fin.ext
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases inside : i < 9
      · exact bits ⟨i,inside⟩ (by simp [clear])
      · rw [mask_bit_outside _ (by omega : 9 ≤ i),mask_bit_outside _ (by omega : 9 ≤ i)]
    rw [same]
  | true =>
    obtain ⟨lifeOnly,three⟩ := clearsCenter_sound high raw clear
    rw [three] at count
    have same : target.val % 256 = raw.val % 256 := by
      apply Nat.eq_of_testBit_eq
      intro i
      change (target.val % 2^8).testBit i = (raw.val % 2^8).testBit i
      by_cases inside : i < 8
      · simpa only [Nat.testBit_mod_two_pow,inside,decide_true,Bool.true_and] using
          bits ⟨i,by omega⟩ (fun bad => (Nat.ne_of_lt inside) bad.1)
      · simp only [Nat.testBit_mod_two_pow,inside,decide_false,Bool.false_and]
    apply Fin.ext
    simp [representative,lifeOnly,count,three,same]

def saturated (high : Bool) (raw : Mask) : Bool :=
  if high then decide ((if raw.val.testBit 8 then 3 else 6) < neighborBits raw)
  else decide (3 < neighborBits raw)

set_option maxRecDepth 16000 in
private theorem saturated_exact (high : Bool) (raw : Mask) :
    saturated high raw = true ↔ representative high raw = 511 :=
  (by decide +kernel : ∀ (high : Bool) (raw : Mask),
    saturated high raw = true ↔ representative high raw = 511) high raw

private theorem saturated_mono (high : Bool) (raw target : Mask)
    (le : ∀ i : Fin 9, raw.val.testBit i.val = true → target.val.testBit i.val = true)
    (good : saturated high raw = true) : saturated high target = true := by
  have counts : neighborBits raw ≤ neighborBits target := List.countP_mono_left fun i member =>
    le ⟨i,by have := List.mem_range.mp member; omega⟩
  cases high
  · simp only [saturated,decide_eq_true_eq,Bool.false_eq_true,if_false] at good ⊢
    omega
  · simp only [saturated,decide_eq_true_eq,if_true] at good ⊢
    have center := le ⟨8,by decide⟩
    change raw.val.testBit 8 = true → target.val.testBit 8 = true at center
    cases rb : raw.val.testBit 8 <;> cases tb : target.val.testBit 8 <;> simp_all <;> omega

/-- A list of one-step stencil labels at arbitrary positions in the plane. -/
abbrev Request := Point × Mask

def Fits (high : Bool) (requests : List Request) (state : Config) : Prop :=
  ∀ entry ∈ requests, representative high (readMask entry.1 state) = entry.2

private def zerosAt (high : Bool) (entry : Request) : List Point :=
  ((List.finRange 9).filter fun i => requiredBit high entry.2 i == some false).map
    (fun i => add entry.1 offsets[i])

def requiredZeros (high : Bool) (requests : List Request) : Std.TreeSet Point :=
  Std.TreeSet.ofList (requests.flatMap (zerosAt high))

def largestState (high : Bool) (requests : List Request) : Config :=
  fun site => !(requiredZeros high requests).contains site

theorem requiredZeros_exact (high : Bool) (requests : List Request) (site : Point) :
    site ∈ requiredZeros high requests ↔
      ∃ entry ∈ requests, ∃ i : Fin 9, requiredBit high entry.2 i = some false ∧ add entry.1 offsets[i] = site := by
  simp only [requiredZeros,Std.TreeSet.mem_ofList,List.contains_iff_mem,List.mem_flatMap,zerosAt,List.mem_map,
    List.mem_filter,mem_finRange,true_and,beq_iff_eq]

theorem requiredZeros_size (high : Bool) (requests : List Request) :
    (requiredZeros high requests).size ≤ 9 * requests.length := by
  apply Nat.le_trans Std.TreeSet.size_ofList_le
  induction requests with
  | nil => simp
  | cons entry tail ih =>
    have bound : (zerosAt high entry).length ≤ 9 := by
      unfold zerosAt
      simpa only [List.length_map,List.length_finRange] using
        (List.length_filter_le (fun i => requiredBit high entry.2 i == some false) (List.finRange 9))
    simp only [List.flatMap_cons,List.length_append,List.length_cons]
    omega

theorem largestState_fits {high : Bool} {requests : List Request} {state : Config}
    (valid : Fits high requests state) : Fits high requests (largestState high requests) := by
  have upper (site : Point) (live : state site = true) : largestState high requests site = true := by
    change (!(requiredZeros high requests).contains site) = true
    rw [Bool.not_eq_true',Bool.eq_false_iff]
    intro present
    obtain ⟨entry,listed,i,forced,atSite⟩ := (requiredZeros_exact high requests site).mp present
    rw [← valid entry listed] at forced
    rcases requiredBit_sound high (readMask entry.1 state) i with blank | expected
    · rw [blank] at forced
      cases forced
    · rw [expected,Option.some.injEq,readMask_bit,atSite] at forced
      rw [live] at forced
      contradiction
  intro entry listed
  have original := valid entry listed
  by_cases saturatedCode : entry.2 = 511
  · rw [saturatedCode]
    apply (saturated_exact high _).mp
    apply saturated_mono high (readMask entry.1 state)
    · intro i p
      rw [readMask_bit] at p ⊢
      exact upper _ p
    · exact (saturated_exact high _).mpr (original.trans saturatedCode)
  · rw [← original]
    apply explicit_code (fun full => saturatedCode (original.symm.trans full))
    intro i b forced
    rw [readMask_bit]
    cases b
    · unfold largestState
      have dead := (requiredZeros_exact high requests _).mpr ⟨entry,listed,i,original ▸ forced,rfl⟩
      rw [show (requiredZeros high requests).contains (add entry.1 offsets[i]) = true from dead]
      rfl
    · apply upper
      rcases requiredBit_sound high (readMask entry.1 state) i with blank | expected
      · rw [blank] at forced
        cases forced
      · rw [expected,Option.some.injEq,readMask_bit] at forced
        exact forced

def checkLayout (high : Bool) (requests : List Request) : Bool :=
  let state := largestState high requests
  requests.all fun entry => representative high (readMask entry.1 state) == entry.2

/-- Completeness on arbitrary coordinates uses only forced zeros and a
    monotone check for the saturated label. No layout width bound is needed. -/
theorem checkLayout_iff (high : Bool) (requests : List Request) :
    checkLayout high requests = true ↔ ∃ state, Fits high requests state := by
  simp only [checkLayout,List.all_eq_true,beq_iff_eq]
  exact ⟨fun checked => ⟨largestState high requests,checked⟩,fun ⟨_,witness⟩ => largestState_fits witness⟩

theorem readMask_congr (center : Point) (first second : Config)
    (same : ∀ i : Fin 9, first (add center offsets[i]) = second (add center offsets[i])) :
    readMask center first = readMask center second := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases inside : j < 9
  · rw [readMask_bit _ _ ⟨j,inside⟩,readMask_bit _ _ ⟨j,inside⟩]
    exact same ⟨j,inside⟩
  · rw [mask_bit_outside _ (by omega : 9 ≤ j),mask_bit_outside _ (by omega : 9 ≤ j)]

private def readSites (requests : List Request) : List Point :=
  requests.flatMap fun entry => (List.finRange 9).map fun i => add entry.1 offsets[i]

theorem checkLayout_finite (high : Bool) (requests : List Request) :
    checkLayout high requests = true ↔
      ∃ cells : List Point, cells.length ≤ 9 * requests.length ∧ Fits high requests (finitePattern cells) := by
  constructor
  · intro checked
    have raw := List.all_eq_true.mp checked
    let sites := readSites requests
    let cells := sites.filter (largestState high requests)
    have size : sites.length = 9 * requests.length := by
      simp [sites,readSites,List.length_flatMap,List.map_const',Nat.mul_comm]
    refine ⟨cells,size ▸ List.length_filter_le ..,?_⟩
    intro entry listed
    have exactMask : readMask entry.1 (finitePattern cells) = readMask entry.1 (largestState high requests) := by
      apply readMask_congr
      intro i
      apply Bool.eq_iff_iff.mpr
      have known : add entry.1 offsets[i] ∈ sites :=
        List.mem_flatMap.mpr ⟨entry,listed,List.mem_map.mpr ⟨i,mem_finRange _,rfl⟩⟩
      simp only [finitePattern,cells,List.contains_iff_mem,List.mem_filter,known,true_and]
    rw [exactMask]
    exact beq_iff_eq.mp (raw entry listed)
  · rintro ⟨cells,_,legal⟩
    exact (checkLayout_iff high requests).mpr ⟨finitePattern cells,legal⟩

private theorem pickZeroSources (high : Bool) (requests : List Request) (sites : List Point)
    (dead : ∀ site ∈ sites, site ∈ requiredZeros high requests) :
    ∃ owners : List Request, owners.length ≤ sites.length ∧
      (∀ r ∈ owners, r ∈ requests) ∧ ∀ site ∈ sites, site ∈ requiredZeros high owners := by
  classical
  let source (site : {site // site ∈ sites}) :=
    (requiredZeros_exact high requests site.val).mp (dead site.val site.property)
  let owner (site : {site // site ∈ sites}) : Request := Classical.choose (source site)
  let owners := sites.attach.map owner
  refine ⟨owners,by simp [owners],?_,?_⟩
  · intro r known
    obtain ⟨site,_,rfl⟩ := List.mem_map.mp known
    exact (Classical.choose_spec (source site)).1
  · intro site known
    let s : {site // site ∈ sites} := ⟨site,known⟩
    obtain ⟨_,j,forced,whereAt⟩ := Classical.choose_spec (source s)
    exact (requiredZeros_exact high owners site).mpr
      ⟨owner s,List.mem_map.mpr ⟨s,List.mem_attach _ _,rfl⟩,j,forced,whereAt⟩

theorem Fits.forced_at {high : Bool} {requests : List Request} {state : Config}
    (legal : Fits high requests state) (entry : Request) (listed : entry ∈ requests)
    (i : Fin 9) (b : Bool) (forced : requiredBit high entry.2 i = some b) :
    state (add entry.1 offsets[i]) = b := by
  rw [← legal entry listed] at forced
  rcases requiredBit_sound high (readMask entry.1 state) i with blank | expected
  · rw [blank] at forced
    cases forced
  · rw [expected,Option.some.injEq,readMask_bit] at forced
    exact forced

private theorem respectsZeros {high : Bool} {requests : List Request} {state : Config}
    (legal : Fits high requests state) {site : Point} (dead : site ∈ requiredZeros high requests) :
    state site = false := by
  obtain ⟨entry,listed,i,value,rfl⟩ := (requiredZeros_exact high requests site).mp dead
  exact legal.forced_at entry listed i false value

private theorem zeros_subset (high : Bool) {fromRequests toRequests : List Request}
    (included : ∀ r ∈ fromRequests, r ∈ toRequests) {site : Point} :
    site ∈ requiredZeros high fromRequests → site ∈ requiredZeros high toRequests := by
  rintro known
  obtain ⟨entry,listed,i,value,whereAt⟩ := (requiredZeros_exact high fromRequests site).mp known
  exact (requiredZeros_exact high toRequests site).mpr ⟨entry,included entry listed,i,value,whereAt⟩

private def blockingBits (raw : Mask) : List (Fin 9) :=
  let zeros := ((List.finRange 8).filter fun i => !raw.val.testBit i.val).map Fin.castSucc
  if 5 ≤ zeros.length then zeros.take 5 else 8 :: zeros.take 2

private def allBut (disabled : List (Fin 9)) : Mask :=
  maskOfBits fun i => !disabled.contains i

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
private theorem blockingBits_correct (high : Bool) (raw : Mask) (bad : saturated high raw = false) :
    (blockingBits raw).length ≤ 5 ∧
      (blockingBits raw).all (fun i => !raw.val.testBit i.val) = true ∧
      saturated high (allBut (blockingBits raw)) = false :=
  (by decide +kernel : ∀ (high : Bool) (raw : Mask), saturated high raw = false →
    (blockingBits raw).length ≤ 5 ∧
      (blockingBits raw).all (fun i => !raw.val.testBit i.val) = true ∧
      saturated high (allBut (blockingBits raw)) = false) high raw bad

private theorem blocked {high : Bool} {target : Mask} (indices : List (Fin 9))
    (dead : ∀ i ∈ indices, target.val.testBit i.val = false)
    (failure : saturated high (allBut indices) = false) : saturated high target = false := by
  apply Bool.eq_false_iff.mpr
  intro live
  have larger := saturated_mono high target (allBut indices) (fun i set => by
    rw [allBut,maskOfBits_get,Bool.not_eq_true',Bool.eq_false_iff]
    intro removed
    exact Bool.noConfusion ((dead i (List.contains_iff_mem.mp removed)).symm.trans set)) live
  rw [failure] at larger
  cases larger

/-- Arbitrarily large layouts reduce to sublayouts of at most six
    requests. An unsatisfied saturated stencil can use five zero
    witnesses, while an explicit stencil only needs one opposing bit. -/
theorem layout_six_iff (high : Bool) (requests : List Request) :
    checkLayout high requests = true ↔ ∀ localRequests : List Request, localRequests.length ≤ 6 →
      (∀ r ∈ localRequests, r ∈ requests) → checkLayout high localRequests = true := by
    constructor
    · intro whole localRequests _ included
      obtain ⟨state,legal⟩ := (checkLayout_iff ..).mp whole
      exact (checkLayout_iff ..).mpr ⟨state,fun entry mem => legal entry (included entry mem)⟩
    · intro small
      have fromSmall (entry : Request) (listed : entry ∈ requests) (sites : List Point)
          (short : sites.length ≤ 5) (dead : ∀ site ∈ sites, site ∈ requiredZeros high requests) :
          ∃ state : Config, representative high (readMask entry.1 state) = entry.2 ∧
            ∀ site ∈ sites, state site = false := by
        obtain ⟨owners,count,owned,cover⟩ := pickZeroSources high requests sites dead
        have legal := small (entry :: owners) (by
          simpa only [List.length_cons] using (Nat.succ_le_succ (Nat.le_trans count short))) (fun r member => by
            rcases List.mem_cons.mp member with rfl | ownedBy
            · exact listed
            · exact owned r ownedBy)
        obtain ⟨state,checked⟩ := (checkLayout_iff ..).mp legal
        exact ⟨state,checked entry List.mem_cons_self,fun site mem =>
          respectsZeros checked (zeros_subset high (fun r there => List.mem_cons_of_mem entry there) (cover site mem))⟩
      apply List.all_eq_true.mpr
      intro entry listed
      apply beq_iff_eq.mpr
      let raw := readMask entry.1 (largestState high requests)
      change representative high raw = entry.2
      by_cases full : entry.2 = 511
      · rw [full,← saturated_exact]
        apply Classical.byContradiction
        intro wrong
        obtain ⟨count,allDead,checked⟩ := blockingBits_correct high raw (Bool.eq_false_iff.mpr wrong)
        let sites := (blockingBits raw).map (fun i => add entry.1 offsets[i])
        have dead (site : Point) (mem : site ∈ sites) : site ∈ requiredZeros high requests := by
          obtain ⟨i,probes,rfl⟩ := List.mem_map.mp mem
          have zero := List.all_eq_true.mp allDead i probes
          rw [Bool.not_eq_true',readMask_bit] at zero
          change (!(requiredZeros high requests).contains (add entry.1 offsets[i])) = false at zero
          cases mark : (requiredZeros high requests).contains (add entry.1 offsets[i]) with
          | false => rw [mark] at zero; cases zero
          | true => exact mark
        obtain ⟨state,legal,readDead⟩ := fromSmall entry listed sites (by simpa only [sites,List.length_map] using count) dead
        have saturatedState := (saturated_exact high _).mpr (legal.trans full)
        have blockedState := blocked (target := readMask entry.1 state) (blockingBits raw)
          (fun i mem => (readMask_bit ..).trans (readDead _ (List.mem_map.mpr ⟨i,mem,rfl⟩))) checked
        rw [blockedState] at saturatedState
        cases saturatedState
      · obtain ⟨state,legal,_⟩ := fromSmall entry listed [] (by decide) (by simp)
        have canonical := representative_idempotent high (readMask entry.1 state)
        rw [legal] at canonical
        suffices same : representative high raw = representative high entry.2 from same.trans canonical
        apply explicit_code (fun bad => full (canonical.symm.trans bad))
        intro i b forced
        rw [canonical] at forced
        change (readMask entry.1 (largestState high requests)).val.testBit i.val = b
        rw [readMask_bit]
        let site := add entry.1 offsets[i]
        cases b
        · have dead := (requiredZeros_exact high requests site).mpr ⟨entry,listed,i,forced,rfl⟩
          change (!(requiredZeros high requests).contains site) = false
          change (requiredZeros high requests).contains site = true at dead
          rw [dead]
          rfl
        · change (!(requiredZeros high requests).contains site) = true
          rw [Bool.not_eq_true',Bool.eq_false_iff]
          intro dead
          obtain ⟨localState,locally,off⟩ := fromSmall entry listed [site] (by simp)
            (fun p mem => (List.mem_singleton.mp mem).symm ▸ dead)
          have on := Fits.forced_at (requests := [entry]) (fun r mem => by
            rw [List.mem_singleton.mp mem]
            exact locally) entry (by simp) i true forced
          have different := (off site (by simp)).symm.trans on
          cases different

/-- Once all pairs can be realized, the maximal candidate satisfies every
    explicit label. Each saturated request can then be tested separately. -/
theorem checkLayout_from_pairs {high : Bool} {requests : List Request}
    (pairs : ∀ a ∈ requests, ∀ b ∈ requests, checkLayout high [a,b] = true)
    (full : ∀ entry ∈ requests, entry.2 = 511 →
      representative high (readMask entry.1 (largestState high requests)) = 511) :
    checkLayout high requests = true := by
  apply List.all_eq_true.mpr
  intro entry listed
  apply beq_iff_eq.mpr
  by_cases saturated : entry.2 = 511
  · exact (full entry listed saturated).trans saturated.symm
  · obtain ⟨state,valid⟩ := (checkLayout_iff ..).mp (pairs entry listed entry listed)
    have canonical := representative_idempotent high (readMask entry.1 state)
    rw [valid entry (by simp)] at canonical
    suffices same : representative high (readMask entry.1 (largestState high requests)) =
        representative high entry.2 from same.trans canonical
    apply explicit_code (fun bad => saturated (canonical.symm.trans bad))
    intro i bit fixed
    rw [canonical] at fixed
    rw [readMask_bit]
    let site := add entry.1 offsets[i]
    change (!(requiredZeros high requests).contains site) = bit
    cases bit
    · have dead : (requiredZeros high requests).contains site = true :=
        (requiredZeros_exact high requests site).mpr ⟨entry,listed,i,fixed,rfl⟩
      rw [dead]
      rfl
    · rw [Bool.not_eq_true',Bool.eq_false_iff]
      intro dead
      obtain ⟨other,there,j,dark,atSite⟩ := (requiredZeros_exact high requests site).mp dead
      obtain ⟨witness,both⟩ := (checkLayout_iff ..).mp (pairs entry listed other there)
      have written := both.forced_at other (by simp) j false dark
      have read := both.forced_at entry (by simp) i true fixed
      rw [atSite] at written
      exact Bool.noConfusion (written.symm.trans read)

end CVLab.StencilCompletion
