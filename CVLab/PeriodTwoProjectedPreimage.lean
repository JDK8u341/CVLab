import CVLab.PeriodTwoReceiverPreimage
import CVLab.PatchFeedback
import Std.Data.TreeSet.Lemmas

namespace CVLab.PeriodicColumns.ReceiverPreimage

/-- Required starting sites in the two-column quotient. A current
reading uses its one site. A later reading uses its vertical cone. -/
def Reading.initialSites (q : Reading k) (center : Int) : List Point :=
  if q.age.val = 0 then [q.site center]
  else (List.range (2*q.age.val+1)).flatMap fun (i : Nat) =>
    let y := (q.site center).2-(q.age.val : Int)+(i : Int)
    [(0,y),(1,y)]

private theorem Reading.site_in_cone (q : Reading k) (center : Int) (p : Point)
    (inside : within q.age.val (q.site center) p) :
    (((residue 1 p.1).val : Int),p.2) ∈ q.initialSites center := by
  obtain ⟨hl,hr,lo,hi⟩ := inside
  unfold Reading.initialSites
  split
  · rename_i zero
    have horizontal : p.1 = (q.site center).1 := by omega
    have vertical : p.2 = (q.site center).2 := by omega
    simp only [List.mem_singleton,horizontal,vertical,Reading.site,residue_repr]
  · let i := (p.2-(q.site center).2+(q.age.val : Int)).toNat
    have y : (q.site center).2-(q.age.val : Int)+(i : Int) = p.2 := by dsimp [i]; omega
    have inRange : i < 2*q.age.val+1 := by dsimp [i]; omega
    apply List.mem_flatMap.mpr
    refine ⟨i,List.mem_range.mpr inRange,?_⟩
    have lane : (residue 1 p.1).val = 0 ∨ (residue 1 p.1).val = 1 := by
      have bound := (residue 1 p.1).isLt
      omega
    rcases lane with lane|lane <;> simp [lane,y]

private theorem Reading.cone_block (q : Reading k) (center : Int) (p : Point)
    (inside : within q.age.val (q.site center) p) :
    center-1 ≤ p.2/stride k ∧ p.2/stride k ≤ center+1 := by
  have height : stride k = ((k+1 : Nat) : Int) := by simp [stride]
  have row := q.row.isLt
  have age := q.age.isLt
  have lo := inside.2.2.1
  have hi := inside.2.2.2
  change center*stride k+(q.row.val : Int)-(q.age.val : Int) ≤ p.2 at lo
  change p.2 ≤ center*stride k+(q.row.val : Int)+(q.age.val : Int) at hi
  constructor
  · apply Int.le_ediv_of_mul_le (stride_pos k)
    rw [Int.sub_mul,Int.one_mul]
    omega
  · have closer : p.2/stride k < center+2 := by
      apply Int.ediv_lt_of_lt_mul (stride_pos k)
      rw [Int.add_mul]
      omega
    omega

private def initialSites (base : Int) (word : List (List (Reading k))) : List Point :=
  (List.finRange word.length).flatMap fun i =>
    word[i.val].flatMap (fun q => q.initialSites (base+i.val))

private theorem mem_initialSites (base : Int) (word : List (List (Reading k))) (i : Fin word.length)
    {q : Reading k} (requested : q ∈ word[i.val]) {p : Point}
    (near : within q.age.val (q.site (base+i.val)) p) :
    (((residue 1 p.1).val : Int),p.2) ∈ initialSites base word :=
  List.mem_flatMap.mpr ⟨i,mem_finRange i,List.mem_flatMap.mpr ⟨q,requested,q.site_in_cone _ _ near⟩⟩

private def fixedSites (base : Int) (word : List (List (Reading k))) : List (Point × Bool) :=
  (List.finRange word.length).flatMap fun i =>
    word[i.val].filterMap fun q =>
      if q.age.val = 0 then some (q.site (base+i.val),q.value) else none

private def pinnedAt (pins : List (Point × Bool)) (p : Point) : Option Bool :=
  (pins.find? fun entry => entry.1 == p).map Prod.snd

private theorem pinnedAt_sound (base : Int) (word : List (List (Reading k))) (seed : Config)
    (fits : Fits base word seed) (p : Point) {value : Bool} (read : pinnedAt (fixedSites base word) p = some value) :
    seed p = value := by
  unfold pinnedAt at read
  cases found : (fixedSites base word).find? (fun entry => entry.1 == p) with
  | none => simp [found] at read
  | some entry =>
    have atPoint : entry.1 = p :=
      beq_iff_eq.mp (List.find?_some (p := fun entry : Point × Bool => entry.1 == p) found)
    have has := List.mem_of_find?_eq_some found
    obtain ⟨i,_,withinGroup⟩ := List.mem_flatMap.mp has
    obtain ⟨q,requested,available⟩ := List.mem_filterMap.mp withinGroup
    by_cases now : q.age.val = 0
    · rw [if_pos now] at available
      cases available
      change q.site (base+i.val) = p at atPoint
      have pinned : q.value = value := by simpa only [found,Option.map_some',Prod.snd,Option.some.injEq] using read
      have result := fits i q requested
      unfold Reading.Holds at result
      rw [now,evolve,atPoint,pinned] at result
      exact result
    · simp [now] at available

private def supportTable (k : Nat) (base : Int) (word : List (List (Reading k)))
    (pins : List (Point × Bool)) : Array (List Point) :=
  let sites := initialSites base word
  Array.ofFn (n := word.length+2) fun i =>
    let block := base+(i.val : Int)-1
    (Std.TreeSet.ofList (sites.filter fun p => (p.2/stride k == block) && (pinnedAt pins p).isNone)).toList

private def supportAt (base : Int) (table : Array (List Point)) (block : Int) : List Point :=
  let index := block-base+1
  if 0 ≤ index then table[index.toNat]?.getD [] else []

private theorem support_contains (k : Nat) (base : Int) (word : List (List (Reading k))) (i : Fin word.length)
    {q : Reading k} (requested : q ∈ word[i.val]) {p : Point}
    (near : within q.age.val (q.site (base+i.val)) p)
    (unpinned : pinnedAt (fixedSites base word) (((residue 1 p.1).val : Int),p.2) = none) :
    (((residue 1 p.1).val : Int),p.2) ∈
      supportAt base (supportTable k base word (fixedSites base word)) (p.2/stride k) := by
  obtain ⟨lo,hi⟩ := q.cone_block _ _ near
  have size := i.isLt
  let index := (p.2/stride k-base+1).toNat
  have nonneg : 0 ≤ p.2/stride k-base+1 := by omega
  have fits : index < word.length+2 := by dsimp [index]; omega
  have address : base+(index : Int)-1 = p.2/stride k := by dsimp [index]; omega
  rw [supportAt,if_pos nonneg]
  change _ ∈ (supportTable k base word (fixedSites base word))[index]?.getD []
  simp only [supportTable,Array.getElem?_ofFn,dif_pos fits,Option.getD_some,address,Std.TreeSet.mem_toList,
    Std.TreeSet.mem_ofList,List.contains_iff_mem,List.mem_filter,beq_iff_eq,Prod.snd,
    unpinned,Option.isNone_none,beq_self_eq_true,Bool.and_self,and_true]
  exact mem_initialSites base word i requested near

private theorem largest_bound (supports : List (List Point)) (slots : List Point) (member : slots ∈ supports) :
    slots.length ≤ supports.foldr (fun s n => max s.length n) 0 := by
  induction supports with
  | nil => simp at member
  | cons current rest ih =>
    rcases List.mem_cons.mp member with rfl|inside
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih inside) (Nat.le_max_right _ _)

private def maximum (table : Array (List Point)) : Nat := table.toList.foldr (fun s n => max s.length n) 0

private theorem support_length_le (base : Int) (table : Array (List Point)) (block : Int) :
    (supportAt base table block).length ≤ maximum table := by
  unfold supportAt
  dsimp only
  split
  · cases found : table[(block-base+1).toNat]? with
    | none => simp [found]
    | some slots =>
      have has := Array.getElem?_eq_some_iff.mp found
      obtain ⟨bound,atIndex⟩ := has
      have member : slots ∈ table.toList := by
        rw [← atIndex]
        exact List.getElem_mem (by simpa using bound)
      exact largest_bound table.toList slots member
  · exact Nat.zero_le _

def supportSizes (k : Nat) (base : Int) (word : List (List (Reading k))) : List Nat :=
  (supportTable k base word (fixedSites base word)).toList.map List.length

/-- A bit mask is indexed by rank in the local support. Bits in a
larger common alphabet never supply an unlisted site. -/
private def readCode (slots : List Point) (bits : Nat) (p : Point) : Bool :=
  let index := slots.idxOf p
  if index < slots.length then bits.testBit index else false

private theorem readCode_encode (slots : List Point) (seed : Config) (p : Point) (member : p ∈ slots) :
    readCode slots (encodeSites slots seed).val p = seed p := by
  unfold readCode
  rw [if_pos (List.idxOf_lt_length member)]
  exact decodeSites_encode_at slots seed member

private def projectedRows (k : Nat) (base : Int) (pins : List (Point × Bool))
    (table : Array (List Point)) (codes : Int → Nat) : Signal 1 :=
  fun y lane =>
    let block := y/stride k
    match pinnedAt pins (lane.val,y) with
    | some bit => bit
    | none => readCode (supportAt base table block) (codes block) (lane.val,y)

structure ProjectedProgram (k : Nat) where
  base : Int
  pins : List (Point × Bool)
  supports : Array (List Point)
  codes : Array Nat

def ProjectedProgram.codeAt (program : ProjectedProgram k) (block : Int) : Nat :=
  let index := block-program.base+1
  if 0 ≤ index then program.codes[index.toNat]?.getD 0 else 0

def ProjectedProgram.decode (program : ProjectedProgram k) : Config :=
  place (projectedRows k program.base program.pins program.supports program.codeAt)

theorem ProjectedProgram.periodic (program : ProjectedProgram k) : Periodic 1 program.decode :=
  place_periodic _

private def selectCode (center : Int) (below here above : Nat) (block : Int) : Nat :=
  if block < center then below else if block = center then here else above

private def projectedEdge (k : Nat) (base : Int) (pins : List (Point × Bool)) (table : Array (List Point)) {width : Nat} :
    TypedColumnWindowConstraint (2^width) (Int × List (Reading k)) :=
  fun below here above (center,requests) =>
    let rows := projectedRows k base pins table (selectCode center below.val here.val above.val)
    requests.all fun q => readCell rows (q.site center).2 q.age.val q.lane == q.value

private theorem projected_edge_exact (k : Nat) (base : Int) (pins : List (Point × Bool))
    (table : Array (List Point)) {width : Nat}
    (codes : Int → Fin (2^width)) (center : Int) (requests : List (Reading k)) :
    projectedEdge k base pins table (codes (center-1)) (codes center) (codes (center+1)) (center,requests) = true ↔
      ∀ q ∈ requests, q.Holds center (place (projectedRows k base pins table (fun j => (codes j).val))) := by
  have same (q : Reading k) :
      readCell (projectedRows k base pins table (selectCode center (codes (center-1)).val (codes center).val
        (codes (center+1)).val)) (q.site center).2 q.age.val q.lane =
      evolve highLife q.age.val (place (projectedRows k base pins table (fun j => (codes j).val))) (q.site center) := by
    rw [readCell_exact]
    change evolve highLife q.age.val _ (q.site center) = _
    apply evolve_local
    intro ⟨x,y⟩ inside
    obtain ⟨lo,hi⟩ := q.cone_block center (x,y) inside
    change center-1 ≤ y/stride k at lo
    change y/stride k ≤ center+1 at hi
    rcases (show y/stride k = center-1 ∨ y/stride k = center ∨ y/stride k = center+1 by omega) with h|h|h
    · simp [place,projectedRows,h,selectCode,show center-1 < center by omega]
    · simp [place,projectedRows,h,selectCode]
    · simp [place,projectedRows,h,selectCode,show ¬ center+1 < center by omega,show center+1 ≠ center by omega]
  simp only [projectedEdge,List.all_eq_true,beq_iff_eq,same,Reading.Holds]

private def positioned (base : Int) (word : List (List (Reading k))) : List (Int × List (Reading k)) :=
  List.ofFn fun i : Fin word.length => (base+i.val,word[i.val])

@[simp] private theorem positioned_length (base : Int) (word : List (List (Reading k))) :
    (positioned base word).length = word.length := by simp [positioned]

private theorem positioned_at (base : Int) (word : List (List (Reading k))) (i : Fin word.length) :
    (positioned base word)[i.val]'(by simpa only [positioned_length] using i.isLt) = (base+i.val,word[i.val]) := by
  simp [positioned]

private def solve (k : Nat) (base : Int) (word : List (List (Reading k))) : Option (ProjectedProgram k) := do
  let pins := fixedSites base word
  let table := supportTable k base word pins
  let width := maximum table
  let (start,tail) ← windowPackedSolve (projectedEdge k base pins table (width := width))
    (windowPoolFull (2^width)) (positioned base word)
  pure ⟨base,pins,table,((start.1::start.2::tail).map Fin.val).toArray⟩

private theorem program_from_path (k : Nat) (base : Int) (word : List (List (Reading k)))
    (pins : List (Point × Bool)) (table : Array (List Point)) {width : Nat} {start finish : WindowPair (2^width)}
    {tail : List (Fin (2^width))}
    (path : WindowPath (projectedEdge k base pins table) start (positioned base word) tail finish) :
    Fits base word ((⟨base,pins,table,((start.1::start.2::tail).map Fin.val).toArray⟩ : ProjectedProgram k).decode) := by
  intro i
  let data := start.1::start.2::tail
  let program : ProjectedProgram k := ⟨base,pins,table,(data.map Fin.val).toArray⟩
  let codes (j : Int) : Fin (2^width) :=
    if 0 ≤ j-base+1 then data[(j-base+1).toNat]?.getD 0 else 0
  have reads (j : Int) : program.codeAt j = (codes j).val := by
    unfold ProjectedProgram.codeAt codes
    dsimp only [program]
    split
    · rw [List.getElem?_toArray,List.getElem?_map]
      cases data[(j-base+1).toNat]? <;> rfl
    · rfl
  have pick (j : Nat) : codes (base+(j : Int)-1) = data[j]?.getD 0 := by
    have index : base+(j : Int)-1-base+1 = j := by omega
    simp [codes,index]
  have position : i.val < (positioned base word).length := by simpa only [positioned_length] using i.isLt
  have checked := path.edge_at 0 (0,[]) position
  dsimp only at checked
  rw [List.getElem?_eq_getElem position,Option.getD_some,positioned_at base word i] at checked
  have ready : projectedEdge k base pins table (codes (base+i.val-1)) (codes (base+i.val))
      (codes (base+i.val+1)) (base+i.val,word[i.val]) = true := by
    have current : codes (base+i.val) = data[i.val+1]?.getD 0 := by
      rw [← pick (i.val+1),show base+((i.val+1 : Nat) : Int)-1 = base+i.val by omega]
    have next : codes (base+i.val+1) = data[i.val+2]?.getD 0 := by
      rw [← pick (i.val+2),show base+((i.val+2 : Nat) : Int)-1 = base+i.val+1 by omega]
    rw [pick i.val,current,next]
    exact checked
  have same : program.decode = place (projectedRows k base pins table (fun j => (codes j).val)) :=
    congrArg (fun data => place (projectedRows k base pins table data)) (funext reads)
  change ∀ q ∈ word[i.val], q.Holds (base+i.val) program.decode
  rw [same]
  exact (projected_edge_exact k base pins table codes (base+i.val) word[i.val]).mp ready

private theorem complete_pool (k : Nat) (base : Int) (word : List (List (Reading k)))
    (seed : Config) (periodic : Periodic 1 seed) (fits : Fits base word seed) :
    let pins := fixedSites base word
    let table := supportTable k base word pins
    let width := maximum table
    ∃ finish : WindowPair (2^width),
      finish ∈ windowRun (projectedEdge k base pins table) (windowPairs (2^width)) (positioned base word) := by
  let pins := fixedSites base word
  let table := supportTable k base word pins
  let width := maximum table
  let codes (block : Int) : Fin (2^width) :=
    ⟨(encodeSites (supportAt base table block) seed).val,
      Nat.lt_of_lt_of_le (encodeSites _ _).isLt (Nat.pow_le_pow_right (by decide) (support_length_le base table block))⟩
  have fitsProjected : Fits base word (place (projectedRows k base pins table (fun j => (codes j).val))) := by
    intro i q requested
    unfold Reading.Holds
    have same : agreeWithin q.age.val (q.site (base+i.val))
        (place (projectedRows k base pins table (fun j => (codes j).val))) seed := by
      intro ⟨x,y⟩ inside
      let p : Point := ((residue 1 x).val,y)
      change (match pinnedAt pins p with
        | some bit => bit
        | none => readCode (supportAt base table (y/stride k)) (encodeSites _ seed).val p) = seed (x,y)
      have quotient : seed p = seed (x,y) := congrFun (place_sample seed periodic) (x,y)
      cases fixed : pinnedAt pins p with
      | none =>
        have covered := support_contains k base word i requested inside fixed
        rw [readCode_encode _ _ _ covered]
        exact quotient
      | some bit =>
        exact (pinnedAt_sound base word seed fits p fixed).symm.trans quotient
    rw [evolve_local highLife q.age.val same]
    exact fits i q requested
  have law (i : Fin (positioned base word).length) :
      projectedEdge k base pins table (codes (base+i.val-1)) (codes (base+i.val)) (codes (base+i.val+1))
        (positioned base word)[i.val] = true := by
    let j : Fin word.length := ⟨i.val,by simpa only [positioned_length] using i.isLt⟩
    rw [positioned_at base word j,projected_edge_exact]
    exact fitsProjected j
  obtain ⟨tail,finish,path⟩ := windowPath_of_columns (projectedEdge k base pins table) codes base (positioned base word) law
  exact ⟨finish,path.end_mem _ (windowPairs_complete _)⟩

/-- Accept exactly the compatible receiver requests, with the search
alphabet determined by their used initial sites instead of block height. -/
def compileProjected (k : Nat) (base : Int) (word : List (List (Reading k))) : Option (ProjectedProgram k) :=
  solve k base word

theorem compileProjected_sound (k : Nat) (base : Int) (word : List (List (Reading k)))
    (program : ProjectedProgram k) (found : compileProjected k base word = some program) :
    Fits base word program.decode := by
  let pins := fixedSites base word
  let table := supportTable k base word pins
  let width := maximum table
  let edge := @projectedEdge k base pins table width
  have correct := windowPackedSolve_correct edge (windowPoolFull (2^width)) (positioned base word)
  change (do
    let (start,tail) ← windowPackedSolve edge (windowPoolFull (2^width)) (positioned base word)
    pure ⟨base,pins,table,((start.1::start.2::tail).map Fin.val).toArray⟩) = some program at found
  cases result : windowPackedSolve edge (windowPoolFull (2^width)) (positioned base word) with
  | none => simp [result] at found
  | some pathData =>
    obtain ⟨start,tail⟩ := pathData
    rw [result] at correct
    obtain ⟨_,finish,path⟩ := correct
    have equal : (⟨base,pins,table,((start.1::start.2::tail).map Fin.val).toArray⟩ : ProjectedProgram k) = program :=
      by simpa [result,bind,pure] using found
    rw [← equal]
    exact program_from_path k base word pins table path

theorem compileProjected_exact (k : Nat) (base : Int) (word : List (List (Reading k))) :
    (compileProjected k base word).isSome = true ↔ ∃ seed, Periodic 1 seed ∧ Fits base word seed := by
  constructor
  · intro admitted
    cases found : compileProjected k base word with
    | none => simp [found] at admitted
    | some program => exact ⟨_,program.periodic,compileProjected_sound _ _ _ _ found⟩
  · rintro ⟨seed,periodic,fits⟩
    let pins := fixedSites base word
    let table := supportTable k base word pins
    let width := maximum table
    let edge := @projectedEdge k base pins table width
    have available := complete_pool k base word seed periodic fits
    change ∃ finish, finish ∈ windowRun edge (windowPairs (2^width)) (positioned base word) at available
    obtain ⟨finish,present⟩ := available
    have correct := windowPackedSolve_correct edge (windowPoolFull (2^width)) (positioned base word)
    cases found : windowPackedSolve edge (windowPoolFull (2^width)) (positioned base word) with
    | none =>
      rw [found] at correct
      exact False.elim (correct finish ((windowPackedRun_full _ _ _).mp present))
    | some result =>
      change (do
        let (start,tail) ← windowPackedSolve edge (windowPoolFull (2^width)) (positioned base word)
        pure (⟨base,pins,table,((start.1::start.2::tail).map Fin.val).toArray⟩ : ProjectedProgram k)).isSome = true
      rw [found]
      rfl

theorem compileProjected_same_admission (k : Nat) (base : Int) (word : List (List (Reading k))) :
    (compileProjected k base word).isSome = (compile k base word).isSome :=
  Bool.eq_iff_iff.mpr ((compileProjected_exact k base word).trans (compile_exact k base word).symm)

end CVLab.PeriodicColumns.ReceiverPreimage
