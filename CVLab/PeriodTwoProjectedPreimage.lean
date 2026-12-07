import CVLab.PeriodTwoReceiverPreimage
import CVLab.PatchFeedback
import CVLab.RectangularPackedWindow
import Std.Data.TreeSet.Lemmas

namespace CVLab.PeriodicColumns.ReceiverPreimage

/-- Two quotient representatives per row, starting at an absolute address. -/
def twoColumnRows (low : Int) (height : Nat) : List Point :=
  (List.range height).flatMap fun (i : Nat) => [(0,low+i),(1,low+i)]

theorem twoColumnRows_length (low : Int) (height : Nat) :
    (twoColumnRows low height).length = 2*height := by
  simp [twoColumnRows,List.map_const',Nat.mul_comm]

theorem mem_twoColumnRows (low : Int) (height : Nat) (p : Point) :
    p ∈ twoColumnRows low height ↔ (p.1 = 0 ∨ p.1 = 1) ∧ low ≤ p.2 ∧ p.2 < low+(height : Int) := by
  rcases p with ⟨x,y⟩
  simp only [twoColumnRows,List.mem_flatMap,List.mem_range,List.mem_cons,List.not_mem_nil,
    or_false,Prod.mk.injEq,Prod.fst,Prod.snd]
  constructor
  · rintro ⟨i,hi,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ <;> omega
  · rintro ⟨rfl | rfl,lo,hi⟩
    · exact ⟨(y-low).toNat,by omega,.inl ⟨rfl,by omega⟩⟩
    · exact ⟨(y-low).toNat,by omega,.inr ⟨rfl,by omega⟩⟩

theorem twoColumnRows_nodup (low : Int) (height : Nat) : (twoColumnRows low height).Nodup := by
  change (twoColumnRows low height).Pairwise (· ≠ ·)
  rw [twoColumnRows,List.pairwise_flatMap]
  constructor
  · simp
  · apply List.nodup_range.imp
    intro i j separate p inI q inJ same
    have rowOf (p : Point) (row : Int) (listed : p ∈ [(0,row),(1,row)]) : p.2 = row := by
      rcases List.mem_cons.mp listed with rfl | second
      · rfl
      · rw [List.mem_singleton.mp second]
    have inIRow := rowOf p (low+i) inI
    have inJRow := rowOf q (low+j) inJ
    have equalRow := congrArg Prod.snd same
    omega

/-- Required starting sites in the two-column quotient. A current
reading uses its one site. A later reading uses its vertical cone. -/
def Reading.initialSites (q : Reading k) (center : Int) : List Point :=
  if q.age.val = 0 then [q.site center]
  else twoColumnRows ((q.site center).2-(q.age.val : Int)) (2*q.age.val+1)

theorem Reading.initialSites_bounds (q : Reading k) (center : Int) (p : Point)
    (listed : p ∈ q.initialSites center) :
    (p.1 = 0 ∨ p.1 = 1) ∧ (q.site center).2-(q.age.val : Int) ≤ p.2 ∧
      p.2 ≤ (q.site center).2+(q.age.val : Int) := by
  unfold Reading.initialSites at listed
  split at listed
  · rename_i zero
    rw [List.mem_singleton.mp listed,zero]
    have lane := q.lane.isLt
    change ((q.lane.val : Int) = 0 ∨ (q.lane.val : Int) = 1) ∧ _
    omega
  · have ⟨lane,lo,hi⟩ := (mem_twoColumnRows _ _ _).mp listed
    exact ⟨lane,lo,by omega⟩

theorem Reading.initialSites_nodup (q : Reading k) (center : Int) : (q.initialSites center).Nodup := by
  unfold Reading.initialSites
  split
  · simp
  · exact twoColumnRows_nodup _ _

theorem Reading.site_in_cone (q : Reading k) (center : Int) (p : Point)
    (inside : within q.age.val (q.site center) p) :
    (((residue 1 p.1).val : Int),p.2) ∈ q.initialSites center := by
  obtain ⟨hl,hr,lo,hi⟩ := inside
  unfold Reading.initialSites
  split
  · rename_i zero
    have horizontal : p.1 = (q.site center).1 := by omega
    have vertical : p.2 = (q.site center).2 := by omega
    simp only [List.mem_singleton,horizontal,vertical,Reading.site,residue_repr]
  · apply (mem_twoColumnRows _ _ _).mpr
    have lane : (residue 1 p.1).val = 0 ∨ (residue 1 p.1).val = 1 := by
      have bound := (residue 1 p.1).isLt
      omega
    refine ⟨?_,lo,by omega⟩
    rcases lane with lane | lane <;> simp [lane]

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

/-- Keep the pinned age-zero conditions, including conflicting requests. -/
def fixedSites (base : Int) (word : List (List (Reading k))) : List (Point × Bool) :=
  (List.finRange word.length).flatMap fun i =>
    word[i.val].filterMap fun q =>
      if q.age.val = 0 then some (q.site (base+i.val),q.value) else none

def pinnedAt (pins : List (Point × Bool)) (p : Point) : Option Bool :=
  (pins.find? fun entry => entry.1 == p).map Prod.snd

theorem pinnedAt_sound (base : Int) (word : List (List (Reading k))) (seed : Config)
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

def supportSizes (k : Nat) (base : Int) (word : List (List (Reading k))) : List Nat :=
  (supportTable k base word (fixedSites base word)).toList.map List.length

/-- A bit mask is indexed by rank in the local support. Unlisted
sites are blank. -/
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

private def projectedEdge (k : Nat) (base : Int) (pins : List (Point × Bool)) (table : Array (List Point)) :
    RectangularPackedWindow.Edge (Int × List (Reading k)) :=
  fun below here above (center,requests) =>
    let rows := projectedRows k base pins table (selectCode center below here above)
    requests.all fun q => readCell rows (q.site center).2 q.age.val q.lane == q.value

private theorem projected_edge_exact (k : Nat) (base : Int) (pins : List (Point × Bool))
    (table : Array (List Point)) (codes : Int → Nat) (center : Int) (requests : List (Reading k)) :
    projectedEdge k base pins table (codes (center-1)) (codes center) (codes (center+1)) (center,requests) = true ↔
      ∀ q ∈ requests, q.Holds center (place (projectedRows k base pins table codes)) := by
  have same (q : Reading k) :
      readCell (projectedRows k base pins table (selectCode center (codes (center-1)) (codes center)
        (codes (center+1)))) (q.site center).2 q.age.val q.lane =
      evolve highLife q.age.val (place (projectedRows k base pins table codes)) (q.site center) := by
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

private def alphabet (base : Int) (table : Array (List Point)) (block : Int) : Nat :=
  2^(supportAt base table block).length

private def layers (base : Int) (table : Array (List Point)) (word : List (List (Reading k))) :
    List (Nat × (Int × List (Reading k))) :=
  List.ofFn fun i : Fin word.length =>
    let center := base+i.val
    (alphabet base table (center+1),(center,word[i.val]))

@[simp] private theorem layers_length (base : Int) (table : Array (List Point)) (word : List (List (Reading k))) :
    (layers base table word).length = word.length := by simp [layers]

private theorem layers_at (base : Int) (table : Array (List Point)) (word : List (List (Reading k)))
    (i : Fin word.length) :
    (layers base table word)[i.val]'(by simpa only [layers_length] using i.isLt) =
      (alphabet base table (base+i.val+1),(base+i.val,word[i.val])) := by
  simp [layers]

/-- The logical bit capacity of each reachable-pair pool, from the
first two blocks through the final two blocks. -/
def pairPoolSizes (k : Nat) (base : Int) (word : List (List (Reading k))) : List Nat :=
  let table := supportTable k base word (fixedSites base word)
  RectangularPackedWindow.poolSizes (alphabet base table (base-1)) (alphabet base table base)
    ((layers base table word).map Prod.fst)

private def solvePath (k : Nat) (base : Int) (pins : List (Point × Bool)) (table : Array (List Point))
    (word : List (List (Reading k))) :
    Option (RectangularPackedWindow.Pair (alphabet base table (base-1)) (alphabet base table base) × List Nat) :=
  RectangularPackedWindow.solve (projectedEdge k base pins table)
    (RectangularPackedWindow.full (alphabet base table (base-1)) (alphabet base table base)) (layers base table word)

private theorem solvePath_correct (k : Nat) (base : Int) (pins : List (Point × Bool)) (table : Array (List Point))
    (word : List (List (Reading k))) :
    match solvePath k base pins table word with
    | none =>
      ¬ ∃ start : RectangularPackedWindow.Pair (alphabet base table (base-1)) (alphabet base table base),
        ∃ tail, RectangularPackedWindow.Path (projectedEdge k base pins table) start (layers base table word) tail
    | some (start,tail) => RectangularPackedWindow.Path (projectedEdge k base pins table) start (layers base table word) tail := by
  have correct := RectangularPackedWindow.solve_correct (projectedEdge k base pins table)
    (left := alphabet base table (base-1)) (middle := alphabet base table base)
    (RectangularPackedWindow.full (alphabet base table (base-1)) (alphabet base table base)) (layers base table word)
  unfold solvePath
  split
  · rename_i failed
    rw [failed] at correct
    simpa only [RectangularPackedWindow.full_bit,true_and] using correct
  · rename_i start tail found
    rw [found] at correct
    exact correct.2

private def solve (k : Nat) (base : Int) (word : List (List (Reading k))) : Option (ProjectedProgram k) := do
  let pins := fixedSites base word
  let table := supportTable k base word pins
  let (start,tail) ← solvePath k base pins table word
  pure ⟨base,pins,table,(start.1.val::start.2.val::tail).toArray⟩

private theorem program_from_path (k : Nat) (base : Int) (word : List (List (Reading k)))
    (pins : List (Point × Bool)) (table : Array (List Point)) {left middle : Nat}
    {start : RectangularPackedWindow.Pair left middle} {tail : List Nat}
    (path : RectangularPackedWindow.Path (projectedEdge k base pins table) start (layers base table word) tail) :
    Fits base word ((⟨base,pins,table,(start.1.val::start.2.val::tail).toArray⟩ : ProjectedProgram k).decode) := by
  intro i
  let data := start.1.val::start.2.val::tail
  let program : ProjectedProgram k := ⟨base,pins,table,data.toArray⟩
  have pick (j : Nat) : program.codeAt (base+(j : Int)-1) = data[j]?.getD 0 := by
    have index : base+(j : Int)-1-base+1 = j := by omega
    simp [ProjectedProgram.codeAt,program,index,List.getElem?_toArray]
  have position : i.val < (layers base table word).length := by simpa only [layers_length] using i.isLt
  have checked := path.edge_at (0,[]) position
  dsimp only at checked
  rw [List.getElem?_eq_getElem position,Option.getD_some,layers_at base table word i] at checked
  have ready : projectedEdge k base pins table (program.codeAt (base+i.val-1)) (program.codeAt (base+i.val))
      (program.codeAt (base+i.val+1)) (base+i.val,word[i.val]) = true := by
    have current : program.codeAt (base+i.val) = data[i.val+1]?.getD 0 := by
      rw [← pick (i.val+1),show base+((i.val+1 : Nat) : Int)-1 = base+i.val by omega]
    have next : program.codeAt (base+i.val+1) = data[i.val+2]?.getD 0 := by
      rw [← pick (i.val+2),show base+((i.val+2 : Nat) : Int)-1 = base+i.val+1 by omega]
    rw [pick i.val,current,next]
    exact checked
  exact (projected_edge_exact k base pins table program.codeAt (base+i.val) word[i.val]).mp ready

private theorem has_path (k : Nat) (base : Int) (word : List (List (Reading k)))
    (seed : Config) (periodic : Periodic 1 seed) (fits : Fits base word seed) :
    let pins := fixedSites base word
    let table := supportTable k base word pins
    ∃ (start : RectangularPackedWindow.Pair (alphabet base table (base-1)) (alphabet base table base)) (tail : List Nat),
      RectangularPackedWindow.Path (projectedEdge k base pins table) start (layers base table word) tail := by
  let pins := fixedSites base word
  let table := supportTable k base word pins
  let codes (block : Int) : Nat := (encodeSites (supportAt base table block) seed).val
  have fitsProjected : Fits base word (place (projectedRows k base pins table codes)) := by
    intro i q requested
    unfold Reading.Holds
    have same : agreeWithin q.age.val (q.site (base+i.val))
        (place (projectedRows k base pins table codes)) seed := by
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
  let sequential (i : Nat) : Nat := codes (base+(i : Int)-1)
  have seq₁ (i : Nat) : sequential (i+1) = codes (base+i) := by
    dsimp only [sequential]
    rw [show base+((i+1 : Nat) : Int)-1 = base+i by omega]
  have seq₂ (i : Nat) : sequential (i+2) = codes (base+i+1) := by
    dsimp only [sequential]
    rw [show base+((i+2 : Nat) : Int)-1 = base+i+1 by omega]
  have bounded (j : Int) : codes j < alphabet base table j := (encodeSites _ _).isLt
  have beginnings : sequential 0 < alphabet base table (base-1) ∧ sequential 1 < alphabet base table base := by
    constructor
    · simpa only [sequential,Int.ofNat_zero,Int.add_zero] using bounded (base-1)
    · simpa only [seq₁ 0,Int.ofNat_zero,Int.add_zero] using bounded base
  have next (i : Fin (layers base table word).length) :
      sequential (i.val+2) < (layers base table word)[i.val].1 := by
    let j : Fin word.length := ⟨i.val,by simpa only [layers_length] using i.isLt⟩
    rw [layers_at base table word j,seq₂]
    exact bounded (base+j.val+1)
  have law (i : Fin (layers base table word).length) :
      projectedEdge k base pins table (sequential i.val) (sequential (i.val+1)) (sequential (i.val+2))
        (layers base table word)[i.val].2 = true := by
    let j : Fin word.length := ⟨i.val,by simpa only [layers_length] using i.isLt⟩
    rw [layers_at base table word j,seq₁,seq₂]
    exact (projected_edge_exact k base pins table codes (base+j.val) word[j.val]).mpr (fitsProjected j)
  obtain ⟨tail,path⟩ := RectangularPackedWindow.path_of_codes (projectedEdge k base pins table)
    (layers base table word) sequential beginnings.1 beginnings.2 next law
  exact ⟨_,tail,path⟩

/-- Accept exactly the compatible receiver requests, with the search
alphabet determined by their used initial sites instead of block height. -/
def compileProjected (k : Nat) (base : Int) (word : List (List (Reading k))) : Option (ProjectedProgram k) :=
  solve k base word

private theorem compileProjected_certificate (k : Nat) (base : Int) (word : List (List (Reading k)))
    (program : ProjectedProgram k) (found : compileProjected k base word = some program) :
    program.codes.size = word.length+2 ∧ Fits base word program.decode := by
  let pins := fixedSites base word
  let table := supportTable k base word pins
  have correct := solvePath_correct k base pins table word
  change (do
    let (start,tail) ← solvePath k base pins table word
    pure ⟨base,pins,table,(start.1.val::start.2.val::tail).toArray⟩) = some program at found
  cases result : solvePath k base pins table word with
  | none => simp [result] at found
  | some pathData =>
    obtain ⟨start,tail⟩ := pathData
    rw [result] at correct
    have equal : (⟨base,pins,table,(start.1.val::start.2.val::tail).toArray⟩ : ProjectedProgram k) = program :=
      by simpa [result,bind,pure] using found
    rw [← equal]
    refine ⟨?_,program_from_path k base word pins table correct⟩
    change (start.1.val::start.2.val::tail).toArray.size = word.length+2
    simp [correct.tail_length]

theorem compileProjected_sound (k : Nat) (base : Int) (word : List (List (Reading k)))
    (program : ProjectedProgram k) (found : compileProjected k base word = some program) :
    Fits base word program.decode :=
  (compileProjected_certificate k base word program found).2

theorem compileProjected_storage (k : Nat) (base : Int) (word : List (List (Reading k)))
    (program : ProjectedProgram k) (found : compileProjected k base word = some program) :
    program.codes.size = word.length+2 :=
  (compileProjected_certificate k base word program found).1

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
    obtain ⟨start,tail,path⟩ := has_path k base word seed periodic fits
    have correct := solvePath_correct k base pins table word
    cases found : solvePath k base pins table word with
    | none =>
      rw [found] at correct
      exact False.elim (correct ⟨start,tail,path⟩)
    | some data =>
      change (do
        let (start,tail) ← solvePath k base pins table word
        pure (⟨base,pins,table,(start.1.val::start.2.val::tail).toArray⟩ : ProjectedProgram k)).isSome = true
      rw [found]
      rfl

theorem compileProjected_same_admission (k : Nat) (base : Int) (word : List (List (Reading k))) :
    (compileProjected k base word).isSome = (compile k base word).isSome :=
  Bool.eq_iff_iff.mpr ((compileProjected_exact k base word).trans (compile_exact k base word).symm)

end CVLab.PeriodicColumns.ReceiverPreimage
