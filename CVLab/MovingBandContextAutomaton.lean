import CVLab.MovingBandContextGraph
import CVLab.Certificates.OneStepSeamDfa

namespace CVLab.ContiguousSeam.CountTransfer.ContextGraph

open SupportedCounts (CountMask)

private def pairNumber (p : Pair) : Nat := 2*bit p.1 + bit p.2

private def pairAt (i : Fin 4) : Pair := (i.val.testBit 1,i.val.testBit 0)

private theorem pairs_inverse (i : Fin 4) : pairNumber (pairAt i) = i.val :=
  (by decide +kernel : ∀ j : Fin 4, pairNumber (pairAt j) = j.val) i

private theorem pair_number_lt (p : Pair) : pairNumber p < 4 := by
  rcases p with ⟨a,b⟩
  cases a <;> cases b <;> decide

private theorem pair_from_number (p : Pair) : pairAt ⟨pairNumber p,pair_number_lt p⟩ = p := by
  rcases p with ⟨a,b⟩
  cases a <;> cases b <;> decide

private def messageAt (i : Fin 8) : Message :=
  tabulateMessage fun p => (2*i.val+1).testBit (pairNumber p)

private def messageNumber (m : Message) : Fin 8 :=
  ⟨bit (readMessage m (false,true)) + 2*bit (readMessage m (true,false)) +
    4*bit (readMessage m (true,true)),by
      cases readMessage m (false,true) <;> cases readMessage m (true,false) <;>
        cases readMessage m (true,true) <;> decide⟩

private theorem blank_at (i : Fin 8) : readMessage (messageAt i) zeroEdge = true :=
  (by decide +kernel : ∀ j : Fin 8, readMessage (messageAt j) zeroEdge = true) i

private theorem message_from_number (m : Message) (blank : readMessage m zeroEdge = true) :
    messageAt (messageNumber m) = m := by
  apply message_ext
  rintro ⟨a,b⟩
  cases a <;> cases b <;> (simp only [messageAt,read_tabulate_message,messageNumber,Fin.val_mk] <;>
    generalize h₁ : readMessage m (false,true) = f <;>
    generalize h₂ : readMessage m (true,false) = g <;>
    generalize h₃ : readMessage m (true,true) = h)
  · change _ = readMessage m zeroEdge
    rw [blank]
    cases f <;> cases g <;> cases h <;> decide
  all_goals cases f <;> cases g <;> cases h <;> decide

private theorem messages_inverse (i : Fin 8) : messageNumber (messageAt i) = i :=
  (by decide +kernel : ∀ j : Fin 8, messageNumber (messageAt j) = j) i

private theorem messageAt_injective (a b : Fin 8) (same : messageAt a = messageAt b) : a = b := by
  have ids := congrArg messageNumber same
  rw [messages_inverse,messages_inverse] at ids
  exact ids

private abbrev Raw := Fin 256

private def pack (lower : Fin 4) (pre post : Fin 8) : Raw :=
  ⟨64*lower.val+8*pre.val+post.val,by have := lower.isLt; have := pre.isLt; have := post.isLt; omega⟩

private def lowerAt (i : Raw) : Fin 4 := ⟨i.val/64,by have := i.isLt; omega⟩
private def preAt (i : Raw) : Fin 8 := ⟨i.val/8%8,by omega⟩
private def postAt (i : Raw) : Fin 8 := ⟨i.val%8,by omega⟩

private theorem lower_pack (p : Fin 4) (l r : Fin 8) : lowerAt (pack p l r) = p := by
  apply Fin.ext
  change (64*p.val+8*l.val+r.val)/64 = p.val
  have := l.isLt
  have := r.isLt
  omega

private theorem pre_pack (p : Fin 4) (l r : Fin 8) : preAt (pack p l r) = l := by
  apply Fin.ext
  change ((64*p.val+8*l.val+r.val)/8)%8 = l.val
  have := l.isLt
  have := r.isLt
  omega

private theorem post_pack (p : Fin 4) (l r : Fin 8) : postAt (pack p l r) = r := by
  apply Fin.ext
  change (64*p.val+8*l.val+r.val)%8 = r.val
  have := r.isLt
  omega

private def vertex (i : Raw) : Vertex :=
  ⟨pairAt (lowerAt i),⟨messageAt (preAt i),messageAt (postAt i)⟩⟩

private def number (v : Vertex) : Raw :=
  pack ⟨pairNumber v.lower,pair_number_lt _⟩ (messageNumber v.boundary.prefixReach)
    (messageNumber v.boundary.suffixReach)

private theorem vertex_from_number (v : Vertex)
    (front : readMessage v.boundary.prefixReach zeroEdge = true)
    (back : readMessage v.boundary.suffixReach zeroEdge = true) : vertex (number v) = v := by
  rcases v with ⟨lower,⟨a,b⟩⟩
  simp only [vertex,number,lower_pack,pre_pack,post_pack,pair_from_number,
    message_from_number a front,message_from_number b back]

private def pairStep (p : Fin 4) (next : Bool) : Fin 4 :=
  ⟨2*(p.val%2)+bit next,by
    have bound : bit next ≤ 1 := by cases next <;> decide
    omega⟩

private theorem pair_step (p : Fin 4) (next : Bool) :
    pairAt (pairStep p next) = ((pairAt p).2,next) :=
  (by decide +kernel : ∀ (j : Fin 4) (b : Bool), pairAt (pairStep j b) = ((pairAt j).2,b)) p next

private def stepCount (p : Fin 4) (next : Bool) : Nat := lowerWindow (pairAt p) next

private def rawForward (lower : Fin 3) (pre : Fin 8) : Fin 8 :=
  (forwardNumbers.get lower).get pre

private def rawBackward (lower : Fin 3) (post : Fin 8) : Fin 8 :=
  (backwardNumbers.get lower).get post

private theorem forward_number (lower : Fin 3) (pre : Fin 8) :
    messageAt (rawForward lower pre) = forward (messageAt pre) (allowedCount lower.val) :=
  (by decide +kernel : ∀ (l : Fin 3) (p : Fin 8),
    messageAt (rawForward l p) = forward (messageAt p) (allowedCount l.val)) lower pre

private theorem backward_number (lower : Fin 3) (post : Fin 8) :
    messageAt (rawBackward lower post) = backward (messageAt post) (allowedCount lower.val) :=
  (by decide +kernel : ∀ (l : Fin 3) (p : Fin 8),
    messageAt (rawBackward l p) = backward (messageAt p) (allowedCount l.val)) lower post

private def maskAt (symbol : Fin 4) : CountMask :=
  Vector.ofFn fun i : Fin 4 => ((2*symbol.val+1).testBit i.val)

private def maskNumber (mask : CountMask) : Fin 4 :=
  ⟨bit mask[1] + 2*bit mask[2], by
    cases mask[1] <;> cases mask[2] <;> decide⟩

private theorem masks_inverse (i : Fin 4) : maskNumber (maskAt i) = i :=
  (by decide +kernel : ∀ j : Fin 4, maskNumber (maskAt j) = j) i

private def rawLabel (lower : Fin 3) (pre post : Fin 8) : Fin 4 :=
  (labelNumbers.get lower).get ⟨8*pre.val+post.val,by have := pre.isLt; have := post.isLt; omega⟩

private theorem label_number (lower : Fin 3) (pre post : Fin 8) :
    maskAt (rawLabel lower pre post) = labels (allowedCount lower.val) (messageAt pre) (messageAt post) :=
  (by decide +kernel : ∀ (l : Fin 3) (p q : Fin 8),
    maskAt (rawLabel l p q) = labels (allowedCount l.val) (messageAt p) (messageAt q)) lower pre post

private def initial (i : Raw) : Bool := preAt i == 7

private def accepting (i : Raw) : Bool := (lowerAt i == 0) && (postAt i == 0)

private def endpoint : Pair → Bool := fun pair => pair == zeroEdge

private theorem initial_exact (i : Raw) :
    initial i = true ↔ (vertex i).boundary.prefixReach = tabulateMessage (fun _ => true) := by
  have top : messageAt 7 = tabulateMessage (fun _ => true) := by decide +kernel
  simp only [initial,vertex,← top,beq_iff_eq]
  exact ⟨fun eq => congrArg messageAt eq, messageAt_injective _ _⟩

private theorem accepting_exact (i : Raw) : accepting i = true ↔
    (vertex i).lower = zeroEdge ∧ (vertex i).boundary.suffixReach = tabulateMessage endpoint := by
  have bottom : messageAt 0 = tabulateMessage endpoint := by decide +kernel
  have zero : pairAt 0 = zeroEdge := rfl
  simp only [accepting,vertex,← bottom,← zero,Bool.and_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨p,r⟩
    exact ⟨congrArg pairAt p,congrArg messageAt r⟩
  · rintro ⟨p,r⟩
    apply And.intro _ (messageAt_injective _ _ r)
    apply Fin.ext
    simpa only [pairs_inverse] using congrArg pairNumber p

/-- Each step chooses the appended lower bit and the next suffix mask.
    The lower pair and forward reach set are then determined. -/
private def successors (source : Raw) (symbol : Fin 4) : List Raw :=
  [false,true].flatMap fun next =>
    let count := stepCount (lowerAt source) next
    if legal : count < 3 then
      let c : Fin 3 := ⟨count,legal⟩
      ((List.finRange 8).filter fun post =>
        rawBackward c post == postAt source && rawLabel c (preAt source) post == symbol).map
        fun post => pack (pairStep (lowerAt source) next) (rawForward c (preAt source)) post
    else []

private theorem successors_some (source target : Raw) (symbol : Fin 4) :
    target ∈ successors source symbol → Edge (vertex source) (vertex target) (maskAt symbol) := by
  unfold successors
  intro present
  obtain ⟨next,_,record⟩ := List.mem_flatMap.mp present
  dsimp only at record
  split at record
  · rename_i legal
    obtain ⟨post,belongs,same⟩ := List.mem_map.mp record
    rw [← same]
    have ⟨back,label⟩ := Bool.and_eq_true_iff.mp (List.mem_filter.mp belongs).2
    simp only [Edge,vertex,lower_pack,pre_pack,post_pack,pair_step,stepCount] at *
    refine ⟨True.intro,by
      have fits : lowerWindow (pairAt (lowerAt source)) next < 3 := legal
      omega,
      forward_number _ _,?_,?_⟩
    · simpa only [backward_number] using (congrArg messageAt (beq_iff_eq.mp back)).symm
    · simpa only [label_number] using (congrArg maskAt (beq_iff_eq.mp label)).symm
  · simp at record

private theorem successors_complete (source target : Raw) (mask : CountMask)
    (present : Edge (vertex source) (vertex target) mask) :
    maskAt (maskNumber mask) = mask ∧ target ∈ successors source (maskNumber mask) := by
  obtain ⟨overlap,small,forwards,backwards,tag⟩ := present
  let next := (pairAt (lowerAt target)).2
  let c : Fin 3 := ⟨stepCount (lowerAt source) next,by
    change lowerWindow (pairAt (lowerAt source)) next ≤ 2 at small
    change lowerWindow (pairAt (lowerAt source)) next < 3
    omega⟩
  change mask = labels (allowedCount c.val) (messageAt (preAt source)) (messageAt (postAt target)) at tag
  rw [← label_number] at tag
  have sym : maskNumber mask = rawLabel c (preAt source) (postAt target) := by rw [tag,masks_inverse]
  refine ⟨by rw [tag,masks_inverse],?_⟩
  unfold successors
  apply List.mem_flatMap.mpr
  refine ⟨next,by cases next <;> decide,?_⟩
  rw [dif_pos c.isLt]
  apply List.mem_map.mpr
  refine ⟨postAt target,List.mem_filter.mpr ⟨mem_finRange _,Bool.and_eq_true_iff.mpr ⟨?_,?_⟩⟩,?_⟩
  · apply beq_iff_eq.mpr
    apply messageAt_injective
    rw [backward_number]
    exact backwards.symm
  · exact beq_iff_eq.mpr sym.symm
  · have p : pairStep (lowerAt source) next = lowerAt target := by
      apply Fin.ext
      rw [← pairs_inverse (pairStep (lowerAt source) next),← pairs_inverse (lowerAt target),pair_step]
      change (pairAt (lowerAt source)).2 = (pairAt (lowerAt target)).1 at overlap
      rw [overlap]
    have f : rawForward c (preAt source) = preAt target := by
      apply messageAt_injective
      rw [forward_number]
      exact forwards.symm
    rw [p,f]
    apply Fin.ext
    simp only [pack,lowerAt,preAt,postAt,Fin.val_mk]
    omega


private def members (state : Fin 61) : List Raw := (untrimmedSubsets.get state).members

private def reachable (state : Fin 61) (symbol : Fin 4) : List Raw :=
  (members state).flatMap fun x => successors x symbol

private def sameSet (a b : List Raw) : Bool :=
  a.all b.contains && b.all a.contains

private theorem sameSet_exact (a b : List Raw) (check : sameSet a b = true) (i : Raw) :
    i ∈ a ↔ i ∈ b := by
  have ⟨ab,ba⟩ := Bool.and_eq_true_iff.mp check
  exact ⟨fun h => List.contains_iff_mem.mp (List.all_eq_true.mp ab i h),
    fun h => List.contains_iff_mem.mp (List.all_eq_true.mp ba i h)⟩

private def checkFinal (state : Fin 61) : Bool :=
  generatedMachine.final state == (members state).any accepting

private def checkStep (state : Fin 61) (symbol : Fin 4) : Bool :=
  sameSet (reachable state symbol) (members (generatedMachine.next state symbol))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem certInitial :
    sameSet (members 0) ((List.finRange 256).filter initial) = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem certFinal : ∀ state : Fin 61, checkFinal state = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem certStep : ∀ (state : Fin 61) (symbol : Fin 4), checkStep state symbol = true := by decide +kernel

private theorem initial_members (i : Raw) : i ∈ members 0 ↔ initial i = true := by
  rw [sameSet_exact _ _ certInitial,List.mem_filter]
  simp only [mem_finRange,true_and]

private theorem final_members (s : Fin 61) : generatedMachine.final s = true ↔
    ∃ i ∈ members s, accepting i = true := by
  have scan := beq_iff_eq.mp (certFinal s)
  change generatedMachine.final s = (members s).any accepting at scan
  rw [scan,List.any_eq_true]

private theorem next_members (s : Fin 61) (label : Fin 4) (next : Raw) :
    next ∈ members (generatedMachine.next s label) ↔ ∃ i ∈ members s, next ∈ successors i label := by
  rw [← sameSet_exact _ _ (certStep s label)]
  exact List.mem_flatMap

private def RawWalk : Raw → List (Fin 4) → Raw → Prop
  | a, [], b => a = b
  | a, symbol::tail, b => ∃ m, m ∈ successors a symbol ∧ RawWalk m tail b

private theorem members_scan (s : Fin 61) (symbols : List (Fin 4)) (last : Raw) :
    last ∈ members (generatedMachine.scan s symbols) ↔ ∃ i ∈ members s, RawWalk i symbols last := by
  induction symbols generalizing s with
  | nil => exact ⟨fun h => ⟨last,h,rfl⟩,fun ⟨i,h,same⟩ => same ▸ h⟩
  | cons label tail earlier =>
    change last ∈ members (generatedMachine.scan (generatedMachine.next s label) tail) ↔ _
    rw [earlier]
    constructor
    · rintro ⟨middle,found,walk⟩
      obtain ⟨i,present,step⟩ := (next_members s label middle).mp found
      exact ⟨i,present,middle,step,walk⟩
    · rintro ⟨i,present,middle,step,walk⟩
      exact ⟨middle,(next_members s label middle).mpr ⟨i,present,step⟩,walk⟩

private theorem raw_sound (a b : Raw) (word : List (Fin 4)) (path : RawWalk a word b) :
    GraphWalk (vertex a) (word.map maskAt) (vertex b) := by
  induction word generalizing a with
  | nil =>
    change a = b at path
    exact congrArg vertex path
  | cons symbol tail prior =>
    obtain ⟨m,step,walk⟩ := path
    exact ⟨vertex m,successors_some a m symbol step,prior m walk⟩

private theorem raw_complete (a b : Vertex) (output : List CountMask) (path : GraphWalk a output b)
    (aFront : readMessage a.boundary.prefixReach zeroEdge = true)
    (bBack : readMessage b.boundary.suffixReach zeroEdge = true) :
    readMessage a.boundary.suffixReach zeroEdge = true ∧ readMessage b.boundary.prefixReach zeroEdge = true ∧
      (output.map maskNumber).map maskAt = output ∧ RawWalk (number a) (output.map maskNumber) (number b) := by
  induction output generalizing a with
  | nil =>
    change a = b at path
    subst a
    exact ⟨bBack,aFront,rfl,rfl⟩
  | cons label tail prior =>
    obtain ⟨mid,step,walk⟩ := path
    have ⟨_,small,frontEq,backEq,_⟩ := step
    have midFront : readMessage mid.boundary.prefixReach zeroEdge = true := by
      rw [frontEq]
      exact forward_nonempty _ _ small aFront
    obtain ⟨midBack,bFront,rendered,raw⟩ := prior mid walk midFront
    have aBack : readMessage a.boundary.suffixReach zeroEdge = true := by
      rw [backEq]
      exact backward_nonempty _ _ small midBack
    have edge : Edge (vertex (number a)) (vertex (number mid)) label := by
      rw [vertex_from_number a aFront aBack,vertex_from_number mid midFront midBack]
      exact step
    have ⟨letter,hop⟩ := successors_complete _ _ _ edge
    exact ⟨aBack,bFront,by simp only [List.map_cons,letter,rendered],number mid,hop,raw⟩

theorem automaton_sound (word : List (Fin 4))
    (accepted : generatedMachine.final (generatedMachine.scan 0 word) = true) :
    ∃ a b : Vertex, b.lower = zeroEdge ∧ a.boundary.prefixReach = tabulateMessage (fun _ => true) ∧
      b.boundary.suffixReach = tabulateMessage endpoint ∧ GraphWalk a (word.map maskAt) b := by
  obtain ⟨last,present,stop⟩ := (final_members _).mp accepted
  obtain ⟨start,starts,walk⟩ := (members_scan 0 word last).mp present
  have ⟨lower,back⟩ := (accepting_exact last).mp stop
  exact ⟨vertex start,vertex last,lower,(initial_exact start).mp ((initial_members start).mp starts),
    back,raw_sound start last word walk⟩

theorem automaton_complete (output : List CountMask) (a b : Vertex) (scope : b.lower = zeroEdge)
    (front : a.boundary.prefixReach = tabulateMessage (fun _ => true))
    (back : b.boundary.suffixReach = tabulateMessage endpoint)
    (path : GraphWalk a output b) :
    generatedMachine.final (generatedMachine.scan 0 (output.map maskNumber)) = true ∧
      (output.map maskNumber).map maskAt = output := by
  have aFront : readMessage a.boundary.prefixReach zeroEdge = true := by rw [front]; rfl
  have bBack : readMessage b.boundary.suffixReach zeroEdge = true := by rw [back]; rfl
  obtain ⟨aBack,bFront,code,raw⟩ := raw_complete a b output path aFront bBack
  refine ⟨(final_members _).mpr ⟨number b,?_,?_⟩,code⟩
  · apply (members_scan 0 _ _).mpr
    refine ⟨number a,(initial_members _).mpr ((initial_exact _).mpr ?_),raw⟩
    rwa [vertex_from_number a aFront aBack]
  · apply (accepting_exact _).mpr
    rw [vertex_from_number b bFront bBack]
    exact ⟨scope,back⟩

end CVLab.ContiguousSeam.CountTransfer.ContextGraph

namespace CVLab.CausalColumnSeam.ExteriorCut.MovingBand.OneStepSeam

open CVLab.ContiguousSeam.CountTransfer.ContextGraph
open CVLab.ContiguousSeam.CountTransfer.SupportedCounts (CountMask)

def realizeWord (word : List (Fin 4)) : List CountMask := word.map maskAt

def readWord (output : List CountMask) : List (Fin 4) := output.map maskNumber

theorem read_realizeWord (word : List (Fin 4)) : readWord (realizeWord word) = word := by
  simp [readWord,realizeWord,List.map_map,Function.comp_def,masks_inverse]

theorem accept_contextWord (width : Nat) (word : List (Fin 4)) (length : word.length = width+1) :
    generatedMachine.final (generatedMachine.scan 0 word) = true ↔
      ∃ row, Admissible width row ∧ realizeWord word = contextCode width row := by
  constructor
  · intro accepted
    exact (graph_language width _ (by simpa only [realizeWord,List.length_map] using length)).mp
      (automaton_sound word accepted)
  · rintro ⟨row,legal,known⟩
    obtain ⟨a,b,scope,front,back,path⟩ :=
      (graph_language width _ (by simp only [contextCode_length])).mpr ⟨row,legal,rfl⟩
    have ⟨accepted,_⟩ := automaton_complete _ a b scope front back path
    have same := congrArg readWord known
    rw [read_realizeWord] at same
    exact same.symm ▸ accepted

theorem contextCode_word (width : Nat) (row : Nat → Bool) (legal : Admissible width row) :
    generatedMachine.final (generatedMachine.scan 0 (readWord (contextCode width row))) = true ∧
      realizeWord (readWord (contextCode width row)) = contextCode width row := by
  obtain ⟨a,b,scope,front,back,path⟩ :=
    (graph_language width _ (contextCode_length width row)).mpr ⟨row,legal,rfl⟩
  exact automaton_complete _ a b scope front back path

end CVLab.CausalColumnSeam.ExteriorCut.MovingBand.OneStepSeam
