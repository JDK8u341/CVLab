import CVLab.MovingBandOneStepSeam

namespace CVLab.ContiguousSeam.CountTransfer

namespace ContextGraph

def forward (reach : Message) (check : CountSpec) : Message :=
  tabulateMessage fun endPair => searchPair fun begin => readMessage reach begin && read (one check) begin endPair

def backward (reach : Message) (check : CountSpec) : Message :=
  tabulateMessage fun begin => searchPair fun endPair => read (one check) begin endPair && readMessage reach endPair

def labels (check : CountSpec) (pre post : Message) : SupportedCounts.CountMask :=
  .ofFn fun c : Fin 4 => searchPair fun begin => searchPair fun endPair =>
    readMessage pre begin && read (one (fun v => check v && (v == c.val))) begin endPair &&
      readMessage post endPair

theorem forward_exact (reach : Message) (check : CountSpec) (dest : Pair) :
    readMessage (forward reach check) dest = true ↔ ∃ source,
      readMessage reach source = true ∧ read (one check) source dest = true := by
  simp only [forward,read_tabulate_message,searchPair_exact,Bool.and_eq_true]

theorem backward_exact (reach : Message) (check : CountSpec) (source : Pair) :
    readMessage (backward reach check) source = true ↔ ∃ dest,
      read (one check) source dest = true ∧ readMessage reach dest = true := by
  simp only [backward,read_tabulate_message,searchPair_exact,Bool.and_eq_true]

theorem labels_exact (check : CountSpec) (pre post : Message) (c : Fin 4) :
    (labels check pre post)[c.val] = true ↔ ∃ a b,
      readMessage pre a = true ∧ a.2 = b.1 ∧ check c.val = true ∧
      tripleCount a.1 a.2 b.2 = c.val ∧ readMessage post b = true := by
  simp only [labels,Vector.getElem_ofFn,searchPair_exact,one,read_tabulate,
    Bool.and_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨a,b,⟨pre,overlap,valid,count⟩,post⟩
    exact ⟨a,b,pre,overlap,count ▸ valid,count,post⟩
  · rintro ⟨a,b,pre,overlap,valid,count,post⟩
    exact ⟨a,b,⟨pre,overlap,count.symm ▸ valid,count⟩,post⟩

def forwardScan (start : Message) (checks : List CountSpec) : Message :=
  checks.foldl forward start

def backwardScan (finish : Message) (checks : List CountSpec) : Message :=
  checks.foldr (fun check acc => backward acc check) finish

private theorem backwardScan_correct (finish : Message) (checks : List CountSpec) (source : Pair) :
    readMessage (backwardScan finish checks) source = true ↔
      ∃ dest, read (scan checks) source dest = true ∧ readMessage finish dest = true := by
  induction checks generalizing source with
  | nil =>
    simp only [backwardScan,List.foldr_nil,scan,identity,read_tabulate,decide_eq_true_eq]
    exact ⟨fun h => ⟨source,rfl,h⟩,fun ⟨_,rfl,h⟩ => h⟩
  | cons here rest prior =>
    change readMessage (backward (backwardScan finish rest) here) source = true ↔ _
    simp only [backward_exact,prior,scan,read_join]
    exact ⟨fun ⟨middle,first,dest,last,good⟩ => ⟨dest,⟨middle,first,last⟩,good⟩,
      fun ⟨dest,⟨middle,first,last⟩,good⟩ => ⟨middle,first,dest,last,good⟩⟩

private theorem forwardScan_correct (start : Message) (checks : List CountSpec) (dest : Pair) :
    readMessage (forwardScan start checks) dest = true ↔
      ∃ source, readMessage start source = true ∧ read (scan checks) source dest = true := by
  induction checks generalizing start dest with
  | nil =>
    simp only [forwardScan,List.foldl_nil,scan,identity,read_tabulate,decide_eq_true_eq]
    exact ⟨fun h => ⟨dest,h,rfl⟩,fun ⟨_,h,rfl⟩ => h⟩
  | cons here rest prior =>
    change readMessage (forwardScan (forward start here) rest) dest = true ↔ _
    simp only [prior,forward_exact,scan,read_join]
    exact ⟨fun ⟨middle,⟨source,good,first⟩,last⟩ => ⟨source,good,middle,first,last⟩,
      fun ⟨source,good,middle,first,last⟩ => ⟨middle,⟨source,good,first⟩,last⟩⟩

theorem supported_transition (head tail : List CountSpec) (check : CountSpec)
    (initial final : Pair → Bool) :
    (SupportedCounts.supports (head++check::tail) initial final)[head.length]? =
      some (labels check (forwardScan (tabulateMessage initial) head) (backwardScan (tabulateMessage final) tail)) := by
  rw [SupportedCounts.supports_split]
  congr 1
  apply Vector.ext
  intro i inside
  simp only [Vector.getElem_ofFn]
  apply Bool.eq_iff_iff.mpr
  have right := labels_exact check (forwardScan (tabulateMessage initial) head)
    (backwardScan (tabulateMessage final) tail) ⟨i,inside⟩
  rw [right]
  simp only [feasible,searchPair_exact,Bool.and_eq_true,scan_append,scan,read_join,one,
    read_tabulate,beq_iff_eq,forwardScan_correct,backwardScan_correct,read_tabulate_message,Fin.val_mk]
  constructor
  · rintro ⟨l,begin,r,ending,p,first,q,⟨overlap,c,v⟩,rest⟩
    exact ⟨p,q,⟨l,begin,first⟩,overlap,c ▸ v,c,r,rest,ending⟩
  · rintro ⟨p,q,⟨l,begin,first⟩,overlap,v,c,r,rest,ending⟩
    exact ⟨l,begin,r,ending,p,first,q,⟨overlap,c,c.symm ▸ v⟩,rest⟩


/-- Interpret the edge labels of a walk with the prefix passed forward
    and the suffix checked backward. The suffix scan is used only for this
    specification. The fixed graph guesses it and checks it on each edge. -/
def render (finish : Message) : Message → List CountSpec → List SupportedCounts.CountMask
  | _, [] => []
  | ready, check::rest =>
    labels check ready (backwardScan finish rest) :: render finish (forward ready check) rest

theorem render_split (ready finish : Message) (seen unprocessed : List CountSpec) (check : CountSpec) :
    (render finish ready (seen++check::unprocessed))[seen.length]? =
      some (labels check (forwardScan ready seen) (backwardScan finish unprocessed)) := by
  induction seen generalizing ready with
  | nil => rfl
  | cons here below prior =>
    simpa only [List.cons_append,render,List.length_cons,List.getElem?_cons_succ,forwardScan,List.foldl_cons]
      using prior (forward ready here)

theorem render_length (ready finish : Message) (checks : List CountSpec) :
    (render finish ready checks).length = checks.length := by
  induction checks generalizing ready with
  | nil => rfl
  | cons h t prior => simp [render,prior]

theorem render_correct (checks : List CountSpec) (initial final : Pair → Bool) :
    render (tabulateMessage final) (tabulateMessage initial) checks = SupportedCounts.supports checks initial final := by
  apply List.ext_getElem?
  intro index
  by_cases within : index < checks.length
  · let seen := checks.take index
    let more := checks.drop (index+1)
    let here := checks[index]
    have split : seen ++ here::more = checks := by
      dsimp only [seen,here,more]
      rw [← List.drop_eq_getElem_cons within,List.take_append_drop]
    have size : seen.length = index := List.length_take_of_le (by omega)
    have lhs := render_split (tabulateMessage initial) (tabulateMessage final) seen more here
    have rhs := supported_transition seen more here initial final
    rw [split,size] at lhs rhs
    exact lhs.trans rhs.symm
  · rw [List.getElem?_eq_none (by rw [render_length]; omega),
      List.getElem?_eq_none (by rw [SupportedCounts.supports_length]; omega)]

structure Boundary where
  prefixReach : Message
  suffixReach : Message

def LabelWalk : Boundary → List CountSpec → List SupportedCounts.CountMask → Boundary → Prop
  | b, [], [], c => b = c
  | b, head::checks, label::more, c => ∃ mid,
    mid.prefixReach = forward b.prefixReach head ∧ b.suffixReach = backward mid.suffixReach head ∧
      label = labels head b.prefixReach mid.suffixReach ∧ LabelWalk mid checks more c
  | _, _, _, _ => False

theorem LabelWalk_exact (b c : Boundary) (checks : List CountSpec) (outputs : List SupportedCounts.CountMask) :
    LabelWalk b checks outputs c ↔ c.prefixReach = forwardScan b.prefixReach checks ∧
      b.suffixReach = backwardScan c.suffixReach checks ∧
      outputs = render c.suffixReach b.prefixReach checks := by
  induction checks generalizing b outputs with
  | nil =>
    cases outputs with
    | nil =>
      change b = c ↔ c.prefixReach = b.prefixReach ∧ b.suffixReach = c.suffixReach ∧ [] = []
      cases b
      cases c
      simp only [Boundary.mk.injEq,and_true]
      exact ⟨fun ⟨p,s⟩ => ⟨p.symm,s⟩,fun ⟨p,s⟩ => ⟨p.symm,s⟩⟩
    | cons label rest => simp [LabelWalk,render]
  | cons head checks before =>
    cases outputs with
    | nil => simp [LabelWalk,render]
    | cons label rest =>
      simp only [LabelWalk,before,render,List.cons.injEq,forwardScan,List.foldl_cons,backwardScan,List.foldr_cons]
      constructor
      · rintro ⟨mid,p,s,labelEq,done,suffix,remaining⟩
        exact ⟨by rw [← p]; exact done,by rw [← suffix]; exact s,
          by rw [← suffix]; exact labelEq,by rw [← p]; exact remaining⟩
      · rintro ⟨done,suffix,labelEq,remaining⟩
        exact ⟨⟨forward b.prefixReach head,backwardScan c.suffixReach checks⟩,rfl,suffix,labelEq,done,rfl,remaining⟩


def lowerWindow (left : Pair) (cell : Bool) : Nat := tripleCount left.1 left.2 cell

def allowedCount (lower : Nat) : CountSpec := fun upper =>
  decide (upper ≤ 2) && (lower + upper != 3)

def lowerProgram : Pair → List Bool → List CountSpec
  | _, [] => []
  | left, x::tail => allowedCount (lowerWindow left x) :: lowerProgram (left.2,x) tail

def LowerPath : Pair → List Bool → Pair → Prop
  | left, [], right => left = right
  | left, x::tail, right => lowerWindow left x ≤ 2 ∧ LowerPath (left.2,x) tail right

structure Vertex where
  lower : Pair
  boundary : Boundary

def Edge (a b : Vertex) (mask : SupportedCounts.CountMask) : Prop :=
  a.lower.2 = b.lower.1 ∧ lowerWindow a.lower b.lower.2 ≤ 2 ∧
    b.boundary.prefixReach = forward a.boundary.prefixReach (allowedCount (lowerWindow a.lower b.lower.2)) ∧
    a.boundary.suffixReach = backward b.boundary.suffixReach (allowedCount (lowerWindow a.lower b.lower.2)) ∧
    mask = labels (allowedCount (lowerWindow a.lower b.lower.2)) a.boundary.prefixReach b.boundary.suffixReach

def GraphWalk : Vertex → List SupportedCounts.CountMask → Vertex → Prop
  | a, [], b => a = b
  | a, head::rest, b => ∃ m, Edge a m head ∧ GraphWalk m rest b

theorem graphWalk_lower (a b : Vertex) (output : List SupportedCounts.CountMask) :
    GraphWalk a output b ↔ ∃ row,
      LowerPath a.lower row b.lower ∧ LabelWalk a.boundary (lowerProgram a.lower row) output b.boundary := by
  induction output generalizing a with
  | nil =>
    constructor
    · intro path
      change a = b at path
      subst b
      exact ⟨[],rfl,rfl⟩
    · rintro ⟨row,legal,labels⟩
      cases row with
      | nil =>
        change a.lower = b.lower at legal
        change a.boundary = b.boundary at labels
        cases a
        cases b
        cases legal
        cases labels
        rfl
      | cons hd tl => exact False.elim labels
  | cons label output prior =>
    constructor
    · rintro ⟨m,⟨overlap,legal,front,back,key⟩,rest⟩
      obtain ⟨row,restLegal,restWalk⟩ := (prior m).mp rest
      have endpoints : (a.lower.2,m.lower.2) = m.lower := Prod.ext overlap rfl
      refine ⟨m.lower.2::row,⟨legal,?_⟩,?_⟩
      · rwa [endpoints]
      · simp only [lowerProgram,LabelWalk,endpoints]
        exact ⟨m.boundary,front,back,key,restWalk⟩
    · rintro ⟨row,legal,labels⟩
      cases row with
      | nil => exact False.elim labels
      | cons x row =>
        obtain ⟨here,remaining⟩ := legal
        obtain ⟨mid,front,back,same,rest⟩ := labels
        let m : Vertex := ⟨(a.lower.2,x),mid⟩
        exact ⟨m,⟨rfl,here,front,back,same⟩,(prior m).mpr ⟨row,remaining,rest⟩⟩

theorem graphWalk_canonical (initial final : Pair → Bool) (start finish : Pair)
    (output : List SupportedCounts.CountMask) :
    (∃ a b : Vertex, a.lower = start ∧ b.lower = finish ∧
      a.boundary.prefixReach = tabulateMessage initial ∧
      b.boundary.suffixReach = tabulateMessage final ∧ GraphWalk a output b) ↔
    ∃ row, LowerPath start row finish ∧ output = SupportedCounts.supports (lowerProgram start row) initial final := by
  constructor
  · rintro ⟨⟨start',begin⟩,⟨finish',ending⟩,rfl,rfl,p,s,walk⟩
    obtain ⟨row,legal,carried⟩ := (graphWalk_lower ..).mp walk
    have faithful := (LabelWalk_exact ..).mp carried
    refine ⟨row,legal,?_⟩
    have code := faithful.2.2
    have pp : begin.prefixReach = tabulateMessage initial := p
    have ss : ending.suffixReach = tabulateMessage final := s
    rw [pp,ss,render_correct] at code
    exact code
  · rintro ⟨row,legal,rfl⟩
    let begin := tabulateMessage initial
    let ending := tabulateMessage final
    let checks := lowerProgram start row
    let a : Vertex := ⟨start,⟨begin,backwardScan ending checks⟩⟩
    let b : Vertex := ⟨finish,⟨forwardScan begin checks,ending⟩⟩
    refine ⟨a,b,rfl,rfl,rfl,rfl,(graphWalk_lower ..).mpr ⟨row,legal,?_⟩⟩
    exact (LabelWalk_exact ..).mpr ⟨rfl,rfl,(render_correct checks initial final).symm⟩


theorem lowerProgram_length (start : Pair) (bits : List Bool) :
    (lowerProgram start bits).length = bits.length := by
  induction bits generalizing start with
  | nil => rfl
  | cons bit rest ih => simp [lowerProgram,ih]

theorem lowerProgram_index (start : Pair) (bits : List Bool) (x : Nat) (inside : x < bits.length) :
    (lowerProgram start bits)[x]'(by rw [lowerProgram_length]; exact inside) =
      allowedCount (tripleCount (asColumn start bits x) (asColumn start bits (x+1)) (asColumn start bits (x+2))) := by
  induction bits generalizing start x with
  | nil => simp at inside
  | cons bit rest ih =>
    cases x with
    | zero => rfl
    | succ x => exact ih (start.2,bit) x (by simpa using inside)

theorem lowerPath_valid (start finish : Pair) (bits : List Bool) :
    LowerPath start bits finish ↔
      ValidSuffix (List.replicate bits.length (fun cnt => decide (cnt ≤ 2))) start bits finish := by
  induction bits generalizing start with
  | nil => simp [LowerPath,ValidSuffix]
  | cons bit rest ih =>
    simp only [LowerPath,List.length_cons,List.replicate_succ,ValidSuffix,ih,lowerWindow,decide_eq_true_eq]

theorem lowerPath_iff (start finish : Pair) (bits : List Bool) :
    LowerPath start bits finish ↔
      edgeBits (asColumn start bits) bits.length = finish ∧
      ∀ x, x < bits.length → tripleCount (asColumn start bits x) (asColumn start bits (x+1))
        (asColumn start bits (x+2)) ≤ 2 := by
  rw [lowerPath_valid,valid_suffix_iff]
  simp only [List.length_replicate,true_and,fits_iff_rows]
  constructor
  · rintro ⟨ending,okay⟩
    refine ⟨ending,fun x inside => ?_⟩
    have good := okay ⟨x,by simpa using inside⟩
    change ((List.replicate bits.length (fun cnt : Nat => decide (cnt ≤ 2)))[x]'(by simpa using inside))
        (tripleCount (asColumn start bits x) (asColumn start bits (x+1)) (asColumn start bits (x+2))) = true at good
    simpa only [List.getElem_replicate,decide_eq_true_eq] using good
  · rintro ⟨ending,okay⟩
    refine ⟨ending,fun x => ?_⟩
    change ((List.replicate bits.length (fun cnt : Nat => decide (cnt ≤ 2)))[x.val]'x.isLt)
      (tripleCount (asColumn start bits x.val) (asColumn start bits (x.val+1)) (asColumn start bits (x.val+2))) = true
    simpa only [List.getElem_replicate,decide_eq_true_eq] using okay x.val (by simpa using x.isLt)


def zeroEdge : Pair := (false,false)

theorem forward_nonempty (lower : Nat) (reach : Message) (small : lower ≤ 2)
    (initial : readMessage reach zeroEdge = true) :
    readMessage (forward reach (allowedCount lower)) zeroEdge = true := by
  apply (forward_exact ..).mpr
  refine ⟨zeroEdge,initial,?_⟩
  have count : (lower + 0 != 3) = true := bne_iff_ne.mpr (by omega)
  change (true && (decide (0 ≤ 2) && (lower+0 != 3))) = true
  rw [count]
  rfl

theorem backward_nonempty (lower : Nat) (reach : Message) (small : lower ≤ 2)
    (ending : readMessage reach zeroEdge = true) :
    readMessage (backward reach (allowedCount lower)) zeroEdge = true := by
  apply (backward_exact ..).mpr
  refine ⟨zeroEdge,?_,ending⟩
  have count : (lower + 0 != 3) = true := bne_iff_ne.mpr (by omega)
  change (true && (decide (0 ≤ 2) && (lower+0 != 3))) = true
  rw [count]
  rfl

end ContextGraph
end CVLab.ContiguousSeam.CountTransfer

namespace CVLab.CausalColumnSeam.ExteriorCut.MovingBand.OneStepSeam

open CVLab.ContiguousSeam.CountTransfer (Pair edgeBits asColumn emitSuffix emitSuffix_length emitSuffix_read tabulateMessage)
open CVLab.ContiguousSeam.CountTransfer.ContextGraph
open CVLab.ContiguousSeam.CountTransfer.SupportedCounts (CountMask supports supports_length)

private def zeroPair : Pair := (false,false)
private def ends (p : Pair) : Bool := p == zeroPair

private theorem code_fromPath (width : Nat) (start : Pair) (bits : List Bool)
    (size : bits.length = width+1) (row : Nat → Bool) (pad : ∀ x, width+1 ≤ x → row x = false)
    (same : ∀ x, x < width+1+2 → asColumn start bits x = row x) :
    contextCode width row = supports (lowerProgram start bits) (fun _ => true) ends := by
  unfold contextCode
  change supports ((List.range (width+1)).map fun j => allowedCount (windowCount width row j)) _ ends = _
  congr 1
  apply List.ext_getElem
  · simp [lowerProgram_length,size]
  · intro x a b
    have within : x < bits.length := by simpa only [lowerProgram_length] using b
    have first : x < width+1 := size ▸ within
    simp only [List.getElem_map,List.getElem_range,lowerProgram_index _ _ x within,
      windowCount_untrimmed width row (fun j jFits => pad j (by omega)),tripleReading,
      same x (by omega),same (x+1) (by omega),same (x+2) (by omega)]

theorem graph_language (width : Nat) (output : List CountMask) (size : output.length = width+1) :
    (∃ start finish : Vertex, finish.lower = zeroPair ∧
      start.boundary.prefixReach = tabulateMessage (fun _ => true) ∧
      finish.boundary.suffixReach = tabulateMessage ends ∧ GraphWalk start output finish) ↔
    ∃ row, Admissible width row ∧ output = contextCode width row := by
  constructor
  · rintro ⟨a,b,last,begin,ending,walk⟩
    have outcome := (graphWalk_canonical (fun _ => true) ends a.lower zeroPair output).mp
      ⟨a,b,rfl,last,begin,ending,walk⟩
    obtain ⟨bits,path,generated⟩ := outcome
    have len : bits.length = width+1 := by
      have n := congrArg List.length generated
      rw [supports_length,lowerProgram_length,size] at n
      exact n.symm
    obtain ⟨last,checks⟩ := (lowerPath_iff ..).mp path
    let row := asColumn a.lower bits
    have padded (x : Nat) (outside : width+1 ≤ x) : row x = false := by
      have first : row (width+1) = false := by
        rw [← len]
        exact congrArg Prod.fst last
      have second : row (width+1+1) = false := by
        rw [← len]
        exact congrArg Prod.snd last
      by_cases before : x < width+1+2
      · have isLast : x = width+1 ∨ x = width+1+1 := by omega
        rcases isLast with rfl|rfl
        · exact first
        · exact second
      · have tooFar : (a.lower.1::a.lower.2::bits).length ≤ x := by
          simp only [List.length_cons,len]
          omega
        simp [row,asColumn,List.getD,List.getElem?_eq_none tooFar]
    have code := code_fromPath width a.lower bits len row padded (fun _ _ => rfl)
    refine ⟨row,fun x => ?_,generated.trans code.symm⟩
    rw [windowCount_untrimmed width row (fun j h => padded j (by omega)),tripleReading]
    by_cases inside : x < width+1
    · exact checks x (len.symm ▸ inside)
    · rw [padded x (by omega),padded (x+1) (by omega),padded (x+2) (by omega)]
      decide
  · rintro ⟨upper,legal,rfl⟩
    let row : Nat → Bool := fun x => if x < width+1 then upper x else false
    have padded (x : Nat) (outside : width+1 ≤ x) : row x = false := if_neg (by omega)
    have counts : tripleReading row = windowCount width upper := (windowCount_as_triple width upper).symm
    let start := edgeBits row 0
    let bits := emitSuffix (width+1) row
    have len : bits.length = width+1 := emitSuffix_length ..
    have same (x : Nat) (within : x < width+1+2) : asColumn start bits x = row x :=
      emitSuffix_read _ _ _ within
    have path : LowerPath start bits zeroPair := by
      apply (lowerPath_iff ..).mpr
      constructor
      · rw [len,edgeBits,same (width+1) (by omega),same (width+1+1) (by omega),
          padded (width+1) (by omega),padded (width+1+1) (by omega)]
        rfl
      · intro x inside
        rw [len] at inside
        rw [same x (by omega),same (x+1) (by omega),same (x+2) (by omega),← tripleReading,counts]
        exact legal x
    have countEq : contextCode width upper = contextCode width row := by
      unfold contextCode
      change supports ((List.range (width+1)).map fun j => allowedCount (windowCount width upper j)) _ _ =
        supports ((List.range (width+1)).map fun j => allowedCount (windowCount width row j)) _ _
      rw [windowCount_untrimmed width row (fun j good => padded j (by omega)),counts]
    obtain ⟨a,b,_,last,begin,ending,walk⟩ := (graphWalk_canonical (fun _ => true) ends start zeroPair _).mpr
      ⟨bits,path,countEq.trans (code_fromPath width start bits len row padded same)⟩
    exact ⟨a,b,last,begin,ending,walk⟩

end CVLab.CausalColumnSeam.ExteriorCut.MovingBand.OneStepSeam
