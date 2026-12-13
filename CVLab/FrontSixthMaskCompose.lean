import CVLab.FrontSixthMaskLexGlue
import CVLab.FrontSixthMaskPiece

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.ExactOne.Chain.Piece

open ContiguousSeam.CountTransfer

variable {u v : List Bool} (a : Piece u) (b : Piece v)

abbrev Routes := PairTable (PairTable Pair)

def routes : Routes := tabulatePairs fun l => tabulatePairs (a.best b l)

def via (p : Routes) (l r : Pair) : Pair := readPair (readPair p l) r

theorem via_eq (l r : Pair) : via (a.routes b) l r = a.best b l r := by
  simp only [via,routes,read_tabulate_pairs]

/-- The on-line path retains the split, the sixteen chosen pairs and
    the two child readers. It calls exactly one child at a split. -/
def descend (cut : Nat) (p : Routes)
    (lo hi : Pair → Pair → Nat → Bool × Nat) (l r : Pair) (i : Nat) : Bool × Nat :=
  let c := via p l r
  let ans := if i < cut then lo l c i else hi c r (i-cut)
  (ans.1,ans.2+1)

def mergedOrder (p : Routes) (lo hi : Order) : Order :=
  orderByPair fun l r s =>
    let c := via p l r
    let d := via p l s
    if c = d then earlier hi c r s else earlier lo l c d

private def combined (l r : Pair) :=
  let c := a.best b l r
  pasteAt u.length (a.bits l c) (b.bits c r)

private theorem descend_bits (l r : Pair) :
    (fun i => (descend a.len (a.routes b) a.query b.query l r i).1) = combined a b l r := by
  funext i
  simp only [descend,via_eq,length_eq,combined,pasteAt,bits]
  split <;> rfl

private theorem meet (l r : Pair) (ok : entry (table (u++v)) l r = true) :
    let c := a.best b l r
    edgeBits (a.bits l c) u.length = edgeBits (b.bits c r) 0 := by
  obtain ⟨x,y,_⟩ := a.best_spec b l r ok
  exact (a.sound l _ x).2.1.trans (b.sound _ r y).1.symm

private theorem combined_optimal (l r : Pair) (ok : entry (table (u++v)) l r = true)
    (y : Nat → Bool) (good : Fits (u++v) l r y) : Lex (u++v).length (combined a b l r) y := by
  obtain ⟨left,right⟩ := (fits_append ..).mp good
  obtain ⟨x,w,least⟩ := a.best_spec b l r ok
  let c := a.best b l r
  rw [List.length_append,combined,lex_paste_iff (meet a b l r ok)]
  refine ⟨(least _ left.hit right.hit).trans (a.optimal _ _ left.hit _ left),?_⟩
  intro before
  have same : c = edgeBits y u.length := by
    rw [← (a.sound l c x).2.1]
    exact Prod.ext (before _ (by omega)) (before _ (by omega))
  apply b.optimal _ _ w
  change Fits v c r (tailAt u.length y)
  rwa [same]

private theorem combined_ordered (l r s : Pair) (hr : entry (table (u++v)) l r = true)
    (hs : entry (table (u++v)) l s = true) :
    earlier (mergedOrder (a.routes b) a.order b.order) l r s = true ↔
      Lex (u++v).length (combined a b l r) (combined a b l s) := by
  obtain ⟨lo,hi,_⟩ := a.best_spec b l r hr
  obtain ⟨lo',hi',_⟩ := a.best_spec b l s hs
  have end1 : edgeBits (a.bits l (a.best b l r)) u.length = a.best b l r :=
    (a.sound _ _ lo).2.1
  have end2 : edgeBits (a.bits l (a.best b l s)) u.length = a.best b l s :=
    (a.sound _ _ lo').2.1
  have det : edgeBits (a.bits l (a.best b l r)) u.length =
      edgeBits (a.bits l (a.best b l s)) u.length →
      a.bits l (a.best b l r) = a.bits l (a.best b l s) := by
    rw [end1,end2]
    exact congrArg (a.bits l)
  simp only [mergedOrder,earlier_tab,via_eq,List.length_append,combined]
  rw [lex_paste_compare (meet a b l r hr) (meet a b l s hs) det,end1,end2]
  by_cases eq : a.best b l r = a.best b l s
  · rw [if_pos eq,if_pos eq,eq]
    rw [eq] at hi
    exact b.ordered _ _ _ hi hi'
  · rw [if_neg eq,if_neg eq]
    exact a.ordered _ _ _ lo lo'

/-- Compile compatible endpoint choices once. The full masks and
    expanded words appear only in the specification and its proofs. -/
def append : Piece (u++v) :=
  let p := a.routes b
  { len := a.len + b.len
    rel := join a.rel b.rel
    order := mergedOrder p a.order b.order
    depth := max a.depth b.depth + 1
    query := descend a.len p a.query b.query
    length_eq := by rw [List.length_append,a.length_eq,b.length_eq]
    relation := by rw [table_append,a.relation,b.relation]
    visits := by
      intro l r i
      simp only [descend]
      split
      · exact Nat.succ_le_succ (Nat.le_trans (a.visits ..) (Nat.le_max_left ..))
      · exact Nat.succ_le_succ (Nat.le_trans (b.visits ..) (Nat.le_max_right ..))
    sound := by
      intro l r ok
      rw [descend_bits]
      obtain ⟨x,y,_⟩ := a.best_spec b l r ok
      exact (a.sound _ _ x).paste (b.sound _ _ y)
    optimal := by
      intro l r ok y good
      rw [descend_bits]
      exact combined_optimal a b l r ok y good
    ordered := by
      intro l r s hr hs
      rw [descend_bits,descend_bits]
      exact combined_ordered a b l r s hr hs }

theorem append_query (l r : Pair) (i : Nat) :
    let c := a.best b l r
    ((a.append b).query l r i).2 =
      (if i < a.len then (a.query l c i).2 else (b.query c r (i-a.len)).2) + 1 := by
  simp only [append,descend,via_eq]
  split <;> rfl

theorem append_depth : (a.append b).depth = max a.depth b.depth + 1 := rfl

theorem append_length : (a.append b).len = a.len + b.len := rfl

theorem append_rel : (a.append b).rel = join a.rel b.rel := rfl

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.ExactOne.Chain.Piece
