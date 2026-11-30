import CVLab.JointQuietPacked

namespace CVLab

theorem WindowPath.append {columns : Nat} {Label : Type}
    {edge : TypedColumnWindowConstraint columns Label}
    {start middle finish : WindowPair columns} {left right : List Label}
    {first second : List (Fin columns)}
    (frontPath : WindowPath edge start left first middle)
    (suffix : WindowPath edge middle right second finish) :
    WindowPath edge start (left ++ right) (first ++ second) finish := by
  induction frontPath with
  | done => exact suffix
  | extend verified rest ih => exact .extend verified (ih suffix)

theorem WindowPath.reverse {columns : Nat} {Label : Type}
    {edge : TypedColumnWindowConstraint columns Label}
    (symmetric : ∀ a b c label, edge a b c label = edge c b a label)
    {start finish : WindowPair columns} {word : List Label} {amounts : List (Fin columns)}
    (path : WindowPath edge start word amounts finish) :
    ∃ backwards, WindowPath edge finish.swap word.reverse backwards start.swap := by
  induction path with
  | done pair => exact ⟨[],.done pair.swap⟩
  | @extend a b c label word amounts finish verified rest ih =>
    obtain ⟨backwards,backPath⟩ := ih
    have last : WindowPath edge (c,b) [label] [a] (b,a) :=
      .extend (by rw [symmetric,verified]) (.done (b,a))
    exact ⟨backwards ++ [a], by simpa only [List.reverse_cons] using backPath.append last⟩

private theorem jointQuietEdge_symmetric (a b c : JointQuietColumn) (label : JointQuietLabel) :
    jointQuietEdge a b c label = jointQuietEdge c b a label := by
  unfold jointQuietEdge jointTripleQuiet jointPairTotal
  rw [show a.val &&& b.val &&& c.val = c.val &&& b.val &&& a.val by
    rw [Nat.and_comm (a.val &&& b.val), Nat.and_assoc, Nat.and_comm a.val b.val]]
  simp only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem jointWindowAccepts_of_meet (left right : List JointQuietLabel) (p : WindowPair 8)
    (forward : (jointPackedRun jointPoolFull left).testBit (jointPairIndex p).val = true)
    (backward : (jointPackedRun jointPoolFull right.reverse).testBit (jointPairIndex p.swap).val = true) :
    JointWindowAccepts (left ++ right) := by
  obtain ⟨start,initial,first,front⟩ :=
    windowRun_has_path _ p _ _ ((jointPackedRun_full left p).mpr forward)
  obtain ⟨finish,_,second,back⟩ :=
    windowRun_has_path _ p.swap _ _ ((jointPackedRun_full right.reverse p.swap).mpr backward)
  obtain ⟨reversed,rear⟩ := back.reverse jointQuietEdge_symmetric
  simp only [Prod.swap_swap,List.reverse_reverse] at rear
  exact ⟨finish.swap,(front.append rear).end_mem _ initial⟩

theorem jointWindowAccepts_of_prefix (left right : List JointQuietLabel)
    (accepted : JointWindowAccepts (left ++ right)) : JointWindowAccepts left := by
  obtain ⟨endpoint,reaches⟩ := accepted
  simp only [windowRun,List.foldl_append] at reaches
  obtain ⟨middle,present,_,_⟩ := windowRun_has_path jointQuietEdge endpoint _ right reaches
  exact ⟨middle,present⟩

/-- The index of the same interface pair when viewed from the other side of a cut. -/
def jointReflection (k : Fin 64) : Fin 64 := jointPairIndex ((jointPairDecode k).swap)

structure JointPoolLayer where
  size : Nat
  pool : Nat → Nat

def JointPoolLayer.Covers (layer : JointPoolLayer) (state : Nat) : Prop :=
  ∃ i < layer.size, ∀ p : WindowPair 8,
    (layer.pool i).testBit (jointPairIndex p).val = true → state.testBit (jointPairIndex p).val = true

def JointPoolLayer.Follows (before after : JointPoolLayer) : Prop :=
  ∀ i < before.size, ∀ letter : JointQuietLabel,
    after.Covers (jointPackedAdvance (before.pool i) letter)

theorem JointPoolLayer.follow_covers {before after : JointPoolLayer} (follows : before.Follows after)
    (state : Nat) (covered : before.Covers state) (letter : JointQuietLabel) :
    after.Covers (jointPackedAdvance state letter) := by
  obtain ⟨i,inside,includes⟩ := covered
  obtain ⟨j,enough,sub⟩ := follows i inside letter
  refine ⟨j,enough,?_⟩
  intro p active
  obtain ⟨a,h,edge⟩ := (jointPackedAdvance_bit (before.pool i) letter p).mp (sub p active)
  exact (jointPackedAdvance_bit state letter p).mpr ⟨a,includes (a,p.1) h,edge⟩

def JointPoolLayer.Meets (front rear : JointPoolLayer) : Prop :=
  ∀ i < front.size, ∀ j < rear.size, ∃ k : Fin 64,
    (front.pool i).testBit k.val = true ∧
    (rear.pool j).testBit (jointReflection k).val = true

theorem JointPoolLayer.accepts_of_covers {front rear : JointPoolLayer} (meet : front.Meets rear)
    (left right : List JointQuietLabel)
    (frontPath : front.Covers (jointPackedRun jointPoolFull left))
    (suffix : rear.Covers (jointPackedRun jointPoolFull right.reverse)) :
    JointWindowAccepts (left ++ right) := by
  obtain ⟨i,hi,fromLeft⟩ := frontPath
  obtain ⟨j,hj,fromRight⟩ := suffix
  obtain ⟨k,a,b⟩ := meet i hi j hj
  let pair := jointPairDecode k
  refine jointWindowAccepts_of_meet left right pair (fromLeft pair ?_) (fromRight pair.swap b)
  rwa [jointPairIndex_decode]

end CVLab
