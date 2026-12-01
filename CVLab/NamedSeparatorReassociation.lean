import CVLab.NamedSeparatorGlue

namespace CVLab.NamedTreeCounts

theorem Code.eq_of_rank {a b : Code A n} (same : a.rank = b.rank) : a = b := by
  have decoded : a.unrank = b.unrank := by
    funext i
    have key : b.rank (a.unrank i) = i := by rw [← same,a.right_inv]
    have recovered := b.left_inv (a.unrank i)
    rw [key] at recovered
    exact recovered.symm
  cases a
  cases b
  cases same
  cases decoded
  rfl

def reassociate (input : (A × B) × C) : A × (B × C) := (input.1.1,input.1.2,input.2)

def reassociateBack (input : A × (B × C)) : (A × B) × C := ((input.1,input.2.1),input.2.2)

theorem rank_cast {p q : Nat} (same : p = q) (c : Code A p) (input : A) :
    (same ▸ c : Code A q).rank input = Fin.cast same (c.rank input) := by
  cases same
  rfl

theorem Code.product_assoc (a : Code A p) (b : Code B q) (c : Code C r) :
    (Nat.mul_assoc p q r ▸ ((a.product b).product c).transport reassociate reassociateBack
      (fun _ => rfl) (fun _ => rfl) : Code (A × (B × C)) (p*(q*r))) =
      a.product (b.product c) := by
  apply Code.eq_of_rank
  funext input
  rw [rank_cast]
  apply Fin.ext
  simp only [Code.transport,Code.product,rankPair,reassociateBack,Fin.cast,Fin.val_mk,Nat.add_mul,Nat.mul_assoc,Nat.add_assoc]

end CVLab.NamedTreeCounts

namespace CVLab.NamedSeparatorGlue

def associatePiece (P : Piece d k ((a+b)+c) ((x+y)+z)) : Piece d k (a+(b+c)) (x+(y+z)) :=
  fun i => (P (Fin.cast (Nat.add_assoc x y z).symm i)).map (Sum.map id (Fin.cast (Nat.add_assoc a b c)))

private theorem edge_map_comp (e : Edge d A) (f : A → B) (g : B → C) :
    (e.map f).map g = e.map (g ∘ f) := rfl

private theorem leftNames (v : Fin k ⊕ Fin a) :
    Sum.map id (Fin.cast (Nat.add_assoc a b c)) (intoLeft c (intoLeft b v)) = intoLeft (b+c) v := by
  cases v <;> rfl

private theorem middleNames (v : Fin k ⊕ Fin b) :
    Sum.map id (Fin.cast (Nat.add_assoc a b c)) (intoLeft c (intoRight a v)) =
      intoRight a (intoLeft c v) := by
  cases v <;> rfl

private theorem rightNames (v : Fin k ⊕ Fin c) :
    Sum.map id (Fin.cast (Nat.add_assoc a b c)) (intoRight (a+b) v) = intoRight a (intoRight b v) := by
  cases v with
  | inl i => rfl
  | inr j =>
    apply congrArg Sum.inr
    exact Fin.ext (Nat.add_assoc a b j.val)

private theorem castToLeft (i : Fin x) :
    Fin.cast (Nat.add_assoc x y z).symm (i.castAdd (y+z)) = (i.castAdd y).castAdd z := Fin.ext rfl

private theorem castToMiddle (i : Fin y) :
    Fin.cast (Nat.add_assoc x y z).symm ((i.castAdd z).natAdd x) = (i.natAdd x).castAdd z := Fin.ext rfl

private theorem castToRight (i : Fin z) :
    Fin.cast (Nat.add_assoc x y z).symm ((i.natAdd y).natAdd x) = i.natAdd (x+y) :=
  Fin.ext ((Nat.add_assoc x y i.val).symm)

theorem combine_assoc (A : Piece d k a x) (B : Piece d k b y) (C : Piece d k c z) :
    associatePiece (combine (combine A B) C) = combine A (combine B C) := by
  funext i
  cases i using Fin.addCases with
  | left i =>
    have ix := castToLeft (y := y) (z := z) i
    simp only [associatePiece,ix,combine,Fin.addCases_left,edge_map_comp,Function.comp_apply]
    cases A i with
    | mk s t w => simp only [Edge.map,Function.comp_apply,leftNames]
  | right i =>
    cases i using Fin.addCases with
    | left i =>
      have ix := castToMiddle (x := x) (z := z) i
      simp only [associatePiece,ix,combine,Fin.addCases_left,Fin.addCases_right,edge_map_comp,Function.comp_apply]
      cases B i with
      | mk s t w => simp only [Edge.map,Function.comp_apply,middleNames]
    | right i =>
      have ix := castToRight (x := x) (y := y) i
      simp only [associatePiece,ix,combine,Fin.addCases_right,edge_map_comp,Function.comp_apply]
      cases C i with
      | mk s t w => simp only [Edge.map,Function.comp_apply,rightNames]

def associateWitness (A : Piece d k a x) (B : Piece d k b y) (C : Piece d k c z)
    {boundary : Fin k → Fin d} (w : Witness (combine (combine A B) C) boundary) :
    Witness (combine A (combine B C)) boundary :=
  let (ab,third) := split (combine A B) C w
  let (first,second) := split A B ab
  glue A (combine B C) (first,glue B C (second,third))

theorem associateWitness_states (A : Piece d k a x) (B : Piece d k b y) (C : Piece d k c z)
    {boundary : Fin k → Fin d} (w : Witness (combine (combine A B) C) boundary) (i : Fin (a+(b+c))) :
    (associateWitness A B C w).states i = w.states (Fin.cast (Nat.add_assoc a b c).symm i) := by
  cases i using Fin.addCases with
  | left j => simp [associateWitness,glue,split,castToLeft]
  | right j =>
    cases j using Fin.addCases with
    | left j => simp [associateWitness,glue,split,castToMiddle]
    | right j => simp [associateWitness,glue,split,castToRight]

theorem associateWitness_tickets (A : Piece d k a x) (B : Piece d k b y) (C : Piece d k c z)
    {boundary : Fin k → Fin d} (w : Witness (combine (combine A B) C) boundary) (i : Fin (x+(y+z))) :
    (associateWitness A B C w).tickets i = w.tickets (Fin.cast (Nat.add_assoc x y z).symm i) := by
  cases i using Fin.addCases with
  | left j => simp [associateWitness,glue,split,castToLeft]
  | right j =>
    cases j using Fin.addCases with
    | left j => simp [associateWitness,glue,split,castToMiddle]
    | right j => simp [associateWitness,glue,split,castToRight]

def disassociateWitness (A : Piece d k a x) (B : Piece d k b y) (C : Piece d k c z)
    {boundary : Fin k → Fin d} (w : Witness (combine A (combine B C)) boundary) :
    Witness (combine (combine A B) C) boundary :=
  let (first,bc) := split A (combine B C) w
  let (second,third) := split B C bc
  glue (combine A B) C (glue A B (first,second),third)

theorem disassociate_associate (A : Piece d k a x) (B : Piece d k b y) (C : Piece d k c z)
    {boundary : Fin k → Fin d} (w : Witness (combine (combine A B) C) boundary) :
    disassociateWitness A B C (associateWitness A B C w) = w := by
  simp only [disassociateWitness,associateWitness,split_glue,Prod.eta,glue_split]

theorem associate_disassociate (A : Piece d k a x) (B : Piece d k b y) (C : Piece d k c z)
    {boundary : Fin k → Fin d} (w : Witness (combine A (combine B C)) boundary) :
    associateWitness A B C (disassociateWitness A B C w) = w := by
  simp only [disassociateWitness,associateWitness,split_glue,Prod.eta,glue_split]

open NamedTreeCounts (Code rankPair rank_cast)

theorem combinedCode_assoc {A : Piece d k a x} {B : Piece d k b y} {C : Piece d k c z}
    {boundary : Fin k → Fin d} (first : Code (Witness A boundary) p)
    (second : Code (Witness B boundary) q) (third : Code (Witness C boundary) r) :
    (Nat.mul_assoc p q r ▸ ((combinedCode (combinedCode first second) third).transport
      (associateWitness A B C) (disassociateWitness A B C)
      (disassociate_associate A B C) (associate_disassociate A B C)) :
        Code (Witness (combine A (combine B C)) boundary) (p*(q*r))) =
      combinedCode first (combinedCode second third) := by
  apply Code.eq_of_rank
  funext witness
  rw [rank_cast]
  apply Fin.ext
  simp only [Code.transport,combinedCode,Code.product,disassociateWitness,split_glue,
    rankPair,Fin.cast,Fin.val_mk,Nat.add_mul,Nat.mul_assoc,Nat.add_assoc]

end CVLab.NamedSeparatorGlue
