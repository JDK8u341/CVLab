import CVLab.SeamTransferCycles

namespace CVLab.ContiguousSeam.CountTransfer

private def xorPair (p q : Pair) : Pair :=
  (Bool.xor p.1 q.1,Bool.xor p.2 q.2)

private def rotatePair (phase : Fin 3) (p : Pair) : Pair :=
  if phase.val = 0 then p
  else if phase.val = 1 then (p.2,Bool.xor p.1 p.2)
  else (Bool.xor p.1 p.2,p.1)

private def affine (phase : Fin 3) (bias p : Pair) : Pair :=
  xorPair (rotatePair phase p) bias

private theorem affine_identity (p : Pair) : affine 0 (false,false) p = p := by
  rcases p with ⟨a,b⟩
  cases a <;> cases b <;> decide +kernel

private theorem affine_compose (i j : Fin 3) (u v p : Pair) :
    affine j v (affine i u p) = affine (i+j) (xorPair (rotatePair j u) v) p := by
  rcases u with ⟨u₀,u₁⟩
  rcases v with ⟨v₀,v₁⟩
  rcases p with ⟨a,b⟩
  exact (by decide +kernel : ∀ (i j : Fin 3) (u₀ u₁ v₀ v₁ a b : Bool),
    affine j (v₀,v₁) (affine i (u₀,u₁) (a,b)) =
      affine (i+j) (xorPair (rotatePair j (u₀,u₁)) (v₀,v₁)) (a,b)) i j u₀ u₁ v₀ v₁ a b

private def selectCount (z o t h : Bool) (n : Nat) : Bool :=
  match n with
  | 0 => z
  | 1 => o
  | 2 => t
  | _ => h

private theorem selectCount_exact (allowed : CountSpec) (a b c : Bool) :
    selectCount (allowed 0) (allowed 1) (allowed 2) (allowed 3) (tripleCount a b c) =
      allowed (tripleCount a b c) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem parity_edge (k₀ k₁ k₂ k₃ a b c d : Bool)
    (p01 : Bool.xor k₀ k₁ = true) (p12 : Bool.xor k₁ k₂ = true) (p23 : Bool.xor k₂ k₃ = true) :
    ((b == c) && selectCount k₀ k₁ k₂ k₃ (tripleCount a b d)) = true ↔
      affine 1 (false,k₁) (a,b) = (c,d) :=
  (by decide +kernel : ∀ k₀ k₁ k₂ k₃ a b c d : Bool,
    Bool.xor k₀ k₁ = true → Bool.xor k₁ k₂ = true → Bool.xor k₂ k₃ = true →
    (((b == c) && selectCount k₀ k₁ k₂ k₃ (tripleCount a b d)) = true ↔
      affine 1 (false,k₁) (a,b) = (c,d))) k₀ k₁ k₂ k₃ a b c d p01 p12 p23

private theorem row_permutation (allowed : CountSpec) (perm : Permutes (one allowed)) :
    Graph (one allowed) (affine 1 (false,allowed 1)) := by
  obtain ⟨f,graph,_⟩ := perm
  have oneChoice (a b : Bool) :
      Bool.xor (allowed (tripleCount a b false)) (allowed (tripleCount a b true)) = true := by
    have sound := (graph (a,b) (f (a,b))).mpr rfl
    have impossible : ¬ (allowed (tripleCount a b false) = true ∧ allowed (tripleCount a b true) = true) := by
      rintro ⟨no,yes⟩
      have left : f (a,b) = (b,false) := (graph ..).mp (by simp [one,no])
      have right : f (a,b) = (b,true) := (graph ..).mp (by simp [one,yes])
      exact Bool.noConfusion (congrArg Prod.snd (left.symm.trans right))
    have possible : allowed (tripleCount a b false) = true ∨ allowed (tripleCount a b true) = true := by
      rcases out : f (a,b) with ⟨c,d⟩
      rw [out] at sound
      simp only [one,read_tabulate,Bool.and_eq_true_iff] at sound
      cases d with
      | false => exact Or.inl sound.2
      | true => exact Or.inr sound.2
    have truth : ∀ x y : Bool,
        (x = true ∨ y = true) → ¬ (x = true ∧ y = true) → Bool.xor x y = true := by decide +kernel
    exact truth _ _ possible impossible
  rintro ⟨a,b⟩ ⟨c,d⟩
  simp only [one,read_tabulate]
  rw [← selectCount_exact allowed a b d]
  exact parity_edge _ _ _ _ _ _ _ _ (oneChoice false false) (oneChoice false true) (oneChoice true true)

/-- The permutation products of count rows have three possible linear
    parts and translations on two bits. -/
private theorem affine_of_permuting (checks : List CountSpec) (perm : Permutes (scan checks)) :
    ∃ phase bias, Graph (scan checks) (affine phase bias) := by
  induction checks with
  | nil =>
    exact ⟨0,(false,false),fun p q => by simp [scan,identity,affine_identity]⟩
  | cons allowed rest ih =>
    obtain ⟨single,tail⟩ := permutation_factors (one allowed) (scan rest) perm
    obtain ⟨j,v,go⟩ := ih tail
    refine ⟨1+j,xorPair (rotatePair j (false,allowed 1)) v,?_⟩
    intro x y
    have h := graph_join (row_permutation allowed single) go x y
    simpa only [scan,Function.comp_apply,affine_compose] using h

private theorem affine_loop (i : Fin 3) (bias : Pair) :
    let f := affine i bias
    f (f (false,false)) = (false,false) ∨ f (f (f (false,false))) = (false,false) := by
  rcases bias with ⟨a,b⟩
  exact (by decide +kernel : ∀ (i : Fin 3) (a b : Bool),
    let f := affine i (a,b)
    f (f (false,false)) = (false,false) ∨ f (f (f (false,false))) = (false,false)) i a b

theorem permuting_has_short_cycle (checks : List CountSpec) (perm : Permutes (scan checks)) :
    Cycles (scan checks) 2 ∨ Cycles (scan checks) 3 := by
  obtain ⟨i,bias,graph⟩ := affine_of_permuting checks perm
  let f := affine i bias
  let start : Pair := (false,false)
  have edge (p : Pair) : read (scan checks) p (f p) = true := (graph ..).mpr rfl
  rcases affine_loop i bias with loop | loop
  · have step : Walk (scan checks) 1 (f start) start :=
      (walk_one ..).mpr ((graph ..).mpr loop)
    exact Or.inl ⟨start,(walk_next ..).mpr ⟨f start,edge start,step⟩⟩
  · have final : Walk (scan checks) 1 (f (f start)) start :=
      (walk_one ..).mpr ((graph ..).mpr loop)
    have middle := (walk_next (scan checks) 1 (f start) start).mpr ⟨f (f start),edge (f start),final⟩
    exact Or.inr ⟨start,(walk_next ..).mpr ⟨f start,edge start,middle⟩⟩

theorem count_cycle_of_four (checks : List CountSpec) {start finish : Pair}
    (path : Walk (scan checks) 4 start finish) :
    Cycles (scan checks) 1 ∨ Cycles (scan checks) 2 ∨ Cycles (scan checks) 3 := by
  rcases short_cycle_of_four path with loop | loop | loop | loop
  · exact .inl loop
  · exact .inr (.inl loop)
  · exact .inr (.inr loop)
  · apply Classical.byContradiction
    intro no
    have one : ¬ Cycles (scan checks) 1 := fun h => no (.inl h)
    have two : ¬ Cycles (scan checks) 2 := fun h => no (.inr (.inl h))
    have three : ¬ Cycles (scan checks) 3 := fun h => no (.inr (.inr h))
    have perm := permutation_of_only_four (scan checks) loop one two three
    exact (permuting_has_short_cycle checks perm).elim two three

end CVLab.ContiguousSeam.CountTransfer
