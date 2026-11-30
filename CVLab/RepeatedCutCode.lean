import CVLab.CutContextCode

namespace CVLab

/-- Three ordered fragments with two independently typed seams. -/
structure TwoCutGrammar (First Last P Q : Type) where
  first : First → P → Prop
  middle : P → Q → Prop
  last : Last → Q → Prop

namespace TwoCutGrammar

variable {First Last P Q FirstCode LastCode : Type}

/-- A choice of gluing relation at each seam gives a language on the outer labels. -/
def accepts (grammar : TwoCutGrammar First Last P Q)
    (joinP : P → P → Prop) (joinQ : Q → Q → Prop) (first : First) (last : Last) : Prop :=
  ∃ a b c d, grammar.first first a ∧ joinP a b ∧ grammar.middle b c ∧
    joinQ c d ∧ grammar.last last d

theorem exactFirst_iff (grammar : TwoCutGrammar First Last P Q) (encode : P → FirstCode) :
    ExactCutCode grammar.first (fun last b => ∃ c, grammar.middle b c ∧ grammar.last last c) encode ↔
      ∀ first last, grammar.accepts (fun a b => encode a = encode b) Eq first last ↔
        grammar.accepts Eq Eq first last := by
  simp only [ExactCutCode, SharedCode, SharedPort, accepts]
  constructor
  · intro exact first last
    constructor
    · rintro ⟨a,b,c,_,starts,glue,through,rfl,ends⟩
      obtain ⟨p,initial,q,step,final⟩ := (exact first last).mp ⟨a,b,starts,⟨c,through,ends⟩,glue⟩
      exact ⟨p,p,q,q,initial,rfl,step,rfl,final⟩
    · rintro ⟨a,_,c,_,starts,rfl,through,rfl,ends⟩
      exact ⟨a,a,c,c,starts,rfl,through,rfl,ends⟩
  · intro exact first last
    constructor
    · rintro ⟨a,b,starts,⟨c,through,ends⟩,glue⟩
      obtain ⟨p,_,q,_,initial,rfl,step,rfl,final⟩ :=
        (exact first last).mp ⟨a,b,c,c,starts,glue,through,rfl,ends⟩
      exact ⟨p,initial,q,step,final⟩
    · rintro ⟨p,initial,q,step,final⟩
      exact ⟨p,p,initial,⟨q,step,final⟩,rfl⟩

theorem exactSecond_iff (grammar : TwoCutGrammar First Last P Q) (encode : Q → LastCode) :
    ExactCutCode (fun first c => ∃ b, grammar.first first b ∧ grammar.middle b c) grammar.last encode ↔
      ∀ first last, grammar.accepts Eq (fun c d => encode c = encode d) first last ↔
        grammar.accepts Eq Eq first last := by
  simp only [ExactCutCode, SharedCode, SharedPort, accepts]
  constructor
  · intro exact first last
    constructor
    · rintro ⟨a,_,c,d,starts,rfl,through,glue,ends⟩
      obtain ⟨q,⟨p,initial,step⟩,final⟩ := (exact first last).mp ⟨c,d,⟨a,starts,through⟩,ends,glue⟩
      exact ⟨p,p,q,q,initial,rfl,step,rfl,final⟩
    · rintro ⟨a,_,c,_,starts,rfl,through,rfl,ends⟩
      exact ⟨a,a,c,c,starts,rfl,through,rfl,ends⟩
  · intro exact first last
    constructor
    · rintro ⟨c,d,⟨a,starts,through⟩,ends,glue⟩
      obtain ⟨p,_,q,_,initial,rfl,step,rfl,final⟩ :=
        (exact first last).mp ⟨a,a,c,d,starts,rfl,through,glue,ends⟩
      exact ⟨q,⟨p,initial,step⟩,final⟩
    · rintro ⟨q,⟨p,initial,step⟩,final⟩
      exact ⟨q,q,⟨p,initial,step⟩,final,rfl⟩

/-- The second code must be exact in the contexts obtained after gluing the
first seam with its code. -/
theorem exactAfterFirst_iff (grammar : TwoCutGrammar First Last P Q)
    (encodeP : P → FirstCode) (encodeQ : Q → LastCode)
    (exactP : ExactCutCode grammar.first (fun last b => ∃ c, grammar.middle b c ∧ grammar.last last c) encodeP) :
    ExactCutCode
      (fun first c => ∃ a b, grammar.first first a ∧ encodeP a = encodeP b ∧ grammar.middle b c)
      grammar.last encodeQ ↔
    ∀ first last,
      grammar.accepts (fun a b => encodeP a = encodeP b) (fun c d => encodeQ c = encodeQ d) first last ↔
        grammar.accepts Eq Eq first last := by
  constructor
  · intro exact first last
    rw [← (grammar.exactFirst_iff encodeP).mp exactP first last]
    constructor
    · rintro ⟨a,b,c,d,starts,glueP,through,glueQ,ends⟩
      obtain ⟨q,⟨x,y,initial,glue,step⟩,final⟩ :=
        (exact first last).mp ⟨c,d,⟨a,b,starts,glueP,through⟩,ends,glueQ⟩
      exact ⟨x,y,q,q,initial,glue,step,rfl,final⟩
    · rintro ⟨a,b,c,_,starts,glueP,through,rfl,ends⟩
      exact ⟨a,b,c,c,starts,glueP,through,rfl,ends⟩
  · intro exact first last
    constructor
    · rintro ⟨c,d,⟨a,b,starts,glueP,through⟩,ends,glueQ⟩
      obtain ⟨p,_,q,_,initial,rfl,step,rfl,final⟩ :=
        (exact first last).mp ⟨a,b,c,d,starts,glueP,through,glueQ,ends⟩
      exact ⟨q,⟨p,p,initial,rfl,step⟩,final⟩
    · rintro ⟨q,⟨x,y,starts,glueP,through⟩,ends⟩
      exact ⟨q,q,⟨x,y,starts,glueP,through⟩,ends,rfl⟩

/-- When every outgoing history is reachable, an injective or constant
first code cannot produce a joint false positive with another exact code. -/
theorem accepts_recode_both_of_first_code_cases (grammar : TwoCutGrammar First Last P Q)
    (encodeP : P → FirstCode) (encodeQ : Q → LastCode)
    (firstExact : ∀ first last, grammar.accepts (fun a b => encodeP a = encodeP b) Eq first last ↔
      grammar.accepts Eq Eq first last)
    (secondExact : ∀ first last, grammar.accepts Eq (fun c d => encodeQ c = encodeQ d) first last ↔
      grammar.accepts Eq Eq first last)
    (reachRight : ∀ d, ∃ first b, grammar.first first b ∧ grammar.middle b d)
    (codeCases : (∀ a b, encodeP a = encodeP b → a = b) ∨ (∀ a b, encodeP a = encodeP b))
    (first : First) (last : Last) :
    grammar.accepts (fun a b => encodeP a = encodeP b) (fun c d => encodeQ c = encodeQ d) first last ↔
      grammar.accepts Eq Eq first last := by
  constructor
  · rintro ⟨a,b,c,d,starts,glueP,through,glueQ,ends⟩
    rcases codeCases with injective | constant
    · exact (secondExact first last).mp ⟨a,b,c,d,starts,injective _ _ glueP,through,glueQ,ends⟩
    · obtain ⟨_,source,_,reaches⟩ := reachRight d
      exact (firstExact first last).mp ⟨a,source,d,d,starts,constant _ _,reaches,rfl,ends⟩
  · rintro ⟨a,_,c,_,starts,rfl,through,rfl,ends⟩
    exact ⟨a,a,c,c,starts,rfl,through,rfl,ends⟩

/-- The analogous bound holds for the second code when every incoming history
extends to the last fragment. -/
theorem accepts_recode_both_of_second_code_cases (grammar : TwoCutGrammar First Last P Q)
    (encodeP : P → FirstCode) (encodeQ : Q → LastCode)
    (firstExact : ∀ first last, grammar.accepts (fun a b => encodeP a = encodeP b) Eq first last ↔
      grammar.accepts Eq Eq first last)
    (secondExact : ∀ first last, grammar.accepts Eq (fun c d => encodeQ c = encodeQ d) first last ↔
      grammar.accepts Eq Eq first last)
    (extendLeft : ∀ a, ∃ last c, grammar.middle a c ∧ grammar.last last c)
    (codeCases : (∀ c d, encodeQ c = encodeQ d → c = d) ∨ (∀ c d, encodeQ c = encodeQ d))
    (first : First) (last : Last) :
    grammar.accepts (fun a b => encodeP a = encodeP b) (fun c d => encodeQ c = encodeQ d) first last ↔
      grammar.accepts Eq Eq first last := by
  constructor
  · rintro ⟨a,b,c,d,starts,glueP,through,glueQ,ends⟩
    rcases codeCases with injective | constant
    · exact (firstExact first last).mp ⟨a,b,c,d,starts,glueP,through,injective _ _ glueQ,ends⟩
    · obtain ⟨_,target,reaches,_⟩ := extendLeft a
      exact (secondExact first last).mp ⟨a,a,target,d,starts,rfl,reaches,constant _ _,ends⟩
  · rintro ⟨a,_,c,_,starts,rfl,through,rfl,ends⟩
    exact ⟨a,a,c,c,starts,rfl,through,rfl,ends⟩

/-- A port type embeddable into two histories permits only injective or constant codes. -/
private theorem code_cases_of_at_most_two {Port Code : Type} (index : Port → Fin 2)
    (embedding : ∀ a b, index a = index b → a = b) (encode : Port → Code) :
    (∀ a b, encode a = encode b → a = b) ∨ (∀ a b, encode a = encode b) := by
  classical
  by_cases injective : ∀ a b, encode a = encode b → a = b
  · exact Or.inl injective
  · simp only [Classical.not_forall, not_imp] at injective
    obtain ⟨a,b,codes,different⟩ := injective
    have distinctIndices : index a ≠ index b := fun eq => different (embedding _ _ eq)
    have belongs (p : Port) : p = a ∨ p = b := by
      have oneOf (k : Fin 2) : k = index a ∨ k = index b := by
        have search : ∀ i j k : Fin 2, i ≠ j → k = i ∨ k = j := by decide
        exact search _ _ _ distinctIndices
      exact (oneOf (index p)).imp (embedding _ _) (embedding _ _)
    exact Or.inr fun p q => by
      rcases belongs p with rfl | rfl <;> rcases belongs q with rfl | rfl
      · rfl
      · exact codes
      · exact codes.symm
      · rfl

/-- A jointly spurious label pair needs at least three histories on each seam
when all the histories occur in exact contexts on both sides. -/
theorem joint_false_positive_needs_three (grammar : TwoCutGrammar First Last P Q)
    (encodeP : P → FirstCode) (encodeQ : Q → LastCode)
    (firstExact : ExactCutCode grammar.first (fun last b => ∃ c, grammar.middle b c ∧ grammar.last last c) encodeP)
    (secondExact : ExactCutCode (fun first c => ∃ b, grammar.first first b ∧ grammar.middle b c) grammar.last encodeQ)
    (reachRight : ∀ d, ∃ first b, grammar.first first b ∧ grammar.middle b d)
    (extendLeft : ∀ a, ∃ last c, grammar.middle a c ∧ grammar.last last c)
    (first : First) (last : Last)
    (spurious : grammar.accepts (fun a b => encodeP a = encodeP b) (fun c d => encodeQ c = encodeQ d) first last)
    (rejected : ¬ grammar.accepts Eq Eq first last) :
    (¬ ∃ index : P → Fin 2, ∀ a b, index a = index b → a = b) ∧
    (¬ ∃ index : Q → Fin 2, ∀ c d, index c = index d → c = d) := by
  have exactP := (grammar.exactFirst_iff encodeP).mp firstExact
  have exactQ := (grammar.exactSecond_iff encodeQ).mp secondExact
  constructor
  · rintro ⟨index, embedding⟩
    have casesP := code_cases_of_at_most_two index embedding encodeP
    exact rejected ((grammar.accepts_recode_both_of_first_code_cases encodeP encodeQ
      exactP exactQ reachRight casesP first last).mp spurious)
  · rintro ⟨index, embedding⟩
    have casesQ := code_cases_of_at_most_two index embedding encodeQ
    exact rejected ((grammar.accepts_recode_both_of_second_code_cases encodeP encodeQ
      exactP exactQ extendLeft casesQ first last).mp spurious)

end TwoCutGrammar

namespace RepeatedCutCounterexample

def first (label : Bool) (p : Fin 3) : Prop := if label then p ≠ 0 else p = 0
def last (label : Bool) (q : Fin 3) : Prop := if label then q ≠ 2 else q = 2

def grammar : TwoCutGrammar Bool Bool (Fin 3) (Fin 3) := ⟨first, Eq, last⟩

def encodeFirst (p : Fin 3) : Fin 2 := if p = 2 then 1 else 0
def encodeSecond (q : Fin 3) : Fin 2 := if q = 0 then 0 else 1

private theorem exists_fin_three {p : Fin 3 → Prop} : (∃ x, p x) ↔ p 0 ∨ p 1 ∨ p 2 :=
  Fin.exists_fin_succ.trans (or_congr_right Fin.exists_fin_two)

private theorem checkFirst :
    ∀ l r : Bool,
      (∃ a b c d : Fin 3, first l a ∧ encodeFirst a = encodeFirst b ∧ b = c ∧ c = d ∧ last r d) ↔
      (∃ a b c d : Fin 3, first l a ∧ a = b ∧ b = c ∧ c = d ∧ last r d) := by
  unfold first last encodeFirst
  intro l r
  cases l <;> cases r <;> simp [exists_fin_three] <;> decide

private theorem checkSecond :
    ∀ l r : Bool,
      (∃ a b c d : Fin 3, first l a ∧ a = b ∧ b = c ∧ encodeSecond c = encodeSecond d ∧ last r d) ↔
      (∃ a b c d : Fin 3, first l a ∧ a = b ∧ b = c ∧ c = d ∧ last r d) := by
  unfold first last encodeSecond
  intro l r
  cases l <;> cases r <;> simp [exists_fin_three] <;> decide

theorem first_exact :
    ExactCutCode grammar.first (fun label b => ∃ c, grammar.middle b c ∧ grammar.last label c) encodeFirst :=
  (grammar.exactFirst_iff encodeFirst).mpr checkFirst

theorem second_exact :
    ExactCutCode (fun label c => ∃ b, grammar.first label b ∧ grammar.middle b c) grammar.last encodeSecond :=
  (grammar.exactSecond_iff encodeSecond).mpr checkSecond

theorem all_ports_extend :
    (∀ p : Fin 3, PortSeenFromBoth grammar.first (fun label b => ∃ c, grammar.middle b c ∧ grammar.last label c) p) ∧
    (∀ q : Fin 3, PortSeenFromBoth (fun label c => ∃ b, grammar.first label b ∧ grammar.middle b c) grammar.last q) := by
  constructor
  · intro p
    refine ⟨⟨decide (p ≠ 0), ?_⟩, ⟨decide (p ≠ 2), p, rfl, ?_⟩⟩
    · by_cases h : p = 0 <;> simp [grammar, first, h]
    · by_cases h : p = 2 <;> simp [grammar, last, h]
  · intro q
    refine ⟨⟨decide (q ≠ 0), q, ?_, rfl⟩, ⟨decide (q ≠ 2), ?_⟩⟩
    · by_cases h : q = 0 <;> simp [grammar, first, h]
    · by_cases h : q = 2 <;> simp [grammar, last, h]

/-- Each seam is exact in the original contexts, but recoding both accepts an extra label pair. -/
theorem joint_false_positive :
    grammar.accepts (fun a b => encodeFirst a = encodeFirst b) (fun c d => encodeSecond c = encodeSecond d) false false ∧
      ¬ grammar.accepts Eq Eq false false := by
  refine ⟨⟨0,1,1,2,rfl,rfl,rfl,rfl,rfl⟩, ?_⟩
  rintro ⟨a,_,_,_,starts,rfl,rfl,rfl,ends⟩
  change a = 0 at starts
  change a = 2 at ends
  subst a
  exact (by decide : (0 : Fin 3) ≠ 2) ends

end RepeatedCutCounterexample

end CVLab
