import Std

namespace CVLab

/-- A typed interface relation for a word of adjacent pieces. The intermediate
    state is shared by both pieces at each cut. -/
def relationTrace {State Label : Type} (edge : Label → State → State → Prop) :
    List Label → State → State → Prop
  | [], start, finish => start = finish
  | label :: rest, start, finish => ∃ middle, edge label start middle ∧ relationTrace edge rest middle finish

theorem relationTrace_append {State Label : Type} (edge : Label → State → State → Prop)
    (left right : List Label) (start finish : State) :
    relationTrace edge (left ++ right) start finish ↔
      ∃ middle, relationTrace edge left start middle ∧ relationTrace edge right middle finish := by
  induction left generalizing start with
  | nil => simp [relationTrace]
  | cons label left ih =>
    simp only [List.cons_append,relationTrace,ih]
    constructor
    · rintro ⟨next,first,middle,segment,last⟩
      exact ⟨middle,⟨next,first,segment⟩,last⟩
    · rintro ⟨middle,⟨next,first,segment⟩,last⟩
      exact ⟨next,first,middle,segment,last⟩

theorem relationTrace_indexed {State Label : Type} (edge : Label → State → State → Prop)
    (word : List Label) (start finish : State) :
    relationTrace edge word start finish ↔ ∃ state : Nat → State,
      state 0 = start ∧ state word.length = finish ∧
      ∀ j : Fin word.length, edge word[j.val] (state j.val) (state (j.val+1)) := by
  induction word generalizing start with
  | nil =>
    change start = finish ↔ _
    constructor
    · rintro rfl
      exact ⟨fun _ => start,rfl,rfl,fun j => Fin.elim0 j⟩
    · rintro ⟨state,initial,final,_⟩
      exact initial.symm.trans final
  | cons label rest ih =>
    constructor
    · rintro ⟨middle,begin,tail⟩
      obtain ⟨state,initial,final,law⟩ := (ih middle).mp tail
      let extended : Nat → State := fun i => match i with | 0 => start | k+1 => state k
      refine ⟨extended,rfl,final,?_⟩
      rintro ⟨j,position⟩
      cases j with
      | zero => simpa only [extended,initial,List.getElem_cons_zero] using begin
      | succ k =>
        have inside : k < rest.length := by simp only [List.length_cons] at position; omega
        simpa only [extended,List.getElem_cons_succ] using law ⟨k,inside⟩
    · rintro ⟨state,initial,final,law⟩
      refine ⟨state 1,?_,(ih _).mpr ⟨fun k => state (k+1),rfl,final,?_⟩⟩
      · have first := law ⟨0,by simp⟩
        simpa only [List.getElem_cons_zero,initial] using first
      · intro j
        exact law ⟨j.val+1,by simp⟩

theorem relationTrace_reverse {State Label : Type} (edge : Label → State → State → Prop)
    (symmetric : ∀ label a b, edge label a b → edge label b a)
    {word : List Label} {start finish : State} (path : relationTrace edge word start finish) :
    relationTrace edge word.reverse finish start := by
  induction word generalizing start with
  | nil =>
    change start = finish at path
    exact path.symm
  | cons label rest ih =>
    obtain ⟨middle,first,tail⟩ := path
    rw [List.reverse_cons]
    apply (relationTrace_append edge _ _ _ _).mpr
    exact ⟨middle,ih tail,start,symmetric label _ _ first,rfl⟩

def relationAdvance {State Label : Type} (states : List State) (edge : Label → State → State → Bool)
    (pool : List State) (label : Label) : List State :=
  states.filter fun finish => pool.any fun start => edge label start finish

def relationRun {State Label : Type} (states : List State) (edge : Label → State → State → Bool)
    (pool : List State) (word : List Label) : List State :=
  word.foldl (relationAdvance states edge) pool

theorem relationRun_member {State Label : Type} (states : List State) (edge : Label → State → State → Bool)
    (complete : ∀ s, s ∈ states) (pool : List State) (word : List Label) (finish : State) :
    finish ∈ relationRun states edge pool word ↔
      ∃ start ∈ pool, relationTrace (fun label a b => edge label a b = true) word start finish := by
  induction word generalizing pool with
  | nil => simp [relationRun,relationTrace]
  | cons label rest ih =>
    change finish ∈ relationRun states edge (relationAdvance states edge pool label) rest ↔ _
    rw [ih]
    simp only [relationAdvance,List.mem_filter,complete,true_and,List.any_eq_true,relationTrace]
    constructor
    · rintro ⟨middle,⟨start,present,first⟩,tail⟩
      exact ⟨start,present,middle,first,tail⟩
    · rintro ⟨start,present,middle,first,tail⟩
      exact ⟨middle,⟨start,present,first⟩,tail⟩

end CVLab
