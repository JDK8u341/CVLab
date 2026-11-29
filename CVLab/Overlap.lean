import CVLab.Paths

namespace CVLab

universe u

def overlap {Symbol : Type u} (valid : Symbol → Symbol → Symbol → Prop)
    (source target : Symbol × Symbol) : Prop :=
  source.2 = target.1 ∧ valid source.1 source.2 target.2

def validWord {Symbol : Type u} (valid : Symbol → Symbol → Symbol → Prop) :
    Symbol × Symbol → List Symbol → Symbol × Symbol → Prop
  | source, [], target => source = target
  | source, next :: tail, target =>
    valid source.1 source.2 next ∧ validWord valid (source.2, next) tail target

def pathWord {Symbol : Type u} {valid : Symbol → Symbol → Symbol → Prop} :
    {source target : Symbol × Symbol} → Path (overlap valid) source target → List Symbol
  | _, _, .empty _ => []
  | _, _, @Path.prepend _ _ _ middle _ _ tail => middle.2 :: pathWord tail

theorem pathWord_valid {Symbol : Type u} {valid : Symbol → Symbol → Symbol → Prop}
    {source target : Symbol × Symbol} (path : Path (overlap valid) source target) :
    validWord valid source (pathWord path) target := by
  induction path with
  | empty => rfl
  | @prepend source middle target link tail ih =>
    have middleEq : (source.2, middle.2) = middle := Prod.ext link.1 rfl
    change valid source.1 source.2 middle.2 ∧ validWord valid (source.2, middle.2) (pathWord tail) target
    refine ⟨link.2, ?_⟩
    rwa [middleEq]

theorem validWord_has_path {Symbol : Type u} {valid : Symbol → Symbol → Symbol → Prop}
    {source target : Symbol × Symbol} (word : List Symbol)
    (checks : validWord valid source word target) :
    ∃ path : Path (overlap valid) source target, pathWord path = word := by
  induction word generalizing source with
  | nil =>
    change source = target at checks
    subst target
    exact ⟨.empty source, rfl⟩
  | cons next tail ih =>
    obtain ⟨suffix, wordEq⟩ := ih checks.2
    have link : overlap valid source (source.2, next) := ⟨rfl, checks.1⟩
    refine ⟨.prepend link suffix, ?_⟩
    change next :: pathWord suffix = next :: tail
    rw [wordEq]

theorem word_path_iff {Symbol : Type u} {valid : Symbol → Symbol → Symbol → Prop}
    {source target : Symbol × Symbol} (word : List Symbol) :
    validWord valid source word target ↔
      ∃ path : Path (overlap valid) source target, pathWord path = word := by
  constructor
  · exact validWord_has_path word
  · rintro ⟨path, rfl⟩
    exact pathWord_valid path

end CVLab
