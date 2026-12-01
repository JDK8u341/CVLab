import CVLab.MovingBandThreeColumnCatalogue
import CVLab.QuietVerticalSignatureCount

namespace CVLab.CausalColumnSeam.ExteriorCut.MovingBand
namespace ThreeColumnSeam

def checkContext (high below : Bool) (donor context : MovingBand 2) : Bool :=
  if below then checkPair (rule high) 0 donor context else checkPair (rule high) 0 context donor

private def signature (high : Bool) (p : List Nat) : List Bool :=
  (profiles high).map (compatible (rule high) p)

private def rejects (high : Bool) : List Bool := (profiles high).map (fun _ => false)

private def localProfile (high below : Bool) (donor : MovingBand 2) : List Nat :=
  halfProfile (rule high) below (sampleHalf donor below)

def behavior (high below : Bool) (donor : MovingBand 2) : List Bool :=
  if donor.checkSeparator (rule high) 0 then signature high (localProfile high below donor) else rejects high

private theorem behavior_length (high below : Bool) (donor : MovingBand 2) :
    (behavior high below donor).length = (profiles high).length := by
  unfold behavior
  split <;> simp [rejects,signature]

theorem behavior_read (high below : Bool) (a b : MovingBand 2)
    (i : Nat) (inside : i < (profiles high).length)
    (quiet : b.checkSeparator (rule high) 0 = true)
    (matched : (profiles high)[i] = localProfile high (!below) b) :
    (behavior high below a)[i]'(by rw [behavior_length]; exact inside) = checkContext high below a b := by
  by_cases first : a.checkSeparator (rule high) 0 = true
  · have hit : (behavior high below a)[i]'(by rw [behavior_length]; exact inside) =
        compatible (rule high) (localProfile high below a) (localProfile high (!below) b) := by
      simp only [behavior,first,if_true,signature,List.getElem_map,matched]
    rw [hit]
    cases below with
    | false =>
      simp only [checkContext,Bool.false_eq_true,if_false,lookupCompatibility (rule high) (supported high),
        first,quiet,Bool.true_and,Bool.not_false,localProfile]
      exact compatible_comm ..
    | true =>
      simp only [checkContext,if_true,lookupCompatibility (rule high) (supported high),first,quiet,
        Bool.true_and,Bool.not_true,localProfile]
  · have fail : a.checkSeparator (rule high) 0 = false := Bool.eq_false_iff.mpr first
    have dead : (behavior high below a)[i]'(by rw [behavior_length]; exact inside) = false := by
      simp only [behavior,fail,Bool.false_eq_true,if_false,rejects,List.getElem_map]
    rw [dead]
    cases below <;> simp [checkContext,checkPair,fail]

theorem behavior_iff (high below : Bool) (a b : MovingBand 2) :
    behavior high below a = behavior high below b ↔
      ∀ context, checkContext high below a context = checkContext high below b context := by
  constructor
  · intro same context
    by_cases quiet : context.checkSeparator (rule high) 0 = true
    · have known := catalogue_complete high (!below) (sampleHalf context (!below))
      obtain ⟨i,inside,atIndex⟩ := List.mem_iff_getElem.mp known
      have ra := behavior_read high below a context i inside quiet atIndex
      have rb := behavior_read high below b context i inside quiet atIndex
      exact ra.symm.trans (by rw [← rb]; congr)
    · have refused : context.checkSeparator (rule high) 0 = false := Bool.eq_false_iff.mpr quiet
      cases below <;> simp [checkContext,checkPair,refused]
  · intro same
    apply List.ext_getElem
    · rw [behavior_length,behavior_length]
    · intro i ha hb
      have inside : i < (profiles high).length := by rwa [behavior_length] at ha
      obtain ⟨test,quiet,reading⟩ := profile_realizable high (!below) (profiles high)[i] (List.getElem_mem inside)
      rw [behavior_read high below a test i inside quiet reading.symm,
        behavior_read high below b test i inside quiet reading.symm]
      exact same test

private def compileBehaviors (high : Bool) : List (List Bool) :=
  (rejects high :: (profiles high).map (signature high)).eraseDups

private def lifeBehaviors : List (List Bool) := compileBehaviors false

private def highLifeBehaviors : List (List Bool) := compileBehaviors true

def behaviors (high : Bool) : List (List Bool) :=
  if high then highLifeBehaviors else lifeBehaviors

private theorem behaviors_exact (high : Bool) : behaviors high = compileBehaviors high := by
  cases high <;> rfl

private theorem behaviors_mem (high : Bool) (code : List Bool) :
    code ∈ behaviors high ↔ code = rejects high ∨ ∃ p ∈ profiles high, signature high p = code := by
  simp only [behaviors_exact,compileBehaviors,List.eraseDups,eraseDupsLoop_member,List.not_mem_nil,or_false,List.mem_cons,List.mem_map]

private theorem behaviors_nodup (high : Bool) : (behaviors high).Nodup := by
  rw [behaviors_exact]
  exact eraseDupsLoop_distinct _ [] List.Pairwise.nil

theorem behavior_mem (high below : Bool) (donor : MovingBand 2) :
    behavior high below donor ∈ behaviors high := by
  apply (behaviors_mem high _).mpr
  unfold behavior
  split
  · exact .inr ⟨_,catalogue_complete high below _,rfl⟩
  · exact .inl rfl

private theorem behavior_realizable (high below : Bool) (code : List Bool) (known : code ∈ behaviors high) :
    ∃ donor : MovingBand 2, behavior high below donor = code := by
  rcases (behaviors_mem high code).mp known with rfl|⟨p,present,rfl⟩
  · let live : MovingBand 2 := fun _ _ => true
    have fail : live.checkSeparator (rule high) 0 = false := by
      apply Bool.eq_false_iff.mpr
      intro checked
      have dead := (checkSeparator_exact (rule high) (supported high) live 0).mp checked 0 0
      contradiction
    exact ⟨live,by simp [behavior,fail]⟩
  · obtain ⟨donor,quiet,profile⟩ := profile_realizable high below p present
    exact ⟨donor,by simp only [behavior,quiet,if_true,localProfile,profile]⟩

private theorem get_idxOf {α : Type} [BEq α] [LawfulBEq α] (xs : List α) (x : α)
    (found : x ∈ xs) : xs[xs.idxOf x]? = some x := by
  induction xs with
  | nil => simp at found
  | cons first rest prior =>
    by_cases matchHead : first = x
    · subst first
      simp
    · have mem : x ∈ rest := (List.mem_cons.mp found).resolve_left (Ne.symm matchHead)
      simpa only [List.idxOf_cons,beq_eq_false_iff_ne.mpr matchHead,Bool.false_eq_true,if_false,
        List.getElem?_cons_succ] using prior mem

def codeCount (high : Bool) : Nat := (behaviors high).length

def encode (high below : Bool) (donor : MovingBand 2) : Fin (codeCount high) :=
  ⟨(behaviors high).idxOf (behavior high below donor),List.idxOf_lt_length (behavior_mem high below donor)⟩

def decode (high below : Bool) (code : Fin (codeCount high)) (context : MovingBand 2) : Bool :=
  if context.checkSeparator (rule high) 0 then
    ((behaviors high)[code.val]'code.isLt)[(profiles high).idxOf (localProfile high (!below) context)]?.getD false
  else false

theorem decode_exact (high below : Bool) (a b : MovingBand 2) :
    decode high below (encode high below a) b = checkContext high below a b := by
  by_cases quiet : b.checkSeparator (rule high) 0 = true
  · have own := get_idxOf (behaviors high) (behavior high below a) (behavior_mem high below a)
    have known := catalogue_complete high (!below) (sampleHalf b (!below))
    let i := (profiles high).idxOf (localProfile high (!below) b)
    have inside : i < (profiles high).length := List.idxOf_lt_length known
    have matching := get_idxOf (profiles high) (localProfile high (!below) b) known
    change (profiles high)[i]? = some (localProfile high (!below) b) at matching
    rw [List.getElem?_eq_getElem inside] at matching
    unfold decode encode
    rw [if_pos quiet]
    have restored : (behaviors high)[(behaviors high).idxOf (behavior high below a)]'
        (List.idxOf_lt_length (behavior_mem high below a)) = behavior high below a := by
      rw [List.getElem?_eq_getElem (List.idxOf_lt_length (behavior_mem high below a))] at own
      exact Option.some.inj own
    simp only [Fin.val_mk,restored]
    rw [List.getElem?_eq_getElem (by rw [behavior_length]; exact inside)]
    exact behavior_read high below a b i inside quiet (Option.some.inj matching)
  · have no : b.checkSeparator (rule high) 0 = false := Bool.eq_false_iff.mpr quiet
    cases below <;> simp [decode,checkContext,checkPair,no]

theorem codeCount_exact (high : Bool) : codeCount high = if high then 31 else 30 := by
  cases high <;> decide +kernel

theorem code_capacity (high below : Bool) (classes : Nat) :
    (∃ (code : MovingBand 2 → Fin classes) (test : Fin classes → MovingBand 2 → Bool),
      ∀ donor context, test (code donor) context = checkContext high below donor context) ↔
      (if high then 31 else 30) ≤ classes := by
  rw [← codeCount_exact]
  constructor
  · rintro ⟨code,test,law⟩
    classical
    let realize (c : Fin (codeCount high)) : MovingBand 2 :=
      Classical.choose (behavior_realizable high below ((behaviors high)[c.val]'c.isLt) (List.getElem_mem c.isLt))
    have realizes (c : Fin (codeCount high)) :
        behavior high below (realize c) = (behaviors high)[c.val]'c.isLt :=
      Classical.choose_spec (behavior_realizable high below _ (List.getElem_mem c.isLt))
    let labels := (List.finRange (codeCount high)).map (code ∘ realize)
    have unique : labels.Nodup := by
      apply List.pairwise_map.mpr
      refine (finRange_distinct _).imp (fun {i j} differs equal => differs ?_)
      have decoded := (behavior_iff high below (realize i) (realize j)).mpr (fun c => by
        rw [← law,← law]
        exact congrArg (test · c) equal)
      have rows : (behaviors high)[i.val]'i.isLt = (behaviors high)[j.val]'j.isLt :=
        (realizes i).symm.trans (decoded.trans (realizes j))
      apply Fin.ext
      have separate := List.pairwise_iff_getElem.mp (behaviors_nodup high)
      rcases Nat.lt_trichotomy i.val j.val with before|equal|after
      · exact False.elim (separate i.val j.val i.isLt j.isLt before rows)
      · exact equal
      · exact False.elim (separate j.val i.val j.isLt i.isLt after rows.symm)
    have enough := nodup_length_of_subset labels (List.finRange classes) unique (fun label _ => mem_finRange label)
    simpa only [labels,List.length_map,List.length_finRange] using enough
  · intro room
    let code (donor : MovingBand 2) : Fin classes := (encode high below donor).castLE room
    let test (key : Fin classes) (context : MovingBand 2) : Bool :=
      if fits : key.val < codeCount high then decode high below ⟨key.val,fits⟩ context else false
    refine ⟨code,test,fun donor context => ?_⟩
    have bound := (encode high below donor).isLt
    unfold code test
    rw [dif_pos (by exact bound)]
    exact decode_exact high below donor context

end ThreeColumnSeam
end CVLab.CausalColumnSeam.ExteriorCut.MovingBand
