import CVLab.OneColumnTwoStepLocal
import CVLab.LocalDfaCode

namespace CVLab.CausalColumnSeam.ExteriorCut.OneColumnTwoStep

abbrev Tail := Fin 16
abbrev Mask := BitVec 16
abbrev State := Fin 30

def source (word : Window) : Tail := ⟨word.toNat % 16,by omega⟩

def target (word : Window) : Tail := ⟨word.toNat / 2,by have := word.isLt; omega⟩

def extend (tail : Tail) (top : Bool) : Window :=
  BitVec.ofNat 5 (tail.val + if top then 16 else 0)

private def prepend (tail : Tail) (bottom : Bool) : Window :=
  BitVec.ofNat 5 (2*tail.val + if bottom then 1 else 0)

theorem source_extend (tail : Tail) (top : Bool) : source (extend tail top) = tail := by
  revert tail top
  decide +kernel

theorem extend_source (word : Window) : extend (source word) (word.getLsbD 4) = word := by
  revert word
  decide +kernel

private theorem target_prepend (tail : Tail) (bottom : Bool) : target (prepend tail bottom) = tail := by
  revert tail bottom
  decide +kernel

private theorem prepend_target (word : Window) : prepend (target word) (word.getLsbD 0) = word := by
  revert word
  decide +kernel

def maskStepBy (mask : Mask) (allowed : Window → Bool) : Mask :=
  let fits := fun word => mask.getLsbD (source word).val && allowed word
  pack (fun dst => fits (prepend dst false) || fits (prepend dst true))

theorem maskStepBy_exact (mask : Mask) (allowed : Window → Bool) (dst : Tail) :
    (maskStepBy mask allowed).getLsbD dst.val = true ↔
      ∃ word : Window, mask.getLsbD (source word).val = true ∧ allowed word = true ∧ target word = dst := by
  have unfolded := congrFun (bits_pack (fun j : Tail =>
    (mask.getLsbD (source (prepend j false)).val && allowed (prepend j false)) ||
    (mask.getLsbD (source (prepend j true)).val && allowed (prepend j true)))) dst
  change (maskStepBy mask allowed).getLsbD dst.val = _ at unfolded
  rw [unfolded]
  simp only [Bool.or_eq_true,Bool.and_eq_true]
  constructor
  · rintro (⟨present,same⟩|⟨present,same⟩)
    · exact ⟨prepend dst false,present,same,target_prepend _ _⟩
    · exact ⟨prepend dst true,present,same,target_prepend _ _⟩
  · rintro ⟨word,present,same,rfl⟩
    have recovered := prepend_target word
    cases status : word.getLsbD 0 <;> rw [status] at recovered
    · rw [recovered]
      exact Or.inl ⟨present,same⟩
    · rw [recovered]
      exact Or.inr ⟨present,same⟩

def maskStep (mask : Mask) (tag : Label) : Mask :=
  maskStepBy mask (fun word => label word == tag)

theorem maskStep_exact (mask : Mask) (tag : Label) (dst : Tail) :
    (maskStep mask tag).getLsbD dst.val = true ↔
      ∃ word : Window, mask.getLsbD (source word).val = true ∧ label word = tag ∧ target word = dst := by
  simpa only [maskStep,beq_iff_eq] using maskStepBy_exact mask (fun word => label word == tag) dst

/-- Index 0 is rejection. Index 1 starts with all four-row suffixes. -/
def stateMask (state : State) : Mask :=
  (#v[0,65535,1,3,2,532,516,40,8,16,32,8256,10304,128,4352,256,5120,1024,2048,16384,32768,528,4096,512,4,2112,64,8192,20,10240] : Vector Mask 30)[state.val]

private def transitions : Vector (Vector State 22) 30 := #v[
  #v[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #v[2,3,4,5,6,7,8,9,10,11,12,13,13,14,15,16,17,18,19,19,20,20],
  #v[2,0,0,0,0,0,0,0,0,0,0,0,0,15,0,0,0,0,0,0,0,0],
  #v[2,2,0,0,0,0,0,0,0,0,0,0,0,15,15,0,0,0,0,0,0,0],
  #v[0,2,0,0,0,0,0,0,0,0,0,0,0,0,15,0,0,0,0,0,0,0],
  #v[0,0,4,5,0,0,0,0,0,0,0,0,0,0,0,16,0,0,0,0,0,0],
  #v[0,0,4,21,0,0,0,0,0,0,0,0,0,0,0,22,0,0,0,0,0,0],
  #v[0,4,0,0,6,0,0,0,0,0,0,0,0,0,0,0,17,0,0,0,0,0],
  #v[0,4,0,0,23,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #v[0,0,0,24,0,0,0,0,0,0,0,0,0,0,0,17,0,0,0,0,0,0],
  #v[0,0,0,0,24,0,0,0,0,0,0,0,0,0,0,0,17,0,0,0,0,0],
  #v[0,0,0,0,0,8,0,0,0,0,25,0,0,0,0,0,0,0,0,19,0,0],
  #v[0,0,0,0,0,7,0,0,0,0,12,0,0,0,0,0,0,0,0,19,0,0],
  #v[0,0,0,0,0,0,8,0,0,0,0,0,0,0,0,0,0,18,0,0,0,0],
  #v[0,0,0,0,0,0,0,9,0,26,0,0,0,22,0,0,0,0,19,0,0,0],
  #v[0,0,0,0,0,0,0,9,0,0,0,0,0,22,0,0,0,0,0,0,0,0],
  #v[0,0,0,0,0,0,0,0,10,11,0,0,0,0,0,0,0,0,19,0,0,0],
  #v[0,0,0,0,0,0,0,0,10,27,0,0,0,0,0,0,0,0,0,0,0,0],
  #v[0,0,0,0,0,10,0,0,0,0,27,0,0,0,0,0,0,0,0,0,0,0],
  #v[0,0,0,0,0,0,0,0,0,0,0,13,0,0,0,0,0,0,0,0,20,0],
  #v[0,0,0,0,0,0,0,0,0,0,0,0,13,0,0,0,0,0,0,0,0,20],
  #v[0,0,0,28,0,0,0,0,0,0,0,0,0,0,0,16,0,0,0,0,0,0],
  #v[0,0,0,0,0,0,0,0,0,26,0,0,0,0,0,0,0,0,19,0,0,0],
  #v[0,0,0,9,0,0,0,0,0,0,0,0,0,0,0,22,0,0,0,0,0,0],
  #v[0,0,4,23,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #v[0,0,0,0,0,7,0,0,0,0,29,0,0,0,0,0,0,0,0,0,0,0],
  #v[0,0,0,0,0,8,0,0,0,0,18,0,0,0,0,0,0,0,0,0,0,0],
  #v[0,0,0,0,0,0,0,0,0,0,26,0,0,0,0,0,0,0,0,19,0,0],
  #v[0,0,4,6,0,0,0,0,0,0,0,0,0,0,0,17,0,0,0,0,0,0],
  #v[0,0,0,0,0,10,0,0,0,0,11,0,0,0,0,0,0,0,0,19,0,0]]

def machine : LocalDfaCode.Machine 30 22 where
  next := fun state tag => transitions[state.val][tag.val]
  final := fun state => state != 0

def start : State := 1

set_option maxRecDepth 7000 in
set_option maxHeartbeats 0 in
private theorem transitionBatch0 : ∀ (offset : Fin 10) (tag : Label),
    stateMask (machine.next ⟨offset.val,by have := offset.isLt; omega⟩ tag) =
      maskStep (stateMask ⟨offset.val,by have := offset.isLt; omega⟩) tag := by
  decide +kernel

set_option maxRecDepth 7000 in
set_option maxHeartbeats 0 in
private theorem transitionBatch10 : ∀ (offset : Fin 10) (tag : Label),
    stateMask (machine.next ⟨10+offset.val,by have := offset.isLt; omega⟩ tag) =
      maskStep (stateMask ⟨10+offset.val,by have := offset.isLt; omega⟩) tag := by
  decide +kernel

set_option maxRecDepth 7000 in
set_option maxHeartbeats 0 in
private theorem transitionBatch20 : ∀ (offset : Fin 10) (tag : Label),
    stateMask (machine.next ⟨20+offset.val,by have := offset.isLt; omega⟩ tag) =
      maskStep (stateMask ⟨20+offset.val,by have := offset.isLt; omega⟩) tag := by
  decide +kernel

theorem transition_exact (state : State) (tag : Label) :
    stateMask (machine.next state tag) = maskStep (stateMask state) tag := by
  have bound := state.isLt
  by_cases first : state.val < 10
  · exact transitionBatch0 ⟨state.val,first⟩ tag
  · by_cases second : state.val < 20
    · have addr : state = ⟨10+(state.val-10),by omega⟩ := Fin.ext (by simp only; omega)
      rw [addr]
      exact transitionBatch10 ⟨state.val-10,by omega⟩ tag
    · have addr : state = ⟨20+(state.val-20),by omega⟩ := Fin.ext (by simp only; omega)
      rw [addr]
      exact transitionBatch20 ⟨state.val-20,by omega⟩ tag

private def finalWitness (state : State) : Tail :=
  (#v[0,0,0,0,1,2,2,3,3,4,5,6,6,7,8,8,10,10,11,14,15,4,12,9,2,6,6,13,2,11] : Vector Tail 30)[state.val]

private theorem finalWitness_fits (state : State) :
    machine.final state = true → (stateMask state).getLsbD (finalWitness state).val = true := by
  revert state
  decide +kernel

theorem final_exact (state : State) :
    machine.final state = true ↔ ∃ tail : Tail, (stateMask state).getLsbD tail.val = true := by
  constructor
  · intro accepts
    exact ⟨finalWitness state,finalWitness_fits state accepts⟩
  · rintro ⟨tail,fits⟩
    have distinct : state ≠ 0 := by
      intro zero
      subst state
      simp [stateMask] at fits
    simpa [machine] using distinct

theorem start_full (tail : Tail) : (stateMask start).getLsbD tail.val = true := by
  revert tail
  decide +kernel

/-- Trace a four-row suffix followed by fresh west bits. -/
def trace : (height : Nat) → Tail → (Fin height → Bool) → LocalDfaCode.Word 22 height
  | 0, _, _ => Fin.elim0
  | height+1, tail, fresh =>
    let word := extend tail (fresh 0)
    Fin.cases (label word) (trace height (target word) (fun j => fresh j.succ))

theorem accepts_iff_history (height : Nat) (state : State) (tags : LocalDfaCode.Word 22 height) :
    machine.accepts height state tags = true ↔
      ∃ (tail : Tail) (fresh : Fin height → Bool),
        (stateMask state).getLsbD tail.val = true ∧ trace height tail fresh = tags := by
  induction height generalizing state with
  | zero =>
    change machine.final state = true ↔ _
    rw [final_exact]
    constructor
    · rintro ⟨tail,fits⟩
      exact ⟨tail,Fin.elim0,fits,funext fun j => Fin.elim0 j⟩
    · rintro ⟨tail,_,fits,_⟩
      exact ⟨tail,fits⟩
  | succ height prior =>
    rw [LocalDfaCode.Machine.accepts,prior]
    constructor
    · rintro ⟨dst,fresh,reached,continued⟩
      rw [transition_exact,maskStep_exact] at reached
      obtain ⟨word,present,tag,rfl⟩ := reached
      refine ⟨source word,Fin.cases (word.getLsbD 4) fresh,present,?_⟩
      funext j
      cases j using Fin.cases with
      | zero => simpa only [trace,Fin.cases_zero,extend_source] using tag
      | succ j =>
        simp only [trace,Fin.cases_succ,Fin.cases_zero,extend_source]
        exact congrFun continued j
    · rintro ⟨tail,fresh,present,observed⟩
      let word := extend tail (fresh 0)
      refine ⟨target word,fun j => fresh j.succ,?_,?_⟩
      · rw [transition_exact,maskStep_exact]
        refine ⟨word,by simpa only [word,source_extend] using present,?_,rfl⟩
        simpa only [trace,Fin.cases_zero] using congrFun observed 0
      · funext j
        simpa only [trace,Fin.cases_succ] using congrFun observed j.succ

end CVLab.CausalColumnSeam.ExteriorCut.OneColumnTwoStep
