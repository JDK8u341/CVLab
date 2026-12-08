import CVLab.FrontSixthHistoryExamples
import CVLab.FrontFifthCatalog

namespace CVLab.FrontSixth.History

open PeriodicColumns PeriodicColumns.PackedSixthStrip
open FrontFifth.History (EarlyRun ShortCode phaseOf baseAge blankFuture)

abbrev Signature := Fin 7 × Vector Response 7

def blank : Response := (FrontFifth.blank,false)

def candidates : List ShortCode :=
  (List.finRange 7).flatMap fun count =>
    ⟨count,none⟩ :: (List.finRange (7-count.val)).flatMap fun right =>
      (List.finRange 15).map fun left => ⟨count,some (left,right)⟩

theorem candidates_complete (code : ShortCode) : code ∈ candidates := by
  obtain ⟨count,run⟩ := code
  apply List.mem_flatMap.mpr
  refine ⟨count,mem_finRange count,?_⟩
  cases run with
  | none => exact List.mem_cons_self
  | some pair =>
    obtain ⟨left,right⟩ := pair
    apply List.mem_cons_of_mem
    exact List.mem_flatMap.mpr ⟨right,mem_finRange right,List.mem_map.mpr ⟨left,mem_finRange left,rfl⟩⟩

def key (high : Bool) (t : Nat) (code : ShortCode) : Signature :=
  let values := signature high t code.2
  (code.1,Vector.ofFn fun i => if h : i.val < 7-code.1.val then values[i.val] else blank)

theorem key_at (high : Bool) (t : Nat) (code : ShortCode) (i : Nat) (within : i < 7-code.1.val) :
    (key high t code).2[i]'(by omega) = (signature high t code.2)[i] := by
  simp only [key,Vector.getElem_ofFn,dif_pos within]

theorem key_reduce (high : Bool) {t : Nat} (late : 28 ≤ t) (code : ShortCode) :
    key high t code = key high (baseAge (phaseOf t)) code := by
  unfold key
  rw [signature_reduce high late]
  rfl

def replayWidth (high : Bool) (phase : Fin 4) (width : Fin 21) : PackedSixth 96 :=
  let age := baseAge phase
  paddedReplay high 96 (2*age-21+width.val) 10 age

def rows (high : Bool) (phase : Fin 4) : Vector (PackedSixth 96) 21 :=
  Vector.ofFn (replayWidth high phase)

private def widthIndex {count : Fin 7} (left : Fin 15) (right : Fin (7-count.val)) : Fin 21 :=
  ⟨14+right.val-left.val,by have := left.isLt; have := right.isLt; omega⟩

def packedKey (phase : Fin 4) (lookup : Fin 21 → PackedSixth 96) : ShortCode → Signature
  | ⟨count,none⟩ => (count,Vector.replicate 7 blank)
  | ⟨count,some (left,right)⟩ =>
    let board := lookup (widthIndex left right)
    (count,Vector.ofFn fun i => if i.val < 7-count.val then
      let column := board.read (10+baseAge phase+i.val-left.val)
      (FrontFifth.readColumn column.outer,column.sixth)
    else blank)

theorem packedKey_exact (high : Bool) (phase : Fin 4) (lookup : Fin 21 → PackedSixth 96)
    (correct : ∀ w, lookup w = replayWidth high phase w) (code : ShortCode) :
    packedKey phase lookup code = key high (baseAge phase) code := by
  obtain ⟨count,run⟩ := code
  cases run with
  | none =>
    refine Prod.ext rfl ?_
    apply Vector.ext
    intro i within
    simp [packedKey,key,signature,FrontFifth.History.readRun,earlyBit,blank]
  | some pair =>
    obtain ⟨left,right⟩ := pair
    let age := baseAge phase
    have lo : 28 ≤ age := by dsimp [age,baseAge]; omega
    have hi : age ≤ 31 := by have := phase.isLt; dsimp [age,baseAge]; omega
    have width : 2*age-21+(widthIndex left right).val = 2*age-7+right.val-left.val := by
      have := left.isLt
      have := right.isLt
      dsimp [widthIndex]
      omega
    refine Prod.ext rfl ?_
    apply Vector.ext
    intro i within
    by_cases active : i < 7-count.val
    · let j : Fin (7-count.val) := ⟨i,active⟩
      rw [key_at high (baseAge phase) ⟨count,some (left,right)⟩ i active]
      simp only [packedKey,correct,replayWidth,Vector.getElem_ofFn,if_pos active]
      change (FrontFifth.readColumn ((paddedReplay high 96 (2*age-21+(widthIndex left right).val) 10 age).read
        (10+age+j.val-left.val)).outer,
        ((paddedReplay high 96 (2*age-21+(widthIndex left right).val) 10 age).read
        (10+age+j.val-left.val)).sixth) = (signature high age (some (left,right)))[j.val]
      rw [width]
      exact (signature_packed high age lo hi count left right j).symm
    · simp only [packedKey,key,Vector.getElem_ofFn,if_neg active,dif_neg active]

/-- Each phase replays 21 widths. All 427 endpoint candidates share those rows. -/
def catalog (high : Bool) (phase : Fin 4) : List Signature :=
  let packed := rows high phase
  (candidates.map (packedKey phase (fun w => packed[w.val]))).eraseDups

theorem catalog_member (high : Bool) (phase : Fin 4) (name : Signature) :
    name ∈ catalog high phase ↔ ∃ c : ShortCode, key high (baseAge phase) c = name := by
  have lookupExact (w : Fin 21) : (rows high phase)[w.val] = replayWidth high phase w := by
    simp only [rows,Vector.getElem_ofFn]
  simp only [catalog,List.eraseDups,eraseDupsLoop_member,List.not_mem_nil,or_false,List.mem_map,
    packedKey_exact high phase _ lookupExact]
  exact ⟨fun ⟨c,_,eq⟩ => ⟨c,eq⟩,fun ⟨c,eq⟩ => ⟨c,candidates_complete c,eq⟩⟩

def shortCount (high : Bool) (phase : Fin 4) : Nat :=
  if high then (#v[63,76,66,54] : Vector Nat 4)[phase.val]
  else (#v[66,84,98,86] : Vector Nat 4)[phase.val]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem catalog_size (high : Bool) (phase : Fin 4) :
    (catalog high phase).length = shortCount high phase := by
  have val := phase.isLt
  have options : phase.val = 0 ∨ phase.val = 1 ∨ phase.val = 2 ∨ phase.val = 3 := by omega
  rcases options with h | h | h | h
  · have eq : phase = 0 := Fin.ext h
    subst phase
    cases high <;> decide +kernel
  · have eq : phase = 1 := Fin.ext h
    subst phase
    cases high <;> decide +kernel
  · have eq : phase = 2 := Fin.ext h
    subst phase
    cases high <;> decide +kernel
  · have eq : phase = 3 := Fin.ext h
    subst phase
    cases high <;> decide +kernel

theorem catalog_distinct (high : Bool) (phase : Fin 4) : (catalog high phase).Nodup :=
  eraseDupsLoop_distinct _ [] List.Pairwise.nil

end CVLab.FrontSixth.History
