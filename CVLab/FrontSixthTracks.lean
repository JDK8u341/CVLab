import CVLab.FrontSixthResetSchema
import CVLab.FrontSixthAllAges

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Dense

open Reset (allowed bases)

/-- A flash track contains the possible indices of the last visible
    four-age window, at one fixed tail, suffix and normalized endpoint. -/
inductive Track where
  | run
  | tip
  | dark
  | flash (h k : Fin 7) (a : Nat)
  deriving DecidableEq, Inhabited, Repr

def tracks : List Track :=
  [.run,.tip,.dark] ++ (List.finRange 7).flatMap fun h =>
    (List.finRange 7).flatMap fun k =>
      if k.val ≤ h.val then (bases h).map (Track.flash h k) else []

def size (width : Nat) : Track → Nat
  | .run => 1+(width-7)
  | .tip => let n := min width 7; n*(n+1)/2
  | .dark => if 8 ≤ width then 7 else 0
  | .flash h _ a => (width+6-h.val-a)/8

def count (width : Nat) := (tracks.map (size width)).sum

theorem tracks_length : tracks.length = 125 := by decide +kernel
theorem tracks_distinct : tracks.Nodup := by decide +kernel

theorem flash_mem (h k : Fin 7) (a : Nat) :
    Track.flash h k a ∈ tracks ↔ k.val ≤ h.val ∧ allowed h a := by
  simp only [tracks,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
    reduceCtorEq,false_or,List.mem_flatMap,List.mem_map]
  constructor
  · rintro ⟨x,_,y,_,found⟩
    split at found
    · obtain ⟨z,mem,same⟩ := List.mem_map.mp found
      cases same
      exact ⟨by assumption,mem⟩
    · contradiction
  · rintro ⟨le,mem⟩
    exact ⟨h,mem_finRange _,k,mem_finRange _,by rw [if_pos le];exact List.mem_map.mpr ⟨a,mem,rfl⟩⟩

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Dense
