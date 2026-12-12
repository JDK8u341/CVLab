import CVLab.FrontSixthThreeBits

set_option Elab.async false

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Reset.Probe

open FrontFifth.History (ShortCode baseAge)

/-- Fixed rule/phase choices in order: Life 1, 2, 3 and HighLife 1, 2.
    Offsets and physical lines are both numbered from zero. -/
structure Point where
  slot : Fin 5
  offset : Fin 7
  line : Fin 6
  deriving DecidableEq

def rule (j : Fin 5) : Bool := decide (3 ≤ j.val)

def phase (j : Fin 5) : Fin 4 := ⟨j.val%3+1, by omega⟩

def bit (w : Bool → Fin 4 → Vector Response 7) (p : Point) : Bool :=
  let x := (w (rule p.slot) (phase p.slot))[p.offset.val]
  (#v[x.1.1.1.1.1,x.1.1.1.1.2,x.1.1.1.2,x.1.1.2,x.1.2,x.2] : Vector Bool 6)[p.line.val]

structure Source where
  h : Fin 7
  a : Nat
  deriving DecidableEq

def dark : Source := ⟨0,0⟩

theorem dark_eq : window dark.h dark.a = signal 0 15 := by
  funext rule r
  change signal 0 (119+2*r.val-0) rule r = _
  rw [signal,signal,output_cap ⟨0,0⟩ (119+2*r.val-0) 15 (by omega)]

/-- The 36 canonical windows and the dark window. -/
def Valid (s : Source) : Prop := s = dark ∨ allowed s.h s.a

def read (s : Source) (p : Point) : Bool := bit (window s.h s.a) p

/-- Fixed nonadaptive coordinates, chosen independently of the source. -/
def Separates (tests : List Point) : Prop :=
  ∀ s t : Source, Valid s → Valid t → (∀ p ∈ tests, read s p = read t p) → s = t

private def cases12 : Vector (Source × Source) 12 :=
  #v[(⟨4,116⟩,⟨5,109⟩), (⟨5,118⟩,dark), (⟨5,118⟩,⟨5,120⟩),
     (⟨4,116⟩,dark), (⟨4,115⟩,dark), (⟨4,109⟩,dark),
     (⟨3,109⟩,dark), (⟨2,109⟩,dark), (⟨1,109⟩,dark),
     (⟨0,109⟩,dark), (⟨4,109⟩,⟨5,111⟩), (⟨1,118⟩,⟨1,120⟩)]

private def left (i : Fin 12) := cases12[i.val].1
private def right (i : Fin 12) := cases12[i.val].2

private theorem valid_pair (i : Fin 12) : Valid (left i) ∧ Valid (right i) ∧ left i ≠ right i := by
  unfold Valid
  revert i
  decide +kernel

/-- Each distinguishing bit must belong to its witness pair's bucket.
    Coordinates that distinguish none of the pairs can belong to any bucket. -/
private def owner (p : Point) : Nat :=
  if p.line.val = 5 ∧ p.offset.val = 0 then p.slot.val
  else if p.line.val = 5 ∧ (p.slot.val = 0 ∨ p.slot.val = 3) then 4+p.offset.val
  else if (p.line.val = 4 ∧ p.offset.val ≤ 1) ∨
      (p.line.val = 5 ∧ p.offset.val = 1 ∧ 2 ≤ p.slot.val) then 10
  else 11

private def replay (rule : Bool) (r : Fin 4) (code : ShortCode) : Signature :=
  packedKey r (fun w => (rows rule r)[w.val]) code

private theorem replay_eq (rule : Bool) (r : Fin 4) (code : ShortCode) :
    replay rule r code = key rule (baseAge r) code :=
  packedKey_exact rule r _ (fun w => by simp only [rows,Vector.getElem_ofFn]) code

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem support (i : Fin 12) (j : Fin 5) (o : Fin 7) (l : Fin 6) :
    read (left i) ⟨j,o,l⟩ ≠ read (right i) ⟨j,o,l⟩ → owner ⟨j,o,l⟩ = i.val := by
  simp only [read,bit,window,signal,← replay_eq]
  have options : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by revert j; decide
  rcases options with rfl|rfl|rfl|rfl|rfl <;> revert i o l <;> decide +kernel

private theorem covered (tests : List Point) (sep : Separates tests) (i : Fin 12) :
    i.val ∈ tests.map owner := by
  obtain ⟨a,b,apart⟩ := valid_pair i
  apply Classical.byContradiction
  intro missing
  apply apart
  apply sep _ _ a b
  rintro ⟨j,o,l⟩ hp
  apply Classical.byContradiction
  intro diff
  exact missing (List.mem_map.mpr ⟨_,hp,support i j o l diff⟩)

/-- Any fixed reader over these 210 physical coordinates needs at least
    twelve bits, even if it may use all six lines. -/
theorem lower (tests : List Point) (sep : Separates tests) : 12 ≤ tests.length := by
  have cover : ∀ n ∈ List.range 12, n ∈ tests.map owner :=
    fun n mem => covered tests sep ⟨n,List.mem_range.mp mem⟩
  simpa only [List.length_range,List.length_map] using
    nodup_length_of_subset _ _ List.nodup_range cover

/-- Every separating reader must use the sixth line at offset zero in
    each of the five rule/phase pairs. -/
theorem mandatory (tests : List Point) (sep : Separates tests) (j : Fin 5) :
    (⟨j,0,5⟩ : Point) ∈ tests := by
  have unique : ∀ a : Fin 5, ∀ b : Fin 7, ∀ c : Fin 6,
      owner ⟨a,b,c⟩ = j.val → (⟨a,b,c⟩ : Point) = ⟨j,0,5⟩ := by
    revert j
    decide +kernel
  obtain ⟨⟨a,b,c⟩,hp,eq⟩ := List.mem_map.mp (covered tests sep ⟨j.val,by omega⟩)
  exact unique a b c eq ▸ hp

/-- The twelve sixth-line coordinates of the three-phase reader. -/
def selected : List Point :=
  [⟨0,0,5⟩,⟨0,2,5⟩,⟨0,3,5⟩,⟨0,4,5⟩,⟨0,5,5⟩,⟨3,0,5⟩,
   ⟨3,1,5⟩,⟨1,0,5⟩,⟨1,1,5⟩,⟨4,0,5⟩,⟨4,1,5⟩,⟨2,0,5⟩]

/-- The list is in the same order as the bit weights of the packed reader. -/
theorem selected_point3 (i : Fin 12) :
    let p := selected[i.val]'i.isLt
    ((rule p.slot,phase p.slot,p.offset),p.line) = (point3 i,5) := by
  revert i
  decide +kernel

theorem selected_bit (w : Bool → Fin 4 → Vector Response 7) (i : Fin 12) :
    bit w (selected[i.val]'i.isLt) = bit3 (sample3 w) i := by
  obtain ⟨coords,line⟩ := Prod.mk.inj (selected_point3 i)
  rw [bit3_eq,← coords]
  simp only [bit,line]
  rfl

private theorem sample_eq {a b : Bool → Fin 4 → Vector Response 7}
    (same : ∀ p ∈ selected, bit a p = bit b p) : sample3 a = sample3 b := by
  apply sample3_ext
  intro i
  rw [← selected_bit,← selected_bit]
  exact same _ (List.getElem_mem i.isLt)

theorem upper : Separates selected := by
  intro s t hs ht same
  have eq := sample_eq (a := window s.h s.a) (b := window t.h t.a) same
  rcases hs with rfl|hs <;> rcases ht with rfl|ht
  · rfl
  · rw [dark_eq,sample3_dark] at eq
    exact (sample3_lit _ _ ht eq.symm).elim
  · rw [dark_eq,sample3_dark] at eq
    exact (sample3_lit _ _ hs eq).elim
  · obtain ⟨h,a⟩ := sample3_sep _ _ _ _ hs ht eq
    cases s
    cases t
    simp_all

theorem optimal (n : Nat) :
    (∃ tests : List Point, Separates tests ∧ tests.length ≤ n) ↔ 12 ≤ n :=
  ⟨fun ⟨tests,sep,bound⟩ => Nat.le_trans (lower tests sep) bound,
   fun bound => ⟨selected,upper,bound⟩⟩

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Reset.Probe
