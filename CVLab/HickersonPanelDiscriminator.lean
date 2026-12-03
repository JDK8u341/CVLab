import CVLab.Hickerson

namespace CVLab.Hickerson.PanelDiscriminator

/-- Fixed local sample offsets. Each comparison uses only offsets inside
    both candidates, so later panels cannot influence the observed bit. -/
def samplePoints : List Point :=
  [(0,3),(-1,4),(3,4),(-1,3),(-1,2),(2,4),(1,5),(-3,5),(-1,8),(-1,9)]

def Witness (a b : Label) (p : Point) : Prop :=
  0 ≤ p.2 ∧ p.2 < (alphabet.stride a).2 ∧ p.2 < (alphabet.stride b).2 ∧ alphabet.draw a p ≠ alphabet.draw b p

instance (a b : Label) (p : Point) : Decidable (Witness a b p) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

def panelProbe (a b : Label) : Option Point :=
  samplePoints.find? fun p => decide (Witness a b p)

theorem panelProbe_spec {a b : Label} {p : Point} (selected : panelProbe a b = some p) :
    p ∈ samplePoints ∧ Witness a b p :=
  ⟨List.mem_of_find?_eq_some selected,of_decide_eq_true (List.find?_some (p := fun q => decide (Witness a b q)) selected)⟩

def exceptional (a b : Label) : Prop := (a=4 ∧ b=10) ∨ (a=10 ∧ b=4)

instance (a b : Label) : Decidable (exceptional a b) :=
  inferInstanceAs (Decidable ((a=4 ∧ b=10) ∨ (a=10 ∧ b=4)))

private def startList := (List.finRange 63).filter starts

set_option maxRecDepth 60000 in
set_option maxHeartbeats 12000000 in
private theorem followerCheck : (List.finRange 63).all (fun prev => (followers prev).all fun a =>
    (followers prev).all fun b => decide (a=b) || (panelProbe a b).isSome) = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 12000000 in
private theorem startCheck : startList.all (fun a => startList.all fun b =>
    decide (a=b ∨ exceptional a b) || (panelProbe a b).isSome) = true := by decide +kernel

theorem follower_probe (prev a b : Label) (ha : edge prev a) (hb : edge prev b) (ne : a ≠ b) :
    (panelProbe a b).isSome = true := by
  have p := List.all_eq_true.mp followerCheck prev (mem_finRange _)
  have aok := List.all_eq_true.mp p a (List.contains_iff_mem.mp ha)
  simpa [ne] using List.all_eq_true.mp aok b (List.contains_iff_mem.mp hb)

theorem start_probe (a b : Label) (ha : starts a = true) (hb : starts b = true)
    (ne : a ≠ b) (ordinary : ¬ exceptional a b) : (panelProbe a b).isSome = true := by
  have aok := List.all_eq_true.mp startCheck a (List.mem_filter.mpr ⟨mem_finRange _,ha⟩)
  simpa [ne,ordinary] using List.all_eq_true.mp aok b (List.mem_filter.mpr ⟨mem_finRange _,hb⟩)

theorem follower_witness (prev a b : Label) (ha : edge prev a) (hb : edge prev b) (ne : a ≠ b) :
    ∃ p : Point, 0 ≤ p.2 ∧ p.2 < (alphabet.stride a).2 ∧ p.2 < (alphabet.stride b).2 ∧
      alphabet.draw a p ≠ alphabet.draw b p := by
  obtain ⟨p,h⟩ := Option.isSome_iff_exists.mp (follower_probe prev a b ha hb ne)
  exact ⟨p,(panelProbe_spec h).2⟩

theorem finish_no_edge (a b : Label) (cap : finishes a = true) : ¬ edge a b := by
  have check : ∀ x : Label, finishes x = true → followers x = [] := by decide +kernel
  simp [edge,check a cap]

theorem start_not_finish (a : Label) (h : starts a = true) : finishes a = false :=
  (by decide +kernel : ∀ s : Label, starts s = true → finishes s = false) a h

/-- Every column of each of the first five rows agrees, so no different
    sample restricted to that common prefix could resolve the exception. -/
theorem exceptional_prefix (p : Point) (lo : 0 ≤ p.2) (hi : p.2 < 5) :
    alphabet.draw 4 p = alphabet.draw 10 p := by
  change readBits ((panel 4).bits p.2) (p.1+8) = readBits ((panel 10).bits p.2) (p.1+8)
  have rows : (panel 4).bits p.2 = (panel 10).bits p.2 := by
    have cases : p.2=0 ∨ p.2=1 ∨ p.2=2 ∨ p.2=3 ∨ p.2=4 := by omega
    rcases cases with h|h|h|h|h <;> rw [h] <;> decide +kernel
  rw [rows]

/-- Neither order of the exceptional pair has a within-panel witness. -/
theorem exceptional_no_probe : panelProbe 4 10 = none ∧ panelProbe 10 4 = none := by decide +kernel

/-- At the exceptional pair the read is inside 4, independent of its tail. -/
theorem read_four (tail : List Label) (origin : Point) :
    alphabet.render origin (4::tail) (add origin (-1,5)) = false :=
  (alphabet.render_inside_head origin 4 tail (-1,5) (by decide)).trans (by decide)

/-- At 10 the same read is in the first row of every admissible follower. -/
theorem read_ten (tail : List Label) (ok : TailLegal 10 tail) (origin : Point) :
    alphabet.render origin (10::tail) (add origin (-1,5)) = true := by
  cases tail with
  | nil => exact False.elim ((by decide : ¬ finishes 10 = true) ok)
  | cons next rest =>
    have members : (followers 10).all (fun b => alphabet.draw b (-1,0)) = true := by decide +kernel
    have lit := List.all_eq_true.mp members next (List.contains_iff_mem.mp ok.1)
    change (if (add origin (-1,5)).2 < origin.2+(alphabet.stride 10).2 then _
      else alphabet.render (add origin (alphabet.stride 10)) (next::rest) (add origin (-1,5))) = true
    have stride : alphabet.stride 10 = (0,5) := by decide
    rw [stride,if_neg (by simp [add])]
    have addr : add origin (-1,5) = add (add origin (0,5)) (-1,0) := by
      apply Prod.ext <;> simp [add]
    rw [addr]
    exact (alphabet.render_inside_head _ next rest (-1,0) (alphabet.positive next)).trans lit

theorem exceptional_read (a b : Label) (as bs : List Label) (ha : TailLegal a as) (hb : TailLegal b bs)
    (except : exceptional a b) (origin : Point) :
    alphabet.render origin (a::as) (add origin (-1,5)) ≠ alphabet.render origin (b::bs) (add origin (-1,5)) := by
  rcases except with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · simp [read_four,read_ten _ hb]
  · simp [read_four,read_ten _ ha]

/-- The ten ordinary offsets plus the seam offset distinguish all distinct
    legal starts, uniformly over every continuation on either side. -/
theorem start_sample (a b : Label) (as bs : List Label) (ha : Legal a as) (hb : Legal b bs)
    (ne : a≠b) (origin : Point) :
    ∃ p ∈ ((-1,5)::samplePoints), alphabet.render origin (a::as) (add origin p) ≠
      alphabet.render origin (b::bs) (add origin p) := by
  by_cases special : exceptional a b
  · exact ⟨(-1,5),List.mem_cons_self,exceptional_read a b as bs ha.2 hb.2 special origin⟩
  obtain ⟨p,h⟩ := Option.isSome_iff_exists.mp (start_probe a b ha.1 hb.1 ne special)
  obtain ⟨mem,_,left,right,diff⟩ := panelProbe_spec h
  refine ⟨p,List.mem_cons_of_mem _ mem,?_⟩
  simpa only [alphabet.render_inside_head origin a as p left,alphabet.render_inside_head origin b bs p right] using diff

/-- An arbitrary suffix cannot mask a difference at a fixed common anchor. -/
theorem start_witness (a b : Label) (as bs : List Label) (ha : Legal a as) (hb : Legal b bs)
    (ne : a≠b) (origin : Point) :
    ∃ p : Point, alphabet.render origin (a::as) (add origin p) ≠ alphabet.render origin (b::bs) (add origin p) := by
  obtain ⟨p,_,h⟩ := start_sample a b as bs ha hb ne origin
  exact ⟨p,h⟩

end CVLab.Hickerson.PanelDiscriminator
