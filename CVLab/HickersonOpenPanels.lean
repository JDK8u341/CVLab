import CVLab.HickersonFamilies
import CVLab.HickersonTopMarker
import CVLab.HickersonPanelDiscriminator

namespace CVLab.Hickerson.OpenPanels

open TopMarker (BeforeEq IsFirst)

private def markerSites : List Point :=
  (List.finRange 2).flatMap fun row => (List.finRange 10).map fun col => rectPoint (-4,0) col row

/-- The first live row of every archived panel is either row zero or row one. -/
def offset (label : Label) : Point :=
  (markerSites.find? (alphabet.draw label)).getD (0,0)

private theorem firstTable : ∀ a : Label,
    alphabet.draw a (offset a) = true ∧
      (offset a).2 ≤ 1 ∧ (offset a).2 < (alphabet.stride a).2 ∧
      ∀ x : Fin 10, ∀ y : Fin 2, alphabet.draw a (rectPoint (-4,0) x y) = true →
        BeforeEq (offset a) (rectPoint (-4,0) x y) := by decide +kernel

theorem panel_first (a : Label) : IsFirst (alphabet.draw a) (offset a) := by
  obtain ⟨on,top,_,check⟩ := firstTable a
  refine ⟨on,fun q bit => ?_⟩
  by_cases later : (offset a).2 < q.2
  · exact Or.inl later
  · have fit := panel_living_inside a q bit
    have area : inRect (-4,0) 10 2 q := by
      obtain ⟨l,r,t,_⟩ := fit
      exact ⟨l,r,t,by dsimp; omega⟩
    obtain ⟨x,y,rfl⟩ := represented_in_rect area
    exact check x y bit

theorem first_height (a : Label) : (offset a).2 < (alphabet.stride a).2 := (firstTable a).2.2.1

theorem first_live (a : Label) (xs : List Label) (origin : Point) :
    IsFirst (alphabet.render origin (a::xs)) (add origin (offset a)) :=
  TopMarker.render_first a xs origin (offset a) (first_height a) (panel_first a)

/-- Probes relative to a shared first live site, sufficient for certifying
    the first panel outside the one pair that needs the first seam. -/
def markerProbes : List Point :=
  [(1,3),(1,1),(0,2),(0,1),(-1,3),(0,4),(0,3),(0,7),(1,2),(2,1),(-2,5),(2,4),
    (4,4),(-3,5),(-2,4),(-1,10),(0,9)]

private def separates (a b : Label) (q : Point) : Bool :=
  let x := add (offset a) q
  let y := add (offset b) q
  decide (x.2 < (alphabet.stride a).2 ∧ y.2 < (alphabet.stride b).2) &&
    (alphabet.draw a x != alphabet.draw b y)

private def labels := List.finRange 63

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 60000 in
private theorem compareTable : labels.all (fun a => labels.all fun b =>
    decide (a=b ∨ PanelDiscriminator.exceptional a b) || markerProbes.any (separates a b)) = true := by
  decide +kernel

theorem marker_witness (a b : Label) (distinct : a ≠ b)
    (ordinary : ¬ PanelDiscriminator.exceptional a b) :
    ∃ q ∈ markerProbes,
      (add (offset a) q).2 < (alphabet.stride a).2 ∧
      (add (offset b) q).2 < (alphabet.stride b).2 ∧
      alphabet.draw a (add (offset a) q) ≠ alphabet.draw b (add (offset b) q) := by
  have both := List.all_eq_true.mp (List.all_eq_true.mp compareTable a (mem_finRange a)) b (mem_finRange b)
  have pass : markerProbes.any (separates a b) = true := by simpa [distinct,ordinary] using both
  obtain ⟨q,mem,hit⟩ := List.any_eq_true.mp pass
  simp only [separates,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at hit
  exact ⟨q,mem,hit.1.1,hit.1.2,hit.2⟩

/-- Both seam sites are already in the first panel's shared probe list. -/
def seamLeft : Point := (-3,5)
def seamRight : Point := (-2,5)

def seamAccepts (label : Label) (left right : Bool) : Bool :=
  if label = 4 then !left && right else if label = 10 then left || !right else true

theorem seamLeft_listed : seamLeft ∈ markerProbes := by decide
theorem seamRight_listed : seamRight ∈ markerProbes := by decide

private theorem ten_left (origin : Point) (b : Label) (xs : List Label) (ed : edge 10 b) :
    alphabet.render origin (10::b::xs) (add origin (-1,5)) = true := by
  have mem := List.contains_iff_mem.mp ed
  have checked : (followers 10).all (fun t => alphabet.draw t (-1,0)) = true := by decide +kernel
  have addr : add origin (-1,5) = add (add origin (alphabet.stride 10)) (-1,0) := by
    have stride : alphabet.stride 10 = (0,5) := by decide
    rw [stride]
    simp [add,Int.add_assoc]
  rw [addr]
  have region : (add origin (alphabet.stride 10)).2 ≤
      (add (add origin (alphabet.stride 10)) (-1,0)).2 := by simp [add]
  rw [show ((10 : Label)::b::xs) = [10] ++ b::xs from rfl,
    alphabet.render_after_prefix origin [10] (b::xs) _ region,
    show alphabet.afterWord origin [10] = add origin (alphabet.stride 10) from rfl,
    alphabet.render_inside_head _ b xs (-1,0) (alphabet.positive b)]
  exact List.all_eq_true.mp checked b mem

theorem seam_exact (origin : Point) (a : Label) (xs : List Label)
    (legal : adjacent edge (a::xs)) :
    seamAccepts a
      (alphabet.render origin (a::xs) (add (add origin (offset a)) seamLeft))
      (alphabet.render origin (a::xs) (add (add origin (offset a)) seamRight)) = true := by
  by_cases special : a = 4
  · subst a
    have left : add (add origin (offset 4)) seamLeft = add origin (-1,5) := by
      change add (add origin (2,0)) (-3,5) = _
      apply Prod.ext <;> simp [add] <;> omega
    have right : add (add origin (offset 4)) seamRight = add origin (0,5) := by
      change add (add origin (2,0)) (-2,5) = _
      apply Prod.ext <;> simp [add] <;> omega
    rw [left,right,PanelDiscriminator.read_four,alphabet.render_inside_head _ _ _ _ (by decide)]
    rfl
  · by_cases ten : a = 10
    · subst a
      have left : add (add origin (offset 10)) seamLeft = add origin (-1,5) := by
        change add (add origin (2,0)) (-3,5) = _
        apply Prod.ext <;> simp [add] <;> omega
      have right : add (add origin (offset 10)) seamRight = add origin (0,5) := by
        change add (add origin (2,0)) (-2,5) = _
        apply Prod.ext <;> simp [add] <;> omega
      cases xs with
      | nil =>
        have off := alphabet.render_below origin [10] (add origin (0,5)) (by
          have size : stackHeight alphabet.stride [10] = 5 := by decide
          simp [add,size])
        simp [seamAccepts,special,right,off]
      | cons b xs => simp [seamAccepts,special,left,ten_left origin b xs legal.1]
    · simp [seamAccepts,special,ten]

theorem seam_separates (a b : Label) (exceptional : PanelDiscriminator.exceptional a b) (left right : Bool) :
    seamAccepts a left right = true → seamAccepts b left right = false := by
  rcases exceptional with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> cases left <;> cases right <;> decide

/-- Shared samples for a known previous panel. The list also contains a
    live site of every first panel, so a dark readout certifies an empty
    suffix within the promised class. -/
def tailProbes : List Point :=
  [(0,3),(-1,2),(1,3),(2,5),(-1,7),(-1,3),(-3,5),(2,4),(-2,10),(-1,9),(0,1)]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 60000 in
private theorem tailCompare : labels.all (fun prev =>
    (followers prev).all fun a => (followers prev).all fun b =>
      decide (a=b) || tailProbes.any (fun q => decide (PanelDiscriminator.Witness a b q))) = true := by
  decide +kernel

theorem tail_witness (prev a b : Label) (first : edge prev a) (second : edge prev b) (different : a ≠ b) :
    ∃ q ∈ tailProbes, PanelDiscriminator.Witness a b q := by
  have test := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp tailCompare prev (mem_finRange prev))
    a (List.contains_iff_mem.mp first)) b (List.contains_iff_mem.mp second)
  have any : tailProbes.any (fun q => decide (PanelDiscriminator.Witness a b q)) = true := by
    simpa [different] using test
  simpa only [List.any_eq_true,decide_eq_true_eq] using any

theorem tail_live (a : Label) : ∃ q ∈ tailProbes,
    q.2 < (alphabet.stride a).2 ∧ alphabet.draw a q = true := by
  have yes : ∀ a : Label, tailProbes.any (fun q =>
      decide (q.2 < (alphabet.stride a).2) && alphabet.draw a q) = true := by decide +kernel
  simpa only [List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] using yes a

end CVLab.Hickerson.OpenPanels
