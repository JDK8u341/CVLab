import CVLab.PlanarSupportFan
import CVLab.PlanarCutLowerBounds

namespace CVLab.PlanarSupport

/-- Signed permutations of the coordinate axes. -/
structure Frame where
  swap : Bool
  negX : Bool
  negY : Bool
  deriving DecidableEq

def frames : List Frame :=
  [⟨false,false,false⟩,⟨false,false,true⟩,⟨false,true,false⟩,⟨false,true,true⟩,
   ⟨true,false,false⟩,⟨true,false,true⟩,⟨true,true,false⟩,⟨true,true,true⟩]

theorem mem_frames (f : Frame) : f ∈ frames := by
  rcases f with ⟨s,a,b⟩
  cases s <;> cases a <;> cases b <;> decide

/-- Local coordinates to physical offsets. -/
def Frame.place (f : Frame) (d : Point) : Point :=
  let x := if f.negX then -d.1 else d.1
  let y := if f.negY then -d.2 else d.2
  if f.swap then (y,x) else (x,y)

/-- Physical offsets to local coordinates. -/
def Frame.read (f : Frame) (d : Point) : Point :=
  let x := if f.swap then d.2 else d.1
  let y := if f.swap then d.1 else d.2
  (if f.negX then -x else x, if f.negY then -y else y)

@[simp] theorem Frame.place_read (f : Frame) (d : Point) : f.place (f.read d) = d := by
  rcases f with ⟨s,a,b⟩
  cases s <;> cases a <;> cases b <;> simp [read,place]

@[simp] theorem Frame.read_place (f : Frame) (d : Point) : f.read (f.place d) = d := by
  rcases f with ⟨s,a,b⟩
  cases s <;> cases a <;> cases b <;> simp [read,place]

theorem Frame.place_add (f : Frame) (c d : Point) : f.place (add c d) = add (f.place c) (f.place d) := by
  rcases f with ⟨s,a,b⟩
  cases s <;> cases a <;> cases b <;> simp [add,place,Int.neg_add]

theorem Frame.moore (f : Frame) : (CVLab.moore.map f.place).Perm CVLab.moore := by
  rcases f with ⟨s,a,b⟩
  cases s <;> cases a <;> cases b <;> decide +kernel

/-- Every signed integer normal appears; zero and equal coefficients
    are allowed (and may have multiple representations). -/
theorem covers (u v : Int) :
    ∃ (f : Frame) (p q : Int), 0 ≤ p ∧ p ≤ q ∧
      ∀ x y : Int, p*(f.read (x,y)).1+q*(f.read (x,y)).2 = u*x+v*y := by
  let a := if u < 0 then -u else u
  let b := if v < 0 then -v else v
  have first (x : Int) : a*(if decide (u < 0) then -x else x) = u*x := by
    by_cases h : u < 0 <;> simp [a,h,Int.mul_neg,Int.neg_mul]
  have second (y : Int) : b*(if decide (v < 0) then -y else y) = v*y := by
    by_cases h : v < 0 <;> simp [b,h,Int.mul_neg,Int.neg_mul]
  have pa : 0 ≤ a := by unfold a; split <;> omega
  have pb : 0 ≤ b := by unfold b; split <;> omega
  by_cases small : a ≤ b
  · refine ⟨⟨false,decide (u < 0),decide (v < 0)⟩,a,b,pa,small,?_⟩
    intro x y
    rw [← first x,← second y]; rfl
  · refine ⟨⟨true,decide (v < 0),decide (u < 0)⟩,b,a,pb,by omega,?_⟩
    intro x y
    rw [Int.add_comm (u*x)]
    rw [← first x,← second y]; rfl

def localSeed (X : Config) (c : Point) (f : Frame) : Int → Int → Prop :=
  fun x y => X (add c (f.place (x,y))) = true

/-- The family of all signed local projection tests. -/
def AllNormals (X : Config) (t : Nat) (c : Point) : Prop :=
  ∀ f : Frame, Octant t (localSeed X c f)

theorem necessary (r : Rule) (supported : r = life ∨ r = highLife)
    (X : Config) (t : Nat) (c : Point) (lit : evolve r t X c = true) :
    AllNormals X t c := by
  intro f
  have rotated : evolve r t (X ∘ f.place) (f.read c) = true := by
    rw [evolve_reindex r _ f.place_add f.moore,Function.comp_apply,Frame.place_read]
    exact lit
  have test := required_octant r supported (X ∘ f.place) t (f.read c).1 (f.read c).2 rotated
  have same (x y : Int) :
      (X ∘ f.place) ((f.read c).1+x,(f.read c).2+y) = X (add c (f.place (x,y))) := by
    change X (f.place (add (f.read c) (x,y))) = _
    rw [Frame.place_add,Frame.place_read]
  simpa only [same,localSeed] using test

/-- One scan of a finite initial list for a witness, permitting duplicates. -/
def scan (cells : List Point) (t : Nat) (c : Point) (f : Frame) (p q : Int) : Bool :=
  cells.any fun z =>
    let d := f.read (sub z c)
    decide (-(t : Int) ≤ d.1 ∧ d.1 ≤ t ∧ -(t : Int) ≤ d.2 ∧ d.2 ≤ t ∧
      p*d.1+q*d.2 ≤ budget p q t)

/-- At most sixteen scans, independent of the represented age and of
    the coordinates' *values*. Big-integer arithmetic is not unit cost. -/
def gate (cells : List Point) (t : Nat) (c : Point) : Bool :=
  frames.all fun f =>
    scan cells t c f 1 2 && scan cells t c f (diagonal t).1 (diagonal t).2

theorem scan_iff (cells : List Point) (t : Nat) (c : Point) (f : Frame) (p q : Int) :
    scan cells t c f p q = true ↔ Pass t (localSeed (finitePattern cells) c f) p q := by
  simp only [scan,List.any_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨z,h,a,b,d,e,near⟩
    let u := f.read (sub z c)
    refine ⟨u.1,u.2,?_,⟨a,b,d,e⟩,near⟩
    change finitePattern cells (add c (f.place (f.read (sub z c)))) = true
    rw [Frame.place_read,show add c (sub z c) = z by apply Prod.ext <;> simp [add,sub] <;> omega]
    exact List.contains_iff_mem.mpr h
  · rintro ⟨x,y,hit,⟨a,b,d,e⟩,near⟩
    refine ⟨add c (f.place (x,y)),List.contains_iff_mem.mp hit,?_⟩
    rw [show sub (add c (f.place (x,y))) c = f.place (x,y)
      by apply Prod.ext <;> simp [add,sub] <;> omega,Frame.read_place]
    exact ⟨a,b,d,e,near⟩

theorem gate_iff (cells : List Point) (t : Nat) (c : Point) :
    gate cells t c = true ↔ AllNormals (finitePattern cells) t c := by
  simp only [gate,List.all_eq_true,Bool.and_eq_true,scan_iff,← octant_iff]
  exact ⟨fun h f => h f (mem_frames f),fun h f _ => h f⟩

theorem reject (r : Rule) (supported : r = life ∨ r = highLife)
    (cells : List Point) (t : Nat) (c : Point) (no : gate cells t c = false) :
    evolve r t (finitePattern cells) c = false := by
  apply Bool.eq_false_iff.mpr
  intro lit
  have yes := (gate_iff cells t c).mpr (necessary r supported _ _ _ lit)
  rw [no] at yes
  contradiction

/-- Passing the support gate does not predict a live output. -/
theorem false_positive (r : Rule) (supported : r = life ∨ r = highLife) :
    gate [(0,0)] 1 (0,0) = true ∧ evolve r 1 (finitePattern [(0,0)]) (0,0) = false := by
  rcases supported with rfl | rfl <;> decide

end CVLab.PlanarSupport
