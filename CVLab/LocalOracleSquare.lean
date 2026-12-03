import CVLab.ContractingPatch
import CVLab.Locality
import CVLab.InteractionExamples

namespace CVLab.LocalOracleSquare

def side (u : Nat) := 1+2*u

def origin (u : Nat) (q : Point) : Point := (q.1-u,q.2-u)

abbrev Cache (u : Nat) := Patch (side u) (side u)

/-- The same row-major coordinates used by Patch.sample. -/
def site (u : Nat) (q : Point) (row col : Fin (side u)) : Point :=
  ((origin u q).1+col.val,(origin u q).2+row.val)

def sites (u : Nat) (q : Point) : List Point :=
  (List.finRange (side u)).flatMap fun row => (List.finRange (side u)).map (site u q row)

theorem sites_length (u : Nat) (q : Point) : (sites u q).length = (2*u+1)^2 := by
  have len (rows : List (Fin (side u))) :
      (rows.flatMap (fun row => (List.finRange (side u)).map (site u q row))).length = rows.length*side u := by
    induction rows with
    | nil => simp
    | cons row rows ih => simp [ih,Nat.add_mul,Nat.add_comm]
  rw [sites,len,List.length_finRange,Nat.pow_two]
  simp [side,Nat.add_comm]

private theorem site_indices (u : Nat) (q : Point) (r s c d : Fin (side u))
    (same : site u q r c = site u q s d) : r = s ∧ c = d := by
  have x := congrArg Prod.fst same
  have y := congrArg Prod.snd same
  simp only [site] at x y
  exact ⟨Fin.ext (by omega),Fin.ext (by omega)⟩

theorem sites_nodup (u : Nat) (q : Point) : (sites u q).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro row _
    exact List.pairwise_map.mpr ((finRange_distinct _).imp (fun ne eq => ne ((site_indices _ _ _ _ _ _ eq).2)))
  · apply (finRange_distinct _).imp
    intro r s ne p mem z listed same
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp mem
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp listed
    exact ne ((site_indices _ _ _ _ _ _ same).1)

private def index {u : Nat} {center coord : Int} (lo : center-u ≤ coord) (hi : coord ≤ center+u) :
    Fin (side u) := ⟨(coord-(center-u)).toNat,by unfold side; omega⟩

private theorem site_index {u : Nat} {q p : Point} (h : within u q p) :
    site u q (index h.2.2.1 h.2.2.2) (index h.1 h.2.1) = p := by
  apply Prod.ext <;> simp only [site,origin,index] <;> omega

theorem mem_sites (u : Nat) (q p : Point) : p ∈ sites u q ↔ within u q p := by
  constructor
  · intro mem
    obtain ⟨r,_,row⟩ := List.mem_flatMap.mp mem
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp row
    have cr := c.isLt
    have rr := r.isLt
    simp only [side] at cr rr
    dsimp [within,site,origin]
    omega
  · intro h
    exact List.mem_flatMap.mpr ⟨_,mem_finRange _,List.mem_map.mpr ⟨_,mem_finRange _,site_index h⟩⟩

/-- Sampling constructs the two nested vectors before any local update. -/
def sample (u : Nat) (x : Config) (q : Point) : Cache u :=
  Patch.sample x (side u) (side u) (origin u q)

theorem sample_get (u : Nat) (x : Config) (q : Point) (row col : Fin (side u)) :
    ((sample u x q).get row).get col = x (site u q row col) := by
  change (sample u x q)[row.val][col.val] = _
  simp [sample,Patch.sample,site]

/-- Extend the finite snapshot by zero outside the square. -/
def lookup (u : Nat) (q : Point) (data : Cache u) (p : Point) : Bool :=
  if h : within u q p then
    (data.get (index h.2.2.1 h.2.2.2)).get (index h.1 h.2.1)
  else false

theorem sample_agrees (u : Nat) (x : Config) (q : Point) :
    agreeWithin u q (lookup u q (sample u x q)) x := by
  intro p h
  rw [lookup,dif_pos h]
  rw [sample_get,site_index h]

/-- Evolve the cached interior, dropping its one-cell boundary at every step. -/
def read (r : Rule) (u : Nat) (x : Config) (q : Point) : Bool :=
  let patch := sample u x q
  ((Patch.evolveInterior r 1 1 u patch).get 0).get 0

theorem read_exact (r : Rule) (u : Nat) (x : Config) (q : Point) :
    read r u x q = evolve r u x q := by
  unfold read sample side
  dsimp only
  rw [Patch.evolveInterior_sample]
  simp [Patch.sample,Vector.get,origin]

end CVLab.LocalOracleSquare
