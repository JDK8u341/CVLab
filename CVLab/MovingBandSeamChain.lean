import CVLab.MovingBandSeparators

namespace CVLab.CausalColumnSeam.ExteriorCut.MovingBand

/-- The two donors and their joint seam use the same boundary row. -/
def checkPair (rule : Rule) (row : Int) (lower upper : MovingBand width) : Bool :=
  lower.checkSeparator rule row && upper.checkSeparator rule row &&
    (stitch row lower upper).checkSeparator rule row

private theorem stitch_read_below (row : Int) (a b : MovingBand width) (x : Nat) (y : Int)
    (within : y ≤ row) : (stitch row a b).read x y = a.read x y := by
  by_cases inside : x < width+1 <;> simp [read,stitch,inside,within]

private theorem stitch_read_above (row : Int) (a b : MovingBand width) (x : Nat) (y : Int)
    (within : row < y) : (stitch row a b).read x y = b.read x y := by
  by_cases inside : x < width+1 <;> simp [read,stitch,inside,Int.not_le_of_gt within]

theorem stitch_run (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (row : Int) (a b : MovingBand width) (checked : checkPair rule row a b = true) (time : Nat) :
    (stitch row a b).run rule time = stitch row (a.run rule time) (b.run rule time) := by
  simp only [checkPair,Bool.and_eq_true] at checked
  have sides := checked_stitch rule supported a b row checked.1.1 checked.1.2 checked.2
  funext y x
  by_cases lo : y ≤ row
  · simpa [stitch,read,x.isLt,lo] using sides.1 time y lo x.val
  · simpa [stitch,read,x.isLt,lo] using sides.2 time y (by omega) x.val

/-- Replace the upper donor of a one-step seam by an already assembled suffix.
    Only the shared quiet row and its immediate upper neighbor are needed. -/
private theorem advance_graft (rule : Rule) (cut : Int) (a b suffix : MovingBand width)
    (oneStep : (stitch cut a b).advance rule = stitch cut (a.advance rule) (b.advance rule))
    (quiet : ∀ x, a.read x cut = suffix.read x cut)
    (next : ∀ x, b.read x (cut+1) = suffix.read x (cut+1)) :
    (stitch cut a suffix).advance rule = stitch cut (a.advance rule) (suffix.advance rule) := by
  funext y x
  have goalRead {a' b' : MovingBand width} (same : a'.read x.val y = b'.read x.val y) :
      a' y x = b' y x := by
    simpa [read,x.isLt] using same
  apply goalRead
  by_cases lower : y ≤ cut
  · rw [stitch_read_below _ _ _ _ _ lower]
    have target := congrArg (fun state : MovingBand width => state.read x.val y) oneStep
    dsimp only at target
    rw [stitch_read_below _ _ _ _ _ lower] at target
    rw [← target]
    apply advance_read_congr
    intro z nearLo nearHi col
    by_cases zLow : z ≤ cut
    · rw [stitch_read_below _ _ _ _ _ zLow,stitch_read_below _ _ _ _ _ zLow]
    · have atEdge : z = cut+1 := by omega
      subst z
      rw [stitch_read_above _ _ _ _ _ (by omega),stitch_read_above _ _ _ _ _ (by omega),next]
  · rw [stitch_read_above _ _ _ _ _ (by omega)]
    apply advance_read_congr
    intro z nearLo nearHi col
    by_cases above : cut < z
    · rw [stitch_read_above _ _ _ _ _ above]
    · have atEdge : z = cut := by omega
      subst z
      rw [stitch_read_below _ _ _ _ _ (Int.le_refl _),quiet]

/-- The first donor of the suffix is the very same input used by both of its
    incident seam certificates. -/
inductive SeamChain (width : Nat) where
  | last (donor : MovingBand width)
  | cons (donor : MovingBand width) (cut : Int) (rest : SeamChain width)

namespace SeamChain

def first : SeamChain width → MovingBand width
  | .last donor | .cons donor _ _ => donor

def firstCut : SeamChain width → Option Int
  | .last _ => none
  | .cons _ cut _ => some cut

def assemble : SeamChain width → MovingBand width
  | .last donor => donor
  | .cons donor cut rest => stitch cut donor rest.assemble

def mapDonors (f : MovingBand width → MovingBand width) : SeamChain width → SeamChain width
  | .last donor => .last (f donor)
  | .cons donor cut rest => .cons (f donor) cut (rest.mapDonors f)

def append (left : SeamChain width) (cut : Int) (right : SeamChain width) : SeamChain width :=
  match left with
  | .last donor => .cons donor cut right
  | .cons donor seam rest => .cons donor seam (rest.append cut right)

theorem append_assoc (a b c : SeamChain width) (i j : Int) :
    (a.append i b).append j c = a.append i (b.append j c) := by
  induction a with
  | last => rfl
  | cons _ _ tail prior => simp only [append,prior]

def verify (rule : Rule) : SeamChain width → Bool
  | .last _ => true
  | .cons donor cut rest =>
    (rest.firstCut.all (fun upper => decide (cut < upper))) &&
      checkPair rule cut donor rest.first && rest.verify rule

def lastDonor : SeamChain width → MovingBand width
  | .last donor => donor
  | .cons _ _ rest => rest.lastDonor

def lastCut : SeamChain width → Option Int
  | .last _ => none
  | .cons _ cut rest => rest.lastCut.orElse (fun _ => some cut)

def joinOrder (left : SeamChain width) (cut : Int) (right : SeamChain width) : Bool :=
  left.lastCut.all (fun prev => decide (prev < cut)) &&
  right.firstCut.all (fun next => decide (cut < next))

/-- Only the new boundary and its two adjacent cut orders need testing. -/
def verifyJoin (rule : Rule) (left : SeamChain width) (cut : Int) (right : SeamChain width) : Bool :=
  joinOrder left cut right && checkPair rule cut left.lastDonor right.first

theorem verify_append (rule : Rule) (left : SeamChain width) (cut : Int) (right : SeamChain width) :
    (left.append cut right).verify rule =
      (left.verify rule && right.verify rule && verifyJoin rule left cut right) := by
  induction left with
  | last =>
    simp only [append,verify,verifyJoin,joinOrder,lastCut,lastDonor,Option.all, Bool.true_and]
    ac_rfl
  | cons donor seam tail prior =>
    cases tail with
    | last final =>
      change ((decide (seam < cut) && checkPair rule seam donor final) &&
          ((.last final : SeamChain width).append cut right).verify rule) = _
      rw [prior]
      simp only [verify,firstCut,first,lastCut,lastDonor,Option.all,Option.orElse,verifyJoin,joinOrder,Bool.true_and]
      ac_rfl
    | cons next nextCut rest =>
      change ((decide (seam < nextCut) && checkPair rule seam donor next) &&
          ((.cons next nextCut rest : SeamChain width).append cut right).verify rule) = _
      rw [prior]
      cases h : rest.lastCut <;>
        simp only [verify,firstCut,first,lastCut,lastDonor,h,Option.all,Option.orElse,verifyJoin,joinOrder,Bool.true_and] <;>
        ac_rfl

private theorem assemble_head (chain : SeamChain width) (f : MovingBand width → MovingBand width)
    (y : Int) (fits : ∀ cut, chain.firstCut = some cut → y ≤ cut) (x : Nat) :
    ((chain.mapDonors f).assemble).read x y = (f chain.first).read x y := by
  cases chain with
  | last => rfl
  | cons donor cut rest => exact stitch_read_below _ _ _ _ _ (fits cut rfl)

private theorem advance_assembled (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (chain : SeamChain width) (checked : chain.verify rule = true) (time : Nat) :
    ((chain.mapDonors (run rule · time)).assemble).advance rule =
      (chain.mapDonors (run rule · (time+1))).assemble := by
  induction chain with
  | last => rfl
  | cons donor cut rest prior =>
    simp only [verify,Bool.and_eq_true] at checked
    obtain ⟨⟨ordered,pair⟩,tail⟩ := checked
    have gap (next : Int) (atNext : rest.firstCut = some next) : cut < next := by
      simpa [atNext] using ordered
    have oneStep : (stitch cut (donor.run rule time) (rest.first.run rule time)).advance rule =
        stitch cut (donor.run rule (time+1)) (rest.first.run rule (time+1)) := by
      rw [← stitch_run rule supported cut donor rest.first pair time,
        ← run,stitch_run rule supported cut donor rest.first pair (time+1)]
    have same (y : Int) (near : y ≤ cut+1) (x : Nat) :
        ((rest.mapDonors (run rule · time)).assemble).read x y =
          (rest.first.run rule time).read x y :=
      assemble_head rest _ y (fun next point => by have := gap next point; omega) x
    have quiet : ∀ x, (donor.run rule time).read x cut = (rest.first.run rule time).read x cut := by
      simp only [checkPair,Bool.and_eq_true] at pair
      intro x
      exact (((checkSeparator_exact rule supported donor cut).mp pair.1.1) time x).trans
        (((checkSeparator_exact rule supported rest.first cut).mp pair.1.2) time x).symm
    change (stitch cut (donor.run rule time) (rest.mapDonors (run rule · time)).assemble).advance rule =
      stitch cut (donor.run rule (time+1)) (rest.mapDonors (run rule · (time+1))).assemble
    rw [← prior tail]
    exact advance_graft rule cut _ _ _ oneStep
      (fun x => (quiet x).trans (same cut (by omega) x).symm)
      (fun x => (same (cut+1) (Int.le_refl _) x).symm)

private theorem assemble_identity (chain : SeamChain width) :
    (chain.mapDonors id).assemble = chain.assemble := by
  induction chain with
  | last => rfl
  | cons _ _ _ prior => simp only [assemble,mapDonors,id_eq,prior]

/-- All seams may be adjacent. The entire trajectory is a selection of the
    corresponding donor trajectories. -/
theorem run_assemble (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (chain : SeamChain width) (checked : chain.verify rule = true) (time : Nat) :
    chain.assemble.run rule time = (chain.mapDonors (run rule · time)).assemble := by
  induction time with
  | zero => exact (assemble_identity chain).symm
  | succ time prior => rw [run,prior,advance_assembled rule supported chain checked]

def cuts : SeamChain width → List Int
  | .last _ => []
  | .cons _ cut rest => cut::rest.cuts

theorem verify_ordered (rule : Rule) (chain : SeamChain width) (checked : chain.verify rule = true) :
    chain.cuts.Pairwise (· < ·) := by
  induction chain with
  | last => exact .nil
  | cons _ cut rest prior =>
    simp only [verify,Bool.and_eq_true] at checked
    obtain ⟨⟨head,_⟩,tail⟩ := checked
    have sorted := prior tail
    apply List.pairwise_cons.mpr
    refine ⟨?_,sorted⟩
    cases rest with
    | last => simp [cuts]
    | cons _ next later =>
      have earlier : cut < next := by simpa [firstCut] using head
      intro row present
      rcases List.mem_cons.mp present with rfl|laterMem
      · exact earlier
      · exact Int.lt_trans earlier ((List.pairwise_cons.mp sorted).1 row laterMem)

theorem verify_separates (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (chain : SeamChain width) (checked : chain.verify rule = true) (row : Int) (listed : row ∈ chain.cuts) :
    chain.assemble.PermanentlyQuiet rule row := by
  induction chain with
  | last => simp [cuts] at listed
  | cons donor cut rest prior =>
    have ⟨head,tail⟩ := Bool.and_eq_true_iff.mp checked
    have pair := (Bool.and_eq_true_iff.mp head).2
    rcases List.mem_cons.mp listed with here|later
    · subst row
      intro time x
      rw [run_assemble rule supported _ checked]
      change (stitch cut (donor.run rule time) _).read x cut = false
      rw [stitch_read_below _ _ _ _ _ (Int.le_refl _)]
      exact (checkSeparator_exact rule supported donor cut).mp
        (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp pair).1).1 time x
    · have past : cut < row := (List.pairwise_cons.mp (verify_ordered rule _ checked)).1 row later
      intro time x
      rw [run_assemble rule supported _ checked]
      change (stitch cut (donor.run rule time) (rest.mapDonors (run rule · time)).assemble).read x row = false
      rw [stitch_read_above _ _ _ _ _ past,← run_assemble rule supported _ tail]
      exact prior tail later time x

/-- Installation preserves the entire configured band and pads its west with
    zeros. The projection theorem also covers arbitrary initial west extensions. -/
def decode (chain : SeamChain width) (column : Int) : Config := fun p =>
  if column ≤ p.1 then chain.assemble.read (p.1-column).toNat p.2 else false

theorem project_decode (chain : SeamChain width) (column : Int) :
    project (width := width) (chain.decode column) column = chain.assemble := by
  funext y x
  change (if column ≤ column+(x.val : Int) then
    chain.assemble.read (column+(x.val : Int)-column).toNat y else false) = _
  rw [if_pos (by omega),show (column+(x.val : Int)-column).toNat = x.val by omega]
  exact dif_pos x.isLt

theorem decode_blankEast (chain : SeamChain width) (column : Int) (p : Point)
    (out : column+(width : Int) < p.1) : chain.decode column p = false := by
  have forward : column ≤ p.1 := by omega
  have beyond : ¬ (p.1-column).toNat < width+1 := by omega
  simp [decode,forward,read,beyond]

/-- Select one donor before evaluating its trajectory. -/
def donorAt (chain : SeamChain width) (row : Int) : MovingBand width :=
  match chain with
  | .last donor => donor
  | .cons donor cut rest => if row ≤ cut then donor else rest.donorAt row

theorem mapDonors_donorAt (chain : SeamChain width) (f : MovingBand width → MovingBand width) (row : Int) :
    (chain.mapDonors f).donorAt row = f (chain.donorAt row) := by
  induction chain with
  | last => rfl
  | cons _ _ _ prior =>
    simp only [mapDonors,donorAt]
    split <;> simp_all

theorem assemble_read (chain : SeamChain width) (row : Int) (x : Nat) :
    chain.assemble.read x row = (chain.donorAt row).read x row := by
  induction chain with
  | last => rfl
  | cons donor cut rest prior =>
    by_cases lower : row ≤ cut
    · rw [assemble,stitch_read_below _ _ _ _ _ lower]
      simp [donorAt,lower]
    · rw [assemble,stitch_read_above _ _ _ _ _ (by omega),prior]
      simp [donorAt,lower]

theorem run_read (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (chain : SeamChain width) (checked : chain.verify rule = true) (time : Nat) (row : Int) (x : Nat) :
    (chain.assemble.run rule time).read x row = ((chain.donorAt row).run rule time).read x row := by
  rw [run_assemble rule supported chain checked,assemble_read,mapDonors_donorAt]

/-- Evaluate a single donor by the in-repo shrinking trace. This function
    materializes only the requested causal patch. -/
def queryDonor (donor : MovingBand width) (rule : Rule) (time : Nat) (row : Int) (x : Nat) : Bool :=
  if inBand : x < width+1 then
    let data := sample donor (1+2*time) (row-(time : Int))
    (layer (trace rule 1 time data) ⟨time,by omega⟩)[0][x]
  else false

theorem queryDonor_run (rule : Rule) (donor : MovingBand width) (time : Nat) (row : Int) (x : Nat) :
    queryDonor donor rule time row x = (donor.run rule time).read x row := by
  unfold queryDonor
  split
  · rename_i inside
    dsimp only
    rw [layer_trace_sample,Int.sub_add_cancel]
    simp [sample,read,inside]
  · rename_i outside
    simp [read,outside]

def query (chain : SeamChain width) (rule : Rule) (time : Nat) (row : Int) (x : Nat) : Bool :=
  queryDonor (chain.donorAt row) rule time row x

theorem query_physical (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (chain : SeamChain width) (checked : chain.verify rule = true) (column row : Int) (time x : Nat) :
    chain.query rule time row x =
      evolve rule time (chain.decode column) (column+(time : Int)+(x : Int),row) := by
  have quiet : rule false 0 = false := by rcases supported with rfl|rfl <;> decide
  rw [query,queryDonor_run,← run_read rule supported chain checked,
    ← run_project_exact (width := width) rule quiet (chain.decode column) column (chain.decode_blankEast column),
    project_decode]

/-- A proof is obtained at admission and is erased by compiled evaluation. -/
abbrev Checked (rule : Rule) (width : Nat) := { chain : SeamChain width // chain.verify rule = true }

def admit (rule : Rule) (chain : SeamChain width) : Option (Checked rule width) :=
  if good : chain.verify rule = true then some ⟨chain,good⟩ else none

def Checked.joinWith (rule : Rule) (left : Checked rule width) (cut : Int) (right : Checked rule width)
    (good : verifyJoin rule left.val cut right.val = true) : Checked rule width :=
  ⟨left.val.append cut right.val,by rw [verify_append,left.property,right.property,good]; rfl⟩

def Checked.join? (rule : Rule) (left : Checked rule width) (cut : Int) (right : Checked rule width) :
    Option (Checked rule width) :=
  if good : verifyJoin rule left.val cut right.val = true then some (left.joinWith rule cut right good)
  else none

theorem Checked.join_iff (rule : Rule) (left : Checked rule width) (cut : Int) (right : Checked rule width) :
    (left.join? rule cut right).isSome = true ↔ (left.val.append cut right.val).verify rule = true := by
  simp only [Checked.join?,verify_append,left.property,right.property,Bool.and_self,Bool.true_and]
  split <;> simp_all

end SeamChain
end CVLab.CausalColumnSeam.ExteriorCut.MovingBand
