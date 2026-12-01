import CVLab.IntervalCells
import CVLab.OneColumnEndpointCuts

namespace CVLab.CausalColumnSeam.ExteriorCut.BlankWestRuns.Inverse
namespace SparseInterval

open IntervalCells

/-- A four-bit table constraining the pair of observed boundary cells. -/
structure Mask where
  dark : Bool
  east : Bool
  west : Bool
  both : Bool

def Mask.test (mask : Mask) : Bool × Bool → Bool
  | (false,false) => mask.dark
  | (false,true) => mask.east
  | (true,false) => mask.west
  | (true,true) => mask.both

structure Probe where
  time : Nat
  row : Int
  accepts : Mask

def Probe.read (probe : Probe) (ends : Int × Int) : Bool × Bool :=
  seen (phasePredict probe.time ends.1 ends.2) probe.row

def score (probes : List Probe) (ends : Int × Int) : Bool :=
  probes.all fun probe => probe.accepts.test (probe.read ends)

def cuts : List Probe → EndpointCuts
  | [] => ⟨[],[],[]⟩
  | probe::rest => (queryCuts probe.time probe.row).combine (cuts rest)

theorem cuts_size (probes : List Probe) :
    (cuts probes).start.length ≤ 16*probes.length ∧
    (cuts probes).stop.length ≤ 2*probes.length ∧
    (cuts probes).span.length ≤ 18*probes.length := by
  induction probes with
  | nil => simp [cuts]
  | cons first rest prior =>
    have bounds := queryCuts_size first.time first.row
    simp only [cuts,EndpointCuts.combine,List.length_append,List.length_cons]
    obtain ⟨a,b,c⟩ := bounds
    obtain ⟨d,e,f⟩ := prior
    omega

theorem score_agrees (probes : List Probe) (left right : Int × Int)
    (same : (cuts probes).Agree left.1 left.2 right.1 right.2) :
    score probes left = score probes right := by
  induction probes with
  | nil => rfl
  | cons first rest prior =>
    have ⟨a,b⟩ := (EndpointCuts.agree_combine _ _ _ _ _ _).mp same
    have read := query_agrees first.time first.row left.1 left.2 right.1 right.2 a
    simp only [score,List.all_cons]
    rw [show first.read left = first.read right from read]
    exact congrArg (_ && ·) (prior b)

def subcells (domain : Cell) (boundaries : EndpointCuts) : List Cell :=
  let starts := partition ⟨domain.loMin,domain.loMax⟩ boundaries.start
  let stops := partition ⟨domain.hiMin,domain.hiMax⟩ boundaries.stop
  let spans := partition ⟨domain.spanMin,domain.spanMax⟩ boundaries.span
  starts.flatMap fun lo => stops.flatMap fun hi =>
    spans.map fun span => ⟨lo.low,lo.high,hi.low,hi.high,span.low,span.high⟩

theorem subcells_complete (domain : Cell) (boundaries : EndpointCuts) (ends : Int × Int)
    (inside : Allows domain ends.1 ends.2) :
    ∃ cell ∈ subcells domain boundaries, Allows cell ends.1 ends.2 := by
  have ⟨lo,loMem,loFits⟩ := partition_complete ⟨domain.loMin,domain.loMax⟩ boundaries.start ends.1 ⟨inside.1,inside.2.1⟩
  have ⟨hi,hiMem,hiFits⟩ := partition_complete ⟨domain.hiMin,domain.hiMax⟩ boundaries.stop ends.2 ⟨inside.2.2.1,inside.2.2.2.1⟩
  have ⟨span,spanMem,spanFits⟩ := partition_complete ⟨domain.spanMin,domain.spanMax⟩ boundaries.span (ends.2-ends.1) inside.2.2.2.2
  exact ⟨_,List.mem_flatMap.mpr ⟨lo,loMem,List.mem_flatMap.mpr
    ⟨hi,hiMem,List.mem_map.mpr ⟨span,spanMem,rfl⟩⟩⟩,
    ⟨loFits.1,loFits.2,hiFits.1,hiFits.2,spanFits.1,spanFits.2⟩⟩

theorem subcells_sound (domain : Cell) (boundaries : EndpointCuts) (cell : Cell)
    (listed : cell ∈ subcells domain boundaries) (ends other : Int × Int)
    (inside : Allows cell ends.1 ends.2) (otherInside : Allows cell other.1 other.2) :
    Allows domain ends.1 ends.2 ∧ (boundaries.Agree ends.1 ends.2 other.1 other.2) := by
  obtain ⟨lo,loMem,rest⟩ := List.mem_flatMap.mp listed
  obtain ⟨hi,hiMem,rest⟩ := List.mem_flatMap.mp rest
  obtain ⟨span,spanMem,rfl⟩ := List.mem_map.mp rest
  have l := partition_sound _ boundaries.start lo loMem ends.1 ⟨inside.1,inside.2.1⟩
  have h := partition_sound _ boundaries.stop hi hiMem ends.2 ⟨inside.2.2.1,inside.2.2.2.1⟩
  have s := partition_sound _ boundaries.span span spanMem (ends.2-ends.1) inside.2.2.2.2
  have l' := partition_sound _ boundaries.start lo loMem other.1 ⟨otherInside.1,otherInside.2.1⟩
  have h' := partition_sound _ boundaries.stop hi hiMem other.2 ⟨otherInside.2.2.1,otherInside.2.2.2.1⟩
  have s' := partition_sound _ boundaries.span span spanMem (other.2-other.1) otherInside.2.2.2.2
  have join {list : List Int} {a b c : Int} (u : SameCuts list a b) (v : SameCuts list c b) :
      SameCuts list a c := fun cut mem =>
    ⟨(u cut mem).1.trans (v cut mem).1.symm,(u cut mem).2.trans (v cut mem).2.symm⟩
  exact ⟨⟨l.1.1,l.1.2,h.1.1,h.1.2,s.1.1,s.1.2⟩,join l.2 l'.2,join h.2 h'.2,join s.2 s'.2⟩

theorem subcells_size (domain : Cell) (boundaries : EndpointCuts) :
    (subcells domain boundaries).length ≤
      (2*boundaries.start.length+1)*(2*boundaries.stop.length+1)*(2*boundaries.span.length+1) := by
  have flatLength {α β : Type} (items : List α) (f : α → List β) (n : Nat)
      (len : ∀ x, (f x).length = n) : (items.flatMap f).length = items.length*n := by
    induction items with
    | nil => simp
    | cons head tail prior =>
      simp [List.flatMap_cons,len,prior,Nat.succ_mul,Nat.add_comm]
  unfold subcells
  dsimp only
  rw [flatLength _ _ (_ * _) (fun lo => flatLength _ _ _ (fun hi => List.length_map ..))]
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul (Nat.mul_le_mul (partition_size ..) (partition_size ..)) (partition_size ..)

theorem search_size (domain : Cell) (probes : List Probe) :
    (subcells domain (cuts probes)).length ≤
      (32*probes.length+1)*(4*probes.length+1)*(36*probes.length+1) := by
  have ⟨l,h,s⟩ := cuts_size probes
  exact Nat.le_trans (subcells_size ..)
    (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega))

/-- Search one arithmetic representative per feasible cell, checking every query
    against that same pair of endpoints. -/
def solve (domain : Cell) (probes : List Probe) : Option (Int × Int) :=
  ((subcells domain (cuts probes)).filterMap earliest).find? (score probes)

theorem solve_sound (domain : Cell) (probes : List Probe) (ends : Int × Int)
    (found : solve domain probes = some ends) :
    Allows domain ends.1 ends.2 ∧ score probes ends = true := by
  have good := List.find?_some found
  obtain ⟨cell,listed,foundCell⟩ := List.mem_filterMap.mp (List.mem_of_find?_eq_some found)
  have fit := (earliest_sound _ _ _ foundCell).1
  exact ⟨(subcells_sound domain _ cell listed ends ends fit fit).1,good⟩

theorem solve_complete (domain : Cell) (probes : List Probe) (ends : Int × Int)
    (inside : Allows domain ends.1 ends.2) (good : score probes ends = true) :
    (solve domain probes).isSome = true := by
  obtain ⟨cell,listed,fit⟩ := subcells_complete domain (cuts probes) ends inside
  obtain ⟨other,found⟩ := Option.isSome_iff_exists.mp (earliest_complete _ _ _ fit)
  have otherFit := (earliest_sound _ _ _ found).1
  have same := (subcells_sound domain (cuts probes) cell listed ends other fit otherFit).2
  rw [score_agrees probes ends other same] at good
  unfold solve
  cases h : (((subcells domain (cuts probes)).filterMap earliest).find? (score probes)) with
  | none =>
    have rejects := (List.find?_eq_none.mp h) other (List.mem_filterMap.mpr ⟨cell,listed,found⟩)
    simp [good] at rejects
  | some _ => rfl

theorem solve_exists (domain : Cell) (probes : List Probe) :
    (solve domain probes).isSome = true ↔
      ∃ ends : Int × Int, Allows domain ends.1 ends.2 ∧ score probes ends = true := by
  constructor
  · intro has
    obtain ⟨ends,found⟩ := Option.isSome_iff_exists.mp has
    exact ⟨ends,solve_sound domain probes ends found⟩
  · rintro ⟨ends,inside,satisfies⟩
    exact solve_complete domain probes ends inside satisfies

/-- Bound every requested backward row interval with a single number. -/
def radius : List Probe → Nat
  | [] => 0
  | probe::rest => max (probe.row.natAbs+probe.time) (radius rest)

private theorem radius_covers (probes : List Probe) (probe : Probe) (listed : probe ∈ probes) :
    probe.row.natAbs+probe.time ≤ radius probes := by
  induction probes with
  | nil => simp at listed
  | cons first rest prior =>
    rcases List.mem_cons.mp listed with rfl|tail
    · exact Nat.le_max_left ..
    · exact Nat.le_trans (prior tail) (Nat.le_max_right ..)

/-- Include one row of padding so an interval outside the observed region can
    still be represented without changing any observed bit. -/
def domain (probes : List Probe) : Cell :=
  let limit : Int := (radius probes : Int)+1
  ⟨-limit,limit,-limit,limit,-2*limit,2*limit⟩

private def clamp (limit endpoint : Int) : Int :=
  max (-limit) (min limit endpoint)

private theorem clamp_score (probes : List Probe) (lo hi : Int) :
    score probes (clamp ((radius probes : Int)+1) lo,clamp ((radius probes : Int)+1) hi) =
      score probes (lo,hi) := by
  have readEq (probe : Probe) (listed : probe ∈ probes) :
      probe.read (clamp ((radius probes : Int)+1) lo,clamp ((radius probes : Int)+1) hi) =
        probe.read (lo,hi) := by
    simp only [Probe.read,phasePredict_exact]
    have reach := radius_covers probes probe listed
    have abs := Int.natAbs_eq probe.row
    let limit : Int := (radius probes : Int)+1
    have same := run_local empty (interval (clamp limit lo) (clamp limit hi)) empty
      (interval lo hi) probe.time probe.row
    specialize same (by
      intro row low high
      refine ⟨rfl,?_⟩
      apply Bool.eq_iff_iff.mpr
      simp only [interval,decide_eq_true_eq]
      unfold clamp limit
      omega)
    exact Prod.ext same.1 same.2
  apply Bool.eq_iff_iff.mpr
  simp only [score,List.all_eq_true]
  exact ⟨fun h p mem => (readEq p mem) ▸ h p mem,
    fun h p mem => (readEq p mem).symm ▸ h p mem⟩

/-- Joint, exact search over any interval, with the empty seed represented by
    reversed endpoints. The radius is never enumerated. -/
def solveAny (probes : List Probe) : Option (Int × Int) :=
  solve (domain probes) probes

theorem solveAny_exists (probes : List Probe) :
    (solveAny probes).isSome = true ↔ ∃ ends : Int × Int, score probes ends = true := by
  rw [solveAny,solve_exists]
  constructor
  · rintro ⟨ends,_,good⟩
    exact ⟨ends,good⟩
  · rintro ⟨⟨lo,hi⟩,good⟩
    refine ⟨(clamp ((radius probes : Int)+1) lo,clamp ((radius probes : Int)+1) hi),?_,
      (clamp_score probes lo hi).trans good⟩
    unfold Allows domain clamp
    dsimp only
    omega

end SparseInterval
end CVLab.CausalColumnSeam.ExteriorCut.BlankWestRuns.Inverse
