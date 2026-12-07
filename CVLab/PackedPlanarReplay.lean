import CVLab.FinitePatterns
import Init.Data.BitVec.Lemmas

namespace CVLab

/-- A row-major finite observation rectangle. Padding is checked before
    each update, so the replay denotes evolution on the whole plane. -/
structure PlanarRaster where
  origin : Point
  width : Nat
  height : Nat

namespace PlanarRaster

def capacity (box : PlanarRaster) : Nat := box.width*box.height

def index (box : PlanarRaster) (site : Point) : Nat :=
  (site.1-box.origin.1).toNat + box.width*(site.2-box.origin.2).toNat

def contains (box : PlanarRaster) (site : Point) : Prop := inRect box.origin box.width box.height site

instance (box : PlanarRaster) (site : Point) : Decidable (box.contains site) := by
  unfold contains
  infer_instance

def read (box : PlanarRaster) (word : BitVec box.capacity) : Config :=
  fun site => decide (box.contains site) && word.getLsbD (box.index site)

private theorem nonempty_width {box : PlanarRaster} {p : Point} (inside : box.contains p) : 0 < box.width := by
  change inRect box.origin box.width box.height p at inside
  omega

theorem index_injective {box : PlanarRaster} {p q : Point} (hp : box.contains p) (hq : box.contains q)
    (same : box.index p = box.index q) : p = q := by
  have positive := nonempty_width hp
  change inRect box.origin box.width box.height p at hp
  change inRect box.origin box.width box.height q at hq
  have xp : (p.1-box.origin.1).toNat < box.width := by omega
  have xq : (q.1-box.origin.1).toNat < box.width := by omega
  have x := congrArg (· % box.width) same
  have y := congrArg (· / box.width) same
  simp [index,Nat.mod_eq_of_lt xp,Nat.mod_eq_of_lt xq] at x
  simp [index,Nat.add_mul_div_left _ _ positive,Nat.div_eq_of_lt xp,Nat.div_eq_of_lt xq] at y
  exact Prod.ext (by omega) (by omega)

theorem index_lt {box : PlanarRaster} {p : Point} (inside : box.contains p) : box.index p < box.capacity := by
  change inRect box.origin box.width box.height p at inside
  let x := (p.1-box.origin.1).toNat
  let y := (p.2-box.origin.2).toNat
  have fitX : x < box.width := by dsimp [x]; omega
  have fitY : y < box.height := by dsimp [y]; omega
  have fits := Nat.mul_le_mul_left box.width (show y+1 ≤ box.height by omega)
  simp only [Nat.mul_add,Nat.mul_one] at fits
  change x+box.width*y < box.width*box.height
  omega

def encode (box : PlanarRaster) (points : List Point) : BitVec box.capacity :=
  points.foldr (fun point word => BitVec.ofNat box.capacity (2^box.index point) ||| word) 0

theorem encode_exact (box : PlanarRaster) (points : List Point) (inside : ∀ p ∈ points, box.contains p) :
    box.read (box.encode points) = finitePattern points := by
  funext site
  apply Bool.eq_iff_iff.mpr
  by_cases near : box.contains site
  · have indexBound := index_lt near
    simp only [read,near,decide_true,Bool.true_and,finitePattern,List.contains_iff_mem]
    induction points with
    | nil => simp [encode]
    | cons head rest ih =>
      have tail : ∀ p ∈ rest, box.contains p := fun p h => inside p (List.mem_cons_of_mem _ h)
      simp only [encode,List.foldr_cons,BitVec.getLsbD_or,BitVec.getLsbD_ofNat,Nat.testBit_two_pow,
        indexBound,decide_true,Bool.true_and,Bool.or_eq_true_iff,decide_eq_true_eq,List.mem_cons]
      have follows : (box.encode rest).getLsbD (box.index site) = true ↔ site ∈ rest := ih tail
      change box.index head = box.index site ∨ (box.encode rest).getLsbD (box.index site) = true ↔ _
      rw [follows]
      have same : box.index head = box.index site ↔ site = head :=
        ⟨fun h => (index_injective (inside head List.mem_cons_self) near h).symm,fun h => congrArg box.index h.symm⟩
      rw [same]
  · have absent : site ∉ points := fun h => near (inside site h)
    simp [read,near,finitePattern,List.contains_iff_mem,absent]

/-- Shift the bit at the given signed offset into each cell's position. -/
def readOffset (box : PlanarRaster) (word : BitVec box.capacity) (delta : Int) : BitVec box.capacity :=
  if 0 ≤ delta then word >>> delta.toNat else word <<< (-delta).toNat

private theorem raster_delta (box : PlanarRaster) (site offset : Point)
    (center : box.contains site) (neighbor : box.contains (add site offset)) :
    (box.index (add site offset) : Int) = box.index site + (offset.1+(box.width : Int)*offset.2) := by
  change inRect box.origin box.width box.height site at center
  change inRect box.origin box.width box.height (add site offset) at neighbor
  have x : 0 ≤ site.1-box.origin.1 := by omega
  have y : 0 ≤ site.2-box.origin.2 := by omega
  have xx : 0 ≤ (add site offset).1-box.origin.1 := by omega
  have yy : 0 ≤ (add site offset).2-box.origin.2 := by omega
  simp only [index,Int.natCast_add,Int.natCast_mul,Int.toNat_of_nonneg x,Int.toNat_of_nonneg y,
    Int.toNat_of_nonneg xx,Int.toNat_of_nonneg yy]
  simp only [add,Prod.fst,Prod.snd]
  have diff : site.2+offset.2-box.origin.2 = (site.2-box.origin.2)+offset.2 := by omega
  rw [diff,Int.mul_add]
  omega

private theorem readOffset_exact (box : PlanarRaster) (word : BitVec box.capacity) (site offset : Point)
    (center : box.contains site) (neighbor : box.contains (add site offset)) :
    (box.readOffset word (offset.1+(box.width : Int)*offset.2)).getLsbD (box.index site) =
      box.read word (add site offset) := by
  let delta := offset.1+(box.width : Int)*offset.2
  have sum : (box.index (add site offset) : Int) = box.index site+delta := raster_delta box site offset center neighbor
  have bound := index_lt center
  unfold readOffset read
  simp only [neighbor,decide_true,Bool.true_and]
  change (if 0 ≤ delta then word >>> delta.toNat else word <<< (-delta).toNat).getLsbD (box.index site) = _
  split
  · rename_i nonnegative
    rw [BitVec.getLsbD_ushiftRight]
    congr 1
    omega
  · rename_i negative
    have fits : (-delta).toNat ≤ box.index site := by omega
    have idx : box.index site-(-delta).toNat = box.index (add site offset) := by omega
    simp only [BitVec.getLsbD_shiftLeft,bound,decide_true,Bool.true_and,
      show ¬ box.index site < (-delta).toNat by omega,decide_false,Bool.not_false,idx]

private def countPlanes {w : Nat} (neighbor : List (BitVec w)) : BitVec w × BitVec w × BitVec w :=
  neighbor.foldr (fun alive (low,mid,high) =>
    let carry := alive &&& low
    (alive ^^^ low, carry ^^^ mid, (carry &&& mid) ^^^ high)) (0,0,0)

private def booleanPlanes (neighbor : List Bool) : Bool × Bool × Bool :=
  neighbor.foldr (fun alive (low,mid,high) =>
    let carry := alive && low
    (Bool.xor alive low,Bool.xor carry mid,Bool.xor (carry && mid) high)) (false,false,false)

private theorem countPlanes_read {w : Nat} (neighbor : List (BitVec w)) (i : Nat) :
    let (low,mid,high) := countPlanes neighbor
    (low.getLsbD i,mid.getLsbD i,high.getLsbD i) = booleanPlanes (neighbor.map (·.getLsbD i)) := by
  induction neighbor with
  | nil => simp [countPlanes,booleanPlanes]
  | cons head tail ih =>
    let carry (next : Bool) (planes : Bool × Bool × Bool) :=
      (Bool.xor next planes.1,Bool.xor (next && planes.1) planes.2.1,
        Bool.xor (next && planes.1 && planes.2.1) planes.2.2)
    have changePlanes := congrArg (carry (head.getLsbD i)) ih
    simpa only [countPlanes,booleanPlanes,List.foldr_cons,List.map_cons,carry,BitVec.getLsbD_xor,BitVec.getLsbD_and]
      using changePlanes

private def planeNumber (planes : Bool × Bool × Bool) : Nat :=
  bit planes.1 + 2*bit planes.2.1 + 4*bit planes.2.2

private theorem booleanPlanes_number (neighbor : List Bool) :
    planeNumber (booleanPlanes neighbor) = (neighbor.countP id)%8 := by
  induction neighbor with
  | nil => rfl
  | cons head tail ih =>
    have addOne : ∀ a b c incoming : Bool,
        planeNumber (Bool.xor incoming a,Bool.xor (incoming && a) b,Bool.xor (incoming && a && b) c) =
          (planeNumber (a,b,c)+bit incoming)%8 := by decide +kernel
    change planeNumber (Bool.xor head _,Bool.xor (head && _) _,
      Bool.xor (head && _ && _) _) = _
    rw [addOne]
    change (planeNumber (booleanPlanes tail) + bit head)%8 = _
    rw [ih]
    simp only [List.countP_cons,bit,id_eq]
    split <;> omega

/-- The Life-like truth table applied independently to each bit position. -/
def packedLifeLike (sixBirth : Bool) (centers : BitVec w) (neighbors : List (BitVec w)) : BitVec w :=
  let (low,mid,high) := countPlanes neighbors
  let usual := (low ||| centers) &&& mid &&& ~~~high
  if sixBirth then usual ||| (~~~centers &&& ~~~low &&& mid &&& high) else usual

theorem packedLifeLike_bit (sixBirth : Bool) (centers : BitVec w) (neighbors : List (BitVec w))
    (short : neighbors.length ≤ 8) (i : Nat) (inside : i < w) :
    (packedLifeLike sixBirth centers neighbors).getLsbD i =
      (if sixBirth then highLife else life) (centers.getLsbD i)
        ((neighbors.map (·.getLsbD i)).countP id) := by
  let bits := neighbors.map (·.getLsbD i)
  let planes := countPlanes neighbors
  have simple := countPlanes_read neighbors i
  have number := congrArg planeNumber simple
  change planeNumber (planes.1.getLsbD i,planes.2.1.getLsbD i,planes.2.2.getLsbD i) =
    planeNumber (booleanPlanes bits) at number
  rw [booleanPlanes_number] at number
  have positive : bits.countP id ≤ bits.length := List.countP_le_length
  have bound : bits.countP id < 9 := by
    have length : bits.length = neighbors.length := List.length_map ..
    omega
  have truth : ∀ (flag alive low mid high : Bool) (count : Fin 9),
      planeNumber (low,mid,high) = count.val%8 →
      (if flag then ((low || alive) && mid && !high) || (!alive && !low && mid && high)
       else (low || alive) && mid && !high) = (if flag then highLife else life) alive count.val := by
    decide +kernel
  have checked := truth sixBirth (centers.getLsbD i) (planes.1.getLsbD i) (planes.2.1.getLsbD i)
    (planes.2.2.getLsbD i) ⟨_,bound⟩ number
  cases sixBirth <;> simp only [packedLifeLike,planes,BitVec.getLsbD_and,BitVec.getLsbD_or,
    BitVec.getLsbD_not,inside,decide_true,Bool.true_and,if_false,if_true,Bool.false_eq_true] at checked ⊢ <;>
    exact checked

/-- Three bit planes store the neighbor count modulo eight. Counts zero
    and eight have identical output in both supported rules. -/
def stepWord (box : PlanarRaster) (sixBirth : Bool) (word : BitVec box.capacity) : BitVec box.capacity :=
  packedLifeLike sixBirth word (moore.map fun delta => box.readOffset word (delta.1+(box.width : Int)*delta.2))

def rasterRule (sixBirth : Bool) : Rule := if sixBirth then highLife else life

theorem stepWord_inside (box : PlanarRaster) (sixBirth : Bool) (word : BitVec box.capacity)
    (site : Point) (center : box.contains site) (neighbors : ∀ d ∈ moore, box.contains (add site d)) :
    box.read (box.stepWord sixBirth word) site = step (rasterRule sixBirth) (box.read word) site := by
  let point := box.index site
  let readBits := moore.map fun delta => box.readOffset word (delta.1+(box.width : Int)*delta.2)
  let localBits := moore.map fun delta => box.read word (add site delta)
  have coordinates : readBits.map (·.getLsbD point) = localBits := by
    simp only [readBits,localBits,List.map_map]
    apply List.map_congr_left
    intro d member
    exact readOffset_exact box word site d center (neighbors d member)
  have correctCount : localBits.countP id = neighborCount (box.read word) site := by
    simp [localBits,List.countP_map,neighborCount,List.countP_eq_length_filter,Function.comp_def,List.filter_map]
  have value := packedLifeLike_bit sixBirth word readBits (by simp [readBits,moore]) point (index_lt center)
  rw [coordinates,correctCount] at value
  simpa only [read,center,decide_true,Bool.true_and,stepWord,step,rasterRule] using value

def inset (box : PlanarRaster) (margin : Nat) (site : Point) : Prop :=
  box.origin.1+margin ≤ site.1 ∧ site.1+(margin : Int) < box.origin.1+box.width ∧
  box.origin.2+margin ≤ site.2 ∧ site.2+(margin : Int) < box.origin.2+box.height

instance (box : PlanarRaster) (margin : Nat) (site : Point) : Decidable (box.inset margin site) := by
  unfold inset
  infer_instance

private theorem inset_contains {box : PlanarRaster} {margin : Nat} {site : Point} (near : box.inset margin site) :
    box.contains site := by
  unfold inset at near
  unfold contains
  omega

private def coordinates (box : PlanarRaster) : List Point :=
  (List.finRange box.width).flatMap fun x =>
    (List.finRange box.height).map fun y => rectPoint box.origin x y

private theorem mem_coordinates {box : PlanarRaster} {site : Point} :
    site ∈ box.coordinates ↔ box.contains site := by
  simp only [coordinates,List.mem_flatMap,List.mem_map]
  constructor
  · rintro ⟨x,_,y,_,rfl⟩
    have hx := x.isLt
    have hy := y.isLt
    simp only [contains,rectPoint,Prod.fst,Prod.snd]
    omega
  · intro contained
    obtain ⟨x,y,rfl⟩ := represented_in_rect contained
    exact ⟨x,List.mem_ofFn.mpr ⟨x,rfl⟩,y,List.mem_ofFn.mpr ⟨y,rfl⟩,rfl⟩

private def mask (box : PlanarRaster) (use : Point → Bool) : BitVec box.capacity :=
  box.encode (box.coordinates.filter use)

private theorem mask_read (box : PlanarRaster) (use : Point → Bool) (site : Point) (inside : box.contains site) :
    (box.mask use).getLsbD (box.index site) = use site := by
  have there : ∀ point ∈ box.coordinates.filter use, box.contains point :=
    fun point member => mem_coordinates.mp (List.mem_filter.mp member).1
  have equality := congrFun (box.encode_exact _ there) site
  change box.read (box.mask use) site = _ at equality
  apply Bool.eq_iff_iff.mpr
  have same : box.read (box.mask use) site = true ↔ finitePattern (box.coordinates.filter use) site = true := by
    rw [equality]
  simpa [read,inside,finitePattern,List.contains_iff_mem,List.mem_filter,mem_coordinates] using same

private def interiorMask (box : PlanarRaster) (margin : Nat) : BitVec box.capacity :=
  box.mask (fun site => decide (box.inset margin site))

private def edgeMask (box : PlanarRaster) : BitVec box.capacity :=
  box.mask (fun site => !(decide (box.inset 2 site)))

private theorem clear_implies {box : PlanarRaster} {word : BitVec box.capacity}
    (clear : word &&& box.edgeMask = 0) (site : Point) (outside : ¬ box.inset 2 site) :
    box.read word site = false := by
  by_cases inside : box.contains site
  · have edge := box.mask_read (fun point => !(decide (box.inset 2 point))) site inside
    have ends : box.edgeMask.getLsbD (box.index site) = true := by simpa [edgeMask,outside] using edge
    have zero := congrArg (fun (value : BitVec box.capacity) => value.getLsbD (box.index site)) clear
    simpa [read,inside,ends] using zero
  · simp [read,inside]

private theorem stepClip_exact (box : PlanarRaster) (sixBirth : Bool) (word : BitVec box.capacity)
    (safe : word &&& box.edgeMask = 0) :
    box.read (box.stepWord sixBirth word &&& box.interiorMask 1) = step (rasterRule sixBirth) (box.read word) := by
  funext site
  have quiet : rasterRule sixBirth false 0 = false := by cases sixBirth <;> decide
  by_cases inside : box.inset 1 site
  · have cell := inset_contains inside
    have proper : ∀ d ∈ moore, box.contains (add site d) := by
      intro d listed
      have near := moore_bounds listed
      unfold inset at inside
      simp only [contains,add,Prod.fst,Prod.snd]
      omega
    have maskValue := box.mask_read (fun p => decide (box.inset 1 p)) site cell
    have one : (box.interiorMask 1).getLsbD (box.index site) = true := by
      simpa [interiorMask,inside] using maskValue
    have reads := box.stepWord_inside sixBirth word site cell proper
    simpa only [read,cell,decide_true,Bool.true_and,BitVec.getLsbD_and,one,Bool.and_true] using reads
  · have blank : ∀ q, q = site ∨ (∃ d ∈ moore, q = add site d) → box.read word q = false := by
      intro point contact
      apply clear_implies safe
      intro internal
      apply inside
      unfold inset at internal ⊢
      rcases contact with rfl | ⟨d,listed,rfl⟩
      · omega
      · have near := moore_bounds listed
        simp only [add,Prod.fst,Prod.snd] at internal
        omega
    have count : neighborCount (box.read word) site = 0 := by
      unfold neighborCount
      have empty : moore.filter (fun d => box.read word (add site d)) = [] :=
        List.filter_eq_nil_iff.mpr fun d listed => by simp [blank _ (Or.inr ⟨d,listed,rfl⟩)]
      rw [empty]
      rfl
    rw [step,blank site (Or.inl rfl),count,quiet]
    by_cases contained : box.contains site
    · have maskValue := box.mask_read (fun p => decide (box.inset 1 p)) site contained
      have zero : (box.interiorMask 1).getLsbD (box.index site) = false := by
        simpa [interiorMask,inside] using maskValue
      simp [read,contained,zero]
    · simp [read,contained]

/-- Reject any run that reaches the two-cell outer band before an update.
    Every accepted word denotes exact evolution on the whole plane. -/
@[nospecialize] private def replayWords (box : PlanarRaster) (sixBirth : Bool)
    (edge core : BitVec box.capacity) : Nat → BitVec box.capacity → Option (BitVec box.capacity)
  | 0, word => some word
  | time+1, word =>
    if (word &&& edge) == 0 then box.replayWords sixBirth edge core time (box.stepWord sixBirth word &&& core)
    else none

def replay (box : PlanarRaster) (sixBirth : Bool) (time : Nat) (word : BitVec box.capacity) :
    Option (BitVec box.capacity) :=
  box.replayWords sixBirth box.edgeMask (box.interiorMask 1) time word

private theorem replayWords_prefix (box : PlanarRaster) (sixBirth : Bool) (edge core : BitVec box.capacity)
    (short long : Nat) (within : short ≤ long) {input output : BitVec box.capacity}
    (run : box.replayWords sixBirth edge core long input = some output) :
    ∃ intermediate, box.replayWords sixBirth edge core short input = some intermediate := by
  induction short generalizing long input with
  | zero => exact ⟨input,rfl⟩
  | succ short ih =>
    cases long with
    | zero => omega
    | succ long =>
      simp only [replayWords] at run ⊢
      split at run
      · rename_i safe
        rw [if_pos safe]
        exact ih long (by omega) run
      · contradiction

/-- An accepted replay certifies every earlier packed state of the same run. -/
theorem replay_prefix (box : PlanarRaster) (sixBirth : Bool) {short long : Nat} (within : short ≤ long)
    {input output : BitVec box.capacity} (run : box.replay sixBirth long input = some output) :
    ∃ intermediate, box.replay sixBirth short input = some intermediate :=
  box.replayWords_prefix sixBirth box.edgeMask (box.interiorMask 1) short long within run

theorem replay_exact (box : PlanarRaster) (sixBirth : Bool) (time : Nat)
    (input output : BitVec box.capacity) (accepted : box.replay sixBirth time input = some output) :
    evolve (rasterRule sixBirth) time (box.read input) = box.read output := by
  induction time generalizing input with
  | zero =>
    simp only [replay,replayWords,Option.some.injEq] at accepted
    subst input
    rfl
  | succ time ih =>
    unfold replay at accepted
    rw [replayWords] at accepted
    split at accepted
    · rename_i checked
      have eq := box.stepClip_exact sixBirth input (beq_iff_eq.mp checked)
      have next := ih (box.stepWord sixBirth input &&& box.interiorMask 1) accepted
      rw [eq] at next
      have elapsed := evolve_add (rasterRule sixBirth) 1 time (box.read input)
      exact (by simpa only [show 1+time = time+1 by omega] using elapsed.trans next)
    · contradiction

/-- Compare selected finite patterns by an exact whole-plane replay. -/
@[nospecialize] def checksEvolution (box : PlanarRaster) (sixBirth : Bool) (time : Nat)
    (input output : List Point) : Bool :=
  input.all (fun p => decide (box.contains p)) &&
    output.all (fun p => decide (box.contains p)) &&
      (box.replay sixBirth time (box.encode input) == some (box.encode output))

theorem checksEvolution_sound {box : PlanarRaster} {sixBirth : Bool} {time : Nat} {input output : List Point}
    (passed : box.checksEvolution sixBirth time input output = true) :
    evolve (rasterRule sixBirth) time (finitePattern input) = finitePattern output := by
  unfold checksEvolution at passed
  simp only [Bool.and_eq_true_iff,List.all_eq_true,decide_eq_true_eq,beq_iff_eq] at passed
  obtain ⟨⟨fitsInput,fitsOutput⟩,run⟩ := passed
  rw [← box.encode_exact input fitsInput,← box.encode_exact output fitsOutput]
  exact box.replay_exact sixBirth time _ _ run

@[nospecialize] def checksReading (box : PlanarRaster) (sixBirth : Bool) (time : Nat)
    (input : List Point) (site : Point) (wanted : Bool) : Bool :=
  input.all (fun p => decide (box.contains p)) &&
    ((box.replay sixBirth time (box.encode input)).any fun word => box.read word site == wanted)

theorem checksReading_sound {box : PlanarRaster} {sixBirth : Bool} {time : Nat} {input : List Point}
    {site : Point} {wanted : Bool} (passed : box.checksReading sixBirth time input site wanted = true) :
    evolve (rasterRule sixBirth) time (finitePattern input) site = wanted := by
  unfold checksReading at passed
  simp only [Bool.and_eq_true_iff,List.all_eq_true,decide_eq_true_eq] at passed
  obtain ⟨fits,seen⟩ := passed
  cases run : box.replay sixBirth time (box.encode input) with
  | none => simp [run,Option.any] at seen
  | some word =>
    have read : box.read word site = wanted := by simpa [run,Option.any] using seen
    rw [← box.encode_exact input fits,box.replay_exact sixBirth time _ _ run,read]

@[nospecialize] def checksSlice (box : PlanarRaster) (sixBirth : Bool) (time : Nat)
    (input : List Point) (demand : List (Point × Bool)) : Bool :=
  input.all (fun p => decide (box.contains p)) &&
    ((box.replay sixBirth time (box.encode input)).any fun word =>
      demand.all fun wanted => box.read word wanted.1 == wanted.2)

theorem checksSlice_sound {box : PlanarRaster} {sixBirth : Bool} {time : Nat} {input : List Point}
    {demand : List (Point × Bool)} (passed : box.checksSlice sixBirth time input demand = true) :
    ∀ readout ∈ demand, evolve (rasterRule sixBirth) time (finitePattern input) readout.1 = readout.2 := by
  intro readout member
  unfold checksSlice at passed
  simp only [Bool.and_eq_true_iff,List.all_eq_true,decide_eq_true_eq] at passed
  obtain ⟨fits,seen⟩ := passed
  cases run : box.replay sixBirth time (box.encode input) with
  | none => simp [run,Option.any] at seen
  | some word =>
    have checked : demand.all (fun wanted => box.read word wanted.1 == wanted.2) = true := by
      simpa only [run,Option.any] using seen
    rw [← box.encode_exact input fits,box.replay_exact sixBirth time _ _ run]
    exact beq_iff_eq.mp (List.all_eq_true.mp checked readout member)

@[nospecialize] private def containedWords (box : PlanarRaster) (sixBirth : Bool)
    (edge core forbidden : BitVec box.capacity) : Nat → BitVec box.capacity → Bool
  | 0, word => (word &&& forbidden) == 0
  | time+1, word => ((word &&& forbidden) == 0) && ((word &&& edge) == 0) &&
      box.containedWords sixBirth edge core forbidden time (box.stepWord sixBirth word &&& core)

private theorem live_in_mask {box : PlanarRaster} {word : BitVec box.capacity} {use : Point → Bool} {p : Point}
    (clear : (word &&& box.mask (fun q => !use q)) = 0) (active : box.read word p = true) : use p = true := by
  have ⟨inside,lives⟩ := Bool.and_eq_true_iff.mp active
  have excluded := box.mask_read (fun q => !use q) p (of_decide_eq_true inside)
  have bits := congrArg (fun (v : BitVec box.capacity) => v.getLsbD (box.index p)) clear
  change (word &&& box.mask (fun q => !use q)).getLsbD (box.index p) = (0#box.capacity).getLsbD (box.index p) at bits
  simp only [BitVec.getLsbD_and,BitVec.getLsbD_zero,lives,excluded,Bool.true_and] at bits
  cases chosen : use p <;> simp [chosen] at bits ⊢

private theorem containedWords_sound (box : PlanarRaster) (sixBirth : Bool) (use : Point → Bool)
    (time : Nat) (word : BitVec box.capacity)
    (verified : box.containedWords sixBirth box.edgeMask (box.interiorMask 1) (box.mask (fun p => !use p)) time word = true) :
    ∀ tick ≤ time, ∀ p, evolve (rasterRule sixBirth) tick (box.read word) p = true → use p = true := by
  induction time generalizing word with
  | zero =>
    intro tick bound p active
    have zero : tick = 0 := by omega
    subst tick
    exact live_in_mask (beq_iff_eq.mp verified) active
  | succ time ih =>
    have ⟨⟨current,safe⟩,remainder⟩ := Bool.and_eq_true_iff.mp verified |>.imp Bool.and_eq_true_iff.mp id
    intro tick bound p active
    cases tick with
    | zero =>
      exact live_in_mask (beq_iff_eq.mp current) active
    | succ tick =>
      have finish := ih _ remainder tick (by omega) p
      apply finish
      rw [box.stepClip_exact _ _ (beq_iff_eq.mp safe)]
      have count := congrFun (evolve_add (rasterRule sixBirth) 1 tick (box.read word)) p
      rw [show 1+tick = tick+1 by omega] at count
      exact count.symm.trans active

/-- Check an invariant support mask throughout a finite prefix, using a
    single replay. The interface may be any executable property of a site. -/
@[nospecialize] def checksContained (box : PlanarRaster) (sixBirth : Bool) (time : Nat)
    (input : List Point) (use : Point → Bool) : Bool :=
  input.all (fun p => decide (box.contains p)) &&
    box.containedWords sixBirth box.edgeMask (box.interiorMask 1) (box.mask (fun p => !use p)) time (box.encode input)

theorem checksContained_sound {box : PlanarRaster} {sixBirth : Bool} {time : Nat} {input : List Point}
    {use : Point → Bool} (passed : box.checksContained sixBirth time input use = true) :
    ∀ tick ≤ time, ∀ p, evolve (rasterRule sixBirth) tick (finitePattern input) p = true → use p = true := by
  have ⟨inputFits,run⟩ := Bool.and_eq_true_iff.mp passed
  rw [← box.encode_exact input (fun p member => of_decide_eq_true (List.all_eq_true.mp inputFits p member))]
  exact box.containedWords_sound sixBirth use time (box.encode input) run

@[nospecialize] def checksContainedFrom (box : PlanarRaster) (sixBirth : Bool) (start time : Nat)
    (input : List Point) (use : Point → Bool) : Bool :=
  input.all (fun p => decide (box.contains p)) &&
    ((box.replay sixBirth start (box.encode input)).any fun word =>
      box.containedWords sixBirth box.edgeMask (box.interiorMask 1) (box.mask (fun p => !use p)) time word)

theorem checksContainedFrom_sound {box : PlanarRaster} {sixBirth : Bool} {start time : Nat} {input : List Point}
    {use : Point → Bool} (passed : box.checksContainedFrom sixBirth start time input use = true) :
    ∀ tick ≤ time, ∀ p, evolve (rasterRule sixBirth) (start+tick) (finitePattern input) p = true → use p = true := by
  have ⟨fits,seen⟩ := Bool.and_eq_true_iff.mp passed
  cases run : box.replay sixBirth start (box.encode input) with
  | none => simp [run,Option.any] at seen
  | some boundary =>
    have verified : box.containedWords sixBirth box.edgeMask (box.interiorMask 1) (box.mask (fun p => !use p))
        time boundary = true := by simpa only [run,Option.any] using seen
    rw [← box.encode_exact input (fun p member => of_decide_eq_true (List.all_eq_true.mp fits p member))]
    intro tick bound p active
    rw [evolve_add,box.replay_exact sixBirth start _ _ run] at active
    exact box.containedWords_sound _ _ _ _ verified tick bound p active

/-- Check site bounds that vary with a finite clock phase in one replay.
    Each phase mask is built once and reused on all its visits. -/
@[nospecialize] private def phaseContainedWords (box : PlanarRaster) (sixBirth : Bool)
    (edge core : BitVec box.capacity) (forbidden : Nat → BitVec box.capacity) :
    Nat → Nat → BitVec box.capacity → Bool
  | 0, age, word => (word &&& forbidden age) == 0
  | time+1, age, word => ((word &&& forbidden age) == 0) && ((word &&& edge) == 0) &&
      box.phaseContainedWords sixBirth edge core forbidden time (age+1) (box.stepWord sixBirth word &&& core)

private theorem phaseContainedWords_sound (box : PlanarRaster) (sixBirth : Bool) (use : Nat → Point → Bool)
    (forbidden : Nat → BitVec box.capacity)
    (maskByAge : ∀ age, forbidden age = box.mask (fun p => !use age p))
    (time age : Nat) (word : BitVec box.capacity)
    (verified : box.phaseContainedWords sixBirth box.edgeMask (box.interiorMask 1) forbidden time age word = true) :
    ∀ tick ≤ time, ∀ p, evolve (rasterRule sixBirth) tick (box.read word) p = true → use (age+tick) p = true := by
  induction time generalizing age word with
  | zero =>
    intro tick bound p active
    have zero : tick = 0 := by omega
    subst tick
    rw [phaseContainedWords,maskByAge] at verified
    exact live_in_mask (beq_iff_eq.mp verified) active
  | succ time ih =>
    have ⟨⟨current,safe⟩,remainder⟩ := Bool.and_eq_true_iff.mp verified |>.imp Bool.and_eq_true_iff.mp id
    intro tick bound p active
    cases tick with
    | zero =>
      rw [maskByAge] at current
      exact live_in_mask (beq_iff_eq.mp current) active
    | succ tick =>
      rw [show age+(tick+1) = age+1+tick by omega]
      apply ih (age+1) _ remainder tick (by omega) p
      rw [box.stepClip_exact _ _ (beq_iff_eq.mp safe)]
      have count := congrFun (evolve_add (rasterRule sixBirth) 1 tick (box.read word)) p
      rw [show 1+tick = tick+1 by omega] at count
      exact count.symm.trans active

@[nospecialize] def checksPhaseContained (box : PlanarRaster) (sixBirth : Bool) (time : Nat)
    (input : List Point) {period : Nat} (positive : 0 < period) (use : Fin period → Point → Bool) : Bool :=
  let masks : List (BitVec box.capacity) := List.ofFn fun phase => box.mask (fun p => !use phase p)
  input.all (fun p => decide (box.contains p)) &&
    box.phaseContainedWords sixBirth box.edgeMask (box.interiorMask 1)
      (fun age => masks[age%period]'(by rw [List.length_ofFn]; exact Nat.mod_lt _ positive)) time 0 (box.encode input)

theorem checksPhaseContained_sound {box : PlanarRaster} {sixBirth : Bool} {time : Nat} {input : List Point}
    {period : Nat} {positive : 0 < period} {use : Fin period → Point → Bool}
    (passed : box.checksPhaseContained sixBirth time input positive use = true) :
    ∀ tick ≤ time, ∀ p, evolve (rasterRule sixBirth) tick (finitePattern input) p = true →
      use ⟨tick%period,Nat.mod_lt _ positive⟩ p = true := by
  have ⟨inputFits,run⟩ := Bool.and_eq_true_iff.mp passed
  rw [← box.encode_exact input (fun p member => of_decide_eq_true (List.all_eq_true.mp inputFits p member))]
  let byPhase := fun age p => use ⟨age%period,Nat.mod_lt _ positive⟩ p
  have masks : ∀ age, (List.ofFn (fun phase => box.mask (fun p => !use phase p)))[age%period]'
      (by rw [List.length_ofFn]; exact Nat.mod_lt _ positive) = box.mask (fun p => !byPhase age p) := by
    intro age
    rw [List.getElem_ofFn]
  simpa only [Nat.zero_add] using box.phaseContainedWords_sound sixBirth byPhase _ masks time 0 _ run

end PlanarRaster

end CVLab
