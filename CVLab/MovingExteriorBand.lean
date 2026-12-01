import CVLab.ExteriorCutWindow
import CVLab.LocalPolynomialEvolution

namespace CVLab.CausalColumnSeam.ExteriorCut

/-- In the frame moving east one cell per generation, only the current
    column and the declared exterior columns can influence this band. -/
abbrev MovingBand (width : Nat) := Int → Fin (width+1) → Bool

def MovingBand.read (band : MovingBand width) (x : Nat) (y : Int) : Bool :=
  if h : x < width+1 then band y ⟨x,h⟩ else false

private def bandCell (rule : Rule) (a b c : Nat → Bool) (x : Nat) : Bool :=
  rule (b (x+1)) (tripleCount (a x) (b x) (c x) + (bit (a (x+1)) + bit (c (x+1))) +
    tripleCount (a (x+2)) (b (x+2)) (c (x+2)))

def MovingBand.advance (rule : Rule) (band : MovingBand width) : MovingBand width :=
  fun y x => bandCell rule (fun col => band.read col (y-1)) (fun col => band.read col y)
    (fun col => band.read col (y+1)) x.val

def MovingBand.initial (line : Int → Bool) (rows : Int → Row width) : MovingBand width :=
  fun y x => initialBit (line y) (rows y) x.val

def MovingBand.run (rule : Rule) (band : MovingBand width) : Nat → MovingBand width
  | 0 => band
  | t+1 => (run rule band t).advance rule

def MovingBand.project (grid : Config) (column : Int) : MovingBand width :=
  fun y x => grid (column+(x.val : Int),y)

private theorem blankAhead_evolve (rule : Rule) (quiet : rule false 0 = false) (grid : Config)
    (limit : Int) (blank : ∀ p, limit < p.1 → grid p = false)
    (time : Nat) (p : Point) (ahead : limit+(time : Int) < p.1) : evolve rule time grid p = false := by
  have empty (t : Nat) : evolve rule t emptyConfig = emptyConfig := by
    induction t with
    | zero => rfl
    | succ t previous => rw [evolve,previous,step_empty rule quiet]
  rw [← show evolve rule time emptyConfig p = false by rw [empty]; rfl]
  apply evolve_local
  intro q near
  exact blank q (by omega)

/-- All cells on or east of the moving ray factor through this band.
    Any configuration west of the starting column is admissible. -/
theorem MovingBand.run_project_exact {width : Nat} (rule : Rule) (quiet : rule false 0 = false)
    (grid : Config) (column : Int) (blank : ∀ p, column+(width : Int) < p.1 → grid p = false)
    (time x : Nat) (y : Int) :
    ((project (width := width) grid column).run rule time).read x y =
      evolve rule time grid (column+(time : Int)+(x : Int),y) := by
  induction time generalizing x y with
  | zero =>
    by_cases inside : x < width+1
    · simp [run,read,project,evolve,inside]
    · rw [read,dif_neg inside]
      exact (blankAhead_evolve rule quiet grid _ blank 0 _ (by simp only [Prod.fst]; omega)).symm
  | succ t earlier =>
    by_cases inside : x < width+1
    · rw [read,dif_pos inside,run,advance,evolve,step_three_columns]
      have columns (k : Nat) : ((project (width := width) grid column).run rule t).read k =
          fun j => evolve rule t grid (column+(t : Int)+(k : Int),j) := funext (earlier k)
      have left : column+(t : Int)+(x : Int) = column+((t+1 : Nat) : Int)+(x : Int)-1 := by omega
      have mid : column+(t : Int)+((x+1 : Nat) : Int) = column+((t+1 : Nat) : Int)+(x : Int) := by omega
      have right : column+(t : Int)+((x+2 : Nat) : Int) = column+((t+1 : Nat) : Int)+(x : Int)+1 := by omega
      simp only [bandCell,verticalCount,sideCount,columns,left,mid,right]
    · rw [read,dif_neg inside]
      exact (blankAhead_evolve rule quiet grid _ blank (t+1) _ (by simp only [Prod.fst]; omega)).symm

theorem MovingBand.project_run {width : Nat} (rule : Rule) (quiet : rule false 0 = false)
    (grid : Config) (column : Int) (blank : ∀ p, column+(width : Int) < p.1 → grid p = false) (time : Nat) :
    (project (width := width) grid column).run rule time =
      project (evolve rule time grid) (column+(time : Int)) := by
  funext y x
  have changeOver := run_project_exact rule quiet grid column blank time x.val y
  simpa only [read,dif_pos x.isLt,project] using changeOver

theorem MovingBand.run_exact (rule : Rule) (quiet : rule false 0 = false)
    (line : Int → Bool) (rows : Int → Row width) (time x : Nat) (y : Int) :
    ((initial line rows).run rule time).read x y =
      evolve rule time (seed line rows) ((time : Int)+(x : Int),y) := by
  have same : initial line rows = project (seed line rows) 0 := by
    funext k z
    simp [initial,project,seed,Int.toNat_ofNat]
  rw [same]
  have blank (p : Point) (outside : 0+(width : Int) < p.1) : seed line rows p = false :=
    seed_far line rows (by simpa only [Int.zero_add] using outside)
  simpa only [Int.zero_add] using run_project_exact rule quiet (seed line rows) 0 blank time x y

theorem MovingBand.run_add (rule : Rule) (band : MovingBand width) (first last : Nat) :
    band.run rule (first+last) = (band.run rule first).run rule last := by
  induction last with
  | zero => rfl
  | succ last earlier =>
    rw [Nat.add_succ,run,run,earlier]

theorem MovingBand.advance_upper (rule : Rule) (a b : MovingBand width) (first : Nat)
    (same : ∀ y (x : Fin (width+1)), first ≤ x.val → a y x = b y x) :
    ∀ y (x : Fin (width+1)), first ≤ x.val → a.advance rule y x = b.advance rule y x := by
  intro y x upper
  have readMatch (atX : Nat) (hi : first ≤ atX) : a.read atX = b.read atX := by
    funext j
    by_cases fits : atX < width+1
    · simp only [read,dif_pos fits]
      exact same j ⟨atX,fits⟩ hi
    · simp only [read,dif_neg fits]
  simp only [advance,bandCell,readMatch x.val upper,readMatch (x.val+1) (by omega),
    readMatch (x.val+2) (by omega)]

theorem MovingBand.run_upper (rule : Rule) (a b : MovingBand width) (first : Nat)
    (same : ∀ y (x : Fin (width+1)), first ≤ x.val → a y x = b y x) (time : Nat) :
    ∀ y (x : Fin (width+1)), first ≤ x.val → a.run rule time y x = b.run rule time y x := by
  induction time with
  | zero => exact same
  | succ prev earlier => exact advance_upper rule _ _ first earlier


/-- Discarding columns behind a chosen ray commutes with evolution. -/
def MovingBand.suffix (band : MovingBand width) (first : Nat) (fits : first ≤ width) :
    MovingBand (width-first) :=
  fun y x => band y ⟨first+x.val,by have := x.isLt; omega⟩

theorem MovingBand.suffix_read (band : MovingBand width) (first : Nat) (fits : first ≤ width)
    (x : Nat) (y : Int) :
    (band.suffix first fits).read x y = band.read (first+x) y := by
  by_cases inside : x < width-first+1
  · rw [read,read,dif_pos inside,dif_pos (by omega)]
    rfl
  · rw [read,read,dif_neg inside,dif_neg (by omega)]

theorem MovingBand.suffix_advance (rule : Rule) (band : MovingBand width) (first : Nat) (fits : first ≤ width) :
    (band.suffix first fits).advance rule = (band.advance rule).suffix first fits := by
  funext y x
  simp only [advance,bandCell,suffix_read,suffix,show first+(x.val+1) = first+x.val+1 by omega,
    show first+(x.val+2) = first+x.val+2 by omega]

theorem MovingBand.suffix_run (rule : Rule) (band : MovingBand width) (first : Nat) (fits : first ≤ width) (time : Nat) :
    (band.suffix first fits).run rule time = (band.run rule time).suffix first fits := by
  induction time with
  | zero => rfl
  | succ time prior => rw [run,run,prior,suffix_advance]

private theorem triple_at_most_three (a b c : Bool) : tripleCount a b c ≤ 3 := by
  cases a <;> cases b <;> cases c <;> decide

private theorem bit_at_most_one (a : Bool) : bit a ≤ 1 := by cases a <;> decide

private theorem same_below_six (center : Bool) (neighbors : Fin 6) :
    life center neighbors.val = highLife center neighbors.val := by
  revert center neighbors
  decide +kernel

theorem MovingBand.advance_agrees_outer (band : MovingBand width) (y : Int) (x : Fin (width+1))
    (outer : width ≤ x.val+1) : band.advance life y x = band.advance highLife y x := by
  have outside (j : Int) : band.read (x.val+2) j = false := by rw [read,dif_neg (by omega)]
  simp only [advance,bandCell,outside]
  apply same_below_six _ ⟨_,?_⟩
  have left := triple_at_most_three (band.read x.val (y-1)) (band.read x.val y) (band.read x.val (y+1))
  have top := bit_at_most_one (band.read (x.val+1) (y-1))
  have bottom := bit_at_most_one (band.read (x.val+1) (y+1))
  have right : tripleCount false false false = 0 := rfl
  omega

/-- The two rightmost band columns are identical in Life and HighLife
    at every time, for every band width and every initial assignment. -/
theorem MovingBand.run_agrees_outer (band : MovingBand width) (time : Nat) (y : Int) (x : Fin (width+1))
    (outer : width ≤ x.val+1) : band.run life time y x = band.run highLife time y x := by
  induction time generalizing y x with
  | zero => rfl
  | succ time prior =>
    rw [run,run]
    have same : ∀ j (c : Fin (width+1)), width-1 ≤ c.val →
        band.run life time j c = band.run highLife time j c :=
      fun j c edge => prior j c (by omega)
    rw [advance_upper life _ _ (width-1) same y x (by omega)]
    exact advance_agrees_outer _ y x outer

/-- This width-two input already distinguishes the rules in the third
    column from the right, although all farther-right columns agree. -/
def MovingBand.separatingInput : MovingBand 2 :=
  fun y x => if x.val = 0 then decide (-1 ≤ y ∧ y ≤ 1)
    else if x.val = 1 then decide (y = -1 ∨ y = 1)
    else decide (y = 0)

theorem MovingBand.advance_differs_third :
    separatingInput.advance life 0 0 = false ∧ separatingInput.advance highLife 0 0 = true := by decide +kernel

theorem MovingBand.exists_difference_third (padding : Nat) :
    ∃ band : MovingBand (padding+2), band.advance life 0 ⟨padding,by omega⟩ = false ∧
      band.advance highLife 0 ⟨padding,by omega⟩ = true := by
  let band : MovingBand (padding+2) := fun y x =>
    if fits : padding ≤ x.val then separatingInput y ⟨x.val-padding,by have := x.isLt; omega⟩ else false
  refine ⟨band,?_⟩
  have readPad (x : Nat) (y : Int) : band.read (padding+x) y = separatingInput.read x y := by
    by_cases inside : x < 3
    · rw [read,read,dif_pos (by omega),dif_pos inside]
      unfold band
      rw [dif_pos (by omega : padding ≤ padding+x)]
      congr 1
      apply Fin.ext
      change padding+x-padding = x
      omega
    · rw [read,read,dif_neg (by omega),dif_neg inside]
  have same (rule : Rule) : band.advance rule 0 ⟨padding,by omega⟩ = separatingInput.advance rule 0 0 := by
    have left (y : Int) : band.read padding y = separatingInput.read 0 y := by simpa only [Nat.add_zero] using readPad 0 y
    simp only [advance,bandCell,left,readPad,Fin.val_zero,Nat.zero_add]
  rw [same,same]
  exact advance_differs_third

namespace MovingBand

abbrev Raster (width height : Nat) := Patch (width+1) height

def sample (band : MovingBand width) (height : Nat) (origin : Int) : Raster width height :=
  .ofFn fun y => .ofFn fun x => band (origin+(y.val : Int)) x

private def rowRead (row : Vector Bool (width+1)) (x : Nat) : Bool :=
  if h : x < width+1 then row[x] else false

/-- Advance all columns, shrinking only the two vertical halo rows.
    The rows are materialized with the same width at every layer. -/
def shrink (rule : Rule) (data : Raster width (height+2)) : Raster width height :=
  .ofFn fun y =>
    let a := data[y.val]
    let b := data[y.val+1]
    let c := data[y.val+2]
    .ofFn fun x => bandCell rule (rowRead a) (rowRead b) (rowRead c) x.val

private theorem sample_read (band : MovingBand width) (height : Nat) (origin : Int)
    (row : Fin height) (x : Nat) :
    rowRead (sample band height origin)[row.val] x = band.read x (origin+(row.val : Int)) := by
  by_cases inside : x < width+1
  · simp [sample,read,rowRead,inside]
  · simp [read,rowRead,inside]

theorem shrink_sample (rule : Rule) (band : MovingBand width) (height : Nat) (origin : Int) :
    shrink rule (sample band (height+2) origin) = sample (band.advance rule) height (origin+1) := by
  apply Vector.ext
  intro y fits
  apply Vector.ext
  intro x inside
  have sampled : ((band.advance rule).sample height (origin+1))[y][x] =
      band.advance rule (origin+1+(y : Int)) ⟨x,inside⟩ := by simp only [sample,Vector.getElem_ofFn]
  rw [sampled]
  simp only [shrink,Vector.getElem_ofFn]
  change bandCell rule (rowRead (sample band (height+2) origin)[y])
    (rowRead (sample band (height+2) origin)[y+1])
    (rowRead (sample band (height+2) origin)[y+2]) x =
      band.advance rule (origin+1+(y : Int)) ⟨x,inside⟩
  have rowEq (r : Fin (height+2)) :
      rowRead (sample band (height+2) origin)[r.val] =
        fun k => band.read k (origin+(r.val : Int)) := funext (sample_read band _ _ r)
  rw [rowEq ⟨y,by omega⟩,rowEq ⟨y+1,by omega⟩,rowEq ⟨y+2,by omega⟩]
  have first : origin+1+(y : Int)-1 = origin+(y : Int) := by omega
  have mid : origin+1+(y : Int) = origin+((y+1 : Nat) : Int) := by omega
  have last : origin+1+(y : Int)+1 = origin+((y+2 : Nat) : Int) := by omega
  rw [advance,first,last,mid]

private def center (height halo : Nat) (data : Raster width (height+2*halo)) : Raster width height :=
  .ofFn fun i => data[i.val+halo]

private theorem center_sample (band : MovingBand width) (height halo : Nat) (origin : Int) :
    center height halo (sample band (height+2*halo) origin) =
      sample band height (origin+(halo : Int)) := by
  apply Vector.ext
  intro y fits
  simp only [center,sample,Vector.getElem_ofFn,Int.natCast_add]
  rw [show origin+((y : Int)+(halo : Int)) = origin+(halo : Int)+(y : Int) by omega]

/-- All requested layers share one sequence of shrinking updates. Only
    the central rows of each layer are kept in the returned trace. -/
def trace (rule : Rule) (height : Nat) :
    (halo : Nat) → Raster width (height+2*halo) → Vector (Raster width height) (halo+1)
  | 0, data => #v[data]
  | halo+1, data =>
    let middle := center height (halo+1) data
    let next := shrink rule data
    (trace rule height halo next).push middle

def layer (history : Vector (Raster width height) (halo+1)) (t : Fin (halo+1)) : Raster width height :=
  history[halo-t.val]

private theorem layer_start (rule : Rule) (height halo : Nat) (data : Raster width (height+2*(halo+1))) :
    layer (trace rule height (halo+1) data) 0 = center height (halo+1) data := by
  simp only [layer,trace,Fin.val_zero,Nat.sub_zero,Vector.getElem_push_eq]

private theorem layer_next (rule : Rule) (height halo : Nat) (data : Raster width (height+2*(halo+1)))
    (time : Fin (halo+1)) :
    layer (trace rule height (halo+1) data) time.succ = layer (trace rule height halo (shrink rule data)) time := by
  have address : halo+1-(time.val+1) = halo-time.val := by omega
  simp only [layer,trace,Fin.val_succ,address,Vector.getElem_push_lt (by omega : halo-time.val < halo+1)]

theorem layer_trace_sample (rule : Rule) (height halo : Nat) (band : MovingBand width)
    (origin : Int) (time : Fin (halo+1)) :
    layer (trace rule height halo (sample band (height+2*halo) origin)) time =
      sample (band.run rule time.val) height (origin+(halo : Int)) := by
  induction halo generalizing origin band with
  | zero =>
    have atZero : time = 0 := Fin.ext (by have := time.isLt; omega)
    subst time
    simp [trace,layer,run]
  | succ halo earlier =>
    cases time using Fin.cases with
    | zero => rw [layer_start,center_sample]; rfl
    | succ time =>
      rw [layer_next]
      change layer (trace rule height halo (shrink rule (sample band (height+2*halo+2) origin))) time = _
      rw [shrink_sample rule band (height+2*halo) origin,earlier]
      have atTime : time.succ.val = 1+time.val := by simp [Nat.add_comm]
      rw [atTime,run_add]
      change sample ((band.advance rule).run rule time.val) height (origin+1+(halo : Int)) =
        sample ((band.advance rule).run rule time.val) height (origin+((halo+1 : Nat) : Int))
      rw [show origin+1+(halo : Int) = origin+((halo+1 : Nat) : Int) by omega]

/-- All rows at the requested phase agree with their original
    contracting-patch evaluations. -/
theorem layer_seed (rule : Rule) (quiet : rule false 0 = false)
    (line : Int → Bool) (rows : Int → Row width) (height halo : Nat) (origin : Int)
    (time : Fin (halo+1)) (row : Fin height) :
    (layer (trace rule height halo (sample (initial line rows) (height+2*halo)
      (origin-(halo : Int)))) time).get row =
      evaluate rule time.val (window time.val line (origin+(row.val : Int)))
        (window time.val rows (origin+(row.val : Int))) := by
  rw [layer_trace_sample,Int.sub_add_cancel]
  apply Vector.ext
  intro x fits
  change (sample ((initial line rows).run rule time.val) height origin)[row.val][x] =
    (evaluate rule time.val (window time.val line (origin+(row.val : Int)))
      (window time.val rows (origin+(row.val : Int)))).get ⟨x,fits⟩
  rw [sample,Vector.getElem_ofFn,Vector.getElem_ofFn,evaluate_exact]
  have computes := run_exact rule quiet line rows time.val x (origin+(row.val : Int))
  simpa only [read,dif_pos fits] using computes

/-- A single finite trajectory supplies all phase evaluations for a
    window with a shared initial row assignment. -/
def windowTrace (rule : Rule) (depth : Nat) (line : Fin (1+2*depth) → Bool)
    (rows : Fin (1+2*depth) → Row width) : Vector (Raster width 1) (depth+1) :=
  trace rule 1 depth (.ofFn fun y => .ofFn fun x => initialBit (line y) (rows y) x.val)

theorem windowTrace_layer (rule : Rule) (quiet : rule false 0 = false) (depth : Nat)
    (line : Fin (1+2*depth) → Bool) (rows : Fin (1+2*depth) → Row width) (phase : Fin (depth+1)) :
    (layer (windowTrace rule depth line rows) phase).get 0 =
      evaluate rule phase.val (fun i => line ⟨depth-phase.val+i.val,by omega⟩)
        (fun i => rows ⟨depth-phase.val+i.val,by omega⟩) := by
  let extend {A : Type} (f : Fin (1+2*depth) → A) (fallback : A) (y : Int) : A :=
    if h : y.toNat < 1+2*depth then f ⟨y.toNat,h⟩ else fallback
  let seam := extend line false
  let exterior := extend rows ⟨0,Nat.two_pow_pos width⟩
  have input : (.ofFn fun y : Fin (1+2*depth) => .ofFn fun x : Fin (width+1) =>
      initialBit (line y) (rows y) x.val) = sample (initial seam exterior) (1+2*depth) 0 := by
    apply Vector.ext
    intro y fits
    apply Vector.ext
    intro x fitsX
    simp only [Vector.getElem_ofFn,sample,initial,seam,exterior,Int.zero_add,Int.toNat_ofNat,extend,dif_pos fits]
  have matchPhase {A : Type} (f : Fin (1+2*depth) → A) (fallback : A) :
      window phase.val (extend f fallback) (depth : Int) =
        fun i => f ⟨depth-phase.val+i.val,by omega⟩ := by
    funext i
    have fit : phase.val ≤ depth := by omega
    have address : ((depth : Int)-(phase.val : Int)+(i.val : Int)).toNat = depth-phase.val+i.val := by omega
    simp only [window,extend,address,dif_pos (show depth-phase.val+i.val < 1+2*depth by omega)]
  have observed := layer_seed rule quiet seam exterior 1 depth (depth : Int) phase (0 : Fin 1)
  simp only [Int.sub_self,Fin.val_zero,Int.natCast_zero,Int.add_zero] at observed
  rw [matchPhase,matchPhase] at observed
  rw [windowTrace,input]
  exact observed

/-- Number of local rule evaluations in one materialized trace. -/
def traceUpdates (width height : Nat) : Nat → Nat
  | 0 => 0
  | halo+1 => (width+1)*(height+2*halo)+traceUpdates width height halo

theorem traceUpdates_formula (width height depth : Nat) :
    traceUpdates width height depth = (width+1)*(depth*height+depth*(depth-1)) := by
  induction depth with
  | zero => simp [traceUpdates]
  | succ depth earlier =>
    rw [traceUpdates,earlier,← Nat.mul_add]
    congr 1
    cases depth with
    | zero => simp
    | succ d =>
      simp only [Nat.succ_sub_one,Nat.succ_mul,Nat.mul_succ,Nat.add_mul,Nat.mul_add,
        Nat.zero_add,Nat.add_zero,Nat.one_mul,Nat.mul_one]
      omega

theorem traceUpdates_bound (width height depth : Nat) :
    traceUpdates width height depth ≤ depth*(width+1)*(height+2*depth) := by
  induction depth with
  | zero => simp [traceUpdates]
  | succ depth earlier =>
    rw [traceUpdates]
    calc
      (width+1)*(height+2*depth)+traceUpdates width height depth
        ≤ (width+1)*(height+2*depth)+depth*(width+1)*(height+2*depth) := Nat.add_le_add_left earlier _
      _ = (depth+1)*(width+1)*(height+2*depth) := by
        rw [Nat.mul_assoc (depth+1),Nat.add_mul depth 1,Nat.one_mul,← Nat.mul_assoc depth,Nat.add_comm]
      _ ≤ (depth+1)*(width+1)*(height+2*(depth+1)) := Nat.mul_le_mul_left _ (by omega)

theorem traceUpdates_le_contracting (width height depth : Nat) :
    traceUpdates width height depth ≤ Patch.updateCount (width+1) height depth := by
  induction depth with
  | zero => exact Nat.le_refl _
  | succ d prior =>
    rw [traceUpdates,Patch.updateCount]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) prior

theorem traceUpdates_lt_contracting (width height depth : Nat) (long : 2 ≤ depth) :
    traceUpdates width height depth < Patch.updateCount (width+1) height depth := by
  cases depth with
  | zero => omega
  | succ d =>
    rw [traceUpdates,Patch.updateCount]
    have saves : (width+1)*(height+2*d) < (width+1+2*d)*(height+2*d) :=
      Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    exact Nat.add_lt_add_of_lt_of_le saves (traceUpdates_le_contracting width height d)

/-- A polynomial program only names a cell in one of the three
    previous rows. Exterior columns beyond the band are constants. -/
abbrev InputCell (width : Nat) := Fin 3 × Fin (width+1)

private def programInput (x : Fin (width+1)) (offset : Point) : BooleanPolynomial (InputCell width) :=
  let col := (x.val : Int)+1+offset.1
  let row := offset.2+1
  if inBand : 0 ≤ col ∧ col < (width : Int)+1 ∧ 0 ≤ row ∧ row < 3 then
    .var (⟨row.toNat,by omega⟩,⟨col.toNat,by omega⟩)
  else .const false

def program {rule : Rule} (encoding : LocalPolynomialRule rule) (x : Fin (width+1)) :
    BooleanPolynomial (InputCell width) :=
  encoding.formula.subst (programInput x)

private def neighborhood (rows : Raster width 3) (p : Point) : Bool :=
  let col := p.1
  let row := p.2+1
  if inBand : 0 ≤ col ∧ col < (width : Int)+1 ∧ 0 ≤ row ∧ row < 3 then
    rows[row.toNat]'(by omega) |>.get ⟨col.toNat,by omega⟩
  else false

private theorem neighborhood_nat (rows : Raster width 3) (row : Fin 3) (x : Nat) :
    neighborhood rows (x,(row.val : Int)-1) = rowRead rows[row.val] x := by
  have rowFits := row.isLt
  by_cases inside : x < width+1
  · simp [neighborhood,rowRead,inside,show (x : Int)<(width : Int)+1 by omega,
      show ((row.val : Nat) : Int) < 3 by omega] <;> rfl
  · simp [neighborhood,rowRead,inside,show ¬ (x : Int)<(width : Int)+1 by omega]

private theorem program_exact {rule : Rule} (encoding : LocalPolynomialRule rule) (rows : Raster width 3) (x : Fin (width+1)) :
    (program encoding x).eval (fun cell => rows[cell.1.val].get cell.2) =
      bandCell rule (rowRead rows[0]) (rowRead rows[1]) (rowRead rows[2]) x.val := by
  have config (offset : Point) :
      (programInput x offset).eval (fun cell => rows[cell.1.val].get cell.2) =
        neighborhood rows (add (((x.val : Int)+1),0) offset) := by
    simp only [programInput,neighborhood,add,Prod.fst,Prod.snd,Int.zero_add]
    split <;> rfl
  rw [program,BooleanPolynomial.eval_subst]
  simp only [config,encoding.sound,step_three_columns]
  have left : (x.val : Int)+1-1 = (x.val : Int) := by omega
  have mid : (x.val : Int)+1 = ((x.val+1 : Nat) : Int) := by omega
  have right : (x.val : Int)+1+1 = ((x.val+2 : Nat) : Int) := by omega
  rw [left,right,mid]
  simp only [verticalCount,sideCount,bandCell]
  have atRow (r : Nat) :
      neighborhood rows (r,-1) = rowRead rows[0] r ∧
        neighborhood rows (r,0) = rowRead rows[1] r ∧
          neighborhood rows (r,1) = rowRead rows[2] r :=
    ⟨neighborhood_nat rows 0 r,neighborhood_nat rows 1 r,neighborhood_nat rows 2 r⟩
  simp only [Int.zero_sub,Int.zero_add,(atRow _).1,(atRow _).2.1,(atRow _).2.2]

/-- Evaluate one copy of the fixed polynomial per retained cell. The
    previous layer is stored once and can feed every overlapping stencil. -/
private def shrinkProgram (programs : Vector (BooleanPolynomial (InputCell width)) (width+1))
    (data : Raster width (height+2)) : Raster width height :=
  .ofFn fun y => .ofFn fun x =>
    programs[x.val].eval (fun cell => data[y.val+cell.1.val].get cell.2)

def shrinkPolynomial {rule : Rule} (encoding : LocalPolynomialRule rule) (data : Raster width (height+2)) :
    Raster width height :=
  shrinkProgram (Vector.ofFn (program encoding)) data

theorem shrinkPolynomial_eq {rule : Rule} (encoding : LocalPolynomialRule rule) (data : Raster width (height+2)) :
    shrinkPolynomial encoding data = shrink rule data := by
  apply Vector.ext
  intro y fits
  apply Vector.ext
  intro x fitsX
  simp only [shrinkPolynomial,shrinkProgram,Vector.getElem_ofFn,shrink]
  let neighborhoodRows : Raster width 3 := .ofFn fun row => data[y+row.val]
  change (program encoding ⟨x,fitsX⟩).eval (fun cell => data[y+cell.1.val].get cell.2) = _
  have lookup (cell : InputCell width) : neighborhoodRows[cell.1.val].get cell.2 =
      data[y+cell.1.val].get cell.2 := by simp only [neighborhoodRows,Vector.getElem_ofFn]
  simp only [← lookup]
  rw [program_exact]
  simp only [neighborhoodRows,Vector.getElem_ofFn,Nat.add_zero]

private def traceProgram (programs : Vector (BooleanPolynomial (InputCell width)) (width+1)) (height : Nat) :
    (depth : Nat) → Raster width (height+2*depth) → Vector (Raster width height) (depth+1)
  | 0, data => #v[data]
  | depth+1, data =>
    let middle := center height (depth+1) data
    let next := shrinkProgram programs data
    (traceProgram programs height depth next).push middle

/-- Compile each column's local polynomial once. Each layer evaluates
    those programs on stored bits, without expanding through earlier layers. -/
def polynomialTrace {rule : Rule} (encoding : LocalPolynomialRule rule) (height depth : Nat)
    (data : Raster width (height+2*depth)) : Vector (Raster width height) (depth+1) :=
  traceProgram (Vector.ofFn (program encoding)) height depth data

theorem polynomialTrace_eq {rule : Rule} (encoding : LocalPolynomialRule rule) (height depth : Nat)
    (data : Raster width (height+2*depth)) :
    polynomialTrace encoding height depth data = trace rule height depth data := by
  induction depth with
  | zero => rfl
  | succ t prior =>
    change (polynomialTrace encoding height t (shrinkPolynomial encoding data)).push (center height (t+1) data) =
      (trace rule height t (shrink rule data)).push (center height (t+1) data)
    rw [shrinkPolynomial_eq,prior]

end MovingBand

end CVLab.CausalColumnSeam.ExteriorCut
