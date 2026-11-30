import CVLab.StencilCompletion

namespace CVLab.StencilCompletion

/-- The bottom, middle, and top cells of a column in a height-three band. -/
abbrev Column := Fin 8
abbrev Seam := Column × Column

def columnConfig (columns : Int → Column) : Config := fun site =>
  if site.2 = -1 then (columns site.1).val.testBit 0
  else if site.2 = 0 then (columns site.1).val.testBit 1
  else if site.2 = 1 then (columns site.1).val.testBit 2
  else false

private def toColumn (bottom middle top : Bool) : Column :=
  ⟨bit bottom + 2*bit middle + 4*bit top,by cases bottom <;> cases middle <;> cases top <;> decide⟩

private theorem toColumn_bits (bottom middle top : Bool) :
    (toColumn bottom middle top).val.testBit 0 = bottom ∧
      (toColumn bottom middle top).val.testBit 1 = middle ∧
      (toColumn bottom middle top).val.testBit 2 = top := by
  cases bottom <;> cases middle <;> cases top <;> decide

def columnsOf (state : Config) (x : Int) : Column := toColumn (state (x,-1)) (state (x,0)) (state (x,1))

theorem columnsOf_exact (state : Config) (site : Point) (inBand : -1 ≤ site.2 ∧ site.2 ≤ 1) :
    columnConfig (columnsOf state) site = state site := by
  obtain ⟨x,y⟩ := site
  have bits := toColumn_bits (state (x,-1)) (state (x,0)) (state (x,1))
  have row : y = -1 ∨ y = 0 ∨ y = 1 := by
    change -1 ≤ y ∧ y ≤ 1 at inBand
    omega
  rcases row with rfl | rfl | rfl
  · exact bits.1
  · exact bits.2.1
  · exact bits.2.2

def maskOfColumns (left middle right : Column) : Mask :=
  readMask (0,0) (columnConfig fun x => if x = -1 then left else if x = 0 then middle else right)

def label (high : Bool) (left middle right : Column) : Mask :=
  representative high (maskOfColumns left middle right)

def permits (asked : Option Mask) (actual : Mask) : Bool :=
  asked.elim true (fun wanted => actual == wanted)

theorem maskOfColumns_exact (columns : Int → Column) (x : Int) :
    readMask (x,0) (columnConfig columns) = maskOfColumns (columns (x-1)) (columns x) (columns (x+1)) := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases bound : i < 9
  · rw [readMask_bit _ _ ⟨i,bound⟩,maskOfColumns,readMask_bit _ _ ⟨i,bound⟩]
    have bounds : -1 ≤ (offsets[i]).1 ∧ (offsets[i]).1 ≤ 1 :=
      (by decide : ∀ j : Fin 9, -1 ≤ (offsets[j]).1 ∧ (offsets[j]).1 ≤ 1) ⟨i,bound⟩
    have which : (offsets[i]).1 = -1 ∨ (offsets[i]).1 = 0 ∨ (offsets[i]).1 = 1 := by omega
    rcases which with ox | ox | ox <;> simp [columnConfig,add,ox,Int.sub_eq_add_neg]
  · rw [mask_bit_outside _ (by omega : 9 ≤ i),mask_bit_outside _ (by omega : 9 ≤ i)]

theorem readMask_columnsOf (state : Config) (x : Int) :
    readMask (x,0) (columnConfig (columnsOf state)) = readMask (x,0) state := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases bound : i < 9
  · rw [readMask_bit _ _ ⟨i,bound⟩,readMask_bit _ _ ⟨i,bound⟩]
    apply columnsOf_exact
    have rows := (by decide : ∀ j : Fin 9, -1 ≤ (offsets[j]).2 ∧ (offsets[j]).2 ≤ 1) ⟨i,bound⟩
    simpa [add] using rows
  · rw [mask_bit_outside _ (by omega : 9 ≤ i),mask_bit_outside _ (by omega : 9 ≤ i)]

/-- A word is a relation between two six-cell seams. The next column
    is shared by the current stencil and every subsequent transition. -/
def Runs (high : Bool) : Seam → List (Option Mask) → Seam → Prop
  | start, [], finish => start = finish
  | start, letter::rest, finish => ∃ next : Column,
    permits letter (label high start.1 start.2 next) = true ∧ Runs high (start.2,next) rest finish

theorem runs_append (high : Bool) (start finish : Seam) (first second : List (Option Mask)) :
    Runs high start (first++second) finish ↔
      ∃ middle, Runs high start first middle ∧ Runs high middle second finish := by
  induction first generalizing start with
  | nil =>
    simp only [List.nil_append,Runs]
    exact ⟨fun h => ⟨start,rfl,h⟩,fun ⟨_,rfl,h⟩ => h⟩
  | cons letter rest ih =>
    simp only [List.cons_append,Runs,ih]
    constructor
    · rintro ⟨next,here,middle,before,after⟩
      exact ⟨middle,⟨next,here,before⟩,after⟩
    · rintro ⟨middle,⟨next,here,before⟩,after⟩
      exact ⟨next,here,middle,before,after⟩

def Reads (high : Bool) (state : Config) : Int → List (Option Mask) → Prop
  | _, [] => True
  | x, letter::rest =>
    permits letter (representative high (readMask (x,0) state)) = true ∧ Reads high state (x+1) rest

private theorem reads_congr (high : Bool) (x : Int) (word : List (Option Mask)) (a b : Int → Column)
    (agree : ∀ i, x-1 ≤ i → a i = b i) :
    Reads high (columnConfig a) x word ↔ Reads high (columnConfig b) x word := by
  induction word generalizing x with
  | nil => rfl
  | cons letter rest ih =>
    simp only [Reads,maskOfColumns_exact,agree (x-1) (by omega),agree x (by omega),agree (x+1) (by omega)]
    exact and_congr_right' (ih (x+1) fun i bound => agree i (by omega))

private theorem reads_raw (high : Bool) (state : Config) (x : Int) (word : List (Option Mask)) :
    Reads high (columnConfig (columnsOf state)) x word ↔ Reads high state x word := by
  induction word generalizing x with
  | nil => rfl
  | cons letter rest ih => simp only [Reads,readMask_columnsOf,ih]

def seamAt (columns : Int → Column) (x : Int) : Seam := (columns (x-1),columns x)

theorem runs_columns (high : Bool) (start finish : Seam) (x : Int) (word : List (Option Mask)) :
    Runs high start word finish ↔
      ∃ columns : Int → Column, seamAt columns x = start ∧
        seamAt columns (x+word.length) = finish ∧ Reads high (columnConfig columns) x word := by
  induction word generalizing x start with
  | nil =>
    constructor
    · intro pass
      change start = finish at pass
      subst finish
      exact ⟨fun i => if i = x-1 then start.1 else start.2,
        by simp [seamAt,show x ≠ x-1 by omega],
        by simp [seamAt,show x ≠ x-1 by omega],True.intro⟩
    · rintro ⟨columns,before,after,_⟩
      change start = finish
      rw [List.length_nil,Int.natCast_zero,Int.add_zero] at after
      exact before.symm.trans after
  | cons letter rest ih =>
    have finishTime : x+(letter::rest).length = (x+1)+rest.length := by simp [Int.natCast_succ,Int.add_assoc,Int.add_comm]
    rw [finishTime]
    constructor
    · rintro ⟨next,atStart,remaining⟩
      obtain ⟨tail,front,last,reads⟩ := (ih (start.2,next) (x+1)).mp remaining
      have here : tail x = start.2 := by simpa [seamAt] using congrArg Prod.fst front
      have later : tail (x+1) = next := congrArg Prod.snd front
      let columns : Int → Column := fun i => if i = x-1 then start.1 else tail i
      have same (i : Int) (fromHere : x ≤ i) : columns i = tail i := by
        simp [columns,show i ≠ x-1 by omega]
      refine ⟨columns,?_,?_,?_⟩
      · simp [seamAt,columns,show x ≠ x-1 by omega,here]
      · simpa only [seamAt,same _ (by omega : x ≤ (x+1)+rest.length-1),
          same _ (by omega : x ≤ (x+1)+rest.length)] using last
      · rw [Reads,maskOfColumns_exact]
        refine ⟨?_,(reads_congr high (x+1) rest columns tail (fun i bound => same i (by omega))).mpr reads⟩
        change permits letter (label high (columns (x-1)) (columns x) (columns (x+1))) = true
        simpa only [columns,if_pos rfl,if_neg (show x ≠ x-1 by omega),
          if_neg (show x+1 ≠ x-1 by omega),here,later] using atStart
    · rintro ⟨columns,front,last,atStart,reads⟩
      rw [maskOfColumns_exact] at atStart
      have mid : seamAt columns (x+1) = (start.2,columns (x+1)) := by
        have current : columns x = start.2 := congrArg Prod.snd front
        simp [seamAt,current]
      have left : columns (x-1) = start.1 := congrArg Prod.fst front
      have middle : columns x = start.2 := congrArg Prod.snd front
      exact ⟨columns (x+1),by simpa only [label,left,middle] using atStart,
        (ih _ _).mpr ⟨columns,mid,last,reads⟩⟩

theorem strip_realizes (high : Bool) (x : Int) (word : List (Option Mask)) :
    (∃ state : Config, Reads high state x word) ↔ ∃ start finish, Runs high start word finish := by
  constructor
  · rintro ⟨state,reads⟩
    exact ⟨_,_,(runs_columns high _ _ x word).mpr
      ⟨columnsOf state,rfl,rfl,(reads_raw high state x word).mpr reads⟩⟩
  · rintro ⟨start,finish,accepts⟩
    obtain ⟨columns,_,_,reads⟩ := (runs_columns high start finish x word).mp accepts
    exact ⟨columnConfig columns,reads⟩

def allSeams : List Seam :=
  (List.finRange 8).flatMap fun first => (List.finRange 8).map fun second => (first,second)

theorem mem_allSeams (seam : Seam) : seam ∈ allSeams := by
  exact List.mem_flatMap.mpr ⟨seam.1,mem_finRange _,List.mem_map.mpr ⟨seam.2,mem_finRange _,rfl⟩⟩

theorem allSeams_length : allSeams.length = 64 := by decide

def advanceSeams (high : Bool) (letter : Option Mask) (seams : List Seam) : List Seam :=
  allSeams.filter fun next => (List.finRange 8).any fun previous =>
    seams.contains (previous,next.1) && permits letter (label high previous next.1 next.2)

theorem advanceSeams_length (high : Bool) (letter : Option Mask) (seams : List Seam) :
    (advanceSeams high letter seams).length ≤ 64 := by
  rw [← allSeams_length]
  exact List.length_filter_le ..

private theorem advanceSeams_spec (high : Bool) (letter : Option Mask) (seams : List Seam) (next : Seam) :
    next ∈ advanceSeams high letter seams ↔ ∃ start ∈ seams, Runs high start [letter] next := by
  simp only [advanceSeams,List.mem_filter,mem_allSeams,true_and,List.any_eq_true,
    Bool.and_eq_true_iff,List.contains_iff_mem, Runs]
  constructor
  · rintro ⟨previous,_,prior,passes⟩
    exact ⟨(previous,next.1),prior,next.2,passes,rfl⟩
  · rintro ⟨previous,prior,third,passes,equal⟩
    subst next
    exact ⟨previous.1,mem_finRange _,prior,passes⟩

def runSeams (high : Bool) (seams : List Seam) (word : List (Option Mask)) : List Seam :=
  word.foldl (fun states letter => advanceSeams high letter states) seams

theorem runSeams_spec (high : Bool) (seams : List Seam) (word : List (Option Mask)) (finish : Seam) :
    finish ∈ runSeams high seams word ↔ ∃ start ∈ seams, Runs high start word finish := by
  induction word generalizing seams with
  | nil =>
    simp only [runSeams,List.foldl_nil,Runs]
    exact ⟨fun mem => ⟨finish,mem,rfl⟩,fun ⟨_,mem,rfl⟩ => mem⟩
  | cons letter rest ih =>
    change finish ∈ runSeams high (advanceSeams high letter seams) rest ↔ _
    rw [ih]
    simp only [advanceSeams_spec]
    constructor
    · rintro ⟨middle,⟨start,source,first⟩,tail⟩
      exact ⟨start,source,(runs_append high start finish [letter] rest).mpr ⟨middle,first,tail⟩⟩
    · rintro ⟨start,source,entire⟩
      obtain ⟨middle,first,tail⟩ := (runs_append high start finish [letter] rest).mp entire
      exact ⟨middle,⟨start,source,first⟩,tail⟩

def accepts (high : Bool) (word : List (Option Mask)) : Bool :=
  !(runSeams high allSeams word).isEmpty

theorem accepts_iff (high : Bool) (x : Int) (word : List (Option Mask)) :
    accepts high word = true ↔ ∃ state : Config, Reads high state x word := by
  rw [strip_realizes]
  constructor
  · intro accepted
    have nonempty : runSeams high allSeams word ≠ [] := by
      intro nil
      simp [accepts,nil] at accepted
    obtain ⟨finish,here⟩ := List.exists_mem_of_ne_nil _ nonempty
    obtain ⟨start,_,path⟩ := (runSeams_spec ..).mp here
    exact ⟨start,finish,path⟩
  · rintro ⟨start,finish,path⟩
    have present := (runSeams_spec high allSeams word finish).mpr ⟨start,mem_allSeams _,path⟩
    cases h : runSeams high allSeams word with
    | nil => simp [h] at present
    | cons head tail => simp [accepts,h]

end CVLab.StencilCompletion
