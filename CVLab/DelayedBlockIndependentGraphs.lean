import CVLab.DelayedBlockNamedPrograms

namespace CVLab.DelayedBlocks.Dense.Named.IndependentEncoding

open IndexedStrips.Tight2 (Block)

variable {n : Nat} {edges : List (Fin n × Fin n)}

abbrev Row (n : Nat) := Option (Fin n) × Option (Fin n)

def rows (edges : List (Fin n × Fin n)) : List (Row n) :=
  edges.map (fun e => (some e.1,some e.2)) ++ (List.finRange n).map (fun i => (some i,none))

def matrix (words : Array (Row n)) : Matrix (Option (Fin n)) :=
  ⟨words.size,2,Vector.ofFn fun i =>
    have inside : i.val/2 < words.size := by have := i.isLt; omega
    let word := words[i.val/2]
    if i.val%2 = 0 then word.1 else word.2⟩

theorem read_col (words : Array (Row n)) (j : Nat) (inRows : j < words.size) (i : Nat) (inWidth : i < 2) :
    (matrix words).get none ((j : Int),(i : Int)) =
      if i = 0 then words[j].1 else words[j].2 := by
  have fits : (matrix words).Inside ((j : Int),(i : Int)) := by
    change 0 ≤ (j : Int) ∧ (j : Int) < (words.size : Int) ∧
      0 ≤ (i : Int) ∧ (i : Int) < 2
    omega
  rw [Matrix.get,dif_pos fits]
  have index : j*2+i < words.size*2 := by omega
  change (Vector.ofFn
    (fun k : Fin (words.size*2) => if k.val%2 = 0 then words[k.val/2]'(by have := k.isLt; omega) |>.1
      else words[k.val/2]'(by have := k.isLt; omega) |>.2))[j*2+i]'index = _
  rw [Vector.getElem_ofFn]
  let indexOfRow : Fin words.size := ⟨(j*2+i)/2,by omega⟩
  have eq : indexOfRow = ⟨j,inRows⟩ := Fin.ext (by dsimp [indexOfRow]; omega)
  change (if (j*2+i)%2 = 0 then (words[indexOfRow.val]'indexOfRow.isLt).1 else (words[indexOfRow.val]'indexOfRow.isLt).2) = _
  rw [eq,show (j*2+i)%2 = i by omega]

def embed (edges : List (Fin n × Fin n)) : Problem n :=
  ⟨matrix (rows edges).toArray,(List.finRange n).map fun i => (i,⟨true,false,false,true⟩)⟩

theorem east_exact (edges : List (Fin n × Fin n)) (e : Fin n × Fin n) :
    e ∈ (embed edges).compile.east ↔ e ∈ edges := by
  let words := (rows edges).toArray
  change e ∈ Placement.edges (matrix words) (fun b => (b.1,b.2+1)) ↔ _
  rw [Placement.mem_edges]
  constructor
  · rintro ⟨⟨j,i⟩,left,right⟩
    have fits {b : Block} (v : Fin n) (hasName : (matrix words).get none b = some v) :
        (matrix words).Inside b := by
      by_cases yes : (matrix words).Inside b
      · exact yes
      · rw [Matrix.get_outside _ _ _ yes] at hasName
        contradiction
    have ⟨jlo,jhi,ilo,ihi⟩ := fits e.1 left
    have top := (fits e.2 right).2.2.2
    change i+1 < 2 at top
    change i < 2 at ihi
    have izero : i = 0 := by change 0 ≤ i at ilo; omega
    subst i
    let r := j.toNat
    have bound : r < words.size := by
      dsimp [r]
      change j < (words.size : Int) at jhi
      change 0 ≤ j at jlo
      omega
    have pos : (r : Int) = j := by dsimp [r]; exact Int.toNat_of_nonneg jlo
    have leftCol : (matrix words).get none ((r : Int),0) = words[r].1 := read_col words r bound 0 (by decide)
    rw [← pos,leftCol] at left
    change (matrix words).get none (j,1) = _ at right
    rw [← pos,← show ((1 : Nat) : Int) = 1 by rfl,read_col words r bound 1 (by decide)] at right
    have row : words[r] = (some e.1,some e.2) := Prod.ext left right
    have observed := Array.getElem_mem_toList bound
    rw [row] at observed
    change (some e.1,some e.2) ∈ rows edges at observed
    rw [rows,List.mem_append,List.mem_map,List.mem_map] at observed
    rcases observed with ⟨⟨a,b⟩,mem,eq⟩|⟨a,_,eq⟩
    · obtain ⟨rfl,rfl⟩ : a = e.1 ∧ b = e.2 := by simpa using eq
      exact mem
    · have bad := congrArg Prod.snd eq
      contradiction
  · intro listed
    have present : (some e.1,some e.2) ∈ words :=
      Array.mem_toList.mp (List.mem_append_left _ (List.mem_map_of_mem listed))
    obtain ⟨i,bound,atRow⟩ := Array.mem_iff_getElem.mp present
    refine ⟨((i : Int),0),?_,?_⟩
    · rw [← show ((0 : Nat) : Int) = 0 by rfl,read_col words i bound 0 (by decide),atRow]
      rfl
    · change (matrix words).get none ((i : Int),1) = _
      rw [← show ((1 : Nat) : Int) = 1 by rfl,read_col words i bound 1 (by decide),atRow]
      rfl

def glyphOf (on : Bool) : Glyph := if on then both else Glyph.blank

def Independent (edges : List (Fin n × Fin n)) (selected : Fin n → Bool) : Prop :=
  ∀ e ∈ edges, (selected e.1 && selected e.2) = false

theorem picked_exact (edges : List (Fin n × Fin n)) (selected : Fin n → Bool) :
    (embed edges).compile.Solution true (fun i => glyphOf (selected i)) ↔ Independent edges selected := by
  have edgeLaw (x y : Bool) : horizontal true (glyphOf x) (glyphOf y) = true ↔ (x && y) = false := by
    cases x <;> cases y <;> decide
  constructor
  · intro valid e mem
    exact (edgeLaw ..).mp (valid.2.1 e ((east_exact edges e).mpr mem))
  · intro independent
    apply ((embed edges).compile_exact true _).mpr
    have pinned : (embed edges).PinsHold (fun i => glyphOf (selected i)) := by
      intro r listed
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp listed
      change (Mask.mk true false false true).allows (glyphOf (selected i)) = true
      cases selected i <;> rfl
    refine ⟨pinned,?_⟩
    have h := Placement.edges_exact (embed edges).placements (fun b => (b.1,b.2+1))
      (horizontal true) (fun i => glyphOf (selected i))
      (fun g => by rcases g with ⟨x,y⟩; cases x <;> cases y <;> decide)
      (fun g => by rcases g with ⟨x,y⟩; cases x <;> cases y <;> decide)
    have localLaw := h.mp (fun e present => (edgeLaw ..).mpr (independent e ((east_exact edges e).mp present)))
    intro j i
    exact ⟨localLaw (j,i),rfl⟩

/-- The final n rows give explicit read addresses for all names, including
    isolated vertices and vertices constrained by self-edges. -/
def address (edges : List (Fin n × Fin n)) (name : Fin n) : Block :=
  ((edges.length+name.val : Nat),0)

theorem address_name (edges : List (Fin n × Fin n)) (name : Fin n) :
    (embed edges).placements.get none (address edges name) = some name := by
  let words := (rows edges).toArray
  have inside : edges.length+name.val < words.size := by
    have bound := name.isLt
    simp [words,rows]
  have readAt : words[edges.length+name.val] = (some name,none) := by
    dsimp [words]
    simp [rows,List.getElem_append_right]
    apply Fin.ext
    dsimp only
    omega
  change (matrix words).get none ((edges.length+name.val : Nat),0) = some name
  have first : (matrix words).get none ((edges.length+name.val : Nat),0) =
      words[edges.length+name.val].1 := read_col words _ inside 0 (by decide)
  rw [first,readAt]

def chosenProgram (edges : List (Fin n × Fin n)) (selected : Fin n → Bool)
    (witness : Independent edges selected) : Program (embed edges) true :=
  let values := Vector.ofFn fun i => glyphOf (selected i)
  let selectedExact : values.get = (fun i => glyphOf (selected i)) := funext fun i => Vector.getElem_ofFn i.isLt
  let checked : (embed edges).compile.Solution true values.get :=
    selectedExact.symm ▸ (picked_exact edges selected).mpr witness
  let physical := ((embed edges).compile_exact true values.get).mp checked
  ⟨values,physical.1,physical.2⟩

theorem chosen_read (edges : List (Fin n × Fin n)) (selected : Fin n → Bool)
    (witness : Independent edges selected) (i : Fin n) (b : Block)
    (occurs : (embed edges).placements.get none b = some i) :
    evolve (rule true) 2 (chosenProgram edges selected witness).decode (outputSite true b) = selected i := by
  let program := chosenProgram edges selected witness
  have g : program.glyphs b = glyphOf (selected i) := by
    change Placement.render program.values.get ((embed edges).placements.get none b) = _
    rw [occurs]
    exact Vector.getElem_ofFn i.isLt
  change evolve (rule true) 2 program.decode (outputSite true b) = _
  rw [program.seam_two,g]
  cases selected i <;> rfl

/-- Recover the chosen bit from a glyph. Every program from the embedding
    uses only the two glyphs on which this read is lossless. -/
def isSelected (g : Glyph) : Bool := g.below && g.above

def selectedOf (program : Program (embed edges) true) (i : Fin n) : Bool :=
  isSelected (program.values.get i)

private theorem glyph_recovers (program : Program (embed edges) true) (i : Fin n) :
    glyphOf (selectedOf program i) = program.values.get i := by
  have pin : (i,Mask.mk true false false true) ∈ (embed edges).pins := List.mem_map_of_mem (mem_finRange i)
  have ok := program.pins _ pin
  change (Mask.mk true false false true).allows (program.values.get i) = true at ok
  unfold selectedOf
  cases entry : program.values.get i with
  | mk a b =>
    rw [entry] at ok
    cases a <;> cases b <;> simp_all [glyphOf,isSelected,Mask.allows,Glyph.blank,both]

theorem selectedOf_exact (program : Program (embed edges) true) : Independent edges (selectedOf program) := by
  apply (picked_exact edges _).mp
  have values : (fun i => glyphOf (selectedOf program i)) = program.values.get := funext (glyph_recovers program)
  rw [values]
  exact ((embed edges).compile_exact true _).mpr ⟨program.pins,program.legal⟩

theorem selected_chosen (edges : List (Fin n × Fin n)) (bits : Fin n → Bool)
    (valid : Independent edges bits) : selectedOf (chosenProgram edges bits valid) = bits := by
  funext i
  have read : (chosenProgram edges bits valid).values.get i = glyphOf (bits i) := Vector.getElem_ofFn i.isLt
  unfold selectedOf
  rw [read]
  cases bits i <;> rfl

private theorem same_values {problem : Problem n} {high : Bool} (a b : Program problem high)
    (same : a.values = b.values) : a = b := by
  rcases a with ⟨a,pinA,okA⟩
  rcases b with ⟨b,pinB,okB⟩
  dsimp only at same
  subst b
  rfl

theorem chosen_selected (program : Program (embed edges) true) :
    chosenProgram edges (selectedOf program) (selectedOf_exact program) = program := by
  apply same_values
  apply Vector.ext
  intro i bound
  exact (Vector.getElem_ofFn bound).trans (glyph_recovers program ⟨i,bound⟩)

theorem selected_injective (p q : Program (embed edges) true) (same : selectedOf p = selectedOf q) :
    p = q := by
  apply same_values
  apply Vector.ext
  intro i bound
  have atIndex := congrArg glyphOf (congrFun same ⟨i,bound⟩)
  rw [glyph_recovers p,glyph_recovers q] at atIndex
  exact atIndex

/-- These physical reads recover the complete assignment, not just a
    quotient defined by compatibility. -/
theorem program_read (program : Program (embed edges) true) (name : Fin n) :
    evolve (rule true) 2 program.decode (outputSite true (address edges name)) = selectedOf program name := by
  rw [program.seam_two]
  change isSelected (Placement.render program.values.get
    ((embed edges).placements.get none (address edges name))) = _
  rw [address_name]
  rfl

theorem program_decode_injective (p q : Program (embed edges) true) (same : p.decode = q.decode) :
    p = q := by
  apply selected_injective
  funext i
  rw [← program_read p,← program_read q,same]

def Independent.check (edges : List (Fin n × Fin n)) (bits : Fin n → Bool) : Bool :=
  edges.all fun e => !(bits e.1 && bits e.2)

theorem Independent.check_exact (edges : List (Fin n × Fin n)) (bits : Fin n → Bool) :
    Independent.check edges bits = true ↔ Independent edges bits := by
  rw [Independent.check,List.all_eq_true]
  have flag (b : Bool) : (!b) = true ↔ b = false := by cases b <;> decide
  simp only [flag,Independent]

def admitSelection (edges : List (Fin n × Fin n)) (bits : Fin n → Bool) :
    Option (Program (embed edges) true) :=
  if h : Independent.check edges bits = true then
    some (chosenProgram edges bits ((Independent.check_exact edges bits).mp h))
  else none

theorem admitSelection_exact (edges : List (Fin n × Fin n)) (bits : Fin n → Bool) :
    (∃ p, admitSelection edges bits = some p) ↔ Independent edges bits := by
  unfold admitSelection
  split
  · rename_i passes
    exact ⟨fun _ => (Independent.check_exact edges bits).mp passes,fun _ => ⟨_,rfl⟩⟩
  · rename_i fails
    exact ⟨by simp,fun independent => False.elim (fails ((Independent.check_exact edges bits).mpr independent))⟩

theorem admitted_selection (bits : Fin n → Bool) (p : Program (embed edges) true)
    (accepted : admitSelection edges bits = some p) : selectedOf p = bits := by
  unfold admitSelection at accepted
  split at accepted
  · cases accepted
    exact selected_chosen edges bits _
  · contradiction

theorem embed_shape (edges : List (Fin n × Fin n)) :
    (embed edges).placements.rows = edges.length+n ∧ (embed edges).placements.cols = 2 := by
  simp [embed,matrix,rows]

/-- The payload counts distinct selected names. It is the number of live
    outputs at their designated representative sites. -/
def logicalLoad (bits : Fin n → Bool) : Nat := ((List.finRange n).filter bits).length

def physicalLoad (program : Program (embed edges) true) : Nat :=
  ((List.finRange n).filter fun i => evolve (rule true) 2 program.decode (outputSite true (address edges i))).length

theorem physicalLoad_exact (program : Program (embed edges) true) :
    physicalLoad program = logicalLoad (selectedOf program) := by
  simp only [physicalLoad,logicalLoad,program_read]

/-- Count-preserving correspondence for the threshold version of maximum
    logical payload. -/
theorem load_threshold (edges : List (Fin n × Fin n)) (k : Nat) :
    (∃ p : Program (embed edges) true, k ≤ physicalLoad p) ↔
    ∃ bits : Fin n → Bool, Independent edges bits ∧ k ≤ logicalLoad bits := by
  constructor
  · rintro ⟨p,load⟩
    exact ⟨selectedOf p,selectedOf_exact p,(physicalLoad_exact p) ▸ load⟩
  · rintro ⟨bits,independent,load⟩
    exact ⟨chosenProgram edges bits independent,by
      rw [physicalLoad_exact,selected_chosen]
      exact load⟩

end CVLab.DelayedBlocks.Dense.Named.IndependentEncoding
