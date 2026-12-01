import CVLab.DelayedBlockDenseGrid
import CVLab.DelayedBlockOrbits

namespace CVLab.DelayedBlocks.Dense

open IndexedStrips
open IndexedStrips.Tight2 (Block)

structure Matrix (α : Type) where
  rows : Nat
  cols : Nat
  entries : Vector α (rows*cols)

def Matrix.Inside (matrix : Matrix α) (b : Block) : Prop :=
  0 ≤ b.1 ∧ b.1 < (matrix.rows : Int) ∧ 0 ≤ b.2 ∧ b.2 < (matrix.cols : Int)

private instance (matrix : Matrix α) (b : Block) : Decidable (matrix.Inside b) := by
  unfold Matrix.Inside
  infer_instance

private theorem Matrix.index_lt (matrix : Matrix α) (b : Block) (inside : matrix.Inside b) :
    b.1.toNat*matrix.cols+b.2.toNat < matrix.rows*matrix.cols := by
  obtain ⟨row₀,row₁,col₀,col₁⟩ := inside
  have row : b.1.toNat < matrix.rows := by omega
  have col : b.2.toNat < matrix.cols := by omega
  have next := Nat.mul_le_mul_right matrix.cols (Nat.succ_le_of_lt row)
  rw [Nat.succ_mul] at next
  omega

def Matrix.get (matrix : Matrix α) (blank : α) (b : Block) : α :=
  if h : matrix.Inside b then matrix.entries.get ⟨b.1.toNat*matrix.cols+b.2.toNat,matrix.index_lt b h⟩
  else blank

theorem Matrix.get_outside (matrix : Matrix α) (blank : α) (b : Block) (outside : ¬ matrix.Inside b) :
    matrix.get blank b = blank := by simp only [Matrix.get,dif_neg outside]

def Matrix.map (f : α → β) (matrix : Matrix α) : Matrix β :=
  ⟨matrix.rows,matrix.cols,matrix.entries.map f⟩

theorem Matrix.get_map (matrix : Matrix α) (f : α → β) (blank : α) (b : Block) :
    (matrix.map f).get (f blank) b = f (matrix.get blank b) := by
  unfold Matrix.get
  by_cases inside : matrix.Inside b
  · have fits : (matrix.map f).Inside b := inside
    rw [dif_pos fits,dif_pos inside]
    have index := matrix.index_lt b inside
    change (matrix.entries.map f)[b.1.toNat*matrix.cols+b.2.toNat]'index =
      f (matrix.entries[b.1.toNat*matrix.cols+b.2.toNat]'index)
    exact Vector.getElem_map f index
  · have outside : ¬ (matrix.map f).Inside b := inside
    rw [dif_neg outside,dif_neg inside]

abbrev Patch := Matrix Glyph

def Patch.glyphs (patch : Patch) : Block → Glyph := patch.get Glyph.blank

def Patch.check (high : Bool) (patch : Patch) : Bool :=
  (List.finRange patch.rows).all fun j => (List.finRange patch.cols).all fun i =>
    let a := patch.glyphs ((j.val : Int),(i.val : Int))
    horizontal high a (patch.glyphs (j.val,(i.val : Int)+1)) &&
      vertical high a (patch.glyphs ((j.val : Int)+1,i.val))

/-- A linear scan of the stored grid suffices. An edge starting outside the
    matrix starts with a blank template and satisfies both rules. -/
theorem Patch.check_exact (high : Bool) (patch : Patch) :
    patch.check high = true ↔ Legal high patch.glyphs := by
  constructor
  · intro accepted j i
    by_cases fits : patch.Inside (j,i)
    · have jNat : j.toNat < patch.rows := by
        have ⟨lo,hi,_,_⟩ := fits
        omega
      have iNat : i.toNat < patch.cols := by
        have ⟨_,_,lo,hi⟩ := fits
        omega
      let row : Fin patch.rows := ⟨j.toNat,jNat⟩
      let col : Fin patch.cols := ⟨i.toNat,iNat⟩
      have rowListed : row ∈ List.finRange patch.rows := List.mem_ofFn.mpr ⟨row,rfl⟩
      have colListed : col ∈ List.finRange patch.cols := List.mem_ofFn.mpr ⟨col,rfl⟩
      have both := List.all_eq_true.mp (List.all_eq_true.mp accepted row rowListed) col colListed
      have rowBack : ((row.val : Nat) : Int) = j := by have := fits.1; dsimp [row]; omega
      have colBack : ((col.val : Nat) : Int) = i := by have := fits.2.2.1; dsimp [col]; omega
      simpa only [rowBack,colBack] using Bool.and_eq_true_iff.mp both
    · have empty : patch.glyphs (j,i) = Glyph.blank := by
        rw [Patch.glyphs,Matrix.get,dif_neg fits]
      rw [empty]
      simp [horizontal,vertical,Glyph.blank]
  · intro legal
    unfold Patch.check
    apply List.all_eq_true.mpr
    intro j _
    apply List.all_eq_true.mpr
    intro i _
    exact Bool.and_eq_true_iff.mpr (legal _ _)

structure Program (high : Bool) where
  patch : Patch
  valid : Legal high patch.glyphs

def admit (high : Bool) (patch : Patch) : Option (Program high) :=
  if h : patch.check high = true then some ⟨patch,(patch.check_exact high).mp h⟩ else none

theorem admit_exists (high : Bool) (patch : Patch) :
    (∃ result, admit high patch = some result) ↔ Legal high patch.glyphs := by
  rw [← Patch.check_exact]
  unfold admit
  split <;> simp_all

def Program.decode (program : Program high) : Config := forecast high program.patch.glyphs 0

def Program.readWindow (program : Program high) (atlas : Atlas high) (time : Nat) (sites : List Point) : List Bool :=
  let localFrame := atlas.atTime time
  let future := Tight2.view (dx high) (dy high) localFrame.left (bottomAt high time)
    (fun b => localFrame.read (program.patch.glyphs b))
  sites.map future

theorem Program.readWindow_exact (program : Program high) (atlas : Atlas high) (time : Nat) (sites : List Point) :
    program.readWindow atlas time sites = sites.map (evolve (rule high) time program.decode) := by
  rw [Program.decode,evolve_forecast high _ program.valid]
  change sites.map (Tight2.view (dx high) (dy high) (leftAt high time) (bottomAt high time)
    (fun b => (atlas.atTime time).read (program.patch.glyphs b))) = sites.map (forecast high program.patch.glyphs time)
  unfold forecast
  congr 1
  apply congrArg (Tight2.view (dx high) (dy high) (leftAt high time) (bottomAt high time))
  funext b
  exact atlas.atTime_read time _

private def outputGlyph (on : Bool) : Glyph := ⟨on,on⟩

def fromOutput (mask : Matrix Bool) : Patch := mask.map outputGlyph

theorem fromOutput_get (mask : Matrix Bool) (b : Block) :
    (fromOutput mask).glyphs b = outputGlyph (mask.get false b) :=
  mask.get_map outputGlyph false b

/-- For this forever factorized grammar, HighLife forbids consecutive
    live output bits in a row. Life accepts every binary output matrix. -/
theorem fromOutput_exists (high : Bool) (mask : Matrix Bool) :
    (∃ program, admit high (fromOutput mask) = some program) ↔
      ∀ j i : Int, (high && mask.get false (j,i) && mask.get false (j,i+1)) = false := by
  rw [admit_exists]
  unfold Legal
  have truth (flag a b c : Bool) :
      (horizontal flag (outputGlyph a) (outputGlyph b) = true ∧
        vertical flag (outputGlyph a) (outputGlyph c) = true) ↔ (flag && a && b) = false := by
    cases flag <;> cases a <;> cases b <;> cases c <;> decide
  exact ⟨fun legal j i => (truth ..).mp (by simpa only [fromOutput_get] using legal j i),
    fun expected j i => by simpa only [fromOutput_get] using (truth _ _ _ (mask.get false (j+1,i))).mpr (expected j i)⟩

def outputSite (high : Bool) (b : Block) : Point :=
  add (1,0) (Tight2.translation (dx high) (dy high) b)

theorem Program.seam_two (program : Program high) (b : Block) :
    evolve (rule high) 2 program.decode (outputSite high b) =
      ((program.patch.glyphs b).below && (program.patch.glyphs b).above) := by
  rw [Program.decode,evolve_forecast high _ program.valid]
  unfold outputSite forecast
  rw [Tight2.view_local _ _ (bandWidth high) (bandHeight high)
    (by cases high <;> decide) (by cases high <;> decide)
    (by cases high <;> decide) (by cases high <;> decide) _ _ _ _ _
    (by cases high <;> decide) (by cases high <;> decide)]
  exact (program.patch.glyphs b).seam_two high

theorem admit_patch {high : Bool} {patch : Patch} {program : Program high}
    (accepted : admit high patch = some program) : program.patch = patch := by
  unfold admit at accepted
  split at accepted
  · cases accepted
    rfl
  · contradiction

/-- The solver for generation-two seam targets is complete among patches
    whose isolated template trajectories remain exact for all time. -/
theorem output_exact (high : Bool) (mask : Matrix Bool) :
    (∃ program : Program high, ∀ b,
      evolve (rule high) 2 program.decode (outputSite high b) = mask.get false b) ↔
    ∀ j i : Int, (high && mask.get false (j,i) && mask.get false (j,i+1)) = false := by
  constructor
  · rintro ⟨program,queries⟩ j i
    cases high
    · rfl
    · apply Bool.eq_false_iff.mpr
      intro both
      have ⟨⟨_,a⟩,b⟩ := Bool.and_eq_true_iff.mp both |>.imp Bool.and_eq_true_iff.mp id
      have aBits := (program.seam_two (j,i)).symm.trans (queries (j,i))
      have bBits := (program.seam_two (j,i+1)).symm.trans (queries (j,i+1))
      obtain ⟨al,ah⟩ := Bool.and_eq_true_iff.mp (aBits.trans a)
      obtain ⟨bl,bh⟩ := Bool.and_eq_true_iff.mp (bBits.trans b)
      have edge := (program.valid j i).1
      simp [horizontal,al,ah,bl,bh] at edge
  · intro fits
    obtain ⟨program,accepted⟩ := (fromOutput_exists high mask).mpr fits
    refine ⟨program,fun b => ?_⟩
    rw [program.seam_two,admit_patch accepted,fromOutput_get]
    cases mask.get false b <;> rfl

end CVLab.DelayedBlocks.Dense
