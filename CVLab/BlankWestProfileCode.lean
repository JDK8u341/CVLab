import CVLab.GapProfileCode
import CVLab.CutContextCode

namespace CVLab.CausalColumnSeam.ExteriorCut.ColumnProfile

def stretch (word : Word length) (origin y : Int) : Bool :=
  if fits : 0 ≤ y-origin ∧ (y-origin).toNat < length then word ⟨(y-origin).toNat,fits.2⟩ else false

theorem stretch_at (word : Word length) (origin : Int) (i : Fin length) :
    stretch word origin (origin+(i.val : Int)) = word i := by
  have loc : origin+(i.val : Int)-origin = (i.val : Int) := by omega
  simp only [stretch,loc,Int.toNat_ofNat,Int.ofNat_zero_le,true_and,dif_pos i.isLt]

theorem stretch_lit (word : Word length) (origin y : Int) (lit : stretch word origin y = true) :
    ∃ i : Fin length, origin+(i.val : Int) = y ∧ word i = true := by
  unfold stretch at lit
  split at lit
  · rename_i fits
    refine ⟨⟨(y-origin).toNat,fits.2⟩,?_,lit⟩
    change origin+((y-origin).toNat : Int) = y
    have nonneg := fits.1
    omega
  · contradiction

private theorem stretch_outside (word : Word length) (origin y : Int)
    (out : y < origin ∨ origin+(length : Int) ≤ y) : stretch word origin y = false := by
  unfold stretch
  rw [dif_neg (by omega)]

private theorem stretch_sample (line : Int → Bool) (origin : Int) (length : Nat)
    (outside : ∀ y, y < origin ∨ origin+(length : Int) ≤ y → line y = false) :
    stretch (fun i : Fin length => line (origin+(i.val : Int))) origin = line := by
  funext y
  unfold stretch
  split
  · rename_i fits
    have atY : origin+((y-origin).toNat : Int) = y := by have := fits.1; omega
    simp only [atY]
  · rename_i beyond
    exact (outside y (by omega)).symm

theorem stretch_spacing (extra : Nat) (word : Word length) :
    Spaced (extra+1) (stretch word 0) ↔ SpacedRows extra word := by
  constructor
  · intro fits a b ordered left right empty
    have gap (y : Int) (lo : (a.val : Int) < y) (hi : y < (b.val : Int)) :
        stretch word 0 y = false := by
      let j : Fin length := ⟨y.toNat,by have := b.isLt; omega⟩
      have loc : (j.val : Int) = y := by dsimp [j]; omega
      have known := stretch_at word 0 j
      simp only [Int.zero_add,loc] at known
      rw [known]
      exact empty j (by omega) (by omega)
    have atA := stretch_at word 0 a
    have atB := stretch_at word 0 b
    simp only [Int.zero_add,left,right] at atA atB
    have test := fits (a.val : Int) (b.val : Int) (by omega) atA atB gap
    omega
  · intro fits left right ordered litL litR empty
    obtain ⟨a,addressA,readA⟩ := stretch_lit word 0 left litL
    obtain ⟨b,addressB,readB⟩ := stretch_lit word 0 right litR
    have gap (i : Fin length) (lo : a.val < i.val) (hi : i.val < b.val) : word i = false := by
      have known := stretch_at word 0 i
      simp only [Int.zero_add] at known addressA addressB
      rw [← known]
      exact empty _ (by omega) (by omega)
    simp only [Int.zero_add] at addressA addressB
    have result := fits a b (by omega) readA readB gap
    omega

abbrev Port (height radius : Nat) := Word (height+2*radius)

def profile (port : Port height radius) : Word height :=
  fun i => erode radius (stretch port (-(radius : Int))) (i.val : Int)

def preimage (radius : Nat) (wanted : Word height) : Port height radius :=
  fun i => dilate radius (stretch wanted 0) (-(radius : Int)+(i.val : Int))

theorem profile_spaced (port : Port height radius) : SpacedRows (2*radius) (profile port) := by
  apply (stretch_spacing _ _).mp
  have padded : stretch (profile port) 0 = erode radius (stretch port (-(radius : Int))) := by
    have exact := stretch_sample (erode radius (stretch port (-(radius : Int)))) 0 height
    simp only [Int.zero_add] at exact
    apply exact
    intro y out
    cases status : erode radius (stretch port (-(radius : Int))) y
    · rfl
    · have inside := (erode_exact _ _ _).mp status
      rcases out with before|after
      · have read := inside (y-(radius : Int)) (Int.le_refl _) (by omega)
        rw [stretch_outside port _ _ (.inl (by omega))] at read
        contradiction
      · have read := inside (y+(radius : Int)) (by omega) (Int.le_refl _)
        rw [stretch_outside port _ _ (.inr (by omega))] at read
        contradiction
  rw [padded]
  exact erode_spaced _ _

theorem profile_preimage (radius : Nat) (wanted : Word height) (valid : SpacedRows (2*radius) wanted) :
    profile (preimage radius wanted) = wanted := by
  have source : stretch (preimage radius wanted) (-(radius : Int)) =
      dilate radius (stretch wanted 0) := by
    apply stretch_sample
    intro y out
    cases status : dilate radius (stretch wanted 0) y
    · rfl
    · obtain ⟨j,lo,hi,lit⟩ := (dilate_exact _ _ _).mp status
      rw [stretch_outside wanted 0 j (by simp only [Int.zero_add]; omega)] at lit
      contradiction
  funext i
  unfold profile
  rw [source,dilate_preimage _ _ ((stretch_spacing _ _).mpr valid)]
  simpa only [Int.zero_add] using stretch_at wanted 0 i

theorem profile_image (radius : Nat) (wanted : Word height) :
    (∃ port : Port height radius, profile port = wanted) ↔ SpacedRows (2*radius) wanted := by
  constructor
  · rintro ⟨port,rfl⟩
    exact profile_spaced port
  · intro fits
    exact ⟨preimage radius wanted,profile_preimage radius wanted fits⟩

def columnSeed (west origin : Int) (port : Port height radius) : Config :=
  shift (west,origin) (columnOnly (stretch port (-(radius : Int))))

theorem physical_profile (rule : Rule) (supported : rule = life ∨ rule = highLife) (west origin : Int)
    (port : Port height radius) (i : Fin height) :
    evolve rule radius (columnSeed west origin port) (west+(radius : Int),origin+(i.val : Int)) = profile port i := by
  unfold columnSeed
  rw [evolve_shift]
  change evolve rule radius (columnOnly (stretch port (-(radius : Int))))
    (sub (west+(radius : Int),origin+(i.val : Int)) (west,origin)) = profile port i
  have whereRead : sub (west+(radius : Int),origin+(i.val : Int)) (west,origin) = ((radius : Int),(i.val : Int)) := by
    apply Prod.ext <;> simp only [sub,Prod.fst,Prod.snd] <;> omega
  rw [whereRead]
  apply Bool.eq_iff_iff.mpr
  exact (blank_frontier_exact rule supported _ _ _).trans (erode_exact _ _ _).symm

/-- Only the interior of the relevant initial rectangle must be
    clear east of the west column. Everything outside it is arbitrary. -/
def ClearRectangle (grid : Config) (west origin : Int) (height radius : Nat) : Prop :=
  ∀ p, west < p.1 → p.1 ≤ west+2*(radius : Int) →
    origin-(radius : Int) ≤ p.2 → p.2 < origin+(height : Int)+(radius : Int) → grid p = false

def extractPort (grid : Config) (west origin : Int) (height radius : Nat) : Port height radius :=
  fun i => grid (west,origin-(radius : Int)+(i.val : Int))

theorem physical_profile_local (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (grid : Config) (west origin : Int) (height radius : Nat)
    (clear : ClearRectangle grid west origin height radius) (i : Fin height) :
    evolve rule radius grid (west+(radius : Int),origin+(i.val : Int)) =
      profile (extractPort grid west origin height radius) i := by
  rw [← physical_profile rule supported west origin]
  apply evolve_local
  rintro ⟨x,y⟩ within
  by_cases on : x = west
  · subst x
    have covered := i.isLt
    let j : Fin (height+2*radius) := ⟨(y-origin+(radius : Int)).toNat,by omega⟩
    have addr : (y-origin) = -(radius : Int)+(j.val : Int) := by dsimp [j]; omega
    have restore : y = origin-(radius : Int)+(j.val : Int) := by omega
    unfold columnSeed shift sub columnOnly
    simp only [Prod.fst,Prod.snd,Int.sub_self,decide_true,Bool.true_and,addr,stretch_at,extractPort]
    rw [← restore]
  · have zero := clear (x,y) (by omega) (by omega) (by omega) (by have := i.isLt; omega)
    rw [zero]
    have off : x-west ≠ 0 := by omega
    simp only [columnSeed,shift,sub,columnOnly,Prod.fst,Prod.snd,decide_eq_false off,Bool.false_and]

def size (height radius : Nat) : Nat := countFrom (2*radius) height none

theorem size_short (height radius : Nat) (short : height ≤ 2*radius+2) :
    size height radius = 1+height*(height+1)/2 :=
  counts_free_short _ _ short

private theorem admissible (port : Port height radius) :
    accepts (2*radius) height none (profile port) = true := by
  apply (accepts_iff ..).mpr
  exact ⟨profile_spaced port,fun _ _ _ => trivial⟩

def encodeProfile (port : Port height radius) : Fin (size height radius) :=
  ⟨rankWithTable (2*radius) height none (profile port),by
    rw [rankWithTable_eq]
    exact rank_lt _ _ _ _ (admissible port)⟩

def decodeProfile (code : Fin (size height radius)) : Word height :=
  unrankWithTable (2*radius) height none code.val

def codeWitness (code : Fin (size height radius)) : Port height radius :=
  preimage radius (decodeProfile code)

theorem decode_encode (port : Port height radius) :
    decodeProfile (encodeProfile port) = profile port := by
  unfold decodeProfile
  simp only [encodeProfile,Fin.val_mk,rankWithTable_eq,unrankWithTable_eq]
  exact unrank_rank _ _ _ _ (admissible port)

theorem decoded_local_slot (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (grid : Config) (west origin : Int) (height radius : Nat)
    (clear : ClearRectangle grid west origin height radius) (request : Fin height × Bool) :
    evolve rule radius grid (west+(radius : Int),origin+(request.1.val : Int)) = request.2 ↔
      decodeProfile (encodeProfile (extractPort grid west origin height radius)) request.1 = request.2 := by
  rw [decode_encode,physical_profile_local rule supported grid west origin height radius clear]

theorem codeWitness_profile (code : Fin (size height radius)) : profile (codeWitness code) = decodeProfile code := by
  apply profile_preimage
  unfold decodeProfile
  rw [unrankWithTable_eq]
  exact ((accepts_iff ..).mp (unrank_valid (2*radius) height none code.val code.isLt).1).1

theorem encode_witness (code : Fin (size height radius)) : encodeProfile (codeWitness code) = code := by
  apply Fin.ext
  change rankWithTable (2*radius) height none (profile (codeWitness code)) = code.val
  rw [rankWithTable_eq,codeWitness_profile,decodeProfile,unrankWithTable_eq]
  exact (unrank_valid (2*radius) height none code.val code.isLt).2

/-- A left context may certify an entire profile, and a right slot
    demands one typed row with its specified value. -/
def leftProfile (wanted : Word height) (port : Port height radius) : Prop := profile port = wanted

def rightRow (request : Fin height × Bool) (port : Port height radius) : Prop :=
  profile port request.1 = request.2

theorem exact_iff {Code : Type} (encode : Port height radius → Code) :
    ExactCutCode leftProfile rightRow encode ↔
      ∀ a b, encode a = encode b → profile a = profile b := by
  constructor
  · intro exact a b equal
    funext i
    obtain ⟨port,fromA,fromB⟩ := (exact (profile a) (i,profile b i)).mp ⟨a,b,rfl,rfl,equal⟩
    have known : profile port = profile a := fromA
    have read : profile port i = profile b i := fromB
    rwa [known] at read
  · intro sound wanted request
    constructor
    · rintro ⟨a,b,fromA,fromB,same⟩
      have read : profile b request.1 = request.2 := fromB
      rw [← sound a b same] at read
      exact ⟨a,fromA,read⟩
    · rintro ⟨port,left,right⟩
      exact ⟨port,port,left,right,rfl⟩

theorem exact_code_size (height radius classes : Nat) :
    (∃ encode : Port height radius → Fin classes, ExactCutCode leftProfile rightRow encode) ↔
      size height radius ≤ classes := by
  constructor
  · rintro ⟨encode,valid⟩
    apply exactCutCode_clique_lower _ _ encode codeWitness valid
    intro a b apart
    have different : profile (codeWitness a) ≠ profile (codeWitness b) := by
      intro same
      apply apart
      rw [← encode_witness a,← encode_witness b]
      exact Fin.ext (congrArg (rankWithTable (2*radius) height none) same)
    obtain ⟨i,separate⟩ := Classical.not_forall.mp (fun equal => different (funext equal))
    apply Or.inl
    refine ⟨profile (codeWitness a),(i,profile (codeWitness b) i),rfl,rfl,?_⟩
    rintro ⟨port,first,last⟩
    apply separate
    change profile port = profile (codeWitness a) at first
    change profile port i = profile (codeWitness b) i at last
    simpa only [first] using last
  · intro fits
    refine ⟨fun port => (encodeProfile port).castLE fits,(exact_iff _).mpr ?_⟩
    intro a b equal
    have same : encodeProfile a = encodeProfile b := Fin.ext (congrArg (fun code : Fin classes => code.val) equal)
    rw [← decode_encode a,← decode_encode b,same]

end CVLab.CausalColumnSeam.ExteriorCut.ColumnProfile
