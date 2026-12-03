import CVLab.ClockTicketFields
import CVLab.RectangleGliderCanonicalClock

namespace CVLab.DelayedBlocks.Dense.Named.LifeHistory.RectangleCover.Glider.Words

open FiniteClockBlocks

/-- Number of labels for all finite relations of this size at clocks below H. -/
def clockClasses (l r H : Nat) := classes H (2^(l*r)) (topBase l r)

private theorem top_fits (l r : Nat) : topBase l r ≤ 2^(l*r) :=
  Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left l (Nat.sub_le ..))

/-- The least admissible clock represents the same plane and stays below H. -/
def boundedCanonical (w : Word l r) (t : Fin H) : Word l r × Fin H :=
  let rep := canonical w t.val
  (rep.1,⟨rep.2,Nat.lt_of_le_of_lt (canonical_le w t.val) t.isLt⟩)

/-- Darkness has rank zero at every positive horizon. Its bound is proof
    data, so construction does not evaluate the size of the catalog. -/
def darkLabel (l r H : Nat) (positive : 0 < H) : Fin (clockClasses l r H) :=
  ⟨0,by unfold clockClasses classes; rw [if_neg (by omega)]; omega⟩

def encodeClock (w : Word l r) (t : Fin H) : Fin (clockClasses l r H) :=
  if w.val = 0 then darkLabel l r H (Nat.zero_lt_of_lt t.isLt) else
    let rep := boundedCanonical w t
    rank (issue rep.1 rep.2 (canonical_valid w t.val))

private theorem encodeClock_rank (w : Word l r) (t : Fin H) :
    encodeClock w t = rank (issue (boundedCanonical w t).1 (boundedCanonical w t).2
      (canonical_valid w t.val)) := by
  by_cases dark : w.val = 0
  · simp [encodeClock,dark,boundedCanonical,canonical,issue,rank,darkLabel]
  · simp [encodeClock,dark]

private theorem horizon_positive (c : Fin (clockClasses l r H)) : 0 < H := by
  by_cases empty : H = 0
  · have bound := c.isLt
    simp [clockClasses,classes,empty] at bound
  · omega

def representative (l r H : Nat) (c : Fin (clockClasses l r H)) : Word l r × Fin H :=
  if c.val = 0 then (zeroWord l r,⟨0,horizon_positive c⟩)
  else fields (Nat.two_pow_pos _) (top_fits l r) (unrank c)

private theorem representative_fields (c : Fin (clockClasses l r H)) :
    representative l r H c = fields (Nat.two_pow_pos _) (top_fits l r) (unrank c) := by
  by_cases dark : c.val = 0
  · simp [representative,unrank,dark,fields,zeroWord]
  · simp [representative,dark]

@[simp] theorem representative_darkLabel (l r H : Nat) (positive : 0 < H) :
    representative l r H (darkLabel l r H positive) = (zeroWord l r,⟨0,positive⟩) := by
  simp [representative,darkLabel]

/-- Read a prepared word, displacement and phase without unpacking the
    clock ticket or repeating the clock division in the coordinate loop. -/
@[noinline] private def sampleWord (w : Word l r) (drift : Int) (phase : Fin 4)
    (points : List Point) : List Bool :=
  points.map fun p =>
    (DiagonalGliderGrid.phaseKey (fun _ => 0) phase (sub p (drift,drift))).elim false
      (fun ij => slotBit l r w ij.1 ij.2)

def window (l r H : Nat) (c : Fin (clockClasses l r H)) (points : List Point) : List Bool :=
  let rep := representative l r H c
  let time := rep.2.val
  sampleWord rep.1 (↑(time/4)) ⟨time%4,Nat.mod_lt _ (by decide)⟩ points

def decodeClock (l r H : Nat) (c : Fin (clockClasses l r H)) : Config :=
  let rep := representative l r H c
  wordPlane l r rep.1 rep.2.val

theorem decode_darkLabel (l r H : Nat) (positive : 0 < H) :
    decodeClock l r H (darkLabel l r H positive) = fun _ => false := by
  rw [decodeClock,representative_darkLabel]
  exact zero_dark l r 0

theorem window_darkLabel (l r H : Nat) (positive : 0 < H) (points : List Point) :
    window l r H (darkLabel l r H positive) points = points.map (fun _ => false) :=
  congrArg (fun f => points.map f) (decode_darkLabel l r H positive)

theorem representative_encode (w : Word l r) (t : Fin H) :
    representative l r H (encodeClock w t) = boundedCanonical w t := by
  simp only [representative_fields,encodeClock_rank,unrank_rank,fields_issue]

theorem decode_encode (w : Word l r) (t : Fin H) :
    decodeClock l r H (encodeClock w t) = wordPlane l r w t.val := by
  rw [decodeClock,representative_encode]
  exact canonical_plane w t.val

private theorem issue_congr {a b : Fin W × Fin H} (eq : a = b)
    {ha : ValidFields V a.1.val a.2.val} {hb : ValidFields V b.1.val b.2.val} :
    issue a.1 a.2 ha = issue b.1 b.2 hb := by cases eq; rfl

theorem encode_representative (c : Fin (clockClasses l r H)) :
    encodeClock (representative l r H c).1 (representative l r H c).2 = c := by
  rw [representative_fields,encodeClock_rank]
  let q : Ticket H (2^(l*r)) (topBase l r) := unrank c
  let rep := fields (Nat.two_pow_pos _) (top_fits l r) q
  have valid := valid_fields (Nat.two_pow_pos _) (Nat.two_pow_pos (l*(r-1))) (top_fits l r) q
  have fixed : canonical rep.1 rep.2.val = (rep.1,rep.2.val) :=
    canonical_fixed rep.1 rep.2.val valid
  have identity : boundedCanonical rep.1 rep.2 = rep := Prod.ext (congrArg (fun x : Word l r × Nat => x.1) fixed) (Fin.ext (congrArg (fun x : Word l r × Nat => x.2) fixed))
  change rank (issue (boundedCanonical rep.1 rep.2).1 (boundedCanonical rep.1 rep.2).2 _) = c
  have back := issue_fields (Nat.two_pow_pos _) (Nat.two_pow_pos (l*(r-1))) (top_fits l r) q
  exact (congrArg rank ((issue_congr identity).trans back)).trans (rank_unrank c)

theorem encode_eq_iff (w z : Word l r) (s t : Fin H) :
    encodeClock w s = encodeClock z t ↔ wordPlane l r w s.val = wordPlane l r z t.val := by
  constructor
  · intro e
    rw [← decode_encode w s,e,decode_encode]
  · intro planes
    have fixed := (canonical_eq_iff w s.val z t.val).mpr planes
    have same : boundedCanonical w s = boundedCanonical z t := Prod.ext (congrArg (fun x : Word l r × Nat => x.1) fixed) (Fin.ext (congrArg (fun x : Word l r × Nat => x.2) fixed))
    rw [encodeClock_rank,encodeClock_rank]
    exact congrArg rank (issue_congr same)

theorem decodeClock_inj (c d : Fin (clockClasses l r H))
    (same : decodeClock l r H c = decodeClock l r H d) : c=d := by
  rw [← encode_representative c,← encode_representative d]
  exact (encode_eq_iff ..).mpr same

theorem window_exact (w : Word l r) (t : Fin H) (points : List Point) :
    window l r H (encodeClock w t) points = points.map (wordPlane l r w t.val) :=
  congrArg (fun f => points.map f) (decode_encode w t)

/-- A closed relation program uses the same rank space as an explicit cover.
    Packing the streamed result performs one query for each matrix name. -/
def encodeProgram (e : Expr [] (.relation l r)) (t : Fin H) : Fin (clockClasses l r H) :=
  encodeClock (packCover (compile e)) t

theorem decode_program_exact (rul : Rule) (supported : rul = life ∨ rul = highLife)
    (e : Expr [] (.relation l r)) (t : Fin H) :
    decodeClock l r H (encodeProgram e t) =
      evolve rul t.val ((grid (e.eval (Value := Value) interpret .nil)).decode 0) := by
  rw [encodeProgram,decode_encode,wordPlane_pack,read_exact rul supported,compile_grid]

theorem window_program_exact (rul : Rule) (supported : rul = life ∨ rul = highLife)
    (e : Expr [] (.relation l r)) (t : Fin H) (points : List Point) :
    window l r H (encodeProgram e t) points =
      points.map (evolve rul t.val ((grid (e.eval (Value := Value) interpret .nil)).decode 0)) :=
  congrArg (fun f => points.map f) (decode_program_exact rul supported e t)

/-- The physical covers may be redundant and the candidate decoder can be
    an arbitrary function of a label and a position. -/
theorem capacity_iff (l r H labels : Nat) :
    (∃ (encode : Cover l r → Fin H → Fin labels) (answer : Fin labels → Config),
      ∀ c t, answer (encode c t) = (prepare c t.val).read) ↔ clockClasses l r H ≤ labels := by
  constructor
  · rintro ⟨encode,answer,correct⟩
    let rep := representative l r H
    let witness (c : Fin (clockClasses l r H)) := wordCover l r (rep c).1
    apply finCode_card_le (fun c => encode (witness c) (rep c).2)
    intro c d e
    apply decodeClock_inj
    have read := congrArg answer e
    simpa only [correct,witness,wordCover_read] using read
  · intro enough
    let encode (c : Cover l r) (t : Fin H) := (encodeClock (packCover c) t).castLE enough
    let answer (k : Fin labels) : Config :=
      if h : k.val < clockClasses l r H then decodeClock l r H ⟨k.val,h⟩ else fun _ => false
    refine ⟨encode,answer,fun c t => ?_⟩
    simpa [answer,encode,(encodeClock (packCover c) t).isLt,decode_encode] using wordPlane_pack c t.val

end CVLab.DelayedBlocks.Dense.Named.LifeHistory.RectangleCover.Glider.Words
