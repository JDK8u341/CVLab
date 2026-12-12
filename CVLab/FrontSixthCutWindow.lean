import CVLab.FrontSixthCutRead

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges

open FrontFifth.History (afterSegment advancePast advancePast_covers)

/-- Read the current column before accepting its input bit into the history. -/
private def step (q : BlockProgram high t) (late : 60 ≤ t) (bit : Bool) :
    StateM (CompactCode high t) Response :=
  fun code => (readCut q late code bit,q.appendBlock late code bit 1)

/-- Return the final history as well, so that a stream can resume at the
    next bit without processing the skipped word or the earlier chunks. -/
def scan (q : BlockProgram high t) (late : 60 ≤ t) (code : CompactCode high t)
    (bits : List Bool) : List Response × CompactCode high t :=
  (bits.mapM (step q late)).run code

theorem scan_nil (q : BlockProgram high t) (late : 60 ≤ t) (code : CompactCode high t) :
    scan q late code [] = ([],code) := by
  unfold scan
  rw [List.mapM_nil]
  rfl

theorem scan_cons (q : BlockProgram high t) (late : 60 ≤ t) (code : CompactCode high t)
    (bit : Bool) (bits : List Bool) :
    scan q late code (bit::bits) =
      let rest := scan q late (q.appendBlock late code bit 1) bits
      (readCut q late code bit :: rest.1,rest.2) := by
  unfold scan
  rw [List.mapM_cons]
  rfl

theorem scan_append (q : BlockProgram high t) (late : 60 ≤ t) (code : CompactCode high t)
    (left right : List Bool) :
    scan q late code (left ++ right) =
      let a := scan q late code left
      let b := scan q late a.2 right
      (a.1 ++ b.1,b.2) := by
  unfold scan
  rw [List.mapM_append]
  rfl

/-- Apply the compressed prefix only once, then use one new bit per column. -/
def Word.window (w : Word) (q : BlockProgram high t) (late : 60 ≤ t)
    (code : CompactCode high t) (bits : List Bool) : List Response :=
  (scan q late (w.apply q late code) bits).1

theorem Word.window_nil (w : Word) (q : BlockProgram high t) (late : 60 ≤ t)
    (code : CompactCode high t) : w.window q late code [] = [] := by
  rw [window,scan_nil]

theorem Word.window_cons (w : Word) (q : BlockProgram high t) (late : 60 ≤ t)
    (code : CompactCode high t) (bit : Bool) (bits : List Bool) :
    w.window q late code (bit :: bits) = w.cut q late code bit ::
      (scan q late (q.appendBlock late (w.apply q late code) bit 1) bits).1 := by
  rw [window,scan_cons]
  rfl

theorem Word.window_length (w : Word) (q : BlockProgram high t) (late : 60 ≤ t)
    (code : CompactCode high t) (bits : List Bool) :
    (w.window q late code bits).length = bits.length := by
  unfold window
  generalize w.apply q late code = start
  induction bits generalizing start with
  | nil => rw [scan_nil]; rfl
  | cons bit bits ih => simp only [scan_cons,List.length_cons,ih]

theorem Word.window_append (w : Word) (q : BlockProgram high t) (late : 60 ≤ t)
    (code : CompactCode high t) (a b : List Bool) :
    w.window q late code (a ++ b) =
      let first := scan q late (w.apply q late code) a
      first.1 ++ (scan q late first.2 b).1 := by
  rw [window,scan_append]

theorem Word.window_eqv {a b : Word} (same : a.Eqv b) (q : BlockProgram high t) (late : 60 ≤ t)
    (code : CompactCode high t) (bits : List Bool) :
    a.window q late code bits = b.window q late code bits := by
  rw [window,window,same.2 q late]

/-- Consecutive samples in the original row's coordinate system. -/
def samples (f : Int → α) (edge : Int) (n : Nat) : List α :=
  (List.range n).map (fun i : Nat => f (edge + (i : Int)))

theorem samples_succ (f : Int → α) (edge : Int) (n : Nat) :
    samples f edge (n+1) = f edge :: samples f (edge+1) n := by
  simp only [samples,List.range_succ_eq_map,List.map_cons,List.map_map,Function.comp_def,
    Int.natCast_zero,Int.add_zero]
  congr 2
  funext i
  congr 1
  omega

private theorem head_exact (q : BlockProgram high t) (late : 60 ≤ t) (row past : Int → Bool)
    (edge : Int) (initial : ∀ x, x < 0 → past x = row (edge+x)) :
    readCut q late (q.catalog.encode past) (row edge) = Obs high t (edge-t) row := by
  have head := readCut_exact q late (q.catalog.encode past) (fun x => row (edge+x))
  have joined : FrontPair.join past (fun x => row (edge+x)) = fun x => row (edge+x) := by
    funext x
    unfold FrontPair.join
    split
    · exact initial x (by assumption)
    · rfl
  simp only [Int.add_zero,q.catalog.exact late,joined,Int.natCast_zero,Int.zero_sub] at head
  rw [head]
  exact Prod.ext (FrontFifth.translate high t row edge)
    (by simp only [Obs,translated,Int.sub_eq_add_neg])

/-- No seed values beyond the last supplied bit enter the observation.
    The output interval starts t columns to the left of the input cut. -/
theorem scan_exact (q : BlockProgram high t) (late : 60 ≤ t) (row past : Int → Bool)
    (edge : Int) (initial : ∀ x, x < 0 → past x = row (edge+x)) (n : Nat) :
    (scan q late (q.catalog.encode past) (samples row edge n)).1 =
      samples (fun x => Obs high t x row) (edge-t) n := by
  induction n generalizing past edge with
  | zero => rw [show samples row edge 0 = [] from rfl,scan_nil]; rfl
  | succ n ih =>
    rw [samples_succ,samples_succ,scan_cons,head_exact q late row past edge initial,
      q.appendBlock_encode,show edge-(t : Int)+1 = edge+1-t by omega]
    have shifted (x : Int) (before : x < 0) :
        afterSegment past (fun _ => row edge) 1 x = row (edge+1+x) := by
      simp only [afterSegment,Int.natCast_one]
      split
      · rename_i old
        rw [initial _ old,Int.add_assoc]
      · rw [show edge+1+x = edge by omega]
    exact congrArg (List.cons _) (ih _ _ shifted)

/-- A sparse prefix covers the physical row from edge up to cut.
    This theorem allows a different but equivalent compressed word. -/
theorem Word.window_exact (w : Word) (q : BlockProgram high t) (late : 60 ≤ t)
    (row past : Int → Bool) (edge : Int) (input : Input) (same : w.Eqv (encode input))
    (initial : ∀ x, x < 0 → past x = row (edge+x)) (covers : FrontStream.Covers row edge input)
    (n : Nat) :
    let cut := edge + (w.width : Int)
    w.window q late (q.catalog.encode past) (samples row cut n) =
      samples (fun x => Obs high t x row) (cut-t) n := by
  dsimp only
  rw [window,same.2 q late,apply_encode,q.advance_encode,same.1]
  exact scan_exact q late row (advancePast past input) _ (advancePast_covers row past edge input initial covers) n

theorem window_encode (q : BlockProgram high t) (late : 60 ≤ t)
    (row past : Int → Bool) (edge : Int) (input : Input)
    (initial : ∀ x, x < 0 → past x = row (edge+x)) (covers : FrontStream.Covers row edge input)
    (n : Nat) :
    let cut := edge + (FrontStream.span input : Int)
    (encode input).window q late (q.catalog.encode past) (samples row cut n) =
      samples (fun x => Obs high t x row) (cut-t) n :=
  (encode input).window_exact q late row past edge input ⟨rfl,fun _ _ _ => rfl⟩ initial covers n

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges
