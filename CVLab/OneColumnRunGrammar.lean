import CVLab.OneColumnRunReadout

namespace CVLab.CausalColumnSeam.ExteriorCut.BlankWestRuns.Inverse

/-- Run lengths are typed by the associated list of row requests. The intervening
    dead row is the certificate allowing one run to be solved independently. -/
inductive Derives (time : Nat) : List Check → Prop where
  | nil : Derives time []
  | dead {check : Check} {tail : List Check} :
      check dark = true → Derives time tail → Derives time (check::tail)
  | lastRun {head : List Check} :
      head ≠ [] → permitsRun time head.length head = true → Derives time head
  | withRun {head : List Check} {gap : Check} {tail : List Check} :
      head ≠ [] → permitsRun time head.length head = true → gap dark = true →
      Derives time tail → Derives time (head ++ gap::tail)

def FiniteFits (time : Nat) (origin : Int) (requests : List Check) : Prop :=
  ∃ input : List Bool, input.length = requests.length ∧
    checkRows (run time empty (tape origin input)) origin requests = true

theorem Derives.finiteFits {time : Nat} {requests : List Check} (derived : Derives time requests)
    (origin : Int) : FiniteFits time origin requests := by
  induction derived generalizing origin with
  | nil => exact ⟨[],rfl,rfl⟩
  | @dead check tail accepts _ prior =>
    obtain ⟨input,size,reads⟩ := prior (origin+1)
    exact ⟨false::input,by simp [size],by rw [deadCons_check,accepts,reads]; rfl⟩
  | @lastRun head _ accepts =>
    exact ⟨List.replicate head.length true,List.length_replicate,by rw [finalRun_check,accepts]⟩
  | @withRun head gap tail _ accepts gapFits _ prior =>
    obtain ⟨input,size,reads⟩ := prior (origin+(head.length : Int)+1)
    refine ⟨List.replicate head.length true ++ false::input,by simp [size],?_⟩
    rw [runCons_check,accepts,gapFits,reads]
    rfl

private theorem split_live (input : List Bool) : ∃ count rest,
    input = List.replicate count true ++ rest ∧ (rest = [] ∨ ∃ tail, rest = false::tail) := by
  induction input with
  | nil => exact ⟨0,[],rfl,.inl rfl⟩
  | cons bit input prior =>
    cases bit
    · exact ⟨0,false::input,rfl,.inr ⟨input,rfl⟩⟩
    · obtain ⟨count,rest,equal,shape⟩ := prior
      exact ⟨count+1,rest,by simp only [List.replicate_succ,List.cons_append,← equal],shape⟩

private theorem fits_proof (time : Nat) (size : Nat) :
    ∀ (requests : List Check), requests.length = size →
      ∀ (origin : Int), FiniteFits time origin requests → Derives time requests := by
  induction size using Nat.strongRecOn with
  | ind size prior =>
    intro requests count origin
    rintro ⟨input,lengthEq,reads⟩
    cases input with
    | nil =>
      have emptyRequests : requests = [] := List.length_eq_zero_iff.mp lengthEq.symm
      rw [emptyRequests]
      exact .nil
    | cons bit input =>
      cases bit
      · cases requests with
        | nil => simp at lengthEq
        | cons check tail =>
          rw [deadCons_check,Bool.and_eq_true] at reads
          exact .dead reads.1 (prior tail.length (by simp only [List.length_cons] at count; omega)
            tail rfl (origin+1) ⟨input,by simpa using lengthEq,reads.2⟩)
      · obtain ⟨runLength,remaining,equal,shape⟩ := split_live (true::input)
        have positive : 0 < runLength := by
          apply Nat.pos_of_ne_zero
          intro zero
          rw [zero,List.replicate_zero,List.nil_append] at equal
          rcases shape with none|⟨rest,deadStart⟩
          · rw [none] at equal
            cases equal
          · rw [deadStart] at equal
            cases List.cons.inj equal |>.1
        rw [equal] at lengthEq reads
        rcases shape with rfl|⟨suffix,rfl⟩
        · simp only [List.append_nil,List.length_replicate] at lengthEq reads
          apply Derives.lastRun (by intro gone; simp [gone] at lengthEq; omega)
          rw [lengthEq] at reads
          rwa [finalRun_check] at reads
        · have lengths : requests.length = runLength + (suffix.length+1) := by
            simpa only [List.length_append,List.length_replicate,List.length_cons] using lengthEq.symm
          let head := requests.take runLength
          let tail := requests.drop (runLength+1)
          let gap := requests[runLength]'(by omega)
          have countHead : head.length = runLength := by
            change (requests.take runLength).length = runLength
            rw [List.length_take,Nat.min_eq_left (by omega)]
          have countTail : tail.length = suffix.length := by
            simp only [tail,List.length_drop]
            omega
          have splitRequests : requests = head ++ gap::tail := by
            unfold head tail gap
            rw [← List.drop_eq_getElem_cons (by omega : runLength < requests.length),List.take_append_drop]
          have chunked :
              checkRows (run time empty (tape origin (List.replicate head.length true ++ false::suffix)))
                origin (head ++ gap::tail) = true := by
            simpa only [countHead,← splitRequests] using reads
          rw [runCons_check,Bool.and_eq_true,Bool.and_eq_true] at chunked
          have derived := prior tail.length (by omega) tail rfl (origin+(head.length : Int)+1)
            ⟨suffix,countTail.symm,chunked.2⟩
          rw [splitRequests]
          exact .withRun (by intro gone; simp [gone] at countHead; omega) chunked.1.1 chunked.1.2 derived

theorem derives_iff_finite (time : Nat) (origin : Int) (requests : List Check) :
    Derives time requests ↔ FiniteFits time origin requests :=
  ⟨fun proof => proof.finiteFits origin,fits_proof time requests.length requests rfl origin⟩

def unrestricted : Check := fun _ => true

def withHalo (time : Nat) (requests : List Check) : List Check :=
  List.replicate time unrestricted ++ requests ++ List.replicate time unrestricted

private theorem checkRows_unrestricted (tracks : Line × Line) (origin : Int) (count : Nat) :
    checkRows tracks origin (List.replicate count unrestricted) = true := by
  induction count generalizing origin with
  | zero => rfl
  | succ count prior => simp [List.replicate_succ,checkRows,unrestricted,prior]

theorem checkRows_withHalo (tracks : Line × Line) (origin : Int) (time : Nat) (requests : List Check) :
    checkRows tracks (origin-(time : Int)) (withHalo time requests) = checkRows tracks origin requests := by
  simp only [withHalo,checkRows_append,List.length_replicate,checkRows_unrestricted,Bool.true_and,Bool.and_true]
  rw [show origin-(time : Int)+(time : Int) = origin by omega]

def Fits (time : Nat) (origin : Int) (requests : List Check) : Prop :=
  ∃ east : Line, checkRows (run time empty east) origin requests = true

/-- A finite request window never needs more than its two radius-time buffers,
    even if the original eastern column is infinite. -/
theorem derives_iff_fits (time : Nat) (origin : Int) (requests : List Check) :
    Derives time (withHalo time requests) ↔ Fits time origin requests := by
  rw [derives_iff_finite time (origin-(time : Int))]
  constructor
  · rintro ⟨input,_,reads⟩
    rw [checkRows_withHalo] at reads
    exact ⟨tape (origin-(time : Int)) input,reads⟩
  · rintro ⟨east,reads⟩
    let low := origin-(time : Int)
    let extent := (withHalo time requests).length
    let input := List.ofFn fun i : Fin extent => east (low+(i.val : Int))
    refine ⟨input,List.length_ofFn,?_⟩
    rw [checkRows_withHalo]
    have same : checkRows (run time empty (tape low input)) origin requests =
        checkRows (run time empty east) origin requests := by
      apply checkRows_eq
      intro y yLow yHigh
      have localReads := run_local empty (tape low input) empty east time y (by
        intro j lower upper
        refine ⟨rfl,?_⟩
        change tape low (List.ofFn (fun i : Fin extent => east (low+(i.val : Int)))) j = east j
        rw [tape_window]
        apply if_pos
        dsimp [low,extent]
        simp only [withHalo,List.length_append,List.length_replicate,Int.natCast_add]
        omega)
      exact Prod.ext localReads.1 localReads.2
    exact same.trans reads

def physicalTracks (high : Bool) (grid : Config) (column : Int) (time : Nat) : Line × Line :=
  (fun y => CVLab.evolve (probeRule high) time grid (column+(time : Int),y),
   fun y => CVLab.evolve (probeRule high) time grid (column+(time : Int)+1,y))

theorem tracks_exact (high : Bool) (grid : Config) (column : Int) (time : Nat)
    (eastBlank : ∀ p, column+1 < p.1 → grid p = false)
    (westBlank : ∀ y, grid (column,y) = false) :
    physicalTracks high grid column time = run time empty (fun y => grid (column+1,y)) := by
  apply Prod.ext <;> funext y
  · have exactValue := physical_exact high grid column eastBlank time y (0 : Fin 2)
    rw [funext westBlank] at exactValue
    change CVLab.evolve (probeRule high) time grid (column+(time : Int)+0,y) = _ at exactValue
    simpa only [physicalTracks,Int.add_zero] using exactValue
  · have exactValue := physical_exact high grid column eastBlank time y (1 : Fin 2)
    rw [funext westBlank] at exactValue
    exact exactValue

def installs (column : Int) (east : Line) : Config :=
  fun p => if p.1 = column+1 then east p.2 else false

def PhysicalFits (high : Bool) (column : Int) (time : Nat) (origin : Int) (requests : List Check) : Prop :=
  ∃ grid : Config, (∀ p, column+1 < p.1 → grid p = false) ∧
    (∀ y, grid (column,y) = false) ∧
    checkRows (physicalTracks high grid column time) origin requests = true

theorem fits_iff_physical (high : Bool) (column : Int) (time : Nat) (origin : Int) (requests : List Check) :
    Fits time origin requests ↔ PhysicalFits high column time origin requests := by
  constructor
  · rintro ⟨east,reads⟩
    have eastBlank (p : Point) (outside : column+1 < p.1) : installs column east p = false := by
      exact if_neg (by omega)
    have westBlank (y : Int) : installs column east (column,y) = false := by
      exact if_neg (by simp; omega)
    refine ⟨installs column east,eastBlank,westBlank,?_⟩
    rw [tracks_exact high _ column time eastBlank westBlank]
    simpa only [installs,if_pos rfl] using reads
  · rintro ⟨grid,eastBlank,westBlank,reads⟩
    rw [tracks_exact high _ column time eastBlank westBlank] at reads
    exact ⟨fun y => grid (column+1,y),reads⟩

end CVLab.CausalColumnSeam.ExteriorCut.BlankWestRuns.Inverse
