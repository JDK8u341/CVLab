import CVLab.SeparatedTravel
import CVLab.PackedPlanarReplay

namespace CVLab

/-- Point evaluation of a bounded packed replay. -/
def PlanarRaster.replayFrame (box : PlanarRaster) (sixBirth : Bool) (time : Nat) (input : List Point) : Config :=
  (box.replay sixBirth time (box.encode input)).elim emptyConfig box.read

theorem PlanarRaster.replayFrame_exact {box : PlanarRaster} {sixBirth : Bool} {input output : List Point} {last : Nat}
    (verified : box.checksEvolution sixBirth last input output = true) (time : Nat) (early : time ≤ last) :
    evolve (PlanarRaster.rasterRule sixBirth) time (finitePattern input) = box.replayFrame sixBirth time input := by
  unfold PlanarRaster.checksEvolution at verified
  obtain ⟨⟨fits,_⟩,accepted⟩ := Bool.and_eq_true_iff.mp verified |>.imp Bool.and_eq_true_iff.mp id
  obtain ⟨word,seen⟩ := box.replay_prefix sixBirth early (beq_iff_eq.mp accepted)
  have walk := box.replay_exact sixBirth time _ _ seen
  rw [box.encode_exact _ (fun p mem => of_decide_eq_true (List.all_eq_true.mp fits p mem))] at walk
  simpa only [PlanarRaster.replayFrame,seen,Option.elim_some] using walk

/-- The phase support of a separated periodic piece is proved once. Later
    cycles use its displacement without stepping intermediate layers. -/
structure PeriodicPieceCertificate where
  piece : PeriodicPiece
  phaseCells : Nat → List Point

namespace PeriodicPieceCertificate

def checked (box : PlanarRaster) (sixBirth : Bool) (period : Nat) (cert : PeriodicPieceCertificate) : Bool :=
  (List.range period).all (fun phase => box.checksEvolution sixBirth phase cert.piece.cells (cert.phaseCells phase)) &&
  box.checksEvolution sixBirth period cert.piece.cells (cert.piece.cells.map (PeriodicPiece.view cert.piece.drift 1))

private theorem translatedPattern (points : List Point) (drift : Point) (cycles : Nat) :
    finitePattern (points.map (PeriodicPiece.view drift cycles)) =
      shift (PeriodicPiece.displacement drift cycles) (finitePattern points) :=
  translate_finitePattern points _

theorem checked_returns {box : PlanarRaster} {sixBirth : Bool} {period : Nat} {cert : PeriodicPieceCertificate}
    (pass : cert.checked box sixBirth period = true) : cert.piece.Returns (PlanarRaster.rasterRule sixBirth) period := by
  have verified := PlanarRaster.checksEvolution_sound (Bool.and_eq_true_iff.mp pass).2
  rw [translatedPattern] at verified
  simpa [PeriodicPiece.Returns,PeriodicPiece.displacement] using verified

theorem checked_phase {box : PlanarRaster} {sixBirth : Bool} {period : Nat} {cert : PeriodicPieceCertificate}
    (pass : cert.checked box sixBirth period = true) {phase : Nat} (inside : phase < period) :
    evolve (PlanarRaster.rasterRule sixBirth) phase (finitePattern cert.piece.cells) = finitePattern (cert.phaseCells phase) :=
  PlanarRaster.checksEvolution_sound (List.all_eq_true.mp (Bool.and_eq_true_iff.mp pass).1 phase (List.mem_range.mpr inside))

def checkedSeparation (period : Nat) (left right : PeriodicPieceCertificate) : Bool :=
  (List.range period).all fun phase =>
    (left.phaseCells phase).all fun a => (right.phaseCells phase).all fun b =>
      PeriodicPiece.movingApart 2 a b left.piece.drift right.piece.drift

private theorem checkedSeparation_exact {box : PlanarRaster} {sixBirth : Bool} {period : Nat}
    {left right : PeriodicPieceCertificate} (check : checkedSeparation period left right = true)
    (passA : left.checked box sixBirth period = true) (passB : right.checked box sixBirth period = true)
    (cycles phase : Nat) (inside : phase < period) :
    StencilSeparate (left.piece.atPhase (PlanarRaster.rasterRule sixBirth) cycles phase)
      (right.piece.atPhase (PlanarRaster.rasterRule sixBirth) cycles phase) := by
  intro p q hp hq
  rw [PeriodicPiece.atPhase, checked_phase passA inside,← translatedPattern] at hp
  rw [PeriodicPiece.atPhase, checked_phase passB inside,← translatedPattern] at hq
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.contains_iff_mem.mp hp)
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp (List.contains_iff_mem.mp hq)
  exact PeriodicPiece.movingApart_later
    (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp check phase (List.mem_range.mpr inside)) a ha) b hb)
    cycles

end PeriodicPieceCertificate

/-- A finite transient cut followed by independently translating pieces. -/
structure MovingCutCertificate where
  cut : Nat
  period : Nat
  pieces : List PeriodicPieceCertificate

namespace MovingCutCertificate

def support (cert : MovingCutCertificate) : List Point := cert.pieces.flatMap (·.piece.cells)

def checkedApart (period : Nat) : List PeriodicPieceCertificate → Bool
  | [] => true
  | head :: tail => tail.all (PeriodicPieceCertificate.checkedSeparation period head) && checkedApart period tail

@[nospecialize] def checked (box : PlanarRaster) (sixBirth : Bool) (initial : List Point) (cert : MovingCutCertificate) : Bool :=
  box.checksEvolution sixBirth cert.cut initial cert.support &&
    cert.pieces.all (PeriodicPieceCertificate.checked box sixBirth cert.period) &&
      checkedApart cert.period cert.pieces

private theorem overlay_support (pieces : List PeriodicPieceCertificate) :
    overlay (pieces.map fun p => finitePattern p.piece.cells) = finitePattern (pieces.flatMap (·.piece.cells)) := by
  funext site
  apply Bool.eq_iff_iff.mpr
  rw [overlay_live]
  simp [List.mem_flatMap,finitePattern,List.contains_iff_mem,List.mem_map]
  constructor
  · rintro ⟨_,⟨piece,present,rfl⟩,member⟩
    exact ⟨piece,present,List.contains_iff_mem.mp member⟩
  · rintro ⟨piece,present,member⟩
    exact ⟨finitePattern piece.piece.cells,⟨piece,present,rfl⟩,List.contains_iff_mem.mpr member⟩

private theorem checkedApart_sound {box : PlanarRaster} {sixBirth : Bool} {period : Nat}
    (pieces : List PeriodicPieceCertificate) (apart : checkedApart period pieces = true)
    (allValid : pieces.all (PeriodicPieceCertificate.checked box sixBirth period) = true)
    (cycles phase : Nat) (inside : phase < period) :
    (pieces.map fun piece => piece.piece.atPhase (PlanarRaster.rasterRule sixBirth) cycles phase).Pairwise StencilSeparate := by
  induction pieces with
  | nil => exact .nil
  | cons head tail ih =>
    have ⟨out,after⟩ := Bool.and_eq_true_iff.mp apart
    have ⟨headValid,tailValid⟩ := Bool.and_eq_true_iff.mp allValid
    simp only [List.map_cons,List.pairwise_cons]
    refine ⟨?_,ih after tailValid⟩
    intro config inTail
    obtain ⟨other,member,rfl⟩ := List.mem_map.mp inTail
    exact PeriodicPieceCertificate.checkedSeparation_exact (List.all_eq_true.mp out other member)
      headValid (List.all_eq_true.mp tailValid other member) cycles phase inside

theorem evolve_checked {box : PlanarRaster} {sixBirth : Bool} {initial : List Point} {cert : MovingCutCertificate}
    (passed : cert.checked box sixBirth initial = true) (cycles phase : Nat) (inside : phase ≤ cert.period) :
    evolve (PlanarRaster.rasterRule sixBirth) (cert.cut+(cert.period*cycles+phase)) (finitePattern initial) =
      overlay (cert.pieces.map fun item => item.piece.atPhase (PlanarRaster.rasterRule sixBirth) cycles phase) := by
  obtain ⟨⟨through,allValid⟩,apart⟩ := Bool.and_eq_true_iff.mp passed |>.imp Bool.and_eq_true_iff.mp id
  have first := PlanarRaster.checksEvolution_sound through
  have silence : PlanarRaster.rasterRule sixBirth false 0 = false := by cases sixBirth <;> decide
  rw [evolve_add,first,show cert.support = cert.pieces.flatMap (·.piece.cells) from rfl,← overlay_support]
  have steps := evolve_periodic_overlay silence cert.period (cert.pieces.map (·.piece))
    (fun part member => by
      obtain ⟨item,listed,identity⟩ := List.mem_map.mp member
      rw [← identity]
      exact PeriodicPieceCertificate.checked_returns (List.all_eq_true.mp allValid item listed))
    (fun cycle tick hit => by
      simpa [List.map_map,Function.comp_def] using checkedApart_sound cert.pieces apart allValid cycle tick hit)
    cycles phase inside
  simpa [List.map_map,Function.comp_def] using steps

/-- Keeping just a sublist of certified tracks gives its own autonomous
    evolution, with the same period, phase data and separation guarantee. -/
theorem evolve_subtracks {box : PlanarRaster} {sixBirth : Bool} {initial : List Point} {cert : MovingCutCertificate}
    (passed : cert.checked box sixBirth initial = true) {pieces : List PeriodicPieceCertificate}
    (selected : pieces.Sublist cert.pieces) (cycles phase : Nat) (inside : phase ≤ cert.period) :
    evolve (PlanarRaster.rasterRule sixBirth) (cert.period*cycles+phase)
        (overlay (pieces.map fun item => finitePattern item.piece.cells)) =
      overlay (pieces.map fun item => item.piece.atPhase (PlanarRaster.rasterRule sixBirth) cycles phase) := by
  obtain ⟨⟨_,allValid⟩,apart⟩ := Bool.and_eq_true_iff.mp passed |>.imp Bool.and_eq_true_iff.mp id
  have silence : PlanarRaster.rasterRule sixBirth false 0 = false := by cases sixBirth <;> decide
  have result := evolve_periodic_overlay silence cert.period (pieces.map (·.piece))
    (fun part member => by
      obtain ⟨item,listed,rfl⟩ := List.mem_map.mp member
      exact PeriodicPieceCertificate.checked_returns (List.all_eq_true.mp allValid item (selected.subset listed)))
    (fun cycle tick hit => by
      simpa only [List.map_map,Function.comp_def] using
        (checkedApart_sound cert.pieces apart allValid cycle tick hit).sublist
          (selected.map fun item => item.piece.atPhase (PlanarRaster.rasterRule sixBirth) cycle tick))
    cycles phase inside
  simpa only [List.map_map,Function.comp_def] using result

def translatedLayer (cert : MovingCutCertificate) (cycles phase : Nat) : List Point :=
  cert.pieces.flatMap fun item => (item.phaseCells phase).map (PeriodicPiece.view item.piece.drift cycles)

private theorem overlay_cellLayer {box : PlanarRaster} {sixBirth : Bool} {period : Nat}
    {pieces : List PeriodicPieceCertificate} (allValid : pieces.all (PeriodicPieceCertificate.checked box sixBirth period) = true)
    (cycles phase : Nat) (inside : phase < period) :
    overlay (pieces.map fun item => item.piece.atPhase (PlanarRaster.rasterRule sixBirth) cycles phase) =
      finitePattern (pieces.flatMap fun item => (item.phaseCells phase).map (PeriodicPiece.view item.piece.drift cycles)) := by
  have piece_eq (item : PeriodicPieceCertificate) (listed : item ∈ pieces) :
      item.piece.atPhase (PlanarRaster.rasterRule sixBirth) cycles phase =
        finitePattern ((item.phaseCells phase).map (PeriodicPiece.view item.piece.drift cycles)) := by
    rw [PeriodicPiece.atPhase,PeriodicPieceCertificate.checked_phase (List.all_eq_true.mp allValid item listed) inside,
      PeriodicPieceCertificate.translatedPattern]
  funext site
  apply Bool.eq_iff_iff.mpr
  rw [overlay_live]
  constructor
  · rintro ⟨_,there,active⟩
    obtain ⟨item,listed,rfl⟩ := List.mem_map.mp there
    rw [piece_eq item listed] at active
    exact List.contains_iff_mem.mpr (List.mem_flatMap.mpr ⟨item,listed,List.contains_iff_mem.mp active⟩)
  · intro active
    obtain ⟨item,listed,there⟩ := List.mem_flatMap.mp (List.contains_iff_mem.mp active)
    exact ⟨_,List.mem_map.mpr ⟨item,listed,rfl⟩,
      (congrFun (piece_eq item listed) site).trans (List.contains_iff_mem.mpr there)⟩

theorem evolve_checked_cells {box : PlanarRaster} {sixBirth : Bool} {initial : List Point} {cert : MovingCutCertificate}
    (passed : cert.checked box sixBirth initial = true) (cycles phase : Nat) (inside : phase < cert.period) :
    evolve (PlanarRaster.rasterRule sixBirth) (cert.cut+(cert.period*cycles+phase)) (finitePattern initial) =
      finitePattern (cert.translatedLayer cycles phase) := by
  rw [cert.evolve_checked passed cycles phase (Nat.le_of_lt inside)]
  exact overlay_cellLayer (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp passed).1).2 cycles phase inside

/-- Compute a point of a certified trace by bounded replay before the
    cut, and by translation of the recorded phase afterwards. -/
def frame (cert : MovingCutCertificate) (box : PlanarRaster) (sixBirth : Bool)
    (input : List Point) (time : Nat) : Config :=
  if time < cert.cut then box.replayFrame sixBirth time input
  else finitePattern (cert.translatedLayer ((time-cert.cut)/cert.period) ((time-cert.cut)%cert.period))

theorem frame_exact {box : PlanarRaster} {sixBirth : Bool} {input : List Point} {cert : MovingCutCertificate}
    (passed : cert.checked box sixBirth input = true) (positive : 0 < cert.period) (time : Nat) :
    evolve (PlanarRaster.rasterRule sixBirth) time (finitePattern input) = cert.frame box sixBirth input time := by
  by_cases early : time < cert.cut
  · have verified := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp passed).1).1
    rw [frame,if_pos early]
    exact PlanarRaster.replayFrame_exact verified time (Nat.le_of_lt early)
  · let age := time-cert.cut
    have spent := Nat.mod_add_div age cert.period
    have elapsed : time = cert.cut+(cert.period*(age/cert.period)+age%cert.period) := by
      dsimp [age] at spent ⊢
      omega
    rw [frame,if_neg early]
    calc
      _ = evolve (PlanarRaster.rasterRule sixBirth) (cert.cut+(cert.period*(age/cert.period)+age%cert.period))
          (finitePattern input) := congrArg (fun t => evolve (PlanarRaster.rasterRule sixBirth) t (finitePattern input)) elapsed
      _ = _ := evolve_checked_cells passed _ _ (Nat.mod_lt _ positive)

theorem evolve_subtracks_cells {box : PlanarRaster} {sixBirth : Bool} {initial : List Point} {cert : MovingCutCertificate}
    (passed : cert.checked box sixBirth initial = true) {pieces : List PeriodicPieceCertificate}
    (selected : pieces.Sublist cert.pieces) (cycles phase : Nat) (inside : phase < cert.period) :
    evolve (PlanarRaster.rasterRule sixBirth) (cert.period*cycles+phase)
        (overlay (pieces.map fun item => finitePattern item.piece.cells)) =
      finitePattern (pieces.flatMap fun item => (item.phaseCells phase).map (PeriodicPiece.view item.piece.drift cycles)) := by
  rw [evolve_subtracks passed selected cycles phase (Nat.le_of_lt inside)]
  have allValid := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp passed).1).2
  exact overlay_cellLayer (List.all_eq_true.mpr fun item listed => List.all_eq_true.mp allValid item (selected.subset listed))
    cycles phase inside

/-- A moving observation at any certified phase. An absent cell may be
    justified by a different separating axis for each track and source cell. -/
def checkedPhaseProbe (cert : MovingCutCertificate) (phase : Nat) (site drift : Point) (wanted : Bool) : Bool :=
  if wanted then cert.pieces.any (fun item => item.piece.drift == drift && (item.phaseCells phase).contains site)
  else cert.pieces.all (fun item => (item.phaseCells phase).all (fun p => PeriodicPiece.movingApart 0 p site item.piece.drift drift))

theorem checkedPhaseProbe_exact {box : PlanarRaster} {sixBirth : Bool} {initial : List Point} {cert : MovingCutCertificate}
    (passed : cert.checked box sixBirth initial = true) {phase : Nat} (inside : phase < cert.period)
    {site drift : Point} {wanted : Bool} (probe : cert.checkedPhaseProbe phase site drift wanted = true) (cycles : Nat) :
    evolve (PlanarRaster.rasterRule sixBirth) (cert.cut+(cert.period*cycles+phase)) (finitePattern initial)
      (PeriodicPiece.view drift cycles site) = wanted := by
  rw [evolve_checked_cells passed cycles phase inside]
  cases wanted with
  | false =>
    apply Bool.eq_false_iff.mpr
    intro live
    obtain ⟨item,listed,active⟩ := List.mem_flatMap.mp (List.contains_iff_mem.mp live)
    obtain ⟨p,there,same⟩ := List.mem_map.mp active
    have all : cert.pieces.all (fun item => (item.phaseCells phase).all
        (fun p => PeriodicPiece.movingApart 0 p site item.piece.drift drift)) = true := probe
    have checked := List.all_eq_true.mp (List.all_eq_true.mp all item listed) p there
    exact PeriodicPiece.movingApart_later (margin := 0) checked cycles (by rw [same]; omega)
  | true =>
    have existsPiece : cert.pieces.any (fun item => item.piece.drift == drift && (item.phaseCells phase).contains site) = true := probe
    obtain ⟨item,listed,known⟩ := List.any_eq_true.mp existsPiece
    have ⟨equals,contains⟩ := Bool.and_eq_true_iff.mp known
    exact List.contains_iff_mem.mpr (List.mem_flatMap.mpr ⟨item,listed,List.mem_map.mpr
      ⟨site,List.contains_iff_mem.mp contains,by rw [beq_iff_eq.mp equals]⟩⟩)

/-- Positive probes retain a chosen physical cell with exactly the probe's
    drift. Negative probes are separated from every cell for all cycles. -/
def checkedProbe (cert : MovingCutCertificate) (site drift : Point) (wanted : Bool) : Bool :=
  if wanted then cert.pieces.any (fun item => item.piece.drift == drift && item.piece.cells.contains site)
  else cert.pieces.all (fun item => item.piece.cells.all (fun p => PeriodicPiece.movingApart 0 p site item.piece.drift drift))

theorem checkedProbe_exact {box : PlanarRaster} {sixBirth : Bool} {initial : List Point} {cert : MovingCutCertificate}
    (passed : cert.checked box sixBirth initial = true) {site drift : Point} {wanted : Bool}
    (probe : cert.checkedProbe site drift wanted = true) (cycles : Nat) :
    evolve (PlanarRaster.rasterRule sixBirth) (cert.cut+cert.period*cycles) (finitePattern initial)
      (PeriodicPiece.view drift cycles site) = wanted := by
  have formula := cert.evolve_checked passed cycles 0 (Nat.zero_le _)
  rw [Nat.add_zero] at formula
  rw [formula]
  cases wanted with
  | false =>
    apply Bool.eq_false_iff.mpr
    intro live
    obtain ⟨found,there,active⟩ := overlay_live.mp live
    obtain ⟨item,member,rfl⟩ := List.mem_map.mp there
    rw [PeriodicPiece.atPhase,evolve,← PeriodicPieceCertificate.translatedPattern] at active
    obtain ⟨q,hq,samePoint⟩ := List.mem_map.mp (List.contains_iff_mem.mp active)
    have all : cert.pieces.all (fun item => item.piece.cells.all
        (fun p => PeriodicPiece.movingApart 0 p site item.piece.drift drift)) = true := probe
    have checked := List.all_eq_true.mp (List.all_eq_true.mp all item member) q hq
    exact PeriodicPiece.movingApart_later (margin := 0) checked cycles (by rw [samePoint]; omega)
  | true =>
    have existsPiece : cert.pieces.any (fun item => item.piece.drift == drift && item.piece.cells.contains site) = true := probe
    obtain ⟨item,member,known⟩ := List.any_eq_true.mp existsPiece
    obtain ⟨equals,contains⟩ := Bool.and_eq_true_iff.mp known
    refine overlay_live.mpr ⟨_,List.mem_map.mpr ⟨item,member,rfl⟩,?_⟩
    rw [PeriodicPiece.atPhase,evolve,← PeriodicPieceCertificate.translatedPattern]
    exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨site,List.contains_iff_mem.mp contains,
      by rw [beq_iff_eq.mp equals]⟩)

end MovingCutCertificate

end CVLab
