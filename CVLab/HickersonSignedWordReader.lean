import CVLab.HickersonWordReader
import CVLab.TravelingReturnQueries
import CVLab.TravelingFrameAlgebra

namespace CVLab.Hickerson.SignedWordReader

open TravelingFrameAlgebra (Frame act)
open TravelingReturnClock (View phase prepare run)

/-- Reverse the known spatial translation and whole signed periods once.
    The residual is the number of ordinary Life steps needed per source site. -/
def restoreView (frame : Frame) : View :=
  let v := prepare 3 (-1,0) (-frame.clock)
  ⟨sub v.offset frame.offset, v.residual⟩

@[noinline] private def readView (v : View) (observed : Config) (p : Point) : Bool :=
  LocalOracleSquare.read life v.residual observed (sub p v.offset)

/-- Source-plane point oracle from an observed plane and its known frame. -/
def restoreOracle (frame : Frame) (observed : Config) : Config :=
  readView (restoreView frame) observed

def restoreSites (frame : Frame) (p : Point) : List Point :=
  let v := restoreView frame
  LocalOracleSquare.sites v.residual (sub p v.offset)

theorem restoreSites_length (frame : Frame) (p : Point) :
    (restoreSites frame p).length = (2 * phase 3 (-frame.clock) + 1)^2 :=
  LocalOracleSquare.sites_length _ _

theorem restoreSites_bound (frame : Frame) (p : Point) : (restoreSites frame p).length ≤ 25 := by
  rw [restoreSites_length]
  have h := TravelingReturnClock.phase_lt 3 (by decide) (-frame.clock)
  exact Nat.pow_le_pow_left (by omega : 2 * phase 3 (-frame.clock) + 1 ≤ 5) 2

theorem restoreOracle_local (frame : Frame) (p : Point) (x y : Config)
    (agree : ∀ q ∈ restoreSites frame p, x q = y q) :
    restoreOracle frame x p = restoreOracle frame y p := by
  simp only [restoreOracle,readView,LocalOracleSquare.read_exact]
  exact evolve_local life _ (fun q near => agree q ((LocalOracleSquare.mem_sites ..).mpr near))

private theorem restore_shift (frame : Frame) (y : Config) :
    restoreOracle frame (shift frame.offset y) = run life 3 (-1,0) (-frame.clock) y := by
  funext p
  simp only [restoreOracle,readView,restoreView,prepare,LocalOracleSquare.read_exact,
    evolve_shift,run,shift]
  congr 1
  apply Prod.ext <;> dsimp [sub] <;> omega

/-- The inverse oracle recovers every plane carrying the three-step return
    certificate, independently of a grammar or of how the plane was encoded. -/
theorem restoreOracle_exact (frame : Frame) (original : Config)
    (cert : returns life 3 (-1,0) original) :
    restoreOracle frame (act life 3 (-1,0) frame original) = original := by
  rw [act,restore_shift]
  exact TravelingReturnClock.run_reverse life (by decide) cert frame.clock

/-- The finite-word reader receives the prepared inverse point oracle. -/
def readAt (origin : Point) (frame : Frame) (fuel : Nat) (observed : Config) : Option (List Label) :=
  WordReader.read origin fuel (readView (restoreView frame) observed)

theorem readAt_exact (origin : Point) (frame : Frame) (fuel : Nat) (a : Label) (xs : List Label)
    (legal : Legal a xs) (size : (a::xs).length ≤ fuel) :
    readAt origin frame fuel (act life 3 (-1,0) frame (alphabet.render origin (a::xs))) =
      some (a::xs) := by
  change WordReader.read origin fuel (restoreOracle frame _) = _
  rw [restoreOracle_exact frame _ (every_legal_word_returns a xs legal origin)]
  exact WordReader.read_complete origin fuel a xs legal size

theorem readAt_sound (origin : Point) (frame : Frame) (fuel : Nat) (observed : Config)
    {word : List Label} (found : readAt origin frame fuel observed = some word) :
    (∃ a xs, word = a::xs ∧ Legal a xs) ∧ word.length ≤ fuel ∧
      ∀ p ∈ WordReader.sites origin word, restoreOracle frame observed p = alphabet.render origin word p :=
  WordReader.read_sound origin fuel (restoreOracle frame observed) found

/-- Observed sites for replay of a candidate, with multiplicity for overlaps
    between separate source-site queries. This list is for auditing only. -/
def observedSites (origin : Point) (frame : Frame) (word : List Label) : List Point :=
  (WordReader.sites origin word).flatMap (restoreSites frame)

theorem observedSites_length (origin : Point) (frame : Frame) (a : Label) (xs : List Label) :
    (observedSites origin frame (a::xs)).length =
      (10*(a::xs).length+1) * (2*phase 3 (-frame.clock)+1)^2 := by
  have len (points : List Point) :
      (points.flatMap (restoreSites frame)).length = points.length * (2*phase 3 (-frame.clock)+1)^2 := by
    induction points with
    | nil => simp
    | cons p ps ih => simp [ih,restoreSites_length,Nat.succ_mul,Nat.add_comm]
  rw [observedSites,len,WordReader.sites_length]

theorem observedSites_bound (origin : Point) (frame : Frame) (a : Label) (xs : List Label) :
    (observedSites origin frame (a::xs)).length ≤ (10*(a::xs).length+1)*25 := by
  rw [observedSites_length]
  exact Nat.mul_le_mul_left _ ((restoreSites_length frame origin).symm ▸ restoreSites_bound frame origin)

/-- Changing any physical cell outside the observed transcript leaves the
    outcome for this candidate unchanged, including on unpromised planes. -/
theorem readAt_local (origin : Point) (frame : Frame) (fuel : Nat) (a : Label) (xs : List Label)
    (x y : Config) (agree : ∀ p ∈ observedSites origin frame (a::xs), x p = y p) :
    readAt origin frame fuel x = some (a::xs) ↔ readAt origin frame fuel y = some (a::xs) := by
  change WordReader.read origin fuel (restoreOracle frame x) = _ ↔
    WordReader.read origin fuel (restoreOracle frame y) = _
  rw [WordReader.read_iff,WordReader.read_iff]
  have same (p : Point) (mem : p ∈ WordReader.sites origin (a::xs)) :
      restoreOracle frame x p = restoreOracle frame y p :=
    restoreOracle_local frame p x y fun q hq => agree q (List.mem_flatMap.mpr ⟨p,mem,hq⟩)
  constructor
  · rintro ⟨ok,size,hit⟩
    exact ⟨ok,size,fun p hp => (same p hp).symm.trans (hit p hp)⟩
  · rintro ⟨ok,size,hit⟩
    exact ⟨ok,size,fun p hp => (same p hp).trans (hit p hp)⟩

/-- A physical transcript consistent with a sufficiently short legal word
    suffices to return that word, even if other physical cells are unknown. -/
theorem readAt_of_agree (origin : Point) (frame : Frame) (fuel : Nat) (a : Label) (xs : List Label)
    (legal : Legal a xs) (size : (a::xs).length ≤ fuel) (observed : Config)
    (agree : ∀ p ∈ observedSites origin frame (a::xs), observed p =
      act life 3 (-1,0) frame (alphabet.render origin (a::xs)) p) :
    readAt origin frame fuel observed = some (a::xs) :=
  (readAt_local origin frame fuel a xs observed _ agree).mpr (readAt_exact origin frame fuel a xs legal size)

end CVLab.Hickerson.SignedWordReader
