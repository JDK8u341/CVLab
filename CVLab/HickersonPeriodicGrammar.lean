import CVLab.HickersonRepeatView
import CVLab.TravelingFrameAlgebra

namespace CVLab.Hickerson.OpenGrammar

open PeriodicWordCompare (Run copies unfoldRuns)

private theorem repeat_phase {a b : Label} (path : Path a b) (seam : edge b a) (extra : Nat) :
    (path.repeatBlocks seam extra).phase =
      path.phase.repeatBlocks (edgePhaseAndShift b a seam).1 extra := by
  induction extra with
  | zero => rfl
  | succ n ih =>
    change (path.join (path.repeatBlocks seam n) seam).phase = _
    rw [Path.phase_join,ih]
    rfl

/-- Endpoints certify every adjacency, including the self-join of
    each repeated block. Counts are nonzero by construction. -/
inductive Tape : Label → Label → Type where
  | block : Path a b → Tape a b
  | repeated : Path a b → edge b a → (extra : Nat) → Tape a b
  | join : Tape a b → Tape c d → edge b c → Tape a d

def Tape.path : Tape a b → Path a b
  | .block p => p
  | .repeated p seam extra => p.repeatBlocks seam extra
  | .join p q seam => p.path.join q.path seam

def Tape.phase : Tape a b → Tape (advance a) (advance b)
  | .block p => .block p.phase
  | .repeated p seam extra => .repeated p.phase (edgePhaseAndShift _ _ seam).1 extra
  | .join p q seam => .join p.phase q.phase (edgePhaseAndShift _ _ seam).1

theorem Tape.phase_path (tape : Tape a b) : tape.phase.path = tape.path.phase := by
  induction tape with
  | block p => rfl
  | repeated p seam n => exact (repeat_phase p seam n).symm
  | join p q seam hp hq =>
    simp only [Tape.phase,Tape.path,hp,hq,Path.phase_join]

def Tape.view : Tape a b → View a b
  | .block path => View.ofPath path
  | .repeated path seam extra => (View.ofPath path).repeatBlocks seam extra
  | .join p q seam => p.view.join q.view seam

theorem Tape.view_exact (tape : Tape a b) : tape.view.Correct tape.path := by
  induction tape with
  | block p => exact View.ofPath_exact p
  | repeated p seam n => exact View.repeat_exact _ (View.ofPath_exact p) seam n
  | join p q seam hp hq => exact View.join_exact _ _ seam hp hq

/-- Emit the run descriptions once in left-to-right order. The accumulator
    avoids concatenating intermediate run lists. -/
def Tape.runsInto : Tape a b → List (Run Label) → List (Run Label)
  | .block p, rest => ⟨p.word.toArray,1⟩ :: rest
  | .repeated p _ n, rest => ⟨p.word.toArray,n+1⟩ :: rest
  | .join p q _, rest => p.runsInto (q.runsInto rest)

def Tape.runs (tape : Tape a b) : List (Run Label) := tape.runsInto []

theorem Tape.runsInto_exact (tape : Tape a b) (remaining : List (Run Label)) :
    unfoldRuns (tape.runsInto remaining) = tape.path.word ++ unfoldRuns remaining := by
  induction tape generalizing remaining with
  | block p => simp [Tape.runsInto,unfoldRuns,Run.word,Tape.path,copies]
  | repeated p seam n => simp [Tape.runsInto,unfoldRuns,Run.word,Tape.path,Path.repeat_word]
  | join p q seam hp hq =>
    simp only [Tape.runsInto,Tape.path,Path.word_join,hp,hq,List.append_assoc]

theorem Tape.runs_exact (tape : Tape a b) : unfoldRuns tape.runs = tape.path.word := by
  rw [Tape.runs,Tape.runsInto_exact]
  simp [unfoldRuns]

/-- An absolute placement of a typed open tape. -/
structure Placement where
  first : Label
  last : Label
  origin : Point
  tape : Tape first last

def Placement.decode (place : Placement) : Config :=
  shift place.origin place.tape.view.read

def Placement.sample (place : Placement) (sites : List Point) : List Bool :=
  place.tape.view.window place.origin sites

theorem Placement.decode_exact (place : Placement) :
    place.decode = place.tape.path.decode place.origin :=
  place.tape.view.read_at place.tape.view_exact place.origin

def Placement.same (a b : Placement) : Bool :=
  a.origin == b.origin && PeriodicWordCompare.same a.tape.runs b.tape.runs

theorem Placement.same_exact (a b : Placement) :
    a.same b = true ↔ a.decode = b.decode := by
  unfold Placement.same
  rw [Bool.and_eq_true,beq_iff_eq,PeriodicWordCompare.same_iff,Tape.runs_exact,Tape.runs_exact,
    Placement.decode_exact,Placement.decode_exact]
  exact (OpenReader.render_eq_iff a.origin b.origin a.first b.first a.tape.path.tail b.tape.path.tail
    a.tape.path.connected b.tape.path.connected).symm

/-- A sealed placement has both caps from the original grammar. -/
def Placement.sealed (place : Placement) : Prop :=
  starts place.first = true ∧ finishes place.last = true

def Placement.phase (place : Placement) : Placement :=
  ⟨advance place.first,advance place.last,add place.origin (anchorShift place.first),place.tape.phase⟩

theorem Placement.phase_sealed (place : Placement) (good : place.sealed) : place.phase.sealed :=
  ⟨(caps_advance place.first).1 good.1,(caps_advance place.last).2 good.2⟩

theorem Placement.phase_exact (place : Placement) (good : place.sealed) :
    step life place.decode = place.phase.decode := by
  rw [Placement.decode_exact,Placement.decode_exact]
  change step life (alphabet.render place.origin place.tape.path.word) =
    alphabet.render (add place.origin (anchorShift place.first)) place.tape.phase.path.word
  rw [Tape.phase_path]
  exact word_step place.first _ (place.tape.path.closed good.1 good.2) place.origin

def Placement.move (place : Placement) (d : Point) : Placement := {place with origin := add d place.origin}

theorem Placement.move_exact (place : Placement) (d : Point) :
    (place.move d).decode = shift d place.decode := by
  rw [Placement.decode_exact,Placement.decode_exact]
  exact (alphabet.render_shift d place.origin place.tape.path.word).symm

open TravelingFrameAlgebra (Frame act normal)

def Placement.atPhase (place : Placement) (k : Nat) : Placement :=
  if k = 0 then place else if k = 1 then place.phase else place.phase.phase

theorem Placement.atPhase_exact (place : Placement) (good : place.sealed) (k : Nat) (lt : k<3) :
    (place.atPhase k).decode = evolve life k place.decode := by
  have alternatives : k=0 ∨ k=1 ∨ k=2 := by omega
  rcases alternatives with rfl|rfl|rfl
  · rfl
  · exact (place.phase_exact good).symm
  · change place.phase.phase.decode = step life (step life place.decode)
    rw [place.phase_exact good,place.phase.phase_exact (place.phase_sealed good)]

/-- Normalize signed time and extra translation on the compressed syntax.
    Phase mapping visits only the stored panel words. -/
def Placement.atFrame (place : Placement) (frame : Frame) : Placement :=
  let f := normal 3 (-1,0) frame
  (place.atPhase f.clock.toNat).move f.offset

theorem Placement.atFrame_exact (place : Placement) (good : place.sealed) (frame : Frame) :
    (place.atFrame frame).decode = act life 3 (-1,0) frame place.decode := by
  have bound := TravelingFrameAlgebra.normal_bounds 3 (by decide) (-1,0) frame
  rw [Placement.atFrame,Placement.move_exact,Placement.atPhase_exact place good _ (by omega)]
  exact (TravelingFrameAlgebra.act_formula life 3 (-1,0) frame place.decode).symm

def Placement.sameFrame (a b : Placement) (s t : Frame) : Bool :=
  (a.atFrame s).same (b.atFrame t)

theorem Placement.sameFrame_exact (a b : Placement) (s t : Frame) (ha : a.sealed) (hb : b.sealed) :
    a.sameFrame b s t = true ↔ act life 3 (-1,0) s a.decode = act life 3 (-1,0) t b.decode := by
  rw [Placement.sameFrame,Placement.same_exact,Placement.atFrame_exact a ha,Placement.atFrame_exact b hb]

end CVLab.Hickerson.OpenGrammar
