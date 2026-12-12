import CVLab.FrontSixthSeparator
import CVLab.FrontSixthAgeObstruction

open CVLab CVLab.FrontSixth.History CVLab.FrontSixth.History.ActionRank
open CVLab.FrontSixth.History.ActionRank.Horizon.AllAges
open CVLab.FrontSixth.History.ActionRank.Horizon (Form)
open CVLab.FrontFifth.History (advancePast)
open Dense (Question)

private inductive Expect where
  | same
  | threshold
  | edge (i : Fin 5)
  | pulse (i : Fin 12)
  | reset (rule : Bool) (age : Nat)
  deriving Repr

private def tag (p : Question) :=
  (p.rule,p.age,(FrontFifth.History.rank p.age (by have := p.late; omega) p.prior).val,
    p.offset,p.line)

private def matchesExpected (width : Nat) (e : Expect) (p : Question) : Bool :=
  match e with
  | .same => false
  | .threshold => p.line == .outer
  | .edge i => if pos : 0 < width then tag p == tag (Question.edge width pos i) else false
  | .pulse i => tag p == tag (Question.pulse 0 i)
  | .reset rule age => p.line == .sixth && p.rule == rule && p.age == age && p.offset == 0

private structure Ready where
  rule : Bool
  age : Nat
  q : BlockProgram rule age

private def lookup (p : Question) : List Ready → Option (BlockProgram p.rule p.age)
  | [] => none
  | x :: xs =>
    if r : x.rule = p.rule then
      if t : x.age = p.age then some (r ▸ t ▸ x.q) else lookup p xs
    else lookup p xs

private def cone (p : Question) (w : Word) : Bool :=
  let past := advancePast (p.prior.representative p.age) w.replay
  let row := FrontPair.join past (fun _ => true)
  let col := PeriodicColumns.sixthCone (PeriodicColumns.planarRule p.rule) row p.age
    ((p.offset : Int)-p.age)
  p.line.select (FrontFifth.readColumn col.outer,col.sixth)

private def specimen (b : Nat) (i : Fin 3) (on : Bool) : Word :=
  Obstruction.specimen b i (width := 8*b+128) (by unfold Obstruction.center; omega) on

private def tip (width h : Nat) := encode [⟨true,width-h-1⟩,⟨false,h+1⟩]
private def reset (n : Nat) := encode [⟨false,126-n⟩,⟨true,n⟩,⟨false,1⟩,⟨true,1⟩]
private def dark (width : Nat) := encode [⟨false,width⟩]

private def casesToCheck (width : Nat) (b : Nat) : List (Word × Word × Expect) :=
  let edges := (List.finRange 5).map fun i =>
    (tip width (#v[4,5,1,0,6] : Vector Nat 5)[i.val],dark width,Expect.edge i)
  let pairs := (List.finRange 3).map fun i =>
    (specimen b i false,specimen b i true,Expect.reset (Obstruction.signalRule i) (Obstruction.center b i))
  [(encode [⟨true,width⟩],encode [⟨false,1⟩,⟨true,width-1⟩],Expect.threshold),
   (encode [⟨false,width-1⟩,⟨true,1⟩],dark width,Expect.threshold)] ++ edges ++ pairs

/-- Fixed suffix zero. Each pair differs in precisely the designated bit
    of the twelve-bit detector at batch zero. -/
private def pulses : List (Word × Word × Expect) :=
  let first : Fin 12 → Nat × Nat := fun i =>
    match i.val with
    | 8 => (116,1)
    | 10 => (109,2)
    | 11 => (118,4)
    | _ => (7,0)
  let second : Vector (Nat × Nat) 12 := #v[(120,3),(109,3),(109,2),(109,1),
    (109,0),(116,4),(109,4),(118,5),(109,3),(115,4),(111,3),(120,4)]
  let word := fun (m,h) => encode [⟨false,127-m-h⟩,⟨true,m⟩,⟨false,h+1⟩]
  (List.finRange 12).map fun i => (word (first i),word second[i.val],.pulse i)

private def mask0 : Form → Nat
  | .reset m s => Dense.mask s.1 m 0
  | _ => 0

private def testBatch (name : String) (tests : List (Word × Word × Expect)) : IO Unit := do
  let mut builds := 0
  let mut setup := 0
  let mut reads := 0
  let mut questions := 0
  let mut cones := 0
  let mut cache : List Ready := []
  for (a,b,e) in tests do
    unless a.width == b.width do throw (IO.userError "Unequal test spans.")
    let f := a.form
    let g := b.form
    let start ← IO.monoNanosNow
    let found ← IO.mkRef (Dense.separate a.width f g)
    builds := builds+((← IO.monoNanosNow)-start)
    let result ← found.get
    unless result.isNone == Dense.equivalent a b &&
        result.isNone == (Dense.Token.ofWord a == Dense.Token.ofWord b) &&
        result.map tag == (Dense.separate b.width g f).map tag do
      throw (IO.userError s!"Equivalence mismatch in {repr e}.")
    match result with
    | none =>
      unless e matches .same do throw (IO.userError s!"Missing distinction {repr e}.")
    | some p =>
      unless matchesExpected a.width e p do
        throw (IO.userError s!"Incorrect question {repr (tag p)} for {repr e}.")
      if let .pulse i := e then
        unless (mask0 f ^^^ mask0 g) == 2^i.val do throw (IO.userError "Expected one changed bit.")
      let init ← IO.monoNanosNow
      let q ← match lookup p cache with
        | some q => pure q
        | none => do
          let ready ← IO.mkRef p.program
          let q ← ready.get
          cache := ⟨p.rule,p.age,q⟩ :: cache
          pure q
      let next ← IO.monoNanosNow
      let out ← IO.mkRef (p.checkWith q a,p.checkWith q b)
      let finish ← IO.monoNanosNow
      setup := setup+(next-init)
      reads := reads+(finish-next)
      let (l,r) ← out.get
      unless l != r do throw (IO.userError s!"Question did not separate {repr e}.")
      if p.age < 100 then
        unless l == cone p a && r == cone p b do throw (IO.userError "Physical cone mismatch.")
        cones := cones+2
      questions := questions+1
  IO.println s!"{name}, {tests.length} pairs, {questions} single questions, {cones} physical cones. Selection {builds/1000} us, {cache.length} cached programs and lookups {setup/1000} us, paired reads {reads/1000} us."
  (← IO.getStdout).flush

def main : IO Unit := do
  testBatch "Equivalent" [(encode [],dark 0,.same),(reset 7,reset 8,.same),(reset 120,reset 121,.same)]
  testBatch "Individual mask bits" pulses
  testBatch "Small" (casesToCheck 16 0)
  testBatch "335-bit widths" (casesToCheck (4*10^100+128) (5*10^99))
