import CVLab.FrontSixthAllAgesBound

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges

open FrontFifth.History (phaseOf)
open FrontFifth.History.ShortTail (Profile output)

variable {save : Input → Nat}

/-- With no upper age the terminal live length is visible without a cap. -/
theorem Serves.rank (ok : Serves save) {a b : Input}
    (width : FrontStream.span a = FrontStream.span b) (hit : save a = save b)
    {q : BlockProgram high t} {late : 60 ≤ t} (dir : Directory q late) :
    dir.encode a = dir.encode b := by
  obtain ⟨decode,reads⟩ := ok high t late
  apply (dir.encode_eq_iff _ _).mpr
  intro past future offset
  rw [← reads,← reads,width,hit]

theorem Serves.last (ok : Serves save) {a b : Input}
    (width : FrontStream.span a = FrontStream.span b) (hit : save a = save b) :
    finalLive a = finalLive b := by
  let t := 60 + FrontStream.span a
  have late : 60 ≤ t := by unfold t; omega
  let q := BlockProgram.prepare (t := t) (Compiled.prepare false (phaseOf t))
  let dir := Directory.prepare q late
  have eq := congrArg (fun i => q.liveLength late (dir.get i).run) (ok.rank width hit dir)
  dsimp only at eq
  rw [AgeTransfer.liveLength_final,AgeTransfer.liveLength_final] at eq
  have := finalLive_le a
  have := finalLive_le b
  unfold t at eq
  omega

namespace Family

/-- For each old pulse independently select any physically realizable
    terminal live length. This affects the suffix field of the key. -/
private def table : List (Fin 29 × Nat) :=
  (List.finRange 29).flatMap fun i =>
    (List.range ((Pulse.shape i).1.val+1)).map fun k => (i,k)

private theorem size : table.length = 115 := by decide +kernel
private theorem distinct : table.Nodup := by decide +kernel

def symbol (j : Fin 115) : Fin 29 × Nat := table[j.val]'(by rw [size]; exact j.isLt)

theorem symbol_inj {i j : Fin 115} (same : symbol i = symbol j) : i = j := by
  apply Fin.ext
  have away (x y : Fin 115) (lt : x.val < y.val) : symbol x ≠ symbol y :=
    List.pairwise_iff_getElem.mp distinct x.val y.val (by rw [size]; omega) (by rw [size]; omega) lt
  exact Nat.le_antisymm (Nat.le_of_not_lt (fun gt => away j i gt same.symm))
    (Nat.le_of_not_lt (fun lt => away i j lt same))

theorem symbol_bound (i : Fin 115) : (symbol i).2 < (Pulse.shape (symbol i).1).1.val+1 := by
  have mem : symbol i ∈ table := List.getElem_mem _
  obtain ⟨a,_,h⟩ := List.mem_flatMap.mp mem
  obtain ⟨k,bound,eq⟩ := List.mem_map.mp h
  rw [← eq]
  exact List.mem_range.mp bound

def shape (i : Fin 115) : Profile :=
  ⟨(Pulse.shape (symbol i).1).1,⟨(symbol i).2,symbol_bound i⟩⟩

def length (b : Nat) (i : Fin 115) := 108 + 8*b + Pulse.a (symbol i).1

def pulse (width b : Nat) (i : Fin 115) : Input :=
  (Form.reset (length b i) (shape i)).replay width

theorem valid (room : 8*b+128 ≤ width) (i : Fin 115) :
    (Form.reset (length b i) (shape i)).Valid width := by
  have := (shape i).1.isLt
  have := Pulse.a_le_twelve (symbol i).1
  unfold length Form.Valid
  omega

theorem span (room : 8*b+128 ≤ width) (i : Fin 115) :
    FrontStream.span (pulse width b i) = width := Form.replay_span _ (valid room i)

theorem effect (q : BlockProgram high t) (late : 60 ≤ t)
    (room : 8*b+128 ≤ width) (i : Fin 115) (code : CompactCode high t) :
    q.advance late code (pulse width b i) =
      .inr (q.catalog.index (output (shape i) (2*t-1-length b i))) :=
  Form.replay_effect q late _ (valid room i) code

theorem last (width b : Nat) (i : Fin 115) :
    finalLive (pulse width b i) = (symbol i).2 :=
  Form.replay_last (.reset (length b i) (shape i)) width

end Family
end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges
