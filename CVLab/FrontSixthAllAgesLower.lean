import CVLab.FrontSixthAllAgesFamily
import CVLab.FrontSixthProfileSignal

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges

open FrontFifth.History (phaseOf)
open FrontFifth.History.ShortTail (output)

variable {save : Input → Nat}

namespace Family

private theorem transfer (rule : Bool) (r : Fin 4) (i j : Fin 115) (x y : Nat)
    (keys : key rule (FrontFifth.History.baseAge r) (output (shape i) x) =
        key rule (FrontFifth.History.baseAge r) (output (shape j) y)) :
    Pulse.sig rule r x (symbol i).1 = Pulse.sig rule r y (symbol j).1 := by
  refine Prod.ext ?_ ?_
  · change (0 : Fin 7) = 0
    rfl
  · exact (profile_signal rule r x (Pulse.shape (symbol i).1) (shape i) rfl).trans
      ((congrArg Prod.snd keys).trans
        (profile_signal rule r y (shape j) (Pulse.shape (symbol j).1) rfl))

private theorem at_age (ok : Serves save) (room : 8*b+128 ≤ width) (prior : 8*c+128 ≤ width)
    (i j : Fin 115) (hit : save (pulse width b i) = save (pulse width c j))
    (q : BlockProgram rule v) (late : 60 ≤ v) :
    Pulse.sig rule (phaseOf v) (2*v-1-length b i) (symbol i).1 =
      Pulse.sig rule (phaseOf v) (2*v-1-length c j) (symbol j).1 := by
  have eq := ok.rank ((span room i).trans (span prior j).symm) hit (Directory.prepare q late)
  let code : CompactCode rule v := .inl ⟨0,by omega⟩
  let dir := Directory.prepare q late
  have actions := congrArg (fun k => (dir.get k).run code) eq
  dsimp only at actions
  rw [dir.encode_exact,dir.encode_exact,effect q late room,effect q late prior] at actions
  have keys := congrArg q.catalog.entry (Sum.inr.inj actions)
  rw [q.catalog.entry_index,q.catalog.entry_index] at keys
  exact transfer rule (phaseOf v) i j _ _ keys

/-- Removing the independently observed terminal count leaves exactly
    the original pulse. The first four test ages are 60 through 63. -/
private theorem compare (ok : Serves save) (room : 8*b+128 ≤ width) (le : c ≤ b)
    (i j : Fin 115) (hit : save (pulse width b i) = save (pulse width c j))
    (rule : Bool) (r : Fin 4) :
    Pulse.sig rule r (11+2*r.val-Pulse.a (symbol i).1) (symbol i).1 =
      Pulse.sig rule r (11+2*r.val+8*(b-c)-Pulse.a (symbol j).1) (symbol j).1 := by
  let v := 60+4*b+r.val
  have late : 60 ≤ v := by unfold v; omega
  have phase : phaseOf v = r := by
    apply Fin.ext
    change (60+4*b+r.val-28)%4 = r.val
    omega
  let q := BlockProgram.prepare (t := v) (Compiled.prepare rule (phaseOf v))
  have eq := at_age ok room (by omega) i j hit q late
  rw [phase,
    show 2*v-1-length b i = 11+2*r.val-Pulse.a (symbol i).1 by unfold v length; omega,
    show 2*v-1-length c j = 11+2*r.val+8*(b-c)-Pulse.a (symbol j).1 by unfold v length; omega] at eq
  exact eq

private theorem ordered (ok : Serves save) (room : 8*b+128 ≤ width) (le : c ≤ b)
    (i j : Fin 115) (hit : save (pulse width b i) = save (pulse width c j)) :
    b = c ∧ i = j := by
  have eq := compare ok room le i j hit
  by_cases same : b = c
  · subst c
    have suffix := ok.last ((span room i).trans (span room j).symm) hit
    rw [last,last] at suffix
    refine ⟨rfl,symbol_inj (Prod.ext (Pulse.distinct _ _ ?_) suffix)⟩
    simpa only [Nat.sub_self,Nat.mul_zero,Nat.add_zero] using eq
  · exfalso
    apply Pulse.nonblank (symbol i).1
    intro rule r
    exact (eq rule r).trans (Pulse.older _ _ _ (b-c) (by omega))

theorem separate (ok : Serves save) (left : 8*b+128 ≤ width) (right : 8*c+128 ≤ width)
    (i j : Fin 115) (hit : save (pulse width b i) = save (pulse width c j)) :
    b = c ∧ i = j := by
  rcases Nat.le_total c b with h | h
  · exact ordered ok left h i j hit
  · have back := ordered ok right h j i hit.symm
    exact ⟨back.1.symm,back.2.symm⟩

def index (n : Nat) : Fin 115 := ⟨n%115,Nat.mod_lt _ (by decide)⟩

/-- Add all possible terminal runs with length at least seven. -/
def input (width groups n : Nat) : Input :=
  if n < 115*groups then pulse width (n/115) (index n)
  else (Form.run (n-115*groups+7)).replay width

theorem input_span (room : 8*groups+120 ≤ width) (n : Fin (115*groups+(width-6))) :
    FrontStream.span (input width groups n.val) = width := by
  unfold input
  split
  · exact span (by omega) _
  · exact Form.replay_span _ (by unfold Form.Valid; omega)

private theorem short (n : Nat) (small : n < 115*groups) :
    finalLive (input width groups n) < 7 := by
  have bound := symbol_bound (index n)
  have := (Pulse.shape (symbol (index n)).1).1.isLt
  rw [input,if_pos small,last]
  omega

private theorem long (n : Nat) (big : ¬ n < 115*groups) :
    finalLive (input width groups n) = n-115*groups+7 := by
  rw [input,if_neg big,Form.replay_last]
  rfl

theorem injective (ok : Serves save) (room : 8*groups+120 ≤ width)
    (m n : Fin (115*groups+(width-6)))
    (hit : save (input width groups m.val) = save (input width groups n.val)) : m = n := by
  have suffix := ok.last ((input_span room m).trans (input_span room n).symm) hit
  apply Fin.ext
  by_cases left : m.val < 115*groups
  · by_cases right : n.val < 115*groups
    · rw [input,if_pos left,input,if_pos right] at hit
      obtain ⟨same,equal⟩ := separate ok (by omega) (by omega) _ _ hit
      have rem := congrArg Fin.val equal
      change m.val%115 = n.val%115 at rem
      omega
    · have := short (width := width) m.val left
      rw [long _ right] at suffix
      omega
  · rw [long _ left] at suffix
    by_cases right : n.val < 115*groups
    · have := short (width := width) n.val right
      omega
    · rw [long _ right] at suffix
      omega

end Family

/-- The bound holds separately at each exact width, even with the width
    supplied to every reader and with no restriction on its algorithm. -/
theorem width_lower (ok : Serves save) (room : 8*groups+120 ≤ width)
    (bounded : ∀ x, FrontStream.span x = width → save x < k) :
    115*groups+(width-6) ≤ k := by
  let label := fun n : Fin (115*groups+(width-6)) =>
    (⟨save (Family.input width groups n.val),bounded _ (Family.input_span room n)⟩ : Fin k)
  have unique : ((List.finRange _).map label).Nodup :=
    List.pairwise_map.mpr ((finRange_distinct _).imp
      (fun away hit => away (Family.injective ok room _ _ (congrArg Fin.val hit))))
  simpa only [List.length_map,List.length_finRange] using
    nodup_length_of_subset _ (List.finRange k) unique (fun i _ => mem_finRange i)

theorem exact_width_lower (ok : Serves save) (large : 120 ≤ width)
    (bounded : ∀ x, FrontStream.span x = width → save x < k) :
    115*((width-120)/8)+(width-6) ≤ k := width_lower ok (by omega) bounded

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges
