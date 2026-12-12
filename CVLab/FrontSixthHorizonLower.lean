import CVLab.FrontSixthHorizonKeys
import CVLab.FrontSixthHorizonBits

namespace CVLab.FrontSixth.History.ActionRank.Horizon.Pulse

open FrontFifth.History (phaseOf baseAge)
open FrontFifth.History.ShortTail (output)

/-- Moving an input run's left endpoint by eight shifts its four-phase
    pulse by four generations. Every word is padded to the same width. -/
def form (t batch : Nat) (i : Fin 29) : Form :=
  .reset (2*t+8*batch+a i) (shape i)

def width (u : Nat) := 2*u+16

def word (t u batch : Nat) (i : Fin 29) : Input :=
  (form t batch i).replay (width u)

theorem valid (early : 60 ≤ t) (room : t+4*batch+9 ≤ u) (i : Fin 29) :
    (form t batch i).Valid (width u) := by
  have := a_le i
  have := (shape i).1.isLt
  simp only [form,Form.Valid,width]
  omega

theorem span (early : 60 ≤ t) (room : t+4*batch+9 ≤ u) (i : Fin 29) :
    FrontStream.span (word t u batch i) = width u :=
  Form.replay_span _ (valid early room i)

variable {p : BlockProgram true t} {early : 60 ≤ t}

private theorem run {q : BlockProgram rule v} {late : 60 ≤ v}
    (after : Directory q late) (start : 60 ≤ t) (room : t+4*batch+9 ≤ u) (i : Fin 29)
    (code : CompactCode rule v) :
    (after.get (after.encode (word t u batch i))).run code =
      .inr (q.catalog.index (output (shape i) (2*v-1-(2*t+8*batch+a i)))) := by
  rw [word,Form.replay_rank after _ (valid start room i),Form.rank_effect]
  rfl

/-- All batches are in one old action class even when their trailing
    dead runs have different lengths. -/
theorem same (before : Directory p early) (phase : phaseOf t = 2)
    (left : t+4*b+9 ≤ u) (right : t+4*c+9 ≤ u) (i j : Fin 29) :
    before.encode (word t u b i) = before.encode (word t u c j) := by
  apply before.extensional
  intro code
  rw [run before early left,run before early right,
    show 2*t-1-(2*t+8*b+a i) = 0 by omega,
    show 2*t-1-(2*t+8*c+a j) = 0 by omega]
  apply congrArg Sum.inr
  apply p.catalog.entry_injective
  rw [p.catalog.entry_index,p.catalog.entry_index,phase]
  exact (common i).trans (common j).symm

private theorem window_phase (early : 60 ≤ t) (phase : phaseOf t = 2)
    (b : Nat) (r : Fin 4) : phaseOf (t+4*b+6+r.val) = r := by
  have h := congrArg Fin.val phase
  change (t-28)%4 = 2 at h
  apply Fin.ext
  change (t+4*b+6+r.val-28)%4 = r.val
  omega

/-- Compare at four adjacent ages belonging to the later batch.
    An arbitrary decoder must retain all signatures at this window. -/
private theorem compare {before : Directory p early} {save : Input → α}
    (ok : Supports before u save) (phase : phaseOf t = 2)
    (room : t+4*b+9 ≤ u) (le : c ≤ b) (i j : Fin 29)
    (hit : save (word t u b i) = save (word t u c j)) (rule : Bool) (r : Fin 4) :
    sig rule r (11+2*r.val-a i) i = sig rule r (11+2*r.val+8*(b-c)-a j) j := by
  let v := t+4*b+6+r.val
  have lo : t ≤ v := by unfold v; omega
  have hi : v ≤ u := by unfold v; omega
  have late : 60 ≤ v := by omega
  have first : t+4*c+9 ≤ u := by omega
  let q := BlockProgram.prepare (t := v) (Compiled.prepare rule (phaseOf v))
  let after := Directory.prepare q late
  have eq := ok.equal after lo hi (same before phase room first i j)
    ((span early room i).trans (span early first j).symm) hit
  let code : CompactCode rule v := .inl ⟨0,by omega⟩
  have result := congrArg (fun k => (after.get k).run code) eq
  dsimp only at result
  rw [run after early room,run after early first] at result
  have entries := congrArg q.catalog.entry (Sum.inr.inj result)
  rw [q.catalog.entry_index,q.catalog.entry_index,
    show phaseOf v = r from window_phase early phase b r,
    show 2*v-1-(2*t+8*b+a i) = 11+2*r.val-a i by unfold v; omega,
    show 2*v-1-(2*t+8*c+a j) = 11+2*r.val+8*(b-c)-a j by unfold v; omega] at entries
  exact entries

private theorem ordered {before : Directory p early} {save : Input → α}
    (ok : Supports before u save) (phase : phaseOf t = 2)
    (room : t+4*b+9 ≤ u) (le : c ≤ b) (i j : Fin 29)
    (hit : save (word t u b i) = save (word t u c j)) : b = c ∧ i = j := by
  have eq := compare ok phase room le i j hit
  by_cases sameBatch : b = c
  · refine ⟨sameBatch,distinct i j ?_⟩
    simpa only [sameBatch,Nat.sub_self,Nat.mul_zero,Nat.add_zero] using eq
  · exfalso
    apply nonblank i
    intro rule r
    exact (eq rule r).trans (older j r rule (b-c) (by omega))

theorem separate {before : Directory p early} {save : Input → α}
    (ok : Supports before u save) (phase : phaseOf t = 2)
    (left : t+4*b+9 ≤ u) (right : t+4*c+9 ≤ u) (i j : Fin 29)
    (hit : save (word t u b i) = save (word t u c j)) : b = c ∧ i = j := by
  rcases Nat.le_total c b with le | le
  · exact ordered ok phase left le i j hit
  · obtain ⟨h,g⟩ := ordered ok phase right le j i hit.symm
    exact ⟨h.symm,g.symm⟩

/-- A common field cannot merge any two of the 29 labels per batch,
    even when every query uses an independently optimized reader. -/
theorem lower (before : Directory p early) (phase : phaseOf t = 2)
    (room : t+4*groups+5 ≤ u) (possible : Suffices before u k) : 29*groups ≤ k := by
  obtain ⟨save,ok⟩ := possible
  let index : Fin (29*groups) → Fin 29 := fun i => ⟨i.val%29,Nat.mod_lt _ (by decide)⟩
  let tag := fun i : Fin (29*groups) => save (word t u (i.val/29) (index i))
  have injective (i j : Fin (29*groups)) (eq : tag i = tag j) : i = j := by
    have left : t+4*(i.val/29)+9 ≤ u := by omega
    have right : t+4*(j.val/29)+9 ≤ u := by omega
    obtain ⟨batch,symbol⟩ := separate ok phase left right (index i) (index j) eq
    have rem := congrArg Fin.val symbol
    change i.val%29 = j.val%29 at rem
    apply Fin.ext
    omega
  have unique : ((List.finRange _).map tag).Nodup :=
    List.pairwise_map.mpr ((finRange_distinct _).imp (fun away eq => away (injective _ _ eq)))
  simpa only [List.length_map,List.length_finRange] using
    nodup_length_of_subset _ (List.finRange k) unique (fun i _ => mem_finRange i)

end CVLab.FrontSixth.History.ActionRank.Horizon.Pulse
