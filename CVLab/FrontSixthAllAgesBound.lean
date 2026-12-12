import CVLab.FrontSixthAllAges
import CVLab.FrontSixthHorizonLower

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges

open FrontFifth.History (phaseOf)

/-- The side information is just the layout width. The number is chosen
    before both the rule and the query age, with no finite upper horizon. -/
def Serves (save : Input → Nat) : Prop :=
  ∀ rule v, 60 ≤ v →
    ∃ decode : Nat → Nat → (Int → Bool) → (Int → Bool) → Nat → Response,
      ∀ input past future offset, decode (FrontStream.span input) (save input) past future offset =
        read rule v input past future offset

def Bounded (save : Input → Nat) (limit k : Nat) : Prop :=
  ∀ input, FrontStream.span input ≤ limit → save input < k

theorem upper (limit : Nat) :
    ∃ save, Serves save ∧ Bounded save limit (29*limit+1) := by
  refine ⟨fun input => (encode input).code.val,?_,?_⟩
  · intro rule v late
    let q := BlockProgram.prepare (t := v) (Compiled.prepare rule (phaseOf v))
    refine ⟨fun width z past future offset =>
      q.catalog.decode late ((unpack width z).effect q late width (q.catalog.encode past)) future offset,?_⟩
    intro input past future offset
    exact decode_encode q late input past future offset
  · intro input small
    have size : (encode input).code.val < 29*FrontStream.span input+1 := (encode input).code.isLt
    exact Nat.lt_of_lt_of_le size (by omega)

/-- A fixed span 8g+150 suffices for g disjoint four-phase batches.
    The information bound survives arbitrary age-dependent read algorithms. -/
theorem fixed_lower (save : Input → Nat) (ok : Serves save)
    (bound : ∀ input, FrontStream.span input = 8*g+150 → save input < k) :
    29*g ≤ k := by
  let p := BlockProgram.prepare (t := 62) (Compiled.prepare true (phaseOf 62))
  let before := Directory.prepare p (by decide)
  let u := 4*g+67
  have support : Supports before u save := by
    intro rule v lo _
    obtain ⟨decode,valid⟩ := ok rule v (by omega)
    exact ⟨fun _ => decode,valid⟩
  let index : Fin (29*g) → Fin 29 := fun i => ⟨i.val%29,Nat.mod_lt _ (by decide)⟩
  let input := fun i : Fin (29*g) => Pulse.word 62 u (i.val/29) (index i)
  have room (i : Fin (29*g)) : 62+4*(i.val/29)+9 ≤ u := by unfold u; omega
  have len (i : Fin (29*g)) : FrontStream.span (input i) = 8*g+150 := by
    unfold input
    rw [Pulse.span (by decide : 60 ≤ 62) (room i)]
    unfold Pulse.width u
    omega
  let tag := fun i : Fin (29*g) => (⟨save (input i),bound _ (len i)⟩ : Fin k)
  have distinct (i j : Fin (29*g)) (eq : tag i = tag j) : i = j := by
    have collision : save (input i) = save (input j) := congrArg Fin.val eq
    obtain ⟨batch,symbol⟩ := Pulse.separate support (by decide) (room i) (room j)
      (index i) (index j) collision
    have rem := congrArg Fin.val symbol
    change i.val%29 = j.val%29 at rem
    apply Fin.ext
    omega
  have unique : ((List.finRange _).map tag).Nodup :=
    List.pairwise_map.mpr ((finRange_distinct _).imp (fun away eq => away (distinct _ _ eq)))
  simpa only [List.length_map,List.length_finRange] using
    nodup_length_of_subset _ (List.finRange k) unique (fun i _ => mem_finRange i)

theorem lower (save : Input → Nat) (ok : Serves save) (bound : Bounded save limit k)
    (large : 150 ≤ limit) : 29*((limit-150)/8) ≤ k :=
  fixed_lower save ok (fun input size => bound input (by omega))

theorem within_four_bits (save : Input → Nat) (ok : Serves save)
    (bound : Bounded save limit (2^w)) (large : 316 ≤ limit) : 29*limit+1 ≤ 2^(w+4) := by
  have := lower save ok bound (by omega)
  rw [Nat.pow_add]
  omega

theorem no_fixed_field (save : Input → Nat) (ok : Serves save) (k : Nat) :
    ∃ input, k ≤ save input := by
  apply Classical.byContradiction
  intro never
  have low := fixed_lower (g := k+1) (k := k) save ok
    (fun input _ => Nat.lt_of_not_le (fun ge => never ⟨input,ge⟩))
  omega

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges
