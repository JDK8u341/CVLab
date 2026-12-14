import CVLab.FrontSeventhSamples

namespace CVLab.FrontSeventh

open PeriodicColumns.SeventhTerminal (pulse)

/-- A lit extreme cell recovers a *real*, finite initial run. In particular an
    infinitely long past is not a hidden extra witness. -/
theorem edge_iff (high : Bool) (t : Nat) (late : 77 ≤ t) (row : Int → Bool)
    (dead : row (-8) = false) :
    read high t row (0-t) = true ↔
    ∃ w : Nat, pulse high w t = true ∧ row (-9-(w : Int)) = false ∧
      ∀ z : Int, -8-(w : Int) ≤ z → z < -8 → row z = true := by
  constructor
  · intro hit
    let x : Int := 0-t
    let cut := FrontStream.clipped row t x
    have same (z : Int) (lo : x-(t : Int) ≤ z) (hi : z ≤ x+t) : cut z = row z :=
      if_pos ⟨lo,hi⟩
    have lit := (read_agrees high t cut row x same).trans hit
    cases FrontStream.locate row t x 0 (by omega) (fun _ _ _ => False.elim (by omega)) with
    | dead empty =>
      have h := central_of_live high t late cut x lit x (by omega) (by omega)
      exact False.elim (Bool.false_ne_true (empty.symm.trans h))
    | live run inside =>
      have xeq : x = 0-t := rfl
      have right : run.hi = -9 := by
        by_cases before : run.hi < -9
        · have h := central_of_live high t late cut x lit (run.hi+1) (by omega) (by omega)
          exact False.elim (Bool.false_ne_true (run.after.symm.trans h))
        by_cases after : -8 ≤ run.hi
        · have h := run.live (-8) (by omega) after
          change cut (-8) = true at h
          rw [same _ (by omega) (by omega),dead] at h
          contradiction
        omega
      let w := (run.hi-run.lo+1).toNat
      have hw : run.lo+(w : Int) = -8 := by dsimp [w]; omega
      have val := edge_signal high t late cut run.lo w
        (fun z lo hi => run.live z lo (by omega)) run.before
        (by rw [show run.lo+w = run.hi+1 by omega]; exact run.after)
      rw [show run.lo+(w : Int)+8-t = x by omega,lit] at val
      have size : w+9 ≤ 2*t := by
        have := of_decide_eq_true val.symm
        split at this <;> omega
      refine ⟨w,val.symm,?_,?_⟩
      · rw [show -9-(w : Int) = run.lo-1 by omega,← same _ (by omega) (by omega)]
        exact run.before
      · intro z lo hi
        rw [← same _ (by omega) (by omega)]
        exact run.live z (by omega) (by omega)
  · rintro ⟨w,p,before,live⟩
    have h := edge_signal high t late row (-8-(w : Int)) w
      (fun z lo hi => live z lo (by omega))
      (by rw [show -8-(w : Int)-1 = -9-(w : Int) by omega]; exact before)
      (by rw [show -8-(w : Int)+w = -8 by omega]; exact dead)
    rw [show -8-(w : Int)+w+8-t = 0-t by omega,p] at h
    exact h

/-- Fixing the rule and age, the pulse identifies its width. -/
theorem pulse_unique (high : Bool) (t w v : Nat) (a : pulse high w t = true)
    (b : pulse high v t = true) : w = v := by
  unfold pulse at a b
  have ha := of_decide_eq_true a
  have hb := of_decide_eq_true b
  cases high <;> simp only [Bool.false_eq_true,if_false,if_true] at ha hb <;> omega

namespace Fiber

open Tail (Input seed pad)
open FrontStream (span)

/-- One physical seventh-line query. The rule, contexts, offset and age can
    all change, even along a single adaptive path. -/
structure Probe where
  high : Bool
  past : Int → Bool
  future : Int → Bool
  t : Nat
  off : Nat
  late : 77 ≤ t

def Probe.ask (p : Probe) (u : Input) : Bool :=
  read p.high p.t (seed p.past p.future u) ((p.off : Int)-p.t)

def control (L : Nat) := sample L (closed L+1)

private theorem sample_inside (past future : Int → Bool) (L j : Nat)
    (z : Int) (left : -(L : Int) ≤ z) (right : z ≤ -9) :
    seed past future (sample L j) z = true ↔ -(width L j : Int)-8 ≤ z := by
  have w := width_le L j
  simp only [sample,seed,Tail.advance,FrontPair.join,List.foldl_cons,List.foldl_nil]
  repeat' split
  all_goals try simp
  all_goals omega

/-- A difference from the all-dead input forces a unique pulse. The past may
    extend the sample's run, but truncating that pulse to the input recovers
    precisely the original sample width. -/
private theorem different (p : Probe) (L j : Nat) (wide : 9 ≤ L)
    (diff : p.ask (sample L j) ≠ p.ask (control L)) :
    ∃ w, pulse p.high w p.t = true ∧ width L j = min (L-8) w := by
  obtain ⟨u,hu⟩ := sample_suffix L j
  obtain ⟨v,hv⟩ := sample_suffix L (closed L+1)
  have off : p.off = 0 := by
    by_cases h : p.off = 0
    · exact h
    · apply False.elim
      apply diff
      rw [control,hu,hv]
      exact Tail.shifted p.high p.t p.off p.late (by omega) p.past p.future u v
  unfold Probe.ask at diff
  rw [off,Int.natCast_zero] at diff
  have dark : seed p.past p.future (control L) (-9) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have b := (sample_inside p.past p.future L (closed L+1) (-9) (by omega) (by omega)).mp h
    rw [width,if_neg (by omega)] at b
    omega
  have late := p.late
  rw [dark_if_hole p.high p.t late _ _ (-9) (by omega) (by omega) dark] at diff
  have dead : seed p.past p.future (sample L j) (-8) = false := by
    rw [hu]
    change seed p.past p.future (pad u) (-8) = false
    rw [Tail.seed_pad,if_neg (by decide),if_pos (by decide)]
  obtain ⟨w,hit,stop,live⟩ := (edge_iff p.high p.t late _ dead).mp (Bool.ne_false_iff.mp diff)
  refine ⟨w,hit,?_⟩
  have size := width_le L j
  by_cases small : w < width L j
  · have h := (sample_inside p.past p.future L j (-9-w) (by omega) (by omega)).mpr (by omega)
    rw [stop] at h
    contradiction
  by_cases short : width L j < min (L-8) w
  · have h := live (-9-width L j) (by omega) (by omega)
    have bad := (sample_inside p.past p.future L j _ (by omega) (by omega)).mp h
    omega
  omega

/-- Even a query chosen with all contexts at its disposal can rule out
    only one non-control sample along the control path. -/
theorem one_probe (p : Probe) (L : Nat) (wide : 9 ≤ L) (i j : Fin (closed L+1))
    (a : p.ask (sample L i.val) ≠ p.ask (control L))
    (b : p.ask (sample L j.val) ≠ p.ask (control L)) : i = j := by
  obtain ⟨w,hw,aw⟩ := different p L i.val wide a
  obtain ⟨v,hv,bv⟩ := different p L j.val wide b
  have eq := pulse_unique p.high p.t w v hw hv
  have ii : i.val ≤ closed L := by omega
  have jj : j.val ≤ closed L := by omega
  rw [width,if_pos ii] at aw
  rw [width,if_pos jj] at bv
  apply Fin.ext
  unfold closed at ii jj
  omega

/-- A finite suite, with no adaptivity at all. -/
def suite (high : Bool) (L : Nat) : List Probe :=
  (List.range (closed L+1)).map fun i =>
    ⟨high,prior L,fun _ => false,age i,0,by unfold age; omega⟩

theorem fixed (high : Bool) (L : Nat) (wide : 9 ≤ L) :
    (suite high L).length = (L-144)/8+1 ∧
    ∀ u v, span (pad u) = L → span (pad v) = L →
      ((∀ p ∈ suite high L, p.ask (pad u) = p.ask (pad v)) ↔
        Tail.save L (pad u) = Tail.save L (pad v)) := by
  refine ⟨by simp [suite,closed],?_⟩
  intro u v lu lv
  rw [← trace_iff high L wide u v lu lv]
  simp only [suite,List.mem_map,List.mem_range,Probe.ask]
  constructor
  · intro all i fit
    have h := all _ ⟨i,by omega,rfl⟩
    simpa only [Int.natCast_zero,Int.zero_sub,read_planar,observe,row] using h
  · rintro all _ ⟨i,fit,rfl⟩
    simpa only [Int.natCast_zero,Int.zero_sub,read_planar,observe,row] using all i (by omega)

/-- A decision tree may expose arbitrary result data, not just a number. -/
inductive Plan (α : Type) where
  | done (result : α)
  | ask (p : Probe) (next : Bool → Plan α)

def Plan.play {α : Type} (u : Input) : Plan α → α × List Probe
  | .done a => (a, [])
  | .ask p next =>
    let out := (next (p.ask u)).play u
    (out.1,p :: out.2)

theorem Plan.replay {α : Type} (tree : Plan α) (u v : Input)
    (same : ∀ p ∈ (tree.play u).2, p.ask u = p.ask v) :
    tree.play u = tree.play v := by
  induction tree with
  | done => rfl
  | ask p next ih =>
    have eq := same p List.mem_cons_self
    have rest := ih (p.ask u) fun q h => same q (List.mem_cons_of_mem _ h)
    simp only [play,← eq,rest]

/-- Lower bound on the *actual* path of the all-dead input. A result that
    determines the allowed observations must determine the label, by
    `trace_iff`. Each non-control sample needs its own separating query. -/
theorem adaptive_lower {α : Type} (L : Nat) (wide : 9 ≤ L) (tree : Plan α)
    (classifies : ∀ u v, span (pad u) = L → span (pad v) = L →
      (tree.play (pad u)).1 = (tree.play (pad v)).1 →
      Tail.save L (pad u) = Tail.save L (pad v)) :
    (L-144)/8+1 ≤ (tree.play (control L)).2.length := by
  let qs := (tree.play (control L)).2
  have seen (j : Fin (closed L+1)) :
      ∃ i : Fin qs.length, (qs.get i).ask (sample L j.val) ≠ (qs.get i).ask (control L) := by
    apply Classical.byContradiction
    intro absent
    have replay : tree.play (control L) = tree.play (sample L j.val) := by
      apply Plan.replay
      intro p mem
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp (show p ∈ qs from mem)
      exact (Classical.byContradiction fun h => absent ⟨i,h⟩ : (qs.get i).ask (sample L j.val) =
        (qs.get i).ask (control L)).symm
    have eq : Tail.save L (control L) = Tail.save L (sample L j.val) := by
      have a := span_sample L (closed L+1) wide
      have b := span_sample L j.val wide
      obtain ⟨u,hu⟩ := sample_suffix L (closed L+1)
      obtain ⟨v,hv⟩ := sample_suffix L j.val
      unfold control at replay ⊢
      rw [hu] at a
      rw [hv] at b
      rw [hu,hv] at replay ⊢
      exact classifies u v a b (congrArg Prod.fst replay)
    have bad := trace_samples false L wide (Tail.sufficient false L)
      ⟨closed L+1,by omega⟩ ⟨j.val,by omega⟩ eq
    have impossible : closed L+1 = j.val := congrArg Fin.val bad
    omega
  change closed L+1 ≤ qs.length
  apply finCode_card_le (fun j => Classical.choose (seen j))
  intro i j same
  have a := Classical.choose_spec (seen i)
  have b := Classical.choose_spec (seen j)
  change Classical.choose (seen i) = Classical.choose (seen j) at same
  rw [same] at a
  exact one_probe _ L wide i j a b

end Fiber
end CVLab.FrontSeventh
