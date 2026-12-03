import CVLab.TravelingFrameAlgebra
import CVLab.HickersonFamilies

namespace CVLab

/-- Swapping the two lattice coordinates interchanges the two shift coordinates. -/
private theorem shift_swapped (cells : List Point) (d p : Point) :
    shift d.swap (finitePattern (cells.map Prod.swap)) p = shift d (finitePattern cells) p.swap := by
  apply Bool.eq_iff_iff.mpr
  simp only [shift,finitePattern,List.contains_iff_mem,List.mem_map]
  constructor
  · rintro ⟨q,mem,same⟩
    have back := congrArg Prod.swap same
    change q = sub p.swap d at back
    exact back ▸ mem
  · intro mem
    exact ⟨sub p.swap d,mem,rfl⟩

/-- A nonempty finite plane pattern distinguishes translations in both axes. -/
theorem finite_shift_rigid (cells : List Point) (nonempty : cells ≠ []) (a b : Point)
    (same : shift a (finitePattern cells) = shift b (finitePattern cells)) : a = b := by
  apply Prod.ext (finite_shift_same_x cells nonempty a b same)
  have ne : cells.map Prod.swap ≠ [] := by simpa using nonempty
  apply finite_shift_same_x (cells.map Prod.swap) ne a.swap b.swap
  funext p
  simp only [shift_swapped,same]

end CVLab


namespace CVLab.Hickerson

open TravelingFrameAlgebra

/-- Equality of the two rendered absolute planes is equality of the normalized
    signed phase and the normalized spatial offset, for every accepted word. -/
theorem frame_eq_iff (head : Label) (tail : List Label) (legal : Legal head tail) (origin : Point)
    (f g : Frame) :
    act life 3 (-1,0) f (alphabet.render origin (head :: tail)) =
      act life 3 (-1,0) g (alphabet.render origin (head :: tail)) ↔
    normal 3 (-1,0) f = normal 3 (-1,0) g := by
  obtain ⟨cells,occupied,picture,_⟩ := legal_word_spaceship head tail legal origin
  have rigid (a b : Point)
      (same : shift a (alphabet.render origin (head :: tail)) = shift b (alphabet.render origin (head :: tail))) :
      a=b := by
    rw [← picture] at same
    exact finite_shift_rigid cells occupied a b same
  exact act_eq_iff_normal_eq life (by decide) (every_legal_word_returns head tail legal origin)
    rigid (fun _ hp hs => legal_word_least_period head tail legal origin hp hs) f g

/-- A signed clock change of three steps is canceled by exactly one step
    to the right. The integer multiplier also covers negative clocks. -/
theorem frame_eq_iff_cycles (head : Label) (tail : List Label) (legal : Legal head tail) (origin : Point)
    (f g : Frame) :
    act life 3 (-1,0) f (alphabet.render origin (head :: tail)) =
      act life 3 (-1,0) g (alphabet.render origin (head :: tail)) ↔
      ∃ k : Int, f.clock = g.clock+3*k ∧ f.offset.1 = g.offset.1+k ∧ f.offset.2 = g.offset.2 := by
  rw [frame_eq_iff head tail legal origin]
  constructor
  · intro same
    have x := congrArg (fun u : Frame => u.offset.1) same
    have y := congrArg (fun u : Frame => u.offset.2) same
    have t := congrArg Frame.clock same
    simp [normal,add,TravelingReturnClock.displacement] at x y t
    exact ⟨f.clock/3-g.clock/3,by omega,by omega,by omega⟩
  · rintro ⟨k,time,x,y⟩
    have off : (normal 3 (-1,0) f).offset = (normal 3 (-1,0) g).offset := by
      apply Prod.ext <;> simp [normal,add,TravelingReturnClock.displacement] <;> omega
    have clock : (normal 3 (-1,0) f).clock = (normal 3 (-1,0) g).clock := by
      simp [normal]; omega
    cases hf : normal 3 (-1,0) f with
    | mk d a =>
      cases hg : normal 3 (-1,0) g with
      | mk e b =>
        rw [hf,hg] at off clock
        exact (congrArg (fun point => Frame.mk point a) off).trans (congrArg (Frame.mk e) clock)

/-- The stabilizer of an accepted ship at a fixed origin consists precisely
    of the space-time displacements ((k,0),3k). -/
theorem frame_stabilizer (head : Label) (tail : List Label) (legal : Legal head tail) (origin : Point)
    (f : Frame) :
    act life 3 (-1,0) f (alphabet.render origin (head :: tail)) = alphabet.render origin (head :: tail) ↔
      ∃ k : Int, f = ⟨(k,0),3*k⟩ := by
  let zero : Frame := ⟨(0,0),0⟩
  have identity : act life 3 (-1,0) zero (alphabet.render origin (head :: tail)) =
      alphabet.render origin (head :: tail) := by
    funext p
    simp [act,zero,TravelingReturnClock.run_zero,shift,sub]
  have equal := frame_eq_iff_cycles head tail legal origin f zero
  rw [identity] at equal
  rw [equal]
  constructor
  · rintro ⟨k,time,x,y⟩
    dsimp [zero] at time x y
    cases f with
    | mk d t =>
      obtain ⟨a,b⟩ := d
      dsimp only at time x y
      refine ⟨k,?_⟩
      simp [show t = 3*k by omega,show a = k by omega,show b = 0 by omega]
  · rintro ⟨k,rfl⟩
    exact ⟨k,by simp [zero],by simp [zero],rfl⟩

end CVLab.Hickerson
