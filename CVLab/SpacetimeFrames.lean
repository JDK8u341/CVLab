import CVLab.ConstraintFrames
import CVLab.Locality

namespace CVLab

abbrev SpacetimeSite := Nat × Point
abbrev Trace := SpacetimeSite → Bool

def layer (trace : Trace) (t : Nat) : Config := fun p => trace (t, p)

/-- A check at `(t, p)` reads the center and eight neighbors at `t` and the output at `t+1`. -/
def updateSupport (check : SpacetimeSite) : List SpacetimeSite :=
  (check.1 + 1, check.2) :: (check.1, check.2) ::
    moore.map fun d => (check.1, add check.2 d)

def SpacetimeSystem (rule : Rule) : ConstraintSystem SpacetimeSite SpacetimeSite Bool where
  support := updateSupport
  holds := fun (t, p) trace => trace (t + 1, p) = step rule (layer trace t) p
  depends := by
    intro check a b same
    rcases check with ⟨t, p⟩
    have next := same (t + 1, p) (by simp [updateSupport])
    have center := same (t, p) (by simp [updateSupport])
    have neighbors : moore.filter (fun d => a (t, add p d)) = moore.filter (fun d => b (t, add p d)) := by
      apply List.filter_congr
      intro d inside
      apply same
      apply List.mem_cons_of_mem
      apply List.mem_cons_of_mem
      exact List.mem_map.mpr ⟨d, inside, rfl⟩
    change (a (t + 1, p) = step rule (layer a t) p) ↔ (b (t + 1, p) = step rule (layer b t) p)
    rw [next]
    simp only [step, neighborCount, layer, center, neighbors]

theorem spacetime_valid_iff (rule : Rule) (trace : Trace) :
    (SpacetimeSystem rule).ValidOn (fun _ => True) trace ↔
      ∀ t, layer trace t = evolve rule t (layer trace 0) := by
  constructor
  · intro valid t
    induction t with
    | zero => rfl
    | succ t ih =>
      funext p
      have update := valid (t, p) trivial
      change trace (t + 1, p) = step rule (layer trace t) p at update
      simpa only [layer, evolve, ← ih] using update
  · intro evolves check _
    rcases check with ⟨t, p⟩
    have next := congrFun (evolves (t + 1)) p
    simpa only [layer, evolve, ← evolves t] using next

theorem closed_frame_evolves {Slot : Type} {rule : Rule}
    (frame : (SpacetimeSystem rule).Frame Slot) (allUpdates : ∀ check, frame.enabled check)
    (patches : ∀ i, frame.Filling i) (t : Nat) :
    layer (frame.close patches) t = evolve rule t (layer (frame.close patches) 0) :=
  (spacetime_valid_iff rule _).mp (fun check _ => frame.close_valid patches check (allUpdates check)) t

end CVLab
