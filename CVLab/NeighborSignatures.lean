import CVLab.SpacetimeFrames

namespace CVLab

def selectSites (mask : Site → Bool) (left right : Site → Value) (site : Site) : Value :=
  if mask site then left site else right site

def maskedNeighborCount (mask : Point → Bool) (x : Config) (p : Point) : Nat :=
  (moore.filter fun d => mask (add p d) && x (add p d)).length

private theorem separated_counts (items : List Site) (mask a b : Site → Bool) :
    (items.filter (selectSites mask a b)).length =
      (items.filter fun i => mask i && a i).length + (items.filter fun i => !mask i && b i).length := by
  induction items with
  | nil => rfl
  | cons head tail ih =>
    cases side : mask head <;> cases valueA : a head <;> cases valueB : b head <;>
      simp [List.filter_cons, selectSites, side, valueA, valueB, ih] <;> omega

theorem neighborCount_select (mask : Point → Bool) (a b : Config) (p : Point) :
    neighborCount (selectSites mask a b) p =
      maskedNeighborCount mask a p + maskedNeighborCount (fun q => !mask q) b p :=
  separated_counts moore (fun d => mask (add p d)) (fun d => a (add p d)) (fun d => b (add p d))

theorem spacetime_select_check (rule : Rule) (mask : SpacetimeSite → Bool) (a b : Trace) (t : Nat) (p : Point) :
    (SpacetimeSystem rule).holds (t, p) (selectSites mask a b) ↔
      selectSites mask a b (t + 1, p) = rule (selectSites mask a b (t, p))
        (maskedNeighborCount (fun q => mask (t, q)) (layer a t) p +
          maskedNeighborCount (fun q => !mask (t, q)) (layer b t) p) := by
  change (selectSites mask a b (t + 1, p) = step rule (layer (selectSites mask a b) t) p) ↔ _
  have spliceLayer : layer (selectSites mask a b) t = selectSites (fun q => mask (t, q)) (layer a t) (layer b t) := rfl
  rw [spliceLayer]
  simp only [step, neighborCount_select]
  rfl

end CVLab
