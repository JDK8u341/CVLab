import CVLab.PatchFeedback

namespace CVLab

/-- An ordered range of positions in a shared immutable array. -/
structure SiteKeyView where
  source : Array Point
  offset : Nat
  width : Nat
  fits : offset + width ≤ source.size

namespace SiteKeyView

def ofArray (source : Array Point) : SiteKeyView := ⟨source,0,source.size,by simp⟩

def slice (view : SiteKeyView) (offset width : Nat) (fits : offset + width ≤ view.width) :
    SiteKeyView :=
  ⟨view.source,view.offset+offset,width,by
    have bound := view.fits
    omega⟩

theorem slice_slice (view : SiteKeyView) (offset width inner count : Nat)
    (outerFits : offset + width ≤ view.width) (innerFits : inner + count ≤ width) :
    (view.slice offset width outerFits).slice inner count innerFits =
      view.slice (offset+inner) count (by omega) := by
  simp only [slice, Nat.add_assoc]

def sites (view : SiteKeyView) : List Point := (view.source.toList.drop view.offset).take view.width

@[simp] theorem length_sites (view : SiteKeyView) : view.sites.length = view.width := by
  have bound := view.fits
  simp [sites, Nat.min_eq_left (show view.width ≤ view.source.size - view.offset by omega)]

theorem sites_slice (view : SiteKeyView) (offset width : Nat) (fits : offset + width ≤ view.width) :
    (view.slice offset width fits).sites = (view.sites.drop offset).take width := by
  have enough : width ≤ view.width - offset := by omega
  simp [sites, slice, List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left enough]

theorem getElem?_sites (view : SiteKeyView) {i : Nat} (inside : i < view.width) :
    view.sites[i]? = view.source[view.offset+i]? := by
  simp [sites, List.getElem?_take_of_lt inside, List.getElem?_drop]

private def encodeLoop (view : SiteKeyView) (config : Config) :
    (n : Nat) → n ≤ view.width → Nat → Nat
  | 0, _, key => key
  | n+1, inside, key =>
    have within : view.offset + n < view.source.size := by
      have bound := view.fits
      omega
    encodeLoop view config n (by omega) (pushSiteBit (config view.source[view.offset+n]) key)

private theorem encodeLoop_get (view : SiteKeyView) (config : Config)
    (n key : Nat) (inside : n ≤ view.width) :
    encodeLoop view config n inside key =
      (view.sites.take n).reverse.foldl (fun packed point => pushSiteBit (config point) packed) key := by
  induction n generalizing key with
  | zero => rfl
  | succ n ih =>
    have indexed : n < view.sites.length := by simpa using inside
    have within : view.offset + n < view.source.size := by
      have bound := view.fits
      omega
    have source_eq := getElem?_sites view (i := n) (by omega)
    rw [List.getElem?_eq_getElem indexed, Array.getElem?_eq_getElem within] at source_eq
    rw [encodeLoop, ih _ (by omega), List.take_succ_eq_append_getElem indexed, List.reverse_append]
    simp [← Option.some.inj source_eq]

private theorem encodeLoop_full (view : SiteKeyView) (config : Config) :
    encodeLoop view config view.width (Nat.le_refl _) 0 = (encodeSitesSequential view.sites config).val := by
  rw [encodeLoop_get _ _ _ _ (Nat.le_refl _), ← view.length_sites, List.take_length]
  rfl

def encode (view : SiteKeyView) (config : Config) : SiteBits view.sites :=
  ⟨encodeLoop view config view.width (Nat.le_refl _) 0, by
    rw [encodeLoop_full]
    exact (encodeSitesSequential view.sites config).isLt⟩

theorem encode_eq (view : SiteKeyView) (config : Config) : view.encode config = encodeSites view.sites config := by
  apply Fin.ext
  change encodeLoop view config view.width (Nat.le_refl _) 0 = _
  rw [encodeLoop_full, ← encodeSites_eq_sequential]

theorem encode_cast (view : SiteKeyView) (config : Config) {keys : List Point}
    (same : view.sites = keys) :
    (show SiteBits keys from same ▸ view.encode config) = encodeSites keys config := by
  subst keys
  exact view.encode_eq config

end SiteKeyView
end CVLab
