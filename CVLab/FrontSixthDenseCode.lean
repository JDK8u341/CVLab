import CVLab.FrontSixthTrackRealize
import CVLab.FrontSixthBins

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Dense

/-- Locate the normalized slot in a fixed list of tracks. No interval of
    positions is materialized. -/
def rank (w : Word) : Fin (count w.width) :=
  let x := slot w.width w.form
  have ok := slot_valid w.form w.valid
  ⟨Bins.rank (size w.width) tracks x.1 x.2,
    Bins.rank_lt _ _ tracks_distinct ok.1 ok.2⟩

/-- Reconstruct a checked representative from the track and its offset. -/
def get (width : Nat) (i : Fin (count width)) : Word :=
  let x := Bins.get (size width) tracks i.val
  let f := realize width x
  have ok : f.Valid width :=
    (realize_valid x (Bins.get_valid (size width) tracks tracks_distinct i.isLt)).1
  ⟨width,⟨number f,number_bound f ok⟩,by
    change (unpack width (number f)).Valid width
    rw [unpack_number f ok]
    exact ok⟩

theorem get_width (width : Nat) (i : Fin (count width)) : (get width i).width = width := rfl

theorem slot_get (width : Nat) (i : Fin (count width)) :
    slot width (get width i).form = Bins.get (size width) tracks i.val := by
  let x := Bins.get (size width) tracks i.val
  have ok := realize_valid x (Bins.get_valid (size width) tracks tracks_distinct i.isLt)
  change slot width (unpack width (number (realize width x))) = x
  rw [unpack_number _ ok.1,ok.2]

theorem rank_get (width : Nat) (i : Fin (count width)) :
    (rank (get width i)).val = i.val := by
  simp only [rank,get_width,slot_get]
  exact Bins.rank_get (size width) tracks tracks_distinct i.isLt

private theorem lookup_rank (w : Word) :
    Bins.get (size w.width) tracks (rank w).val = slot w.width w.form := by
  have ok := slot_valid w.form w.valid
  exact Bins.get_rank (size w.width) tracks tracks_distinct ok.1 ok.2

theorem slot_get_rank (w : Word) :
    slot w.width (get w.width (rank w)).form = slot w.width w.form := by
  rw [slot_get,lookup_rank]

theorem rank_slot {a b : Word} (len : a.width = b.width) :
    (rank a).val = (rank b).val ↔ slot a.width a.form = slot a.width b.form := by
  constructor
  · intro same
    calc
      _ = Bins.get (size a.width) tracks (rank a).val := (lookup_rank a).symm
      _ = Bins.get (size a.width) tracks (rank b).val :=
        congrArg (Bins.get (size a.width) tracks) same
      _ = Bins.get (size b.width) tracks (rank b).val :=
        congrArg (fun width => Bins.get (size width) tracks (rank b).val) len
      _ = slot b.width b.form := lookup_rank b
      _ = slot a.width b.form := congrArg (fun width => slot width b.form) len.symm
  · intro same
    simp only [rank,← len,same]

/-- Use a common bit width for a fixed physical span. -/
def pack (w : Nat) (a : Word) : BitVec w := BitVec.ofNat w (rank a).val

def parse (width : Nat) (bits : BitVec w) : Option Word :=
  if ok : bits.toNat < count width then some (get width ⟨bits.toNat,ok⟩) else none

theorem parse_none_iff (width : Nat) (bits : BitVec w) :
    parse width bits = none ↔ count width ≤ bits.toNat := by
  unfold parse
  split
  · rename_i lt
    exact ⟨fun h => (nomatch h),fun ge => False.elim (Nat.not_le_of_gt lt ge)⟩
  · rename_i notLt
    exact ⟨fun _ => Nat.le_of_not_lt notLt,fun _ => rfl⟩

theorem parse_valid (width : Nat) (bits : BitVec w) (ok : bits.toNat < count width) :
    parse width bits = some (get width ⟨bits.toNat,ok⟩) := by
  rw [parse,dif_pos ok]

/-- Parsing after packing selects the canonical representative. The
    original word and its representative occupy the same slot. -/
theorem parse_pack (a : Word) (fits : count a.width ≤ 2^w) :
    parse a.width (pack w a) = some (get a.width (rank a)) := by
  have bound := Nat.lt_of_lt_of_le (rank a).isLt fits
  simp only [parse,pack,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound,dif_pos (rank a).isLt,Fin.eta]

/-- Every accepted bit pattern returns verbatim on repacking, even
    when the bit width cannot hold all ranks of this physical span. -/
theorem pack_parse {width : Nat} {bits : BitVec w} {a : Word} (ok : parse width bits = some a) :
    a.width = width ∧ pack w a = bits := by
  unfold parse at ok
  split at ok
  · obtain rfl := Option.some.inj ok
    refine ⟨rfl,?_⟩
    rw [pack,rank_get]
    simp only [BitVec.ofNat_toNat,BitVec.setWidth_eq]
  · contradiction

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Dense
