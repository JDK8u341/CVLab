import CVLab.SeamCountTransfer
import CVLab.FrontSixthExactPhase

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.ExactOne.Chain

open ContiguousSeam.CountTransfer
abbrev entry := ContiguousSeam.CountTransfer.read

/-- A false position advances the chain without constraining its triple.
    It does not delete an input identity or shift later positions. -/
def test (kept : Bool) (count : Nat) : Bool := !kept || count == 1

def table (mask : List Bool) : Transfer := ContiguousSeam.CountTransfer.scan (mask.map test)

def Valid (mask : List Bool) (x : Nat → Bool) := fits (mask.map test) x

def Fits (mask : List Bool) (l r : Pair) (x : Nat → Bool) :=
  edgeBits x 0 = l ∧ edgeBits x mask.length = r ∧ Valid mask x

theorem table_nil : table [] = identity := rfl

theorem table_cons (b : Bool) (u : List Bool) :
    table (b::u) = join (one (test b)) (table u) := rfl

theorem table_single (b : Bool) : table [b] = one (test b) := identity_right _

theorem table_append (u v : List Bool) : table (u ++ v) = join (table u) (table v) := by
  simp only [table,List.map_append,ContiguousSeam.CountTransfer.scan_append]

theorem table_iff (m : List Bool) (l r : Pair) :
    entry (table m) l r ↔ ∃ x, Fits m l r x := by
  simp only [table,scan_reads,List.length_map,Fits,Valid]

theorem table_ext (u v : List Bool) (h : ∀ l r, entry (table u) l r = entry (table v) l r) :
    table u = table v := by
  have eq (m : List Bool) : ContiguousSeam.CountTransfer.tabulate (entry (table m)) = table m := by
    have eta (f : Pair → Pair → Bool) : entry (ContiguousSeam.CountTransfer.tabulate f) = f :=
      funext fun l => funext fun r => read_tabulate f l r
    cases m <;> simp only [table_nil,table_cons,identity,join,eta]
  rw [← eq u,← eq v,show entry (table u) = entry (table v) from funext (fun l => funext (h l))]

theorem valid_iff (m : List Bool) (x : Nat → Bool) :
    Valid m x ↔ ∀ (j : Nat) (h : j < m.length), m[j] = true →
      (x j).toNat + (x (j+1)).toNat + (x (j+2)).toNat = 1 := by
  have e (b : Bool) : bit b = b.toNat := by cases b <;> rfl
  rw [Valid,fits_iff_rows]
  constructor
  · intro ok j h hj
    have hit := ok ⟨j,by simpa using h⟩
    simpa [test,hj,tripleCount,e] using hit
  · intro ok j
    obtain ⟨j,h⟩ := j
    have h' : j < m.length := by simpa using h
    cases hj : m[j] with
    | false => simp [test,hj]
    | true => simp [test,hj,tripleCount,e,ok j h' hj]

theorem valid_congr (m : List Bool) {x y : Nat → Bool}
    (h : ∀ i < m.length + 2, x i = y i) : Valid m x ↔ Valid m y :=
  fits_congr _ _ _ (by simpa using h)

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.ExactOne.Chain
