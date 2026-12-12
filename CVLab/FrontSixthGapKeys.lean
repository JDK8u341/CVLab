import CVLab.FrontSixthCatalogData

namespace CVLab.FrontSixth.History.GapKeys

open FrontFifth.History (ShortCode baseAge)

/-- Five equal-width examples per rule. The live run is followed by a
    dead gap, so the terminal live suffix is empty. -/
def phase (high : Bool) : Fin 4 := if high then 2 else 1

def age (high : Bool) : Nat := if high then 62 else 61

def run (high : Bool) (i : Fin 5) : Nat :=
  if high then (#v[95,123,124,117,119] : Vector Nat 5)[i.val]
  else (#v[116,117,119,109,111] : Vector Nat 5)[i.val]

def gap (high : Bool) (i : Fin 5) : Nat :=
  if high then (#v[1,2,2,5,5] : Vector Nat 5)[i.val]
  else (#v[4,5,5,6,7] : Vector Nat 5)[i.val]

private theorem positive (high : Bool) (i : Fin 5) : 0 < gap high i := by
  revert high i
  decide +kernel

def endpoint (high : Bool) (i : Fin 5) (t : Nat) : ShortCode :=
  let left := 2*t-run high i-gap high i
  if h : left < 15 then
    ⟨0,some (⟨left,h⟩,⟨7-gap high i,by
      have := positive high i
      change 7-gap high i < 7
      omega⟩)⟩
  else ⟨0,none⟩

def source (high : Bool) (i : Fin 5) : ShortCode := endpoint high i (age high)

def target (high : Bool) (i : Fin 5) : ShortCode := endpoint high i (age high+1)

private def replay (high : Bool) (p : Fin 4) (code : ShortCode) : Signature :=
  packedKey p (replayWidth high p) code

private theorem replay_eq (high : Bool) (p : Fin 4) (code : ShortCode) :
    replay high p code = key high (baseAge p) code :=
  packedKey_exact high p _ (fun _ => rfl) code

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem same (high : Bool) (i : Fin 5) :
    key high (baseAge (phase high)) (source high i) =
      key high (baseAge (phase high)) (source high 0) := by
  rw [← replay_eq,← replay_eq,← beq_iff_eq]
  revert i
  cases high <;> decide +kernel

/-- Read two bits at offset zero. The third is the fourth line at
    zero for HighLife and the sixth line at offset one for Life. -/
def sample (high : Bool) (a b : Response) : Bool × Bool × Bool :=
  (a.2, a.1.2, if high then a.1.1.2 else b.2)

def patternAt (high : Bool) (i : Fin 5) : Bool × Bool × Bool :=
  let values : Vector (Bool × Bool × Bool) 5 :=
    if high then #v[(false,false,false),(false,true,false),(true,true,true),(true,false,false),(true,true,false)]
    else #v[(true,false,false),(false,false,true),(false,true,true),(false,false,false),(false,true,false)]
  values[i.val]

def observe (high : Bool) (s : Signature) : Bool × Bool × Bool :=
  sample high s.2[0] s.2[1]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem observed (high : Bool) (i : Fin 5) :
    observe high (key high (baseAge (phase high+1)) (target high i)) = patternAt high i := by
  rw [← replay_eq]
  revert i
  cases high <;> decide +kernel

theorem unique (high : Bool) (i j : Fin 5) :
    patternAt high i = patternAt high j → i = j := by
  revert high i j
  decide +kernel

theorem distinct (high : Bool) (i j : Fin 5)
    (sameKey : key high (baseAge (phase high+1)) (target high i) =
      key high (baseAge (phase high+1)) (target high j)) : i = j := by
  apply unique high
  rw [← observed,← observed,sameKey]

end CVLab.FrontSixth.History.GapKeys
