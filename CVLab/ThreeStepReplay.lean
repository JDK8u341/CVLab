import CVLab.QuietTableScope
import CVLab.IndexedEndpointGraph

namespace CVLab

/-- A packed numeric row holds 48 local updates for a single raw tile state. -/
structure QuietStepCache where
  requested : Array Nat
  values : Array Nat

namespace QuietStepCache

def covers (cache : QuietStepCache) (state : Fin 512) (east : Fin 6) : Bool :=
  (cache.requested[state.val]?.getD 0).testBit east.val

def advance (cache : QuietStepCache) (drive : Fin 2) (west : Fin 4) (east : Fin 6) (state : Fin 512) :
    Fin 512 :=
  ⟨((cache.values[state.val]?.getD 0) >>> (9 * (12 * west.val + 2 * east.val + drive.val))) % 512,
    Nat.mod_lt _ (by decide)⟩

@[nospecialize] def checkRow (cache : QuietStepCache) (rule : Rule) (state : Fin 512) : Bool :=
  (List.finRange 6).all fun east => if cache.covers state east then
    (List.finRange 4).all fun west => (List.finRange 2).all fun drive =>
      cache.advance drive west east state == fastChainAdvance rule drive west east state
  else true

theorem verified (cache : QuietStepCache) (rule : Rule) (valid : ∀ s, cache.checkRow rule s = true)
    (state : Fin 512) (east : Fin 6) (needed : cache.covers state east = true) (drive : Fin 2) (west : Fin 4) :
    cache.advance drive west east state = fastChainAdvance rule drive west east state := by
  have row := List.all_eq_true.mp (valid state) east (mem_finRange east)
  simp only [needed, if_true] at row
  exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp row west (mem_finRange west)) drive (mem_finRange drive))

end QuietStepCache

structure ThreeStepReplay (count : Nat) where
  first : Array (List MiddleSample)
  cache : QuietStepCache
  scope : QuietScope 2 count

namespace ThreeStepReplay

variable {count : Nat} (cert : ThreeStepReplay count)

def firstPool (port : QuietPort 2) : List (QuietSample 0) := cert.first[(quietPrefix (quietPrefix port)).val]!

@[nospecialize] def secondPool (port : QuietPort 2) : List (QuietSample 1) :=
  extendQuietSamples cert.cache.advance (cert.firstPool port) (quietLast (quietPrefix port))

@[nospecialize] def check (port : QuietPort 2) : Bool :=
  checkQuietUses cert.cache.covers (cert.firstPool port) (quietLast (quietPrefix port)) &&
    checkQuietUses cert.cache.covers (cert.secondPool port) (quietLast port) &&
    cert.scope.checkColumn port (extendQuietSamples cert.cache.advance (cert.secondPool port) (quietLast port))

theorem checkedColumn (rule : Rule)
    (firstExact : ∀ east : Fin 6, cert.first[east.val]! = middleSamples rule east)
    (cacheExact : ∀ state, cert.cache.checkRow rule state = true)
    (port : QuietPort 2) (checked : cert.check port = true) :
    cert.scope.checkColumn port (quietTileSamples rule 2 port) = true := by
  simp only [check, Bool.and_eq_true] at checked
  have replace {later : Nat} (pool : List (QuietSample later)) (right : SeamLetter)
      (used : checkQuietUses cert.cache.covers pool right = true) :
      extendQuietSamples cert.cache.advance pool right = extendQuietSamples (fastChainAdvance rule) pool right := by
    apply extendQuietSamples_congr
    intro row present sends drive west
    exact cert.cache.verified rule cacheExact row.1 right.2
      (checkQuietUses_available _ _ _ used row present sends) drive west
  have first : cert.firstPool port = quietTileSamples rule 0 (quietPrefix (quietPrefix port)) :=
    firstExact (quietPrefix (quietPrefix port))
  have second : cert.secondPool port = quietTileSamples rule 1 (quietPrefix port) := by
    unfold secondPool
    rw [replace _ _ checked.1.1, first]
    rfl
  have verified := checked.2
  rw [replace _ _ checked.1.2, second] at verified
  exact verified

end ThreeStepReplay

end CVLab
