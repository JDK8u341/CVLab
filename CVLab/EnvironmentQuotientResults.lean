import CVLab.EnvironmentQuotient
import CVLab.ControlledStripResults

namespace CVLab

def twoSquareCountQuotient : BoundaryMachine (Fin 9) (List Nat) (List Nat) :=
  twoSquareQuotient.recodeInput (exteriorRepresentative 2)

def twoSquareCountEncoding : (stripByCounts life 2 2).Encoding twoSquareCountQuotient where
  encode := twoSquareEncode
  emit_preserved := twoSquareEncoding.emit_preserved
  advance_preserved signal := twoSquareEncoding.advance_preserved (exteriorRepresentative 2 signal)

theorem twoSquare_environment_class (a b : Fin 16) :
    (BoundaryContext.ofPartner (stripByCounts life 2 2)).asMachine.Equivalent a b ↔
      twoSquareEncode a = twoSquareEncode b := by
  rw [BoundaryContext.partner_equivalent_iff _ [], stripBehavior_raw_or_counts]
  exact twoSquare_behavior_class a b

theorem twoSquare_environment_agreement {Left Right : Type}
    (left : BoundaryMachine Left (List Nat) (List Nat)) (right : BoundaryMachine Right (List Nat) (List Nat))
    (a : Left) (b : Right) (env : Fin 16) :
    (BoundaryContext.ofPartner twoSquareCountQuotient).Agrees left right a b (twoSquareEncode env) ↔
      (BoundaryContext.ofPartner (stripByCounts life 2 2)).Agrees left right a b env :=
  BoundaryContext.agrees_iff_encoded_environment (BoundaryContext.ofPartnerEncoding twoSquareCountEncoding)
    left right a b env

end CVLab
