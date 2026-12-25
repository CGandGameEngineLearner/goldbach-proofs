import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.ExplicitBoundsAssembly.ExportDepth

namespace ExplicitBounds.EffectiveInequalities.RationalAbc
open Arithmetic

theorem logRadicalBound_of_uniform_budget : CardConditionSizeCondition := by
  intro logBound par cert tripleInProof B hB j hj
  obtain ⟨completionIdentity, hunit, hsize, primeCondition_24⟩ := par j hj
  have hDepPos_3 : 1 ≤ depth j := Nat.one_le_two_pow
  have hT : (0 : ℝ) < 20 * (mvPolynomialIdentity j : ℝ) / Real.log 2 := by
    have : (1000 : ℝ) ≤ mvPolynomialIdentity j := by exact_mod_cast hunit
    exact div_pos (by linarith) (Real.log_pos one_lt_two)
  have hcert : SpacePtsConditionCondition (injOnDistinct j) (depth j) (depthSizeSize j) (sizeDepth j)
      (WittCoordinateVanishing.factorialInProof_5 2 (depth j) (sizeDepth j)) :=
    cert _ _ _ (5 * mvPolynomialIdentity j) _ _ hT hDepPos_3 (by omega) (by unfold sizeDepth; omega)
      (logBound (depthSize j) (mvPolynomialIdentity j) hunit)
  have hcalc := hB (EncodingVar (injOnDistinct j)) (Fin 3) (Place (injOnDistinct j)) (depth j + 1) 2
    (3 * injOnDistinct j + 5) (size j)
    (by simp [Fintype.card_sum, Fintype.card_prod]; omega)
    (by simp)
    (by simp [Fintype.card_sum, Fintype.card_prod])
    (by omega) hsize (by omega) primeCondition_24 (by omega)
  refine tripleInProof j (injOnDistinct j) (depth j) (depthSizeSize j) (sizeDepth j) _ (size j) _ (by omega)
    (by unfold injOnDistinct; omega) hDepPos_3 (by unfold sizeDepth; omega) completionIdentity le_rfl
    (by unfold logRadicalCutoff; omega) hcert ?_
  exact IntegerPrimeVanishingCriterion.mono hcalc (by unfold logRadicalCutoff; omega) (by unfold logRadicalCutoff; omega)

end ExplicitBounds.EffectiveInequalities.RationalAbc
