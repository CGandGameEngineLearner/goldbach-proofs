import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.DerivativeIdealElimination.ArithmeticCondition

open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic.WittCoordinateVanishing

theorem cardinalMkLeTrdegMvPolynomial : PolynomialMvPolynomialCondition_7 := by
  intro L σ _ _ v hvImpl
  have h := hvImpl.cardinalMk_le_trdeg
  rw [← (MvPolynomial.optionEquivLeft L σ).trdeg_eq, MvPolynomial.trdeg_of_isDomain] at h
  simp [Cardinal.mk_fintype] at h

end Arithmetic.WittCoordinateVanishing
