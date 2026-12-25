import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.PowerBasisCoordinates.ArithmeticNullCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.PowerBasisCoordinates.MonicEqPolynomial
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.PowerBasisCoordinates.MvPolynomialDistinct
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.PowerBasisCoordinates.ArithmeticLeLog

section

noncomputable section

namespace ExplicitBounds.DiscrNeZeroZsmulEqMulTheory

open NumberField

private theorem logDiscrNonneg_2 (F : Type) [Field F] [NumberField F] : 0 ≤ Arithmetic.modularFormCard.logDiscr F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  unfold Arithmetic.modularFormCard.logDiscr
  linarith [Real.log_nonneg h]

private theorem powBoundInProof_1301 (d : ℕ) :
    4 * ((d : ℝ) + 1) ^ 3 ≤ explicitBounds_13 d := by
  unfold explicitBounds_13
  push_cast
  nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ d + 1) 3]

private theorem addBound_534 (d : ℕ) :
    2 * ((d : ℝ) + 1) ≤ explicitBounds_13 d := by
  unfold explicitBounds_13
  push_cast
  have h : (d : ℝ) + 1 ≤ ((d : ℝ) + 1) ^ 3 := le_self_pow₀ (by linarith [d.cast_nonneg (α := ℝ)])
    (by norm_num)
  linarith

theorem existsPolynomial_4 (F : Type) [Field F] [NumberField F] (d : ℕ)
    (hd : Module.finrank ℚ F = d) :
    ∃ (θ : 𝓞 F) (f : Polynomial ℤ) (Δ : ℤ) (co : 𝓞 F →+ (Fin d → ℤ)),
      NumberFieldPolynomialFinrankEqNull F d θ f Δ co := by
  obtain ⟨θ, hdegImpl, hθ⟩ := finrankEqSum F d hd
  obtain ⟨f, hmonImpl, hfd, oneLeExpExp, hind, hf⟩ := monicEqPolynomial_2 F d θ hd hdegImpl hθ
  obtain ⟨Δ, hΔ, hrootsInProof_8, hArithmeticLeAdd, hcoord⟩ :=
    mvPolynomialDistinct_2 F d θ f hd hmonImpl hfd oneLeExpExp hind hθ
  choose c hc using hcoord
  have haddImpl (x y : 𝓞 F) : c (x + y) = c x + c y :=
    hind.fintypeLinearCombination_injective <| by
      simp only [Fintype.linearCombination_apply, Pi.add_apply, add_smul,
        Finset.sum_add_distrib, ← hc, mul_add]
  have hL := logDiscrNonneg_2 F
  refine ⟨θ, f, Δ, AddMonoidHom.mk' c haddImpl,
    { finrank_eq := hd
      monic := hmonImpl
      natDegree_eq := hfd
      aeval_eq_zero := oneLeExpExp
      linearIndependent := hind
      logDistinct := hrootsInProof_8
      ne_zero := hΔ
      hArithmeticBound := hArithmeticLeAdd.trans <|
        mul_le_mul_of_nonneg_right (powBoundInProof_1301 d) hL
      hArithmeticBound_2 := hf
      lBound_3 := hθ.trans <|
        mul_le_mul_of_nonneg_right (addBound_534 d) hL
      mulEqSupport := hc
      arithmeticLeLog_2 := fun x a =>
        arithmeticLeLog_2 F d θ f Δ hd hmonImpl hfd oneLeExpExp hind hθ hΔ hArithmeticLeAdd x (c x) (hc x) a }⟩

end ExplicitBounds.DiscrNeZeroZsmulEqMulTheory
