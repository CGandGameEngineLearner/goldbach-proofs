import GbActualMaskedPairKernel
import GbPoissonColumnWindowNormalization

namespace GoldbachActualPrefixHeightTwist

open OAI OAI.ActualEisensteinCubic OAI.CanonicalRowCompletion OAI.CompletedHeight
open OAI.CanonicalQuadraticSieve (Supported supported_primaryGenerator_ne_zero)
open OAI.SecondPassArithmetic (normHeightTwist normPhase normPhase_of_ne_zero)
open OAI.CompletedGauss (primaryGenerator primaryGenerator_spec norm_at_least_one)
open OAI.FourierBridge (logPhase logPhase_add logPhase_norm)
open OAI.JointLogSeparation (logPhase_add_frequency)
open GoldbachActualFarGramShift GoldbachProjectedLargeDualBand GoldbachPoissonColumnWindowNormalization
open scoped BigOperators Classical ComplexConjugate

local notation "Id" => Ideal O
local notation "N[" I "]" => (Ideal.absNorm (I : Id) : ℝ)

theorem reduced_dual_coefficient_height (S : Finset Id) (Ψ : O →* ℂ) (m shift h : O)
    (W : ℝ → ℂ) (Y θ : ℝ) (hY : 0 < Y) (side : Bool) (A : Id) (hA : Supported A) :
    reducedDualCoefficient S (normHeightTwist Ψ θ) m shift h W Y side A =
      logPhase θ (Real.log Y) * reducedDualCoefficient S Ψ m shift h (normTwistedSource W θ) Y side A := by
  let a := primaryGenerator A
  have ha : a ≠ 0 := supported_primaryGenerator_ne_zero A hA
  have hNa := (primaryGenerator_spec A ha).1
  have hAN : 0 < N[A] := zero_lt_one.trans_le (norm_at_least_one A hA.1)
  have hLog : Real.log N[A] = Real.log Y + Real.log (N[A] / Y) := by
    rw [Real.log_div hAN.ne' hY.ne']
    ring
  have hθ : normPhase θ a = logPhase θ (Real.log Y) * logPhase θ (Real.log (N[A] / Y)) := by
    rw [normPhase_of_ne_zero _ _ ha, eisEmbedding_norm_sq_eq_absNorm_span, hNa, hLog, logPhase_add]
  unfold reducedDualCoefficient
  simp only [normHeightTwist, MonoidHom.mul_apply, normTwistedSource]
  change _ * _ * _ * (Ψ a * normPhase θ a) * _ * _ * _ = _
  rw [hθ]
  ring

theorem logPhase_mul_star_eq_one (θ y : ℝ) : logPhase θ y * star (logPhase θ y) = 1 := by
  change logPhase θ y * conj (logPhase θ y) = 1
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, logPhase_norm, one_pow, Complex.ofReal_one]

theorem reduced_dual_pair_height (S : Finset Id) (Ψ : O →* ℂ) (m shift h : O)
    (W₁ W₂ : ℝ → ℂ) (Y θ : ℝ) (hY : 0 < Y) (side₁ side₂ : Bool) (A B : Id)
    (hA : Supported A) (hB : Supported B) :
    reducedDualCoefficient S (normHeightTwist Ψ θ) m shift h W₁ Y side₁ A *
      star (reducedDualCoefficient S (normHeightTwist Ψ θ) m shift h W₂ Y side₂ B) =
      reducedDualCoefficient S Ψ m shift h (normTwistedSource W₁ θ) Y side₁ A *
        star (reducedDualCoefficient S Ψ m shift h (normTwistedSource W₂ θ) Y side₂ B) := by
  rw [reduced_dual_coefficient_height S Ψ m shift h W₁ Y θ hY side₁ A hA,
    reduced_dual_coefficient_height S Ψ m shift h W₂ Y θ hY side₂ B hB, star_mul]
  calc
    _ = (logPhase θ (Real.log Y) * star (logPhase θ (Real.log Y))) *
        (reducedDualCoefficient S Ψ m shift h (normTwistedSource W₁ θ) Y side₁ A *
          star (reducedDualCoefficient S Ψ m shift h (normTwistedSource W₂ θ) Y side₂ B)) := by ring
    _ = _ := by rw [logPhase_mul_star_eq_one, one_mul]

theorem norm_twisted_source_comp (W : ℝ → ℂ) (θ t : ℝ) :
    normTwistedSource (normTwistedSource W θ) t = normTwistedSource W (t + θ) := by
  funext x
  simp only [normTwistedSource, logPhase_add_frequency, mul_assoc]

theorem reciprocal_window_height (W : ℝ → ℂ) (θ : ℝ) :
    reciprocalSqrtWindow (normTwistedSource W θ) = normTwistedSource (reciprocalSqrtWindow W) θ := by
  funext x
  unfold reciprocalSqrtWindow normTwistedSource
  ring

theorem projected_column_height {q : ℕ} (χ : DirichletCharacter ℂ q) (cap : ℕ) (W : ℝ → ℂ)
    (θ t Y : ℝ) (P : ProjectedProfile) (d : O) :
    projectedColumn χ cap (reciprocalSqrtWindow (normTwistedSource W θ)) t Y P d =
      projectedColumn χ cap (reciprocalSqrtWindow W) (t + θ) Y P d := by
  unfold projectedColumn
  rw [reciprocal_window_height]
  exact Finset.sum_congr rfl (fun I _ => by rw [norm_twisted_source_comp])

theorem height_factor_mul_le (s t : ℝ) : 1 + ‖s + t‖ ≤ (1 + ‖s‖) * (1 + ‖t‖) := by
  have h := norm_add_le s t
  have h₀ := mul_nonneg (norm_nonneg s) (norm_nonneg t)
  nlinarith only [h, h₀]

theorem pair_height_polynomial (s t : ℝ) (degree : ℕ) :
    (1 + ‖-s + t‖) ^ degree * (1 + ‖s + t‖) ^ degree ≤
      (1 + ‖s‖) ^ (2 * degree) * (1 + ‖t‖) ^ (2 * degree) := by
  have hA := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + ‖-s + t‖) (height_factor_mul_le (-s) t) degree
  have hB := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + ‖s + t‖) (height_factor_mul_le s t) degree
  rw [norm_neg] at hA
  refine (mul_le_mul hA hB (by positivity) (by positivity)).trans_eq ?_
  rw [← pow_add, mul_pow, two_mul]

#print axioms reduced_dual_pair_height
#print axioms projected_column_height
#print axioms pair_height_polynomial

end GoldbachActualPrefixHeightTwist
