import GbCompactWindowJets
import GbUndampedMovingShift
import OAI.NumberTheory.DirichletL.CubicSieve.RankMargins

namespace GoldbachUniformShiftedWindow

open OAI OAI.CompletedHeight
open OAI.CanonicalRowCompletion (reflectionExcludedPrimes idealRowHom)
open OAI.ConcretePrimeRowBridge (outsideIdealsUpTo)
open OAI.IdealMobiusDivisorSum (primeSupport)
open OAI.ShortDraftHeckeBridge (baseChangeWeight)
open GoldbachCompactWindowJets GoldbachUndampedMovingShift
open scoped Classical BigOperators ContDiff SchwartzMap

local notation "Eis" => OAI.ActualEisensteinCubic.O
local notation "Id" => Ideal Eis
local notation "N[" I "]" => (Ideal.absNorm (I : Id) : ℝ)

structure Index (b : ℝ) where
  shift : Eis
  shift_ne_zero : shift ≠ 0
  mask : Id
  mask_ne_zero : mask ≠ 0
  cap : ℕ
  scale : ℝ
  scale_pos : 0 < scale
  scale_le_cap : b*scale ≤ cap

noncomputable def scaleFactor {b : ℝ} (i : Index b) : ℝ :=
  N[Ideal.span {i.shift}]*N[i.mask] ^ (1/10000:ℝ)*i.scale^(71/75+1/1000:ℝ)

theorem scaleFactor_pos {b : ℝ} (i : Index b) : 0 < scaleFactor i := by
  have hc := OAI.CompletedGauss.norm_at_least_one _ (Ideal.span_singleton_eq_bot.not.mpr i.shift_ne_zero)
  have hM := OAI.CompletedGauss.norm_at_least_one _ i.mask_ne_zero
  unfold scaleFactor
  exact mul_pos (mul_pos (zero_lt_one.trans_le hc) (Real.rpow_pos_of_pos (zero_lt_one.trans_le hM) _))
    (Real.rpow_pos_of_pos i.scale_pos _)

noncomputable def shiftedSum {q : ℕ} (χ : DirichletCharacter ℂ q) {b : ℝ} (i : Index b)
    (W : ℝ → ℂ) : ℂ :=
  ∑ I ∈ outsideIdealsUpTo (primeSupport i.mask∪reflectionExcludedPrimes q) i.cap,
    baseChangeWeight χ I * idealRowHom i.shift I * W (N[I]/i.scale)

set_option maxHeartbeats 700000 in
/-- The actual undamped column estimate is controlled by finitely many window seminorms. -/
theorem undamped_shifted_schwartz_bound (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (a b : ℝ) (ha : 0 < a) (hb : 1 ≤ b) :
    ∃ T : Finset (ℕ×ℕ), ∃ C : ℝ, 0 < C ∧
      ∀ (W : 𝓢(ℝ, ℂ)), Function.support W ⊆ Set.Icc a b → ∀ i : Index b,
        ‖shiftedSum χ i W‖ ≤ C * T.sup (schwartzSeminormFamily ℝ ℝ ℂ) W * scaleFactor i := by
  apply uniform_finite_evaluation_bound a b
    (fun i : Index b => outsideIdealsUpTo (primeSupport i.mask∪reflectionExcludedPrimes q) i.cap)
    (fun i I => N[I]/i.scale) (fun i I => baseChangeWeight χ I * idealRowHom i.shift I)
    scaleFactor scaleFactor_pos
  intro W hs hW
  obtain ⟨C,hC,h⟩ := actual_undamped_shifted_mask_bound q χ W a b ha hb hs hW
  refine ⟨C,?_⟩
  intro i
  have hh := h i.shift i.shift_ne_zero i.mask i.mask_ne_zero i.cap i.scale i.scale_pos i.scale_le_cap
  dsimp only [scaleFactor]
  exact hh.trans_eq (by ring)

set_option maxHeartbeats 700000 in
/-- A finite Schwartz seminorm estimate extends to logarithmic twists with a common height exponent. -/
theorem polynomial_height_from_schwartz {ι : Type*} (a b : ℝ) (ha : 0 < a)
    (A : ι → (ℝ → ℂ) → ℂ) (B : ι → ℝ) (hB : ∀ i, 0 ≤ B i)
    (T : Finset (ℕ×ℕ)) (C : ℝ) (hC : 0 < C)
    (hBound : ∀ (W : 𝓢(ℝ, ℂ)), Function.support W ⊆ Set.Icc a b → ∀ i : ι,
      ‖A i W‖ ≤ C * T.sup (schwartzSeminormFamily ℝ ℝ ℂ) W * B i) :
    ∃ degree : ℕ, ∀ (W : ℝ → ℂ), Function.support W ⊆ Set.Icc a b → ContDiff ℝ ∞ W →
      ∃ C : ℝ, 0 < C ∧ ∀ (θ : ℝ) (i : ι), ‖A i (normTwistedSource W θ)‖ ≤ C*(1+‖θ‖)^degree*B i := by
  obtain ⟨d,hD⟩ := normTwistedSource_uniform_degree a b ha T
  refine ⟨d,?_⟩
  intro W hs hW
  obtain ⟨E,hE,hE'⟩ := hD W hs hW
  refine ⟨C*E,mul_pos hC hE,?_⟩
  intro θ i
  let U := uniformTwistedSchwartz W a b ha hs hW θ
  have hU : (U : ℝ→ℂ) = normTwistedSource W θ :=
    funext (uniformTwistedSchwartz_apply W a b ha hs hW θ)
  have hUs : Function.support U ⊆ Set.Icc a b := by
    rw [hU]
    exact (normTwistedSource_support W θ).trans hs
  rw [← hU]
  calc
    _ ≤ C * T.sup (schwartzSeminormFamily ℝ ℝ ℂ) U * B i := hBound U hUs i
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hE' θ) hC.le) (hB i)
      exact hh.trans_eq (by ring)

theorem undamped_shifted_polynomial_height (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (a b : ℝ) (ha : 0 < a) (hb : 1 ≤ b) :
    ∃ degree : ℕ, ∀ (W : ℝ → ℂ), Function.support W ⊆ Set.Icc a b → ContDiff ℝ ∞ W →
      ∃ C : ℝ, 0 < C ∧ ∀ (θ : ℝ) (i : Index b),
        ‖shiftedSum χ i (normTwistedSource W θ)‖ ≤ C*(1+‖θ‖)^degree*scaleFactor i := by
  obtain ⟨T,C,hC,hBound⟩ := undamped_shifted_schwartz_bound q χ a b ha hb
  exact polynomial_height_from_schwartz a b ha (shiftedSum χ) scaleFactor
    (fun i : Index b => (scaleFactor_pos i).le) T C hC hBound

#print axioms undamped_shifted_polynomial_height

end GoldbachUniformShiftedWindow
