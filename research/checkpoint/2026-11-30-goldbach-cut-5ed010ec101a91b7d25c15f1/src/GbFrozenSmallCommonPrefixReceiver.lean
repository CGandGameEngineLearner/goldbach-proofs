import GbFrozenSmallCommonReceiver
import GbActualSmallCommonFrequencyTail

namespace GoldbachFrozenSmallCommonPrefixReceiver

open OAI OAI.ActualEisensteinCubic OAI.CanonicalRowCompletion OAI.CanonicalCoefficientClass
open OAI.CanonicalQuadraticSieve (idealRange Supported)
open OAI.SecondPassArithmetic (normHeightTwist normHeightTwist_norm_le)
open OAI.ConcretePrimeRowBridge (idealGenerator)
open GoldbachSexticDirectDetector GoldbachNormalizedOutsideDisk GoldbachActualHalfDiskReceiver
open GoldbachActualSmallCommonFrequencyTail GoldbachFrozenSmallCommonReceiver
open scoped Classical BigOperators ContDiff SchwartzMap

local notation "Id" => Ideal O
local notation "N[" I "]" => (Ideal.absNorm (I : Id) : ℝ)

noncomputable def HasSmallCommonPrefixBudget (Φ : 𝓢(ℝ, ℂ)) {q : ℕ}
    (χ : DirichletCharacter ℂ q) (a b : ℝ) : Prop :=
  ∃ degree : ℕ, ∀ W : ℝ → ℂ, Function.support W ⊆ Set.Icc a b → ContDiff ℝ ∞ W →
    ∀ M Dm : ℝ, 0 ≤ M → (∀ s, ‖W s‖ ≤ M) → 0 < Dm → ∃ C : ℝ, 0 < C ∧
      ∀ (D : ℕ) (θ Z k y r ν w : ℝ), 1 < Z →
        497 / 500 ≤ k → 249 / 250 ≤ y → 0 ≤ r → r ≤ 23 / 10000 →
        0 ≤ ν → ν ≤ 77 / 100000 → 0 ≤ w → w ≤ 1 / 100000 →
        k + 2 * r ≤ 99901 / 100000 → y + ν + r ≤ 1 →
        b = Z ^ w → b * Z ^ y ≤ D →
        ∀ (Ψ : O →* ℂ), IsBaseRayTwist (initialBase χ) Ψ →
        ∀ m : O, m ≠ 0 → N[Ideal.span {m}] ≤ Dm * Z ^ r →
        ∀ f : idealRange (Z ^ ν),
          let S := reflectionExcludedPrimes q
          let X := Z ^ y
          let coef := outsideCoefficient S (normHeightTwist Ψ θ) m (idealGenerator f.val) W X
          ‖smallCommonDualPrefix Φ Z k y (outsideColumns S D b X) coef‖ / X ≤
            C * (1 + ‖θ‖) ^ degree * Z ^ (1 - r + 663 / 4000)

theorem dual_budget_of_prefix {q : ℕ} (χ : DirichletCharacter ℂ q) (a b : ℝ)
    (hb : 1 ≤ b) (Φ : 𝓢(ℝ, ℂ)) (hPrefix : HasSmallCommonPrefixBudget Φ χ a b) :
    HasSmallCommonDualBudget Φ χ a b := by
  obtain ⟨degree, hP⟩ := hPrefix
  obtain ⟨C₂, hC₂, hTail⟩ := normalized_actual_smallCommon_tail Φ
  refine ⟨degree, ?_⟩
  intro W hsW hW M Dm hM hWM hDm
  obtain ⟨C₁, hC₁, hPW⟩ := hP W hsW hW M Dm hM hWM hDm
  let C := C₂ * b * M ^ 2
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C₁ + C, by linarith only [hC₁, hC], ?_⟩
  intro D θ Z k y r ν w hZ hk hy hr hr' hν hν' hw hw' hRow hCol hbP hDX Ψ hΨ m hm hmCap f
  let S := reflectionExcludedPrimes q
  let X := Z ^ y
  let Ψ' := normHeightTwist Ψ θ
  let l := idealGenerator f.val
  let cols := outsideColumns S D b X
  let coef := outsideCoefficient S Ψ' m l W X
  let T := (1 + ‖θ‖) ^ degree
  let E := Z ^ (1 - r + 663 / 4000)
  have hX : 0 < X := by unfold X; positivity
  have hXS : 1 ≤ b * X := one_le_mul_of_one_le_of_one_le hb
    (Real.one_le_rpow hZ.le (by linarith only [hy]))
  have hT : 1 ≤ T := by unfold T; exact one_le_pow₀ (by linarith [norm_nonneg θ])
  have hE : 0 ≤ E := by unfold E; positivity
  have hΨ' (z : O) : ‖Ψ' z‖ ≤ 1 :=
    (normHeightTwist_norm_le Ψ θ z).trans (hΨ.norm_le (initialBase_norm χ) z)
  have hSup (I : Id) (hI : I ∈ cols) : Supported I := by
    have h := OAI.InitialMeanSquare.outsideSquarefree_admissible S D (reflectionExcludedPrimes_bad q)
      I (Finset.mem_filter.mp hI).1
    exact ⟨h.1, h.2.2⟩
  have h₁ : ‖smallCommonDualPrefix Φ Z k y cols coef‖ / X ≤ C₁ * T * E :=
    hPW D θ Z k y r ν w hZ hk hy hr hr' hν hν' hw hw' hRow hCol hbP hDX Ψ hΨ m hm hmCap f
  have h₂ := hTail S D (reflectionExcludedPrimes_bad q) Ψ' hΨ' m l W b M Z k y w hZ
    (by linarith only [hk]) (by linarith only [hRow,hr]) (by linarith only [hCol,hν,hr]) hw' hXS hbP.le hM hWM
  have hPow : Z ^ (-5 : ℝ) ≤ T * E := by
    refine (Real.rpow_le_rpow_of_exponent_le hZ.le (by linarith only [hr'] :
      (-5 : ℝ) ≤ 1 - r + 663 / 4000)).trans ?_
    exact le_mul_of_one_le_left hE hT
  change ‖smallCommonDual Φ Z (Z ^ k) cols coef‖ / X ≤ (C₁ + C) * T * E
  rw [smallCommonDual_eq_prefix_add_tail Φ Z k y (zero_lt_one.trans hZ) cols coef hSup]
  calc
    _ ≤ (‖smallCommonDualPrefix Φ Z k y cols coef‖ + ‖smallCommonDualTail Φ Z k y cols coef‖) / X :=
      div_le_div_of_nonneg_right (norm_add_le _ _) hX.le
    _ ≤ C₁ * T * E + C * Z ^ (-5 : ℝ) := by rw [add_div]; exact add_le_add h₁ h₂
    _ ≤ C₁ * T * E + C * (T * E) := add_le_add le_rfl (mul_le_mul_of_nonneg_left hPow hC)
    _ = _ := by ring

theorem frozenGoal_of_small_common_prefix
    (hPrefix : ∀ (q : ℕ), q ≠ 0 → ∀ (χ : DirichletCharacter ℂ q) (A : ℝ), 0 ≤ A →
      ∀ Φ : 𝓢(ℝ, ℂ), Function.support Φ ⊆ Set.Iic 1 →
        HasSmallCommonPrefixBudget Φ χ (Real.exp (-A)) (Real.exp A)) :
    GoldbachFrozenAssembly.frozenGoal := by
  apply frozenGoal_of_small_common_dual
  intro q hq χ A hA Φ hΦ
  exact dual_budget_of_prefix χ _ _ (Real.one_le_exp hA) Φ (hPrefix q hq χ A hA Φ hΦ)

#print axioms frozenGoal_of_small_common_prefix

end GoldbachFrozenSmallCommonPrefixReceiver
