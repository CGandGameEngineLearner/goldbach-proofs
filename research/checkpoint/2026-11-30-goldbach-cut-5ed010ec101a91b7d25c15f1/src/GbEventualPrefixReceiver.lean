import GbBoundedPrefixScales

namespace GoldbachEventualPrefixReceiver

open Filter OAI OAI.ActualEisensteinCubic OAI.CanonicalRowCompletion OAI.CanonicalCoefficientClass
open OAI.CanonicalQuadraticSieve (idealRange)
open OAI.SecondPassArithmetic (normHeightTwist normHeightTwist_norm_le)
open OAI.ConcretePrimeRowBridge (idealGenerator)
open GoldbachSexticDirectDetector GoldbachActualSmallCommonFrequencyTail
open GoldbachFrozenSmallCommonPrefixReceiver GoldbachBoundedPrefixScales
open scoped ContDiff SchwartzMap

local notation "Id" => Ideal O
local notation "N[" I "]" => (Ideal.absNorm (I : Id) : ℝ)

theorem eventually_constant_le_small_power (B δ : ℝ) (hδ : 0 < δ) :
    ∃ Z₀ : ℝ, 1 < Z₀ ∧ ∀ Z : ℝ, Z₀ ≤ Z → B ≤ Z ^ δ := by
  obtain ⟨Z₁, hB⟩ := Filter.eventually_atTop.1
    ((tendsto_rpow_atTop hδ).eventually_ge_atTop B)
  exact ⟨max 2 Z₁, one_lt_two.trans_le (le_max_left _ _),
    fun Z hZ => hB Z ((le_max_right _ _).trans hZ)⟩

noncomputable def HasEventualSmallCommonPrefixBudget (Φ : 𝓢(ℝ, ℂ)) {q : ℕ}
    (χ : DirichletCharacter ℂ q) (a b : ℝ) : Prop :=
  ∃ degree : ℕ, ∀ W : ℝ → ℂ, Function.support W ⊆ Set.Icc a b → ContDiff ℝ ∞ W →
    ∀ M Dm : ℝ, 0 ≤ M → (∀ s, ‖W s‖ ≤ M) → 0 < Dm →
      ∃ Z₀ C : ℝ, 1 < Z₀ ∧ 0 < C ∧
        ∀ (D : ℕ) (θ Z k y r ν w : ℝ), Z₀ ≤ Z →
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

/-- Turn the eventual finite-prefix estimate into the uniform estimate
needed by the frozen final consumer. -/
theorem prefix_budget_of_eventual {q : ℕ} (χ : DirichletCharacter ℂ q) (a b : ℝ)
    (hb : 1 ≤ b) (Φ : 𝓢(ℝ, ℂ)) (h : HasEventualSmallCommonPrefixBudget Φ χ a b) :
    HasSmallCommonPrefixBudget Φ χ a b := by
  obtain ⟨degree, h⟩ := h
  refine ⟨degree, ?_⟩
  intro W hsW hW M Dm hM hWM hDm
  obtain ⟨Z₀, C, hZ₀, hC, hLarge⟩ := h W hsW hW M Dm hM hWM hDm
  obtain ⟨B, hB, hSmall⟩ := normalized_prefix_bounded_scales Φ Z₀ hZ₀.le
  refine ⟨C + B * M ^ 2, by positivity, ?_⟩
  intro D θ Z k y r ν w hZ hk hy hr hr' hν hν' hw hw' hRow hCol hbP hD Ψ hΨ m hm hmCap f
  let T := (1 + ‖θ‖) ^ degree
  let E := Z ^ (1 - r + 663 / 4000)
  have hT : 1 ≤ T := by unfold T; exact one_le_pow₀ (by linarith [norm_nonneg θ])
  have hE : 1 ≤ E := Real.one_le_rpow hZ.le (by linarith only [hr'])
  by_cases hG : Z₀ ≤ Z
  · apply (hLarge D θ Z k y r ν w hG hk hy hr hr' hν hν' hw hw' hRow hCol hbP hD
      Ψ hΨ m hm hmCap f).trans
    change C * T * E ≤ (C + B * M ^ 2) * T * E
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  · let Ψ' := normHeightTwist Ψ θ
    have hPsi (z : O) : ‖Ψ' z‖ ≤ 1 :=
      (normHeightTwist_norm_le Ψ θ z).trans (hΨ.norm_le (initialBase_norm χ) z)
    have hX : 1 ≤ b * Z ^ y := one_le_mul_of_one_le_of_one_le hb
      (Real.one_le_rpow hZ.le (by linarith only [hy]))
    apply (hSmall (reflectionExcludedPrimes q) D (reflectionExcludedPrimes_bad q)
      Ψ' hPsi m (idealGenerator f.val) W b M Z k y w hZ (le_of_not_ge hG)
      hk (by linarith only [hRow, hr]) hy (by linarith only [hCol, hν, hr]) hw' hX hbP.le hM hWM).trans
    change B * M ^ 2 ≤ (C + B * M ^ 2) * T * E
    exact (le_add_of_nonneg_left hC.le).trans
      ((le_mul_of_one_le_right (by positivity) hT).trans (le_mul_of_one_le_right (by positivity) hE))

#print axioms prefix_budget_of_eventual

theorem frozenGoal_of_eventual_small_common_prefix
    (hPrefix : ∀ (q : ℕ), q ≠ 0 → ∀ (χ : DirichletCharacter ℂ q) (A : ℝ), 0 ≤ A →
      ∀ Φ : 𝓢(ℝ, ℂ), Function.support Φ ⊆ Set.Iic 1 →
        HasEventualSmallCommonPrefixBudget Φ χ (Real.exp (-A)) (Real.exp A)) :
    GoldbachFrozenAssembly.frozenGoal := by
  apply frozenGoal_of_small_common_prefix
  intro q hq χ A hA Φ hΦ
  exact prefix_budget_of_eventual χ _ _ (Real.one_le_exp hA) Φ (hPrefix q hq χ A hA Φ hΦ)

#print axioms frozenGoal_of_eventual_small_common_prefix

end GoldbachEventualPrefixReceiver
