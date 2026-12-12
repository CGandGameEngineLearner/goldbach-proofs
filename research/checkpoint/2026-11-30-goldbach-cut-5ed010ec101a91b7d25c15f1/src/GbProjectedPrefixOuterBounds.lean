import GbActualAllProjectedKeys
import GbActualPrefixHeightTwist
import GbFiniteDualScaleFacts
import GbEventualPrefixReceiver
import GbPoissonTwoColumnSeparation

namespace GoldbachProjectedPrefixOuterBounds

open OAI OAI.ActualEisensteinCubic OAI.CanonicalRowCompletion
open GoldbachActualPrefixHeightTwist GoldbachCommonPoissonAggregation GoldbachIntegratedFourierBudget
open GoldbachEventualPrefixReceiver
open GoldbachPoissonTwoColumnSeparation
open OAI.EisensteinSchwartzPoisson (paperRadialFourier)
open OAI.FourierBridge (logPhase)
open MeasureTheory
open scoped BigOperators SchwartzMap

local notation "Id" => Ideal O
local notation "N[" I "]" => (Ideal.absNorm (I : Id) : ℝ)
local notation "J[" a "]" => Ideal.span ({a} : Set O)

theorem ray_pair_height_sum {ι κ : Type*} (S : Finset ι) (T : Finset κ)
    (value : ι → κ → ℂ) (A θ η : ℝ) (degree : ℕ) (hA : 0 ≤ A)
    (h : ∀ p ∈ S, ∀ q ∈ T,
      ‖value p q‖ ≤ A * heightDensity (2 * degree) η *
        ((1 + ‖-η + θ‖) ^ degree * (1 + ‖η + θ‖) ^ degree)) :
    ‖∑ p ∈ S, ∑ q ∈ T, value p q‖ ≤
      ((S.card : ℝ) * T.card * A * (1 + ‖θ‖) ^ (2 * degree)) *
        ((1 + ‖η‖) ^ (2 * degree) * heightDensity (2 * degree) η) := by
  have hb (p : ι) (hp : p ∈ S) (q : κ) (hq : q ∈ T) :
      ‖value p q‖ ≤ A * heightDensity (2 * degree) η *
        ((1 + ‖η‖) ^ (2 * degree) * (1 + ‖θ‖) ^ (2 * degree)) :=
    (h p hp q hq).trans
      (mul_le_mul_of_nonneg_left (pair_height_polynomial η θ degree)
        (mul_nonneg hA (heightDensity_nonneg _ _)))
  calc
    _ ≤ ∑ p ∈ S, ∑ q ∈ T, ‖value p q‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ ∑ _p ∈ S, ∑ _q ∈ T, A * heightDensity (2 * degree) η *
        ((1 + ‖η‖) ^ (2 * degree) * (1 + ‖θ‖) ^ (2 * degree)) :=
      Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq => hb p hp q hq
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring

theorem eventually_source_mask_cap (E : O) (Dm : ℝ) :
    ∃ Z₀ : ℝ, 1 < Z₀ ∧ ∀ (Z r : ℝ), Z₀ ≤ Z →
      r ≤ 23 / 10000 → ∀ m : O, N[J[m]] ≤ Dm * Z ^ r →
      N[J[m * E]] ≤ Z ^ (1 / 100 : ℝ) := by
  obtain ⟨Z₀, h₀, hZ₀⟩ :=
    eventually_constant_le_small_power (Dm * N[J[E]]) (1 / 200) (by norm_num)
  refine ⟨Z₀, h₀, ?_⟩
  intro Z r hZ hr m hm
  have h₁ : 1 < Z := h₀.trans_le hZ
  have hz := zero_lt_one.trans h₁
  rw [← Ideal.span_singleton_mul_span_singleton, map_mul, Nat.cast_mul]
  calc
    _ ≤ Dm * Z ^ r * N[J[E]] := mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg _)
    _ = Dm * N[J[E]] * Z ^ r := by ring
    _ ≤ Z ^ (1 / 200 : ℝ) * Z ^ r := mul_le_mul_of_nonneg_right (hZ₀ Z hZ) (by positivity)
    _ ≤ _ := by
      rw [← Real.rpow_add hz]
      exact Real.rpow_le_rpow_of_exponent_le h₁.le (by linarith only [hr])

theorem eventually_normalized_unit_vanish (a : ℝ) (ha : 0 < a) :
    ∃ Z₀ : ℝ, 1 < Z₀ ∧ ∀ (Z y : ℝ), Z₀ ≤ Z → 199 / 200 ≤ y →
      ∀ (W : ℝ → ℂ) (b : ℝ), Function.support W ⊆ Set.Icc a b → W (1 / Z ^ y) = 0 := by
  obtain ⟨Z₀, h₀, hZ₀⟩ := eventually_constant_le_small_power (1 / a) (1 / 2) (by norm_num)
  refine ⟨Z₀, h₀, ?_⟩
  intro Z y hZ hy W b hs
  have h₁ : 1 < Z := h₀.trans_le hZ
  have hY : 1 / a < Z ^ y :=
    (hZ₀ Z hZ).trans_lt (Real.rpow_lt_rpow_of_exponent_lt h₁ (by linarith only [hy]))
  by_contra hne
  have h := (hs hne).1
  have hY₀ : 0 < Z ^ y := Real.rpow_pos_of_pos (zero_lt_one.trans h₁) _
  have h' := (div_lt_iff₀ ha).mp hY
  have h'' := (le_div_iff₀ hY₀).mp h
  exact (not_lt_of_ge h'') (by simpa only [mul_comm] using h')

theorem reciprocal_columns_separation_density (Φ : 𝓢(ℝ, ℂ)) (a b : ℝ) (degree : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 0 < R → ∃ ψ : 𝓢(ℝ, ℂ),
      (∀ x y : ℝ, 0 < x → 0 < y → |Real.log x| ≤ max |Real.log a| |Real.log b| →
        |Real.log y| ≤ max |Real.log a| |Real.log b| →
        paperRadialFourier Φ (R / (x * y)) = ∫ η : ℝ,
          (logPhase η (-Real.log x) * logPhase η (-Real.log y)) * ψ η) ∧
      (∀ η : ℝ, ‖ψ η‖ ≤ C * heightDensity degree η) := by
  let A := max |Real.log a| |Real.log b|
  have hA : 0 ≤ A := (abs_nonneg _).trans (le_max_left _ _)
  obtain ⟨C, hC, h⟩ := reciprocal_columns_separation Φ A hA (degree + 2)
  refine ⟨C + 1, by linarith, ?_⟩
  intro R hR
  obtain ⟨ψ, hEq, _, _, hB⟩ := h R hR
  refine ⟨ψ, hEq, ?_⟩
  intro η
  rw [heightDensity, ← div_eq_mul_inv]
  apply (le_div_iff₀ (by positivity : 0 < (1 + ‖η‖) ^ (degree + 2))).mpr
  rw [mul_comm]
  exact (hB η).trans (le_add_of_nonneg_right zero_le_one)

#print axioms ray_pair_height_sum
#print axioms eventually_source_mask_cap
#print axioms eventually_normalized_unit_vanish
#print axioms reciprocal_columns_separation_density

end GoldbachProjectedPrefixOuterBounds
