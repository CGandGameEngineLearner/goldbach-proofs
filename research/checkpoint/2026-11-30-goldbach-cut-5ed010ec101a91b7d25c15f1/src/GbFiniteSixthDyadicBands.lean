import GbFiniteSixthFrequencyReindex

namespace GoldbachFiniteSixthDyadicBands

open OAI.ActualEisensteinCubic GoldbachFiniteSixthFrequencyReindex
open OAI.CompletedGauss (norm_at_least_one)
open UniqueFactorizationMonoid
open scoped Classical BigOperators

local notation "Id" => Ideal O
local notation "J[" t "]" => Ideal.span ({t} : Set O)
local notation "N[" t "]" => (Ideal.absNorm (J[t] : Id) : ℝ)

noncomputable def dyadicResidualCap (X : ℝ) (j : ℕ) : ℝ := min X ((2 : ℝ) ^ (j + 1))

theorem one_le_dyadic_residual_cap (X : ℝ) (hX : 1 ≤ X) (j : ℕ) : 1 ≤ dyadicResidualCap X j :=
  le_min hX (one_le_pow₀ (by norm_num))

theorem dyadic_residual_cap_le (X : ℝ) (j : ℕ) : dyadicResidualCap X j ≤ X := min_le_left _ _

private theorem norm_factor_left_le {c u : O} (hu : u ≠ 0) : N[c] ≤ N[c * u ^ 6] := by
  have h := norm_at_least_one (Ideal.span ({u} : Set O)) (Ideal.span_singleton_eq_bot.not.mpr hu)
  rw [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_pow, map_mul, map_pow,
    Nat.cast_mul, Nat.cast_pow]
  exact le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ h)

set_option maxHeartbeats 1100000 in
/-- Reindex every nonzero frequency, including unit residuals, into finite
dyadic residual bands. Capping each final band's width by X preserves the
upper bound needed for the sixth-root count. -/
theorem finite_sixth_dyadic_reindex (H : Finset O) (X : ℝ) (hX : 1 ≤ X)
    (hH : ∀ h ∈ H, h ≠ 0 ∧ N[h] ≤ X) :
    ∃ (U : ℕ → Finset O) (F : ℕ → O → Finset O),
      (∀ j, ∀ u ∈ U j, u ≠ 0 ∧ (F j u).Nonempty) ∧
      (∀ j, ∀ u ∈ U j, ∀ d ∈ F j u,
        d ≠ 0 ∧ (∀ P : Id, (normalizedFactors J[d]).count P < 6) ∧
          d * u ^ 6 ∈ H ∧ N[d * u ^ 6] ≤ X ∧ dyadicResidualCap X j / 2 ≤ N[d] ∧ N[d] ≤ dyadicResidualCap X j) ∧
      ∀ f : O → ℂ, (∑ h ∈ H, f h) =
        ∑ j ∈ Finset.range (Nat.log 2 ⌊X⌋₊ + 1), ∑ u ∈ U j, ∑ d ∈ F j u, f (d * u ^ 6) := by
  obtain ⟨U₀, F₀, hU₀, hF₀, hEq⟩ := finite_sixth_frequency_reindex H X hH
  let j (d : O) := Nat.log 2 (Ideal.absNorm J[d])
  let D := Finset.range (Nat.log 2 ⌊X⌋₊ + 1)
  let F (k : ℕ) (u : O) := (F₀ u).filter (fun d => j d = k)
  let U (k : ℕ) := U₀.filter (fun u => (F k u).Nonempty)
  have hN (u : O) (hu : u ∈ U₀) (d : O) (hd : d ∈ F₀ u) : N[d] ≤ X :=
    (norm_factor_left_le (hU₀ u hu).1).trans (hF₀ u hu d hd).2.2.2
  refine ⟨U, F, ?_, ?_, ?_⟩
  · intro k u hu
    obtain ⟨h₀, hs⟩ := Finset.mem_filter.mp hu
    exact ⟨(hU₀ u h₀).1, hs⟩
  · intro k u hu d hd
    obtain ⟨h₀, _⟩ := Finset.mem_filter.mp hu
    obtain ⟨hs, hk⟩ := Finset.mem_filter.mp hd
    have hz := (hF₀ u h₀ d hs).1
    have hnorm0 : Ideal.absNorm J[d] ≠ 0 :=
      Ideal.absNorm_eq_zero_iff.not.mpr (Ideal.span_singleton_eq_bot.not.mpr hz)
    have hl : (2 : ℝ) ^ k ≤ N[d] := by
      rw [← hk]
      exact_mod_cast Nat.pow_log_le_self 2 hnorm0
    have hh : N[d] < (2 : ℝ) ^ (k + 1) := by
      rw [← hk]
      exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) (Ideal.absNorm J[d])
    have hLow : dyadicResidualCap X k / 2 ≤ N[d] := by
      calc
        _ ≤ (2 : ℝ) ^ (k + 1) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
        _ = (2 : ℝ) ^ k := by rw [pow_succ, mul_div_cancel_right₀ _ (by norm_num)]
        _ ≤ _ := hl
    have hHigh : N[d] ≤ dyadicResidualCap X k := le_min (hN u h₀ d hs) hh.le
    obtain ⟨hd0, hfree, hhH, hhN⟩ := hF₀ u h₀ d hs
    exact ⟨hd0, hfree, hhH, hhN, hLow, hHigh⟩
  · intro f
    rw [hEq]
    have hj (u : O) (hu : u ∈ U₀) (d : O) (hd : d ∈ F₀ u) : j d ∈ D := by
      apply Finset.mem_range.mpr
      exact Nat.lt_succ_of_le (Nat.log_mono_right (Nat.le_floor (hN u hu d hd)))
    calc
      _ = ∑ u ∈ U₀, ∑ k ∈ D, ∑ d ∈ F k u, f (d * u ^ 6) := by
        exact Finset.sum_congr rfl (fun u hu => (Finset.sum_fiberwise_of_maps_to (hj u hu) _).symm)
      _ = ∑ k ∈ D, ∑ u ∈ U₀, ∑ d ∈ F k u, f (d * u ^ 6) := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro k _
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro u hu hnu
        have he : F k u = ∅ := Finset.not_nonempty_iff_eq_empty.mp
          (fun h => hnu (Finset.mem_filter.mpr ⟨hu, h⟩))
        rw [he, Finset.sum_empty]

#print axioms finite_sixth_dyadic_reindex

end GoldbachFiniteSixthDyadicBands
