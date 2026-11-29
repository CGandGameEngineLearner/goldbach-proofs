import Mathlib

open scoped BigOperators

/-!
# Large exponent regime of the prime-square denominator cut

The bound is uniform and elementary.  For a prime `p`, `x7 = p ^ 2`, and the hypotheses give
`p ^ 3 = x7 * x5 < x11 ≤ x7 ^ 2 = p ^ 4`, so the von Mangoldt exponential sum at any frequency
has norm at most `x11 * log (p ^ 4) ≤ p ^ 4 * 4 log p`.  Since `x2 > 1 / 4`, the exponent
`ε = 4 x2 - 1` is positive, so eventually `4 log p ≤ p ^ ε`, and then
`p ^ 4 * p ^ (4 x2 - 1) = p ^ (3 + 4 x2) = (p ^ 4) ^ (3 / 4 + x2)`.  The coprimality of the
numerator is not needed, and the existential cutoff `x4` is `N ^ 4` for a threshold `N` on `p`.

Adapted from the fleet proof of `Conjectures.Cuts.Task2b7345eac5b8e5d532632e11` (worker w259),
which itself is adapted from `Conjectures.Cuts.Task755daf58142e74dd8830382a` (worker w230).
-/

namespace Conjectures.Cuts.Task4408fc5d5e2282c736cf83f3_aux

lemma norm_mangoldt_exp_sum_range_le (N : ℕ) (M : ℝ) (hM : 1 ≤ M) (hN : (N : ℝ) ≤ M) (θ : ℝ) :
    ‖∑ n ∈ Finset.range N, (↑(ArithmeticFunction.vonMangoldt n) : ℂ) *
      Complex.exp (↑((2 : ℝ) * Real.pi * ↑n * θ) * Complex.I)‖ ≤ (N : ℝ) * Real.log M := by
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ n ∈ Finset.range N,
      ‖(↑(ArithmeticFunction.vonMangoldt n) : ℂ) *
        Complex.exp (↑((2 : ℝ) * Real.pi * ↑n * θ) * Complex.I)‖ ≤ Real.log M := by
    intro n hn
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hnM : (n : ℝ) ≤ M := le_trans (by exact_mod_cast (Finset.mem_range.mp hn).le) hN
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · have h0 : ArithmeticFunction.vonMangoldt 0 = 0 :=
        le_antisymm (by simpa using ArithmeticFunction.vonMangoldt_le_log)
          ArithmeticFunction.vonMangoldt_nonneg
      rw [h0]
      exact Real.log_nonneg hM
    · exact ArithmeticFunction.vonMangoldt_le_log.trans
        (Real.log_le_log (by positivity) hnM)
  calc ∑ n ∈ Finset.range N,
        ‖(↑(ArithmeticFunction.vonMangoldt n) : ℂ) *
          Complex.exp (↑((2 : ℝ) * Real.pi * ↑n * θ) * Complex.I)‖
      ≤ ∑ _n ∈ Finset.range N, Real.log M := Finset.sum_le_sum hterm
    _ = (N : ℝ) * Real.log M := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range]

lemma four_log_le_rpow (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ p : ℕ, N ≤ p → 4 * Real.log (p : ℝ) ≤ (p : ℝ) ^ ε := by
  have h2 : (0 : ℝ) < ε / 2 := by linarith
  have htend : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (ε / 2)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop h2).comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp htend (4 / (ε / 2))
  refine ⟨max N 1, fun p hp => ?_⟩
  have hp1 : 1 ≤ p := le_trans (le_max_right N 1) hp
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp1
  have hrpow : 4 / (ε / 2) ≤ (p : ℝ) ^ (ε / 2) := hN p (le_trans (le_max_left N 1) hp)
  have hrpow0 : (0 : ℝ) ≤ (p : ℝ) ^ (ε / 2) := Real.rpow_nonneg hp0 _
  have hlog : Real.log (p : ℝ) ≤ (p : ℝ) ^ (ε / 2) / (ε / 2) :=
    Real.log_le_rpow_div hp0 h2
  have h3 : 4 * Real.log (p : ℝ) ≤ 4 * ((p : ℝ) ^ (ε / 2) / (ε / 2)) := by linarith
  have h4 : 4 * ((p : ℝ) ^ (ε / 2) / (ε / 2)) = (p : ℝ) ^ (ε / 2) * (4 / (ε / 2)) := by ring
  have h5 : (p : ℝ) ^ (ε / 2) * (4 / (ε / 2)) ≤ (p : ℝ) ^ (ε / 2) * (p : ℝ) ^ (ε / 2) :=
    mul_le_mul_of_nonneg_left hrpow hrpow0
  have h6 : (p : ℝ) ^ (ε / 2) * (p : ℝ) ^ (ε / 2) = (p : ℝ) ^ ε := by
    rw [← Real.rpow_add hppos, show ε / 2 + ε / 2 = ε by ring]
  linarith

lemma rpow_four_three_quarters_add (p : ℝ) (hp : 0 ≤ p) (hppos : 0 < p) (x2 : ℝ) :
    (p ^ (4 : ℕ)) ^ ((3 / 4 : ℝ) + x2) = p ^ (4 : ℕ) * p ^ (4 * x2 - 1) := by
  have hL : (p ^ (4 : ℕ)) ^ ((3 / 4 : ℝ) + x2) = p ^ ((3 : ℝ) + 4 * x2) := by
    have h4 : p ^ (4 : ℕ) = p ^ ((4 : ℕ) : ℝ) := (Real.rpow_natCast p 4).symm
    calc (p ^ (4 : ℕ)) ^ ((3 / 4 : ℝ) + x2)
        = (p ^ ((4 : ℕ) : ℝ)) ^ ((3 / 4 : ℝ) + x2) := by rw [h4]
      _ = p ^ (((4 : ℕ) : ℝ) * ((3 / 4 : ℝ) + x2)) :=
          (Real.rpow_mul hp ((4 : ℕ) : ℝ) ((3 / 4 : ℝ) + x2)).symm
      _ = p ^ ((3 : ℝ) + 4 * x2) := by
          have : ((4 : ℕ) : ℝ) * ((3 / 4 : ℝ) + x2) = 3 + 4 * x2 := by push_cast; ring
          rw [this]
  have hR : p ^ (4 : ℕ) * p ^ (4 * x2 - 1) = p ^ ((3 : ℝ) + 4 * x2) := by
    have h4 : p ^ (4 : ℕ) = p ^ ((4 : ℕ) : ℝ) := (Real.rpow_natCast p 4).symm
    calc p ^ (4 : ℕ) * p ^ (4 * x2 - 1)
        = p ^ ((4 : ℕ) : ℝ) * p ^ (4 * x2 - 1) := by rw [h4]
      _ = p ^ (((4 : ℕ) : ℝ) + (4 * x2 - 1)) := (Real.rpow_add hppos _ _).symm
      _ = p ^ ((3 : ℝ) + 4 * x2) := by
          have : ((4 : ℕ) : ℝ) + (4 * x2 - 1) = 3 + 4 * x2 := by push_cast; ring
          rw [this]
  rw [hL, hR]

end Conjectures.Cuts.Task4408fc5d5e2282c736cf83f3_aux

open Conjectures.Cuts.Task4408fc5d5e2282c736cf83f3_aux

theorem Conjectures.Cuts.Task4408fc5d5e2282c736cf83f3 :
    have x1 : ℕ → ℝ → ℂ := fun (x1 : ℕ) (x2 : ℝ) => ∑ x3 ∈ Finset.range x1, ↑(ArithmeticFunction.vonMangoldt x3) * Complex.exp (↑((2 : ℝ) * Real.pi * ↑x3 * x2) * Complex.I); ∀ (x2 : ℝ),   (1 / 4 : ℝ) < x2 →     ∃ (x4 : ℕ),       ∀ (x5 : ℕ),         Nat.Prime x5 →           have x7 : ℕ := x5 ^ (2 : ℕ);           x4 ≤ x7 ^ (2 : ℕ) → ∀ (x9 : ℤ), x9.natAbs.Coprime x7 → ∀ (x11 : ℕ), x7 * x5 < x11 → x11 ≤ x7 ^ (2 : ℕ) → ‖x1 x11 (↑x9 / ↑x7)‖ ≤ ↑(x7 ^ (2 : ℕ)) ^ ((3 / 4 : ℝ) + x2) := by
  intro x1 x2 hx2
  have hε : (0 : ℝ) < 4 * x2 - 1 := by linarith
  obtain ⟨N, hN⟩ := four_log_le_rpow (4 * x2 - 1) hε
  refine ⟨N ^ 4, ?_⟩
  intro x5 hp
  intro x7
  intro hcut x9 _ x11 _ hx11
  have hp2 : 2 ≤ x5 := hp.two_le
  have hp1 : 1 ≤ x5 := by omega
  have hp0r : (0 : ℝ) ≤ (x5 : ℝ) := by positivity
  have hpposr : (0 : ℝ) < (x5 : ℝ) := by exact_mod_cast hp1
  have hx7 : x7 = x5 ^ 2 := rfl
  have hN5 : N ≤ x5 := by
    have h4 : x7 ^ 2 = x5 ^ 4 := by rw [hx7, ← pow_mul]
    rw [h4] at hcut
    exact (Nat.pow_le_pow_iff_left (by norm_num)).mp hcut
  have hlog4 : 4 * Real.log (x5 : ℝ) ≤ (x5 : ℝ) ^ (4 * x2 - 1) := hN x5 hN5
  have hM1 : 1 ≤ ((x7 ^ (2 : ℕ) : ℕ) : ℝ) := by
    have h1 : 1 ≤ x7 ^ 2 := by
      have h4 : x7 ^ 2 = x5 ^ 4 := by rw [hx7, ← pow_mul]
      rw [h4]
      exact Nat.one_le_pow 4 x5 (by omega)
    exact_mod_cast h1
  have hMr : ((x7 ^ (2 : ℕ) : ℕ) : ℝ) = (x5 : ℝ) ^ 4 := by
    have h4 : x7 ^ 2 = x5 ^ 4 := by rw [hx7, ← pow_mul]
    rw [h4, Nat.cast_pow]
  have hbound := norm_mangoldt_exp_sum_range_le x11 ((x7 ^ (2 : ℕ) : ℕ) : ℝ) hM1
    (by exact_mod_cast hx11) ((x9 : ℝ) / (x7 : ℝ))
  have hlogM : Real.log ((x7 ^ (2 : ℕ) : ℕ) : ℝ) = 4 * Real.log (x5 : ℝ) := by
    rw [hMr, Real.log_pow]
    push_cast
    ring
  have hlogM0 : 0 ≤ Real.log ((x7 ^ (2 : ℕ) : ℕ) : ℝ) := Real.log_nonneg hM1
  calc ‖x1 x11 (↑x9 / ↑x7)‖ ≤ (x11 : ℝ) * Real.log ((x7 ^ (2 : ℕ) : ℕ) : ℝ) := hbound
    _ ≤ ((x7 ^ (2 : ℕ) : ℕ) : ℝ) * Real.log ((x7 ^ (2 : ℕ) : ℕ) : ℝ) := by
        exact mul_le_mul (by exact_mod_cast hx11) (le_refl _) hlogM0 (by positivity)
    _ = (x5 : ℝ) ^ 4 * (4 * Real.log (x5 : ℝ)) := by rw [hlogM, hMr]
    _ ≤ (x5 : ℝ) ^ 4 * (x5 : ℝ) ^ (4 * x2 - 1) := by
        exact mul_le_mul_of_nonneg_left hlog4 (by positivity)
    _ = ((x5 : ℝ) ^ 4) ^ ((3 / 4 : ℝ) + x2) :=
        (rpow_four_three_quarters_add (x5 : ℝ) hp0r hpposr x2).symm
    _ = (↑(x7 ^ (2 : ℕ)) : ℝ) ^ ((3 / 4 : ℝ) + x2) := by rw [hMr]
