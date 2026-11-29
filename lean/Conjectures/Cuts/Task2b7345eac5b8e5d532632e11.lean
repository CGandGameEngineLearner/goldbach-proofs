import Mathlib

open scoped BigOperators

/-!
# Premise 1/2 of the cut of L-goldbach-cut-60d73a38c5100bdb4257a489

The bound is uniform and elementary.  For a prime `p`, `x7 = p ^ 2` and `x11 ≤ x7 * x5 = p ^ 3`,
so the von Mangoldt exponential sum at any frequency has norm at most
`x11 * log (p ^ 3) ≤ p ^ 3 * 3 log p`.  Since `x2 > 0`, eventually `3 log p ≤ p ^ (4 x2)`, and
then `p ^ 3 * p ^ (4 x2) = (p ^ 4) ^ (3 / 4 + x2)`.  The coprimality of the numerator is not
needed, and the existential cutoff `x4` is `N ^ 4` for a threshold `N` on `p`.

The absolute-value estimate `norm_mangoldt_exp_sum_range_le` and the `rpow` bookkeeping are
adapted from the fleet proof of `Conjectures.Cuts.Task755daf58142e74dd8830382a` (worker w230).
-/

namespace Conjectures.Cuts.Task2b7345eac5b8e5d532632e11_aux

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

lemma three_log_le_rpow (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ p : ℕ, N ≤ p → 3 * Real.log (p : ℝ) ≤ (p : ℝ) ^ (4 * ε) := by
  have h2 : (0 : ℝ) < 2 * ε := by linarith
  have htend : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (2 * ε)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop h2).comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp htend (3 / (2 * ε))
  refine ⟨max N 1, fun p hp => ?_⟩
  have hp1 : 1 ≤ p := le_trans (le_max_right N 1) hp
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp1
  have hrpow : 3 / (2 * ε) ≤ (p : ℝ) ^ (2 * ε) := hN p (le_trans (le_max_left N 1) hp)
  have hrpow0 : (0 : ℝ) ≤ (p : ℝ) ^ (2 * ε) := Real.rpow_nonneg hp0 _
  have hlog : Real.log (p : ℝ) ≤ (p : ℝ) ^ (2 * ε) / (2 * ε) :=
    Real.log_le_rpow_div hp0 h2
  have h3 : 3 * Real.log (p : ℝ) ≤ 3 * ((p : ℝ) ^ (2 * ε) / (2 * ε)) := by linarith
  have h4 : 3 * ((p : ℝ) ^ (2 * ε) / (2 * ε)) = (p : ℝ) ^ (2 * ε) * (3 / (2 * ε)) := by ring
  have h5 : (p : ℝ) ^ (2 * ε) * (3 / (2 * ε)) ≤ (p : ℝ) ^ (2 * ε) * (p : ℝ) ^ (2 * ε) :=
    mul_le_mul_of_nonneg_left hrpow hrpow0
  have h6 : (p : ℝ) ^ (2 * ε) * (p : ℝ) ^ (2 * ε) = (p : ℝ) ^ (4 * ε) := by
    rw [← Real.rpow_add hppos, show 2 * ε + 2 * ε = 4 * ε by ring]
  linarith

lemma rpow_four_three_quarters_add (p : ℝ) (hp : 0 ≤ p) (hppos : 0 < p) (ε : ℝ) :
    (p ^ (4 : ℕ)) ^ ((3 / 4 : ℝ) + ε) = p ^ (3 : ℕ) * p ^ (4 * ε) := by
  have h2 : ((4 : ℕ) : ℝ) * ((3 / 4 : ℝ) + ε) = 3 + 4 * ε := by push_cast; ring
  have h4 : p ^ (4 : ℕ) = p ^ ((4 : ℕ) : ℝ) := (Real.rpow_natCast p 4).symm
  have h3 : p ^ (3 : ℕ) = p ^ ((3 : ℕ) : ℝ) := (Real.rpow_natCast p 3).symm
  calc (p ^ (4 : ℕ)) ^ ((3 / 4 : ℝ) + ε)
      = (p ^ ((4 : ℕ) : ℝ)) ^ ((3 / 4 : ℝ) + ε) := by rw [h4]
    _ = p ^ (((4 : ℕ) : ℝ) * ((3 / 4 : ℝ) + ε)) :=
        (Real.rpow_mul hp ((4 : ℕ) : ℝ) ((3 / 4 : ℝ) + ε)).symm
    _ = p ^ ((3 : ℝ) + 4 * ε) := by
        rw [h2, show (3 : ℝ) + 4 * ε = 3 + 4 * ε from rfl]
    _ = p ^ (3 : ℝ) * p ^ (4 * ε) := Real.rpow_add hppos 3 (4 * ε)
    _ = p ^ ((3 : ℕ) : ℝ) * p ^ (4 * ε) := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num]
    _ = p ^ (3 : ℕ) * p ^ (4 * ε) := by rw [h3]

end Conjectures.Cuts.Task2b7345eac5b8e5d532632e11_aux

open Conjectures.Cuts.Task2b7345eac5b8e5d532632e11_aux

theorem Conjectures.Cuts.Task2b7345eac5b8e5d532632e11 :
    have x1 : ℕ → ℝ → ℂ := fun (x1 : ℕ) (x2 : ℝ) => ∑ x3 ∈ Finset.range x1, ↑(ArithmeticFunction.vonMangoldt x3) * Complex.exp (↑((2 : ℝ) * Real.pi * ↑x3 * x2) * Complex.I); ∀ (x2 : ℝ),   (0 : ℝ) < x2 →     ∃ (x4 : ℕ),       ∀ (x5 : ℕ),         Nat.Prime x5 →           have x7 : ℕ := x5 ^ (2 : ℕ);           x4 ≤ x7 ^ (2 : ℕ) → ∀ (x9 : ℤ), x9.natAbs.Coprime x7 → ∀ (x11 : ℕ), x7 < x11 → x11 ≤ x7 * x5 → ‖x1 x11 (↑x9 / ↑x7)‖ ≤ ↑(x7 ^ (2 : ℕ)) ^ ((3 / 4 : ℝ) + x2) := by
  intro x1 x2 hx2
  obtain ⟨N, hN⟩ := three_log_le_rpow x2 hx2
  refine ⟨N ^ 4, ?_⟩
  intro x5 hp
  intro x7
  intro hcut x9 _ x11 _ hx11
  have hp2 : 2 ≤ x5 := hp.two_le
  have hp1 : 1 ≤ x5 := by omega
  have hp1r : (1 : ℝ) ≤ (x5 : ℝ) := by exact_mod_cast hp1
  have hp0r : (0 : ℝ) ≤ (x5 : ℝ) := by positivity
  have hx7 : x7 = x5 ^ 2 := rfl
  have hx7r : (x7 : ℝ) = (x5 : ℝ) ^ 2 := by rw [hx7, Nat.cast_pow]
  have hN5 : N ≤ x5 := by
    have h4 : x7 ^ 2 = x5 ^ 4 := by rw [hx7, ← pow_mul]
    rw [h4] at hcut
    exact (Nat.pow_le_pow_iff_left (by norm_num)).mp hcut
  have hlog3 : 3 * Real.log (x5 : ℝ) ≤ (x5 : ℝ) ^ (4 * x2) := hN x5 hN5
  -- the upper bound `M` for `x11`
  have hx11le : x11 ≤ x7 * x5 := hx11
  have hM1 : 1 ≤ ((x7 * x5 : ℕ) : ℝ) := by
    have h1 : 1 ≤ x7 * x5 := by
      rw [hx7, ← pow_succ]
      exact Nat.one_le_pow 3 x5 (by omega)
    exact_mod_cast h1
  have hMr : ((x7 * x5 : ℕ) : ℝ) = (x5 : ℝ) ^ 3 := by
    have h3 : x7 * x5 = x5 ^ 3 := by rw [hx7, ← pow_succ]
    rw [h3, Nat.cast_pow]
  have hbound := norm_mangoldt_exp_sum_range_le x11 ((x7 * x5 : ℕ) : ℝ) hM1
    (by exact_mod_cast hx11le) ((x9 : ℝ) / (x7 : ℝ))
  have hlogM : Real.log ((x7 * x5 : ℕ) : ℝ) = 3 * Real.log (x5 : ℝ) := by
    rw [hMr, Real.log_pow]
    push_cast
    ring
  have hlogM0 : 0 ≤ Real.log ((x7 * x5 : ℕ) : ℝ) := Real.log_nonneg hM1
  have hfour : (↑(x7 ^ (2 : ℕ)) : ℝ) = (x5 : ℝ) ^ 4 := by
    have h4 : x7 ^ 2 = x5 ^ 4 := by rw [hx7, ← pow_mul]
    rw [h4, Nat.cast_pow]
  calc ‖x1 x11 (↑x9 / ↑x7)‖ ≤ (x11 : ℝ) * Real.log ((x7 * x5 : ℕ) : ℝ) := hbound
    _ ≤ ((x7 * x5 : ℕ) : ℝ) * Real.log ((x7 * x5 : ℕ) : ℝ) := by
        exact mul_le_mul (by exact_mod_cast hx11le) (le_refl _) hlogM0 (by positivity)
    _ = (x5 : ℝ) ^ 3 * (3 * Real.log (x5 : ℝ)) := by rw [hlogM, hMr]
    _ ≤ (x5 : ℝ) ^ 3 * (x5 : ℝ) ^ (4 * x2) := by
        exact mul_le_mul_of_nonneg_left hlog3 (by positivity)
    _ = ((x5 : ℝ) ^ 4) ^ ((3 / 4 : ℝ) + x2) :=
        (rpow_four_three_quarters_add (x5 : ℝ) hp0r (by linarith) x2).symm
    _ = (↑(x7 ^ (2 : ℕ)) : ℝ) ^ ((3 / 4 : ℝ) + x2) := by rw [hfour]
