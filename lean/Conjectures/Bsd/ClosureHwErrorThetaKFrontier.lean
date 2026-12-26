import Mathlib
import Conjectures.Bsd.ClosureHwRetErrorSignCases
import Conjectures.Bsd.ClosureHwClutchScalarKmono

/- The `e0 -> 0` frontier for error-aware absorption: for each
`k >= 1` the constant angle `theta = pi / (2k)` makes
`ret.error = 0` for every layout with `zeta = 1` and
`ret.k = k`, and nearby angles give
`ret.error <= sqrt 2 * k * |delta|`, so no positive `e0`
works uniformly over angles, and the assembly constant
`1 + 4C/e0 + B + 1/(4e0)` blows up as `e0 -> 0`.  The exact
dichotomy is: either `error >= e0` and
`cover <= layoutError / e0`, or `error < e0` and
`layoutError <= e0 * cover`.  Uniform Budgets is not proved. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

namespace ClosureHwErrorThetaKFrontierAux

lemma error_eq_sqrt {I E : Type} [Fintype I] [Fintype E]
    (L : Layout I E) (θ : Nat.Primes → ℝ) (hζ : L.ret.ζ = 1) :
    L.ret.error L.d θ =
      Real.sqrt (1 + Real.cos (2 * (L.ret.k : ℝ) * θ L.ret.p)) :=
  ((Conjectures.Bsd.ClosureHwRetErrorSignCases L θ).2.2.2.1 hζ).1

lemma cover_nonneg {I E : Type} [Fintype I] [Fintype E]
    (L : Layout I E) (θ : Nat.Primes → ℝ) : 0 ≤ L.cover :=
  (Conjectures.Bsd.ClosureHwClutchScalarKmono.2.1 L θ).1

lemma error_zero_at {I E : Type} [Fintype I] [Fintype E]
    (L : Layout I E) (k : ℕ) (hk : 1 ≤ k)
    (hζ : L.ret.ζ = 1) (hkL : L.ret.k = k) :
    L.ret.error L.d (fun _ => Real.pi / (2 * (k : ℝ))) = 0 ∧
    layoutError L (fun _ => Real.pi / (2 * (k : ℝ))) = 0 := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have harg : 2 * (L.ret.k : ℝ) *
        (fun _ => Real.pi / (2 * (k : ℝ))) L.ret.p = Real.pi := by
    show 2 * (L.ret.k : ℝ) * (Real.pi / (2 * (k : ℝ))) = Real.pi
    rw [hkL]
    field_simp
  have herr : L.ret.error L.d
      (fun _ => Real.pi / (2 * (k : ℝ))) = 0 := by
    rw [error_eq_sqrt L _ hζ, harg, Real.cos_pi]
    norm_num
  refine ⟨herr, ?_⟩
  have hlay : layoutError L (fun _ => Real.pi / (2 * (k : ℝ))) =
      L.ret.error L.d (fun _ => Real.pi / (2 * (k : ℝ))) *
        L.cover := rfl
  rw [hlay, herr]
  norm_num

lemma error_near {I E : Type} [Fintype I] [Fintype E]
    (L : Layout I E) (k : ℕ) (hk : 1 ≤ k) (δ : ℝ)
    (hζ : L.ret.ζ = 1) (hkL : L.ret.k = k) :
    L.ret.error L.d (fun _ => Real.pi / (2 * (k : ℝ)) + δ) ≤
      Real.sqrt 2 * (k : ℝ) * |δ| := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have harg : 2 * (L.ret.k : ℝ) *
        (fun _ => Real.pi / (2 * (k : ℝ)) + δ) L.ret.p =
      Real.pi + 2 * ((k : ℝ) * δ) := by
    show 2 * (L.ret.k : ℝ) * (Real.pi / (2 * (k : ℝ)) + δ) =
      Real.pi + 2 * ((k : ℝ) * δ)
    rw [hkL]
    field_simp
  have hcos : Real.cos (2 * (L.ret.k : ℝ) *
        (fun _ => Real.pi / (2 * (k : ℝ)) + δ) L.ret.p) =
      -Real.cos (2 * ((k : ℝ) * δ)) := by
    rw [harg, show Real.pi + 2 * ((k : ℝ) * δ) =
      2 * ((k : ℝ) * δ) + Real.pi by ring, Real.cos_add_pi]
  have hsin_sq : 1 - Real.cos (2 * ((k : ℝ) * δ)) =
      2 * (Real.sin ((k : ℝ) * δ)) ^ 2 := by
    have h1 := Real.cos_two_mul ((k : ℝ) * δ)
    have h2 := Real.sin_sq ((k : ℝ) * δ)
    linarith only [h1, h2]
  have hbound_sq : (Real.sqrt (1 + Real.cos (2 * (L.ret.k : ℝ) *
        (fun _ => Real.pi / (2 * (k : ℝ)) + δ) L.ret.p))) ^ 2 ≤
      (Real.sqrt 2 * (k : ℝ) * |δ|) ^ 2 := by
    rw [hcos]
    have harg_nonneg : (0 : ℝ) ≤ 1 - Real.cos (2 * ((k : ℝ) * δ)) := by
      have h := Real.cos_le_one (2 * ((k : ℝ) * δ))
      linarith only [h]
    rw [show (1 : ℝ) + -Real.cos (2 * ((k : ℝ) * δ)) =
        1 - Real.cos (2 * ((k : ℝ) * δ)) by ring,
      Real.sq_sqrt harg_nonneg, hsin_sq]
    have hsin_le : |Real.sin ((k : ℝ) * δ)| ≤ |(k : ℝ) * δ| :=
      Real.abs_sin_le_abs
    have hsin_sq_le : (Real.sin ((k : ℝ) * δ)) ^ 2 ≤
        ((k : ℝ) * δ) ^ 2 := by
      exact sq_le_sq.mpr hsin_le
    have hsqrt2_sq : (Real.sqrt 2) ^ 2 = 2 :=
      Real.sq_sqrt (by norm_num)
    have hrhs_eq : (Real.sqrt 2 * (k : ℝ) * |δ|) ^ 2 =
        2 * ((k : ℝ) * δ) ^ 2 := by
      rw [mul_pow, mul_pow, hsqrt2_sq, sq_abs]
      ring
    rw [hrhs_eq]
    linarith only [hsin_sq_le]
  have hrhs_nonneg : (0 : ℝ) ≤ Real.sqrt 2 * (k : ℝ) * |δ| := by
    positivity
  rw [error_eq_sqrt L _ hζ]
  exact le_trans (le_abs_self _) (abs_le_of_sq_le_sq hbound_sq hrhs_nonneg)

lemma dichotomy {I E : Type} [Fintype I] [Fintype E]
    (L : Layout I E) (θ : Nat.Primes → ℝ) (e0 : ℝ) (he0 : 0 < e0) :
    (e0 ≤ L.ret.error L.d θ ∧
      L.cover ≤ layoutError L θ / e0) ∨
    (L.ret.error L.d θ < e0 ∧
      layoutError L θ ≤ e0 * L.cover) := by
  have hcover := cover_nonneg L θ
  have hlay : layoutError L θ = L.ret.error L.d θ * L.cover := rfl
  by_cases h : e0 ≤ L.ret.error L.d θ
  · left
    refine ⟨h, ?_⟩
    rw [le_div_iff₀ he0, hlay]
    have hmul := mul_le_mul_of_nonneg_right h hcover
    have heq : L.cover * e0 = e0 * L.cover := by ring
    linarith only [hmul, heq]
  · right
    have hlt : L.ret.error L.d θ < e0 := lt_of_not_ge h
    refine ⟨hlt, ?_⟩
    rw [hlay]
    exact mul_le_mul_of_nonneg_right hlt.le hcover

lemma k_blowup (C B M : ℝ) (hC : 0 < C) :
    ∃ e0 : ℝ, 0 < e0 ∧ e0 ≤ 1 ∧
      M < 1 + 4 * C / e0 + B + 1 / (4 * e0) := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((|M| + |B| + 1) / (4 * C))
  refine ⟨1 / ((N : ℝ) + 1), by positivity, ?_, ?_⟩
  · rw [div_le_one (by positivity : (0 : ℝ) < N + 1)]
    have hN_nonneg : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    linarith only [hN_nonneg]
  · have hN_pos : (0 : ℝ) < (N : ℝ) + 1 := by
      have h : (0 : ℝ) ≤ N := Nat.cast_nonneg _
      linarith only [h]
    have hdiv : 4 * C / (1 / ((N : ℝ) + 1)) =
        4 * C * ((N : ℝ) + 1) := by
      field_simp
    have hN' : (|M| + |B| + 1) / (4 * C) < (N : ℝ) := hN
    have hmul : |M| + |B| + 1 < 4 * C * (N : ℝ) := by
      have h := mul_lt_mul_of_pos_right hN'
        (show (0 : ℝ) < 4 * C by linarith only [hC])
      have heq : (|M| + |B| + 1) / (4 * C) * (4 * C) =
          |M| + |B| + 1 := by field_simp
      linarith only [h, heq]
    have hpos_term : (0 : ℝ) < 1 / (4 * (1 / ((N : ℝ) + 1))) := by
      positivity
    have hM_le : M ≤ |M| := le_abs_self M
    have hB_ge : -|B| ≤ B := neg_abs_le B
    rw [hdiv]
    nlinarith only [hmul, hpos_term, hM_le, hB_ge, hC]

end ClosureHwErrorThetaKFrontierAux

open ClosureHwErrorThetaKFrontierAux in
theorem Conjectures.Bsd.ClosureHwErrorThetaKFrontier : (∀ (k : ℕ), 1 ≤ k → ∀ {I E : Type} [Fintype I] [Fintype E] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.ret.ζ = 1 → L.ret.k = k → L.ret.error L.d (fun _ => Real.pi / (2 * (k : ℝ))) = 0 ∧ Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutError L (fun _ => Real.pi / (2 * (k : ℝ))) = 0) ∧ (∀ (k : ℕ), 1 ≤ k → ∀ δ : ℝ, ∀ {I E : Type} [Fintype I] [Fintype E] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.ret.ζ = 1 → L.ret.k = k → L.ret.error L.d (fun _ => Real.pi / (2 * (k : ℝ)) + δ) ≤ Real.sqrt 2 * (k : ℝ) * |δ|) ∧ (∀ {I E : Type} [Fintype I] [Fintype E] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), ∀ (θ : Nat.Primes → ℝ) (e0 : ℝ), 0 < e0 → (e0 ≤ L.ret.error L.d θ ∧ L.cover ≤ Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutError L θ / e0) ∨ (L.ret.error L.d θ < e0 ∧ Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutError L θ ≤ e0 * L.cover)) ∧ (∀ (C B M : ℝ), 0 < C → ∃ e0 : ℝ, 0 < e0 ∧ e0 ≤ 1 ∧ M < 1 + 4 * C / e0 + B + 1 / (4 * e0)) ∧ (∀ (k : ℕ), 1 ≤ k → ∀ (ε : ℝ), 0 < ε → ∃ δ : ℝ, δ ≠ 0 ∧ ∀ {I E : Type} [Fintype I] [Fintype E] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.ret.ζ = 1 → L.ret.k = k → L.ret.error L.d (fun _ => Real.pi / (2 * (k : ℝ)) + δ) < ε) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k hk I E _ _ L hζ hkL
    exact error_zero_at L k hk hζ hkL
  · intro k hk δ I E _ _ L hζ hkL
    exact error_near L k hk δ hζ hkL
  · intro I E _ _ L θ e0 he0
    exact dichotomy L θ e0 he0
  · intro C B M hC
    exact k_blowup C B M hC
  · intro k hk ε hε
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
    refine ⟨ε / (2 * (Real.sqrt 2 * (k : ℝ) + 1)), ?_, ?_⟩
    · have hden : (0 : ℝ) < 2 * (Real.sqrt 2 * (k : ℝ) + 1) := by
        have hsqrt : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
        positivity
      exact ne_of_gt (div_pos hε hden)
    · intro I E _ _ L hζ hkL
      have hbound := error_near L k hk
        (ε / (2 * (Real.sqrt 2 * (k : ℝ) + 1))) hζ hkL
      have hδ_pos : (0 : ℝ) <
          ε / (2 * (Real.sqrt 2 * (k : ℝ) + 1)) := by
        apply div_pos hε
        have hsqrt : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
        positivity
      rw [abs_of_pos hδ_pos] at hbound
      refine lt_of_le_of_lt hbound ?_
      have hsqrt : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
      have hden_pos : (0 : ℝ) < 2 * (Real.sqrt 2 * (k : ℝ) + 1) := by
        positivity
      have heq : Real.sqrt 2 * (k : ℝ) *
            (ε / (2 * (Real.sqrt 2 * (k : ℝ) + 1))) =
          (Real.sqrt 2 * (k : ℝ) * ε) /
            (2 * (Real.sqrt 2 * (k : ℝ) + 1)) := by ring
      rw [heq, div_lt_iff₀ hden_pos]
      nlinarith only [hε, hk_pos, hsqrt,
        mul_nonneg hε.le (mul_nonneg hsqrt hk_pos.le)]
