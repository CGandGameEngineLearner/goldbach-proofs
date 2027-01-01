import Mathlib
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Goldbach.ZetaZeroCountExplicit

-- Prime-counting error project. Strict coefficient bound under RH.

/-!
# Real-endpoint Perron formula with the power weight

Modified from the Apache-2.0 source RhSchoenfeldPsi.lean at
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/977b0bbfded98adec32cfa8245d6ee65d7070a72/lean/Conjectures/Goldbach/RhSchoenfeldPsi.lean
The Perron and explicit formula arguments in sections File3 and File74
are adapted here to real endpoints and an arithmetic series on ℕ. The
endpoint convention is strict and the term at equality is zero.

Adapted from Andrew V. Sutherland, Schoenfeld's bound for psi, revision 0e52d7b1.
Analytic preliminaries from the Prime Number Theorem And project, revision a4fb6989.
Zero symmetry argument from RHPrimeError, revision c55887da.
Adapted for the present toolchain and the closed summation interval in the statement.

Copyright 2026 Andrew V. Sutherland.
Copyright (c) 2024 James Sundstrom. All rights reserved.
Copyright (c) 2025 Stefan Kebekus. All rights reserved.
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Licensed under the Apache License, Version 2.0.
See LICENSE at the root of the goldbach-proofs repository.
-/

-- integration.RealPerron
section
noncomputable section

open Complex MeasureTheory ArithmeticFunction

open SchoenfeldRH.Explicit SchoenfeldRH

namespace StrictPCE.Poisson

def below (x μ : ℝ) (n : ℕ) : ℝ :=
  if 0 < n ∧ (n:ℝ) < x then 1 - ((n:ℝ) / x) ^ μ else 0

theorem below_finite (x μ : ℝ) : (Function.support (below x μ)).Finite := by
  apply (Finset.range (⌊x⌋₊ + 1)).finite_toSet.subset
  intro n hn
  have he : 0 < n ∧ (n:ℝ) < x := by
    by_contra he
    exact hn (ite_eq_right he)
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor he.2.le))

lemma cpow_real_split {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hn : n ≠ 0) (s : ℂ) :
    (x : ℂ) ^ s = (((x / (n : ℝ) : ℝ)) : ℂ) ^ s * (n : ℂ) ^ s := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [← Complex.ofReal_natCast n, ← Complex.mul_cpow_ofReal_nonneg (by positivity) (by positivity)]
  rw [← Complex.ofReal_mul, div_mul_cancel₀ _ hn']

theorem perron_real (a : ℕ → ℂ) (c μ : ℝ) (hc : 0 < c) (hμ : 1 < c + μ)
    (ha : Summable fun n : ℕ => ‖a n‖ / (n : ℝ) ^ c) (N : ℝ) (hN : 1 ≤ N) :
    ∑' n, a n * (below N μ n : ℂ)
      = (1 / (2 * Real.pi)) * ∫ t : ℝ, LSeries a ((c : ℂ) + t * I) * ((N : ℂ) ^ ((c : ℂ) + t * I)
          * (1 / ((c : ℂ) + t * I) - 1 / ((c : ℂ) + t * I + μ))) := by
  set F : ℕ → ℝ → ℂ := fun n t => if n = 0 then 0 else a n * Kmu c μ ((N : ℝ) / n) t with hF
  have hNpos : (0 : ℝ) < N := by linarith
  have hpos : ∀ n : ℕ, n ≠ 0 → (0 : ℝ) < (N : ℝ) / n := fun n hn =>
    div_pos hNpos (by exact_mod_cast Nat.pos_of_ne_zero hn)

  have hpt : ∀ t : ℝ, LSeries a ((c : ℂ) + t * I) * ((N : ℂ) ^ ((c : ℂ) + t * I)
          * (1 / ((c : ℂ) + t * I) - 1 / ((c : ℂ) + t * I + μ))) = ∑' n, F n t := by
    intro t
    rw [LSeries, ← tsum_mul_right]
    congr 1
    funext n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [hF]
    · simp only [hF, ite_eq_right hn, LSeries.term_of_ne_zero hn, Kmu]
      have hns : (n : ℂ) ^ ((c : ℂ) + t * I) ≠ 0 := by
        rw [Ne, Complex.cpow_eq_zero_iff]
        exact fun h => hn (by exact_mod_cast h.1)
      rw [cpow_real_split hNpos.le hn, div_mul_eq_mul_div, div_eq_iff hns]
      ring
  have hint : ∀ n, Integrable (F n) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [hF]
    · simp only [hF, ite_eq_right hn]
      exact (integrable_Kmu hc hμ (hpos n hn)).const_mul _
  set Ik : ℝ := ∫ t : ℝ, ‖1 / ((c : ℂ) + t * I) - 1 / ((c : ℂ) + t * I + μ)‖ with hIk
  have hnorm : ∀ n, ∫ t, ‖F n t‖ = ‖a n‖ / (n : ℝ) ^ c * ((N : ℝ) ^ c * Ik) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [hF, Real.zero_rpow hc.ne']
    · simp only [hF, ite_eq_right hn, norm_mul, norm_Kmu (hpos n hn)]
      rw [hIk, ← integral_const_mul, ← integral_const_mul]
      congr 1
      funext t
      rw [Real.div_rpow hNpos.le (Nat.cast_nonneg n)]
      ring
  have hsum : Summable fun n => ∫ t, ‖F n t‖ := by
    simp only [hnorm]
    exact ha.mul_right _
  have hkey : ∀ n, (1 / (2 * Real.pi) : ℂ) * ∫ t, F n t
      = a n * (below N μ n : ℂ) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [hF, below]
    have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
      have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
      exact mul_ne_zero two_ne_zero this
    simp only [hF, ite_eq_right hn]
    rw [integral_const_mul, integral_Kmu _ _ _ (hpos n hn) hc hμ]
    have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hpow : (N / n) ^ (-μ) = ((n : ℝ) / N) ^ μ := by
      rw [Real.rpow_neg (hpos n hn).le, ← Real.inv_rpow (hpos n hn).le, inv_div]
    simp only [below, hpow, Nat.pos_of_ne_zero hn, true_and]
    rcases lt_trichotomy (n:ℝ) N with h | h | h
    · rw [ite_eq_left (by rw [le_div_iff₀ hn0, one_mul]; exact h.le : 1 ≤ N / n),
        ite_eq_left h]
      field_simp
    · rw [← h, div_self hn0.ne', ite_eq_left le_rfl, ite_eq_right (lt_irrefl _)]
      simp
    · have h1 : ¬ 1 ≤ N / n := by rw [le_div_iff₀ hn0, one_mul, not_le]; exact h
      rw [ite_eq_right h1, ite_eq_right (not_lt.mpr h.le)]
      simp
  rw [funext hpt, ← integral_tsum_of_summable_integral_norm hint hsum, ← tsum_mul_left]
  simp only [hkey]

theorem explicit_formula_real (x : ℝ) (hx : 1 ≤ x) (μ : ℝ) (hμ : 0 < μ ∨ μ < -1)
    (hne : ∀ k : ℕ, trivZero k + μ ≠ 0) :
    Summable (fun ρ : {ρ : ℂ // riemannXi ρ = 0} =>
        (analyticOrderNatAt riemannXi ρ : ℂ) * pairE x μ ρ) ∧
    Summable (fun k : ℕ => pairE x μ (trivZero k)) ∧
    (∑' n, (Λ n : ℂ) * (below x μ n : ℂ))
      = pairE x μ 1 - (Real.log (2 * Real.pi) : ℂ) * ((1 - (x : ℝ) ^ (-μ) : ℝ) : ℂ)
        - (∑' ρ : {ρ : ℂ // riemannXi ρ = 0}, (analyticOrderNatAt riemannXi ρ : ℂ) * pairE x μ ρ)
        - ∑' k : ℕ, pairE x μ (trivZero k) := by
  classical
  have : Countable {ρ : ℂ // riemannXi ρ = 0} := countable_riemannXi_zeros
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  obtain ⟨c, hc_def⟩ : ∃ c : ℝ, c = 2 + |μ| := ⟨_, rfl⟩
  have hc : 0 < c := by rw [hc_def]; positivity
  have hc1 : 1 ≤ c - 1 := by rw [hc_def]; linarith [abs_nonneg μ]
  have hcμ : 1 < c + μ := by
    rcases hμ with h | h
    · rw [hc_def, abs_of_pos h]; linarith
    · rw [hc_def, abs_of_neg (by linarith)]; linarith
  have hcμ0 : 0 < c + μ := by linarith
  have hμ1 : (1 : ℂ) + μ ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    rcases hμ with h' | h' <;> linarith
  have hxpos : (0 : ℝ) < x := by linarith
  have hx1 : (1 : ℝ) ≤ x := hx
  obtain ⟨K, hK0, hK⟩ := integral_norm_pairK_le (δ := 1) one_pos
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = K * (x : ℝ) ^ c * |μ| * (1 + |μ - 1|) ^ (1 / 2 : ℝ) := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  have hKw : ∀ w : ℂ, w ≠ 0 → w.re ≤ c - 1 →
      Integrable (pairK x c μ w) ∧ ∫ t : ℝ, ‖pairK x c μ w t‖ ≤ M * ‖w‖ ^ (-(3 / 2 : ℝ)) := by
    intro w hw0 hw
    rw [hM]
    exact hK x c μ hxpos hcμ w hw0 hw

  have hρ : ∀ ρ : {ρ : ℂ // riemannXi ρ = 0},
      (ρ : ℂ) ≠ 0 ∧ (ρ : ℂ).re ≤ c - 1 ∧ (ρ : ℂ).re < c ∧ (ρ : ℂ) + μ ≠ 0 := by
    intro ρ
    obtain ⟨h0, h1⟩ := riemannXi_zero_re_mem ρ.2
    refine ⟨riemannXi_zero_ne_zero ρ.2, by linarith, by linarith, ?_⟩
    intro h
    have := congrArg Complex.re h
    simp at this
    rcases hμ with h' | h' <;> linarith
  have hτ : ∀ k : ℕ, trivZero k ≠ 0 ∧ (trivZero k).re ≤ c - 1 ∧ (trivZero k).re < c := by
    intro k
    have hr := trivZero_re k
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    refine ⟨trivZero_ne_zero k, ?_, ?_⟩ <;> rw [hr] <;> linarith

  have hF1int : ∀ ρ : {ρ : ℂ // riemannXi ρ = 0},
      Integrable (fun t => (analyticOrderNatAt riemannXi ρ : ℂ) * pairK x c μ ρ t) :=
    fun ρ => ((hKw ρ (hρ ρ).1 (hρ ρ).2.1).1).const_mul _
  have hF1norm : ∀ ρ : {ρ : ℂ // riemannXi ρ = 0},
      ∫ t, ‖(analyticOrderNatAt riemannXi ρ : ℂ) * pairK x c μ ρ t‖
        = (analyticOrderNatAt riemannXi ρ : ℝ) * ∫ t, ‖pairK x c μ ρ t‖ := by
    intro ρ
    simp_rw [norm_mul, Complex.norm_natCast]
    exact integral_const_mul _ _
  have hsumH := summable_riemannXi_zeros_rpow (τ := 1 + 1 / 2) (by norm_num)
  have hF1sum : Summable fun ρ : {ρ : ℂ // riemannXi ρ = 0} =>
      ∫ t, ‖(analyticOrderNatAt riemannXi ρ : ℂ) * pairK x c μ ρ t‖ := by
    refine (hsumH.mul_left M).of_nonneg_of_le
      (fun ρ => integral_nonneg fun t => norm_nonneg _) (fun ρ => ?_)
    rw [hF1norm]
    have h := (hKw ρ (hρ ρ).1 (hρ ρ).2.1).2
    have e : ‖(ρ : ℂ)‖ ^ (-(3 / 2 : ℝ)) = 1 / ‖(ρ : ℂ)‖ ^ (1 + 1 / 2 : ℝ) := by
      rw [Real.rpow_neg (norm_nonneg _), one_div]; norm_num
    rw [e] at h
    calc (analyticOrderNatAt riemannXi ρ : ℝ) * ∫ t, ‖pairK x c μ ρ t‖
        ≤ (analyticOrderNatAt riemannXi ρ : ℝ) * (M * (1 / ‖(ρ : ℂ)‖ ^ (1 + 1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
      _ = M * ((analyticOrderNatAt riemannXi ρ : ℝ) / ‖(ρ : ℂ)‖ ^ (1 + 1 / 2 : ℝ)) := by ring
  have hS1 := hasSum_integral_of_summable_integral_norm hF1int hF1sum
  have hS1' : HasSum
      (fun ρ : {ρ : ℂ // riemannXi ρ = 0} => (analyticOrderNatAt riemannXi ρ : ℂ) * pairE x μ ρ)
      ((1 / (2 * Real.pi) : ℂ) * ∫ t, ∑' ρ : {ρ : ℂ // riemannXi ρ = 0},
        (analyticOrderNatAt riemannXi ρ : ℂ) * pairK x c μ ρ t) := by
    have := hS1.mul_left (1 / (2 * Real.pi) : ℂ)
    convert this using 1
    funext ρ
    rw [integral_const_mul, integral_pairK x c μ hx1 hc hcμ ρ (hρ ρ).2.2.1 (hρ ρ).1 (hρ ρ).2.2.2]
    field_simp
  have hS1i := SchoenfeldRH.Lemmas.p8.integrable_tsum_of_summable_integral_norm hF1int hF1sum

  have hF2int : ∀ k : ℕ, Integrable (fun t => pairK x c μ (trivZero k) t) :=
    fun k => (hKw _ (hτ k).1 (hτ k).2.1).1
  have hsumk : Summable fun k : ℕ => ((k : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
    have := (summable_nat_add_iff 1).mpr
      (Real.summable_nat_rpow.mpr (by norm_num : -(3 / 2 : ℝ) < -1))
    simpa [Nat.cast_add, Nat.cast_one] using this
  have hF2sum : Summable fun k : ℕ => ∫ t, ‖pairK x c μ (trivZero k) t‖ := by
    refine (hsumk.mul_left M).of_nonneg_of_le
      (fun k => integral_nonneg fun t => norm_nonneg _) (fun k => ?_)
    refine (hKw _ (hτ k).1 (hτ k).2.1).2.trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hM0
    rw [norm_trivZero]
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    exact Real.rpow_le_rpow_of_nonpos hk (by linarith) (by norm_num)
  have hS2 := hasSum_integral_of_summable_integral_norm hF2int hF2sum
  have hS2' : HasSum (fun k : ℕ => pairE x μ (trivZero k))
      ((1 / (2 * Real.pi) : ℂ) * ∫ t, ∑' k : ℕ, pairK x c μ (trivZero k) t) := by
    have := hS2.mul_left (1 / (2 * Real.pi) : ℂ)
    convert this using 1
    funext k
    rw [integral_pairK x c μ hx1 hc hcμ _ (hτ k).2.2 (hτ k).1 (hne k)]
    field_simp
  have hS2i := SchoenfeldRH.Lemmas.p8.integrable_tsum_of_summable_integral_norm hF2int hF2sum
  refine ⟨hS1'.summable, hS2'.summable, ?_⟩

  have hpt : ∀ t : ℝ, LSeries (fun n => (Λ n : ℂ)) ((c : ℂ) + t * I) *
        ((x : ℂ) ^ ((c : ℂ) + t * I) * (1 / ((c : ℂ) + t * I) - 1 / ((c : ℂ) + t * I + μ)))
      = pairK x c μ 1 t - (Real.log (2 * Real.pi) : ℂ) * Kmu c μ x t
        - ∑' ρ : {ρ : ℂ // riemannXi ρ = 0}, (analyticOrderNatAt riemannXi ρ : ℂ) * pairK x c μ ρ t
        - ∑' k : ℕ, pairK x c μ (trivZero k) t := by
    intro t
    have hre : 1 < ((c : ℂ) + t * I).re := by simp; linarith
    have hG : (x : ℂ) ^ ((c : ℂ) + t * I) * (1 / ((c : ℂ) + t * I) - 1 / ((c : ℂ) + t * I + μ))
        = Kmu c μ x t := by
      rfl
    rw [hG, LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre, neg_div, neg_logDeriv_zeta_eq hre]
    rw [sub_mul, sub_mul, sub_mul, ← tsum_mul_right, ← tsum_mul_right]
    have h1 : (1 / ((c : ℂ) + t * I - 1) + 1 / 1) * Kmu c μ x t = pairK x c μ 1 t :=
      pair_mul_kappa hc hcμ0 (by simp; linarith) one_ne_zero t
    rw [div_one] at h1
    have hρK : ∀ ρ : {ρ : ℂ // riemannXi ρ = 0},
        (analyticOrderNatAt riemannXi ρ : ℂ) * (1 / ((c : ℂ) + t * I - ρ) + 1 / ρ) * Kmu c μ x t
          = (analyticOrderNatAt riemannXi ρ : ℂ) * pairK x c μ ρ t := by
      intro ρ
      rw [mul_assoc]
      exact congrArg _ (pair_mul_kappa hc hcμ0 (hρ ρ).2.2.1 (hρ ρ).1 t)
    have hτK : ∀ k : ℕ, (1 / ((c : ℂ) + t * I - trivZero k) + 1 / trivZero k) * Kmu c μ x t
        = pairK x c μ (trivZero k) t := fun k => pair_mul_kappa hc hcμ0 (hτ k).2.2 (hτ k).1 t
    rw [h1]
    simp only [hρK, hτK]
  have hP := perron_real (fun n => (Λ n : ℂ)) c μ hc hcμ ?_ x hx
  swap
  · have := (LSeriesSummable_vonMangoldt (s := (c : ℂ)) (by simp; linarith))
    rw [LSeriesSummable, ← summable_norm_iff] at this
    refine this.congr fun n => ?_
    rw [LSeries.norm_term_eq]
    split_ifs with hn
    · subst hn; simp
    · simp
  simp only [hpt] at hP
  have hA : Integrable (pairK x c μ 1) := (hKw 1 one_ne_zero (by simp; linarith)).1
  have hB : Integrable (fun t => (Real.log (2 * Real.pi) : ℂ) * Kmu c μ x t) :=
    (integrable_Kmu hc hcμ hxpos).const_mul _
  have hAB : Integrable (fun t => pairK x c μ 1 t - (Real.log (2 * Real.pi) : ℂ) * Kmu c μ x t) :=
    hA.sub hB
  have hABC : Integrable (fun t => pairK x c μ 1 t - (Real.log (2 * Real.pi) : ℂ) * Kmu c μ x t
      - ∑' ρ : {ρ : ℂ // riemannXi ρ = 0}, (analyticOrderNatAt riemannXi ρ : ℂ) * pairK x c μ ρ t) :=
    hAB.sub hS1i
  rw [integral_sub hABC hS2i, integral_sub hAB hS1i,
    integral_sub hA hB, integral_const_mul, integral_Kmu _ _ _ hxpos hc hcμ,
    integral_pairK x c μ hx1 hc hcμ 1 (by simp; linarith) one_ne_zero hμ1] at hP
  simp only [hx1, ↓reduceIte] at hP
  rw [hS1'.tsum_eq, hS2'.tsum_eq]
  rw [hP]
  field_simp

end StrictPCE.Poisson
end
end

-- PrimeError.Abel
section
noncomputable section

open Real Filter Asymptotics Set MeasureTheory

open scoped Topology Interval

namespace StrictPCE

def primeCount (x : ℝ) : ℝ := Nat.primeCounting ⌊x⌋₊

def liFromTwo (x : ℝ) : ℝ := ∫ t in (2 : ℝ)..x, (Real.log t)⁻¹

def piErr (x : ℝ) : ℝ := primeCount x - liFromTwo x

def thetaErr (x : ℝ) : ℝ := Chebyshev.theta x - x

def psiErr (x : ℝ) : ℝ := Chebyshev.psi x - x

def piScale (x : ℝ) : ℝ := Real.sqrt x * Real.log x

def psiScale (x : ℝ) : ℝ := Real.sqrt x * (Real.log x) ^ 2

lemma log_inv_cont {x : ℝ} (hx : 1 < x) :
    ContinuousAt (fun t : ℝ => (log t)⁻¹) x :=
  (Real.continuousAt_log (by linarith)).inv₀ (Real.log_pos hx).ne'

lemma liFromTwo_deriv {x : ℝ} (hx : 2 ≤ x) :
    HasDerivAt liFromTwo ((log x)⁻¹) x := by
  have h : ∀ y ∈ Ioi (1 : ℝ), ContinuousAt (fun t : ℝ => (log t)⁻¹) y :=
    fun _ hy => log_inv_cont hy
  have hi : IntervalIntegrable (fun t : ℝ => (log t)⁻¹) volume 2 x :=
    ContinuousOn.intervalIntegrable_of_Icc hx fun z hz =>
      (h z (show 1 < z by linarith [hz.1])).continuousWithinAt
  exact intervalIntegral.integral_hasDerivAt_right hi
    (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioi h x (show 1 < x by linarith))
    (log_inv_cont (by linarith))

lemma thetaErr_II {x : ℝ} (hx : 2 ≤ x) :
    IntervalIntegrable (fun t => thetaErr t / (t * log t ^ 2)) volume 2 x := by
  simp only [div_eq_mul_inv]
  have hi : IntervalIntegrable thetaErr volume 2 x :=
    Chebyshev.theta_mono.intervalIntegrable.sub (continuous_id.intervalIntegrable 2 x)
  apply hi.mul_continuousOn
  rw [uIcc_of_le hx]
  intro z hz
  have hz' : 1 < z := by linarith [hz.1]
  have hlog := log_pos hz'
  have hz0 : 0 < z := by linarith
  exact ContinuousAt.continuousWithinAt (by fun_prop (disch := positivity))

theorem piErr_abel {x : ℝ} (hx : 2 ≤ x) :
    piErr x = thetaErr x / log x +
      (∫ t in (2 : ℝ)..x, thetaErr t / (t * log t ^ 2)) + 2 / log 2 := by
  have hc : ContinuousOn (fun t : ℝ => t / (t * log t ^ 2)) (Icc 2 x) := by
    intro t ht
    have h0 : 0 < t := by linarith [ht.1]
    have hl : 0 < log t := log_pos (by linarith [ht.1])
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := positivity))
  have hi := ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hx hc
  have hid : (∫ t in (2 : ℝ)..x, t / (t * log t ^ 2)) =
      (liFromTwo x - x / log x) - (liFromTwo 2 - 2 / log 2) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => liFromTwo t - t / log t) _ hi
    intro t ht
    rw [uIcc_of_le hx] at ht
    have h0 : t ≠ 0 := by linarith [ht.1]
    have hl : log t ≠ 0 := (log_pos (show 1 < t by linarith [ht.1])).ne'
    convert (liFromTwo_deriv ht.1).sub ((hasDerivAt_id' t).div (hasDerivAt_log h0) hl) using 1
    field_simp
    ring
  have hθ := (intervalIntegrable_iff_integrableOn_Icc_of_le hx).mpr
    (Chebyshev.integrableOn_theta_div_id_mul_log_sq x)
  have h2 : liFromTwo 2 = 0 := by simp [liFromTwo]
  simp only [piErr, primeCount, thetaErr, sub_div,
    Chebyshev.primeCounting_eq_theta_div_log_add_integral hx,
    intervalIntegral.integral_sub hθ hi, hid, h2]
  ring

end StrictPCE
end
end

-- PrimeError.MellinTrivial
section
noncomputable section

open Real Filter

namespace StrictPCE.Mellin

def oddParam (r : ℕ) : ℝ := 2 * (r : ℝ) + 1

theorem oddParam_ge {r : ℕ} (hr : 1 ≤ r) : 3 ≤ oddParam r := by
  have h : (1 : ℝ) ≤ r := by exact_mod_cast hr
  unfold oddParam
  linarith

theorem odd_separation (r k : ℕ) : 1 ≤ |-(2*((k : ℝ) + 1)) + oddParam r| := by
  unfold oddParam
  rcases le_or_gt r k with h | h
  · have h' : (r : ℝ) ≤ k := by exact_mod_cast h
    apply le_trans _ (neg_le_abs _)
    linarith
  · have h' : (k : ℝ) + 1 ≤ r := by exact_mod_cast h
    apply le_trans _ (le_abs_self _)
    linarith

lemma neg_pow_bound {x t : ℝ} (hx : 2 ≤ x) (ht : 2 ≤ t) :
    x ^ (-t) ≤ 1 / x ^ 2 := by
  have h0 : 0 ≤ x := by linarith
  calc
    _ ≤ x ^ (-(2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    _ = _ := by rw [Real.rpow_neg h0, Real.rpow_two, one_div]

lemma trivial_bound_aux {x μ t : ℝ} (hx : 2 ≤ x) (hμ : 3 ≤ μ) (hup : μ ≤ 3*x)
    (ht : 2 ≤ t) (hsep : 1 ≤ |-t + μ|) :
    |μ * (x ^ (-t) - x ^ (-μ)) / ((-t) * (-t + μ))| ≤ 12 / t^2 := by
  have hx0 : 0 < x := by linarith
  have ht0 : 0 < t := by linarith
  have hm0 : 0 < μ := by linarith
  have hsep0 := zero_lt_one.trans_le hsep
  have habs : |x ^ (-t) - x ^ (-μ)| ≤ 1 / x ^ 2 := by
    have h1 := neg_pow_bound hx ht
    have h2 := neg_pow_bound hx (by linarith : 2 ≤ μ)
    exact abs_le.mpr ⟨by linarith [Real.rpow_nonneg hx0.le (-t)],
      by linarith [Real.rpow_nonneg hx0.le (-μ)]⟩
  have htμ : t ≤ (1 + μ) * |-t + μ| := by
    nlinarith [neg_le_abs (-t + μ)]
  have hmx : μ * (1 + μ) ≤ 12*x^2 := by
    calc
      _ ≤ (3*x)*(4*x) := mul_le_mul hup (by linarith) (by positivity) (by positivity)
      _ = _ := by ring
  rw [abs_div, abs_mul, abs_mul, abs_neg, abs_of_pos hm0, abs_of_pos ht0]
  calc
    _ ≤ μ * (1 / x^2) / (t * |-t + μ|) := by gcongr
    _ ≤ _ := by
      field_simp
      nlinarith [mul_le_mul_of_nonneg_left htμ hm0.le,
        mul_le_mul_of_nonneg_right hmx hsep0.le]

def trivialMajorant (k : ℕ) : ℝ := 3 / ((k : ℝ) + 1)^2

theorem trivialMajorant_summable : Summable trivialMajorant := by
  have h := (summable_nat_add_iff 1).mpr
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  apply (h.mul_left 3).congr
  intro k
  simp [trivialMajorant, div_eq_mul_inv]

theorem trivial_bound {x : ℝ} {r : ℕ} (hx : 2 ≤ x) (hr : 1 ≤ r)
    (hup : oddParam r ≤ 3*x) (k : ℕ) :
    let z := -(2 * ((k : ℝ) + 1))
    |oddParam r * (x ^ z - x ^ (-oddParam r)) / (z * (z + oddParam r))| ≤
      trivialMajorant k := by
  apply (trivial_bound_aux hx (oddParam_ge hr) hup
    (by linarith [Nat.cast_nonneg (α := ℝ) k]) (odd_separation r k)).trans_eq
  unfold trivialMajorant
  rw [mul_pow]
  field_simp
  ring

end StrictPCE.Mellin
end
end

-- PrimeError.MellinPhase
section
noncomputable section

open Real

namespace StrictPCE.Mellin

structure Window (x n T μ : ℝ) : Prop where
  Tge : 2 ≤ T
  Tsq : T ^ 2 = x
  logge : 1 ≤ log x
  Tle : T ≤ n
  nle : n ≤ x
  xle : x ≤ n + 1
  μge : T ≤ μ
  μle : μ ≤ 3 * T

variable {x n T μ : ℝ}

def parameter (x : ℝ) := oddParam ⌊√x⌋₊

lemma window (hx : 4 ≤ x) (hl : 1 ≤ log x) :
    Window x ⌊x⌋₊ (√x) (parameter x) := by
  have h0 : 0 ≤ x := by linarith
  have ht : 2 ≤ √x := by
    nlinarith [sq_sqrt h0, sqrt_nonneg x]
  have hn := Nat.lt_floor_add_one x
  have htn : √x ≤ (⌊x⌋₊ : ℝ) := by nlinarith [sq_sqrt h0]
  refine ⟨ht, sq_sqrt h0, hl, htn, Nat.floor_le h0, hn.le, ?_, ?_⟩
  · unfold parameter oddParam
    linarith [Nat.lt_floor_add_one (√x)]
  · unfold parameter oddParam
    linarith [Nat.floor_le (sqrt_nonneg x)]

namespace Window

variable (w : Window x n T μ)

include w

lemma Tpos : 0 < T := by linarith [w.Tge]

lemma npos : 0 < n := w.Tpos.trans_le w.Tle

lemma xpos : 0 < x := w.npos.trans_le w.nle

lemma μpos : 0 < μ := w.Tpos.trans_le w.μge

lemma lognpos : 0 ≤ log n := log_nonneg (by linarith [w.Tge, w.Tle])

lemma lognle : log n ≤ log x := log_le_log w.npos w.nle

lemma sqrt_n : √n ≤ T := sqrt_le_iff.mpr ⟨w.Tpos.le, w.nle.trans_eq w.Tsq.symm⟩

lemma logxle : log x ≤ 2*T := by
  have h : log x = 2 * log T := by rw [← w.Tsq, log_pow]; norm_num
  linarith [log_le_sub_one_of_pos w.Tpos]

lemma phase_gap : T * |log n - log x| ≤ 1 := by
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr w.lognle),
    ← Real.log_div w.xpos.ne' w.npos.ne']
  calc
    _ ≤ T * (x/n - 1) := mul_le_mul_of_nonneg_left
      (log_le_sub_one_of_pos (div_pos w.xpos w.npos)) w.Tpos.le
    _ ≤ T * (1/n) := by
      apply mul_le_mul_of_nonneg_left _ w.Tpos.le
      have := w.npos
      field_simp
      linarith [w.xle]
    _ ≤ 1 := by rw [← mul_div_assoc, mul_one]; exact (div_le_one w.npos).mpr w.Tle

lemma sqrt_gap : T * (T - √n) ≤ 1 := by
  have h := mul_le_mul_of_nonneg_right (show T ≤ T + √n by
    linarith [sqrt_nonneg n]) (sub_nonneg.mpr w.sqrt_n)
  nlinarith [w.xle, w.Tsq, sq_sqrt w.npos.le]

end Window

def oscillation (L γ : ℝ) : ℝ := sin (L*γ) / γ

lemma osc_sub (L M γ : ℝ) :
    |oscillation L γ - oscillation M γ| ≤ |L - M| := by
  by_cases hγ : γ = 0
  · simp [oscillation, hγ]
  unfold oscillation
  rw [← sub_div, abs_div, div_le_iff₀ (abs_pos.mpr hγ), ← abs_mul, sub_mul]
  exact Real.abs_sin_sub_sin_le _ _

lemma osc_le (L γ : ℝ) : |oscillation L γ| ≤ |L| := by
  have h : oscillation 0 γ = 0 := by simp [oscillation]
  simpa [h] using osc_sub L 0 γ

theorem osc_change (w : Window x n T μ) (γ : ℝ) :
    |√n * oscillation (log n) γ - T * oscillation (log x) γ| ≤ 3 := by
  have h1 : |√n * oscillation (log n) γ - T * oscillation (log n) γ| ≤ 2 := by
    rw [← sub_mul, abs_mul, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr w.sqrt_n)]
    have ho := osc_le (log n) γ
    rw [abs_of_nonneg w.lognpos] at ho
    calc
      _ ≤ (T - √n) * (2*T) := mul_le_mul_of_nonneg_left
        (ho.trans (w.lognle.trans w.logxle)) (sub_nonneg.mpr w.sqrt_n)
      _ ≤ 2 := by nlinarith [w.sqrt_gap]
  have h2 : |T * oscillation (log n) γ - T * oscillation (log x) γ| ≤ 1 := by
    rw [← mul_sub, abs_mul, abs_of_pos w.Tpos]
    exact (mul_le_mul_of_nonneg_left (osc_sub _ _ _) w.Tpos.le).trans w.phase_gap
  exact (abs_sub_le _ _ _).trans ((add_le_add h1 h2).trans (by norm_num))

end StrictPCE.Mellin
end
end

-- PrimeError.MellinKernel
section
noncomputable section

open Real

namespace StrictPCE.Mellin

def smooth (n μ : ℝ) (z : ℂ) : ℂ :=
  μ * ((n : ℂ)^z - (n : ℂ)^(-(μ : ℂ))) / (z * (z + μ))

def leading (n μ : ℝ) (z : ℂ) : ℂ :=
  μ * (n : ℂ)^z / (z * (z + μ))

def poisson (T γ : ℝ) : ℝ := T / (T^2 + γ^2)

def sharp (x T γ : ℝ) : ℝ :=
  if |γ| ≤ T then oscillation (log x) γ else 0

variable {x n T μ : ℝ} {z : ℂ}

lemma abs_ne (hz : z.re = 1 / 2) : 0 < ‖z‖ := by
  have h := z.re_le_norm
  linarith

lemma shift_lower (hz : z.re = 1 / 2) (μ : ℝ) :
    μ ≤ ‖z + (μ : ℂ)‖ := by
  have h := (z + (μ : ℂ)).re_le_norm
  rw [Complex.add_re, Complex.ofReal_re, hz] at h
  linarith

lemma shift_longer (hz : z.re = 1 / 2) (hm : 0 < μ) :
    ‖z‖ ≤ ‖z + (μ : ℂ)‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, hz]
  nlinarith

lemma cpow_norm (hn : 0 < n) (hz : z.re = 1 / 2) : ‖(n : ℂ)^z‖ = √n := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hn, hz, sqrt_eq_rpow]

lemma smooth_leading (w : Window x n T μ) (hz : z.re = 1 / 2) :
    ‖smooth n μ z - leading n μ z‖ ≤ (3*T) / ‖z‖^2 := by
  have ht := w.Tpos
  have hm := w.μpos
  have h0 := abs_ne hz
  have h1 : ‖(n : ℂ) ^ (-(μ : ℂ))‖ ≤ 1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos w.npos, Complex.neg_re, Complex.ofReal_re]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [w.Tge, w.Tle]) (by linarith)
  unfold smooth leading
  rw [← sub_div, mul_sub, sub_right_comm, sub_self, zero_sub, norm_div, norm_neg,
    norm_mul, norm_mul, Complex.norm_of_nonneg hm.le]
  refine div_le_div₀ (by positivity) ?_ (by positivity) ?_
  · exact (mul_le_of_le_one_right hm.le h1).trans w.μle
  · rw [sq]
    exact mul_le_mul_of_nonneg_left (shift_longer hz hm) h0.le

lemma poisson_ge (ht : 0 < T) {γ : ℝ} (h : |γ| ≤ T) :
    1 ≤ 2*T*poisson T γ := by
  have hg := (sq_le_sq.mpr (h.trans (le_abs_self T)))
  unfold poisson
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  nlinarith

lemma leading_low (w : Window x n T μ) (hz : z.re = 1 / 2) :
    ‖leading n μ z - (n : ℂ)^z / z‖ ≤ 1 := by
  have hm := w.μpos
  have h0 := abs_ne hz
  have h1 := shift_lower hz μ
  have hn : z ≠ 0 := norm_pos_iff.mp h0
  have hs : z + (μ : ℂ) ≠ 0 := norm_pos_iff.mp (hm.trans_le h1)
  have he : leading n μ z - (n : ℂ)^z / z = - ((n : ℂ)^z / (z + μ)) := by
    unfold leading
    field_simp
    ring
  rw [he, norm_neg, norm_div, cpow_norm w.npos hz, div_le_one (hm.trans_le h1)]
  exact w.sqrt_n.trans (w.μge.trans h1)

lemma leading_high (w : Window x n T μ) (hz : z.re = 1 / 2) (hg : T < |z.im|) :
    ‖leading n μ z‖ ≤ 6*T*poisson T z.im := by
  have ht := w.Tpos
  have hm := w.μpos
  have hγ := ht.trans hg
  have hγ2 : 0 < z.im ^ 2 := by rw [← sq_abs]; positivity
  have hgt : T^2 ≤ z.im^2 := by
    rw [← sq_abs z.im]
    exact pow_le_pow_left₀ ht.le hg.le _
  have hγz := z.abs_im_le_norm
  have hs : z.im ^ 2 ≤ ‖z‖ * ‖z + (μ : ℂ)‖ := by
    rw [← sq_abs, sq]
    exact mul_le_mul hγz (hγz.trans (shift_longer hz hm)) hγ.le (norm_nonneg _)
  rw [leading, norm_div, norm_mul, norm_mul, Complex.norm_of_nonneg hm.le, cpow_norm w.npos hz]
  calc
    _ ≤ (3*T)*T / z.im^2 := div_le_div₀ (by positivity)
      (mul_le_mul w.μle w.sqrt_n (sqrt_nonneg _) (by positivity)) hγ2 hs
    _ ≤ _ := by
      unfold poisson
      rw [← mul_div_assoc, div_le_div_iff₀ hγ2 (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_right hgt (sq_nonneg T)]

lemma phase_identity (hn : 0 < n) (hz : z.re = 1/2) :
    ((n : ℂ)^z / z).re - √n * oscillation (log n) z.im =
      √n * (cos (log n * z.im) / 2 - oscillation (log n) z.im / 4) / ‖z‖^2 := by
  have hn0 : (n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn.ne'
  have hz0 := abs_ne hz
  rw [Complex.div_re, Complex.cpow_def_of_ne_zero hn0, ← Complex.ofReal_log hn.le,
    Complex.exp_re, Complex.exp_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
    hz, ← rpow_def_of_pos hn, ← sqrt_eq_rpow, Complex.normSq_eq_norm_sq]
  have hd : ‖z‖ ^ 2 = 1/4 + z.im^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hz]
    ring
  have hs : oscillation (log n) z.im * z.im = sin (log n * z.im) := by
    by_cases hi : z.im = 0
    · simp [hi]
    exact div_mul_cancel₀ _ hi
  field_simp
  rw [hd, ← hs]
  ring

lemma phase_cost (w : Window x n T μ) (hz : z.re = 1/2) :
    |((n : ℂ)^z / z).re - √n * oscillation (log n) z.im| ≤ T * log x / ‖z‖^2 := by
  have hc := Real.abs_cos_le_one (log n * z.im)
  have hs := osc_le (log n) z.im
  rw [abs_of_nonneg w.lognpos] at hs
  have hu : |cos (log n * z.im) / 2 - oscillation (log n) z.im / 4| ≤ log x := by
    apply (abs_sub _ _).trans
    rw [abs_div, abs_div, abs_of_pos (by norm_num : (0:ℝ)<2), abs_of_pos (by norm_num : (0:ℝ)<4)]
    linarith [w.lognle, w.logge]
  rw [phase_identity w.npos hz, abs_div, abs_of_nonneg (sq_nonneg ‖z‖), abs_mul,
    abs_of_nonneg (sqrt_nonneg _)]
  exact div_le_div_of_nonneg_right
    (mul_le_mul w.sqrt_n hu (abs_nonneg _) w.Tpos.le) (sq_nonneg _)

lemma leading_osc_low (w : Window x n T μ) (hz : z.re = 1 / 2) :
    |(leading n μ z).re - T * oscillation (log x) z.im| ≤
      4 + T * log x / ‖z‖^2 := by
  have h1 : |(leading n μ z).re - ((n : ℂ)^z / z).re| ≤ 1 := by
    rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (leading_low w hz)
  apply (abs_sub_le _ ((n : ℂ)^z / z).re _).trans
  have h2 := abs_sub_le ((n : ℂ)^z / z).re (√n * oscillation (log n) z.im)
    (T * oscillation (log x) z.im)
  linarith [phase_cost w hz, osc_change w z.im]

theorem kernel_comparison (w : Window x n T μ) (hz : z.re = 1 / 2) :
    |(smooth n μ z).re - T * sharp x T z.im| ≤
      (8*T) * poisson T z.im + (4*T*log x) / ‖z‖^2 := by
  have ht := w.Tpos
  have hp : 0 ≤ poisson T z.im := by unfold poisson; positivity
  have hl0 := zero_lt_one.trans_le w.logge
  have hm : |(smooth n μ z).re - (leading n μ z).re| ≤ 3*T / ‖z‖^2 := by
    rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (smooth_leading w hz)
  have hb : 3*T / ‖z‖^2 + T*log x / ‖z‖^2 ≤ 4*T*log x / ‖z‖^2 := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by nlinarith [w.logge]) (sq_nonneg _)
  apply (abs_sub_le _ (leading n μ z).re _).trans
  unfold sharp
  split_ifs with h
  · linarith [leading_osc_low w hz, poisson_ge ht h]
  · rw [mul_zero, sub_zero]
    have hh := (Complex.abs_re_le_norm _).trans (leading_high w hz (not_le.mp h))
    have hpos : 0 ≤ T*log x / ‖z‖^2 := by positivity
    linarith [mul_nonneg ht.le hp]

end StrictPCE.Mellin
end
end

-- PrimeError.MellinWeight
section
noncomputable section

open Finset

namespace StrictPCE.Mellin

def weighted (n : ℕ) (μ : ℝ) : ℝ :=
  ∑ m ∈ Ioo 0 n, ArithmeticFunction.vonMangoldt m * (1 - ((m : ℝ) / n) ^ μ)

theorem weighted_difference (n : ℕ) (hn : 0 < n) (μ : ℝ) :
    Chebyshev.psi n - weighted n μ =
      ∑ m ∈ Ioc 0 n, ArithmeticFunction.vonMangoldt m * ((m : ℝ) / n) ^ μ := by
  have he : weighted n μ =
      ∑ m ∈ Ioc 0 n, ArithmeticFunction.vonMangoldt m * (1 - ((m : ℝ) / n) ^ μ) := by
    unfold weighted
    refine sum_subset ?_ ?_
    · intro m hm
      exact mem_Ioc.mpr ⟨(mem_Ioo.mp hm).1, (mem_Ioo.mp hm).2.le⟩
    · intro m hm hnot
      obtain ⟨hm0, hmn⟩ := mem_Ioc.mp hm
      have h : m = n := hmn.eq_of_not_lt fun hlt => hnot (mem_Ioo.mpr ⟨hm0, hlt⟩)
      subst m
      simp [div_self (show (n : ℝ) ≠ 0 by positivity)]
  rw [Chebyshev.psi, Nat.floor_natCast, he, ← sum_sub_distrib]
  exact sum_congr rfl fun m _ => by ring

private lemma geometric_bound (n : ℕ) {t : ℝ} (ht : 0 < t) :
    ∑ k ∈ range n, Real.exp (-t) ^ k ≤ 1 + t⁻¹ := by
  have hq : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht)
  have htq : (t + 1) * Real.exp (-t) ≤ 1 := by
    calc
      _ ≤ Real.exp t * Real.exp (-t) :=
        mul_le_mul_of_nonneg_right (Real.add_one_le_exp t) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  apply (mul_le_mul_iff_left₀ (sub_pos.mpr hq)).mp
  rw [geom_sum_mul_neg]
  calc
    _ ≤ 1 := sub_le_self _ (pow_nonneg (Real.exp_pos _).le _)
    _ ≤ (1 + t⁻¹) * (1 - Real.exp (-t)) := by
      field_simp
      linarith

theorem power_tail_bound (n : ℕ) (hn : 0 < n) (μ : ℝ) (hμ : 0 < μ) :
    ∑ m ∈ Ioc 0 n, ((m : ℝ) / n) ^ μ ≤ 1 + (n : ℝ) / μ := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let q := Real.exp (-(μ / n))
  calc
    _ ≤ ∑ m ∈ Ioc 0 n, q ^ (n - m) := by
      refine sum_le_sum fun m hm => ?_
      obtain ⟨hm0, hmn⟩ := mem_Ioc.mp hm
      have hmn' : 0 < (m : ℝ) / n := by positivity
      unfold q
      rw [Real.rpow_def_of_pos hmn', ← Real.exp_nat_mul, Nat.cast_sub hmn]
      apply Real.exp_le_exp.mpr
      calc
        _ ≤ ((m : ℝ) / n - 1) * μ :=
          mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos hmn') hμ.le
        _ = _ := by field_simp; ring
    _ = ∑ k ∈ range n, q ^ k := by
      refine sum_bij' (fun m _ => n - m) (fun k _ => n - k) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
      all_goals simp only [mem_Ioc, mem_range]
      all_goals intros; omega
    _ ≤ 1 + (n : ℝ) / μ := by
      simpa only [q, inv_div] using geometric_bound n (div_pos hμ hn')

theorem weighted_error (n : ℕ) (hn : 2 ≤ n) (μ : ℝ) (hμ : 0 < μ) :
    |Chebyshev.psi n - weighted n μ| ≤ (1 + (n : ℝ) / μ) * Real.log n := by
  have hn0 : 0 < n := by omega
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn0)
  rw [weighted_difference n hn0 μ, abs_of_nonneg (sum_nonneg fun m _ =>
    mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (by positivity) _))]
  calc
    _ ≤ ∑ m ∈ Ioc 0 n, ((m : ℝ) / n) ^ μ * Real.log n := by
      refine sum_le_sum fun m hm => ?_
      obtain ⟨hm0, hmn⟩ := mem_Ioc.mp hm
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left
        (ArithmeticFunction.vonMangoldt_le_log.trans
          (Real.log_le_log (by positivity) (by exact_mod_cast hmn)))
        (Real.rpow_nonneg (by positivity) _)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (power_tail_bound n hn0 μ hμ) hlog

end StrictPCE.Mellin
end
end

-- PrimeError.IntegralEstimate
section
noncomputable section

open Real Filter Asymptotics Set MeasureTheory

open scoped Topology Interval

namespace StrictPCE

theorem sqrt_eventually : ∀ᶠ x : ℝ in atTop, 1 ≤ √x :=
  (eventually_ge_atTop 1).mono fun _ hx => one_le_sqrt.mpr hx

theorem log_eventually : ∀ᶠ x : ℝ in atTop, 1 ≤ log x :=
  tendsto_log_atTop.eventually (eventually_ge_atTop 1)

lemma const_bigO_sqrt (c : ℝ) : (fun _ : ℝ => c) =O[atTop] sqrt := by
  apply IsBigO.of_bound ‖c‖
  filter_upwards [sqrt_eventually] with x hx
  rw [Real.norm_eq_abs (√x), abs_of_nonneg (sqrt_nonneg _)]
  exact le_mul_of_one_le_right (norm_nonneg _) hx

lemma integral_inv_sqrt {a x : ℝ} (ha : 2 ≤ a) (hax : a ≤ x) :
    (∫ t : ℝ in a..x, (√t)⁻¹) = 2 * √x - 2 * √a := by
  have hi : IntervalIntegrable (fun t : ℝ => (√t)⁻¹) volume a x :=
    ContinuousOn.intervalIntegrable_of_Icc hax <|
      continuous_sqrt.continuousOn.inv₀ fun _ ht => (sqrt_pos.mpr (by linarith [ht.1])).ne'
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => 2 * √t) _ hi
  intro t ht
  rw [uIcc_of_le hax] at ht
  have ht0 : 0 < t := by linarith [ht.1]
  have hs := sqrt_pos.mpr ht0
  convert (Real.hasDerivAt_sqrt ht0.ne').const_mul 2 using 1
  field_simp

theorem integral_bigO_sqrt_mul {f w : ℝ → ℝ} {C : ℝ} (hc : 0 ≤ C)
    (hi : ∀ x, 2 ≤ x → IntervalIntegrable f volume 2 x)
    (hw : ∀ᶠ x in atTop, 1 ≤ w x)
    (hm : MonotoneOn w (Ici 2))
    (hf : ∀ᶠ t in atTop, |f t| ≤ C * w t * (√t)⁻¹) :
    (fun x => ∫ t in (2 : ℝ)..x, f t) =O[atTop] (fun x => √x * w x) := by
  obtain ⟨a, ha⟩ := ((eventually_ge_atTop (2 : ℝ)).and hf).exists_forall_of_atTop
  have ha2 := (ha a le_rfl).1
  have hia := hi a ha2
  apply IsBigO.of_bound (|∫ t in (2 : ℝ)..a, f t| + 2*C)
  filter_upwards [eventually_ge_atTop a, hw, sqrt_eventually] with x hax hwx hs
  have hwi : 1 ≤ √x * w x := one_le_mul_of_one_le_of_one_le hs hwx
  have hw0 : 0 ≤ w x := by linarith
  have hx2 := ha2.trans hax
  have hij := hia.symm.trans (hi x hx2)
  have hinv : IntervalIntegrable (fun t : ℝ => (√t)⁻¹) volume a x :=
    ContinuousOn.intervalIntegrable_of_Icc hax <|
      continuous_sqrt.continuousOn.inv₀ fun _ ht => (sqrt_pos.mpr (by linarith [ht.1])).ne'
  have bound : |∫ t in a..x, f t| ≤ 2*C * (√x * w x) := by
    calc
      _ ≤ ∫ t in a..x, |f t| := intervalIntegral.abs_integral_le_integral_abs hax
      _ ≤ ∫ t in a..x, C * w x * (√t)⁻¹ := by
        apply intervalIntegral.integral_mono_on hax hij.abs (hinv.const_mul _)
        intro t ht
        apply (ha t ht.1).2.trans
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hm (ha2.trans ht.1) hx2 ht.2) hc) (by positivity)
      _ = C * w x * (2 * √x - 2 * √a) := by
        rw [intervalIntegral.integral_const_mul, integral_inv_sqrt ha2 hax]
      _ ≤ C * w x * (2 * √x) :=
        mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)
      _ = 2*C * (√x * w x) := by ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans_le hwi),
    ← intervalIntegral.integral_add_adjacent_intervals hia hij, add_mul]
  exact (abs_add_le _ _).trans (add_le_add
    (le_mul_of_one_le_right (abs_nonneg _) hwi) bound)

lemma sqrt_littleO_piScale : sqrt =o[atTop] piScale := by
  have hpos : ∀ᶠ x : ℝ in atTop, 0 < piScale x := by
    filter_upwards [sqrt_eventually, log_eventually] with x hs hl
    exact mul_pos (zero_lt_one.trans_le hs) (zero_lt_one.trans_le hl)
  rw [isLittleO_iff_tendsto' (hpos.mono fun _ hx he => (hx.ne' he).elim)]
  apply tendsto_log_atTop.inv_tendsto_atTop.congr'
  filter_upwards [sqrt_eventually, log_eventually] with x hs hl
  have hs0 := zero_lt_one.trans_le hs
  have hl0 := zero_lt_one.trans_le hl
  simp only [Pi.inv_apply, piScale]
  field_simp

lemma piScale_littleO_psiScale : piScale =o[atTop] psiScale := by
  apply (sqrt_littleO_piScale.mul_isBigO (isBigO_refl log atTop)).congr' .rfl
  exact Eventually.of_forall fun x => by simp [piScale, psiScale, sq, mul_assoc]

end StrictPCE
end
end

-- PrimeError.Transfer
section
noncomputable section

open Real Filter Asymptotics Set MeasureTheory

open scoped Topology Interval

namespace StrictPCE

lemma psi_sub_theta : (fun x => psiErr x - thetaErr x) =O[atTop] sqrt := by
  apply Chebyshev.isBigO_psi_sub_theta_sqrt.congr' _ .rfl
  exact Eventually.of_forall fun x => by simp [psiErr, thetaErr]

lemma theta_of_psi (h : psiErr =O[atTop] psiScale) : thetaErr =O[atTop] psiScale := by
  have hg := sqrt_littleO_piScale.isBigO.trans piScale_littleO_psiScale.isBigO
  apply (h.sub (psi_sub_theta.trans hg)).congr' _ .rfl
  exact Eventually.of_forall fun x => sub_sub_cancel _ _

lemma theta_integral (h : thetaErr =O[atTop] psiScale) :
    (fun x => ∫ t in (2 : ℝ)..x, thetaErr t / (t * log t ^ 2)) =O[atTop] sqrt := by
  obtain ⟨C, hc, hC⟩ := isBigO_iff'.mp h
  have hf : ∀ᶠ t : ℝ in atTop, |thetaErr t / (t * log t ^ 2)| ≤ C * 1 * (√t)⁻¹ := by
    filter_upwards [eventually_gt_atTop 1, hC] with t ht hb
    have ht0 : 0 < t := by linarith
    have hl := log_pos ht
    simp only [Real.norm_eq_abs, psiScale, abs_of_pos (show 0 < √t * log t ^ 2 by positivity)] at hb
    rw [abs_div, abs_of_pos (show 0 < t * log t ^ 2 by positivity)]
    apply (div_le_div_of_nonneg_right hb (by positivity)).trans
    rw [← mul_assoc, mul_div_mul_right _ _ (by positivity : log t ^ 2 ≠ 0),
      mul_div_assoc, Real.sqrt_div_self, mul_one]
  simpa only [mul_one] using integral_bigO_sqrt_mul (w := fun _ => 1) hc.le
    (fun _ hx => thetaErr_II hx) (.of_forall fun _ => le_rfl)
    (fun _ _ _ _ _ => le_rfl) hf

lemma div_log_bigO_self (f : ℝ → ℝ) : (fun x => f x / log x) =O[atTop] f := by
  apply IsBigO.of_bound 1
  filter_upwards [log_eventually] with x hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos (zero_lt_one.trans_le hx), one_mul]
  exact div_le_self (abs_nonneg _) hx

theorem psi_remainder (h : psiErr =O[atTop] psiScale) :
    (fun x => piErr x - psiErr x / log x) =O[atTop] sqrt := by
  have hp := (div_log_bigO_self _).trans psi_sub_theta
  apply (((theta_integral (theta_of_psi h)).add (const_bigO_sqrt (2 / log 2))).sub hp).congr' _ .rfl
  filter_upwards [eventually_ge_atTop 2] with x hx
  rw [piErr_abel hx]
  ring

lemma div_log_eventually (f : ℝ → ℝ) :
    (fun x => f x * log x * (log x)⁻¹) =ᶠ[atTop] f := by
  filter_upwards [log_eventually] with x hx
  exact mul_inv_cancel_right₀ (zero_lt_one.trans_le hx).ne' _

end StrictPCE
end
end

-- PrimeError.Normalized
section
noncomputable section

open Real Filter Asymptotics

open scoped Topology

namespace StrictPCE

def normPi (x : ℝ) : ℝ := 8 * Real.pi * piErr x / piScale x

def normPsi (x : ℝ) : ℝ := 8 * Real.pi * psiErr x / psiScale x

def normShift (c x : ℝ) : ℝ :=
  8 * Real.pi * (primeCount x - (liFromTwo x + c)) / piScale x

lemma piScale_pos : ∀ᶠ x : ℝ in atTop, 0 < piScale x := by
  filter_upwards [sqrt_eventually, log_eventually] with x hs hl
  exact mul_pos (zero_lt_one.trans_le hs) (zero_lt_one.trans_le hl)

lemma normShift_zero : normShift 0 = normPi := by
  ext x
  simp [normShift, normPi, piErr]

lemma normalized_bigO {f : ℝ → ℝ} (h : f =O[atTop] sqrt) :
    (fun x => 8 * Real.pi * f x / piScale x) =O[atTop] (fun x => (log x)⁻¹) := by
  apply ((h.const_mul_left (8 * Real.pi)).mul
    (isBigO_refl (fun x => (piScale x)⁻¹) atTop)).congr'
    (Eventually.of_forall fun _ => (div_eq_mul_inv ..).symm)
  filter_upwards [sqrt_eventually, log_eventually] with x hs hl
  have hs0 := zero_lt_one.trans_le hs
  have hl0 := zero_lt_one.trans_le hl
  unfold piScale
  field_simp

theorem normPi_sub_normPsi (h : psiErr =O[atTop] psiScale) :
    (fun x => normPi x - normPsi x) =O[atTop] (fun x => (log x)⁻¹) := by
  apply (normalized_bigO (psi_remainder h)).congr' _ .rfl
  exact Eventually.of_forall fun x => by
    simp only [normPi, normPsi, piScale, psiScale, sq, div_eq_mul_inv, mul_inv_rev]
    ring

end StrictPCE
end
end

-- PrimeError.MellinSeries
section
noncomputable section

open Real Filter Asymptotics

open scoped Topology

namespace StrictPCE.Mellin

variable {ι : Type*} {x n T μ : ℝ}

lemma abs_tsum_le_of_majorant {f g : ι → ℝ} (hg : Summable g) (h : ∀ i, |f i| ≤ g i) :
    |∑' i, f i| ≤ ∑' i, g i := by
  have hb : ∀ i, ‖f i‖ ≤ g i := by simpa only [Real.norm_eq_abs] using h
  have hf := (Summable.of_norm_bounded hg hb).norm
  rw [← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hf).trans (hf.tsum_le_tsum hb hg)

def sharpTerm (z : ι → ℂ) (m : ι → ℕ) (x T : ℝ) (i : ι) : ℝ :=
  (m i : ℝ) * sharp x T (z i).im

def sineSum (z : ι → ℂ) (m : ι → ℕ) (x : ℝ) : ℝ :=
  ∑' i, sharpTerm z m x (√x) i

def poissonTerm (z : ι → ℂ) (m : ι → ℕ) (T : ℝ) (i : ι) : ℝ :=
  (m i : ℝ) * poisson T (z i).im

def squareTerm (z : ι → ℂ) (m : ι → ℕ) (i : ι) : ℝ :=
  (m i : ℝ) / ‖z i‖ ^ 2

def smoothTerm (z : ι → ℂ) (m : ι → ℕ) (n μ : ℝ) (i : ι) : ℂ :=
  (m i : ℂ) * smooth n μ (z i)

variable (z : ι → ℂ) (m : ι → ℕ)

theorem sharp_finite (x : ℝ) (ht : 0 < T) (hp : Summable (poissonTerm z m T)) :
    (Function.support (sharpTerm z m x T)).Finite := by
  have h := (hp.mul_left (2*T)).tendsto_cofinite_zero.eventually (gt_mem_nhds zero_lt_one)
  have he : ∀ᶠ i in cofinite, i ∉ Function.support (sharpTerm z m x T) := by
    filter_upwards [h] with i hi
    change 2*T * poissonTerm z m T i < 1 at hi
    by_cases hg : |(z i).im| ≤ T
    · by_cases hm : m i = 0
      · simp [Function.mem_support, sharpTerm, hm]
      have he : (1 : ℝ) ≤ m i := by exact_mod_cast (show 1 ≤ m i by omega)
      have hr := mul_le_mul_of_nonneg_right he
        (show 0 ≤ poisson T (z i).im by unfold poisson; positivity)
      unfold poissonTerm at hi
      exact False.elim ((not_le_of_gt hi) ((poisson_ge ht hg).trans
        (mul_le_mul_of_nonneg_left (by simpa only [one_mul] using hr) (by positivity))))
    · simp [Function.mem_support, sharpTerm, sharp, hg]
  rw [Filter.eventually_cofinite] at he
  exact he.subset fun i hi hn => hn hi

lemma term_bound (w : Window x n T μ) (hr : ∀ i, (z i).re = 1/2) (i : ι) :
    |(smoothTerm z m n μ i).re - T * sharpTerm z m x T i| ≤
      8*T * poissonTerm z m T i + 4*T*log x * squareTerm z m i := by
  have hm : 0 ≤ (m i : ℝ) := by positivity
  unfold smoothTerm sharpTerm poissonTerm squareTerm
  rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul, mul_left_comm T,
    ← mul_sub, abs_mul, abs_of_nonneg hm]
  apply (mul_le_mul_of_nonneg_left (kernel_comparison w (hr i)) hm).trans_eq
  ring

theorem sum_bound (w : Window x n T μ) (hr : ∀ i, (z i).re = 1/2)
    (hp : Summable (poissonTerm z m T)) (hq : Summable (squareTerm z m))
    (hs : Summable (smoothTerm z m n μ))
    (hP : ∑' i, poissonTerm z m T i ≤ 2 * log x)
    (hQ : ∑' i, squareTerm z m i ≤ 1 / 20) :
    |(∑' i, smoothTerm z m n μ i).re - T * sineSum z m x| ≤ 17 * T * log x := by
  have ht := w.Tpos
  have hx := zero_lt_one.trans_le w.logge
  have hg := (hp.mul_left (8*T)).add (hq.mul_left (4*T*log x))
  have hfin := sharp_finite z m x ht hp
  have hcf : Summable (sharpTerm z m x T) := by
    apply summable_of_ne_finset_zero (s := hfin.toFinset)
    intro i hi
    by_contra h
    exact hi (hfin.mem_toFinset.mpr h)
  have hc := hcf.mul_left T
  have hu := abs_tsum_le_of_majorant hg (term_bound z m w hr)
  rw [Summable.tsum_sub (Complex.hasSum_re hs.hasSum).summable hc,
    ← Complex.re_tsum hs, tsum_mul_left, (hp.mul_left _).tsum_add (hq.mul_left _),
    tsum_mul_left, tsum_mul_left] at hu
  have hroot : √x = T := by rw [← w.Tsq, sqrt_sq ht.le]
  rw [sineSum, hroot]
  apply hu.trans
  calc
    _ ≤ 8*T * (2 * log x) + 4*T*log x * (1/20) := add_le_add
      (mul_le_mul_of_nonneg_left hP (by positivity))
        (mul_le_mul_of_nonneg_left hQ (by positivity))
    _ ≤ _ := by nlinarith [mul_pos ht hx]

end StrictPCE.Mellin
end
end

-- PrimeError.MellinAssemble
section
noncomputable section

open Real Filter Asymptotics

open scoped Topology

namespace StrictPCE.Mellin

def mainTerm (n μ : ℝ) : ℝ := μ * (n - n ^ (-μ)) / (1 + μ)

def residue (n μ : ℝ) : ℝ := log (2 * Real.pi) * (1 - n ^ (-μ))

def trivialTotal : ℝ := ∑' k, trivialMajorant k

variable {x n μ T : ℝ}

namespace Window

variable (w : Window x n T μ)

include w

lemma scale_ge : 1 ≤ T * log x :=
  one_le_mul_of_one_le_of_one_le (by linarith [w.Tge]) w.logge

lemma n_div : n / μ ≤ T := by
  rw [div_le_iff₀ w.μpos]
  nlinarith [w.Tsq, w.nle, mul_le_mul_of_nonneg_left w.μge w.Tpos.le]

lemma small_pow : n ^ (-μ) ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by linarith [w.Tle, w.Tge]) (neg_nonpos.mpr w.μpos.le)

lemma main_gap : |mainTerm n μ - n| ≤ 2 * T * log x := by
  have hm := w.μpos
  have hn := w.npos
  have ht := w.Tpos
  have h1 : 0 < 1 + μ := by positivity
  have he : mainTerm n μ - n = - ((n + μ * n ^ (-μ)) / (1 + μ)) := by
    unfold mainTerm
    field_simp
    ring
  rw [he, abs_neg, abs_of_nonneg (by positivity : 0 ≤ (n + μ * n ^ (-μ)) / (1 + μ))]
  calc
    _ ≤ (n + μ * 1) / μ :=
      div_le_div₀ (by positivity) (by gcongr; exact w.small_pow) hm (by linarith)
    _ = n / μ + 1 := by rw [add_div, mul_one, div_self hm.ne']
    _ ≤ _ := by nlinarith [w.n_div, w.logge, w.Tge]

lemma residue_bound (hl : |log (2 * Real.pi)| ≤ 2) : |residue n μ| ≤ 2 := by
  rw [residue, abs_mul, abs_of_nonneg (sub_nonneg.mpr w.small_pow)]
  exact (mul_le_of_le_one_right (abs_nonneg _)
    (sub_le_self _ (Real.rpow_nonneg w.npos.le _))).trans hl

lemma floor_gap : |x - n| ≤ 1 := by
  rw [abs_of_nonneg (sub_nonneg.mpr w.nle)]
  linarith [w.xle]

end Window

theorem weight_gap (w : Window x ⌊x⌋₊ T μ) :
    |Chebyshev.psi x - weighted ⌊x⌋₊ μ| ≤ 2*T * log x := by
  have hn : (2 : ℝ) ≤ ⌊x⌋₊ := w.Tge.trans w.Tle
  have he : Chebyshev.psi x = Chebyshev.psi ⌊x⌋₊ := by
    simp only [Chebyshev.psi, Nat.floor_natCast]
  rw [he]
  apply (weighted_error _ (by exact_mod_cast hn) μ w.μpos).trans
  exact mul_le_mul (by linarith [w.n_div, w.Tge]) w.lognle w.lognpos (by linarith [w.Tge])

theorem sharp_error_of_formula (w : Window x ⌊x⌋₊ T μ) {Z S R : ℝ}
    (hform : weighted ⌊x⌋₊ μ =
      mainTerm ⌊x⌋₊ μ - residue ⌊x⌋₊ μ - Z - R)
    (hres : |log (2 * Real.pi)| ≤ 2)
    (htriv : |R| ≤ trivialTotal)
    (hzero : |Z - T*S| ≤ 17 * T * log x) :
    |psiErr x + T * S| ≤ (24 + trivialTotal) * (T * log x) := by
  have h1 := abs_le.mp (weight_gap w)
  have h2 := abs_le.mp w.main_gap
  have h3 := abs_le.mp (w.residue_bound hres)
  have h4 := abs_le.mp htriv
  have h5 := abs_le.mp hzero
  have h6 := abs_le.mp w.floor_gap
  have hnn := (abs_nonneg R).trans htriv
  have he := le_mul_of_one_le_right hnn w.scale_ge
  unfold psiErr
  apply abs_le.mpr
  constructor <;> linarith [w.scale_ge]

end StrictPCE.Mellin
end
end

-- integration.SharpCut
section
noncomputable section

open Real Filter Asymptotics

open SchoenfeldRH SchoenfeldRH.Explicit

open scoped Topology

namespace StrictPCE.Mellin

abbrev Zero := {z : ℂ // Complex.riemannXi z = 0}

def root (ρ : Zero) : ℂ := ρ.val

def multiplicity (ρ : Zero) : ℕ := analyticOrderNatAt Complex.riemannXi ρ.val

def actual (x : ℝ) : ℝ := sineSum root multiplicity x

lemma no_pole (r k : ℕ) : trivZero k + (oddParam r : ℂ) ≠ 0 := by
  intro h
  have he := congrArg Complex.re h
  rw [Complex.add_re, trivZero_re, Complex.ofReal_re, Complex.zero_re] at he
  have hb := odd_separation r k
  rw [he, abs_zero] at hb
  linarith

theorem trivial_re_le {n : ℕ} {r : ℕ} (hn : 2 ≤ (n : ℝ)) (hr : 1 ≤ r)
    (hup : oddParam r ≤ 3 * n)
    (hs : Summable (fun k => pairE (n : ℝ) (oddParam r) (trivZero k))) :
    |(∑' k, pairE (n : ℝ) (oddParam r) (trivZero k)).re| ≤ trivialTotal := by
  rw [Complex.re_tsum hs]
  apply abs_tsum_le_of_majorant trivialMajorant_summable
  intro k
  rw [trivZero_eq_ofReal, pairE_ofReal (by linarith : 0 < (n : ℝ)), Complex.ofReal_re]
  exact trivial_bound hn hr hup k

lemma total_poisson (hRH : RiemannHypothesis) {x : ℝ} (hx : 9 ≤ x)
    (hl : 1 ≤ log x) :
    ∑' ρ, poissonTerm root multiplicity (√x) ρ ≤ 2 * log x := by
  have hx0 : 0 ≤ x := by linarith
  have ht : 3 ≤ √x := by nlinarith [sq_sqrt hx0, sqrt_nonneg x]
  have ht0 : 0 < √x := by linarith
  have he := (hasSum_poisson hRH ht0).tsum_eq.le.trans
    (re_logDeriv_riemannXi_le (by linarith))
  apply he.trans
  have hlog : log (√x / (2 * Real.pi)) ≤ log x :=
    log_le_log (by positivity) ((div_le_self ht0.le (by linarith [Real.pi_gt_three])).trans
      (by nlinarith [sq_sqrt hx0]))
  have hdiv : 7 / 3 / √x ≤ 1 := by rw [div_le_one ht0]; linarith
  linarith

theorem actual_explicit (hRH : RiemannHypothesis) {x : ℝ} (hx : 9 ≤ x) (hl : 1 ≤ log x) :
    |psiErr x + √x * actual x| ≤ (24 + trivialTotal) * piScale x := by
  let n := ⌊x⌋₊
  let r := ⌊√x⌋₊
  let μ := oddParam r
  have w : Window x n (√x) μ := window (by linarith) hl
  have hn : 2 ≤ (n : ℝ) := w.Tge.trans w.Tle
  have hn' : 2 ≤ n := by exact_mod_cast hn
  have hr : 1 ≤ r := Nat.le_floor (by push_cast; linarith [w.Tge])
  have hup : oddParam r ≤ 3 * (n : ℝ) := by linarith [w.μle, w.Tle]
  obtain ⟨hz, ht, hf⟩ :=
    explicit_formula_mu n (by omega) μ (Or.inl w.μpos) (no_pole r)
  have hz' : Summable (smoothTerm root multiplicity n μ) := hz
  have hp : Summable (poissonTerm root multiplicity (√x)) :=
    (hasSum_poisson hRH w.Tpos).summable
  have hbound := sum_bound root multiplicity w
    (fun ρ => riemannXi_zero_re_of_RH hRH ρ.property) hp
    (summable_zero_inv_norm_sq hRH) hz' (total_poisson hRH hx hl)
    (tsum_zero_inv_norm_sq_le hRH)
  have h1 : pairE (n : ℝ) μ 1 = (mainTerm n μ : ℂ) := by
    have hh := pairE_ofReal w.npos μ 1
    rw [Complex.ofReal_one] at hh
    rw [hh, Real.rpow_one, one_mul]
    rfl
  have hform : weighted n μ = mainTerm n μ - residue n μ -
      (∑' i, smoothTerm root multiplicity n μ i).re -
      (∑' k, pairE (n : ℝ) μ (trivZero k)).re := by
    rw [h1, ← Complex.ofReal_mul, ← Complex.ofReal_sub] at hf
    have he := congrArg Complex.re hf
    simp only [Complex.sub_re, Complex.ofReal_re] at he
    exact he
  have hres : |log (2 * Real.pi)| ≤ 2 := by
    rw [abs_of_nonneg log_two_pi_nonneg]
    exact log_two_pi_le_two
  exact sharp_error_of_formula w hform hres (trivial_re_le hn hr hup ht) hbound

theorem actual_error (hRH : RiemannHypothesis) :
    (fun x => psiErr x + √x * actual x) =O[atTop] piScale := by
  apply IsBigO.of_bound (24 + trivialTotal)
  filter_upwards [eventually_ge_atTop 9, log_eventually, piScale_pos] with x hx hl hpos
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hpos]
  exact actual_explicit hRH hx hl

end StrictPCE.Mellin
end
end

-- PrimeError.PoissonKernel
section
noncomputable section

open Real

open StrictPCE.Mellin

namespace StrictPCE.Poisson

def pole (a : ℝ) (z : ℂ) : ℂ := 1 / ((↑(a+1) : ℂ) - z) + 1 / z

def residual (x a : ℝ) (z : ℂ) : ℂ :=
  (x : ℂ)^z * (1 / ((↑(a+1) : ℂ) - z) + 1 / (z + a)) +
    (x ^ (-a) : ℝ) * (a : ℂ) / (z * (z + a))

variable {x a t : ℝ} {z : ℂ}

theorem combine (hx : 0 < x) (hz : z ≠ 0) (h₁ : z + (a:ℂ) ≠ 0)
    (h₂ : (↑(a+1) : ℂ) - z ≠ 0) :
    smooth x (-(a+1)) z + ↑(x ^ (a+1) : ℝ) * pole a z - smooth x a z =
      residual x a z := by
  have h₃ : z + (-(↑(a+1) : ℂ)) ≠ 0 := by
    rw [← sub_eq_add_neg, sub_ne_zero]
    exact (sub_ne_zero.mp h₂).symm
  rw [smooth, smooth, pole, residual, Complex.ofReal_neg, neg_neg,
    ← Complex.ofReal_cpow hx.le, ← Complex.ofReal_neg a, ← Complex.ofReal_cpow hx.le]
  field_simp
  push_cast
  ring

theorem residual_real (hx : 0 < x) (a t : ℝ) :
    residual x a t = ((x ^ t * (1 / (a+1-t) + 1 / (t+a)) +
      x ^ (-a) * a / (t * (t+a)) : ℝ) : ℂ) := by
  rw [residual, ← Complex.ofReal_cpow hx.le]
  push_cast
  rfl

lemma residual_one (hx : 0 < x) (ha : 1 ≤ a) :
    |(residual x a 1).re| ≤ 2*x/a + x^(-a) := by
  have hp : 0 < a := by linarith
  have h := residual_real hx a 1
  rw [Complex.ofReal_one] at h
  rw [h, Complex.ofReal_re, Real.rpow_one, add_sub_cancel_right, one_mul,
    abs_of_nonneg (by positivity : 0 ≤ x * (1 / a + 1 / (1+a)) + x^(-a)*a/(1+a))]
  have h1 := one_div_le_one_div_of_le hp (by linarith : a ≤ 1+a)
  have h2 : x^(-a)*a/(1+a) ≤ x^(-a) := by
    rw [div_le_iff₀ (by positivity)]
    gcongr
    linarith
  have he : 2*x/a = x * (1/a + 1/a) := by ring
  rw [he]
  exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add_right h1 _) hx.le) h2

def beta (a : ℝ) : ℝ := a + 1/2

def weight (a t : ℝ) : ℝ := 2 * poisson (beta a) t

theorem weight_nonneg (ha : 1 ≤ a) (t : ℝ) : 0 ≤ weight a t := by
  have hp : 0 < a := by linarith
  unfold weight poisson beta
  positivity

theorem symbol_on_line (ha : 1 ≤ a) (hz : z.re = 1/2) :
    1 / ((↑(a+1) : ℂ) - z) + 1 / (z + a) = (weight a z.im : ℂ) := by
  have h1 : (↑(a+1) : ℂ) - z ≠ 0 := by
    intro he
    have hr := congrArg Complex.re he
    simp [hz] at hr
    linarith
  have h2 : z + (a:ℂ) ≠ 0 := by
    intro he
    have hr := congrArg Complex.re he
    simp [hz] at hr
    linarith
  have hd : ((↑(a+1) : ℂ) - z) * (z + a) = ((beta a ^ 2 + z.im^2 : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, hz, beta, sq] <;> ring
  rw [one_div_add_one_div h1 h2, hd]
  rw [weight, poisson, beta]
  push_cast
  ring

lemma phase_real (hx : 0 < x) (hz : z.re = 1/2) :
    ((x : ℂ)^z).re = √x * cos (log x * z.im) := by
  have hn0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  rw [Complex.cpow_def_of_ne_zero hn0, ← Complex.ofReal_log hx.le,
    Complex.exp_re, Complex.re_ofReal_mul, Complex.im_ofReal_mul, hz,
    ← rpow_def_of_pos hx, ← sqrt_eq_rpow]

theorem residual_critical (hx : 0 < x) (ha : 1 ≤ a) (hz : z.re = 1/2) :
    |(residual x a z).re - √x * (weight a z.im * cos (log x * z.im))| ≤
      x^(-a)*a/‖z‖^2 := by
  have hp : 0 < a := by linarith
  rw [residual, symbol_on_line ha hz, Complex.add_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, phase_real hx hz,
    show √x * cos (log x * z.im) * weight a z.im =
        √x * (weight a z.im * cos (log x * z.im)) by ring, add_sub_cancel_left]
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_div, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ x^(-a)), Real.norm_of_nonneg hp.le, sq]
  have hn := abs_ne hz
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  exact mul_le_mul_of_nonneg_left (shift_longer hz hp) hn.le

end StrictPCE.Poisson
end
end

-- PrimeError.PoissonPrimes
section
open ArithmeticFunction Filter

open scoped Topology

namespace StrictPCE.Poisson

noncomputable section

def primeWeight (x a : ℝ) (n : ℕ) : ℝ :=
  (ArithmeticFunction.vonMangoldt n : ℝ) *
    (if (n : ℝ) < x then ((n : ℝ) / x)^a else (x / (n : ℝ))^(a+1))

private def majorant (n : ℕ) : ℝ := Λ n / (n : ℝ)^2

private def ratio (x : ℝ) (n : ℕ) : ℝ :=
  if (n : ℝ) < x then (n : ℝ) / x else x / (n : ℝ)

variable {x a T : ℝ} {u v n : ℕ}

private theorem majorant_nonneg (n : ℕ) : 0 ≤ majorant n :=
  div_nonneg vonMangoldt_nonneg (sq_nonneg _)

private theorem summable_majorant : Summable majorant := by
  have hs := Real.summable_one_div_nat_rpow.mpr (show 1 < (3 / 2 : ℝ) by norm_num)
  refine (hs.mul_left 2).of_nonneg_of_le majorant_nonneg ?_
  intro n
  by_cases hn : n = 0
  · simp [hn, majorant]
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hl := vonMangoldt_le_log (n := n) |>.trans
    (Real.log_le_rpow_div hp.le (show 0 < (1 / 2 : ℝ) by norm_num))
  calc
    majorant n ≤ ((n : ℝ)^(1/2 : ℝ) / (1/2)) / (n : ℝ)^2 :=
      div_le_div_of_nonneg_right hl (sq_nonneg _)
    _ = 2 * ((n : ℝ)^(1/2 : ℝ) / (n : ℝ)^(2 : ℝ)) := by
      rw [Real.rpow_two]
      ring
    _ = 2 * (1 / (n : ℝ)^(3/2 : ℝ)) := by
      rw [← Real.rpow_sub hp, show (1/2 : ℝ) - 2 = -(3/2) by norm_num, Real.rpow_neg hp.le,
        one_div]

theorem primeWeight_nonneg (hx : 0 ≤ x) (a : ℝ) (n : ℕ) : 0 ≤ primeWeight x a n := by
  apply mul_nonneg vonMangoldt_nonneg
  split <;> exact Real.rpow_nonneg (by positivity) _

private theorem ratio_mem (hx : 0 < x) (hn : 0 < n) :
    0 < ratio x n ∧ ratio x n ≤ 1 := by
  have h : 0 < (n : ℝ) := by exact_mod_cast hn
  unfold ratio
  split
  · exact ⟨by positivity, (div_le_one hx).mpr (by linarith)⟩
  · exact ⟨by positivity, (div_le_one h).mpr (by linarith)⟩

private theorem primeWeight_envelope (hx : 0 < x) (a : ℝ) (hn : 0 < n) :
    primeWeight x a n ≤ majorant n * x^2 * (ratio x n)^(a-1) := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  have he : majorant n * x^2 = Λ n * (x / n)^2 := by
    rw [majorant, div_pow]
    ring
  rw [he, mul_assoc, primeWeight, ratio]
  apply mul_le_mul_of_nonneg_left _ vonMangoldt_nonneg
  split
  next h =>
    calc
      _ ≤ ((n : ℝ) / x)^(a-1) := Real.rpow_le_rpow_of_exponent_ge
        (by positivity) ((div_le_one hx).mpr h.le) (by linarith)
      _ ≤ _ := le_mul_of_one_le_left (by positivity)
        (one_le_pow₀ ((one_le_div hp).mpr h.le))
  next =>
    rw [show a + 1 = 2 + (a - 1) by ring, Real.rpow_add (by positivity), Real.rpow_two]

theorem summable_primeWeight (hx : 1 ≤ x) (ha : 2 ≤ a) : Summable (primeWeight x a) := by
  have hx' : 0 < x := by linarith
  refine (summable_majorant.mul_right (x^2)).of_nonneg_of_le
    (primeWeight_nonneg hx'.le a) ?_
  intro n
  rcases eq_or_ne n 0 with hn | hn
  · simp [hn, majorant, primeWeight]
  have hi := Nat.pos_of_ne_zero hn
  have hr := ratio_mem hx' hi
  exact (primeWeight_envelope hx' a hi).trans (mul_le_of_le_one_right
    (mul_nonneg (majorant_nonneg n) (sq_nonneg _))
    (Real.rpow_le_one hr.1.le hr.2 (by linarith)))

private theorem ratio_gap (hv : 1 ≤ v) (hu : v < u) (hn : 0 < n)
    (hne : u ≠ n * v) :
    ratio ((u : ℝ) / v) n ≤ 1 - 1 / (2 * (u : ℝ)) := by
  have hv' : 0 < (v : ℝ) := by exact_mod_cast (show 0 < v by omega)
  have hu' : 1 ≤ (u : ℝ) := by exact_mod_cast (show 1 ≤ u by omega)
  have hp : 0 < (u : ℝ) := by linarith
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  unfold ratio
  split
  next h =>
    have hlt : n * v < u := by exact_mod_cast (lt_div_iff₀ hv').mp h
    have hle : (n : ℝ) * v + 1 ≤ (u : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    field_simp
    linarith
  next h =>
    have hle : u ≤ n * v := by exact_mod_cast (div_le_iff₀ hv').mp (le_of_not_gt h)
    have hlt : (u : ℝ) + 1 ≤ (n : ℝ) * v := by
      exact_mod_cast Nat.succ_le_of_lt (lt_of_le_of_ne hle hne)
    calc
      _ = (u : ℝ) / ((n : ℝ) * v) := by field_simp
      _ ≤ (u : ℝ) / ((u : ℝ) + 1) := div_le_div_of_nonneg_left hp.le (by positivity) hlt
      _ ≤ _ := by field_simp; linarith

private theorem ratio_decay (hv : 1 ≤ v) (hu : v < u) (ha : 2 ≤ a)
    (hn : 0 < n) (hne : u ≠ n * v) :
    ratio ((u : ℝ) / v) n ^ (a - 1) ≤ Real.exp (-(a / (4 * (u : ℝ)))) := by
  have hv' : 0 < (v : ℝ) := by exact_mod_cast (show 0 < v by omega)
  have hu' : 0 < (u : ℝ) := by exact_mod_cast (show 0 < u by omega)
  have hpos := (ratio_mem (show 0 < (u : ℝ) / v by positivity) hn).1
  have hl := Real.log_le_sub_one_of_pos hpos
  rw [Real.rpow_def_of_pos hpos, Real.exp_le_exp]
  calc
    _ ≤ (-(1 / (2 * (u : ℝ)))) * (a - 1) :=
      mul_le_mul_of_nonneg_right (by linarith [ratio_gap hv hu hn hne]) (by linarith)
    _ ≤ _ := by field_simp; linarith

theorem primeWeight_offdiag (hv : 1 ≤ v) (hu : v < u) (ha : 2 ≤ a) (hne : u ≠ n * v) :
    primeWeight ((u : ℝ) / v) a n ≤ Λ n / (n : ℝ)^2 *
      (((u : ℝ) / v)^2 * Real.exp (-(a / (4 * (u : ℝ))))) := by
  rcases eq_or_ne n 0 with h | h
  · simp [h, primeWeight]
  have hn := Nat.pos_of_ne_zero h
  have hv' : 0 < (v : ℝ) := by exact_mod_cast (show 0 < v by omega)
  have hu' : 0 < (u : ℝ) := by exact_mod_cast (show 0 < u by omega)
  rw [← mul_assoc]
  exact (primeWeight_envelope (by positivity) a hn).trans
    (mul_le_mul_of_nonneg_left (ratio_decay hv hu ha hn hne)
      (mul_nonneg (majorant_nonneg n) (sq_nonneg _)))

private def diagonal (u v n : ℕ) : ℝ := if u = n * v then Λ n / Real.sqrt (n : ℝ) else 0

private theorem diagonal_hasSum (hv : 1 ≤ v) (hu : v < u) (hut : (u : ℝ) ≤ T) :
    HasSum (diagonal u v) (∑ n ∈ Finset.Icc 1 ⌊T⌋₊, diagonal u v n) := by
  apply hasSum_sum_of_ne_finset_zero
  intro n hn
  apply ite_eq_right
  intro he
  have hn' : n ≤ u := by rw [he]; exact Nat.le_mul_of_pos_right n hv
  have h1 : 1 ≤ n := by
    by_contra! h0
    have : n = 0 := by omega
    rw [this, zero_mul] at he
    omega
  exact hn (Finset.mem_Icc.mpr ⟨h1, hn'.trans (Nat.le_floor hut)⟩)

private theorem normalized_le (hv : 1 ≤ v) (hu : v < u) (ha : 2 ≤ a) (n : ℕ) :
    primeWeight ((u : ℝ) / v) a n / Real.sqrt ((u : ℝ) / v) ≤ diagonal u v n +
      majorant n * (((u : ℝ) / v)^2 * Real.exp (-(a / (4 * (u : ℝ))))) := by
  have hv' : 0 < (v : ℝ) := by exact_mod_cast (show 0 < v by omega)
  have hx : 1 ≤ (u : ℝ) / v := (one_le_div hv').mpr (by exact_mod_cast hu.le)
  by_cases h : u = n * v
  · have hn : 0 < n := by
      by_contra! h0
      rw [Nat.eq_zero_of_le_zero h0, zero_mul] at h
      omega
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have he : (u : ℝ) / v = (n : ℝ) := by
      rw [div_eq_iff hv'.ne']
      exact_mod_cast h
    rw [he, diagonal, ite_eq_left h, primeWeight, ite_eq_right (lt_irrefl _),
      div_self hn'.ne', Real.one_rpow, mul_one]
    exact le_add_of_nonneg_right (mul_nonneg (majorant_nonneg _) (by positivity))
  · rw [diagonal, ite_eq_right h, zero_add]
    exact (div_le_self (primeWeight_nonneg (zero_le_one.trans hx) a n)
      (Real.one_le_sqrt.mpr hx)).trans (primeWeight_offdiag hv hu ha h)

theorem primeWeight_le_exp (hv : 1 ≤ v) (hu : v < u) (hut : (u : ℝ) ≤ T) (ha : 2 ≤ a) :
    (∑' n, primeWeight ((u : ℝ) / v) a n) / Real.sqrt ((u : ℝ) / v) ≤
      (∑ n ∈ Finset.Icc 1 ⌊T⌋₊, if u = n*v then Λ n / Real.sqrt (n : ℝ) else 0) +
      (∑' n : ℕ, Λ n / (n : ℝ)^2) *
        (((u : ℝ) / v)^2 * Real.exp (-(a / (4 * (u : ℝ))))) := by
  have hv' : 0 < (v : ℝ) := by exact_mod_cast (show 0 < v by omega)
  have hx : 1 ≤ (u : ℝ) / v := (one_le_div hv').mpr (by exact_mod_cast hu.le)
  have hl := (summable_primeWeight hx ha).div_const (Real.sqrt ((u : ℝ) / v))
  have hr := (diagonal_hasSum hv hu hut).add (summable_majorant.hasSum.mul_right
    (((u : ℝ) / v)^2 * Real.exp (-(a / (4 * (u : ℝ))))))
  rw [← tsum_div_const]
  exact (hl.tsum_le_tsum (normalized_le hv hu ha) hr.summable).trans_eq hr.tsum_eq

private theorem scalar_eventually (K : ℝ) :
    ∀ᶠ T : ℝ in atTop,
      K * (T^2 * Real.exp (-(1/4) * T^(5/12 : ℝ))) ≤ T⁻¹ := by
  have he := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (36/5) (1/4) (by norm_num)).comp
    (tendsto_rpow_atTop (show 0 < (5/12 : ℝ) by norm_num))
  have hm := he.const_mul K
  rw [mul_zero] at hm
  filter_upwards [eventually_gt_atTop (0 : ℝ), hm.eventually (gt_mem_nhds zero_lt_one)]
    with T hT ht
  change K * ((T^(5/12 : ℝ))^(36/5 : ℝ) * Real.exp (-(1/4) * T^(5/12 : ℝ))) < 1 at ht
  rw [← Real.rpow_mul hT.le, show (5/12 : ℝ) * (36/5) = (↑(3 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast] at ht
  rw [← one_div, le_div_iff₀ hT]
  linarith

private theorem scalar_bound (hT : 2 ≤ T) (hv : 1 ≤ v) (hu : v < u)
    (hut : (u : ℝ) ≤ T^(7/12 : ℝ)) (ha : T ≤ a) :
    ((u : ℝ) / v)^2 * Real.exp (-(a / (4 * (u : ℝ)))) ≤
      T^2 * Real.exp (-(1/4) * T^(5/12 : ℝ)) := by
  have hT' : 0 < T := by linarith
  have hv' : 1 ≤ (v : ℝ) := by exact_mod_cast hv
  have hu' : 0 < (u : ℝ) := by exact_mod_cast (show 0 < u by omega)
  have hle := Real.rpow_le_rpow_of_exponent_le (show 1 ≤ T by linarith)
    (show (7/12 : ℝ) ≤ 1 by norm_num)
  rw [Real.rpow_one] at hle
  have hx := (div_le_self hu'.le hv').trans (hut.trans hle)
  refine mul_le_mul (pow_le_pow_left₀ (by positivity) hx 2) (Real.exp_le_exp.mpr ?_)
    (Real.exp_pos _).le (sq_nonneg _)
  rw [neg_mul, neg_le_neg_iff]
  calc
    _ = T / (4 * T^(7/12 : ℝ)) := by
      rw [show (5/12 : ℝ) = 1 - 7/12 by norm_num, Real.rpow_sub hT', Real.rpow_one]
      ring
    _ ≤ T / (4 * (u : ℝ)) := div_le_div_of_nonneg_left hT'.le (by positivity) (by gcongr)
    _ ≤ _ := div_le_div_of_nonneg_right ha (by positivity)

theorem primeWeight_le_eventually :
    ∀ᶠ T : ℝ in atTop, ∀ {u v : ℕ} {a : ℝ}, 1 ≤ v → v < u →
      (u : ℝ) ≤ T^(7/12 : ℝ) → T ≤ a →
      (∑' n, primeWeight ((u : ℝ) / v) a n) / Real.sqrt ((u : ℝ) / v) ≤
        (∑ n ∈ Finset.Icc 1 ⌊T⌋₊, if u = n*v then Λ n / Real.sqrt (n : ℝ) else 0) + T⁻¹ := by
  filter_upwards [eventually_ge_atTop (2 : ℝ), scalar_eventually (∑' n, majorant n)]
    with T hT hk
  intro u v a hv hu hut ha
  have hle := Real.rpow_le_rpow_of_exponent_le (show 1 ≤ T by linarith)
    (show (7/12 : ℝ) ≤ 1 by norm_num)
  rw [Real.rpow_one] at hle
  refine (primeWeight_le_exp hv hu (hut.trans hle) (hT.trans ha)).trans
    (add_le_add le_rfl ?_)
  exact (mul_le_mul_of_nonneg_left (scalar_bound hT hv hu hut ha)
    (tsum_nonneg majorant_nonneg)).trans hk

end

end StrictPCE.Poisson
end

-- integration.PoissonFormula
section
noncomputable section

open Complex ArithmeticFunction

open SchoenfeldRH SchoenfeldRH.Explicit StrictPCE.Mellin

namespace StrictPCE.Poisson

variable {x a : ℝ}

def primePart (x μ : ℝ) (n : ℕ) : ℂ := (Λ n : ℂ) * (below x μ n : ℂ)

lemma primePart_summable (x μ : ℝ) : Summable (primePart x μ) := by
  apply summable_of_ne_finset_zero (s := (below_finite x μ).toFinset)
  intro n hn
  have he : below x μ n = 0 := by
    by_contra h
    exact hn ((below_finite x μ).mem_toFinset.mpr h)
  simp [primePart, he]

def seriesTerm (a : ℝ) := LSeries.term (fun n => (Λ n : ℂ)) (↑(a+1) : ℂ)

lemma seriesTerm_eq (hx : 0 < x) {n : ℕ} (hn : n ≠ 0) (a : ℝ) :
    ↑(x ^ (a+1) : ℝ) * seriesTerm a n =
      (Λ n : ℂ) * (↑((x/n) ^ (a+1) : ℝ) : ℂ) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [seriesTerm, LSeries.term_of_ne_zero hn,
    Real.div_rpow hx.le hn'.le, Complex.ofReal_div, Complex.ofReal_cpow hn'.le,
    Complex.ofReal_natCast]
  ring

lemma primePart_combine (hx : 0 < x) (a : ℝ) (n : ℕ) :
    primePart x (-(a+1)) n + ↑(x ^ (a+1) : ℝ) * seriesTerm a n -
      primePart x a n = (primeWeight x a n : ℂ) := by
  by_cases hn : n = 0
  · subst n
    simp [primePart, primeWeight, seriesTerm]
  have hn' : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [seriesTerm_eq hx hn]
  simp only [primePart, below, primeWeight, Nat.pos_of_ne_zero hn, true_and]
  split
  · rw [Real.rpow_neg (div_nonneg hn'.le hx.le),
      ← Real.inv_rpow (div_nonneg hn'.le hx.le), inv_div]
    push_cast
    ring
  · push_cast
    ring

lemma seriesTerm_summable (ha : 0 < a) : Summable (seriesTerm a) :=
  LSeriesSummable_vonMangoldt (s := (↑(a+1) : ℂ)) (by rw [Complex.ofReal_re]; linarith)

theorem prime_combine (hx : 0 < x) (ha : 0 < a) :
    (∑' n, primePart x (-(a+1)) n) + ↑(x ^ (a+1) : ℝ) * (∑' n, seriesTerm a n) -
      (∑' n, primePart x a n) = (↑(∑' n, primeWeight x a n) : ℂ) := by
  rw [← tsum_mul_left, ← (primePart_summable x (-(a+1))).tsum_add
    ((seriesTerm_summable ha).mul_left _),
    ← ((primePart_summable _ _).add ((seriesTerm_summable ha).mul_left _)).tsum_sub
      (primePart_summable _ _), Complex.ofReal_tsum]
  exact tsum_congr (primePart_combine hx a)

def zeros (g : ℂ → ℂ) (ρ : Zero) : ℂ := (multiplicity ρ : ℂ) * g (root ρ)

def trivials (g : ℂ → ℂ) (k : ℕ) : ℂ := g (trivZero k)

structure Formula (g : ℂ → ℂ) (c : ℂ) : Prop where
  nontriv : Summable (zeros g)
  triv : Summable (trivials g)
  identity : c = g 1 - (∑' ρ, zeros g ρ) - (∑' k, trivials g k)

variable {g h : ℂ → ℂ} {A B : ℂ}

lemma Formula.add (fg : Formula g A) (fh : Formula h B) :
    Formula (fun z => g z + h z) (A+B) := by
  have e : zeros (fun z => g z + h z) = fun ρ => zeros g ρ + zeros h ρ := by
    funext i
    exact mul_add ..
  constructor
  · rw [e]
    exact fg.nontriv.add fh.nontriv
  · exact fg.triv.add fh.triv
  · rw [e, fg.nontriv.tsum_add fh.nontriv, fg.identity, fh.identity]
    change _ = g 1 + h 1 - _ - (∑' k, (trivials g k + trivials h k))
    rw [fg.triv.tsum_add fh.triv]
    ring

lemma Formula.smul (fg : Formula g A) (c : ℂ) :
    Formula (fun z => c * g z) (c*A) := by
  have e : zeros (fun z => c * g z) = fun ρ => c * zeros g ρ := by
    funext i
    exact mul_left_comm ..
  constructor
  · rw [e]
    exact fg.nontriv.mul_left _
  · exact fg.triv.mul_left _
  · rw [e, tsum_mul_left, fg.identity]
    change _ = c * g 1 - _ - (∑' k, c * trivials g k)
    rw [tsum_mul_left]
    ring

lemma Formula.congr (fg : Formula g A) (h₁ : g 1 = h 1)
    (hz : ∀ ρ, g (root ρ) = h (root ρ)) (ht : ∀ k, g (trivZero k) = h (trivZero k))
    (e : A = B) : Formula h B := by
  have ez : zeros g = zeros h := funext fun ρ => congrArg (_ * ·) (hz ρ)
  have et : trivials g = trivials h := funext ht
  constructor
  · rw [← ez]; exact fg.nontriv
  · rw [← et]; exact fg.triv
  · rw [← ez, ← et, ← h₁, ← e]
    exact fg.identity

theorem pole_formula (ha : 0 < a) :
    Formula (pole a) ((∑' n, seriesTerm a n) + (Real.log (2*Real.pi) : ℂ)) := by
  have hs : 1 < (↑(a+1) : ℂ).re := by rw [Complex.ofReal_re]; linarith
  have hz : riemannXi (↑(a+1) : ℂ) ≠ 0 := by
    intro he
    exact (riemannXi_zero_re_mem he).2.not_ge hs.le
  constructor
  · exact (hasSum_hadamard_riemannXi hz).summable
  · exact (hasSum_trivZero (by linarith : 0 < (↑(a+1) : ℂ).re)).summable
  · change LSeries (fun n => (Λ n : ℂ)) (↑(a+1)) + _ = _
    rw [LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs, neg_div, neg_logDeriv_zeta_eq hs]
    unfold pole zeros trivials Mellin.multiplicity root
    simp only [div_one]
    ring

theorem smooth_formula {μ : ℝ} (hx : 1 ≤ x) (hμ : 0 < μ ∨ μ < -1)
    (hne : ∀ k : ℕ, trivZero k + μ ≠ 0) :
    Formula (smooth x μ) ((∑' n, primePart x μ n) +
      (Real.log (2 * Real.pi) : ℂ) * ((1 - x ^ (-μ) : ℝ) : ℂ)) := by
  obtain ⟨h₁,h₂,h₃⟩ := explicit_formula_real x hx μ hμ hne
  refine ⟨h₁,h₂,?_⟩
  change (∑' n, (Λ n : ℂ) * (below x μ n : ℂ)) + _ =
    pairE x μ 1 - (∑' ρ, zeros (smooth x μ) ρ) - (∑' k, trivials (smooth x μ) k)
  rw [h₃]
  unfold zeros trivials smooth Mellin.multiplicity root pairE
  ring

lemma completed_point (hx : 0 < x) {z : ℂ} (hz : z ≠ 0) (h₁ : z + (a:ℂ) ≠ 0)
    (h₂ : z.re < a+1) :
    smooth x (-(a+1)) z + ↑(x ^ (a+1) : ℝ) * pole a z + (-1) * smooth x a z =
      residual x a z := by
  rw [neg_one_mul, ← sub_eq_add_neg]
  apply combine hx hz h₁
  rw [sub_ne_zero]
  intro he
  have h := congrArg Complex.re he
  rw [Complex.ofReal_re] at h
  linarith

theorem completed (hx : 1 ≤ x) {r : ℕ} (hr : 1 ≤ r) (he : a = oddParam r) :
    Formula (residual x a) ((↑(∑' n, primeWeight x a n) : ℂ) +
      (Real.log (2*Real.pi) : ℂ) * (↑(x ^ (-a) : ℝ) : ℂ)) := by
  have ha : 0 < a := he.symm ▸ (by linarith [oddParam_ge hr] : 0 < oddParam r)
  have hx' : 0 < x := by linarith
  have hn : ∀ k : ℕ, trivZero k + a ≠ 0 := by rw [he]; exact no_pole r
  have hv : ∀ k : ℕ, trivZero k + ↑(-(a+1)) ≠ 0 := by
    intro k hk
    have h := congrArg Complex.re hk
    rw [Complex.add_re, trivZero_re, Complex.ofReal_re, Complex.zero_re] at h
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have h := ((smooth_formula hx (Or.inr (by linarith)) hv).add
    ((pole_formula ha).smul (↑(x ^ (a+1) : ℝ) : ℂ))).add
    ((smooth_formula hx (Or.inl ha) hn).smul (-1))
  apply h.congr
  · apply completed_point hx' one_ne_zero
    · exact_mod_cast (by linarith : 1+a ≠ 0)
    · rw [Complex.one_re]
      linarith
  · intro ρ
    have hz := riemannXi_zero_re_mem ρ.2
    apply completed_point hx' (riemannXi_zero_ne_zero ρ.2)
    · intro hh
      have ht := congrArg Complex.re hh
      rw [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at ht
      linarith [hz.1]
    · exact hz.2.trans (by linarith)
  · intro k
    apply completed_point hx' (trivZero_ne_zero k) (hn k)
    rw [trivZero_re]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  · rw [← prime_combine hx' ha, neg_neg]
    simp only [Complex.ofReal_sub, Complex.ofReal_one]
    ring

end StrictPCE.Poisson
end
end

-- PrimeError.CurvedTest
section
noncomputable section

open Filter MeasureTheory Set

open scoped Interval Topology

namespace StrictPCE.Curved

structure Test where
  lo : ℝ
  hi : ℝ
  hlo : 1 < lo
  hle : lo ≤ hi
  f : ℝ → ℂ
  d : ℝ → ℂ
  dd : ℝ → ℂ
  deriv : ∀ x ∈ Icc lo hi, HasDerivAt f (d x) x
  deriv' : ∀ x ∈ Icc lo hi, HasDerivAt d (dd x) x
  cont : ContinuousOn dd (Icc lo hi)
  left : f lo = 0
  right : f hi = 0
  left' : d lo = 0
  right' : d hi = 0

namespace Test

variable (s : Test)

def action (F : ℝ → ℂ) : ℂ := ∫ x in s.lo..s.hi, F x * s.dd x

def mellin (z : ℂ) : ℂ := ∫ x in s.lo..s.hi, (x : ℂ)^(z-1) * s.f x

def eval (t : ℝ) := if t ∈ Icc s.lo s.hi then s.f t else 0

lemma pos {x : ℝ} (hx : x ∈ Icc s.lo s.hi) : 0 < x :=
  (zero_lt_one.trans s.hlo).trans_le hx.1

lemma mem {x : ℝ} (hx : x ∈ [[s.lo,s.hi]]) : x ∈ Icc s.lo s.hi :=
  uIcc_of_le s.hle ▸ hx

lemma continuous_f : ContinuousOn s.f (Icc s.lo s.hi) :=
  fun x hx => (s.deriv x hx).continuousAt.continuousWithinAt

lemma continuous_d : ContinuousOn s.d (Icc s.lo s.hi) :=
  fun x hx => (s.deriv' x hx).continuousAt.continuousWithinAt

lemma integrable {F : ℝ → ℂ} (h : ContinuousOn F (Icc s.lo s.hi)) :
    IntervalIntegrable F volume s.lo s.hi :=
  ContinuousOn.intervalIntegrable (by rw [uIcc_of_le s.hle]; exact h)

lemma continuous_power (z : ℂ) :
    ContinuousOn (fun x : ℝ => (x : ℂ)^z) (Icc s.lo s.hi) :=
  fun _ hx => (Complex.continuousAt_ofReal_cpow_const _ z
    (Or.inr (s.pos hx).ne')).continuousWithinAt

theorem second {F D H : ℝ → ℂ}
    (hF : ∀ x ∈ Icc s.lo s.hi, HasDerivAt F (D x) x)
    (hD : ∀ x ∈ Icc s.lo s.hi, HasDerivAt D (H x) x)
    (hH : ContinuousOn H (Icc s.lo s.hi)) :
    s.action F = ∫ x in s.lo..s.hi, H x * s.f x := by
  have hi := s.integrable (F := D)
    (fun x hx => (hD x hx).continuousAt.continuousWithinAt)
  have h₁ := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := F) (u' := D) (v := s.d) (v' := s.dd) (fun x hx => hF x (s.mem hx))
    (fun x hx => s.deriv' x (s.mem hx)) hi (s.integrable s.cont)
  have h₂ := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := D) (u' := H) (v := s.f) (v' := s.d) (fun x hx => hD x (s.mem hx))
    (fun x hx => s.deriv x (s.mem hx)) (s.integrable hH) (s.integrable s.continuous_d)
  rw [action,h₁,h₂,s.left,s.right,s.left',s.right']
  ring

def primitive (z : ℂ) (x : ℝ) : ℂ := ((x : ℂ)^(z+1) - 1) / (z * (z+1))

lemma primitive_eq {x : ℝ} (hx : 0 < x) (z : ℂ) :
    (x : ℂ) * Mellin.smooth x 1 z = primitive z x := by
  have hn : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  rw [Mellin.smooth, primitive, Complex.ofReal_one,one_mul,← mul_div_assoc,mul_sub,
    Complex.cpow_neg_one, mul_inv_cancel₀ hn, Complex.cpow_add _ _ hn, Complex.cpow_one,
    mul_comm (x:ℂ)]

lemma primitive_continuous (z : ℂ) :
    ContinuousOn (primitive z) (Icc s.lo s.hi) :=
  ((s.continuous_power (z+1)).sub continuousOn_const).div_const _

theorem primitive_action {z : ℂ} (hz : z ≠ 0) (hz' : z+1 ≠ 0) :
    s.action (primitive z) = s.mellin z := by
  refine s.second (D := fun x => (x:ℂ)^z/z) ?_ ?_ (s.continuous_power (z-1))
  · intro x hx
    have h := ((hasDerivAt_ofReal_cpow_const (s.pos hx).ne' hz').sub_const 1).div_const
      (z * (z+1))
    convert h using 1
    · rfl
    rw [add_sub_cancel_right]
    field_simp
  · intro x hx
    have h := (hasDerivAt_ofReal_cpow_const (s.pos hx).ne' hz).div_const z
    rwa [mul_div_cancel_left₀ _ hz] at h

def line (t x : ℝ) : ℂ := (x:ℂ) - t

def ramp (t x : ℝ) : ℂ := (max (x-t) 0 : ℝ)

lemma ramp_continuous (t : ℝ) : Continuous (ramp t) :=
  Complex.continuous_ofReal.comp ((continuous_id.sub continuous_const).max continuous_const)

lemma ramp_right {x t : ℝ} (ht : t ≤ x) : ramp t x = line t x := by
  rw [ramp, max_eq_left (sub_nonneg.mpr ht), Complex.ofReal_sub, line]

lemma ramp_left {x t : ℝ} (ht : x ≤ t) : ramp t x = 0 := by
  rw [ramp,max_eq_right (sub_nonpos.mpr ht),Complex.ofReal_zero]

lemma line_integral {a : ℝ} (ha : a ∈ Icc s.lo s.hi) (t : ℝ) :
    (∫ x in a..s.hi, line t x * s.dd x) = s.f a - line t a * s.d a := by
  have hu : [[a,s.hi]] ⊆ Icc s.lo s.hi := by
    rw [uIcc_of_le ha.2]
    exact Icc_subset_Icc ha.1 le_rfl
  have hc := (s.cont.mono hu).intervalIntegrable (μ := volume)
  have hd := (s.continuous_d.mono hu).intervalIntegrable (μ := volume)
  have hl (x : ℝ) : HasDerivAt (line t) 1 x := by
    simpa only [Complex.ofReal_one] using! ((hasDerivAt_id' x).ofReal_comp.sub_const (t:ℂ))
  have he := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := line t) (u' := fun _ => 1) (v := s.d) (v' := s.dd)
    (fun x _ => hl x) (fun x hx => s.deriv' x (hu hx)) intervalIntegrable_const hc
  rw [he,s.right',mul_zero]
  simp only [one_mul]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => s.deriv x (hu hx)) hd,s.right]
  ring

lemma line_action (t : ℝ) : s.action (line t) = 0 := by
  rw [action, s.line_integral ⟨le_rfl,s.hle⟩, s.left, s.left',mul_zero,sub_zero]

theorem ramp_action (t : ℝ) : s.action (ramp t) = s.eval t := by
  by_cases ht : t ∈ Icc s.lo s.hi
  · rw [eval,ite_eq_left ht,action]
    have hu : [[s.lo,t]] ⊆ Icc s.lo s.hi := by
      rw [uIcc_of_le ht.1]
      exact Icc_subset_Icc le_rfl ht.2
    have hv : [[t,s.hi]] ⊆ Icc s.lo s.hi := by
      rw [uIcc_of_le ht.2]
      exact Icc_subset_Icc ht.1 le_rfl
    have hi : ContinuousOn (fun x => ramp t x * s.dd x) (Icc s.lo s.hi) :=
      ((ramp_continuous t).continuousOn.mul s.cont)
    have h₀ : (∫ x in s.lo..t, ramp t x * s.dd x) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => 0) (by
        intro x hx
        rw [uIcc_of_le ht.1] at hx
        dsimp only
        rw [ramp_left hx.2,zero_mul])]
      simp
    rw [← intervalIntegral.integral_add_adjacent_intervals
      ((hi.mono hu).intervalIntegrable) ((hi.mono hv).intervalIntegrable),h₀,zero_add]
    rw [intervalIntegral.integral_congr (g := fun x => line t x * s.dd x) (by
      intro x hx
      rw [uIcc_of_le ht.2] at hx
      dsimp only
      rw [ramp_right hx.1]),s.line_integral ht, line, sub_self,zero_mul,sub_zero]
  · rw [eval,ite_eq_right ht]
    by_cases hl : s.lo ≤ t
    · have hr := le_of_not_ge (fun h => ht ⟨hl,h⟩)
      rw [action, intervalIntegral.integral_congr (g := fun _ => 0) (by
        intro x hx
        dsimp only
        rw [ramp_left ((s.mem hx).2.trans hr),zero_mul])]
      simp
    · rw [← s.line_action t]
      apply intervalIntegral.integral_congr
      intro x hx
      dsimp only
      rw [ramp_right ((le_of_not_ge hl).trans (s.mem hx).1)]

end Test

end StrictPCE.Curved
end
end

-- PrimeError.CurvedSeries
section
noncomputable section

open Filter MeasureTheory Set

open scoped Interval Topology

namespace StrictPCE.Curved.Test

variable (s : Test) {ι : Type*}

theorem action_congr {F G : ℝ → ℂ} (h : EqOn F G (Icc s.lo s.hi)) :
    s.action F = s.action G :=
  intervalIntegral.integral_congr fun _ hx => congrArg (· * _) (h (s.mem hx))

lemma action_integrable {F : ℝ → ℂ} (h : ContinuousOn F (Icc s.lo s.hi)) :
    IntervalIntegrable (fun x => F x * s.dd x) volume s.lo s.hi :=
  s.integrable (h.mul s.cont)

theorem action_const_mul (c : ℂ) (F : ℝ → ℂ) :
    s.action (fun x => c * F x) = c * s.action F := by
  simp only [action,mul_assoc,intervalIntegral.integral_const_mul]

theorem action_add {F G : ℝ → ℂ} (h : ContinuousOn F (Icc s.lo s.hi))
    (g : ContinuousOn G (Icc s.lo s.hi)) :
    s.action (fun x => F x + G x) = s.action F + s.action G := by
  simp only [action,add_mul]
  exact intervalIntegral.integral_add (s.action_integrable h) (s.action_integrable g)

theorem action_finset (S : Finset ι) (F : ι → ℝ → ℂ)
    (h : ∀ i, ContinuousOn (F i) (Icc s.lo s.hi)) :
    s.action (fun x => ∑ i ∈ S, F i x) = ∑ i ∈ S, s.action (F i) := by
  simp only [action,Finset.sum_mul]
  exact intervalIntegral.integral_finsetSum (f := fun i x => F i x * s.dd x)
    (fun i _ => s.action_integrable (h i))

lemma mem_right {x : ℝ} (hx : x ∈ Ι s.lo s.hi) : x ∈ Icc s.lo s.hi := by
  rw [uIoc_of_le s.hle] at hx
  exact Ioc_subset_Icc_self hx

theorem action_series [Countable ι] (F : ι → ℝ → ℂ) {C : ι → ℝ}
    (hc : ∀ i, ContinuousOn (F i) (Icc s.lo s.hi)) (hs : Summable C)
    (hb : ∀ i x, x ∈ Icc s.lo s.hi → ‖F i x‖ ≤ C i) :
    HasSum (fun i => s.action (F i)) (s.action fun x => ∑' i, F i x) := by
  apply intervalIntegral.hasSum_integral_of_dominated_convergence
    (F := fun i x => F i x * s.dd x) (fun i x => C i * ‖s.dd x‖)
  · intro i
    exact (intervalIntegrable_iff.mp (s.action_integrable (hc i))).aestronglyMeasurable
  · intro i
    exact Eventually.of_forall fun x hx => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hb i x (s.mem_right hx)) (norm_nonneg _)
  · exact Eventually.of_forall fun x _ => hs.mul_right _
  · simp_rw [tsum_mul_right]
    have h : ContinuousOn (fun x => (∑' i, C i) * ‖s.dd x‖) (Icc s.lo s.hi) :=
      continuousOn_const.mul s.cont.norm
    exact ContinuousOn.intervalIntegrable (by rw [uIcc_of_le s.hle]; exact h)
  · refine Eventually.of_forall fun x hx => ?_
    have ht : Summable (fun i => F i x) :=
      Summable.of_norm_bounded hs (fun i => hb i x (s.mem_right hx))
    exact ht.hasSum.mul_right _

def kernel (r : ι → ℂ) (m : ι → ℂ) (i : ι) (x : ℝ) : ℂ :=
  m i * primitive (r i) x

def bound (r : ι → ℂ) (m : ι → ℂ) (i : ι) : ℝ :=
  ‖m i‖ / ‖r i * (r i + 1)‖

variable {r m : ι → ℂ}

lemma kernel_continuous (i : ι) :
    ContinuousOn (kernel r m i) (Icc s.lo s.hi) :=
  continuousOn_const.mul (s.primitive_continuous _)

lemma kernel_bound (hr : ∀ i, (r i).re ≤ 1)
    (i : ι) (x : ℝ) (hx : x ∈ Icc s.lo s.hi) :
    ‖kernel r m i x‖ ≤ bound r m i * (s.hi^2 + 1) := by
  have hx' := s.pos hx
  have hp : 1 ≤ x := s.hlo.le.trans hx.1
  have he : ‖(x : ℂ)^(r i+1)‖ ≤ s.hi^2 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx',Complex.add_re,Complex.one_re]
    have h₁ := Real.rpow_le_rpow_of_exponent_le hp (by linarith [hr i] : (r i).re+1 ≤ 2)
    rw [Real.rpow_two] at h₁
    exact h₁.trans (by nlinarith [hx.2])
  rw [kernel,bound,primitive,norm_mul,norm_div,← mul_div_assoc,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (norm_sub_le _ _).trans (add_le_add he (norm_one (α := ℂ)).le)

lemma kernel_total (hr : ∀ i, (r i).re ≤ 1) (hs : Summable (bound r m)) :
    ContinuousOn (fun x => ∑' i, kernel r m i x) (Icc s.lo s.hi) :=
  continuousOn_tsum (s.kernel_continuous) (hs.mul_right _) (s.kernel_bound hr)

theorem kernel_series [Countable ι] (hr : ∀ i, (r i).re ≤ 1) (hs : Summable (bound r m))
    (hz : ∀ i, r i ≠ 0) (h₁ : ∀ i, r i+1 ≠ 0) :
    HasSum (fun i => m i * s.mellin (r i))
      (s.action fun x => ∑' i, kernel r m i x) := by
  have h := s.action_series (kernel r m) s.kernel_continuous
    (hs.mul_right _) (s.kernel_bound hr)
  convert h using 1
  funext i
  rw [show kernel r m i = fun x => m i * primitive (r i) x from rfl,
    action_const_mul,s.primitive_action (hz i) (h₁ i)]

end StrictPCE.Curved.Test
end
end

-- PrimeError.CurvedAssembly
section
noncomputable section

open MeasureTheory Set Finset

namespace StrictPCE.Curved.Test

structure Family (ι : Type*) where
  r : ι → ℂ
  m : ι → ℂ
  re : ∀ i, (r i).re ≤ 1
  ne : ∀ i, r i ≠ 0
  shift : ∀ i, r i + 1 ≠ 0
  sum : Summable (bound r m)

namespace Family

variable {ι : Type*} (F : Family ι)

def total (x : ℝ) := ∑' i, kernel F.r F.m i x

def entry (s : Test) (i : ι) := F.m i * s.mellin (F.r i)

theorem continuous_total (s : Test) :
    ContinuousOn F.total (Icc s.lo s.hi) :=
  s.kernel_total F.re F.sum

theorem sum_entry [Countable ι] (s : Test) :
    HasSum (F.entry s) (s.action F.total) :=
  s.kernel_series F.re F.sum F.ne F.shift

theorem summable_entry [Countable ι] (s : Test) :
    Summable (F.entry s) := (F.sum_entry s).summable

end Family

variable (s : Test)

def arithmetic (a : ℕ → ℂ) (x : ℝ) :=
  ∑ n ∈ range (⌊s.hi⌋₊+1), a n * ramp n x

def weighted (a : ℕ → ℂ) :=
  ∑ n ∈ range (⌊s.hi⌋₊+1), a n * s.eval n

lemma arithmetic_continuous (a : ℕ → ℂ) : Continuous (s.arithmetic a) :=
  continuous_finsetSum _ fun n _ => continuous_const.mul (ramp_continuous n)

theorem arithmetic_action (a : ℕ → ℂ) : s.action (s.arithmetic a) = s.weighted a := by
  rw [show s.arithmetic a = fun x => ∑ n ∈ range (⌊s.hi⌋₊+1), a n * ramp n x from rfl,
    s.action_finset _ (fun n x => a n * ramp n x)
      (fun n => (continuous_const.mul (ramp_continuous n)).continuousOn)]
  exact sum_congr rfl fun n _ => by rw [action_const_mul,ramp_action]

theorem assembly {ι κ : Type*} [Countable ι] [Countable κ]
    (F : Family ι) (G : Family κ) (a : ℕ → ℂ) (C : ℂ)
    (h : ∀ x ∈ Icc s.lo s.hi,
       s.arithmetic a x + C * line 1 x + F.total x + G.total x = primitive 1 x) :
    s.weighted a = s.mellin 1 - (∑' i, F.entry s i) - ∑' j, G.entry s j := by
  have hl : ContinuousOn (fun x => C * line 1 x) (Icc s.lo s.hi) := by
    unfold line
    fun_prop
  have ha := (s.arithmetic_continuous a).continuousOn (s := Icc s.lo s.hi)
  have hf := F.continuous_total s
  have hg := G.continuous_total s
  have hq := s.action_congr
    (F := fun x => s.arithmetic a x + C * line 1 x + F.total x + G.total x)
    (G := primitive 1) (fun {_} hx => h _ hx)
  rw [s.action_add (F := fun x => s.arithmetic a x + C * line 1 x + F.total x)
      ((ha.add hl).add hf) hg,
    s.action_add (F := fun x => s.arithmetic a x + C * line 1 x) (ha.add hl) hf,
    s.action_add ha hl,s.arithmetic_action,s.action_const_mul,s.line_action,
    mul_zero,add_zero,s.primitive_action one_ne_zero (by norm_num),
    ← (F.sum_entry s).tsum_eq,← (G.sum_entry s).tsum_eq] at hq
  rw [← hq]
  ring

end StrictPCE.Curved.Test
end
end

-- PrimeError.CurvedDenominator
section
noncomputable section

namespace StrictPCE.Curved.Test

lemma numerator_lower {z : ℂ} (hz : 0 ≤ z.re ∨ z.re ≤ -2) :
    1/4 ≤ ‖((2:ℝ):ℂ)^z - ((2:ℝ):ℂ)^(-(1:ℂ))‖ := by
  have h := abs_norm_sub_norm_le (((2:ℝ):ℂ)^z) (((2:ℝ):ℂ)^(-(1:ℂ)))
  apply le_trans _ h
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0:ℝ)<2),
    Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0:ℝ)<2),Complex.neg_re,Complex.one_re,
    Real.rpow_neg_one]
  rcases hz with hz|hz
  · have he := Real.one_le_rpow (by norm_num : (1:ℝ)≤2) hz
    exact le_trans (by linarith only [he]) (le_abs_self _)
  · have he := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) hz
    rw [Real.rpow_neg (by norm_num : (0:ℝ)≤2),Real.rpow_two] at he
    exact le_trans (by linarith only [he]) (neg_le_abs _)

theorem denominator_summable {ι : Type*} (r m : ι → ℂ)
    (hr : ∀ i, 0 ≤ (r i).re ∨ (r i).re ≤ -2)
    (hs : Summable (fun i => m i * Mellin.smooth 2 1 (r i))) : Summable (bound r m) := by
  apply Summable.of_norm_bounded (hs.norm.mul_left 4)
  intro i
  rw [bound,Real.norm_of_nonneg (by positivity),Mellin.smooth,Complex.ofReal_one,
    one_mul,norm_mul (m i),norm_div,← mul_div_assoc,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  linarith only [mul_le_mul_of_nonneg_left (numerator_lower (hr i)) (norm_nonneg (m i))]

end StrictPCE.Curved.Test
end
end

-- integration.CurvedFormula
section
noncomputable section

open ArithmeticFunction Filter Finset

open SchoenfeldRH SchoenfeldRH.Explicit

open StrictPCE.Mellin StrictPCE.Poisson

namespace StrictPCE.Curved

open Test

lemma trivial_re (k : ℕ) : (trivZero k).re ≤ -2 := by
  rw [trivZero_re]
  linarith only [Nat.cast_nonneg (α := ℝ) k]

lemma trivial_shift (k : ℕ) : trivZero k + 1 ≠ 0 := by
  intro h
  have hh := congrArg Complex.re h
  rw [Complex.add_re,Complex.one_re,Complex.zero_re] at hh
  linarith only [trivial_re k,hh]

def zeroFamily : Family Zero where
  r := root
  m i := (Mellin.multiplicity i : ℂ)
  re i := (riemannXi_zero_re_mem i.2).2.le
  ne i := riemannXi_zero_ne_zero i.2
  shift i := by
    intro h
    have he := congrArg Complex.re h
    rw [Complex.add_re,Complex.one_re,Complex.zero_re] at he
    have h0 : 0 < (root i).re := (riemannXi_zero_re_mem i.2).1
    linarith only [h0,he]
  sum := by
    apply denominator_summable
    · exact fun i => Or.inl (riemannXi_zero_re_mem i.2).1.le
    · exact (smooth_formula (by norm_num : (1:ℝ) ≤ 2) (Or.inl (by norm_num : (0:ℝ) < 1))
        (by simpa only [Complex.ofReal_one] using trivial_shift)).nontriv

def trivialFamily : Family ℕ where
  r := trivZero
  m _ := 1
  re i := by linarith only [trivial_re i]
  ne := trivZero_ne_zero
  shift := trivial_shift
  sum := by
    apply denominator_summable
    · exact fun i => Or.inr (trivial_re i)
    · simp only [one_mul]
      exact (smooth_formula (by norm_num : (1:ℝ) ≤ 2) (Or.inl (by norm_num : (0:ℝ) < 1))
        (by simpa only [Complex.ofReal_one] using trivial_shift)).triv

def lambda (n : ℕ) : ℂ := Λ n

variable (s : Test)

lemma prime_ramp {x : ℝ} (hx : 0 < x) (n : ℕ) :
    (x:ℂ) * primePart x 1 n = lambda n * ramp n x := by
  by_cases hn : 0 < n
  · by_cases he : (n:ℝ) < x
    · rw [primePart, below, ite_eq_left ⟨hn,he⟩, Real.rpow_one, ramp_right he.le,line,lambda]
      push_cast
      have hx' := Complex.ofReal_ne_zero.mpr hx.ne'
      field_simp
    · rw [primePart,below,ite_eq_right (fun h => he h.2),ramp_left (le_of_not_gt he)]
      simp
  · have h : n = 0 := by omega
    simp [primePart,lambda,h]

lemma prime_action {x : ℝ} (hx : x ∈ Set.Icc s.lo s.hi) :
    (x:ℂ) * (∑' n, primePart x 1 n) = s.arithmetic lambda x := by
  rw [tsum_eq_sum (s := range (⌊s.hi⌋₊+1)),Finset.mul_sum]
  · exact sum_congr rfl fun n _ => prime_ramp (s.pos hx) n
  · intro n hn
    have hn' : ¬(n:ℝ) < x := by
      intro he
      apply hn
      rw [mem_range,Nat.lt_succ_iff]
      exact Nat.le_floor (he.le.trans hx.2)
    rw [primePart,below,ite_eq_right (fun h => hn' h.2)]
    simp

lemma point_formula {x : ℝ} (hx : x ∈ Set.Icc s.lo s.hi) :
    Formula (fun z => primitive z x)
      (s.arithmetic lambda x + (Real.log (2*Real.pi):ℂ) * line 1 x) := by
  have h := (smooth_formula (s.hlo.le.trans hx.1) (Or.inl (by norm_num : (0:ℝ)<1))
    (by simpa only [Complex.ofReal_one] using trivial_shift)).smul (x:ℂ)
  refine h.congr (primitive_eq (s.pos hx) _) (fun _ => primitive_eq (s.pos hx) _)
    (fun _ => primitive_eq (s.pos hx) _) ?_
  rw [mul_add,prime_action s hx,line,Real.rpow_neg_one]
  push_cast
  have hx' := Complex.ofReal_ne_zero.mpr (s.pos hx).ne'
  field_simp

theorem compact_formula :
    Summable (fun i : Zero => (Mellin.multiplicity i : ℂ) * s.mellin (root i)) ∧
    Summable (fun k => s.mellin (trivZero k)) ∧
    s.weighted lambda = s.mellin 1 -
      (∑' i : Zero, (Mellin.multiplicity i : ℂ) * s.mellin (root i)) -
        ∑' k, s.mellin (trivZero k) := by
  classical
  have : Countable Zero := countable_riemannXi_zeros
  have ht : ∀ k, trivialFamily.entry s k = s.mellin (trivZero k) :=
    fun _ => one_mul _
  refine ⟨zeroFamily.summable_entry s,(trivialFamily.summable_entry s).congr ht,?_⟩
  rw [← tsum_congr ht]
  apply s.assembly zeroFamily trivialFamily _ (Real.log (2*Real.pi):ℂ)
  intro x hx
  have h := (point_formula s hx).identity
  have he : trivialFamily.total x = ∑' k, trivials (fun z => primitive z x) k :=
    tsum_congr fun _ => one_mul _
  have hu : zeroFamily.total x = ∑' i, zeros (fun z => primitive z x) i := rfl
  rw [he,hu,h]
  ring

end StrictPCE.Curved
end
end

-- PrimeError.PoissonTrivial
section
noncomputable section

open Real Filter

open StrictPCE.Mellin

namespace StrictPCE.Poisson

def Tail (x a : ℝ) : Prop := x ^ (-(a/4)) ≤ 1 / a^3

variable {x a t : ℝ}

lemma Tail.small (h : Tail x a) (hx : 1 ≤ x) (ha : 1 ≤ a) :
    x^(-a) ≤ 1/a^3 :=
  (rpow_le_rpow_of_exponent_le hx (show -a ≤ -(a/4) by linarith)).trans h

lemma Tail.small_one (h : Tail x a) (hx : 1 ≤ x) (ha : 1 ≤ a) :
    x^(-a) ≤ 1/a := by
  have hp : 0 < a := by linarith
  exact (h.small hx ha).trans (one_div_le_one_div_of_le hp
    (le_self_pow₀ ha (by decide : (3 : ℕ) ≠ 0)))

lemma Tail.small_mul (h : Tail x a) (hx : 1 ≤ x) (ha : 1 ≤ a) :
    x^(-a) * a ≤ 1/a := by
  have hp : 0 < a := by linarith
  apply (mul_le_mul_of_nonneg_right (h.small hx ha) hp.le).trans
  field_simp
  exact ha

lemma Tail.divide (h : Tail x a) (hx : 1 ≤ x) (ha : 1 ≤ a) (ht : 2 ≤ t)
    (hsep : 1 ≤ |-t+a|) :
    x^(-t) / |-t+a| ≤ 2/a * x^(-(t/2)) := by
  have hp : 0 < a := by linarith
  have hx' : 0 < x := by linarith
  have hsep' : 0 < |-t+a| := by linarith
  by_cases hs : t ≤ a/2
  · calc
      _ ≤ x^(-(t/2)) / (a/2) :=
        div_le_div₀ (by positivity)
          (rpow_le_rpow_of_exponent_le hx (by linarith)) (by positivity)
          (by linarith [le_abs_self (-t+a)])
      _ = _ := by ring
  · have ht' : x^(-(t/2)) ≤ 1/a :=
      (rpow_le_rpow_of_exponent_le hx (show -(t/2) ≤ -(a/4) by linarith)).trans
        ((show x^(-(a/4)) ≤ 1/a^3 from h).trans
          (one_div_le_one_div_of_le hp (le_self_pow₀ ha (by decide : (3:ℕ) ≠ 0))))
    apply (div_le_self (by positivity : 0 ≤ x^(-t)) hsep).trans
    rw [show -t = -(t/2) + -(t/2) by ring, rpow_add hx']
    exact mul_le_mul_of_nonneg_right
      (ht'.trans (div_le_div_of_nonneg_right (by norm_num) hp.le)) (by positivity)

lemma Tail.trivial_one (h : Tail x a) (hx : 1 ≤ x) (ha : 1 ≤ a) (ht : 2 ≤ t)
    (hsep : 1 ≤ |-t+a|) :
    |(residual x a (-t)).re| ≤ 3/a * x^(-(t/2)) + 2/a/t^2 := by
  have hp : 0 < a := by linarith
  have htp : 0 < t := by linarith
  have hx' : 0 < x := by linarith
  have hsp : 0 < |-t+a| := by linarith
  have hh : t ≤ (1+a) * |-t+a| := by
    nlinarith [neg_le_abs (-t+a)]
  have h1 : x^(-t) / (a+1- -t) ≤ (1/a)*x^(-(t/2)) := by
    rw [div_mul_eq_mul_div, one_mul]
    apply div_le_div₀ (by positivity) _ hp (by linarith)
    exact rpow_le_rpow_of_exponent_le hx (by linarith)
  have h2 : x^(-a)*a / (t*|-t+a|) ≤ 2/a/t^2 := by
    apply (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (h.small hx ha) hp.le) (by positivity : 0 ≤ t*|-t+a|)).trans
    have hx2 : t ≤ 2*a*|-t+a| := hh.trans (mul_le_mul_of_nonneg_right (by linarith) hsp.le)
    field_simp
    linarith
  have hi := residual_real hx' a (-t)
  rw [Complex.ofReal_neg] at hi
  rw [hi, Complex.ofReal_re, mul_add, mul_one_div, mul_one_div]
  apply (abs_add_le _ _).trans
  apply add_le_add
  · apply (abs_add_le _ _).trans
    rw [abs_div, abs_div, abs_of_pos (by positivity : 0 < x^(-t)),
      abs_of_pos (by linarith : 0 < a+1- -t)]
    exact (add_le_add h1 (h.divide hx ha ht hsep)).trans_eq (by ring)
  · rw [abs_div, abs_mul (-t), abs_neg, abs_of_pos htp, abs_of_pos (by positivity : 0 < x^(-a)*a)]
    exact h2

def trivialTerm (x a : ℝ) (k : ℕ) : ℂ :=
  residual x a (-(2 * ((k : ℝ)+1) : ℝ))

def major (x a : ℝ) (k : ℕ) : ℝ :=
  3/a * (x⁻¹)^ (k+1) + (1/a) * trivialMajorant k

lemma Tail.trivial (h : Tail x a) (hx : 1 ≤ x) {r : ℕ} (hr : 1 ≤ r)
    (he : a = oddParam r) (k : ℕ) : |(trivialTerm x a k).re| ≤ major x a k := by
  have ha : 1 ≤ a := by rw [he]; linarith [oddParam_ge hr]
  have hp : 0 < a := by linarith
  have hs := odd_separation r k
  rw [← he] at hs
  unfold trivialTerm major
  apply (h.trivial_one hx ha (by have := Nat.cast_nonneg (α := ℝ) k; linarith) hs).trans
  rw [show 2*((k:ℝ)+1)/2 = ↑(k+1:ℕ) by push_cast; ring,
    rpow_neg (by linarith : 0 ≤ x), rpow_natCast, inv_pow]
  apply add_le_add_right
  rw [trivialMajorant]
  field_simp
  norm_num

lemma major_hasSum (hx : 1 < x) (a : ℝ) :
    HasSum (major x a)
      (3/a * (1/(x-1)) + (1/a)*(∑' k, trivialMajorant k)) := by
  have hx' : 0 < x := by linarith
  have hi : x⁻¹ < 1 := inv_lt_one_of_one_lt₀ hx
  have hg := (hasSum_geometric_of_lt_one (by positivity : 0 ≤ x⁻¹) hi).mul_right x⁻¹
  have he : (1 - x⁻¹)⁻¹ * x⁻¹ = 1/(x-1) := by
    rw [← mul_inv, sub_mul, one_mul, inv_mul_cancel₀ hx'.ne', one_div]
  rw [he] at hg
  unfold major
  simpa only [pow_succ] using
    (hg.mul_left (3/a)).add (trivialMajorant_summable.hasSum.mul_left (1/a))

lemma Tail.trivial_sum (h : Tail x a) (hx : 1 < x) {r : ℕ} (hr : 1 ≤ r)
    (he : a = oddParam r) :
    |∑' k, (trivialTerm x a k).re| ≤
      3/a * (1/log x) + (1/a)*(∑' k, trivialMajorant k) := by
  have hp : 0 < a := by rw [he]; linarith [oddParam_ge hr]
  have hs := major_hasSum hx a
  apply (abs_tsum_le_of_majorant hs.summable (h.trivial hx.le hr he)).trans
  rw [hs.tsum_eq]
  exact add_le_add_left (mul_le_mul_of_nonneg_left
    (one_div_le_one_div_of_le (log_pos hx) (log_le_sub_one_of_pos (by linarith))) (by positivity)) _

end StrictPCE.Poisson
end
end

-- PrimeError.PoissonEstimate
section
open StrictPCE.Mellin

namespace StrictPCE.Poisson

noncomputable section

def errorConstant : ℝ := 11 + trivialTotal

private theorem trivialTotal_nonneg : 0 ≤ trivialTotal :=
  tsum_nonneg fun k => by unfold trivialMajorant; positivity

lemma errorConstant_ge : 11 ≤ errorConstant :=
  le_add_of_nonneg_right trivialTotal_nonneg

private theorem error_numerator {x : ℝ} (hx : 1 < x) :
    2*x + 4 + 3 * (1 / Real.log x) + trivialTotal ≤
      (errorConstant - 1) * (1 + √x + 1 / Real.log x) * √x := by
  have hx' := zero_lt_one.trans hx
  have hs := Real.one_le_sqrt.mpr hx.le
  have hl := (one_div_pos.mpr (Real.log_pos hx)).le
  have hls := le_mul_of_one_le_right hl hs
  have he := le_mul_of_one_le_right trivialTotal_nonneg
    (one_le_mul_of_one_le_of_one_le (show 1 ≤ 1 + √x + 1 / Real.log x by linarith) hs)
  unfold errorConstant
  linarith only [hs, hl, hls, he, Real.sq_sqrt hx'.le, sq_nonneg (√x)]

theorem real_transform_bound {T a x C P J Z V S : ℝ}
    (hT : 0 < T) (ha : T ≤ a) (hx : 1 < x) (hC : |C| ≤ 2/a) (hP : 0 ≤ P)
    (hJ : |J| ≤ 2*x/a + 1/a) (hZ : |Z - √x*S| ≤ 1/a)
    (hV : |V| ≤ 3/a * (1/Real.log x) + 1/a * trivialTotal)
    (he : P + C = J - Z - V) :
    |S| ≤ P / √x + (errorConstant - 1)/T * (1 + √x + 1/Real.log x) := by
  have hx' := zero_lt_one.trans hx
  have hs := Real.sqrt_pos_of_pos hx'
  have hb : √x * |S| ≤ P + (2*x + 4 + 3 * (1 / Real.log x) + trivialTotal) / a := by
    rw [← abs_of_pos hs, ← abs_mul]
    simp only [div_eq_mul_inv] at hC hJ hZ hV ⊢
    have hc := abs_le.mp hC
    have hj := abs_le.mp hJ
    have hz := abs_le.mp hZ
    have hv := abs_le.mp hV
    apply abs_le.mpr
    constructor <;> linarith
  apply (mul_le_mul_iff_right₀ hs).mp
  rw [mul_add, mul_div_cancel₀ _ hs.ne']
  apply hb.trans
  apply add_le_add le_rfl
  have hl := Real.log_pos hx
  have ht := trivialTotal_nonneg
  apply (div_le_div_of_nonneg_left (by positivity) hT ha).trans
  exact (div_le_div_of_nonneg_right (error_numerator hx) hT.le).trans_eq (by ring)

end

end StrictPCE.Poisson
end

-- PrimeError.PoissonTail
section
open Filter

open scoped Topology

namespace StrictPCE.Poisson

variable {u v : ℕ} {a T : ℝ}

theorem log_quotient_gap (hv : 1 ≤ v) (hu : v < u) :
    1 / (u : ℝ) ≤ Real.log ((u : ℝ) / v) := by
  have hv' : 0 < (v : ℝ) := Nat.cast_pos.mpr hv
  have hu' : 0 < (u : ℝ) := Nat.cast_pos.mpr (by omega)
  have hgap : (v : ℝ) + 1 ≤ u := by exact_mod_cast Nat.succ_le_of_lt hu
  have he := Real.log_le_sub_one_of_pos (div_pos hv' hu')
  rw [Real.log_div hv'.ne' hu'.ne'] at he
  rw [Real.log_div hu'.ne' hv'.ne']
  have h1 : 1 / (u : ℝ) ≤ 1 - (v : ℝ) / u := by field_simp; linarith
  linarith

theorem small_power_exp (hT : 0 < T) (hv : 1 ≤ v) (hu : v < u)
    (hut : (u : ℝ) ≤ T^(7/12 : ℝ)) (ha : T ≤ a) :
    ((u : ℝ) / v)^(-(a/4)) ≤ Real.exp (-(1/4) * a^(5/12 : ℝ)) := by
  have hv' : 0 < (v : ℝ) := Nat.cast_pos.mpr hv
  have hu' : 0 < (u : ℝ) := Nat.cast_pos.mpr (by omega)
  have ha' := hT.trans_le ha
  have hua := hut.trans (Real.rpow_le_rpow hT.le ha (by norm_num : (0 : ℝ) ≤ 7/12))
  rw [Real.rpow_def_of_pos (div_pos hu' hv'), Real.exp_le_exp, mul_neg, neg_mul, neg_le_neg_iff]
  calc
    _ = 1 / a^(7/12 : ℝ) * (a/4) := by
      rw [show (5/12 : ℝ) = 1 - 7/12 by norm_num, Real.rpow_sub ha', Real.rpow_one]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((one_div_le_one_div_of_le hu' hua).trans (log_quotient_gap hv hu)) (by positivity)

private theorem scalar_tail :
    ∀ᶠ a : ℝ in atTop, Real.exp (-(1/4) * a^(5/12 : ℝ)) ≤ 1 / a^3 := by
  have he := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (36/5) (1/4) (by norm_num)).comp
    (tendsto_rpow_atTop (show 0 < (5/12 : ℝ) by norm_num))
  filter_upwards [eventually_gt_atTop (0 : ℝ), he.eventually (gt_mem_nhds zero_lt_one)]
    with a ha ht
  change (a^(5/12 : ℝ))^(36/5 : ℝ) * Real.exp (-(1/4) * a^(5/12 : ℝ)) < 1 at ht
  rw [← Real.rpow_mul ha.le, show (5/12 : ℝ) * (36/5) = (↑(3 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast] at ht
  exact (le_div_iff₀' (by positivity : 0 < a^3)).mpr ht.le

theorem small_power_eventually :
    ∀ᶠ T : ℝ in atTop, ∀ {u v : ℕ} {a : ℝ}, 1 ≤ v → v < u →
      (u : ℝ) ≤ T^(7/12 : ℝ) → T ≤ a → ((u : ℝ) / v)^(-(a/4)) ≤ 1 / a^3 := by
  obtain ⟨a₀, ha₀⟩ := eventually_atTop.mp scalar_tail
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop a₀] with T hT hT'
  intro u v a hv hu hut ha
  exact (small_power_exp hT hv hu hut ha).trans (ha₀ a (hT'.trans ha))

end StrictPCE.Poisson
end

-- integration.PoissonTransform
section
noncomputable section

open Real Filter ArithmeticFunction

open SchoenfeldRH SchoenfeldRH.Explicit StrictPCE.Mellin

namespace StrictPCE.Poisson

def term (a u : ℝ) (ρ : Zero) : ℝ :=
  (Mellin.multiplicity ρ : ℝ) * (weight a (root ρ).im * cos (u * (root ρ).im))

def transform (a u : ℝ) : ℝ := ∑' ρ, term a u ρ

variable {T a x : ℝ}

theorem term_summable (hRH : RiemannHypothesis) (ha : 1 ≤ a) (u : ℝ) :
    Summable (term a u) := by
  have hb : 0 < beta a := by unfold beta; linarith
  have hp : Summable (poissonTerm root Mellin.multiplicity (beta a)) :=
    (hasSum_poisson hRH hb).summable
  apply Summable.of_norm_bounded (hp.mul_left 2)
  intro ρ
  have hm : 0 ≤ (Mellin.multiplicity ρ : ℝ) := by positivity
  unfold term poissonTerm
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hm, abs_mul, abs_of_nonneg (weight_nonneg ha _)]
  apply (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right (weight_nonneg ha _) (abs_cos_le_one _)) hm).trans_eq
  rw [weight]
  ring

theorem transform_even (a u : ℝ) : transform a (-u) = transform a u := by
  simp only [transform, term, neg_mul, cos_neg]

lemma term_error (hRH : RiemannHypothesis) (hx : 0 < x) (ha : 1 ≤ a) (ρ : Zero) :
    |(zeros (residual x a) ρ).re - √x * term a (log x) ρ| ≤
      (x^(-a)*a) * squareTerm root Mellin.multiplicity ρ := by
  have hz : (root ρ).re = 1/2 := riemannXi_zero_re_of_RH hRH ρ.property
  have hm : 0 ≤ (Mellin.multiplicity ρ : ℝ) := by positivity
  unfold zeros term squareTerm
  rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul, mul_left_comm (√x),
      ← mul_sub, abs_mul, abs_of_nonneg hm]
  exact (mul_le_mul_of_nonneg_left (residual_critical hx ha hz) hm).trans_eq (by ring)

theorem transform_error (hRH : RiemannHypothesis) (hx : 1 < x) (ha : 1 ≤ a)
    (ht : Tail x a) (hz : Summable (zeros (residual x a))) :
    |(∑' ρ, zeros (residual x a) ρ).re - √x * transform a (log x)| ≤ 1/a := by
  have hp : 0 < a := by linarith
  have hx' := zero_lt_one.trans hx
  have hs : Summable (squareTerm root Mellin.multiplicity) := summable_zero_inv_norm_sq hRH
  have he : ∑' ρ, squareTerm root Mellin.multiplicity ρ ≤ 1/20 := tsum_zero_inv_norm_sq_le hRH
  have hm := abs_tsum_le_of_majorant (hs.mul_left (x^(-a)*a)) (term_error hRH hx' ha)
  rw [Summable.tsum_sub (Complex.hasSum_re hz.hasSum).summable
    ((term_summable hRH ha _).mul_left _), ← Complex.re_tsum hz, tsum_mul_left,
    tsum_mul_left] at hm
  exact hm.trans ((mul_le_of_le_one_right (by positivity : 0 ≤ x^(-a)*a)
    (he.trans (by norm_num))).trans (ht.small_mul hx.le ha))

def parameter (T : ℝ) := oddParam ⌊T⌋₊

theorem parameter_bounds (hT : 1 ≤ T) :
    T ≤ parameter T ∧ 3 ≤ parameter T ∧ beta (parameter T) ≤ 4*T := by
  have h := Nat.lt_floor_add_one T
  have h' := Nat.floor_le (by linarith : 0 ≤ T)
  have h₁ : 1 ≤ ⌊T⌋₊ := Nat.le_floor (by norm_num; exact hT)
  have h₂ := oddParam_ge h₁
  unfold parameter
  refine ⟨?_,h₂,?_⟩
  · unfold oddParam
    linarith
  · unfold beta oddParam
    linarith

end StrictPCE.Poisson
end
end

-- integration.XiReflection
section
noncomputable section

open Finset Filter Topology

namespace StrictPCE.Mellin

abbrev XiRoot := {z : ℂ // Complex.riemannXi z = 0}

def xiReflection (ρ : XiRoot) : XiRoot :=
  ⟨1 - ρ.1, (Complex.riemannXi_one_sub _).trans ρ.2⟩

theorem xiReflection_involutive : Function.Involutive xiReflection := by
  intro ρ
  exact Subtype.ext (sub_sub_cancel 1 ρ.1)

@[simp] theorem xiReflection_im (ρ : XiRoot) : (xiReflection ρ).1.im = -ρ.1.im := by
  simp [xiReflection]

theorem xiReflection_order (ρ : XiRoot) :
    analyticOrderNatAt Complex.riemannXi (xiReflection ρ).1 =
      analyticOrderNatAt Complex.riemannXi ρ.1 := by
  let g : ℂ → ℂ := fun w => 1 - w
  have hg : AnalyticAt ℂ g ρ.1 := by unfold g; fun_prop
  have hg' : deriv g ρ.1 ≠ 0 := by simp [g]
  have he : Complex.riemannXi ∘ g = Complex.riemannXi :=
    funext fun z => Complex.riemannXi_one_sub z
  have h := analyticOrderAt_comp_of_deriv_ne_zero (f := Complex.riemannXi) hg hg'
  rw [he] at h
  exact congrArg ENat.toNat h.symm

private def xiFactor (z : ℂ) : ℂ := 2 / (z * (z - 1)) * (Complex.Gammaℝ z)⁻¹

private theorem zeta_eq_xi_factor {z : ℂ} (h0 : z ≠ 0) (h1 : z ≠ 1) :
    riemannZeta z = Complex.riemannXi z * xiFactor z := by
  rw [Complex.riemannXi_eq_mul_completedRiemannZeta h0 h1, riemannZeta_def_of_ne_zero h0,
    xiFactor, div_eq_mul_inv (completedRiemannZeta z)]
  have hs := sub_ne_zero.mpr h1
  field_simp

private theorem xiFactor_ne_zero {z : ℂ} (h0 : 0 < z.re) (h1 : z.re < 1) :
    xiFactor z ≠ 0 := by
  have nz : z ≠ 0 := by rintro rfl; simp at h0
  have n1 : z ≠ 1 := by rintro rfl; simp at h1
  exact mul_ne_zero (div_ne_zero two_ne_zero (mul_ne_zero nz (sub_ne_zero.mpr n1)))
    (inv_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos h0))

theorem zeta_zero_iff_xi_zero {z : ℂ} (h0 : 0 < z.re) (h1 : z.re < 1) :
    riemannZeta z = 0 ↔ Complex.riemannXi z = 0 := by
  have nz : z ≠ 0 := by rintro rfl; simp at h0
  have n1 : z ≠ 1 := by rintro rfl; simp at h1
  rw [zeta_eq_xi_factor nz n1, mul_eq_zero]
  exact or_iff_left (xiFactor_ne_zero h0 h1)

theorem zeta_order_eq_xi_order {z : ℂ} (h0 : 0 < z.re) (h1 : z.re < 1) :
    analyticOrderNatAt riemannZeta z = analyticOrderNatAt Complex.riemannXi z := by
  have nz : z ≠ 0 := by rintro rfl; simp at h0
  have n1 : z ≠ 1 := by rintro rfl; simp at h1
  have he : riemannZeta =ᶠ[𝓝 z] Complex.riemannXi * xiFactor := by
    filter_upwards [eventually_ne_nhds nz, eventually_ne_nhds n1] with w hw hw'
    exact zeta_eq_xi_factor hw hw'
  have hξ : AnalyticAt ℂ Complex.riemannXi z :=
    Complex.differentiable_riemannXi.analyticAt z
  have hG : AnalyticAt ℂ (fun w => (Complex.Gammaℝ w)⁻¹) z :=
    Complex.differentiable_Gammaℝ_inv.analyticAt z
  have hu : AnalyticAt ℂ xiFactor z := by
    have hp : AnalyticAt ℂ (fun w : ℂ => 2 / (w * (w - 1))) z := by
      have hs : z - 1 ≠ 0 := sub_ne_zero.mpr n1
      fun_prop (disch := first | assumption | exact mul_ne_zero nz hs)
    exact hp.fun_mul hG
  unfold analyticOrderNatAt
  rw [analyticOrderAt_congr he, analyticOrderAt_mul hξ hu,
    hu.analyticOrderAt_eq_zero.mpr (xiFactor_ne_zero h0 h1), add_zero]

private theorem finite_positive_roots (T : ℝ) :
    Set.Finite {ρ : XiRoot | 0 < ρ.1.im ∧ ρ.1.im ≤ T} := by
  obtain ⟨Z, hZ, _⟩ := Conjectures.Goldbach.ZetaZeroCountExplicit (max 3 T) (le_max_left _ _)
  have hf : Set.Finite ((fun ρ : XiRoot => ρ.1) ⁻¹' (Z : Set ℂ)) :=
    Z.finite_toSet.preimage Subtype.val_injective.injOn
  refine hf.subset ?_
  intro ρ hρ
  obtain ⟨h0, h1⟩ := SchoenfeldRH.riemannXi_eq_zero_re ρ.2
  exact (hZ ρ.1).mpr ⟨h0, h1, hρ.1, hρ.2.trans (le_max_right _ _),
    (zeta_zero_iff_xi_zero h0 h1).mpr ρ.2⟩

def positiveRoots (T : ℝ) : Finset XiRoot := (finite_positive_roots T).toFinset

@[simp] theorem mem_positiveRoots (T : ℝ) (ρ : XiRoot) :
    ρ ∈ positiveRoots T ↔ 0 < ρ.1.im ∧ ρ.1.im ≤ T := by
  simp [positiveRoots]

def xiCount (T : ℝ) : ℕ := ∑ ρ ∈ positiveRoots T, analyticOrderNatAt Complex.riemannXi ρ.1

theorem xiCount_explicit (T : ℝ) (hT : 3 ≤ T) :
    |(xiCount T : ℝ) - (T / (2 * Real.pi) * Real.log (T / (2 * Real.pi * Real.exp 1)) + 7 / 8)|
      ≤ 0.2 * Real.log T + 5 := by
  obtain ⟨Z, hZ, h⟩ := Conjectures.Goldbach.ZetaZeroCountExplicit T hT
  have he : xiCount T = ∑ z ∈ Z, analyticOrderNatAt riemannZeta z := by
    unfold xiCount
    refine sum_bij (fun ρ _ => ρ.1) ?_ ?_ ?_ ?_
    · intro ρ hρ
      obtain ⟨h0,h1⟩ := SchoenfeldRH.riemannXi_eq_zero_re ρ.2
      obtain ⟨hpos, hle⟩ := (mem_positiveRoots T ρ).mp hρ
      exact (hZ ρ.1).mpr ⟨h0,h1,hpos,hle,(zeta_zero_iff_xi_zero h0 h1).mpr ρ.2⟩
    · exact fun _ _ _ _ e => Subtype.ext e
    · intro z hz
      obtain ⟨h0,h1,hpos,hle,heq⟩ := (hZ z).mp hz
      exact ⟨⟨z, (zeta_zero_iff_xi_zero h0 h1).mp heq⟩,
        (mem_positiveRoots T _).mpr ⟨hpos, hle⟩, rfl⟩
    · intro ρ _
      obtain ⟨h0,h1⟩ := SchoenfeldRH.riemannXi_eq_zero_re ρ.2
      exact (zeta_order_eq_xi_order h0 h1).symm
  rwa [he]

end StrictPCE.Mellin
end
end
