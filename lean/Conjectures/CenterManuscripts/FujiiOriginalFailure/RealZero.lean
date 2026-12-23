import Mathlib

/-
Adapted from GFRIEND-Eunha-Yuju/fujii-conjectures-lean at 8bbc4a8a765f08fa74e2c6d929ef8b6f70507e15.
SPDX-License-Identifier: Apache-2.0
-/

open Complex Set Filter
open scoped ComplexConjugate
namespace LeanLab.PNTPort.DirichletZF
lemma im_eq_zero_of_sq {N : ℕ} {χ : DirichletCharacter ℂ N} (hχ2 : χ ^ 2 = 1) (n : ℕ) :
    (χ n).im = 0 := by
  have h : (χ n) ^ 2 = (1 : DirichletCharacter ℂ N) n := by
    rw [← hχ2]; simp [pow_two]
  set z := χ n
  have hz : z ^ 2 = 0 ∨ z ^ 2 = 1 := by
    rw [h]
    by_cases hu : IsUnit (n : ZMod N)
    · right; exact MulChar.one_apply hu
    · left; exact MulChar.map_nonunit _ hu
  have hre : (z ^ 2).re = z.re ^ 2 - z.im ^ 2 := by rw [pow_two, mul_re]; ring
  have him : (z ^ 2).im = 2 * z.re * z.im := by rw [pow_two, mul_im]; ring
  rcases hz with h0 | h1
  · rw [h0] at hre him
    simp at hre him
    rcases him with h | h
    · rw [h] at hre; nlinarith [sq_nonneg z.im]
    · exact h
  · rw [h1] at hre him
    simp at hre him
    rcases him with h | h
    · rw [h] at hre; nlinarith [sq_nonneg z.im]
    · exact h


variable {N : ℕ} [NeZero N]
theorem LFunction_conj {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) (h2 : χ ^ 2 = 1) (s : ℂ) :
    DirichletCharacter.LFunction χ (conj s) = conj (DirichletCharacter.LFunction χ s) := by
  have hL := DirichletCharacter.differentiable_LFunction hχ
  have hg_an : AnalyticOnNhd ℂ (fun z ↦ conj (DirichletCharacter.LFunction χ (conj z))) univ :=
    DifferentiableOn.analyticOnNhd
      (fun z _ ↦ (differentiableAt_conj_conj_iff.mpr (hL (conj z))).differentiableWithinAt)
      isOpen_univ
  have hf_an : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) univ :=
    hL.differentiableOn.analyticOnNhd isOpen_univ
  have hgz (z : ℂ) (hz : 1 < z.re) :
      conj (DirichletCharacter.LFunction χ (conj z)) = DirichletCharacter.LFunction χ z := by
    rw [DirichletCharacter.LFunction_eq_LSeries χ (by rwa [conj_re]),
      DirichletCharacter.LFunction_eq_LSeries χ hz, LSeries, LSeries, conj_tsum]
    refine tsum_congr fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, map_div₀,
      ← conj_cpow _ _ (by rw [natCast_arg]; positivity), conj_natCast]
    congr 1
    have him := im_eq_zero_of_sq h2 n
    apply Complex.ext <;> simp [him]
  have heq : EqOn (fun z ↦ conj (DirichletCharacter.LFunction χ (conj z)))
      (DirichletCharacter.LFunction χ) univ := by
    refine hg_an.eqOn_of_preconnected_of_eventuallyEq hf_an isPreconnected_univ (mem_univ 2) ?_
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (2 : ℂ) ∈ {z : ℂ | (1 : ℝ) < z.re} by norm_num)] with z hz
    exact hgz z hz
  have := heq (mem_univ (conj s))
  simp only [conj_conj] at this
  exact this.symm


end LeanLab.PNTPort.DirichletZF
