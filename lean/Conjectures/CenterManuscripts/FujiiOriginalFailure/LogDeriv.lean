import Conjectures.CenterManuscripts.FujiiOriginalFailure.Growth

/-
Adapted from GFRIEND-Eunha-Yuju/fujii-conjectures-lean at 8bbc4a8a765f08fa74e2c6d929ef8b6f70507e15.
SPDX-License-Identifier: Apache-2.0
-/

open Complex Set Filter Metric
open scoped ArithmeticFunction.Moebius
namespace LeanLab.PNTPort.DirichletZF
variable {N : ℕ} [NeZero N]
noncomputable def Z : ℝ := ∑' n : ℕ, ‖LSeries.term 1 ((3 : ℂ) / 2) n‖

lemma summable_Z : Summable fun n : ℕ ↦ ‖LSeries.term 1 ((3 : ℂ) / 2) n‖ :=
  (LSeriesSummable_one_iff.mpr (by norm_num)).norm

lemma one_le_Z : 1 ≤ Z := by
  have h1 : ‖LSeries.term 1 ((3 : ℂ) / 2) 1‖ = 1 := by simp [LSeries.term]
  rw [← h1]
  exact summable_Z.le_tsum 1 (fun n _ ↦ norm_nonneg _)

lemma Z_pos : 0 < Z := lt_of_lt_of_le one_pos one_le_Z


lemma norm_LSeries_le_Z {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1) (t : ℝ) :
    ‖LSeries f ((3 : ℂ) / 2 + I * t)‖ ≤ Z := by
  set s : ℂ := (3 : ℂ) / 2 + I * t
  have hb : ∀ n, ‖LSeries.term f s n‖ ≤ ‖LSeries.term 1 ((3 : ℂ) / 2) n‖ := fun n ↦
    (LSeries.norm_term_le s (g := 1) (by simpa using hf n)).trans
      (LSeries.norm_term_le_of_re_le_re _ (by simp [s]) n)
  have hs : Summable fun n ↦ ‖LSeries.term f s n‖ :=
    summable_Z.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hb
  calc ‖LSeries f s‖ = ‖∑' n, LSeries.term f s n‖ := rfl
    _ ≤ ∑' n, ‖LSeries.term f s n‖ := norm_tsum_le_tsum_norm hs
    _ ≤ Z := hs.tsum_le_tsum hb summable_Z

lemma re_c (t : ℝ) : ((3 : ℂ) / 2 + I * t).re = 3 / 2 := by simp


lemma norm_LFunction_ge (χ : DirichletCharacter ℂ N) (t : ℝ) :
    1 / Z ≤ ‖DirichletCharacter.LFunction χ ((3 : ℂ) / 2 + I * t)‖ := by
  have hs : 1 < ((3 : ℂ) / 2 + I * t).re := by rw [re_c]; norm_num
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
  have h := DirichletCharacter.LSeries.mul_mu_eq_one χ hs
  have hb : ‖LSeries ((fun k : ℕ ↦ χ (k : ZMod N)) * (fun k : ℕ ↦ (ArithmeticFunction.moebius k : ℂ))) ((3 : ℂ) / 2 + I * t)‖ ≤ Z := by
    refine norm_LSeries_le_Z (fun n ↦ ?_) t
    simp only [Pi.mul_apply, norm_mul]
    have h1 := χ.norm_le_one n
    have h2 : ‖((μ n : ℤ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    nlinarith [norm_nonneg (χ n), norm_nonneg ((μ n : ℤ) : ℂ)]
  have hprod : ‖LSeries (fun k : ℕ ↦ χ (k : ZMod N)) ((3 : ℂ) / 2 + I * t)‖ *
      ‖LSeries ((fun k : ℕ ↦ χ (k : ZMod N)) * (fun k : ℕ ↦ (ArithmeticFunction.moebius k : ℂ))) ((3 : ℂ) / 2 + I * t)‖ = 1 := by
    rw [← norm_mul, h, norm_one]
  rw [div_le_iff₀ Z_pos]
  nlinarith [norm_nonneg (LSeries (fun k : ℕ ↦ χ (k : ZMod N)) ((3 : ℂ) / 2 + I * t))]

lemma LFunction_c_ne_zero (χ : DirichletCharacter ℂ N) (t : ℝ) :
    DirichletCharacter.LFunction χ ((3 : ℂ) / 2 + I * t) ≠ 0 := by
  intro h
  have := norm_LFunction_ge χ t
  rw [h, norm_zero] at this
  have := Z_pos
  have : 0 < 1 / Z := by positivity
  linarith


lemma norm_LFunction_disc {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) (t : ℝ) {z : ℂ}
    (hz : ‖z‖ ≤ 5 / 6) :
    ‖DirichletCharacter.LFunction χ (z + ((3 : ℂ) / 2 + I * t))‖ ≤ 2 * N * (|t| + 3) := by
  set s := z + ((3 : ℂ) / 2 + I * t) with hs
  have hzre : |z.re| ≤ 5 / 6 := (Complex.abs_re_le_norm z).trans hz
  have hre : 2 / 3 ≤ s.re := by
    rw [hs, add_re, re_c]; linarith [(abs_le.mp hzre).1]
  have hnorm : ‖s‖ ≤ |t| + 3 := by
    have h1 : ‖(3 : ℂ) / 2‖ = 3 / 2 := by
      rw [norm_div]; simp
    have h2 : ‖I * (t : ℂ)‖ = |t| := by simp
    calc ‖s‖ ≤ ‖z‖ + (‖(3 : ℂ) / 2‖ + ‖I * (t : ℂ)‖) :=
          (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
      _ ≤ |t| + 3 := by rw [h1, h2]; linarith
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  calc ‖DirichletCharacter.LFunction χ s‖ ≤ N * ‖s‖ / s.re :=
        norm_LFunction_le hχ (by linarith)
    _ ≤ N * (|t| + 3) / (2 / 3) := by
        apply div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnorm hN) (by norm_num) hre
    _ ≤ 2 * N * (|t| + 3) := by
        rw [div_le_iff₀ (by norm_num)]; nlinarith [abs_nonneg t]


noncomputable def fShift (χ : DirichletCharacter ℂ N) (t : ℝ) : ℂ → ℂ :=
  fun z ↦ DirichletCharacter.LFunction χ (z + ((3 : ℂ) / 2 + I * t))

lemma fShift_differentiable {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) (t : ℝ) :
    Differentiable ℂ (fShift χ t) :=
  (DirichletCharacter.differentiable_LFunction hχ).comp (differentiable_id.add_const _)

lemma fShift_analyticAt {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) (t : ℝ) (z : ℂ) :
    AnalyticAt ℂ (fShift χ t) z :=
  (fShift_differentiable hχ t).analyticAt z

lemma fShift_zero_ne (χ : DirichletCharacter ℂ N) (t : ℝ) : fShift χ t 0 ≠ 0 := by
  simpa [fShift] using LFunction_c_ne_zero χ t


end LeanLab.PNTPort.DirichletZF
