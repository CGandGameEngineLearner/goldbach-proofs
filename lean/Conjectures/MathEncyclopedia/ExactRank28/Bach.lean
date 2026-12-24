import Mathlib
import Conjectures.MathEncyclopedia.ExactRank28.Growth
import Conjectures.MathEncyclopedia.ExactRank28.Foundations
import Conjectures.MathEncyclopedia.ExactRank28.Theta
import Conjectures.MathEncyclopedia.ExactRank28.Zeros

/-
SPDX-License-Identifier: Apache-2.0
Port for Lean4 v4.36.0. Changes include module layout, explicit types and replacement proofs.
Copyright 2026 Touko Ursin and upstream contributors.
Source ToukoUrsin/elkies-rank-28 735c85d71cfe76cd33e8e3d6c03b0d310c110da8,
including MichaelStollBayreuth/EllipticCurves and the Bach class group library.
AxiomMath/DedekindZetaZeroFree 15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4.
Project reference lsernau/abc-lean 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
Distributed AS IS without warranties or conditions of any kind.
See the entry file for notices and license.
-/

-- BachClassGroup.CriticalClassB
section
noncomputable section

open NumberField Filter Topology DedekindZetaZeroFree
open scoped NumberField ComplexConjugate Classical

namespace Bach

namespace CCB

lemma norm_le_of_deriv_le {L : ℂ → ℂ} (hL : Differentiable ℂ L) {σ₀ T M : ℝ}
    (hM : ∀ z : ℂ, σ₀ ≤ z.re → |z.im| ≤ T → ‖deriv L z‖ ≤ M * ‖L z‖)
    {p q : ℂ} (hp : σ₀ ≤ p.re) (hq : σ₀ ≤ q.re) (hpT : |p.im| ≤ T) (hqT : |q.im| ≤ T) :
    ‖L q‖ ≤ ‖L p‖ * Real.exp (M * ‖q - p‖) := by
  have hmem : ∀ t : ℝ, t ∈ Set.Ico (0 : ℝ) 1 →
      σ₀ ≤ (p + (t : ℂ) * (q - p)).re ∧ |(p + (t : ℂ) * (q - p)).im| ≤ T := by
    intro t ht
    obtain ⟨ht0, ht1⟩ := ht
    rw [abs_le] at hpT hqT ⊢
    simp only [Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
      Complex.sub_re, Complex.sub_im]
    have h1t : 0 ≤ 1 - t := by linarith
    refine ⟨?_, ?_, ?_⟩
    · nlinarith [mul_nonneg ht0 (sub_nonneg.2 hq), mul_nonneg h1t (sub_nonneg.2 hp)]
    · nlinarith [mul_nonneg ht0 (sub_nonneg.2 hqT.1), mul_nonneg h1t (sub_nonneg.2 hpT.1)]
    · nlinarith [mul_nonneg ht0 (sub_nonneg.2 hqT.2), mul_nonneg h1t (sub_nonneg.2 hpT.2)]
  have hderiv : ∀ t : ℝ, HasDerivAt (fun t : ℝ => L (p + (t : ℂ) * (q - p)))
      (deriv L (p + (t : ℂ) * (q - p)) * (q - p)) t := by
    intro t
    have h1 : HasDerivAt (fun z : ℂ => p + z * (q - p)) (q - p) (t : ℂ) := by
      simpa using ((hasDerivAt_id (t : ℂ)).mul_const (q - p)).const_add p
    have h2 : HasDerivAt (fun z : ℂ => L (p + z * (q - p)))
        (deriv L (p + (t : ℂ) * (q - p)) * (q - p)) (t : ℂ) :=
      (hL (p + (t : ℂ) * (q - p))).hasDerivAt.comp (t : ℂ) h1
    exact h2.comp_ofReal
  have hcont : ContinuousOn (fun t : ℝ => L (p + (t : ℂ) * (q - p))) (Set.Icc 0 1) :=
    fun t _ => (hderiv t).continuousAt.continuousWithinAt
  have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      ‖deriv L (p + (t : ℂ) * (q - p)) * (q - p)‖ ≤
        M * ‖q - p‖ * ‖L (p + (t : ℂ) * (q - p))‖ + 0 := by
    intro t ht
    obtain ⟨h1, h2⟩ := hmem t ht
    have h3 := hM _ h1 h2
    rw [norm_mul, add_zero]
    calc ‖deriv L (p + (t : ℂ) * (q - p))‖ * ‖q - p‖
        ≤ M * ‖L (p + (t : ℂ) * (q - p))‖ * ‖q - p‖ :=
          mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
      _ = M * ‖q - p‖ * ‖L (p + (t : ℂ) * (q - p))‖ := by ring
  have hb := norm_le_gronwallBound_of_norm_deriv_right_le
    (f := fun t : ℝ => L (p + (t : ℂ) * (q - p)))
    (f' := fun t : ℝ => deriv L (p + (t : ℂ) * (q - p)) * (q - p))
    (δ := ‖L p‖) (K := M * ‖q - p‖) (ε := 0) (a := 0) (b := 1) hcont
    (fun t _ => (hderiv t).hasDerivWithinAt) (by simp) hbound 1 (by simp)
  rw [gronwallBound_ε0] at hb
  simpa using hb

structure LData (L : ℂ → ℂ) : Prop where
  diff : Differentiable ℂ L
  strip : ∃ A : ℕ, ∀ w : ℂ, 0 ≤ w.re → w.re ≤ 4 → ‖L w‖ ≤ (4 + |w.im|) ^ A
  logd : ∀ σ₀ : ℝ, 1 / 2 < σ₀ → ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, σ₀ ≤ s.re →
    L s ≠ 0 ∧ ‖deriv L s‖ ≤ C * Real.log (2 + |s.im|) * ‖L s‖

lemma real_aux {r T : ℝ} (hT0 : 0 ≤ T) (hTr : T ≤ r) (hr : 2 ≤ r) :
    Real.log (2 + T) * (2 * r + 3) ≤ 4 * ((2 : ℝ) ^ (3 / 2 : ℝ) * r ^ (3 / 2 : ℝ)) ∧
    3 + r ≤ 2 * ((2 : ℝ) ^ (3 / 2 : ℝ) * r ^ (3 / 2 : ℝ)) := by
  have hX : (2 + r) ^ (3 / 2 : ℝ) ≤ (2 : ℝ) ^ (3 / 2 : ℝ) * r ^ (3 / 2 : ℝ) := by
    rw [← Real.mul_rpow (by norm_num) (by linarith)]
    exact Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
  have h1 : Real.log (2 + T) ≤ 2 * (2 + r) ^ (1 / 2 : ℝ) := by
    calc Real.log (2 + T) ≤ Real.log (2 + r) := Real.log_le_log (by linarith) (by linarith)
      _ ≤ (2 + r) ^ (1 / 2 : ℝ) / (1 / 2) := Real.log_le_rpow_div (by linarith) (by norm_num)
      _ = 2 * (2 + r) ^ (1 / 2 : ℝ) := by ring
  have h2 : (2 + r) ^ (3 / 2 : ℝ) = (2 + r) ^ (1 / 2 : ℝ) * (2 + r) := by
    rw [← Real.rpow_add_one (by linarith)]
    norm_num
  have h3 : 1 ≤ (2 + r) ^ (1 / 2 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  constructor
  · have h4 : Real.log (2 + T) * (2 * r + 3) ≤ 2 * (2 + r) ^ (1 / 2 : ℝ) * (2 * (2 + r)) :=
      mul_le_mul h1 (by linarith) (by linarith) (by linarith)
    nlinarith
  · nlinarith

lemma LData.ratio_growth {L : ℂ → ℂ} (h : LData L) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 2) :
    ∃ B : ℝ, ∀ s : ℂ, 1 / 2 < s.re → 2 ≤ ‖s‖ →
      ‖L (s - δ) / L (s + δ)‖ ≤ ‖L 2‖⁻¹ * Real.exp (B * ‖s‖ ^ (3 / 2 : ℝ)) := by
  obtain ⟨A, hA⟩ := h.strip
  obtain ⟨C, hC, hCb⟩ := h.logd (1 / 2 + δ) (by linarith)
  refine ⟨(2 * A + 4 * C) * (2 : ℝ) ^ (3 / 2 : ℝ), ?_⟩
  intro s hs hr
  have hT0 : 0 ≤ |s.im| := abs_nonneg _
  have hTr : |s.im| ≤ ‖s‖ := Complex.abs_im_le_norm s
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = C * Real.log (2 + |s.im|) := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by
    rw [hMdef]; exact mul_nonneg hC.le (Real.log_nonneg (by linarith))
  have hM : ∀ z : ℂ, 1 / 2 + δ ≤ z.re → |z.im| ≤ |s.im| → ‖deriv L z‖ ≤ M * ‖L z‖ := by
    intro z hz hzT
    refine (hCb z hz).2.trans ?_
    have h1 : Real.log (2 + |z.im|) ≤ Real.log (2 + |s.im|) :=
      Real.log_le_log (by linarith [abs_nonneg z.im]) (by linarith)
    rw [hMdef]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hC.le) (norm_nonneg _)
  have h2re : (2 : ℂ).re = 2 := by simp
  have h2im : (2 : ℂ).im = 0 := by simp
  have hre1 : (s - (δ : ℂ)).re = s.re - δ := by simp
  have him1 : (s - (δ : ℂ)).im = s.im := by simp
  have hre2 : (s + (δ : ℂ)).re = s.re + δ := by simp
  have him2 : (s + (δ : ℂ)).im = s.im := by simp

  have hnum : ‖L (s - δ)‖ ≤ (4 + |s.im|) ^ A * Real.exp (M * ‖s‖) := by
    have hexp1 : 1 ≤ Real.exp (M * ‖s‖) := Real.one_le_exp (mul_nonneg hM0 (norm_nonneg _))
    have hpow0 : 0 ≤ (4 + |s.im|) ^ A := pow_nonneg (by linarith) _
    rcases le_or_gt (s - (δ : ℂ)).re 4 with h4 | h4
    · have h5 := hA (s - δ) (by rw [hre1]; linarith) h4
      rw [him1] at h5
      calc ‖L (s - δ)‖ ≤ (4 + |s.im|) ^ A := h5
        _ = (4 + |s.im|) ^ A * 1 := (mul_one _).symm
        _ ≤ (4 + |s.im|) ^ A * Real.exp (M * ‖s‖) := mul_le_mul_of_nonneg_left hexp1 hpow0
    · have hpre : (⟨4, s.im⟩ : ℂ).re = 4 := rfl
      have hpim : (⟨4, s.im⟩ : ℂ).im = s.im := rfl
      have hpL : ‖L ⟨4, s.im⟩‖ ≤ (4 + |s.im|) ^ A := by
        have h5 := hA ⟨4, s.im⟩ (by rw [hpre]; norm_num) (by rw [hpre])
        rwa [hpim] at h5
      have hseg := norm_le_of_deriv_le h.diff hM (p := ⟨4, s.im⟩) (q := s - δ)
        (by rw [hpre]; linarith) (by rw [hre1]; linarith) (by rw [hpim]) (by rw [him1])
      have hnorm : ‖(s - (δ : ℂ)) - ⟨4, s.im⟩‖ ≤ ‖s‖ := by
        have h6 : (s - (δ : ℂ)) - ⟨4, s.im⟩ = ((s.re - δ - 4 : ℝ) : ℂ) := by
          apply Complex.ext <;> simp
        rw [h6, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by rw [hre1] at h4; linarith)]
        have h7 := Complex.re_le_norm s
        linarith
      calc ‖L (s - δ)‖ ≤ ‖L ⟨4, s.im⟩‖ * Real.exp (M * ‖(s - (δ : ℂ)) - ⟨4, s.im⟩‖) := hseg
        _ ≤ (4 + |s.im|) ^ A * Real.exp (M * ‖s‖) :=
          mul_le_mul hpL (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hnorm hM0))
            (Real.exp_pos _).le hpow0

  have hden : ‖L 2‖ ≤ ‖L (s + δ)‖ * Real.exp (M * (‖s‖ + 3)) := by
    have hseg := norm_le_of_deriv_le h.diff hM (p := s + δ) (q := 2)
      (by rw [hre2]; linarith) (by rw [h2re]; linarith) (by rw [him2])
      (by rw [h2im, abs_zero]; exact hT0)
    have hnorm : ‖(2 : ℂ) - (s + δ)‖ ≤ ‖s‖ + 3 := by
      have h8 : ‖(2 : ℂ)‖ = 2 := by simp
      have h9 : ‖(δ : ℂ)‖ = δ := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]
      calc ‖(2 : ℂ) - (s + δ)‖ ≤ ‖(2 : ℂ)‖ + ‖s + (δ : ℂ)‖ := norm_sub_le _ _
        _ ≤ ‖(2 : ℂ)‖ + (‖s‖ + ‖(δ : ℂ)‖) := by gcongr; exact norm_add_le _ _
        _ ≤ ‖s‖ + 3 := by rw [h8, h9]; linarith
    exact hseg.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hnorm hM0)) (norm_nonneg _))
  have hLpos : 0 < ‖L (s + δ)‖ := norm_pos_iff.mpr (hCb _ (by rw [hre2]; linarith)).1
  have hL2pos : 0 < ‖L 2‖ := norm_pos_iff.mpr (hCb 2 (by rw [h2re]; linarith)).1
  obtain ⟨hr1, hr2⟩ := real_aux hT0 hTr hr
  have hexp : (4 + |s.im|) ^ A * Real.exp (M * ‖s‖) * Real.exp (M * (‖s‖ + 3)) ≤
      Real.exp ((2 * A + 4 * C) * (2 : ℝ) ^ (3 / 2 : ℝ) * ‖s‖ ^ (3 / 2 : ℝ)) := by
    have h4 : 4 + |s.im| ≤ Real.exp (3 + ‖s‖) := by
      have := Real.add_one_le_exp (3 + ‖s‖); linarith
    have h5 : (4 + |s.im|) ^ A ≤ Real.exp (A * (3 + ‖s‖)) := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by linarith) h4 A
    calc (4 + |s.im|) ^ A * Real.exp (M * ‖s‖) * Real.exp (M * (‖s‖ + 3))
        ≤ Real.exp (A * (3 + ‖s‖)) * Real.exp (M * ‖s‖) * Real.exp (M * (‖s‖ + 3)) := by
          gcongr
      _ = Real.exp (A * (3 + ‖s‖) + M * ‖s‖ + M * (‖s‖ + 3)) := by
          rw [Real.exp_add, Real.exp_add]
      _ ≤ _ := by
          apply Real.exp_le_exp.mpr
          have e1 : (A : ℝ) * (3 + ‖s‖) ≤ A * (2 * ((2 : ℝ) ^ (3 / 2 : ℝ) * ‖s‖ ^ (3 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left hr2 (Nat.cast_nonneg A)
          have e2 : C * (Real.log (2 + |s.im|) * (2 * ‖s‖ + 3)) ≤
              C * (4 * ((2 : ℝ) ^ (3 / 2 : ℝ) * ‖s‖ ^ (3 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left hr1 hC.le
          rw [hMdef]
          linarith
  rw [norm_div, div_le_iff₀ hLpos]
  calc ‖L (s - δ)‖ ≤ (4 + |s.im|) ^ A * Real.exp (M * ‖s‖) := hnum
    _ = ‖L 2‖⁻¹ * ((4 + |s.im|) ^ A * Real.exp (M * ‖s‖)) * ‖L 2‖ := by
        field_simp
    _ ≤ ‖L 2‖⁻¹ * ((4 + |s.im|) ^ A * Real.exp (M * ‖s‖)) *
          (‖L (s + δ)‖ * Real.exp (M * (‖s‖ + 3))) := by
        gcongr
    _ = ‖L 2‖⁻¹ * ((4 + |s.im|) ^ A * Real.exp (M * ‖s‖) * Real.exp (M * (‖s‖ + 3))) *
          ‖L (s + δ)‖ := by ring
    _ ≤ ‖L 2‖⁻¹ * Real.exp ((2 * A + 4 * C) * (2 : ℝ) ^ (3 / 2 : ℝ) * ‖s‖ ^ (3 / 2 : ℝ)) *
          ‖L (s + δ)‖ := by
        gcongr

lemma LData.real_shift {L : ℂ → ℂ} (h : LData L) :
    ∃ C₁ : ℝ, ∀ p q : ℂ, 1 ≤ p.re → 1 ≤ q.re → p.im = 0 → q.im = 0 →
      L p ≠ 0 ∧ ‖L q‖ ≤ ‖L p‖ * Real.exp (C₁ * ‖q - p‖) := by
  obtain ⟨C, hC, hCb⟩ := h.logd 1 (by norm_num)
  refine ⟨C * Real.log 2, fun p q hp hq hp0 hq0 => ⟨(hCb p hp).1, ?_⟩⟩
  have hM : ∀ z : ℂ, 1 ≤ z.re → |z.im| ≤ 0 → ‖deriv L z‖ ≤ C * Real.log 2 * ‖L z‖ := by
    intro z hz hz0
    have h1 := (hCb z hz).2
    rw [abs_nonpos_iff.mp hz0, abs_zero, add_zero] at h1
    exact h1
  exact norm_le_of_deriv_le h.diff hM hp hq (by rw [hp0, abs_zero]) (by rw [hq0, abs_zero])

lemma P_ratio_le (c : Prop) [Decidable c] {δ : ℝ} (hδ : 0 < δ) {s : ℂ} (hs : 0 ≤ s.re) :
    ‖(if c then s - (δ : ℂ) else 1) / (if c then s + (δ : ℂ) else 1)‖ ≤ 1 := by
  split_ifs
  · rw [norm_div]
    refine div_le_one_of_le₀ ?_ (norm_nonneg _)
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, sub_zero, add_zero]
    nlinarith [mul_nonneg hs hδ.le]
  · simp

lemma P_add_two (c : Prop) [Decidable c] {σ : ℝ} (hσ : 2 ≤ σ) :
    ‖(if c then (σ : ℂ) + 2 else 1)‖ ≤ 2 * ‖(if c then (σ : ℂ) else 1)‖ := by
  split_ifs
  · have h1 : (σ : ℂ) + 2 = ((σ + 2 : ℝ) : ℂ) := by push_cast; ring
    rw [h1, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · simp

section Gamma

variable (K : Type) [Field K] [NumberField K]

def dR : ℝ := ((|NumberField.discr K| : ℤ) : ℝ)

lemma dR_pos : 0 < dR K := by
  unfold dR
  exact_mod_cast abs_pos.mpr (NumberField.discr_ne_zero K)

lemma zetaGammaFactor_eq [NumberField.IsTotallyReal K] (s : ℂ) :
    AbelianQuotient.zetaGammaFactor K s =
      ((dR K : ℝ) : ℂ) ^ (s / 2) * Complex.Gammaℝ s ^ InfinitePlace.nrRealPlaces K := by
  unfold AbelianQuotient.zetaGammaFactor dR
  rw [NumberField.IsTotallyReal.nrComplexPlaces_eq_zero, pow_zero, mul_one, Complex.ofReal_intCast]

lemma zetaGammaFactor_ratio_le [NumberField.IsTotallyReal K] {δ Cg : ℝ}
    (hCg : ∀ s : ℂ, 1 / 2 ≤ s.re →
      ‖Complex.Gammaℝ (s - δ) / Complex.Gammaℝ (s + δ)‖ ≤ Cg) (s : ℂ) (hs : 1 / 2 ≤ s.re) :
    ‖AbelianQuotient.zetaGammaFactor K (s - δ) / AbelianQuotient.zetaGammaFactor K (s + δ)‖ ≤
      dR K ^ (-δ) * Cg ^ InfinitePlace.nrRealPlaces K := by
  rw [zetaGammaFactor_eq, zetaGammaFactor_eq, mul_div_mul_comm, ← div_pow, norm_mul, norm_pow]
  have h1 : ‖((dR K : ℝ) : ℂ) ^ ((s - δ) / 2) / ((dR K : ℝ) : ℂ) ^ ((s + δ) / 2)‖ =
      dR K ^ (-δ) := by
    rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos (dR_pos K),
      Complex.norm_cpow_eq_rpow_re_of_pos (dR_pos K), ← Real.rpow_sub (dR_pos K)]
    congr 1
    simp
    ring
  rw [h1]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hCg s hs) _)
    (Real.rpow_nonneg (dR_pos K).le _)

lemma zetaGammaFactor_add_two [NumberField.IsTotallyReal K] {σ : ℝ} (hσ : 2 ≤ σ) :
    ‖AbelianQuotient.zetaGammaFactor K ((σ : ℂ) + 2)‖ ≤
      dR K * σ ^ InfinitePlace.nrRealPlaces K * ‖AbelianQuotient.zetaGammaFactor K σ‖ := by
  have hσpos : 0 < σ := by linarith
  have hσ0 : (σ : ℂ) ≠ 0 := by exact_mod_cast hσpos.ne'
  have hd0 : ((dR K : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (dR_pos K).ne'
  have e : AbelianQuotient.zetaGammaFactor K ((σ : ℂ) + 2) =
      ((dR K : ℝ) : ℂ) ^ ((σ : ℂ) / 2) * ((dR K : ℝ) : ℂ) *
        (Complex.Gammaℝ σ * σ / 2 / (Real.pi : ℂ)) ^ InfinitePlace.nrRealPlaces K := by
    rw [zetaGammaFactor_eq, Complex.Gammaℝ_add_two hσ0,
      show ((σ : ℂ) + 2) / 2 = (σ : ℂ) / 2 + 1 by ring, Complex.cpow_add _ _ hd0,
      Complex.cpow_one]
  have h : ‖Complex.Gammaℝ σ * σ / 2 / (Real.pi : ℂ)‖ ≤ σ * ‖Complex.Gammaℝ σ‖ := by
    have h2 : ‖(2 : ℂ)‖ = 2 := by simp
    rw [norm_div, norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, abs_of_pos hσpos, h2, div_div,
      div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_gt_three, mul_nonneg hσpos.le (norm_nonneg (Complex.Gammaℝ σ))]
  calc ‖AbelianQuotient.zetaGammaFactor K ((σ : ℂ) + 2)‖
      = ‖((dR K : ℝ) : ℂ) ^ ((σ : ℂ) / 2)‖ * dR K *
          ‖Complex.Gammaℝ σ * σ / 2 / (Real.pi : ℂ)‖ ^ InfinitePlace.nrRealPlaces K := by
        rw [e, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (dR_pos K)]
    _ ≤ ‖((dR K : ℝ) : ℂ) ^ ((σ : ℂ) / 2)‖ * dR K *
          (σ * ‖Complex.Gammaℝ σ‖) ^ InfinitePlace.nrRealPlaces K :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h _)
          (mul_nonneg (norm_nonneg _) (dR_pos K).le)
    _ = dR K * σ ^ InfinitePlace.nrRealPlaces K * ‖AbelianQuotient.zetaGammaFactor K σ‖ := by
        rw [zetaGammaFactor_eq, norm_mul, norm_pow, mul_pow]
        ring

lemma norm_ratio_le {Λ L : ℂ → ℂ} (c : Prop) [Decidable c]
    (hEq : ∀ s : ℂ, 0 < s.re →
      Λ s = (if c then s else 1) * AbelianQuotient.zetaGammaFactor K s * L s)
    {z w : ℂ} (hz : 0 < z.re) (hw : 0 < w.re) {a b d : ℝ}
    (ha : ‖(if c then z else 1) / (if c then w else 1)‖ ≤ a)
    (hb : ‖AbelianQuotient.zetaGammaFactor K z / AbelianQuotient.zetaGammaFactor K w‖ ≤ b)
    (hd : ‖L z / L w‖ ≤ d) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) :
    ‖Λ z / Λ w‖ ≤ a * b * d := by
  rw [hEq z hz, hEq w hw, mul_div_mul_comm, mul_div_mul_comm, norm_mul, norm_mul]
  exact mul_le_mul (mul_le_mul ha hb (norm_nonneg _) ha0) hd (norm_nonneg _)
    (mul_nonneg ha0 hb0)

lemma lData [NumberField.IsTotallyReal K] {χ : RayClassCharacter K ⊤} (hχ : ERH.IsEvenRayChar χ) (hN : ∀ I : Ideal (𝓞 K), ‖χ I‖ ≤ 1) {L : ℂ → ℂ}
    (hL : New.IsEntireRayHeckeL K χ L) (hnz : ∀ s : ℂ, 1 / 2 < s.re → L s ≠ 0) : LData L := by
  obtain ⟨A₀, hstrip⟩ := FiniteOrder.ray_vertical_bound K hχ hL
  refine ⟨hL.1, ⟨A₀, hstrip⟩, ?_⟩
  intro σ₀ hσ₀
  obtain ⟨C, hC, hb⟩ := New.norm_logDeriv_entireRayHeckeL_le_of_re_ge hN hL
    (σ_zf := 1 / 2) (by norm_num) (by norm_num) hnz
    ⟨2 ^ A₀, A₀, by positivity, fun w hw hw4 => by
      refine (hstrip w (by linarith) hw4).trans ?_
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by linarith [abs_nonneg w.im]) (by linarith [abs_nonneg w.im]) _⟩
    hσ₀
  refine ⟨C, hC, fun s hs => ⟨(hb s hs).1, ?_⟩⟩
  have h1 := (hb s hs).2
  rwa [logDeriv_apply, norm_div, div_le_iff₀ (norm_pos_iff.mpr (hb s hs).1)] at h1

end Gamma

end CCB

open CCB

variable (K : Type) [Field K] [NumberField K]

theorem completedLCriticalLineClassB (hZ : CompletedLZeros K) (hG : GammaRatioBound)
    (hN : ∀ χ : RayClassCharacter K ⊤, ERH.IsEvenRayChar χ → ∀ I : Ideal (𝓞 K), ‖χ I‖ ≤ 1) :
    CompletedLCriticalLineClass K := by
  intro _ χ hχ Λ hΛ
  obtain ⟨hL, hEq, hne⟩ := hZ χ hχ Λ hΛ
  have hnz : ∀ s : ℂ, 1 / 2 < s.re → New.entireRayHeckeL K χ s ≠ 0 := by
    intro s hs h0
    refine hne s (by linarith) ?_
    rw [hEq s (by linarith), h0, mul_zero]
  have hD : LData (New.entireRayHeckeL K χ) := lData K hχ (hN χ hχ) hL hnz
  have hd0 : 0 < dR K := dR_pos K
  refine ⟨hΛ.differentiable, hΛ.functional_equation, hne, ?_, ?_, ?_⟩
  ·
    intro δ hδ hδ'
    obtain ⟨Cg, hCg⟩ := hG δ hδ hδ'
    have hCg0 : 0 ≤ Cg := (norm_nonneg _).trans (hCg 1 (by norm_num))
    obtain ⟨B, hB⟩ := hD.ratio_growth hδ hδ'
    refine ⟨3 / 2, by norm_num, B, ?_⟩
    rw [Asymptotics.isBigO_iff]
    refine ⟨dR K ^ (-δ) * Cg ^ InfinitePlace.nrRealPlaces K * ‖New.entireRayHeckeL K χ 2‖⁻¹, ?_⟩
    rw [Filter.eventually_inf_principal]
    filter_upwards [eventually_cobounded_le_norm (2 : ℝ)] with s hs2 hs
    have hs' : 1 / 2 < s.re := hs
    rw [Real.norm_eq_abs, Real.abs_exp]
    have key := norm_ratio_le K _ hEq (z := s - δ) (w := s + δ)
      (by simp; linarith) (by simp; linarith) (P_ratio_le _ hδ (by linarith))
      (zetaGammaFactor_ratio_le K hCg s hs'.le) (hB s hs' hs2) zero_le_one
      (mul_nonneg (Real.rpow_nonneg hd0.le _) (pow_nonneg hCg0 _))
    refine key.trans (le_of_eq ?_)
    ring
  ·
    intro δ hδ hδ'
    obtain ⟨Cg, hCg⟩ := hG δ hδ hδ'
    have hCg0 : 0 ≤ Cg := (norm_nonneg _).trans (hCg 1 (by norm_num))
    obtain ⟨C₁, hC₁⟩ := hD.real_shift
    refine Filter.isBoundedUnder_of_eventually_le
      (a := 1 * (dR K ^ (-δ) * Cg ^ InfinitePlace.nrRealPlaces K) * Real.exp (C₁ * (2 * δ))) ?_
    filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with x hx
    refine norm_ratio_le K _ hEq (z := (x : ℂ) - δ) (w := (x : ℂ) + δ)
      (by simp; linarith) (by simp; linarith) (P_ratio_le _ hδ (by simp; linarith))
      (zetaGammaFactor_ratio_le K hCg x (by simp; linarith)) ?_ zero_le_one
      (mul_nonneg (Real.rpow_nonneg hd0.le _) (pow_nonneg hCg0 _))
    obtain ⟨hne', hle⟩ := hC₁ ((x : ℂ) + δ) ((x : ℂ) - δ) (by simp; linarith)
      (by simp; linarith) (by simp) (by simp)
    rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hne')]
    have hn : ‖((x : ℂ) - δ) - ((x : ℂ) + δ)‖ = 2 * δ := by
      have h1 : ((x : ℂ) - δ) - ((x : ℂ) + δ) = ((-(2 * δ) : ℝ) : ℂ) := by push_cast; ring
      rw [h1, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith)]
    rw [hn] at hle
    linarith
  ·
    obtain ⟨C₁, hC₁⟩ := hD.real_shift
    refine ⟨2 * dR K * Real.exp (C₁ * 2), InfinitePlace.nrRealPlaces K, fun σ hσ => ?_⟩
    have hσpos : 0 < σ := by linarith
    have hσ0 : (0 : ℝ) < ((σ : ℂ)).re := by simp; linarith
    have hσ2 : (0 : ℝ) < ((σ : ℂ) + 2).re := by simp; linarith
    have h1 := P_add_two χ.IsPrincipal hσ
    have h2 := zetaGammaFactor_add_two K hσ
    obtain ⟨-, h3⟩ := hC₁ (σ : ℂ) ((σ : ℂ) + 2) (by simp; linarith) (by simp; linarith)
      (by simp) (by simp)
    have hn : ‖((σ : ℂ) + 2) - σ‖ = 2 := by simp
    rw [hn] at h3
    rw [hEq _ hσ0, hEq _ hσ2, norm_mul, norm_mul, norm_mul, norm_mul]
    calc ‖(if χ.IsPrincipal then (σ : ℂ) + 2 else 1)‖ *
          ‖AbelianQuotient.zetaGammaFactor K ((σ : ℂ) + 2)‖ *
          ‖New.entireRayHeckeL K χ ((σ : ℂ) + 2)‖
        ≤ (2 * ‖(if χ.IsPrincipal then (σ : ℂ) else 1)‖) *
          (dR K * σ ^ InfinitePlace.nrRealPlaces K * ‖AbelianQuotient.zetaGammaFactor K σ‖) *
          (‖New.entireRayHeckeL K χ σ‖ * Real.exp (C₁ * 2)) := by
          gcongr
      _ = _ := by ring

end Bach
end
end

-- BachClassGroup.VonMangoldt
section
noncomputable section

open NumberField DedekindZetaZeroFree
open scoped NumberField Classical

namespace Bach

variable (K : Type) [Field K] [NumberField K]

def vonMangoldtReal (n : ℕ) : ℝ :=
  if n = 0 then 0 else
    ∑ 𝔮 ∈ New.finPlacesAbove K n.minFac,
      if ∃ j : ℕ, j ≠ 0 ∧ 𝔮.q ^ j = n then Real.log 𝔮.q else 0

lemma trivChar_apply_finPlace (𝔮 : New.FinPlace K) : trivChar K 𝔮.asIdeal = 1 := by
  show (if 𝔮.asIdeal = ⊥ then (0 : ℂ) else 1) = 1
  split_ifs with hb
  · exact absurd hb 𝔮.ne_bot
  · rfl

lemma vonMangoldtReal_nonneg (n : ℕ) : 0 ≤ vonMangoldtReal K n := by
  unfold vonMangoldtReal
  split_ifs with h
  · exact le_rfl
  · refine Finset.sum_nonneg fun 𝔮 _ => ?_
    split_ifs
    · exact Real.log_natCast_nonneg _
    · exact le_rfl

lemma vonMangoldtRay_trivChar (n : ℕ) :
    New.vonMangoldtRay K (trivChar K) n = (vonMangoldtReal K n : ℂ) := by
  unfold New.vonMangoldtRay vonMangoldtReal
  split_ifs with h
  · simp
  · rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun 𝔮 _ => ?_
    split_ifs with hj
    · rw [trivChar_apply_finPlace, one_pow, one_mul]
    · simp

lemma norm_vonMangoldtRay_le (χ : RayClassCharacter K ⊤) (hχ : ∀ I : Ideal (𝓞 K), ‖χ I‖ ≤ 1)
    (n : ℕ) : ‖New.vonMangoldtRay K χ n‖ ≤ vonMangoldtReal K n := by
  unfold New.vonMangoldtRay vonMangoldtReal
  split_ifs with h
  · simp
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun 𝔮 _ => ?_)
    split_ifs with hj
    · rw [norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg (Real.log_natCast_nonneg _)]
      exact mul_le_of_le_one_left (Real.log_natCast_nonneg _)
        (pow_le_one₀ (norm_nonneg _) (hχ _))
    · simp

lemma vonMangoldtRay_eq_of_trivialOnSmallPrimes (χ : RayClassCharacter K ⊤) (B : ℝ)
    (h : TrivialOnSmallPrimes K χ B) (n : ℕ) (hn : (n : ℝ) ≤ B) :
    New.vonMangoldtRay K χ n = New.vonMangoldtRay K (trivChar K) n := by
  unfold New.vonMangoldtRay
  split_ifs with h0
  · rfl
  · refine Finset.sum_congr rfl fun 𝔮 _ => ?_
    split_ifs with hj
    · obtain ⟨j, hj0, hjn⟩ := hj
      have hq : (Ideal.absNorm 𝔮.asIdeal : ℝ) ≤ B := by
        have hle : 𝔮.q ≤ n := by
          rw [← hjn]
          exact Nat.le_self_pow hj0 _
        exact (Nat.cast_le.mpr hle).trans hn
      rw [h 𝔮.asIdeal 𝔮.isPrime 𝔮.ne_bot hq, trivChar_apply_finPlace]
    · rfl

theorem vonMangoldtFacts : VonMangoldtFacts K := by
  refine ⟨fun n => ?_, fun χ hχ n => ?_, fun χ B h n hn => ?_⟩
  · rw [vonMangoldtRay_trivChar]
    exact ⟨by simpa using vonMangoldtReal_nonneg K n, Complex.ofReal_im _⟩
  · rw [vonMangoldtRay_trivChar, Complex.ofReal_re]
    exact norm_vonMangoldtRay_le K χ hχ n
  · exact vonMangoldtRay_eq_of_trivialOnSmallPrimes K χ B h n hn

end Bach
end
end

-- BachClassGroup.Digamma
section
namespace Bach

theorem real_digamma_three_quarters_le :
    deriv Real.Gamma (3 / 4) / Real.Gamma (3 / 4) ≤ -Real.eulerMascheroniConstant := by
  have hG : ∀ x : ℝ, 0 < x → DifferentiableAt ℝ Real.Gamma x := fun x hx =>
    Real.differentiableAt_Gamma (fun m => by
      have : (0 : ℝ) ≤ m := m.cast_nonneg
      linarith)
  have hL : ∀ x : ℝ, 0 < x → HasDerivAt (Real.log ∘ Real.Gamma)
      (deriv Real.Gamma x / Real.Gamma x) x := fun x hx =>
    (hG x hx).hasDerivAt.log (Real.Gamma_pos_of_pos hx).ne'
  have hmono : MonotoneOn (deriv (Real.log ∘ Real.Gamma)) (Set.Ioi 0) :=
    Real.convexOn_log_Gamma.monotoneOn_deriv fun x hx => (hL x hx).differentiableAt
  have h := hmono (a := 3 / 4) (b := 1) (by norm_num [Set.mem_Ioi]) (by norm_num [Set.mem_Ioi])
    (by norm_num)
  rw [(hL _ (by norm_num)).deriv, (hL _ one_pos).deriv, Real.Gamma_one, div_one,
    Real.hasDerivAt_Gamma_one.deriv] at h
  exact h

theorem hasDerivAt_complex_of_real {f : ℂ → ℂ} {g : ℝ → ℝ} {g' s : ℝ}
    (hf : DifferentiableAt ℂ f s) (hg : HasDerivAt g g' s) (hfg : ∀ s : ℝ, f ↑s = ↑(g s)) :
    HasDerivAt f ↑g' s := by
  refine HasDerivAt.congr_deriv hf.hasDerivAt ?_
  rw [← (funext hfg ▸ hf.hasDerivAt.comp_ofReal.deriv :)]
  exact hg.ofReal_comp.deriv

theorem ofReal_ne_neg_natCast {x : ℝ} (hx : 0 < x) (m : ℕ) : (x : ℂ) ≠ -(m : ℂ) := by
  intro h
  have h' := congrArg Complex.re h
  simp only [Complex.ofReal_re, Complex.neg_re, Complex.natCast_re] at h'
  have : (0 : ℝ) ≤ m := m.cast_nonneg
  linarith

theorem digamma_three_quarters :
    Complex.digamma (3 / 4 : ℂ) = ((deriv Real.Gamma (3 / 4) / Real.Gamma (3 / 4) : ℝ) : ℂ) := by
  have hne : ∀ m : ℕ, ((3 / 4 : ℝ) : ℂ) ≠ -(m : ℂ) := ofReal_ne_neg_natCast (by norm_num)
  have hd : DifferentiableAt ℂ Complex.Gamma ((3 / 4 : ℝ) : ℂ) :=
    Complex.differentiableAt_Gamma _ hne
  have hr : DifferentiableAt ℝ Real.Gamma (3 / 4) :=
    Real.differentiableAt_Gamma (fun m => by
      have : (0 : ℝ) ≤ m := m.cast_nonneg
      linarith)
  have h := hasDerivAt_complex_of_real hd hr.hasDerivAt Complex.Gamma_ofReal
  have e : (3 / 4 : ℂ) = ((3 / 4 : ℝ) : ℂ) := by push_cast; rfl
  rw [e, Complex.digamma_def, logDeriv_apply, h.deriv, Complex.Gamma_ofReal, ← Complex.ofReal_div]

theorem three_quarters_ne_neg_natCast (m : ℕ) : (3 / 4 : ℂ) ≠ -(m : ℂ) := by
  have e : (3 / 4 : ℂ) = ((3 / 4 : ℝ) : ℂ) := by push_cast; rfl
  rw [e]
  exact ofReal_ne_neg_natCast (by norm_num) m

theorem logDeriv_pi_cpow (s : ℂ) :
    logDeriv (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2)) s = -(Complex.log Real.pi) / 2 := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h1 : HasDerivAt (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2))
      ((Real.pi : ℂ) ^ (-s / 2) * Complex.log Real.pi * (-1 / 2)) s :=
    ((hasDerivAt_neg s).div_const 2).const_cpow (c := (Real.pi : ℂ)) (Or.inl hpi)
  have hpow : (Real.pi : ℂ) ^ (-s / 2) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]
    exact fun h => hpi h.1
  rw [logDeriv_apply, h1.deriv]
  field_simp

theorem differentiableAt_pi_cpow (s : ℂ) :
    DifferentiableAt ℂ (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2)) s := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h1 : HasDerivAt (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2))
      ((Real.pi : ℂ) ^ (-s / 2) * Complex.log Real.pi * (-1 / 2)) s :=
    ((hasDerivAt_neg s).div_const 2).const_cpow (c := (Real.pi : ℂ)) (Or.inl hpi)
  exact h1.differentiableAt

theorem differentiableAt_Gamma_half {s : ℂ} (h : ∀ m : ℕ, s / 2 ≠ -(m : ℂ)) :
    DifferentiableAt ℂ (fun z : ℂ => Complex.Gamma (z / 2)) s := by
  have h2 : DifferentiableAt ℂ (fun z : ℂ => z / 2) s := by fun_prop
  exact DifferentiableAt.comp (g := Complex.Gamma) (f := fun z : ℂ => z / 2) s
    (Complex.differentiableAt_Gamma _ h) h2

theorem logDeriv_Gamma_half {s : ℂ} (h : ∀ m : ℕ, s / 2 ≠ -(m : ℂ)) :
    logDeriv (fun z : ℂ => Complex.Gamma (z / 2)) s = (1 / 2) * Complex.digamma (s / 2) :=
  ((hasDerivAt_id' s).div_const 2).logDeriv_Gamma h

theorem logDeriv_Gammaℝ_eq {s : ℂ} (h : ∀ m : ℕ, s / 2 ≠ -(m : ℂ)) :
    logDeriv Complex.Gammaℝ s =
      -(Complex.log Real.pi) / 2 + (1 / 2) * Complex.digamma (s / 2) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hpow : (Real.pi : ℂ) ^ (-s / 2) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]
    exact fun h => hpi h.1
  have hG : Complex.Gamma (s / 2) ≠ 0 := Complex.Gamma_ne_zero h
  have hmul : logDeriv (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2) * Complex.Gamma (z / 2)) s =
      logDeriv (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2)) s +
        logDeriv (fun z : ℂ => Complex.Gamma (z / 2)) s :=
    logDeriv_fun_mul (f := fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2))
      (g := fun z : ℂ => Complex.Gamma (z / 2)) s hpow hG (differentiableAt_pi_cpow s)
      (differentiableAt_Gamma_half h)
  have hfun : Complex.Gammaℝ =
      fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2) * Complex.Gamma (z / 2) := funext Complex.Gammaℝ_def
  rw [hfun, hmul, logDeriv_pi_cpow, logDeriv_Gamma_half h]

theorem logDeriv_Gammaℝ_three_halves :
    logDeriv Complex.Gammaℝ (3 / 2 : ℂ) =
      -(Complex.log Real.pi) / 2 + (1 / 2) * Complex.digamma (3 / 4) := by
  have e : (3 / 2 : ℂ) / 2 = 3 / 4 := by norm_num
  have h : ∀ m : ℕ, (3 / 2 : ℂ) / 2 ≠ -(m : ℂ) := by
    rw [e]; exact three_quarters_ne_neg_natCast
  rw [logDeriv_Gammaℝ_eq h, e]

theorem digammaBound : DigammaBound := by
  unfold DigammaBound
  rw [logDeriv_Gammaℝ_three_halves, digamma_three_quarters, ← Complex.ofReal_log Real.pi_pos.le]
  have hre : (-((Real.log Real.pi : ℝ) : ℂ) / 2 +
      (1 / 2) * ((deriv Real.Gamma (3 / 4) / Real.Gamma (3 / 4) : ℝ) : ℂ)).re =
      -(Real.log Real.pi) / 2 + (1 / 2) * (deriv Real.Gamma (3 / 4) / Real.Gamma (3 / 4)) := by
    have : (-((Real.log Real.pi : ℝ) : ℂ) / 2 +
        (1 / 2) * ((deriv Real.Gamma (3 / 4) / Real.Gamma (3 / 4) : ℝ) : ℂ)) =
        ((-(Real.log Real.pi) / 2 +
          (1 / 2) * (deriv Real.Gamma (3 / 4) / Real.Gamma (3 / 4)) : ℝ) : ℂ) := by
      push_cast; ring
    rw [this, Complex.ofReal_re]
  rw [hre]
  have := real_digamma_three_quarters_le
  linarith

end Bach
end

-- BachClassGroup.ExplicitFormulaB.Lerch
section
noncomputable section

open MeasureTheory Set Filter Topology Complex
open scoped FourierTransform ENNReal

namespace Bach.EFB

def HasLap (f : ℝ → ℂ) (s : ℂ) (L : ℂ) : Prop :=
  IntegrableOn (fun u : ℝ => f u * cexp (-(s * u))) (Ioi 0) ∧
    ∫ u in Ioi 0, f u * cexp (-(s * u)) = L

namespace HasLap

variable {f g : ℝ → ℂ} {s L M : ℂ}

lemma add (hf : HasLap f s L) (hg : HasLap g s M) :
    HasLap (fun u => f u + g u) s (L + M) := by
  have h1 : IntegrableOn (fun u : ℝ => f u * cexp (-(s * u)) + g u * cexp (-(s * u))) (Ioi 0) :=
    hf.1.add hg.1
  have h2 : ∫ u in Ioi 0, (f u * cexp (-(s * u)) + g u * cexp (-(s * u))) = L + M := by
    rw [integral_add hf.1 hg.1, hf.2, hg.2]
  exact ⟨by simpa only [add_mul] using h1, by simpa only [add_mul] using h2⟩

lemma sub (hf : HasLap f s L) (hg : HasLap g s M) :
    HasLap (fun u => f u - g u) s (L - M) := by
  have h1 : IntegrableOn (fun u : ℝ => f u * cexp (-(s * u)) - g u * cexp (-(s * u))) (Ioi 0) :=
    hf.1.sub hg.1
  have h2 : ∫ u in Ioi 0, (f u * cexp (-(s * u)) - g u * cexp (-(s * u))) = L - M := by
    rw [integral_sub hf.1 hg.1, hf.2, hg.2]
  exact ⟨by simpa only [sub_mul] using h1, by simpa only [sub_mul] using h2⟩

lemma const_mul (hf : HasLap f s L) (k : ℂ) : HasLap (fun u => k * f u) s (k * L) := by
  have h1 : IntegrableOn (fun u : ℝ => k * (f u * cexp (-(s * u)))) (Ioi 0) := hf.1.const_mul k
  have h2 : ∫ u in Ioi 0, k * (f u * cexp (-(s * u))) = k * L := by
    rw [integral_const_mul, hf.2]
  exact ⟨by simpa only [mul_assoc] using h1, by simpa only [mul_assoc] using h2⟩

lemma congr (hf : HasLap f s L) (h : ∀ u, 0 < u → g u = f u) : HasLap g s L := by
  have hEq : EqOn (fun u : ℝ => g u * cexp (-(s * u))) (fun u : ℝ => f u * cexp (-(s * u)))
      (Ioi 0) := fun u hu => by simp only [h u hu]
  exact ⟨hf.1.congr_fun hEq.symm measurableSet_Ioi,
    (setIntegral_congr_fun measurableSet_Ioi hEq).trans hf.2⟩

lemma congr_val (hf : HasLap f s L) (h : L = M) : HasLap f s M := h ▸ hf

end HasLap

lemma hasLap_exp {w s : ℂ} (h : w.re < s.re) :
    HasLap (fun u : ℝ => cexp (w * u)) s (1 / (s - w)) := by
  have hre : (w - s).re < 0 := by rw [sub_re]; linarith
  have hEq : (fun u : ℝ => cexp (w * u) * cexp (-(s * u))) = fun u : ℝ => cexp ((w - s) * u) := by
    funext u; rw [← Complex.exp_add]; congr 1; ring
  have hne : w - s ≠ 0 := fun h0 => by rw [h0] at hre; simp at hre
  have hne' : s - w ≠ 0 := fun h0 => hne (by linear_combination -h0)
  have hI : IntegrableOn (fun u : ℝ => cexp (w * u) * cexp (-(s * u))) (Ioi 0) := by
    rw [hEq]; exact integrableOn_exp_mul_complex_Ioi hre 0
  have hV : ∫ u in Ioi (0:ℝ), cexp (w * u) * cexp (-(s * u)) = 1 / (s - w) := by
    rw [hEq, integral_exp_mul_complex_Ioi hre 0]
    simp only [ofReal_zero, mul_zero, Complex.exp_zero]
    rw [div_eq_div_iff hne hne']; ring
  exact ⟨hI, hV⟩

lemma integrableOn_mul_exp {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun u : ℝ => (u : ℂ) * cexp (-(z * u))) (Ioi 0) := by
  have hreal : IntegrableOn (fun u : ℝ => u * Real.exp (-(z.re * u))) (Ioi 0) := by
    have := integrableOn_rpow_mul_exp_neg_mul_rpow (s := 1) (p := 1) (b := z.re)
      (by norm_num) one_pos hz
    simpa [Real.rpow_one] using this
  refine Integrable.mono' hreal (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun u hu => ?_)
  rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hu)]
  simp

lemma tendsto_exp_neg_mul {z : ℂ} (hz : 0 < z.re) :
    Tendsto (fun u : ℝ => cexp (-(z * u))) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 z.re hz
  refine h.congr fun u => ?_
  simp [Complex.norm_exp]

lemma tendsto_mul_exp_neg_mul {z : ℂ} (hz : 0 < z.re) :
    Tendsto (fun u : ℝ => (u : ℂ) * cexp (-(z * u))) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 z.re hz
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with u hu
  rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg hu.le]
  simp

lemma integral_mul_exp {z : ℂ} (hz : 0 < z.re) :
    ∫ u in Ioi (0:ℝ), (u : ℂ) * cexp (-(z * u)) = 1 / z ^ 2 := by
  have hz0 : z ≠ 0 := fun h => by rw [h] at hz; simp at hz
  have hderiv : ∀ x ∈ Ioi (0:ℝ), HasDerivAt
      (fun u : ℝ => -(1 / z) * ((u : ℂ) * cexp (-(z * u))) - 1 / z ^ 2 * cexp (-(z * u)))
      ((x : ℂ) * cexp (-(z * x))) x := by
    intro x _
    have h1 : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 x := by
      simpa using (hasDerivAt_id x).ofReal_comp
    have h2 : HasDerivAt (fun u : ℝ => cexp (-(z * u))) (cexp (-(z * x)) * (-(z * 1))) x :=
      ((h1.const_mul z).neg).cexp
    have h3 := ((h1.mul h2).const_mul (-(1 / z))).sub (h2.const_mul (1 / z ^ 2))
    convert h3 using 1
    field_simp
    ring
  have hcont : ContinuousWithinAt
      (fun u : ℝ => -(1 / z) * ((u : ℂ) * cexp (-(z * u))) - 1 / z ^ 2 * cexp (-(z * u)))
      (Ici 0) 0 := by
    have : Continuous
        (fun u : ℝ => -(1 / z) * ((u : ℂ) * cexp (-(z * u))) - 1 / z ^ 2 * cexp (-(z * u))) := by
      fun_prop
    exact this.continuousWithinAt
  have htend : Tendsto
      (fun u : ℝ => -(1 / z) * ((u : ℂ) * cexp (-(z * u))) - 1 / z ^ 2 * cexp (-(z * u)))
      atTop (𝓝 0) := by
    have := ((tendsto_mul_exp_neg_mul hz).const_mul (-(1 / z))).sub
      ((tendsto_exp_neg_mul hz).const_mul (1 / z ^ 2))
    simpa using this
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv (integrableOn_mul_exp hz) htend]
  simp

lemma hasLap_mul_exp {a : ℝ} {s : ℂ} (h : -a < s.re) :
    HasLap (fun u : ℝ => (u : ℂ) * cexp (-((a : ℂ) * u))) s (1 / (s + a) ^ 2) := by
  have hz : 0 < (s + a).re := by rw [add_re, ofReal_re]; linarith
  have hEq : (fun u : ℝ => (u : ℂ) * cexp (-((a : ℂ) * u)) * cexp (-(s * u))) =
      fun u : ℝ => (u : ℂ) * cexp (-((s + a) * u)) := by
    funext u; rw [mul_assoc, ← Complex.exp_add]; congr 2; ring
  have hI : IntegrableOn (fun u : ℝ => (u : ℂ) * cexp (-((a : ℂ) * u)) * cexp (-(s * u)))
      (Ioi 0) := by
    rw [hEq]; exact integrableOn_mul_exp hz
  have hV : ∫ u in Ioi (0:ℝ), (u : ℂ) * cexp (-((a : ℂ) * u)) * cexp (-(s * u)) =
      1 / (s + a) ^ 2 := by
    rw [hEq, integral_mul_exp hz]
  exact ⟨hI, hV⟩

def Pfun (z : ℂ) (v : ℝ) : ℂ := ((max v 0 : ℝ) : ℂ) * cexp (-(z * v))

lemma Pfun_eq_indicator (z : ℂ) :
    Pfun z = (Ioi (0:ℝ)).indicator (fun u : ℝ => (u : ℂ) * cexp (-(z * u))) := by
  funext v
  by_cases hv : 0 < v
  · rw [indicator_of_mem (mem_Ioi.mpr hv), Pfun, max_eq_left hv.le]
  · rw [indicator_of_notMem (by simpa using hv), Pfun, max_eq_right (not_lt.mp hv)]; simp

lemma Pfun_of_nonpos (z : ℂ) {v : ℝ} (hv : v ≤ 0) : Pfun z v = 0 := by
  simp [Pfun, max_eq_right hv]

lemma integrable_Pfun {z : ℂ} (hz : 0 < z.re) : Integrable (Pfun z) := by
  rw [Pfun_eq_indicator]
  exact (integrable_indicator_iff measurableSet_Ioi).mpr (integrableOn_mul_exp hz)

lemma integral_Pfun {z : ℂ} (hz : 0 < z.re) : ∫ v, Pfun z v = 1 / z ^ 2 := by
  rw [Pfun_eq_indicator, integral_indicator measurableSet_Ioi, integral_mul_exp hz]

lemma integrable_tsum_of_summable_integral_norm {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} [Countable ι] {F : ι → α → ℂ} (hF_int : ∀ i, Integrable (F i) μ)
    (hF_sum : Summable fun i => ∫ a, ‖F i a‖ ∂μ)
    (hmeas : AEStronglyMeasurable (fun a => ∑' i, F i a) μ) :
    Integrable (fun a => ∑' i, F i a) μ := by
  refine ⟨hmeas, ?_⟩
  have h1 : ∀ i, ∫⁻ a, ‖F i a‖ₑ ∂μ = ENNReal.ofReal (∫ a, ‖F i a‖ ∂μ) := fun i => by
    rw [ofReal_integral_eq_lintegral_ofReal (hF_int i).norm (ae_of_all _ fun a => norm_nonneg _)]
    simp only [ofReal_norm]
  calc ∫⁻ a, ‖∑' i, F i a‖ₑ ∂μ ≤ ∫⁻ a, ∑' i, ‖F i a‖ₑ ∂μ :=
        lintegral_mono fun a => eNorm_tsum_le_tsum_eNorm
    _ = ∑' i, ∫⁻ a, ‖F i a‖ₑ ∂μ := lintegral_tsum fun i => (hF_int i).1.eNorm
    _ = ∑' i, ENNReal.ofReal (∫ a, ‖F i a‖ ∂μ) := by simp_rw [h1]
    _ < ∞ := hF_sum.tsum_ofReal_lt_top

theorem lerch {f : ℝ → ℂ} {σ : ℝ} (hc : ContinuousOn f (Ioi 0))
    (h : ∀ t : ℝ, HasLap f ((σ : ℂ) + t * I) 0) : ∀ u : ℝ, 0 < u → f u = 0 := by
  intro u hu
  set g : ℝ → ℂ := (Ioi (0:ℝ)).indicator (fun v : ℝ => f v * cexp (-((σ : ℂ) * v))) with hg
  have hg_int : Integrable g := by
    refine (integrable_indicator_iff measurableSet_Ioi).mpr ?_
    simpa using (h 0).1
  have hFg : 𝓕 g = 0 := by
    funext w
    rw [Real.fourier_real_eq_integral_exp_smul]
    have hpt : ∀ v : ℝ, cexp (↑(-2 * Real.pi * v * w) * I) • g v =
        (Ioi (0:ℝ)).indicator
          (fun v : ℝ => f v * cexp (-(((σ : ℂ) + ((2 * Real.pi * w : ℝ) : ℂ) * I) * v))) v := by
      intro v
      by_cases hv : v ∈ Ioi (0:ℝ)
      · rw [hg, indicator_of_mem hv, indicator_of_mem hv, smul_eq_mul, mul_left_comm,
          ← Complex.exp_add]
        congr 2
        push_cast
        ring
      · rw [hg, indicator_of_notMem hv, indicator_of_notMem hv, smul_zero]
    simp_rw [hpt]
    rw [integral_indicator measurableSet_Ioi, (h (2 * Real.pi * w)).2]
    rfl
  have hcont : ContinuousAt g u := by
    have h1 : ContinuousAt (fun v : ℝ => f v * cexp (-((σ : ℂ) * v))) u :=
      (hc.continuousAt (Ioi_mem_nhds hu)).mul (by fun_prop)
    refine h1.congr ?_
    filter_upwards [Ioi_mem_nhds hu] with v hv
    rw [hg, indicator_of_mem hv]
  have hinv := hg_int.fourierInv_fourier_eq (by rw [hFg]; exact integrable_zero _ _ _) hcont
  rw [hFg, Real.fourierInv_eq] at hinv
  have hgu : g u = 0 := by simpa using hinv.symm
  rw [hg, indicator_of_mem (mem_Ioi.mpr hu)] at hgu
  exact (mul_eq_zero.mp hgu).resolve_right (Complex.exp_ne_zero _)

end Bach.EFB
end
end

-- BachClassGroup.ExplicitFormulaB.Pieces
section
noncomputable section

open MeasureTheory Set Filter Topology Complex

namespace Bach.EFB

lemma continuous_kern (a : ℝ) (w : ℂ) : Continuous (kern a w) := by
  show Continuous (fun u : ℝ =>
    (cexp (w * u) - cexp (-(a * u)) * (1 + (w + a) * u)) / (w + a) ^ 2)
  fun_prop

lemma continuous_kernReg (a : ℝ) (ρ : ℂ) : Continuous (kernReg a ρ) := by
  show Continuous (fun u : ℝ => kern a ρ u - u * cexp (-(a * u)) / (1 + a - ρ))
  have := continuous_kern a ρ
  fun_prop

lemma hasLap_kern {a : ℝ} {w s : ℂ} (hwa : w + a ≠ 0) (hw : w.re < s.re) (ha : -a < s.re) :
    HasLap (kern a w) s (1 / ((s - w) * (s + a) ^ 2)) := by
  have h1 := hasLap_exp hw
  have h2 : HasLap (fun u : ℝ => cexp (-((a : ℂ) * u))) s (1 / (s + a)) := by
    have := hasLap_exp (w := -(a : ℂ)) (s := s) (by simpa using ha)
    simpa [neg_mul, sub_neg_eq_add] using this
  have h3 := hasLap_mul_exp (a := a) (s := s) ha
  have h := ((h1.const_mul (1 / (w + a) ^ 2)).sub (h2.const_mul (1 / (w + a) ^ 2))).sub
    (h3.const_mul (1 / (w + a)))
  have hsw : s - w ≠ 0 := fun h0 => by
    have := congrArg Complex.re h0
    simp at this
    linarith
  have hsa : s + a ≠ 0 := fun h0 => by
    have := congrArg Complex.re h0
    simp at this
    linarith
  refine (h.congr fun u _ => ?_).congr_val ?_
  · simp only [kern]
    field_simp
    ring
  · field_simp
    ring

lemma hasLap_kernReg {a : ℝ} {ρ s : ℂ} (hρa : ρ + a ≠ 0) (hρ : ρ.re < s.re) (ha : -a < s.re) :
    HasLap (kernReg a ρ) s ((1 / (s - ρ) - 1 / (1 + a - ρ)) / (s + a) ^ 2) := by
  have h := (hasLap_kern hρa hρ ha).sub
    ((hasLap_mul_exp (a := a) (s := s) ha).const_mul (1 / (1 + a - ρ)))
  refine (h.congr fun u _ => ?_).congr_val ?_
  · simp only [kernReg]
    ring
  · rw [← div_div]
    ring

def Bfun (a u : ℝ) : ℝ :=
  Real.exp (u / 2) + Real.exp (-(a * u)) + (2 * a + 1) * (u * Real.exp (-(a * u)))

lemma Bfun_le {a : ℝ} (ha : 0 < a) {u U : ℝ} (hu : 0 ≤ u) (hU : u ≤ U) :
    Bfun a u ≤ Real.exp (U / 2) + 1 + (2 * a + 1) * U := by
  have h1 : Real.exp (u / 2) ≤ Real.exp (U / 2) := Real.exp_le_exp.mpr (by linarith)
  have h2 : Real.exp (-(a * u)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ha.le hu))
  have h3 : u * Real.exp (-(a * u)) ≤ U * 1 :=
    mul_le_mul hU h2 (Real.exp_pos _).le (hu.trans hU)
  have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0:ℝ) ≤ 2 * a + 1)
  unfold Bfun
  linarith

lemma norm_kernReg_le {a : ℝ} (ha : 0 < a) {ρ : ℂ} (hρ : ρ.re = 1 / 2) {u : ℝ} (hu : 0 ≤ u) :
    ‖kernReg a ρ u‖ ≤ Bfun a u / ‖ρ + a‖ ^ 2 := by
  have hw : ρ + a ≠ 0 := fun h0 => by
    have := congrArg Complex.re h0
    simp [hρ] at this
    linarith
  have hconj : (1 + a - ρ : ℂ) = (starRingEnd ℂ) (ρ + a) := by
    apply Complex.ext
    · simp only [sub_re, add_re, one_re, ofReal_re, conj_re, hρ]
      ring
    · simp
  have hw' : (1 + a - ρ : ℂ) ≠ 0 := by
    rw [hconj]
    exact (map_ne_zero (starRingEnd ℂ)).mpr hw
  have hnorm' : ‖(1 + a - ρ : ℂ)‖ = ‖ρ + a‖ := by rw [hconj, Complex.norm_conj]
  have hEq : kernReg a ρ u = (cexp (ρ * u) - cexp (-(a * u))) / (ρ + a) ^ 2 -
      (2 * (a : ℂ) + 1) * ((u : ℂ) * cexp (-(a * u))) / ((ρ + a) * (1 + a - ρ)) := by
    simp only [kernReg, kern]
    field_simp
    ring
  have hre1 : (ρ * (u : ℂ)).re = u / 2 := by
    rw [Complex.mul_re, hρ, ofReal_re, ofReal_im]
    ring
  have hE1 : ‖cexp (ρ * u)‖ = Real.exp (u / 2) := by rw [Complex.norm_exp, hre1]
  have hE2 : ‖cexp (-((a : ℂ) * u))‖ = Real.exp (-(a * u)) := by
    rw [Complex.norm_exp]
    congr 1
    simp
  have hN1 : ‖(cexp (ρ * u) - cexp (-(a * u))) / (ρ + a) ^ 2‖ ≤
      (Real.exp (u / 2) + Real.exp (-(a * u))) / ‖ρ + a‖ ^ 2 := by
    rw [norm_div, norm_pow]
    exact div_le_div_of_nonneg_right ((norm_sub_le _ _).trans (by rw [hE1, hE2])) (by positivity)
  have hN2 : ‖(2 * (a : ℂ) + 1) * ((u : ℂ) * cexp (-(a * u))) / ((ρ + a) * (1 + a - ρ))‖ =
      (2 * a + 1) * (u * Real.exp (-(a * u))) / ‖ρ + a‖ ^ 2 := by
    have h2a : ‖(2 * (a : ℂ) + 1)‖ = 2 * a + 1 := by
      rw [show (2 * (a : ℂ) + 1) = ((2 * a + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    rw [norm_div, norm_mul, norm_mul, norm_mul, hnorm', hE2, h2a, Complex.norm_real,
      Real.norm_of_nonneg hu, pow_two]
  calc ‖kernReg a ρ u‖
      ≤ ‖(cexp (ρ * u) - cexp (-(a * u))) / (ρ + a) ^ 2‖ +
        ‖(2 * (a : ℂ) + 1) * ((u : ℂ) * cexp (-(a * u))) / ((ρ + a) * (1 + a - ρ))‖ := by
        rw [hEq]
        exact norm_sub_le _ _
    _ ≤ (Real.exp (u / 2) + Real.exp (-(a * u))) / ‖ρ + a‖ ^ 2 +
        (2 * a + 1) * (u * Real.exp (-(a * u))) / ‖ρ + a‖ ^ 2 := add_le_add hN1 hN2.le
    _ = Bfun a u / ‖ρ + a‖ ^ 2 := by
        simp only [Bfun]
        ring

lemma integrableOn_mul_exp_real {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun u : ℝ => u * Real.exp (-(x * u))) (Ioi 0) := by
  have := integrableOn_rpow_mul_exp_neg_mul_rpow (s := 1) (p := 1) (b := x)
    (by norm_num) one_pos hx
  simpa [Real.rpow_one] using this

lemma integrableOn_Bfun {a : ℝ} (ha : 0 < a) {σ : ℝ} (hσ : 1 / 2 < σ) :
    IntegrableOn (fun u : ℝ => Bfun a u * Real.exp (-(σ * u))) (Ioi 0) := by
  have h1 : IntegrableOn (fun u : ℝ => Real.exp ((1 / 2 - σ) * u)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  have h2 : IntegrableOn (fun u : ℝ => Real.exp ((-(a + σ)) * u)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  have h3 : IntegrableOn (fun u : ℝ => u * Real.exp (-((a + σ) * u))) (Ioi 0) :=
    integrableOn_mul_exp_real (by linarith)
  have h : IntegrableOn (fun u : ℝ => Real.exp ((1 / 2 - σ) * u) + Real.exp ((-(a + σ)) * u) +
      (2 * a + 1) * (u * Real.exp (-((a + σ) * u)))) (Ioi 0) :=
    (h1.add h2).add (h3.const_mul _)
  refine h.congr_fun (fun u _ => ?_) measurableSet_Ioi
  have e1 : Real.exp ((1 / 2 - σ) * u) = Real.exp (u / 2) * Real.exp (-(σ * u)) := by
    rw [← Real.exp_add]; congr 1; ring
  have e2 : Real.exp ((-(a + σ)) * u) = Real.exp (-(a * u)) * Real.exp (-(σ * u)) := by
    rw [← Real.exp_add]; congr 1; ring
  have e3 : Real.exp (-((a + σ) * u)) = Real.exp (-(a * u)) * Real.exp (-(σ * u)) := by
    rw [← Real.exp_add]; congr 1; ring
  simp only [Bfun]
  rw [e1, e2, e3]
  ring

def Zfun (a : ℝ) (m : ℂ → ℕ) (u : ℝ) : ℂ := ∑' ρ : ℂ, (m ρ : ℂ) * kernReg a ρ u

section Zeros

variable {a : ℝ} {m : ℂ → ℕ}

lemma norm_term_le (ha : 0 < a) (hm : ∀ ρ : ℂ, m ρ ≠ 0 → ρ.re = 1 / 2) (ρ : ℂ) {u : ℝ}
    (hu : 0 ≤ u) : ‖(m ρ : ℂ) * kernReg a ρ u‖ ≤ (m ρ : ℝ) / ‖ρ + a‖ ^ 2 * Bfun a u := by
  by_cases h0 : m ρ = 0
  · simp [h0]
  · rw [norm_mul, Complex.norm_natCast]
    calc (m ρ : ℝ) * ‖kernReg a ρ u‖ ≤ (m ρ : ℝ) * (Bfun a u / ‖ρ + a‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (norm_kernReg_le ha (hm ρ h0) hu) (Nat.cast_nonneg _)
      _ = (m ρ : ℝ) / ‖ρ + a‖ ^ 2 * Bfun a u := by ring

lemma summable_kernReg (ha : 0 < a) (hm : ∀ ρ : ℂ, m ρ ≠ 0 → ρ.re = 1 / 2)
    (hsum : Summable (fun ρ : ℂ => (m ρ : ℝ) / ‖ρ + a‖ ^ 2)) {u : ℝ} (hu : 0 ≤ u) :
    Summable (fun ρ : ℂ => (m ρ : ℂ) * kernReg a ρ u) :=
  Summable.of_norm_bounded (hsum.mul_right _) fun ρ => norm_term_le ha hm ρ hu

lemma continuousOn_Zfun (ha : 0 < a) (hm : ∀ ρ : ℂ, m ρ ≠ 0 → ρ.re = 1 / 2)
    (hsum : Summable (fun ρ : ℂ => (m ρ : ℝ) / ‖ρ + a‖ ^ 2)) :
    ContinuousOn (Zfun a m) (Ioi 0) := by
  intro u hu
  have hu0 : (0:ℝ) < u := hu
  have hU : ContinuousOn (fun v : ℝ => ∑' ρ : ℂ, (m ρ : ℂ) * kernReg a ρ v)
      (Icc 0 (u + 1)) := by
    refine continuousOn_tsum
      (u := fun ρ => (m ρ : ℝ) / ‖ρ + a‖ ^ 2 *
        (Real.exp ((u + 1) / 2) + 1 + (2 * a + 1) * (u + 1)))
      (fun ρ => (continuous_const.mul (continuous_kernReg a ρ)).continuousOn)
      (hsum.mul_right _) fun ρ v hv => ?_
    exact (norm_term_le ha hm ρ hv.1).trans
      (mul_le_mul_of_nonneg_left (Bfun_le ha hv.1 hv.2) (by positivity))
  exact (hU.continuousAt (Icc_mem_nhds hu0 (by linarith))).continuousWithinAt

lemma hasLap_Zfun (ha : 0 < a) (hm : ∀ ρ : ℂ, m ρ ≠ 0 → ρ.re = 1 / 2)
    (hsum : Summable (fun ρ : ℂ => (m ρ : ℝ) / ‖ρ + a‖ ^ 2)) {S : ℂ → ℂ} {s : ℂ}
    (hs : 1 < s.re)
    (hS : HasSum (fun ρ : ℂ => (m ρ : ℂ) * (1 / (s - ρ) - 1 / (1 + a - ρ)))
      (S s - S (1 + a))) :
    HasLap (Zfun a m) s ((S s - S (1 + a)) / (s + a) ^ 2) := by
  have hne : ∀ ρ : ℂ, m ρ ≠ 0 → ρ + a ≠ 0 := fun ρ hρ h0 => by
    have := congrArg Complex.re h0
    simp [hm ρ hρ] at this
    linarith
  set T : Set ℂ := {ρ | m ρ ≠ 0} with hT
  have hcount : T.Countable := by
    refine hsum.countable_support.mono fun ρ hρ => ?_
    exact Function.mem_support.mpr (div_ne_zero (Nat.cast_ne_zero.mpr hρ)
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr (hne ρ hρ))))
  have : Countable T := hcount.to_subtype
  let F : T → ℝ → ℂ := fun ρ u => (m ρ : ℂ) * kernReg a ρ u * cexp (-(s * u))
  have hlap : ∀ ρ : T, HasLap (fun u => (m ρ : ℂ) * kernReg a ρ u) s
      ((m ρ : ℂ) * ((1 / (s - ρ) - 1 / (1 + a - ρ)) / (s + a) ^ 2)) := fun ρ => by
    have hρ := hm ρ ρ.2
    exact (hasLap_kernReg (hne ρ ρ.2) (by rw [hρ]; linarith) (by linarith)).const_mul _
  have hF_int : ∀ ρ : T, Integrable (F ρ) (volume.restrict (Ioi 0)) := fun ρ => (hlap ρ).1
  set J : ℝ := ∫ u in Ioi (0:ℝ), Bfun a u * Real.exp (-(s.re * u)) with hJ
  have hBint := integrableOn_Bfun ha (σ := s.re) (by linarith)
  have hF_norm : ∀ ρ : T, ∫ u in Ioi (0:ℝ), ‖F ρ u‖ ≤ (m ρ : ℝ) / ‖(ρ : ℂ) + a‖ ^ 2 * J :=
    fun ρ => by
    rw [hJ, ← integral_const_mul]
    refine setIntegral_mono_on (hF_int ρ).norm (hBint.const_mul _) measurableSet_Ioi
      fun u hu => ?_
    have hu0 : (0:ℝ) ≤ u := le_of_lt hu
    have h1 := norm_term_le ha hm ρ hu0
    have h2 : (-(s * (u : ℂ))).re = -(s.re * u) := by simp
    simp only [F]
    rw [norm_mul, Complex.norm_exp, h2]
    calc ‖(m ρ : ℂ) * kernReg a ρ u‖ * Real.exp (-(s.re * u))
        ≤ (m ρ : ℝ) / ‖(ρ : ℂ) + a‖ ^ 2 * Bfun a u * Real.exp (-(s.re * u)) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = (m ρ : ℝ) / ‖(ρ : ℂ) + a‖ ^ 2 * (Bfun a u * Real.exp (-(s.re * u))) := by ring
  have hF_sum : Summable fun ρ : T => ∫ u in Ioi (0:ℝ), ‖F ρ u‖ :=
    Summable.of_nonneg_of_le (fun ρ => integral_nonneg fun u => norm_nonneg _) hF_norm
      ((hsum.comp_injective Subtype.val_injective).mul_right J)
  have hsumI := hasSum_integral_of_summable_integral_norm hF_int hF_sum
  have hsupp : Function.support (fun ρ : ℂ => (m ρ : ℂ) * (1 / (s - ρ) - 1 / (1 + a - ρ))) ⊆ T := by
    intro ρ hρ
    by_contra h0
    exact hρ (by simp [(not_not.mp h0 : m ρ = 0)])
  have hS' : HasSum (fun ρ : T => ∫ u in Ioi (0:ℝ), F ρ u) ((S s - S (1 + a)) / (s + a) ^ 2) := by
    have h1 := ((hasSum_subtype_iff_of_support_subset hsupp).mpr hS).div_const ((s + a) ^ 2)
    have hval : (fun ρ : T => ∫ u in Ioi (0:ℝ), F ρ u) = fun ρ : T =>
        ((m ρ : ℂ) * (1 / (s - ρ) - 1 / (1 + a - ρ))) / (s + a) ^ 2 := by
      funext ρ
      rw [show (∫ u in Ioi (0:ℝ), F ρ u) = _ from (hlap ρ).2]
      ring
    rw [hval]
    exact h1
  have hint_eq : ∫ u in Ioi (0:ℝ), ∑' ρ : T, F ρ u = (S s - S (1 + a)) / (s + a) ^ 2 :=
    hsumI.unique hS'
  have hpt : ∀ u : ℝ, ∑' ρ : T, F ρ u = Zfun a m u * cexp (-(s * u)) := fun u => by
    simp only [F]
    rw [tsum_mul_right]
    congr 1
    exact tsum_subtype_eq_of_support_subset (f := fun ρ : ℂ => (m ρ : ℂ) * kernReg a ρ u)
      (fun ρ hρ => by
        by_contra h0
        exact hρ (by simp [(not_not.mp h0 : m ρ = 0)]))
  have hmeas : AEStronglyMeasurable (fun u => ∑' ρ : T, F ρ u) (volume.restrict (Ioi 0)) := by
    simp only [hpt]
    exact ((continuousOn_Zfun ha hm hsum).mul
      (Continuous.continuousOn (by fun_prop))).aestronglyMeasurable measurableSet_Ioi
  have hI := integrable_tsum_of_summable_integral_norm hF_int hF_sum hmeas
  simp only [hpt] at hI hint_eq
  exact ⟨hI, hint_eq⟩

end Zeros

def cT (a : ℝ) (n : ℕ) (u : ℝ) : ℂ :=
  (((n : ℝ) ^ a * Real.exp (-(a * u)) * max (u - Real.log n) 0 : ℝ) : ℂ)

def Afun (a : ℝ) (c : ℕ → ℂ) (u : ℝ) : ℂ := ∑' n : ℕ, c n * cT a n u

lemma continuous_cT (a : ℝ) (n : ℕ) : Continuous (cT a n) := by
  show Continuous (fun u : ℝ =>
    (((n : ℝ) ^ a * Real.exp (-(a * u)) * max (u - Real.log n) 0 : ℝ) : ℂ))
  exact continuous_ofReal.comp ((continuous_const.mul (by fun_prop)).mul
    ((continuous_id.sub continuous_const).max continuous_const))

lemma cT_zero {a : ℝ} (ha : 0 < a) (u : ℝ) : cT a 0 u = 0 := by
  simp [cT, Real.zero_rpow ha.ne']

lemma cT_of_lt {a : ℝ} {n : ℕ} {u : ℝ} (h : u < Real.log n) : cT a n u = 0 := by
  simp [cT, max_eq_right (sub_nonpos.mpr h.le)]

lemma Afun_eq_sum {a : ℝ} (ha : 0 < a) (c : ℕ → ℂ) {u U : ℝ} (h : u ≤ U) :
    Afun a c u = ∑ n ∈ Finset.Icc 1 ⌊Real.exp U⌋₊, c n * cT a n u := by
  unfold Afun
  refine tsum_eq_sum fun n hn => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · rw [cT_zero ha, mul_zero]
  · have hn' : ⌊Real.exp U⌋₊ < n := by
      by_contra hle
      exact hn (Finset.mem_Icc.mpr ⟨hpos, not_lt.mp hle⟩)
    have h1 : Real.exp U < n := (Nat.floor_lt (Real.exp_pos U).le).mp hn'
    have h2 : U < Real.log n := (Real.lt_log_iff_exp_lt (by exact_mod_cast hpos)).mpr h1
    rw [cT_of_lt (lt_of_le_of_lt h h2), mul_zero]

lemma Afun_eq {a : ℝ} (ha : 0 < a) (c : ℕ → ℂ) (u : ℝ) :
    Afun a c u = ∑ n ∈ Finset.Icc 1 ⌊Real.exp u⌋₊,
      c n * (((n : ℝ) ^ a * Real.exp (-(a * u)) * (u - Real.log n) : ℝ) : ℂ) := by
  rw [Afun_eq_sum ha c le_rfl]
  refine Finset.sum_congr rfl fun n hn => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hn
  have h3 : (n : ℝ) ≤ Real.exp u := (Nat.le_floor_iff (Real.exp_pos u).le).mp h2
  have h4 : Real.log n ≤ u := (Real.log_le_iff_le_exp (by exact_mod_cast h1)).mpr h3
  rw [cT, max_eq_left (sub_nonneg.mpr h4)]

lemma continuous_Afun {a : ℝ} (ha : 0 < a) (c : ℕ → ℂ) : Continuous (Afun a c) := by
  refine continuous_iff_continuousAt.mpr fun u => ?_
  have hOn : ContinuousOn (Afun a c) (Iio (u + 1)) := by
    have hcont : Continuous
        (fun v : ℝ => ∑ n ∈ Finset.Icc 1 ⌊Real.exp (u + 1)⌋₊, c n * cT a n v) :=
      continuous_finsetSum _ fun n _ => continuous_const.mul (continuous_cT a n)
    exact hcont.continuousOn.congr fun v hv => Afun_eq_sum ha c (le_of_lt hv)
  exact hOn.continuousAt (Iio_mem_nhds (by linarith))

lemma cT_mul_exp {a : ℝ} (ha : 0 < a) (c : ℕ → ℂ) (s : ℂ) (n : ℕ) (u : ℝ) :
    c n * cT a n u * cexp (-(s * u)) =
      LSeries.term c s n * Pfun (s + a) (u - Real.log n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simp [cT_zero ha]
  · have hn0 : n ≠ 0 := hpos.ne'
    have hnR : (0:ℝ) < n := by exact_mod_cast hpos
    rw [LSeries.term_of_ne_zero hn0, cT, Pfun]
    have hpow : ((n : ℝ) ^ a : ℝ) = Real.exp (Real.log n * a) := Real.rpow_def_of_pos hnR a
    have hcpow : (n : ℂ) ^ s = cexp (((Real.log n : ℝ) : ℂ) * s) := by
      rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hn0), Complex.natCast_log]
    rw [hpow, hcpow, div_eq_mul_inv, ← Complex.exp_neg]
    generalize Real.log (n : ℝ) = L
    generalize max (u - L) 0 = M
    push_cast
    have key : cexp ((L : ℂ) * a) * cexp (-((a : ℂ) * u)) * cexp (-(s * u)) =
        cexp (-((L : ℂ) * s)) * cexp (-((s + a) * ((u : ℂ) - L))) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      ring
    linear_combination (c n * (M : ℂ)) * key

lemma hasLap_Afun {a : ℝ} (ha : 0 < a) {c : ℕ → ℂ} {s : ℂ} (hs : 0 < s.re)
    (hc : LSeriesSummable c s) : HasLap (Afun a c) s (LSeries c s / (s + a) ^ 2) := by
  have hz : 0 < (s + a).re := by
    rw [add_re, ofReal_re]
    linarith
  let F : ℕ → ℝ → ℂ := fun n u => c n * cT a n u * cexp (-(s * u))
  have hF : ∀ n u, F n u = LSeries.term c s n * Pfun (s + a) (u - Real.log n) :=
    fun n u => cT_mul_exp ha c s n u
  have hP := integrable_Pfun hz
  have hF_int' : ∀ n, Integrable (F n) := fun n => by
    rw [funext (hF n)]
    exact (hP.comp_sub_right _).const_mul _
  have hF_int : ∀ n, Integrable (F n) (volume.restrict (Ioi 0)) := fun n => (hF_int' n).restrict
  set J : ℝ := ∫ v, ‖Pfun (s + a) v‖ with hJ
  have hF_norm : ∀ n, ∫ u in Ioi (0:ℝ), ‖F n u‖ ≤ ‖LSeries.term c s n‖ * J := fun n => by
    calc ∫ u in Ioi (0:ℝ), ‖F n u‖ ≤ ∫ u, ‖F n u‖ :=
          setIntegral_le_integral (hF_int' n).norm (ae_of_all _ fun u => norm_nonneg _)
      _ = ∫ u, ‖LSeries.term c s n‖ * ‖Pfun (s + a) (u - Real.log n)‖ := by
          simp only [hF, norm_mul]
      _ = ‖LSeries.term c s n‖ * J := by
          rw [integral_const_mul, hJ, integral_sub_right_eq_self (fun v => ‖Pfun (s + a) v‖)]
  have hF_sum : Summable fun n => ∫ u in Ioi (0:ℝ), ‖F n u‖ :=
    Summable.of_nonneg_of_le (fun n => integral_nonneg fun u => norm_nonneg _) hF_norm
      ((Summable.norm hc).mul_right J)
  have hsumI := hasSum_integral_of_summable_integral_norm hF_int hF_sum
  have hF_val : ∀ n, ∫ u in Ioi (0:ℝ), F n u = LSeries.term c s n / (s + a) ^ 2 := fun n => by
    have h0 : ∀ u, u ∉ Ioi (0:ℝ) → F n u = 0 := fun u hu => by
      have h1 := Real.log_natCast_nonneg n
      have h2 : u ≤ 0 := not_lt.mp hu
      rw [hF, Pfun_of_nonpos _ (by linarith), mul_zero]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero h0]
    simp only [hF]
    rw [integral_const_mul, integral_sub_right_eq_self (Pfun (s + a)), integral_Pfun hz]
    ring
  have hsum2 : HasSum (fun n => LSeries.term c s n / (s + a) ^ 2)
      (LSeries c s / (s + a) ^ 2) := (Summable.hasSum hc).div_const _
  have hint_eq : ∫ u in Ioi (0:ℝ), ∑' n, F n u = LSeries c s / (s + a) ^ 2 := by
    refine hsumI.unique ?_
    simp only [hF_val]
    exact hsum2
  have hpt : ∀ u : ℝ, ∑' n, F n u = Afun a c u * cexp (-(s * u)) := fun u => by
    simp only [F]
    rw [tsum_mul_right]
    rfl
  have hmeas : AEStronglyMeasurable (fun u => ∑' n, F n u) (volume.restrict (Ioi 0)) := by
    simp only [hpt]
    exact ((continuous_Afun ha c).mul (by fun_prop)).aestronglyMeasurable
  have hI := integrable_tsum_of_summable_integral_norm hF_int hF_sum hmeas
  simp only [hpt] at hI hint_eq
  exact ⟨hI, hint_eq⟩

end Bach.EFB
end
end

-- BachClassGroup.ExplicitFormulaB
section
noncomputable section

open MeasureTheory Set Filter Topology Complex

namespace Bach

open EFB

theorem explicitFormulaB : ExplicitFormula := by
  intro a c m₁ m₂ S₁ S₂ ha hc hm₁ hm₂ hs₁ hs₂ hS₁ hS₂ hL u hu
  refine ⟨summable_kernReg ha hm₁ hs₁ hu, summable_kernReg ha hm₂ hs₂ hu, ?_⟩
  rcases hu.eq_or_lt with rfl | hu'
  · simp [kern, kernReg]
  · let R : ℝ → ℂ := fun v => kern a 0 v + kern a 1 v - Zfun a m₁ v + Zfun a m₂ v +
      (S₂ (1 + a) - S₁ (1 + a)) * ((v : ℂ) * cexp (-((a : ℂ) * v)))
    have hlap : ∀ s : ℂ, 1 < s.re → HasLap (fun v => Afun a c v - R v) s 0 := by
      intro s hs
      have hs0 : s ≠ 0 := fun h0 => by
        rw [h0] at hs
        simp at hs
        linarith
      have hs1 : s - 1 ≠ 0 := fun h0 => by
        have := congrArg Complex.re h0
        simp at this
        linarith
      have hsa : s + a ≠ 0 := fun h0 => by
        have := congrArg Complex.re h0
        simp at this
        linarith
      have h1a : (1 : ℂ) + a ≠ 0 := fun h0 => by
        have := congrArg Complex.re h0
        simp at this
        linarith
      have hA := hasLap_Afun ha (by linarith) (hc s hs)
      have hk0 := hasLap_kern (a := a) (w := 0) (s := s) (by simpa using ha.ne')
        (by simpa using (by linarith : (0:ℝ) < s.re)) (by linarith)
      have hk1 := hasLap_kern (a := a) (w := 1) (s := s) h1a (by simpa using hs) (by linarith)
      have hZ1 := hasLap_Zfun ha hm₁ hs₁ hs (hS₁ s hs)
      have hZ2 := hasLap_Zfun ha hm₂ hs₂ hs (hS₂ s hs)
      have hU := (hasLap_mul_exp (a := a) (s := s) (by linarith)).const_mul
        (S₂ (1 + a) - S₁ (1 + a))
      have h := hA.sub ((((hk0.add hk1).sub hZ1).add hZ2).add hU)
      refine h.congr_val ?_
      rw [hL s hs, sub_zero]
      field_simp
      ring
    have hcont : ContinuousOn (fun v => Afun a c v - R v) (Ioi 0) := by
      have hR : ContinuousOn R (Ioi 0) :=
        ((((continuous_kern a 0).add (continuous_kern a 1)).continuousOn.sub
          (continuousOn_Zfun ha hm₁ hs₁)).add (continuousOn_Zfun ha hm₂ hs₂)).add
          (Continuous.continuousOn (by fun_prop))
      exact (continuous_Afun ha c).continuousOn.sub hR
    have hzero := lerch (σ := 2) hcont
      (fun t => hlap _ (by norm_num [Complex.add_re, Complex.mul_re])) u hu'
    have hAR : Afun a c u = R u := sub_eq_zero.mp hzero
    have hcast : ((u * Real.exp (-(a * u)) : ℝ) : ℂ) = (u : ℂ) * cexp (-((a : ℂ) * u)) := by
      simp
    rw [← Afun_eq ha c u, hAR, hcast]
    rfl

end Bach
end
end

-- BachClassGroup.BachIneq.Kernel
section
noncomputable section

open Filter Topology
open scoped ComplexConjugate

namespace Bach

lemma natCast_mul_re (n : ℕ) (z : ℂ) : ((n : ℂ) * z).re = n * z.re := by
  rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul]

lemma one_add_ofReal_re (a : ℝ) : ((1 : ℂ) + a).re = 1 + a := by simp

lemma cexp_neg_half (a : ℝ) (ha : a = 1 / 2) (u : ℝ) :
    Complex.exp (-((a : ℂ) * u)) = ((Real.exp (-(u / 2)) : ℝ) : ℂ) := by
  subst ha
  push_cast
  congr 1
  ring

lemma rexp_neg_half (a : ℝ) (ha : a = 1 / 2) (u : ℝ) :
    Real.exp (-(a * u)) = Real.exp (-(u / 2)) := by
  subst ha
  congr 1
  ring

lemma kern_zero_eq (a : ℝ) (ha : a = 1 / 2) (u : ℝ) :
    kern a 0 u = ((4 * (1 - Real.exp (-(u / 2)) * (1 + u / 2)) : ℝ) : ℂ) := by
  unfold kern
  rw [cexp_neg_half a ha u]
  subst ha
  push_cast
  simp only [zero_mul, Complex.exp_zero, zero_add]
  ring

lemma kern_one_eq (a : ℝ) (ha : a = 1 / 2) (u : ℝ) :
    kern a 1 u =
      ((4 / 9 * (Real.exp u - Real.exp (-(u / 2)) * (1 + 3 / 2 * u)) : ℝ) : ℂ) := by
  unfold kern
  rw [cexp_neg_half a ha u]
  subst ha
  push_cast
  simp only [one_mul]
  ring

lemma re_one_div_sub (a : ℝ) (ha : a = 1 / 2) (ρ : ℂ) (hρ : ρ.re = 1 / 2) :
    (1 / ((1 : ℂ) + a - ρ)).re = 1 / ‖ρ + a‖ ^ 2 := by
  have h1 : ((1 : ℂ) + a - ρ).re = 1 := by
    rw [Complex.sub_re, one_add_ofReal_re, hρ, ha]; norm_num
  have h2 : ‖(1 : ℂ) + a - ρ‖ = ‖ρ + a‖ := by
    have h3 : (1 : ℂ) + a - ρ = conj (ρ + a) := by
      apply Complex.ext
      · rw [h1, Complex.conj_re, Complex.add_re, Complex.ofReal_re, hρ, ha]; norm_num
      · simp
    rw [h3, Complex.norm_conj]
  rw [one_div, Complex.inv_re, Complex.normSq_eq_norm_sq, h1, h2]

lemma kernReg_re_bound (a : ℝ) (ha : a = 1 / 2) (ρ : ℂ) (hρ : ρ.re = 1 / 2) (u : ℝ) :
    |(kernReg a ρ u).re + 2 * u * Real.exp (-(u / 2)) / ‖ρ + a‖ ^ 2| ≤
      (Real.exp (u / 2) + Real.exp (-(u / 2))) / ‖ρ + a‖ ^ 2 := by
  have hwre : (ρ + (a : ℂ)).re = 1 := by
    rw [Complex.add_re, Complex.ofReal_re, hρ, ha]; norm_num
  have hw0 : ρ + (a : ℂ) ≠ 0 := fun h => by rw [h] at hwre; simp at hwre
  have hcw0 : conj (ρ + (a : ℂ)) ≠ 0 := by
    intro h
    exact hw0 ((map_eq_zero _).1 h)
  have hc : (1 : ℂ) + a - ρ = conj (ρ + (a : ℂ)) := by
    apply Complex.ext
    · rw [Complex.sub_re, one_add_ofReal_re, Complex.conj_re, hwre, hρ, ha]; norm_num
    · simp
  have hN : (ρ + (a : ℂ)) * conj (ρ + (a : ℂ)) = ((‖ρ + (a : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hs : (ρ + (a : ℂ)) + conj (ρ + (a : ℂ)) = 2 := by
    rw [Complex.add_conj, hwre]; norm_num
  have hid : kernReg a ρ u =
      (Complex.exp (ρ * u) - ((Real.exp (-(u / 2)) : ℝ) : ℂ)) / (ρ + (a : ℂ)) ^ 2 -
        ((2 * u * Real.exp (-(u / 2)) / ‖ρ + (a : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
    have h2 : ((2 * u * Real.exp (-(u / 2)) / ‖ρ + (a : ℂ)‖ ^ 2 : ℝ) : ℂ) =
        ((ρ + (a : ℂ)) + conj (ρ + (a : ℂ))) * u * ((Real.exp (-(u / 2)) : ℝ) : ℂ) /
          ((ρ + (a : ℂ)) * conj (ρ + (a : ℂ))) := by
      rw [hN, hs]; push_cast; ring
    rw [h2]
    unfold kernReg kern
    rw [hc, cexp_neg_half a ha u]
    generalize conj (ρ + (a : ℂ)) = c at hcw0 ⊢
    generalize ρ + (a : ℂ) = w at hw0 ⊢
    field_simp
    ring
  have hre : (kernReg a ρ u).re + 2 * u * Real.exp (-(u / 2)) / ‖ρ + (a : ℂ)‖ ^ 2 =
      ((Complex.exp (ρ * u) - ((Real.exp (-(u / 2)) : ℝ) : ℂ)) / (ρ + (a : ℂ)) ^ 2).re := by
    rw [hid, Complex.sub_re, Complex.ofReal_re]; ring
  rw [hre]
  have h1 : ‖Complex.exp (ρ * u)‖ = Real.exp (u / 2) := by
    rw [Complex.norm_exp]
    congr 1
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hρ]; ring
  have h2 : ‖((Real.exp (-(u / 2)) : ℝ) : ℂ)‖ = Real.exp (-(u / 2)) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  calc |((Complex.exp (ρ * u) - ((Real.exp (-(u / 2)) : ℝ) : ℂ)) / (ρ + (a : ℂ)) ^ 2).re|
      ≤ ‖(Complex.exp (ρ * u) - ((Real.exp (-(u / 2)) : ℝ) : ℂ)) / (ρ + (a : ℂ)) ^ 2‖ :=
        Complex.abs_re_le_norm _
    _ = ‖Complex.exp (ρ * u) - ((Real.exp (-(u / 2)) : ℝ) : ℂ)‖ / ‖ρ + (a : ℂ)‖ ^ 2 := by
        rw [norm_div, norm_pow]
    _ ≤ (Real.exp (u / 2) + Real.exp (-(u / 2))) / ‖ρ + (a : ℂ)‖ ^ 2 := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        calc ‖Complex.exp (ρ * u) - ((Real.exp (-(u / 2)) : ℝ) : ℂ)‖
            ≤ ‖Complex.exp (ρ * u)‖ + ‖((Real.exp (-(u / 2)) : ℝ) : ℂ)‖ := norm_sub_le _ _
          _ = Real.exp (u / 2) + Real.exp (-(u / 2)) := by rw [h1, h2]

lemma order_ne_zero_re (ξ : ℂ → ℂ) (hz : ∀ s : ℂ, s.re ≠ 1 / 2 → ξ s ≠ 0) (ρ : ℂ)
    (h : analyticOrderNatAt ξ ρ ≠ 0) : ρ.re = 1 / 2 := by
  by_contra hne
  apply h
  have h0 : analyticOrderAt ξ ρ = 0 := analyticOrderAt_eq_zero.2 (Or.inr (hz ρ hne))
  simp [analyticOrderNatAt, h0]

lemma hasSum_order_div (a : ℝ) (ha : a = 1 / 2) (ξ : ℂ → ℂ) (hPF : PartialFractions ξ)
    (hz : ∀ s : ℂ, s.re ≠ 1 / 2 → ξ s ≠ 0) :
    HasSum (fun ρ : ℂ => (analyticOrderNatAt ξ ρ : ℝ) / ‖ρ + a‖ ^ 2)
      (logDeriv ξ (1 + a)).re := by
  have h := hPF.1 (1 + a) (by rw [one_add_ofReal_re, ha]; norm_num)
  have hfun : (fun ρ : ℂ => (analyticOrderNatAt ξ ρ : ℝ) / ‖ρ + a‖ ^ 2) =
      fun ρ : ℂ => (analyticOrderNatAt ξ ρ : ℝ) * (1 / ((1 : ℂ) + a - ρ)).re := by
    funext ρ
    by_cases hm : analyticOrderNatAt ξ ρ = 0
    · simp [hm]
    · rw [re_one_div_sub a ha ρ (order_ne_zero_re ξ hz ρ hm)]; ring
  rw [hfun]
  exact h

lemma abs_zeroSum_le (a : ℝ) (ha : a = 1 / 2) (ξ : ℂ → ℂ) (hPF : PartialFractions ξ)
    (hz : ∀ s : ℂ, s.re ≠ 1 / 2 → ξ s ≠ 0) (u : ℝ)
    (hS : Summable (fun ρ : ℂ => (analyticOrderNatAt ξ ρ : ℂ) * kernReg a ρ u)) :
    |(∑' ρ : ℂ, (analyticOrderNatAt ξ ρ : ℂ) * kernReg a ρ u).re +
        2 * u * Real.exp (-(u / 2)) * (logDeriv ξ (1 + a)).re| ≤
      (Real.exp (u / 2) + Real.exp (-(u / 2))) * (logDeriv ξ (1 + a)).re := by
  have hE := hasSum_order_div a ha ξ hPF hz
  have hT : HasSum (fun ρ : ℂ => (analyticOrderNatAt ξ ρ : ℝ) * (kernReg a ρ u).re)
      (∑' ρ : ℂ, (analyticOrderNatAt ξ ρ : ℂ) * kernReg a ρ u).re := by
    have h := Complex.hasSum_re hS.hasSum
    simpa only [natCast_mul_re] using h
  have hsum := hT.add (hE.mul_left (2 * u * Real.exp (-(u / 2))))
  have hA := hE.mul_left (Real.exp (u / 2) + Real.exp (-(u / 2)))
  have hpt : ∀ ρ : ℂ,
      |(analyticOrderNatAt ξ ρ : ℝ) * (kernReg a ρ u).re +
          2 * u * Real.exp (-(u / 2)) * ((analyticOrderNatAt ξ ρ : ℝ) / ‖ρ + a‖ ^ 2)| ≤
        (Real.exp (u / 2) + Real.exp (-(u / 2))) *
          ((analyticOrderNatAt ξ ρ : ℝ) / ‖ρ + a‖ ^ 2) := by
    intro ρ
    by_cases hm : analyticOrderNatAt ξ ρ = 0
    · simp [hm]
    · have hb := kernReg_re_bound a ha ρ (order_ne_zero_re ξ hz ρ hm) u
      have hm0 : (0 : ℝ) ≤ (analyticOrderNatAt ξ ρ : ℝ) := Nat.cast_nonneg _
      have e1 : (analyticOrderNatAt ξ ρ : ℝ) * (kernReg a ρ u).re +
          2 * u * Real.exp (-(u / 2)) * ((analyticOrderNatAt ξ ρ : ℝ) / ‖ρ + a‖ ^ 2) =
          (analyticOrderNatAt ξ ρ : ℝ) *
            ((kernReg a ρ u).re + 2 * u * Real.exp (-(u / 2)) / ‖ρ + a‖ ^ 2) := by ring
      rw [e1, abs_mul, abs_of_nonneg hm0]
      calc (analyticOrderNatAt ξ ρ : ℝ) *
            |(kernReg a ρ u).re + 2 * u * Real.exp (-(u / 2)) / ‖ρ + a‖ ^ 2|
          ≤ (analyticOrderNatAt ξ ρ : ℝ) *
            ((Real.exp (u / 2) + Real.exp (-(u / 2))) / ‖ρ + a‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hb hm0
        _ = _ := by ring
  rw [abs_le]
  constructor
  · have h := hasSum_le (fun ρ => (abs_le.1 (hpt ρ)).1) hA.neg hsum
    linarith
  · have h := hasSum_le (fun ρ => (abs_le.1 (hpt ρ)).2) hsum hA
    linarith

theorem abstract_bach (h9 : ExplicitFormula) (a : ℝ) (ha : a = 1 / 2) (c : ℕ → ℂ)
    (ξ₁ ξ₂ : ℂ → ℂ) (hPF1 : PartialFractions ξ₁) (hPF2 : PartialFractions ξ₂)
    (hz1 : ∀ s : ℂ, s.re ≠ 1 / 2 → ξ₁ s ≠ 0) (hz2 : ∀ s : ℂ, s.re ≠ 1 / 2 → ξ₂ s ≠ 0)
    (hsum : ∀ s : ℂ, 1 < s.re → LSeriesSummable c s)
    (hL : ∀ s : ℂ, 1 < s.re →
      LSeries c s = 1 / s + 1 / (s - 1) - logDeriv ξ₁ s + logDeriv ξ₂ s)
    (u : ℝ) (hu : 0 ≤ u) (hc : ∀ n ∈ Finset.Icc 1 ⌊Real.exp u⌋₊, c n = 0) :
    4 / 9 * (Real.exp u - Real.exp (-(u / 2)) * (1 + 3 / 2 * u)) +
        4 * (1 - Real.exp (-(u / 2)) * (1 + u / 2)) ≤
      (Real.exp (u / 2) + Real.exp (-(u / 2))) *
          ((logDeriv ξ₁ (1 + a)).re + (logDeriv ξ₂ (1 + a)).re) -
        u * Real.exp (-(u / 2)) * ((logDeriv ξ₁ (1 + a)).re - (logDeriv ξ₂ (1 + a)).re) := by
  have hs0 : (1 : ℝ) / 2 < ((1 : ℂ) + a).re := by rw [one_add_ofReal_re, ha]; norm_num
  obtain ⟨hS1, hS2, heq⟩ := h9 a c (analyticOrderNatAt ξ₁) (analyticOrderNatAt ξ₂)
    (logDeriv ξ₁) (logDeriv ξ₂) (by rw [ha]; norm_num) hsum
    (order_ne_zero_re ξ₁ hz1) (order_ne_zero_re ξ₂ hz2)
    (hasSum_order_div a ha ξ₁ hPF1 hz1).summable (hasSum_order_div a ha ξ₂ hPF2 hz2).summable
    (fun s hs => hPF1.2 s (1 + a) (by linarith) hs0)
    (fun s hs => hPF2.2 s (1 + a) (by linarith) hs0) hL u hu
  have hB1 := abs_zeroSum_le a ha ξ₁ hPF1 hz1 u hS1
  have hB2 := abs_zeroSum_le a ha ξ₂ hPF2 hz2 u hS2
  have h0 : ∑ n ∈ Finset.Icc 1 ⌊Real.exp u⌋₊,
      c n * (((n : ℝ) ^ a * Real.exp (-(a * u)) * (u - Real.log n) : ℝ) : ℂ) = 0 :=
    Finset.sum_eq_zero (fun n hn => by rw [hc n hn, zero_mul])
  rw [h0] at heq
  have hre := congrArg Complex.re heq
  rw [kern_zero_eq a ha, kern_one_eq a ha, rexp_neg_half a ha] at hre
  simp only [Complex.zero_re, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero] at hre
  rw [abs_le] at hB1 hB2
  linarith [hB1.2, hB2.1]

end Bach
end
end

-- BachClassGroup.BachIneq
section
noncomputable section

open NumberField Filter Topology DedekindZetaZeroFree
open scoped NumberField ComplexConjugate nonZeroDivisors Classical

namespace Bach

variable (K : Type) [Field K] [NumberField K]


lemma trivChar_isEvenRayChar : ERH.IsEvenRayChar (trivChar K) := by
  intro α hα _
  have h : Ideal.span {α} ≠ (⊥ : Ideal (𝓞 K)) := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact hα
  rw [trivChar_apply, ite_eq_right h]

def archTerm (s : ℂ) : ℂ :=
  (Real.log (absDiscr K) : ℂ) / 2 + (Module.finrank ℚ K : ℂ) * logDeriv Complex.Gammaℝ s

lemma archTerm_re (s : ℂ) : (archTerm K s).re =
    Real.log (absDiscr K) / 2 + (Module.finrank ℚ K : ℝ) * (logDeriv Complex.Gammaℝ s).re := by
  have h : ((Real.log (absDiscr K) : ℂ) / 2) = ((Real.log (absDiscr K) / 2 : ℝ) : ℂ) := by simp
  rw [archTerm, Complex.add_re, natCast_mul_re, h, Complex.ofReal_re]

theorem bachInequality (h1 : ThetaPackage K) (h3 : CompletedLCriticalLineClass K)
    (h4 : PositivityThm) (h5 : PartialFractionsThm) (h6 : VonMangoldtFacts K)
    (h7 : LogDerivCompletedL K) (h8 : DigammaBound) (h9 : ExplicitFormula)
    (hN : ∀ χ : RayClassCharacter K ⊤, ERH.IsEvenRayChar χ → ∀ I : Ideal (𝓞 K), ‖χ I‖ ≤ 1) :
    BachInequality K := by
  intro hTR χ hχ hnp x hx htriv
  have := hTR
  obtain ⟨-, hvmle, hvmeq⟩ := h6
  have hχ₀ := trivChar_isEvenRayChar K
  have hp₀ := trivChar_isPrincipal K
  obtain ⟨Λ₁, hΛ₁⟩ := h1 (trivChar K) hχ₀
  obtain ⟨Λ₂, hΛ₂⟩ := h1 χ hχ
  have hC1 := h3 (trivChar K) hχ₀ Λ₁ hΛ₁
  have hC2 := h3 χ hχ Λ₂ hΛ₂
  have hPF1 := h5 Λ₁ hC1 (h4 Λ₁ hC1)
  have hPF2 := h5 Λ₂ hC2 (h4 Λ₂ hC2)

  have hL1 : ∀ s : ℂ, 1 < s.re → LSeriesHasSum (New.vonMangoldtRay K (trivChar K)) s
      (1 / s + 1 / (s - 1) + archTerm K s - logDeriv Λ₁ s) := by
    intro s hs
    have h := h7 (trivChar K) hχ₀ Λ₁ hΛ₁ s hs
    rw [ite_eq_left hp₀] at h
    exact h
  have hL2 : ∀ s : ℂ, 1 < s.re → LSeriesHasSum (New.vonMangoldtRay K χ) s
      (archTerm K s - logDeriv Λ₂ s) := by
    intro s hs
    have h := h7 χ hχ Λ₂ hΛ₂ s hs
    rw [ite_eq_right hnp, zero_add] at h
    exact h
  have hLc : ∀ s : ℂ, 1 < s.re →
      LSeriesHasSum (New.vonMangoldtRay K (trivChar K) - New.vonMangoldtRay K χ) s
        (1 / s + 1 / (s - 1) - logDeriv Λ₁ s + logDeriv Λ₂ s) := by
    intro s hs
    have h := (hL1 s hs).sub (hL2 s hs)
    have e : 1 / s + 1 / (s - 1) + archTerm K s - logDeriv Λ₁ s -
        (archTerm K s - logDeriv Λ₂ s) = 1 / s + 1 / (s - 1) - logDeriv Λ₁ s + logDeriv Λ₂ s := by
      ring
    rw [e] at h
    exact h
  have hx0 : 0 < x := by linarith
  have hu : 0 ≤ Real.log x := Real.log_nonneg hx
  have hczero : ∀ n ∈ Finset.Icc 1 ⌊Real.exp (Real.log x)⌋₊,
      (New.vonMangoldtRay K (trivChar K) - New.vonMangoldtRay K χ) n = 0 := by
    intro n hn
    rw [Real.exp_log hx0] at hn
    have hnx : (n : ℝ) ≤ x := (Nat.le_floor_iff hx0.le).1 (Finset.mem_Icc.1 hn).2
    rw [Pi.sub_apply, hvmeq χ x htriv n hnx, sub_self]
  have key := abstract_bach h9 (1 / 2) rfl
    (New.vonMangoldtRay K (trivChar K) - New.vonMangoldtRay K χ) Λ₁ Λ₂ hPF1 hPF2
    hC1.ne_zero hC2.ne_zero (fun s hs => (hLc s hs).LSeriesSummable)
    (fun s hs => (hLc s hs).LSeries_eq) (Real.log x) hu hczero

  have hs₀ : (1 : ℂ) + ((1 / 2 : ℝ) : ℂ) = 3 / 2 := by push_cast; norm_num
  have hs₀' : (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) := by push_cast; rfl
  have hs₀re : 1 < (3 / 2 : ℂ).re := by rw [hs₀', Complex.ofReal_re]; norm_num
  rw [hs₀] at key
  have hE1 : 0 ≤ (logDeriv Λ₁ (3 / 2)).re := by
    have h := h4 Λ₁ hC1 ∅ (3 / 2) (by linarith)
    simpa using h
  have hZ := (hL1 (3 / 2) hs₀re).add (hL2 (3 / 2) hs₀re)
  have hZre := Complex.hasSum_re hZ
  have hterm : ∀ n : ℕ, 0 ≤ (LSeries.term
      (New.vonMangoldtRay K (trivChar K) + New.vonMangoldtRay K χ) (3 / 2) n).re := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [LSeries.term_of_ne_zero hn, hs₀', ← Complex.ofReal_natCast,
        ← Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.div_ofReal_re]
      apply div_nonneg _ (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      rw [Pi.add_apply, Complex.add_re]
      have i1 := hvmle χ (hN χ hχ) n
      have i2 := Complex.abs_re_le_norm (New.vonMangoldtRay K χ n)
      have i3 := neg_abs_le (New.vonMangoldtRay K χ n).re
      linarith
  have hV := hasSum_le hterm hasSum_zero hZre
  have hfrac : (1 : ℂ) / (3 / 2) + 1 / (3 / 2 - 1) = ((8 / 3 : ℝ) : ℂ) := by
    push_cast; norm_num
  rw [hfrac] at hV
  simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, archTerm_re] at hV
  have hdig := h8
  unfold DigammaBound at hdig

  have hpi : 0 ≤ Real.log Real.pi := Real.log_nonneg (by linarith [Real.pi_gt_three])
  have hγ : 0 ≤ Real.eulerMascheroniConstant := by
    linarith [Real.one_half_lt_eulerMascheroniConstant]
  have hn0 : (0 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := Nat.cast_nonneg _
  have hncst : 0 ≤ (Module.finrank ℚ K : ℝ) *
      (Real.log Real.pi + Real.eulerMascheroniConstant) := mul_nonneg hn0 (by linarith)
  have hng : (Module.finrank ℚ K : ℝ) * (logDeriv Complex.Gammaℝ (3 / 2)).re ≤
      (Module.finrank ℚ K : ℝ) * (-(Real.log Real.pi + Real.eulerMascheroniConstant) / 2) :=
    mul_le_mul_of_nonneg_left hdig hn0
  have hsq : Real.exp (Real.log x / 2) = Real.sqrt x := by
    rw [Real.exp_half, Real.exp_log hx0]
  have hsqpos : 0 < Real.sqrt x := Real.sqrt_pos.2 hx0
  have hF : Real.exp (-(Real.log x / 2)) = 1 / Real.sqrt x := by
    rw [Real.exp_neg, hsq, one_div]
  have hk0 : 0 ≤ 1 - 1 / Real.sqrt x * (1 + Real.log x / 2) := by
    have h := Real.add_one_le_exp (Real.log x / 2)
    rw [hsq] at h
    have h' : 1 / Real.sqrt x * (1 + Real.log x / 2) ≤ 1 / Real.sqrt x * Real.sqrt x :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    rw [one_div, inv_mul_cancel₀ hsqpos.ne'] at h'
    rw [one_div]
    linarith
  rw [Real.exp_log hx0, hsq, hF] at key
  have hA : 0 ≤ Real.sqrt x + 1 / Real.sqrt x := by positivity
  have hB : 0 ≤ Real.log x * (1 / Real.sqrt x) := mul_nonneg hu (by positivity)
  have p1 := mul_le_mul_of_nonneg_left (a := Real.sqrt x + 1 / Real.sqrt x)
    (b := (logDeriv Λ₁ (3 / 2)).re + (logDeriv Λ₂ (3 / 2)).re)
    (c := Real.log (absDiscr K) -
      (Module.finrank ℚ K : ℝ) * (Real.log Real.pi + Real.eulerMascheroniConstant) + 8 / 3)
    (by linarith) hA
  have p2 := mul_le_mul_of_nonneg_left (a := Real.log x * (1 / Real.sqrt x))
    (b := (logDeriv Λ₂ (3 / 2)).re - (logDeriv Λ₁ (3 / 2)).re + 2 / 3)
    (c := Real.log (absDiscr K) + 16 / 3)
    (by linarith) hB
  have e1 : 4 / 9 / Real.sqrt x = 4 / 9 * (1 / Real.sqrt x) := by ring
  have e2 : Real.log x / Real.sqrt x = Real.log x * (1 / Real.sqrt x) := by ring
  rw [e1, e2]
  linarith

end Bach
end
end

-- BachClassGroup.Main
section
noncomputable section

open NumberField
open scoped NumberField nonZeroDivisors

namespace Bach

variable (K : Type) [Field K] [NumberField K]

theorem bachInequality_holds : BachInequality K := by
  have hN : ∀ χ : DedekindZetaZeroFree.RayClassCharacter K ⊤, ERH.IsEvenRayChar χ →
      ∀ I : Ideal (𝓞 K), ‖χ I‖ ≤ 1 := fun χ hχ I => evenChar_norm_le_one χ hχ I
  have hZ : CompletedLZeros K := completedLZeros K
  have h1 : ThetaPackage K := thetaPackageA K
  have h3 : CompletedLCriticalLineClass K :=
    completedLCriticalLineClassB K hZ gammaRatioBound hN
  have h4 : PositivityThm := positivityThmA
  have h5 : PartialFractionsThm := partialFractionsThmA affineLemma
  have h6 : VonMangoldtFacts K := vonMangoldtFacts K
  have h7 : LogDerivCompletedL K := logDerivCompletedL K hZ hN
  have h8 : DigammaBound := digammaBound
  have h9 : ExplicitFormula := explicitFormulaB
  have key : BachInequality K := bachInequality K h1 h3 h4 h5 h6 h7 h8 h9 hN
  intro inst
  exact key

theorem classGroup_generatedBy_primes_norm_le_six_log_sq [NumberField.IsTotallyReal K] :
    GeneratedBySmallPrimes K (6 * Real.log (absDiscr K) ^ 2) :=
  generatedBySmallPrimes_six_of_interfaces K (existsCharOfNotGenerated K) (smallDiscrCase K)
    (degreeOneCase K) (bachInequality_holds K) (noBadChar K)

theorem bach_classGroup_bound [NumberField.IsTotallyReal K] :
    GeneratedBySmallPrimes K (12 * Real.log (absDiscr K) ^ 2) :=
  generatedBySmallPrimes_twelve_of_interfaces K (existsCharOfNotGenerated K) (smallDiscrCase K)
    (degreeOneCase K) (bachInequality_holds K) (noBadChar K)

end Bach

theorem bach_classGroup_generators_of_totallyReal
    (K : Type) [Field K] [NumberField K] [NumberField.IsTotallyReal K] :
    Subgroup.closure {c : ClassGroup (𝓞 K) | ∃ P : (Ideal (𝓞 K))⁰,
        (P : Ideal (𝓞 K)).IsPrime ∧
        (Ideal.absNorm (P : Ideal (𝓞 K)) : ℝ) ≤
          12 * Real.log |(NumberField.discr K : ℝ)| ^ 2 ∧
        ClassGroup.mk0 P = c} = ⊤ :=
  Bach.bach_classGroup_bound K

theorem classGroup_generators_six_of_totallyReal
    (K : Type) [Field K] [NumberField K] [NumberField.IsTotallyReal K] :
    Subgroup.closure {c : ClassGroup (𝓞 K) | ∃ P : (Ideal (𝓞 K))⁰,
        (P : Ideal (𝓞 K)).IsPrime ∧
        (Ideal.absNorm (P : Ideal (𝓞 K)) : ℝ) ≤
          6 * Real.log |(NumberField.discr K : ℝ)| ^ 2 ∧
        ClassGroup.mk0 P = c} = ⊤ :=
  Bach.classGroup_generatedBy_primes_norm_le_six_log_sq K

theorem realQuadratic_classGroup_generators
    (K : Type) [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    (_hK : Module.finrank ℚ K = 2) :
    Subgroup.closure {c : ClassGroup (𝓞 K) | ∃ P : (Ideal (𝓞 K))⁰,
        (P : Ideal (𝓞 K)).IsPrime ∧
        (Ideal.absNorm (P : Ideal (𝓞 K)) : ℝ) ≤
          6 * Real.log |(NumberField.discr K : ℝ)| ^ 2 ∧
        ClassGroup.mk0 P = c} = ⊤ :=
  classGroup_generators_six_of_totallyReal K
end
end
