import Mathlib
import Conjectures.MathEncyclopedia.ExactRank28.Foundations
import Conjectures.MathEncyclopedia.ExactRank28.Poisson
import Conjectures.MathEncyclopedia.ExactRank28.Mellin
import Conjectures.MathEncyclopedia.ExactRank28.Theta
import Conjectures.MathEncyclopedia.ExactRank28.Zeros
import Conjectures.MathEncyclopedia.ExactRank28.Growth
import Conjectures.MathEncyclopedia.ExactRank28.Bach

noncomputable section

open NumberField Filter Topology DedekindZetaZeroFree
open scoped NumberField ComplexConjugate nonZeroDivisors Classical

namespace Conjectures.MathEncyclopedia.ExactRank29.BachMixedSignature

def CompletedLZerosGen (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ (χ : RayClassCharacter K ⊤), ERH.IsEvenRayChar χ →
    ∀ Λ : ℂ → ℂ, Bach.IsCompletedL K χ Λ →
      New.IsEntireRayHeckeL K χ (New.entireRayHeckeL K χ) ∧
      (∀ s : ℂ, 0 < s.re → Λ s = (if χ.IsPrincipal then s else 1) *
        AbelianQuotient.zetaGammaFactor K s * New.entireRayHeckeL K χ s) ∧
      (∀ s : ℂ, s.re ≠ 1 / 2 → Λ s ≠ 0)

def CompletedLCriticalLineClassGen (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ (χ : RayClassCharacter K ⊤), ERH.IsEvenRayChar χ →
    ∀ Λ : ℂ → ℂ, Bach.IsCompletedL K χ Λ → Bach.CriticalLineClass Λ

def archTermGen (K : Type) [Field K] [NumberField K] (s : ℂ) : ℂ :=
  (Real.log (Bach.absDiscr K) : ℂ) / 2 +
    (InfinitePlace.nrRealPlaces K : ℂ) * logDeriv Complex.Gammaℝ s +
    (InfinitePlace.nrComplexPlaces K : ℂ) * logDeriv Complex.Gammaℂ s

def LogDerivCompletedLGen (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ (χ : RayClassCharacter K ⊤), ERH.IsEvenRayChar χ →
    ∀ Λ : ℂ → ℂ, Bach.IsCompletedL K χ Λ → ∀ s : ℂ, 1 < s.re →
      LSeriesHasSum (New.vonMangoldtRay K χ) s
        ((if χ.IsPrincipal then 1 / s + 1 / (s - 1) else 0) +
          archTermGen K s - logDeriv Λ s)

def BachInequalityGen (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ (χ : RayClassCharacter K ⊤), ERH.IsEvenRayChar χ →
    ¬ χ.IsPrincipal → ∀ x : ℝ, 1 ≤ x → Bach.TrivialOnSmallPrimes K χ x →
      4 / 9 * x ≤ 4 / 9 / Real.sqrt x +
        (Real.sqrt x + 1 / Real.sqrt x) *
          (Real.log (Bach.absDiscr K) -
            (Module.finrank ℚ K : ℝ) * (Real.log Real.pi + Real.eulerMascheroniConstant) + 8 / 3) +
        Real.log x / Real.sqrt x * (Real.log (Bach.absDiscr K) + 16 / 3)

lemma isEntireRayHeckeL_entireRayHeckeL_gen (K : Type) [Field K] [NumberField K]
    (χ : RayClassCharacter K ⊤) (hχ : ERH.IsEvenRayChar χ) :
    New.IsEntireRayHeckeL K χ (New.entireRayHeckeL K χ) := by
  obtain ⟨L, hL, -⟩ := Bach.ray_entire_ne χ hχ
  have hex : ∃ F : ℂ → ℂ, New.IsEntireRayHeckeL K χ F := ⟨L, hL⟩
  rw [New.entireRayHeckeL, dite_eq_left hex]
  exact hex.choose_spec

theorem completedLZeros_gen (K : Type) [Field K] [NumberField K] : CompletedLZerosGen K := by
  intro χ hχ Λ hΛ
  have hL := isEntireRayHeckeL_entireRayHeckeL_gen K χ hχ
  have hnz : ∀ ρ : ℂ, 1 / 2 < ρ.re → New.entireRayHeckeL K χ ρ ≠ 0 := fun ρ hρ =>
    Bach.evenRayNonzero χ hχ hρ
  have hEq : ∀ s : ℂ, 0 < s.re → Λ s = (if χ.IsPrincipal then s else 1) *
      AbelianQuotient.zetaGammaFactor K s * New.entireRayHeckeL K χ s := by
    have hU : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    have hf : AnalyticOnNhd ℂ Λ {s : ℂ | 0 < s.re} :=
      hΛ.differentiable.differentiableOn.analyticOnNhd hU
    have hg : AnalyticOnNhd ℂ (fun s : ℂ => (if χ.IsPrincipal then s else 1) *
        AbelianQuotient.zetaGammaFactor K s * New.entireRayHeckeL K χ s) {s : ℂ | 0 < s.re} := by
      refine DifferentiableOn.analyticOnNhd ?_ hU
      intro s hs
      refine DifferentiableAt.differentiableWithinAt ?_
      have hp : DifferentiableAt ℂ (fun s : ℂ => if χ.IsPrincipal then s else 1) s := by
        by_cases hpr : χ.IsPrincipal
        · simp only [hpr, ↓reduceIte]; exact differentiableAt_id
        · simp only [hpr, ↓reduceIte]; exact differentiableAt_const _
      exact (hp.mul (Bach.differentiableAt_zetaGammaFactor K hs)).mul (hL.1 s)
    have h2 : (2 : ℂ) ∈ {s : ℂ | 0 < s.re} := by simp
    have hev : Λ =ᶠ[𝓝 (2 : ℂ)] fun s : ℂ => (if χ.IsPrincipal then s else 1) *
        AbelianQuotient.zetaGammaFactor K s * New.entireRayHeckeL K χ s := by
      have hmem : {s : ℂ | 1 < s.re} ∈ 𝓝 (2 : ℂ) :=
        (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
      filter_upwards [hmem] with s hs
      rw [hΛ.eq_series s hs, hL.2 s hs]
      split_ifs <;> ring
    exact fun s hs => hf.eqOn_of_preconnected_of_eventuallyEq hg
      (convex_halfSpace_re_gt 0).isPreconnected h2 hev hs
  have hpos : ∀ s : ℂ, 1 / 2 < s.re → Λ s ≠ 0 := by
    intro s hs
    have hs0 : 0 < s.re := by linarith
    rw [hEq s hs0]
    refine mul_ne_zero (mul_ne_zero ?_ (Bach.zetaGammaFactor_ne_zero K hs0)) (hnz s hs)
    split_ifs
    · intro h0; rw [h0] at hs0; simp at hs0
    · exact one_ne_zero
  refine ⟨hL, hEq, ?_⟩
  intro s hs
  rcases lt_or_gt_of_ne hs with h | h
  · obtain ⟨W, -, hfe⟩ := hΛ.functional_equation
    have h1 : Λ (1 - conj s) ≠ 0 := hpos _ (by simp; linarith)
    intro h0
    have h2 := hfe s
    rw [h0, mul_zero] at h2
    exact h1 ((map_eq_zero _).mp h2)
  · exact hpos s h

lemma zetaGammaFactor_eq_gen (K : Type) [Field K] [NumberField K] :
    AbelianQuotient.zetaGammaFactor K =
      fun z : ℂ => ((Bach.absDiscr K : ℝ) : ℂ) ^ (z / 2) *
        Complex.Gammaℝ z ^ InfinitePlace.nrRealPlaces K *
        Complex.Gammaℂ z ^ InfinitePlace.nrComplexPlaces K := by
  funext z
  rw [AbelianQuotient.zetaGammaFactor, Bach.discr_cast_eq]

lemma zetaGammaFactor_facts_gen (K : Type) [Field K] [NumberField K] {s : ℂ} (hs : 0 < s.re) :
    AbelianQuotient.zetaGammaFactor K s ≠ 0 ∧
    DifferentiableAt ℂ (AbelianQuotient.zetaGammaFactor K) s ∧
    logDeriv (AbelianQuotient.zetaGammaFactor K) s = archTermGen K s := by
  rw [zetaGammaFactor_eq_gen]
  have hD : ((Bach.absDiscr K : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Bach.absDiscr_pos K).ne'
  have hΓR0 : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hs
  have hΓRd : DifferentiableAt ℂ Complex.Gammaℝ s := Bach.differentiableAt_Gammaℝ_of_re_pos hs
  have hΓC0 : Complex.Gammaℂ s ≠ 0 := Bach.Gammaℂ_ne_zero_of_re_pos hs
  have hΓCd : DifferentiableAt ℂ Complex.Gammaℂ s := Bach.differentiableAt_Gammaℂ_of_re_pos hs
  have hf : HasDerivAt (fun z : ℂ => ((Bach.absDiscr K : ℝ) : ℂ) ^ (z / 2))
      (((Bach.absDiscr K : ℝ) : ℂ) ^ (s / 2) *
        Complex.log ((Bach.absDiscr K : ℝ) : ℂ) * (1 / 2)) s := by
    have h := ((hasDerivAt_id s).div_const (2 : ℂ)).const_cpow
      (c := ((Bach.absDiscr K : ℝ) : ℂ)) (Or.inl hD)
    simpa using h
  have hf0 : ((Bach.absDiscr K : ℝ) : ℂ) ^ (s / 2) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl hD)
  have hgR0 : Complex.Gammaℝ s ^ InfinitePlace.nrRealPlaces K ≠ 0 := pow_ne_zero _ hΓR0
  have hgRd : DifferentiableAt ℂ (fun z : ℂ => Complex.Gammaℝ z ^ InfinitePlace.nrRealPlaces K) s :=
    hΓRd.pow _
  have hgC0 : Complex.Gammaℂ s ^ InfinitePlace.nrComplexPlaces K ≠ 0 := pow_ne_zero _ hΓC0
  have hgCd : DifferentiableAt ℂ
      (fun z : ℂ => Complex.Gammaℂ z ^ InfinitePlace.nrComplexPlaces K) s :=
    hΓCd.pow _
  have hmul1 : logDeriv (fun z : ℂ => ((Bach.absDiscr K : ℝ) : ℂ) ^ (z / 2) *
        Complex.Gammaℝ z ^ InfinitePlace.nrRealPlaces K) s =
      logDeriv (fun z : ℂ => ((Bach.absDiscr K : ℝ) : ℂ) ^ (z / 2)) s +
        logDeriv (fun z : ℂ => Complex.Gammaℝ z ^ InfinitePlace.nrRealPlaces K) s :=
    logDeriv_fun_mul s hf0 hgR0 hf.differentiableAt hgRd
  have hmul2 : logDeriv (fun z : ℂ => ((Bach.absDiscr K : ℝ) : ℂ) ^ (z / 2) *
        Complex.Gammaℝ z ^ InfinitePlace.nrRealPlaces K *
        Complex.Gammaℂ z ^ InfinitePlace.nrComplexPlaces K) s =
      logDeriv (fun z : ℂ => ((Bach.absDiscr K : ℝ) : ℂ) ^ (z / 2) *
        Complex.Gammaℝ z ^ InfinitePlace.nrRealPlaces K) s +
        logDeriv (fun z : ℂ => Complex.Gammaℂ z ^ InfinitePlace.nrComplexPlaces K) s :=
    logDeriv_fun_mul s (mul_ne_zero hf0 hgR0) hgC0 (hf.differentiableAt.mul hgRd) hgCd
  refine ⟨mul_ne_zero (mul_ne_zero hf0 hgR0) hgC0, (hf.differentiableAt.mul hgRd).mul hgCd, ?_⟩
  rw [hmul2, hmul1, logDeriv_fun_pow hΓRd, logDeriv_fun_pow hΓCd, logDeriv_apply, hf.deriv,
    archTermGen, Complex.ofReal_log (Bach.absDiscr_pos K).le]
  rw [mul_assoc, mul_div_cancel_left₀ _ hf0]
  ring

theorem logDerivCompletedL_gen (K : Type) [Field K] [NumberField K] (hZ : CompletedLZerosGen K)
    (hN : ∀ χ : RayClassCharacter K ⊤, ERH.IsEvenRayChar χ → ∀ I : Ideal (𝓞 K), ‖χ I‖ ≤ 1) :
    LogDerivCompletedLGen K := by
  intro χ hχ Λ hΛ s hs
  obtain ⟨hL, hprod, -⟩ := hZ χ hχ Λ hΛ
  have hs0 : 0 < s.re := by linarith
  have hsne : s ≠ 0 := by
    rintro rfl
    simp at hs0
  have hL0 : New.entireRayHeckeL K χ s ≠ 0 :=
    Bach.evenRayNonzero χ hχ (by linarith)
  have hLd : DifferentiableAt ℂ (New.entireRayHeckeL K χ) s := hL.1 s
  obtain ⟨hG0, hGd, hGl⟩ := zetaGammaFactor_facts_gen K hs0
  have hsum := New.IsEntireRayHeckeL.LSeriesHasSum_vonMangoldtRay (hN χ hχ) hL hs
  have hev : Λ =ᶠ[𝓝 s] fun z : ℂ => (if χ.IsPrincipal then z else 1) *
      AbelianQuotient.zetaGammaFactor K z * New.entireRayHeckeL K χ z := by
    have hopen : IsOpen {z : ℂ | (0 : ℝ) < z.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds hs0] with z hz
    exact hprod z hz
  have hlog : logDeriv Λ s = logDeriv (fun z : ℂ => (if χ.IsPrincipal then z else 1) *
      AbelianQuotient.zetaGammaFactor K z * New.entireRayHeckeL K χ z) s :=
    (logDeriv_congr_nhds hev).self_of_nhds
  convert hsum using 1
  rw [hlog]
  by_cases hP : χ.IsPrincipal
  · simp only [hP, ite_true]
    have h1 : logDeriv (fun z : ℂ => z * AbelianQuotient.zetaGammaFactor K z) s =
        1 / s + logDeriv (AbelianQuotient.zetaGammaFactor K) s := by
      have h := logDeriv_fun_mul (f := fun z : ℂ => z)
        (g := AbelianQuotient.zetaGammaFactor K) s hsne hG0 differentiableAt_fun_id hGd
      rw [h, logDeriv_id']
    have h2 : logDeriv (fun z : ℂ => z * AbelianQuotient.zetaGammaFactor K z *
          New.entireRayHeckeL K χ z) s =
        logDeriv (fun z : ℂ => z * AbelianQuotient.zetaGammaFactor K z) s +
          logDeriv (New.entireRayHeckeL K χ) s :=
      logDeriv_fun_mul (f := fun z : ℂ => z * AbelianQuotient.zetaGammaFactor K z)
        (g := New.entireRayHeckeL K χ) s (mul_ne_zero hsne hG0) hL0
        (differentiableAt_fun_id.mul hGd) hLd
    rw [h2, h1, hGl]
    ring
  · simp only [hP, ite_false, one_mul]
    have h2 : logDeriv (fun z : ℂ => AbelianQuotient.zetaGammaFactor K z *
          New.entireRayHeckeL K χ z) s =
        logDeriv (AbelianQuotient.zetaGammaFactor K) s +
          logDeriv (New.entireRayHeckeL K χ) s :=
      logDeriv_fun_mul (f := AbelianQuotient.zetaGammaFactor K)
        (g := New.entireRayHeckeL K χ) s hG0 hL0 hGd hLd
    rw [h2, hGl]
    ring

lemma differentiable_arch_inv_gen (K : Type) [Field K] [NumberField K] :
    Differentiable ℂ (fun z => (AbelianQuotient.zetaGammaFactor K z)⁻¹) := by
  rw [zetaGammaFactor_eq_gen]
  simp only [mul_inv, ← inv_pow]
  have hd : ((Bach.absDiscr K : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Bach.absDiscr_pos K).ne'
  refine (Differentiable.mul ?_ (Complex.differentiable_Gammaℝ_inv.pow _)).mul
    (Complex.differentiable_Gammaℂ_inv.pow _)
  exact ((differentiable_id.div_const (2 : ℂ)).const_cpow (Or.inl hd)).inv
    (fun _ => Complex.cpow_ne_zero_iff.mpr (Or.inl hd))

lemma arch_control_gen (K : Type) [Field K] [NumberField K] :
    ∃ C B : ℝ, 0 < C ∧ 0 ≤ B ∧ ∀ z : ℂ, -1 / 2 ≤ z.re → z.re ≤ 3 / 2 →
      ‖(AbelianQuotient.zetaGammaFactor K z)⁻¹‖ ≤ C * Real.exp (B * |z.im|) := by
  let r₁ := InfinitePlace.nrRealPlaces K
  let r₂ := InfinitePlace.nrComplexPlaces K
  have hd := Bach.absDiscr_pos K
  have hd1 : 1 ≤ Bach.absDiscr K := by
    unfold Bach.absDiscr
    exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero K)
  obtain ⟨GR, hGR, hgR⟩ := Bach.FiniteOrder.gammaR_control
  obtain ⟨GC, hGC, hgC⟩ := gammaC_inverse_strip_exp_bound (-1 / 2) (3 / 2) (by norm_num)
  refine ⟨Bach.absDiscr K * GR ^ r₁ * GC ^ r₂, ((r₁ : ℝ) + (r₂ : ℝ)) * Real.pi,
    by positivity, by positivity, fun z hz hz' => ?_⟩
  rw [zetaGammaFactor_eq_gen]
  simp only [mul_inv, ← inv_pow, norm_mul, norm_pow]
  have hD_le : ‖(((Bach.absDiscr K : ℝ) : ℂ) ^ (z / 2))⁻¹‖ ≤ Bach.absDiscr K := by
    rw [norm_inv, Complex.norm_cpow_eq_rpow_re_of_pos hd, ← Real.rpow_neg hd.le]
    apply Real.rpow_le_self_of_one_le hd1
    simp
    linarith
  have hR_le : ‖(Complex.Gammaℝ z)⁻¹‖ ^ r₁ ≤
      GR ^ r₁ * Real.exp ((r₁ : ℝ) * Real.pi * |z.im|) := by
    rw [mul_assoc (r₁ : ℝ), Real.exp_nat_mul, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hgR z hz hz') r₁
  have hC_le : ‖(Complex.Gammaℂ z)⁻¹‖ ^ r₂ ≤
      GC ^ r₂ * Real.exp ((r₂ : ℝ) * Real.pi * |z.im|) := by
    rw [mul_assoc (r₂ : ℝ), Real.exp_nat_mul, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hgC z ⟨hz, hz'⟩) r₂
  calc ‖(((Bach.absDiscr K : ℝ) : ℂ) ^ (z / 2))⁻¹‖ * ‖(Complex.Gammaℝ z)⁻¹‖ ^ r₁ *
        ‖(Complex.Gammaℂ z)⁻¹‖ ^ r₂
      ≤ Bach.absDiscr K * (GR ^ r₁ * Real.exp ((r₁ : ℝ) * Real.pi * |z.im|)) *
          (GC ^ r₂ * Real.exp ((r₂ : ℝ) * Real.pi * |z.im|)) :=
        mul_le_mul (mul_le_mul hD_le hR_le (by positivity) hd.le) hC_le
          (by positivity) (by positivity)
    _ = Bach.absDiscr K * GR ^ r₁ * GC ^ r₂ *
          (Real.exp ((r₁ : ℝ) * Real.pi * |z.im|) * Real.exp ((r₂ : ℝ) * Real.pi * |z.im|)) := by
        ring
    _ = Bach.absDiscr K * GR ^ r₁ * GC ^ r₂ *
          Real.exp (((r₁ : ℝ) + (r₂ : ℝ)) * Real.pi * |z.im|) := by
        rw [← Real.exp_add]
        congr 2
        ring

lemma gammaC_add_two {z : ℂ} (hz : z ≠ 0) (hz1 : z + 1 ≠ 0) :
    Complex.Gammaℂ (z + 2) = Complex.Gammaℂ z * (z / 2 / Real.pi * ((z + 1) / 2 / Real.pi)) := by
  rw [show z + 2 = (z + 1) + 1 by ring, Complex.Gammaℂ_add_one hz1, Complex.Gammaℂ_add_one hz]
  ring

lemma arch_step_gen (K : Type) [Field K] [NumberField K] {z : ℂ} (hz : z ≠ 0) (hz1 : z + 1 ≠ 0) :
    AbelianQuotient.zetaGammaFactor K (z + 2) =
      AbelianQuotient.zetaGammaFactor K z *
        (((Bach.absDiscr K : ℝ) : ℂ) *
          (z / 2 / Real.pi) ^ InfinitePlace.nrRealPlaces K *
          (z / 2 / Real.pi * ((z + 1) / 2 / Real.pi)) ^ InfinitePlace.nrComplexPlaces K) := by
  have hd : ((Bach.absDiscr K : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Bach.absDiscr_pos K).ne'
  rw [zetaGammaFactor_eq_gen]
  simp only [show (z + 2) / 2 = z / 2 + 1 by ring,
    Complex.cpow_add _ _ hd, Complex.cpow_one, Complex.Gammaℝ_add_two hz, gammaC_add_two hz hz1]
  rw [show Complex.Gammaℝ z * z / 2 / Real.pi = Complex.Gammaℝ z * (z / 2 / Real.pi) by ring]
  rw [mul_pow, mul_pow]
  ring

lemma arch_step_inv_gen (K : Type) [Field K] [NumberField K] {z : ℂ} (hz : z.re = -1 / 2) :
    (AbelianQuotient.zetaGammaFactor K z)⁻¹ =
      (AbelianQuotient.zetaGammaFactor K (z + 2))⁻¹ *
        (((Bach.absDiscr K : ℝ) : ℂ) *
          (z / 2 / Real.pi) ^ InfinitePlace.nrRealPlaces K *
          (z / 2 / Real.pi * ((z + 1) / 2 / Real.pi)) ^ InfinitePlace.nrComplexPlaces K) := by
  have hz0 : z ≠ 0 := fun h => by rw [h] at hz; norm_num at hz
  have hz1 : z + 1 ≠ 0 := fun h => by
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hre
    linarith
  have hu := Bach.zetaGammaFactor_ne_zero K (s := z + 2) (by simp; linarith)
  rw [arch_step_gen K hz0 hz1] at hu ⊢
  rw [mul_inv, mul_assoc, inv_mul_cancel₀ (right_ne_zero_of_mul hu), mul_one]

def bareGen (K : Type) [Field K] [NumberField K] (Λ : ℂ → ℂ) (z : ℂ) : ℂ :=
  Λ z * (AbelianQuotient.zetaGammaFactor K z)⁻¹

lemma bare_exp_gen (K : Type) [Field K] [NumberField K] {Λ : ℂ → ℂ} (hg : Bach.ThetaGrowth Λ) :
    ∃ C B : ℝ, 0 < C ∧ 0 ≤ B ∧
      ∀ z : ℂ, -1 / 2 ≤ z.re → z.re ≤ 3 / 2 →
        ‖bareGen K Λ z‖ ≤ C * (‖z‖ + 1) ^ 2 * Real.exp (B * |z.im|) := by
  obtain ⟨C, hC, hc⟩ := hg
  obtain ⟨D, B, hD, hB, hd⟩ := arch_control_gen K
  refine ⟨C * D, B, mul_pos hC hD, hB, fun z hz hz' => ?_⟩
  rw [bareGen, norm_mul]
  exact (mul_le_mul (hc z hz hz') (hd z hz hz') (norm_nonneg _) (by positivity)).trans_eq
    (by ring)

lemma bare_right_gen (K : Type) [Field K] [NumberField K] {χ : RayClassCharacter K ⊤}
    {Λ : ℂ → ℂ} (hχ : ERH.IsEvenRayChar χ) (hΛ : Bach.IsCompletedL K χ Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, 3 / 2 ≤ z.re → ‖bareGen K Λ z‖ ≤ C * (‖z‖ + 1) ^ 2 := by
  let a (I : Ideal (𝓞 K)) := (I.absNorm : ℝ) ^ (-(3 / 2) : ℝ)
  have ht : Summable a := New.summable_absNorm_rpow (by norm_num)
  have ht0 : 0 ≤ ∑' I, a I := tsum_nonneg fun I => by dsimp only [a]; positivity
  refine ⟨(∑' I, a I) + 1, by positivity, fun z hz => ?_⟩
  have hs : 1 < z.re := by linarith
  have hser : ‖∑' I : Ideal (𝓞 K), χ I * (I.absNorm : ℂ) ^ (-z)‖ ≤ (∑' I, a I) + 1 := by
    refine (tsum_of_norm_bounded ht.hasSum ?_).trans (by linarith)
    intro I
    by_cases hb : I = ⊥
    · rw [hb, Bach.char_bot, zero_mul, norm_zero]
      dsimp only [a]
      positivity
    have hI := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hb)
    rw [norm_mul, Bach.evenChar_norm_eq_one χ hχ hb, one_mul,
      Complex.norm_natCast_cpow_of_pos hI, Complex.neg_re]
    exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hI) (neg_le_neg hz)
  have hp : ‖if χ.IsPrincipal then z * (z - 1) else 1‖ ≤ (‖z‖ + 1) ^ 2 := by
    split
    · rw [norm_mul, sq]
      exact mul_le_mul (by linarith) (by simpa using norm_sub_le z 1)
        (norm_nonneg _) (by positivity)
    · rw [norm_one]
      exact one_le_pow₀ (by simp)
  rw [bareGen, hΛ.eq_series z hs]
  have hγ := Bach.zetaGammaFactor_ne_zero K (zero_lt_one.trans hs)
  rw [mul_right_comm _ _ ((AbelianQuotient.zetaGammaFactor K z)⁻¹), mul_inv_cancel_right₀ hγ,
    norm_mul, mul_comm _ ((‖z‖ + 1) ^ 2)]
  exact mul_le_mul hp hser (norm_nonneg _) (by positivity)

lemma bare_left_gen (K : Type) [Field K] [NumberField K] {χ : RayClassCharacter K ⊤}
    {Λ : ℂ → ℂ} (hΛ : Bach.IsCompletedL K χ Λ) {z : ℂ} (hz : z.re = -1 / 2) :
    ‖bareGen K Λ z‖ ≤ ‖bareGen K Λ (z + 2)‖ * (Bach.absDiscr K * ‖z + 2‖ ^ Module.finrank ℚ K) := by
  obtain ⟨u, hu, hf⟩ := hΛ.functional_equation
  have he : 1 - conj z = z + 2 := by
    apply Complex.ext
    · simp
      linarith
    · simp
  have hs := congrArg norm (hf z)
  rw [he, RCLike.norm_conj, norm_mul, hu, one_mul] at hs
  have hz1 : ‖z / 2 / Real.pi‖ ≤ ‖z + 2‖ := by
    rw [norm_div, norm_div, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      div_le_iff₀ Real.pi_pos, (by norm_num : ‖(2 : ℂ)‖ = 2)]
    have h1 : ‖z‖ ≤ ‖z + 2‖ + 2 := by simpa using norm_sub_le (z + 2) (2 : ℂ)
    nlinarith [Real.pi_gt_three, Bach.FiniteOrder.shift_large hz.ge]
  have hz2 : ‖(z + 1) / 2 / Real.pi‖ ≤ ‖z + 2‖ := by
    rw [norm_div, norm_div, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      div_le_iff₀ Real.pi_pos, (by norm_num : ‖(2 : ℂ)‖ = 2)]
    have h1 : ‖z + 1‖ ≤ ‖z + 2‖ + 1 := by
      have hsub := norm_sub_le (z + 2) (1 : ℂ)
      have heq : (z + 2) - 1 = z + 1 := by ring
      rw [heq, norm_one] at hsub
      exact hsub
    nlinarith [Real.pi_gt_three, Bach.FiniteOrder.shift_large hz.ge]
  have hpow : ‖z / 2 / Real.pi‖ ^ InfinitePlace.nrRealPlaces K *
      (‖z / 2 / Real.pi‖ * ‖(z + 1) / 2 / Real.pi‖) ^ InfinitePlace.nrComplexPlaces K ≤
      ‖z + 2‖ ^ Module.finrank ℚ K := by
    have hmul : ‖z / 2 / Real.pi‖ * ‖(z + 1) / 2 / Real.pi‖ ≤ ‖z + 2‖ ^ 2 := by
      rw [sq]
      exact mul_le_mul hz1 hz2 (norm_nonneg _) (norm_nonneg _)
    calc ‖z / 2 / Real.pi‖ ^ InfinitePlace.nrRealPlaces K *
          (‖z / 2 / Real.pi‖ * ‖(z + 1) / 2 / Real.pi‖) ^ InfinitePlace.nrComplexPlaces K
        ≤ ‖z + 2‖ ^ InfinitePlace.nrRealPlaces K *
            (‖z + 2‖ ^ 2) ^ InfinitePlace.nrComplexPlaces K :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz1 _)
            (pow_le_pow_left₀ (by positivity) hmul _) (by positivity) (by positivity)
      _ = ‖z + 2‖ ^ (InfinitePlace.nrRealPlaces K + 2 * InfinitePlace.nrComplexPlaces K) := by
          rw [← pow_mul, ← pow_add]
      _ = ‖z + 2‖ ^ Module.finrank ℚ K := by
          rw [InfinitePlace.card_add_two_mul_card_eq_rank K]
  rw [bareGen, bareGen, arch_step_inv_gen K hz]
  simp only [norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (Bach.absDiscr_pos K).le]
  rw [hs]
  have hrearr : ‖Λ z‖ *
      (‖(AbelianQuotient.zetaGammaFactor K (z + 2))⁻¹‖ *
        (Bach.absDiscr K * ‖z / 2 / Real.pi‖ ^ InfinitePlace.nrRealPlaces K *
          (‖z / 2 / Real.pi‖ * ‖(z + 1) / 2 / Real.pi‖) ^ InfinitePlace.nrComplexPlaces K)) =
      (‖Λ z‖ * ‖(AbelianQuotient.zetaGammaFactor K (z + 2))⁻¹‖) *
        (Bach.absDiscr K * (‖z / 2 / Real.pi‖ ^ InfinitePlace.nrRealPlaces K *
          (‖z / 2 / Real.pi‖ * ‖(z + 1) / 2 / Real.pi‖) ^ InfinitePlace.nrComplexPlaces K)) := by
    ring
  rw [hrearr]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact mul_le_mul_of_nonneg_left hpow (Bach.absDiscr_pos K).le

lemma bare_bounds_gen (K : Type) [Field K] [NumberField K] {χ : RayClassCharacter K ⊤}
    {Λ : ℂ → ℂ} (hχ : ERH.IsEvenRayChar χ) (hΛ : Bach.IsCompletedL K χ Λ)
    (hg : Bach.ThetaGrowth Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, -1 / 2 ≤ z.re →
      ‖bareGen K Λ z‖ ≤ C * ‖z + 2‖ ^ (Module.finrank ℚ K + 2) := by
  obtain ⟨C, hC, hc⟩ := bare_right_gen K hχ hΛ
  have hd := Bach.absDiscr_pos K
  let n := Module.finrank ℚ K
  let M := max (C * 4 * Bach.absDiscr K) (C * 16)
  have hright (z : ℂ) (hz : 3 / 2 ≤ z.re) : ‖bareGen K Λ z‖ ≤ M * ‖z + 2‖ ^ (n + 2) := by
    refine (hc z hz).trans ?_
    refine (mul_le_mul_of_nonneg_left
      (Bach.FiniteOrder.shift_square (by linarith : -1 / 2 ≤ z.re) n) hC.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  refine ⟨M, lt_of_lt_of_le (by positivity : 0 < C * 16) (le_max_right _ _), fun z hz => ?_⟩
  rcases le_total (3 / 2) z.re with h | h
  · exact hright z h
  have hdiff : Differentiable ℂ (bareGen K Λ) :=
    hΛ.differentiable.mul (differentiable_arch_inv_gen K)
  refine Bach.FiniteOrder.strip_power_bound _ hdiff n (bare_exp_gen K hg) ?_
    (fun w hw => hright w hw.ge) hz h
  intro w hw
  have hh : 3 / 2 ≤ (w + 2).re := by simp; linarith
  have hs : (‖w + 2‖ + 1) ^ 2 ≤ 4 * ‖w + 2‖ ^ 2 := by
    nlinarith [Bach.FiniteOrder.shift_large hw.ge]
  calc ‖bareGen K Λ w‖
      ≤ ‖bareGen K Λ (w + 2)‖ * (Bach.absDiscr K * ‖w + 2‖ ^ n) := bare_left_gen K hΛ hw
    _ ≤ C * (4 * ‖w + 2‖ ^ 2) * (Bach.absDiscr K * ‖w + 2‖ ^ n) :=
      mul_le_mul_of_nonneg_right ((hc _ hh).trans (mul_le_mul_of_nonneg_left hs hC.le))
        (by positivity)
    _ = (C * 4 * Bach.absDiscr K) * ‖w + 2‖ ^ (n + 2) := by rw [pow_add]; ring
    _ ≤ M * ‖w + 2‖ ^ (n + 2) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

lemma bare_eq_gen (K : Type) [Field K] [NumberField K] {χ : RayClassCharacter K ⊤}
    {Λ L : ℂ → ℂ} (hΛ : Bach.IsCompletedL K χ Λ) (hL : New.IsEntireRayHeckeL K χ L) :
    bareGen K Λ = fun z => (if χ.IsPrincipal then z else 1) * L z := by
  have hdiff : Differentiable ℂ (bareGen K Λ) :=
    hΛ.differentiable.mul (differentiable_arch_inv_gen K)
  have he : Differentiable ℂ (fun z => (if χ.IsPrincipal then z else 1) * L z) := by
    apply Differentiable.mul _ hL.1
    split_ifs
    · exact differentiable_id
    · exact differentiable_const _
  apply AnalyticOnNhd.eq_of_eventuallyEq (𝕜 := ℂ) (z₀ := (2 : ℂ))
    (Complex.analyticOnNhd_univ_iff_differentiable.mpr hdiff)
    (Complex.analyticOnNhd_univ_iff_differentiable.mpr he)
  have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have h2 : (2 : ℂ) ∈ {z : ℂ | 1 < z.re} := by simp
  filter_upwards [hopen.mem_nhds h2] with z hz
  have hγ := Bach.zetaGammaFactor_ne_zero K (zero_lt_one.trans hz)
  rw [bareGen, hΛ.eq_series z hz, hL.2 z hz,
    mul_right_comm _ _ ((AbelianQuotient.zetaGammaFactor K z)⁻¹), mul_inv_cancel_right₀ hγ]
  split_ifs <;> ring

theorem ray_vertical_bound_gen (K : Type) [Field K] [NumberField K] {χ : RayClassCharacter K ⊤}
    {L : ℂ → ℂ} (hχ : ERH.IsEvenRayChar χ) (hL : New.IsEntireRayHeckeL K χ L) :
    ∃ A : ℕ, ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 4 → ‖L z‖ ≤ (4 + |z.im|) ^ A := by
  obtain ⟨Λ, hΛ, hg⟩ := Bach.thetaPackageGrowthA K χ hχ
  obtain ⟨C, hC, hc⟩ := bare_bounds_gen K hχ hΛ hg
  obtain ⟨D, hD⟩ :=
    (isCompact_closedBall (0 : ℂ) 1).bddAbove_image hL.1.continuous.norm.continuousOn
  let n := Module.finrank ℚ K + 2
  obtain ⟨b, hb⟩ := pow_unbounded_of_one_lt (max D (C * 2 ^ n)) (by norm_num : (1 : ℝ) < 4)
  refine ⟨b + n, fun z hz hz' => ?_⟩
  have h1 : (1 : ℝ) ≤ 4 + |z.im| := by linarith [abs_nonneg z.im]
  have h2 : max D (C * 2 ^ n) ≤ (4 + |z.im|) ^ b :=
    hb.le.trans (pow_le_pow_left₀ (by norm_num) (le_add_of_nonneg_right (abs_nonneg _)) _)
  rw [pow_add]
  rcases le_total ‖z‖ 1 with h | h
  · have hm : z ∈ Metric.closedBall (0 : ℂ) 1 := by simpa [Metric.mem_closedBall] using h
    have hd : ‖L z‖ ≤ D := hD ⟨z, hm, rfl⟩
    exact (hd.trans ((le_max_left _ _).trans h2)).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h1))
  · have hle : ‖L z‖ ≤ ‖bareGen K Λ z‖ := by
      rw [bare_eq_gen K hΛ hL]
      split_ifs
      · rw [norm_mul]
        exact le_mul_of_one_le_left (norm_nonneg _) h
      · simp
    have hnorm : ‖z + 2‖ ≤ 2 * (4 + |z.im|) := by
      refine (norm_add_le z 2).trans ?_
      have ht := Complex.norm_le_abs_re_add_abs_im z
      rw [abs_of_nonneg hz] at ht
      norm_num
      linarith [abs_nonneg z.im]
    refine (hle.trans (hc z (by linarith))).trans ?_
    calc C * ‖z + 2‖ ^ n
        ≤ C * (2 * (4 + |z.im|)) ^ n :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm n) hC.le
      _ = C * 2 ^ n * (4 + |z.im|) ^ n := by rw [mul_pow, mul_assoc]
      _ ≤ (4 + |z.im|) ^ b * (4 + |z.im|) ^ n :=
          mul_le_mul_of_nonneg_right ((le_max_right _ _).trans h2) (by positivity)

lemma Gammaℂ_ratio_le {δ Cg : ℝ}
    (hCg : ∀ s : ℂ, 1 / 2 ≤ s.re → ‖Complex.Gammaℝ (s - δ) / Complex.Gammaℝ (s + δ)‖ ≤ Cg)
    (s : ℂ) (hs : 1 / 2 ≤ s.re) :
    ‖Complex.Gammaℂ (s - δ) / Complex.Gammaℂ (s + δ)‖ ≤ Cg ^ 2 := by
  have h1 : ‖Complex.Gammaℝ (s - δ) / Complex.Gammaℝ (s + δ)‖ ≤ Cg := hCg s hs
  have h2 : ‖Complex.Gammaℝ ((s + 1) - δ) / Complex.Gammaℝ ((s + 1) + δ)‖ ≤ Cg :=
    hCg (s + 1) (by simp; linarith)
  have hCg0 : 0 ≤ Cg := (norm_nonneg _).trans h1
  rw [← Complex.Gammaℝ_mul_Gammaℝ_add_one, ← Complex.Gammaℝ_mul_Gammaℝ_add_one,
    show s - (δ : ℂ) + 1 = (s + 1) - δ by ring,
    show s + (δ : ℂ) + 1 = (s + 1) + δ by ring,
    mul_div_mul_comm, norm_mul, sq]
  exact mul_le_mul h1 h2 (norm_nonneg _) hCg0

lemma zetaGammaFactor_ratio_le_gen (K : Type) [Field K] [NumberField K] {δ Cg : ℝ}
    (hCg : ∀ s : ℂ, 1 / 2 ≤ s.re →
      ‖Complex.Gammaℝ (s - δ) / Complex.Gammaℝ (s + δ)‖ ≤ Cg)
    (s : ℂ) (hs : 1 / 2 ≤ s.re) :
    ‖AbelianQuotient.zetaGammaFactor K (s - δ) / AbelianQuotient.zetaGammaFactor K (s + δ)‖ ≤
      Bach.CCB.dR K ^ (-δ) * Cg ^ Module.finrank ℚ K := by
  have hd : (((|NumberField.discr K| : ℤ)) : ℂ) = ((Bach.CCB.dR K : ℝ) : ℂ) := by
    unfold Bach.CCB.dR; rw [Complex.ofReal_intCast]
  have hfac (z : ℂ) : AbelianQuotient.zetaGammaFactor K z =
      ((Bach.CCB.dR K : ℝ) : ℂ) ^ (z / 2) *
        Complex.Gammaℝ z ^ InfinitePlace.nrRealPlaces K *
        Complex.Gammaℂ z ^ InfinitePlace.nrComplexPlaces K := by
    unfold AbelianQuotient.zetaGammaFactor; rw [hd]
  rw [hfac, hfac, mul_div_mul_comm, mul_div_mul_comm, ← div_pow, ← div_pow,
    norm_mul, norm_mul, norm_pow, norm_pow]
  have h1 : ‖((Bach.CCB.dR K : ℝ) : ℂ) ^ ((s - δ) / 2) /
      ((Bach.CCB.dR K : ℝ) : ℂ) ^ ((s + δ) / 2)‖ = Bach.CCB.dR K ^ (-δ) := by
    rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos (Bach.CCB.dR_pos K),
      Complex.norm_cpow_eq_rpow_re_of_pos (Bach.CCB.dR_pos K),
      ← Real.rpow_sub (Bach.CCB.dR_pos K)]
    congr 1
    simp
    ring
  have hCg0 : 0 ≤ Cg := (norm_nonneg _).trans (hCg s hs)
  have hd0 : 0 ≤ Bach.CCB.dR K ^ (-δ) := Real.rpow_nonneg (Bach.CCB.dR_pos K).le _
  rw [h1]
  calc Bach.CCB.dR K ^ (-δ) *
        ‖Complex.Gammaℝ (s - δ) / Complex.Gammaℝ (s + δ)‖ ^ InfinitePlace.nrRealPlaces K *
        ‖Complex.Gammaℂ (s - δ) / Complex.Gammaℂ (s + δ)‖ ^ InfinitePlace.nrComplexPlaces K
      ≤ Bach.CCB.dR K ^ (-δ) * Cg ^ InfinitePlace.nrRealPlaces K *
          (Cg ^ 2) ^ InfinitePlace.nrComplexPlaces K :=
        mul_le_mul
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hCg s hs) _) hd0)
          (pow_le_pow_left₀ (norm_nonneg _) (Gammaℂ_ratio_le hCg s hs) _)
          (pow_nonneg (norm_nonneg _) _) (mul_nonneg hd0 (pow_nonneg hCg0 _))
    _ = Bach.CCB.dR K ^ (-δ) *
          Cg ^ (InfinitePlace.nrRealPlaces K + 2 * InfinitePlace.nrComplexPlaces K) := by
        rw [← pow_mul, mul_assoc, ← pow_add]
    _ = Bach.CCB.dR K ^ (-δ) * Cg ^ Module.finrank ℚ K := by
        rw [InfinitePlace.card_add_two_mul_card_eq_rank K]

lemma zetaGammaFactor_add_two_gen (K : Type) [Field K] [NumberField K] {σ : ℝ} (hσ : 2 ≤ σ) :
    ‖AbelianQuotient.zetaGammaFactor K ((σ : ℂ) + 2)‖ ≤
      Bach.CCB.dR K * σ ^ Module.finrank ℚ K * ‖AbelianQuotient.zetaGammaFactor K σ‖ := by
  have hσpos : 0 < σ := by linarith
  have hσ0 : (σ : ℂ) ≠ 0 := by exact_mod_cast hσpos.ne'
  have hσ1 : (σ : ℂ) + 1 ≠ 0 := by
    have : (σ : ℂ) + 1 = ((σ + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [this]
    exact Complex.ofReal_ne_zero.mpr (by linarith)
  have hd0 : ((Bach.CCB.dR K : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Bach.CCB.dR_pos K).ne'
  have hd : (((|NumberField.discr K| : ℤ)) : ℂ) = ((Bach.CCB.dR K : ℝ) : ℂ) := by
    unfold Bach.CCB.dR; rw [Complex.ofReal_intCast]
  have hfac (z : ℂ) : AbelianQuotient.zetaGammaFactor K z =
      ((Bach.CCB.dR K : ℝ) : ℂ) ^ (z / 2) *
        Complex.Gammaℝ z ^ InfinitePlace.nrRealPlaces K *
        Complex.Gammaℂ z ^ InfinitePlace.nrComplexPlaces K := by
    unfold AbelianQuotient.zetaGammaFactor; rw [hd]
  have hR : ‖Complex.Gammaℝ σ * σ / 2 / (Real.pi : ℂ)‖ ≤ σ * ‖Complex.Gammaℝ σ‖ := by
    have h2 : ‖(2 : ℂ)‖ = 2 := by simp
    rw [norm_div, norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, abs_of_pos hσpos, h2, div_div,
      div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_gt_three, mul_nonneg hσpos.le (norm_nonneg (Complex.Gammaℝ σ))]
  have hC : ‖Complex.Gammaℂ σ * ((σ : ℂ) / 2 / Real.pi * (((σ : ℂ) + 1) / 2 / Real.pi))‖ ≤
      σ ^ 2 * ‖Complex.Gammaℂ σ‖ := by
    have h1 : ‖(σ : ℂ) / 2 / (Real.pi : ℂ)‖ ≤ σ := by
      have h2 : ‖(2 : ℂ)‖ = 2 := by simp
      rw [norm_div, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos, abs_of_pos hσpos, h2, div_div,
        div_le_iff₀ (by positivity)]
      nlinarith [Real.pi_gt_three]
    have h2' : ‖((σ : ℂ) + 1) / 2 / (Real.pi : ℂ)‖ ≤ σ := by
      have h2 : ‖(2 : ℂ)‖ = 2 := by simp
      have hcast : (σ : ℂ) + 1 = ((σ + 1 : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, norm_div, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos, abs_of_pos (by linarith), h2, div_div,
        div_le_iff₀ (by positivity)]
      nlinarith [Real.pi_gt_three]
    rw [norm_mul, norm_mul, mul_comm ‖Complex.Gammaℂ σ‖, sq]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul h1 h2' (norm_nonneg _) hσpos.le) (norm_nonneg _)
  have e : AbelianQuotient.zetaGammaFactor K ((σ : ℂ) + 2) =
      ((Bach.CCB.dR K : ℝ) : ℂ) ^ ((σ : ℂ) / 2) * ((Bach.CCB.dR K : ℝ) : ℂ) *
        (Complex.Gammaℝ σ * σ / 2 / (Real.pi : ℂ)) ^ InfinitePlace.nrRealPlaces K *
        (Complex.Gammaℂ σ * ((σ : ℂ) / 2 / Real.pi * (((σ : ℂ) + 1) / 2 / Real.pi))) ^
          InfinitePlace.nrComplexPlaces K := by
    rw [hfac, Complex.Gammaℝ_add_two hσ0, gammaC_add_two hσ0 hσ1,
      show ((σ : ℂ) + 2) / 2 = (σ : ℂ) / 2 + 1 by ring, Complex.cpow_add _ _ hd0,
      Complex.cpow_one]
  calc ‖AbelianQuotient.zetaGammaFactor K ((σ : ℂ) + 2)‖
      = ‖((Bach.CCB.dR K : ℝ) : ℂ) ^ ((σ : ℂ) / 2)‖ * Bach.CCB.dR K *
          ‖Complex.Gammaℝ σ * σ / 2 / (Real.pi : ℂ)‖ ^ InfinitePlace.nrRealPlaces K *
          ‖Complex.Gammaℂ σ * ((σ : ℂ) / 2 / Real.pi * (((σ : ℂ) + 1) / 2 / Real.pi))‖ ^
            InfinitePlace.nrComplexPlaces K := by
        rw [e, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (Bach.CCB.dR_pos K)]
    _ ≤ ‖((Bach.CCB.dR K : ℝ) : ℂ) ^ ((σ : ℂ) / 2)‖ * Bach.CCB.dR K *
          (σ * ‖Complex.Gammaℝ σ‖) ^ InfinitePlace.nrRealPlaces K *
          (σ ^ 2 * ‖Complex.Gammaℂ σ‖) ^ InfinitePlace.nrComplexPlaces K :=
        mul_le_mul
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hR _)
            (mul_nonneg (norm_nonneg _) (Bach.CCB.dR_pos K).le))
          (pow_le_pow_left₀ (norm_nonneg _) hC _)
          (pow_nonneg (norm_nonneg _) _)
          (mul_nonneg (mul_nonneg (norm_nonneg _) (Bach.CCB.dR_pos K).le)
            (pow_nonneg (mul_nonneg hσpos.le (norm_nonneg _)) _))
    _ = Bach.CCB.dR K * σ ^ (InfinitePlace.nrRealPlaces K + 2 * InfinitePlace.nrComplexPlaces K) *
          ‖AbelianQuotient.zetaGammaFactor K σ‖ := by
        rw [hfac, norm_mul, norm_mul, norm_pow, norm_pow, mul_pow, mul_pow, pow_add, pow_mul]
        ring
    _ = Bach.CCB.dR K * σ ^ Module.finrank ℚ K * ‖AbelianQuotient.zetaGammaFactor K σ‖ := by
        rw [InfinitePlace.card_add_two_mul_card_eq_rank K]

lemma lData_gen (K : Type) [Field K] [NumberField K] {χ : RayClassCharacter K ⊤}
    (hχ : ERH.IsEvenRayChar χ) (hN : ∀ I : Ideal (𝓞 K), ‖χ I‖ ≤ 1) {L : ℂ → ℂ}
    (hL : New.IsEntireRayHeckeL K χ L) (hnz : ∀ s : ℂ, 1 / 2 < s.re → L s ≠ 0) :
    Bach.CCB.LData L := by
  obtain ⟨A₀, hstrip⟩ := ray_vertical_bound_gen K hχ hL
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

theorem completedLCriticalLineClass_gen (K : Type) [Field K] [NumberField K]
    (hZ : CompletedLZerosGen K) (hG : Bach.GammaRatioBound)
    (hN : ∀ χ : RayClassCharacter K ⊤, ERH.IsEvenRayChar χ → ∀ I : Ideal (𝓞 K), ‖χ I‖ ≤ 1) :
    CompletedLCriticalLineClassGen K := by
  intro χ hχ Λ hΛ
  obtain ⟨hL, hEq, hne⟩ := hZ χ hχ Λ hΛ
  have hnz : ∀ s : ℂ, 1 / 2 < s.re → New.entireRayHeckeL K χ s ≠ 0 := by
    intro s hs h0
    refine hne s (by linarith) ?_
    rw [hEq s (by linarith), h0, mul_zero]
  have hD : Bach.CCB.LData (New.entireRayHeckeL K χ) := lData_gen K hχ (hN χ hχ) hL hnz
  have hd0 : 0 < Bach.CCB.dR K := Bach.CCB.dR_pos K
  refine ⟨hΛ.differentiable, hΛ.functional_equation, hne, ?_, ?_, ?_⟩
  · intro δ hδ hδ'
    obtain ⟨Cg, hCg⟩ := hG δ hδ hδ'
    have hCg0 : 0 ≤ Cg := (norm_nonneg _).trans (hCg 1 (by norm_num))
    obtain ⟨B, hB⟩ := hD.ratio_growth hδ hδ'
    refine ⟨3 / 2, by norm_num, B, ?_⟩
    rw [Asymptotics.isBigO_iff]
    refine ⟨Bach.CCB.dR K ^ (-δ) * Cg ^ Module.finrank ℚ K * ‖New.entireRayHeckeL K χ 2‖⁻¹, ?_⟩
    rw [Filter.eventually_inf_principal]
    filter_upwards [eventually_cobounded_le_norm (2 : ℝ)] with s hs2 hs
    have hs' : 1 / 2 < s.re := hs
    rw [Real.norm_eq_abs, Real.abs_exp]
    have key := Bach.CCB.norm_ratio_le K _ hEq (z := s - δ) (w := s + δ)
      (by simp; linarith) (by simp; linarith) (Bach.CCB.P_ratio_le _ hδ (by linarith))
      (zetaGammaFactor_ratio_le_gen K hCg s hs'.le) (hB s hs' hs2) zero_le_one
      (mul_nonneg (Real.rpow_nonneg hd0.le _) (pow_nonneg hCg0 _))
    refine key.trans (le_of_eq ?_)
    ring
  · intro δ hδ hδ'
    obtain ⟨Cg, hCg⟩ := hG δ hδ hδ'
    have hCg0 : 0 ≤ Cg := (norm_nonneg _).trans (hCg 1 (by norm_num))
    obtain ⟨C₁, hC₁⟩ := hD.real_shift
    refine Filter.isBoundedUnder_of_eventually_le
      (a := 1 * (Bach.CCB.dR K ^ (-δ) * Cg ^ Module.finrank ℚ K) * Real.exp (C₁ * (2 * δ))) ?_
    filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with x hx
    refine Bach.CCB.norm_ratio_le K _ hEq (z := (x : ℂ) - δ) (w := (x : ℂ) + δ)
      (by simp; linarith) (by simp; linarith) (Bach.CCB.P_ratio_le _ hδ (by simp; linarith))
      (zetaGammaFactor_ratio_le_gen K hCg x (by simp; linarith)) ?_ zero_le_one
      (mul_nonneg (Real.rpow_nonneg hd0.le _) (pow_nonneg hCg0 _))
    obtain ⟨hne', hle⟩ := hC₁ ((x : ℂ) + δ) ((x : ℂ) - δ) (by simp; linarith)
      (by simp; linarith) (by simp) (by simp)
    rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hne')]
    have hn : ‖((x : ℂ) - δ) - ((x : ℂ) + δ)‖ = 2 * δ := by
      have h1 : ((x : ℂ) - δ) - ((x : ℂ) + δ) = ((-(2 * δ) : ℝ) : ℂ) := by push_cast; ring
      rw [h1, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith)]
    rw [hn] at hle
    linarith
  · obtain ⟨C₁, hC₁⟩ := hD.real_shift
    refine ⟨2 * Bach.CCB.dR K * Real.exp (C₁ * 2), Module.finrank ℚ K, fun σ hσ => ?_⟩
    have hσ0 : (0 : ℝ) < ((σ : ℂ)).re := by simp; linarith
    have hσ2 : (0 : ℝ) < ((σ : ℂ) + 2).re := by simp; linarith
    have h1 := Bach.CCB.P_add_two χ.IsPrincipal hσ
    have h2 := zetaGammaFactor_add_two_gen K hσ
    obtain ⟨-, h3⟩ := hC₁ (σ : ℂ) ((σ : ℂ) + 2) (by simp; linarith) (by simp; linarith)
      (by simp) (by simp)
    have hn : ‖((σ : ℂ) + 2) - σ‖ = 2 := by simp
    rw [hn] at h3
    rw [hEq _ hσ0, hEq _ hσ2, norm_mul, norm_mul, norm_mul, norm_mul]
    calc ‖(if χ.IsPrincipal then (σ : ℂ) + 2 else 1)‖ *
          ‖AbelianQuotient.zetaGammaFactor K ((σ : ℂ) + 2)‖ *
          ‖New.entireRayHeckeL K χ ((σ : ℂ) + 2)‖
        ≤ (2 * ‖(if χ.IsPrincipal then (σ : ℂ) else 1)‖) *
          (Bach.CCB.dR K * σ ^ Module.finrank ℚ K * ‖AbelianQuotient.zetaGammaFactor K σ‖) *
          (‖New.entireRayHeckeL K χ σ‖ * Real.exp (C₁ * 2)) := by
          gcongr
      _ = _ := by ring

lemma logDeriv_two_mul_twoPi_cpow (s : ℂ) :
    logDeriv (fun z : ℂ => 2 * (2 * (Real.pi : ℂ)) ^ (-z)) s =
      -Complex.log (2 * (Real.pi : ℂ)) := by
  have h2π : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have h1 : HasDerivAt (fun z : ℂ => 2 * (2 * (Real.pi : ℂ)) ^ (-z))
      (2 * ((2 * (Real.pi : ℂ)) ^ (-s) * Complex.log (2 * (Real.pi : ℂ)) * (-1))) s :=
    ((hasDerivAt_neg s).const_cpow (c := 2 * (Real.pi : ℂ)) (Or.inl h2π)).const_mul 2
  have hpow : (2 * (Real.pi : ℂ)) ^ (-s) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl h2π)
  have hne : 2 * (2 * (Real.pi : ℂ)) ^ (-s) ≠ 0 := mul_ne_zero two_ne_zero hpow
  rw [logDeriv_apply, h1.deriv]
  rw [show 2 * ((2 * (Real.pi : ℂ)) ^ (-s) * Complex.log (2 * (Real.pi : ℂ)) * (-1)) =
      (2 * (2 * (Real.pi : ℂ)) ^ (-s)) * (-Complex.log (2 * (Real.pi : ℂ))) by ring,
    mul_div_cancel_left₀ _ hne]

lemma logDeriv_Gammaℂ_eq {s : ℂ} (h : ∀ m : ℕ, s ≠ -(m : ℂ)) :
    logDeriv Complex.Gammaℂ s = -Complex.log (2 * (Real.pi : ℂ)) + Complex.digamma s := by
  have h2π : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hpow : (2 * (Real.pi : ℂ)) ^ (-s) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl h2π)
  have hf0 : 2 * (2 * (Real.pi : ℂ)) ^ (-s) ≠ 0 := mul_ne_zero two_ne_zero hpow
  have hfd : DifferentiableAt ℂ (fun z : ℂ => 2 * (2 * (Real.pi : ℂ)) ^ (-z)) s :=
    (((hasDerivAt_neg s).const_cpow (c := 2 * (Real.pi : ℂ))
      (Or.inl h2π)).const_mul 2).differentiableAt
  have hG0 : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero h
  have hGd : DifferentiableAt ℂ Complex.Gamma s := Complex.differentiableAt_Gamma s h
  have hfun : Complex.Gammaℂ = fun z : ℂ => (2 * (2 * (Real.pi : ℂ)) ^ (-z)) * Complex.Gamma z :=
    funext Complex.Gammaℂ_def
  rw [hfun, logDeriv_fun_mul s hf0 hG0 hfd hGd, logDeriv_two_mul_twoPi_cpow, Complex.digamma_def]

theorem digammaBoundℂ :
    (logDeriv Complex.Gammaℂ (3 / 2 : ℂ)).re ≤
      -(Real.log Real.pi + Real.eulerMascheroniConstant) := by
  have hhalf : ∀ m : ℕ, (1 / 2 : ℂ) ≠ -(m : ℂ) := by
    have e : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [e]
    exact Bach.ofReal_ne_neg_natCast (by norm_num)
  have h32 : ∀ m : ℕ, (3 / 2 : ℂ) ≠ -(m : ℂ) := by
    have e : (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [e]
    exact Bach.ofReal_ne_neg_natCast (by norm_num)
  have hdig : Complex.digamma (3 / 2 : ℂ) =
      -2 * Complex.log 2 - Real.eulerMascheroniConstant + 2 := by
    rw [show (3 / 2 : ℂ) = (1 / 2 : ℂ) + 1 by norm_num,
      Complex.digamma_apply_add_one (1 / 2 : ℂ) hhalf, Complex.digamma_one_half,
      show (1 / 2 : ℂ)⁻¹ = 2 by norm_num]
  have hlog2π : Complex.log (2 * (Real.pi : ℂ)) =
      ((Real.log 2 + Real.log Real.pi : ℝ) : ℂ) := by
    rw [show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_log (by positivity), Real.log_mul two_ne_zero Real.pi_ne_zero]
  have hlog2C : Complex.log (2 : ℂ) = ((Real.log 2 : ℝ) : ℂ) := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_log zero_le_two]
  rw [logDeriv_Gammaℂ_eq h32, hdig, hlog2π, hlog2C]
  have hcast : -((Real.log 2 + Real.log Real.pi : ℝ) : ℂ) +
      (-2 * ((Real.log 2 : ℝ) : ℂ) - (Real.eulerMascheroniConstant : ℂ) + 2) =
      ((-(Real.log Real.pi + Real.eulerMascheroniConstant) + (2 - 3 * Real.log 2) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hcast, Complex.ofReal_re]
  have hlog2 : (2 : ℝ) < 3 * Real.log 2 := by
    have h1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h2 : Real.exp 2 < 8 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      calc Real.exp 1 ^ 2 ≤ 2.72 ^ 2 := pow_le_pow_left₀ (Real.exp_pos 1).le h1.le 2
        _ < 8 := by norm_num
    have h3 : Real.exp (3 * Real.log 2) = 8 := by
      rw [show (3 : ℝ) * Real.log 2 = ((3 : ℕ) : ℝ) * Real.log 2 by norm_num,
        Real.exp_nat_mul, Real.exp_log two_pos]
      norm_num
    rw [← Real.exp_lt_exp, h3]
    exact h2
  linarith

lemma archTermGen_re (K : Type) [Field K] [NumberField K] (s : ℂ) :
    (archTermGen K s).re =
      Real.log (Bach.absDiscr K) / 2 +
        (InfinitePlace.nrRealPlaces K : ℝ) * (logDeriv Complex.Gammaℝ s).re +
        (InfinitePlace.nrComplexPlaces K : ℝ) * (logDeriv Complex.Gammaℂ s).re := by
  have h : ((Real.log (Bach.absDiscr K) : ℂ) / 2) =
      ((Real.log (Bach.absDiscr K) / 2 : ℝ) : ℂ) := by simp
  rw [archTermGen, Complex.add_re, Complex.add_re, Bach.natCast_mul_re, Bach.natCast_mul_re, h,
    Complex.ofReal_re]

lemma archTermGen_three_halves_le (K : Type) [Field K] [NumberField K] :
    (InfinitePlace.nrRealPlaces K : ℝ) * (logDeriv Complex.Gammaℝ (3 / 2 : ℂ)).re +
      (InfinitePlace.nrComplexPlaces K : ℝ) * (logDeriv Complex.Gammaℂ (3 / 2 : ℂ)).re ≤
      (Module.finrank ℚ K : ℝ) * (-(Real.log Real.pi + Real.eulerMascheroniConstant) / 2) := by
  have hR : (logDeriv Complex.Gammaℝ (3 / 2 : ℂ)).re ≤
      -(Real.log Real.pi + Real.eulerMascheroniConstant) / 2 := Bach.digammaBound
  have hC : (logDeriv Complex.Gammaℂ (3 / 2 : ℂ)).re ≤
      2 * (-(Real.log Real.pi + Real.eulerMascheroniConstant) / 2) := by
    have := digammaBoundℂ
    linarith
  have hr1 : (0 : ℝ) ≤ InfinitePlace.nrRealPlaces K := Nat.cast_nonneg _
  have hr2 : (0 : ℝ) ≤ InfinitePlace.nrComplexPlaces K := Nat.cast_nonneg _
  have hdeg : ((InfinitePlace.nrRealPlaces K : ℝ) + 2 * (InfinitePlace.nrComplexPlaces K : ℝ)) =
      (Module.finrank ℚ K : ℝ) := by
    exact_mod_cast InfinitePlace.card_add_two_mul_card_eq_rank K
  have h1 := mul_le_mul_of_nonneg_left hR hr1
  have h2 := mul_le_mul_of_nonneg_left hC hr2
  rw [← hdeg]
  linarith

theorem bachInequality_gen (K : Type) [Field K] [NumberField K]
    (h1 : Bach.ThetaPackage K) (h3 : CompletedLCriticalLineClassGen K)
    (h4 : Bach.PositivityThm) (h5 : Bach.PartialFractionsThm) (h6 : Bach.VonMangoldtFacts K)
    (h7 : LogDerivCompletedLGen K) (h9 : Bach.ExplicitFormula)
    (hN : ∀ χ : RayClassCharacter K ⊤, ERH.IsEvenRayChar χ → ∀ I : Ideal (𝓞 K), ‖χ I‖ ≤ 1) :
    BachInequalityGen K := by
  intro χ hχ hnp x hx htriv
  obtain ⟨-, hvmle, hvmeq⟩ := h6
  have hχ₀ := Bach.trivChar_isEvenRayChar K
  have hp₀ := Bach.trivChar_isPrincipal K
  obtain ⟨Λ₁, hΛ₁⟩ := h1 (Bach.trivChar K) hχ₀
  obtain ⟨Λ₂, hΛ₂⟩ := h1 χ hχ
  have hC1 := h3 (Bach.trivChar K) hχ₀ Λ₁ hΛ₁
  have hC2 := h3 χ hχ Λ₂ hΛ₂
  have hPF1 := h5 Λ₁ hC1 (h4 Λ₁ hC1)
  have hPF2 := h5 Λ₂ hC2 (h4 Λ₂ hC2)
  have hL1 : ∀ s : ℂ, 1 < s.re → LSeriesHasSum (New.vonMangoldtRay K (Bach.trivChar K)) s
      (1 / s + 1 / (s - 1) + archTermGen K s - logDeriv Λ₁ s) := by
    intro s hs
    have h := h7 (Bach.trivChar K) hχ₀ Λ₁ hΛ₁ s hs
    rw [ite_eq_left hp₀] at h
    exact h
  have hL2 : ∀ s : ℂ, 1 < s.re → LSeriesHasSum (New.vonMangoldtRay K χ) s
      (archTermGen K s - logDeriv Λ₂ s) := by
    intro s hs
    have h := h7 χ hχ Λ₂ hΛ₂ s hs
    rw [ite_eq_right hnp, zero_add] at h
    exact h
  have hLc : ∀ s : ℂ, 1 < s.re →
      LSeriesHasSum (New.vonMangoldtRay K (Bach.trivChar K) - New.vonMangoldtRay K χ) s
        (1 / s + 1 / (s - 1) - logDeriv Λ₁ s + logDeriv Λ₂ s) := by
    intro s hs
    have h := (hL1 s hs).sub (hL2 s hs)
    have e : 1 / s + 1 / (s - 1) + archTermGen K s - logDeriv Λ₁ s -
        (archTermGen K s - logDeriv Λ₂ s) =
        1 / s + 1 / (s - 1) - logDeriv Λ₁ s + logDeriv Λ₂ s := by
      ring
    rw [e] at h
    exact h
  have hx0 : 0 < x := by linarith
  have hu : 0 ≤ Real.log x := Real.log_nonneg hx
  have hczero : ∀ n ∈ Finset.Icc 1 ⌊Real.exp (Real.log x)⌋₊,
      (New.vonMangoldtRay K (Bach.trivChar K) - New.vonMangoldtRay K χ) n = 0 := by
    intro n hn
    rw [Real.exp_log hx0] at hn
    have hnx : (n : ℝ) ≤ x := (Nat.le_floor_iff hx0.le).1 (Finset.mem_Icc.1 hn).2
    rw [Pi.sub_apply, hvmeq χ x htriv n hnx, sub_self]
  have key := Bach.abstract_bach h9 (1 / 2) rfl
    (New.vonMangoldtRay K (Bach.trivChar K) - New.vonMangoldtRay K χ) Λ₁ Λ₂ hPF1 hPF2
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
      (New.vonMangoldtRay K (Bach.trivChar K) + New.vonMangoldtRay K χ) (3 / 2) n).re := by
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
  simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, archTermGen_re] at hV
  have hpi : 0 ≤ Real.log Real.pi := Real.log_nonneg (by linarith [Real.pi_gt_three])
  have hγ : 0 ≤ Real.eulerMascheroniConstant := by
    linarith [Real.one_half_lt_eulerMascheroniConstant]
  have hn0 : (0 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := Nat.cast_nonneg _
  have hncst : 0 ≤ (Module.finrank ℚ K : ℝ) *
      (Real.log Real.pi + Real.eulerMascheroniConstant) := mul_nonneg hn0 (by linarith)
  have hng := archTermGen_three_halves_le K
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
    (c := Real.log (Bach.absDiscr K) -
      (Module.finrank ℚ K : ℝ) * (Real.log Real.pi + Real.eulerMascheroniConstant) + 8 / 3)
    (by linarith) hA
  have p2 := mul_le_mul_of_nonneg_left (a := Real.log x * (1 / Real.sqrt x))
    (b := (logDeriv Λ₂ (3 / 2)).re - (logDeriv Λ₁ (3 / 2)).re + 2 / 3)
    (c := Real.log (Bach.absDiscr K) + 16 / 3)
    (by linarith) hB
  have e1 : 4 / 9 / Real.sqrt x = 4 / 9 * (1 / Real.sqrt x) := by ring
  have e2 : Real.log x / Real.sqrt x = Real.log x * (1 / Real.sqrt x) := by ring
  rw [e1, e2]
  linarith

theorem bachInequality_gen_holds (K : Type) [Field K] [NumberField K] :
    BachInequalityGen K := by
  have hN : ∀ χ : RayClassCharacter K ⊤, ERH.IsEvenRayChar χ →
      ∀ I : Ideal (𝓞 K), ‖χ I‖ ≤ 1 := fun χ hχ I => Bach.evenChar_norm_le_one χ hχ I
  have hZ : CompletedLZerosGen K := completedLZeros_gen K
  have h1 : Bach.ThetaPackage K := Bach.thetaPackageA K
  have h3 : CompletedLCriticalLineClassGen K :=
    completedLCriticalLineClass_gen K hZ Bach.gammaRatioBound hN
  have h4 : Bach.PositivityThm := Bach.positivityThmA
  have h5 : Bach.PartialFractionsThm := Bach.partialFractionsThmA Bach.affineLemma
  have h6 : Bach.VonMangoldtFacts K := Bach.vonMangoldtFacts K
  have h7 : LogDerivCompletedLGen K := logDerivCompletedL_gen K hZ hN
  have h9 : Bach.ExplicitFormula := Bach.explicitFormulaB
  exact bachInequality_gen K h1 h3 h4 h5 h6 h7 h9 hN

theorem numeric_core_large (L n c : ℝ) (hL : 300 ≤ L) (hn : 2 ≤ n) (hc : 1.6 ≤ c) :
    ¬ (4 / 9 * (51 / 10 * L ^ 2) ≤ 4 / 9 / Real.sqrt (51 / 10 * L ^ 2) +
        (Real.sqrt (51 / 10 * L ^ 2) + 1 / Real.sqrt (51 / 10 * L ^ 2)) * (L - n * c + 8 / 3) +
        Real.log (51 / 10 * L ^ 2) / Real.sqrt (51 / 10 * L ^ 2) * (L + 16 / 3)) := by
  intro hB
  have hx : (0 : ℝ) < 51 / 10 * L ^ 2 := by positivity
  set s := Real.sqrt (51 / 10 * L ^ 2) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hx
  have hss : s * s = 51 / 10 * L ^ 2 := Real.mul_self_sqrt hx.le
  have hs_up : s ≤ 2.259 * L := by
    by_contra h
    rw [not_le] at h
    nlinarith [mul_pos (show (0 : ℝ) < 2.259 * L by linarith) hs0]
  have hs_lo : 2.258 * L ≤ s := by
    by_contra h
    rw [not_le] at h
    nlinarith [mul_pos (show (0 : ℝ) < 2.258 * L by linarith) hs0]
  have hs677 : (677 : ℝ) ≤ s := by linarith
  have ht : 1 / s ≤ 0.002 := by
    rw [div_le_iff₀ hs0]; nlinarith
  have h3 : 4 / 9 / s ≤ 0.01 := by
    rw [div_le_iff₀ hs0]; nlinarith
  have hnc : 3.2 ≤ n * c := by nlinarith
  have h1 : (s + 1 / s) * (L - n * c + 8 / 3) ≤ (s + 1 / s) * (L - 1 / 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h4 : (s + 1 / s) * (L - 1 / 2) ≤ (2.259 * L + 0.002) * (L - 1 / 2) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hlog : Real.log (51 / 10 * L ^ 2) = 2 * Real.log s := by
    rw [← hss, Real.log_mul hs0.ne' hs0.ne']; ring
  have hq : Real.log (51 / 10 * L ^ 2) / s ≤ 0.74 := by
    rw [div_le_iff₀ hs0, hlog]
    have := Bach.log_le_mul s hs0
    linarith
  have h2 : Real.log (51 / 10 * L ^ 2) / s * (L + 16 / 3) ≤ 0.74 * (L + 16 / 3) :=
    mul_le_mul_of_nonneg_right hq (by linarith)
  nlinarith [mul_nonneg (show (0 : ℝ) ≤ L - 300 by linarith) (show (0 : ℝ) ≤ L by linarith)]

lemma six_fifths_pow_mul_factorial_le (n : ℕ) (hn : 2 ≤ n) :
    (6 / 5 : ℝ) ^ n * (n.factorial : ℝ) ≤ (18 / 25 : ℝ) * (n : ℝ) ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [Nat.factorial]
  | succ n hn ih =>
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hbern : (2 : ℝ) * (n : ℝ) ^ n ≤ ((n + 1 : ℕ) : ℝ) ^ n := by
      have hnonneg : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
      have h1 : (1 : ℝ) + (n : ℝ) * (1 / (n : ℝ)) ≤ (1 + 1 / (n : ℝ)) ^ n :=
        one_add_mul_le_pow (by linarith) n
      have h2 : (2 : ℝ) ≤ (1 + 1 / (n : ℝ)) ^ n := by
        have hmul : (n : ℝ) * (1 / (n : ℝ)) = 1 := mul_one_div_cancel hn0.ne'
        linarith
      have h3 : ((n + 1 : ℕ) : ℝ) = (n : ℝ) * (1 + 1 / (n : ℝ)) := by
        push_cast; field_simp
      rw [h3, mul_pow]
      have := mul_le_mul_of_nonneg_left h2 (pow_nonneg hn0.le n)
      linarith
    have hstep : (6 / 5 : ℝ) * (n : ℝ) ^ n ≤ ((n + 1 : ℕ) : ℝ) ^ n := by
      have := pow_nonneg hn0.le n
      linarith
    calc (6 / 5 : ℝ) ^ (n + 1) * ((n + 1).factorial : ℝ)
        = (6 / 5 : ℝ) * ((n + 1 : ℕ) : ℝ) * ((6 / 5 : ℝ) ^ n * (n.factorial : ℝ)) := by
          rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]; ring
      _ ≤ (6 / 5 : ℝ) * ((n + 1 : ℕ) : ℝ) * ((18 / 25 : ℝ) * (n : ℝ) ^ n) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
      _ = (18 / 25 : ℝ) * ((n + 1 : ℕ) : ℝ) * ((6 / 5 : ℝ) * (n : ℝ) ^ n) := by ring
      _ ≤ (18 / 25 : ℝ) * ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ n :=
          mul_le_mul_of_nonneg_left hstep (by positivity)
      _ = (18 / 25 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (n + 1) := by rw [pow_succ]; ring

lemma smallDiscrCase_gen (K : Type) [Field K] [NumberField K]
    (hn : 2 ≤ Module.finrank ℚ K) (hD : Bach.absDiscr K ≤ 144) :
    Bach.GeneratedBySmallPrimes K (6 * Real.log (Bach.absDiscr K) ^ 2) := by
  apply Bach.minkowskiRange K
  have hD3 : (3 : ℝ) ≤ Bach.absDiscr K := by
    have h3 : (3 : ℤ) ≤ |NumberField.discr K| :=
      NumberField.abs_discr_gt_two (K := K) (by omega)
    rw [Bach.absDiscr, ← Int.cast_abs]
    exact_mod_cast h3
  have hlog1 : 1 ≤ Real.log (Bach.absDiscr K) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_three
    linarith
  have h4pi : 4 / Real.pi ≤ (6 / 5 : ℝ) ^ 2 := by
    rw [div_le_iff₀ Real.pi_pos]
    linarith [Real.pi_gt_d2]
  have h2r2 : 2 * InfinitePlace.nrComplexPlaces K ≤ Module.finrank ℚ K := by
    have := InfinitePlace.card_add_two_mul_card_eq_rank K
    omega
  have hcplx : (4 / Real.pi) ^ InfinitePlace.nrComplexPlaces K ≤
      (6 / 5 : ℝ) ^ Module.finrank ℚ K := by
    calc (4 / Real.pi) ^ InfinitePlace.nrComplexPlaces K
        ≤ ((6 / 5 : ℝ) ^ 2) ^ InfinitePlace.nrComplexPlaces K :=
          pow_le_pow_left₀ (by positivity) h4pi _
      _ = (6 / 5 : ℝ) ^ (2 * InfinitePlace.nrComplexPlaces K) := by rw [← pow_mul]
      _ ≤ (6 / 5 : ℝ) ^ Module.finrank ℚ K :=
          pow_le_pow_right₀ (by norm_num) h2r2
  have hcoef : (4 / Real.pi) ^ InfinitePlace.nrComplexPlaces K *
      ((Module.finrank ℚ K).factorial / (Module.finrank ℚ K : ℝ) ^ Module.finrank ℚ K) ≤
      18 / 25 := by
    have hn0 : (0 : ℝ) < (Module.finrank ℚ K : ℝ) ^ Module.finrank ℚ K :=
      pow_pos (by exact_mod_cast (by omega : 0 < Module.finrank ℚ K)) _
    calc (4 / Real.pi) ^ InfinitePlace.nrComplexPlaces K *
          ((Module.finrank ℚ K).factorial / (Module.finrank ℚ K : ℝ) ^ Module.finrank ℚ K)
        ≤ (6 / 5 : ℝ) ^ Module.finrank ℚ K *
            ((Module.finrank ℚ K).factorial / (Module.finrank ℚ K : ℝ) ^ Module.finrank ℚ K) :=
          mul_le_mul_of_nonneg_right hcplx (by positivity)
      _ = ((6 / 5 : ℝ) ^ Module.finrank ℚ K * (Module.finrank ℚ K).factorial) /
            (Module.finrank ℚ K : ℝ) ^ Module.finrank ℚ K := by ring
      _ ≤ ((18 / 25 : ℝ) * (Module.finrank ℚ K : ℝ) ^ Module.finrank ℚ K) /
            (Module.finrank ℚ K : ℝ) ^ Module.finrank ℚ K :=
          div_le_div_of_nonneg_right (six_fifths_pow_mul_factorial_le _ hn) hn0.le
      _ = 18 / 25 := by field_simp
  rcases le_or_gt (Bach.absDiscr K) 64 with h64 | h64
  · have hsqrt : Real.sqrt (Bach.absDiscr K) ≤ 8 :=
      Real.sqrt_le_iff.2 ⟨by norm_num, le_trans h64 (by norm_num)⟩
    calc (4 / Real.pi) ^ InfinitePlace.nrComplexPlaces K *
          ((Module.finrank ℚ K).factorial / (Module.finrank ℚ K : ℝ) ^ Module.finrank ℚ K) *
          Real.sqrt (Bach.absDiscr K)
        ≤ 18 / 25 * 8 := mul_le_mul hcoef hsqrt (Real.sqrt_nonneg _) (by norm_num)
      _ ≤ 6 * 1 ^ 2 := by norm_num
      _ ≤ 6 * Real.log (Bach.absDiscr K) ^ 2 := by gcongr
  · have hsqrt : Real.sqrt (Bach.absDiscr K) ≤ 12 :=
      Real.sqrt_le_iff.2 ⟨by norm_num, le_trans hD (by norm_num)⟩
    have hlog4 : (4 : ℝ) ≤ Real.log (Bach.absDiscr K) := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      have h1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have h4 : Real.exp 4 = Real.exp 1 ^ 4 := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      rw [h4]
      calc Real.exp 1 ^ 4 ≤ 2.72 ^ 4 := pow_le_pow_left₀ (Real.exp_pos 1).le h1.le 4
        _ ≤ 64 := by norm_num
        _ ≤ Bach.absDiscr K := h64.le
    calc (4 / Real.pi) ^ InfinitePlace.nrComplexPlaces K *
          ((Module.finrank ℚ K).factorial / (Module.finrank ℚ K : ℝ) ^ Module.finrank ℚ K) *
          Real.sqrt (Bach.absDiscr K)
        ≤ 18 / 25 * 12 := mul_le_mul hcoef hsqrt (Real.sqrt_nonneg _) (by norm_num)
      _ ≤ 6 * 4 ^ 2 := by norm_num
      _ ≤ 6 * Real.log (Bach.absDiscr K) ^ 2 := by gcongr

lemma generatedBySmallPrimes_510_type0 (K : Type) [Field K] [NumberField K]
    (hdeg : 2 ≤ Module.finrank ℚ K) (hlog : 300 ≤ Real.log (Bach.absDiscr K)) :
    Bach.GeneratedBySmallPrimes K (51 / 10 * Real.log (Bach.absDiscr K) ^ 2) := by
  by_contra hne
  obtain ⟨χ, hχ, hnp, htriv⟩ := Bach.existsCharOfNotGenerated K _ hne
  have hx1 : (1 : ℝ) ≤ 51 / 10 * Real.log (Bach.absDiscr K) ^ 2 := by nlinarith
  have hB := bachInequality_gen_holds K χ hχ hnp _ hx1 htriv
  have hn' : (2 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := by exact_mod_cast hdeg
  have hc : (1.6 : ℝ) ≤ Real.log Real.pi + Real.eulerMascheroniConstant := by
    have := Bach.log_pi_gt
    have := Real.one_half_lt_eulerMascheroniConstant
    linarith
  exact numeric_core_large _ _ _ hlog hn' hc hB

lemma generatedBySmallPrimes_six_type0 (K : Type) [Field K] [NumberField K] :
    Bach.GeneratedBySmallPrimes K (6 * Real.log (Bach.absDiscr K) ^ 2) := by
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  rcases Nat.lt_or_ge (Module.finrank ℚ K) 2 with h1 | h2
  · exact Bach.degreeOneCase K (by omega) _
  · rcases le_or_gt (Bach.absDiscr K) 144 with hd | hd
    · exact smallDiscrCase_gen K h2 hd
    · by_contra hne
      obtain ⟨χ, hχ, hnp, htriv⟩ := Bach.existsCharOfNotGenerated K _ hne
      have hL : 4 ≤ Real.log (Bach.absDiscr K) := by
        have hposD : (0 : ℝ) < Bach.absDiscr K := by linarith
        have : (4 : ℝ) < Real.log (Bach.absDiscr K) := by
          rw [Real.lt_log_iff_exp_lt hposD]
          exact lt_trans Bach.exp_four_lt hd
        exact this.le
      have hx1 : (1 : ℝ) ≤ 6 * Real.log (Bach.absDiscr K) ^ 2 := by nlinarith
      have hB := bachInequality_gen_holds K χ hχ hnp _ hx1 htriv
      have hn' : (2 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := by exact_mod_cast h2
      have hc : (1.6 : ℝ) ≤ Real.log Real.pi + Real.eulerMascheroniConstant := by
        have := Bach.log_pi_gt
        have := Real.one_half_lt_eulerMascheroniConstant
        linarith
      exact Bach.numeric_core _ _ _ hL hn' hc hB

private lemma generated_transfer {K₀ : Type} {K : Type*} [Field K₀] [NumberField K₀]
    [Field K] [NumberField K] (e : K₀ ≃+* K) {B : ℝ}
    (hgen : Subgroup.closure {c : ClassGroup (𝓞 K₀) | ∃ P : (Ideal (𝓞 K₀))⁰,
        (P : Ideal (𝓞 K₀)).IsPrime ∧
        (Ideal.absNorm (P : Ideal (𝓞 K₀)) : ℝ) ≤ B ∧
        ClassGroup.mk0 P = c} = ⊤) :
    Subgroup.closure {c : ClassGroup (𝓞 K) | ∃ P : (Ideal (𝓞 K))⁰,
        (P : Ideal (𝓞 K)).IsPrime ∧
        (Ideal.absNorm (P : Ideal (𝓞 K)) : ℝ) ≤ B ∧
        ClassGroup.mk0 P = c} = ⊤ := by
  let eO : 𝓞 K₀ ≃+* 𝓞 K := NumberField.RingOfIntegers.mapRingEquiv e
  have hne : ∀ I : (Ideal (𝓞 K₀))⁰,
      (I : Ideal (𝓞 K₀)).map (eO : 𝓞 K₀ →+* 𝓞 K) ∈ (Ideal (𝓞 K))⁰ := by
    intro I
    rw [mem_nonZeroDivisors_iff_ne_zero]
    intro h0
    have hI0 : (I : Ideal (𝓞 K₀)) ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.1 I.2
    obtain ⟨x, hxI, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI0
    have hmem : eO x ∈ (I : Ideal (𝓞 K₀)).map (eO : 𝓞 K₀ →+* 𝓞 K) :=
      Ideal.mem_map_of_mem _ hxI
    rw [h0, Ideal.zero_eq_bot, Ideal.mem_bot] at hmem
    exact hx0 (eO.injective (by simpa using hmem))
  let mapI : (Ideal (𝓞 K₀))⁰ → (Ideal (𝓞 K))⁰ := fun I =>
    ⟨(I : Ideal (𝓞 K₀)).map (eO : 𝓞 K₀ →+* 𝓞 K), hne I⟩
  have hmap_mul : ∀ I J : (Ideal (𝓞 K₀))⁰, mapI (I * J) = mapI I * mapI J := by
    intro I J
    apply Subtype.ext
    exact Ideal.map_mul (eO : 𝓞 K₀ →+* 𝓞 K) (I : Ideal (𝓞 K₀)) (J : Ideal (𝓞 K₀))
  have hmap_one : mapI 1 = 1 := by
    apply Subtype.ext
    show ((1 : Ideal (𝓞 K₀)).map (eO : 𝓞 K₀ →+* 𝓞 K)) = 1
    rw [Ideal.one_eq_top, Ideal.one_eq_top, eq_top_iff]
    intro y _
    have hy : eO (eO.symm y) = y := eO.apply_symm_apply y
    rw [← hy]
    exact Ideal.mem_map_of_mem _ Submodule.mem_top
  have hmap_eq : ∀ {I J : (Ideal (𝓞 K₀))⁰}, ClassGroup.mk0 I = ClassGroup.mk0 J →
      ClassGroup.mk0 (mapI I) = ClassGroup.mk0 (mapI J) := by
    intro I J h
    obtain ⟨x, y, hx, hy, hxy⟩ := ClassGroup.mk0_eq_mk0_iff.1 h
    refine ClassGroup.mk0_eq_mk0_iff.2 ⟨eO x, eO y, by simpa using hx, by simpa using hy, ?_⟩
    have hm := congrArg (Ideal.map (eO : 𝓞 K₀ →+* 𝓞 K)) hxy
    rw [Ideal.map_mul, Ideal.map_mul, Ideal.map_span, Ideal.map_span,
      Set.image_singleton, Set.image_singleton] at hm
    exact hm
  let φFun : ClassGroup (𝓞 K₀) → ClassGroup (𝓞 K) := fun c =>
    ClassGroup.mk0 (mapI (ClassGroup.mk0_surjective c).choose)
  have hφ_mk0 : ∀ I : (Ideal (𝓞 K₀))⁰, φFun (ClassGroup.mk0 I) = ClassGroup.mk0 (mapI I) :=
    fun I => hmap_eq (ClassGroup.mk0_surjective (ClassGroup.mk0 I)).choose_spec
  let φ : ClassGroup (𝓞 K₀) →* ClassGroup (𝓞 K) :=
    { toFun := φFun
      map_one' := by
        have h := hφ_mk0 1
        rw [map_one, hmap_one, map_one] at h
        exact h
      map_mul' := fun c d => by
        obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective c
        obtain ⟨J, rfl⟩ := ClassGroup.mk0_surjective d
        rw [← map_mul, hφ_mk0, hφ_mk0, hφ_mk0, hmap_mul, map_mul] }
  have hφ_surj : Function.Surjective φ := by
    intro c
    obtain ⟨J, rfl⟩ := ClassGroup.mk0_surjective c
    have hJne : (J : Ideal (𝓞 K)).map (eO.symm : 𝓞 K →+* 𝓞 K₀) ∈ (Ideal (𝓞 K₀))⁰ := by
      rw [mem_nonZeroDivisors_iff_ne_zero]
      intro h0
      have hJ0 : (J : Ideal (𝓞 K)) ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.1 J.2
      obtain ⟨x, hxJ, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ0
      have hmem : eO.symm x ∈ (J : Ideal (𝓞 K)).map (eO.symm : 𝓞 K →+* 𝓞 K₀) :=
        Ideal.mem_map_of_mem _ hxJ
      rw [h0, Ideal.zero_eq_bot, Ideal.mem_bot] at hmem
      exact hx0 (eO.symm.injective (by simpa using hmem))
    refine ⟨ClassGroup.mk0 ⟨(J : Ideal (𝓞 K)).map (eO.symm : 𝓞 K →+* 𝓞 K₀), hJne⟩, ?_⟩
    show φFun _ = _
    rw [hφ_mk0]
    congr 1
    apply Subtype.ext
    show ((J : Ideal (𝓞 K)).map (eO.symm : 𝓞 K →+* 𝓞 K₀)).map (eO : 𝓞 K₀ →+* 𝓞 K) =
      (J : Ideal (𝓞 K))
    rw [Ideal.map_map]
    have hcomp : (eO : 𝓞 K₀ →+* 𝓞 K).comp (eO.symm : 𝓞 K →+* 𝓞 K₀) = RingHom.id (𝓞 K) := by
      ext x; simp
    rw [hcomp, Ideal.map_id]
  let H : Subgroup (ClassGroup (𝓞 K)) :=
    Subgroup.closure {c : ClassGroup (𝓞 K) | ∃ P : (Ideal (𝓞 K))⁰,
        (P : Ideal (𝓞 K)).IsPrime ∧
        (Ideal.absNorm (P : Ideal (𝓞 K)) : ℝ) ≤ B ∧
        ClassGroup.mk0 P = c}
  have hle : Subgroup.closure {c : ClassGroup (𝓞 K₀) | ∃ P : (Ideal (𝓞 K₀))⁰,
        (P : Ideal (𝓞 K₀)).IsPrime ∧
        (Ideal.absNorm (P : Ideal (𝓞 K₀)) : ℝ) ≤ B ∧
        ClassGroup.mk0 P = c} ≤ H.comap φ := by
    rw [Subgroup.closure_le]
    rintro c ⟨P, hPp, hPn, rfl⟩
    change φ (ClassGroup.mk0 P) ∈ H
    show φFun (ClassGroup.mk0 P) ∈ H
    rw [hφ_mk0]
    refine Subgroup.subset_closure ⟨mapI P, ?_, ?_, rfl⟩
    · have : (P : Ideal (𝓞 K₀)).IsPrime := hPp
      exact Ideal.map_isPrime_of_equiv eO
    · have hcard : Ideal.absNorm (mapI P : Ideal (𝓞 K)) = Ideal.absNorm (P : Ideal (𝓞 K₀)) := by
        rw [Ideal.absNorm_eq_natCard, Ideal.absNorm_eq_natCard]
        exact (Nat.card_congr
          (Ideal.quotientEquiv (P : Ideal (𝓞 K₀)) (mapI P : Ideal (𝓞 K)) eO rfl).toEquiv).symm
      rw [hcard]
      exact hPn
  rw [hgen, top_le_iff] at hle
  rw [eq_top_iff]
  intro c _
  obtain ⟨c₀, rfl⟩ := hφ_surj c
  have : c₀ ∈ H.comap φ := by rw [hle]; exact Subgroup.mem_top c₀
  exact this

private lemma shrink_numberField (K : Type*) [Field K] [NumberField K] :
    ∃ (K₀ : Type) (_ : Field K₀) (_ : NumberField K₀), Nonempty (K₀ ≃+* K) := by
  have : Small.{0} K := small_of_injective (Module.finBasis ℚ K).equivFun.injective
  let e : Shrink.{0} K ≃+* K := Shrink.ringEquiv K
  have : CharZero (Shrink.{0} K) :=
    ⟨fun a b h => by simpa [map_natCast] using congrArg e h⟩
  let eA : Shrink.{0} K ≃ₐ[ℚ] K := AlgEquiv.ofRingEquiv (f := e) fun _ => by simp
  have : FiniteDimensional ℚ (Shrink.{0} K) := Module.Finite.equiv eA.symm.toLinearEquiv
  exact ⟨Shrink.{0} K, inferInstance, ⟨⟩, ⟨e⟩⟩

theorem classGroup_generators_510_of_large_discr
    (K : Type*) [Field K] [NumberField K]
    (hdeg : 2 ≤ Module.finrank ℚ K)
    (hlog : 300 ≤ Real.log |(NumberField.discr K : ℝ)|) :
    Subgroup.closure {c : ClassGroup (𝓞 K) | ∃ P : (Ideal (𝓞 K))⁰,
        (P : Ideal (𝓞 K)).IsPrime ∧
        (Ideal.absNorm (P : Ideal (𝓞 K)) : ℝ) ≤
          51 / 10 * (Real.log |(NumberField.discr K : ℝ)|) ^ 2 ∧
        ClassGroup.mk0 P = c} = ⊤ := by
  obtain ⟨K₀, _, _, ⟨e⟩⟩ := shrink_numberField K
  let eA : K₀ ≃ₐ[ℚ] K := AlgEquiv.ofRingEquiv (f := e) fun _ => by simp
  have hdiscr : NumberField.discr K₀ = NumberField.discr K :=
    NumberField.discr_eq_discr_of_ringEquiv K₀ e
  have hrank : Module.finrank ℚ K₀ = Module.finrank ℚ K := eA.toLinearEquiv.finrank_eq
  have hlog0 : 300 ≤ Real.log (Bach.absDiscr K₀) := by
    unfold Bach.absDiscr
    rwa [hdiscr]
  have hgen : Subgroup.closure {c : ClassGroup (𝓞 K₀) | ∃ P : (Ideal (𝓞 K₀))⁰,
      (P : Ideal (𝓞 K₀)).IsPrime ∧
      (Ideal.absNorm (P : Ideal (𝓞 K₀)) : ℝ) ≤
        51 / 10 * (Real.log |(NumberField.discr K : ℝ)|) ^ 2 ∧
      ClassGroup.mk0 P = c} = ⊤ := by
    rw [← hdiscr]
    exact generatedBySmallPrimes_510_type0 K₀ (hrank.symm ▸ hdeg) hlog0
  exact generated_transfer e hgen

theorem classGroup_generators_six
    (K : Type*) [Field K] [NumberField K] :
    Subgroup.closure {c : ClassGroup (𝓞 K) | ∃ P : (Ideal (𝓞 K))⁰,
        (P : Ideal (𝓞 K)).IsPrime ∧
        (Ideal.absNorm (P : Ideal (𝓞 K)) : ℝ) ≤
          6 * (Real.log |(NumberField.discr K : ℝ)|) ^ 2 ∧
        ClassGroup.mk0 P = c} = ⊤ := by
  obtain ⟨K₀, _, _, ⟨e⟩⟩ := shrink_numberField K
  have hdiscr : NumberField.discr K₀ = NumberField.discr K :=
    NumberField.discr_eq_discr_of_ringEquiv K₀ e
  have hgen : Subgroup.closure {c : ClassGroup (𝓞 K₀) | ∃ P : (Ideal (𝓞 K₀))⁰,
      (P : Ideal (𝓞 K₀)).IsPrime ∧
      (Ideal.absNorm (P : Ideal (𝓞 K₀)) : ℝ) ≤
        6 * (Real.log |(NumberField.discr K : ℝ)|) ^ 2 ∧
      ClassGroup.mk0 P = c} = ⊤ := by
    rw [← hdiscr]
    exact generatedBySmallPrimes_six_type0 K₀
  exact generated_transfer e hgen

theorem classGroup_generators_twelve
    (K : Type*) [Field K] [NumberField K] :
    Subgroup.closure {c : ClassGroup (𝓞 K) | ∃ P : (Ideal (𝓞 K))⁰,
        (P : Ideal (𝓞 K)).IsPrime ∧
        (Ideal.absNorm (P : Ideal (𝓞 K)) : ℝ) ≤
          12 * (Real.log |(NumberField.discr K : ℝ)|) ^ 2 ∧
        ClassGroup.mk0 P = c} = ⊤ := by
  rw [eq_top_iff, ← classGroup_generators_six K]
  apply Subgroup.closure_mono
  rintro c ⟨P, hP, hN, rfl⟩
  exact ⟨P, hP, hN.trans (by nlinarith [sq_nonneg (Real.log |(NumberField.discr K : ℝ)|)]), rfl⟩

end Conjectures.MathEncyclopedia.ExactRank29.BachMixedSignature
end
