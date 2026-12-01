import New.Colmez.RealWeilTensorGL

/-!
# The Weil representation of `SL₂(ℝ)` on the Gaussians, explicitly

For a positive definite form `q` of dimension `2m` and `τ` in the upper half plane write
`G_τ = e^{2πi τ q}` (the Gaussian `RealWeilDatum.gvec (-2πi τ)`). For `h = (a b; c d) ∈ SL₂(ℝ)`

`r(h) G_τ = (d - c τ)^{-m} · G_{h ⋆ τ}`,   `h ⋆ τ = (a τ - b) / (d - c τ)`

(`weilRep_tauGauss`): the automorphy factor and the action are those of the conjugate of `h` by
`diag(1, -1)`, because the real additive character of this development is `e^{-2πi t}`.

This makes the dependence of `r(h) e^{-a q}` on `h` explicit (rational in the entries of `h`),
which is what the continuity of the theta series in the archimedean variables needs.
-/

noncomputable section

namespace ERH.Colmez

open Complex Matrix

open scoped Real

namespace RealWeilDatum

/-- The parameter `-2πi τ` of the Gaussian `e^{2πi τ q}` has positive real part for `Im τ > 0`. -/
lemma re_tau_pos {τ : ℂ} (hτ : 0 < τ.im) : 0 < (-(2 * Real.pi * I) * τ).re := by
  have h : (-(2 * Real.pi * I) * τ).re = 2 * Real.pi * τ.im := by
    simp [mul_re, mul_im]
  rw [h]
  positivity

/-- The automorphy factor `d - c τ` of `h = (a b; c d)`. -/
def autJ (h : SpecialLinearGroup (Fin 2) ℝ) (τ : ℂ) : ℂ := (h.1 1 1 : ℂ) - (h.1 1 0 : ℂ) * τ

/-- The action `h ⋆ τ = (a τ - b) / (d - c τ)` of `h = (a b; c d)` on the upper half plane. -/
def autAct (h : SpecialLinearGroup (Fin 2) ℝ) (τ : ℂ) : ℂ :=
  ((h.1 0 0 : ℂ) * τ - (h.1 0 1 : ℂ)) / autJ h τ

lemma autJ_ne_zero (h : SpecialLinearGroup (Fin 2) ℝ) {τ : ℂ} (hτ : 0 < τ.im) : autJ h τ ≠ 0 := by
  intro h0
  have hdet : h.1 0 0 * h.1 1 1 - h.1 0 1 * h.1 1 0 = 1 := by
    rw [← det_fin_two]
    exact h.2
  have him := congrArg Complex.im h0
  have hre := congrArg Complex.re h0
  simp only [autJ, sub_im, ofReal_im, mul_im, ofReal_re, zero_mul, add_zero, zero_sub, zero_im,
    neg_eq_zero, mul_eq_zero, sub_re, mul_re, sub_zero, zero_re] at him hre
  rcases him with hc | hi
  · rw [hc] at hre hdet
    simp only [zero_mul, sub_zero] at hre
    rw [hre] at hdet
    simp at hdet
  · exact hτ.ne' hi

lemma autAct_im (h : SpecialLinearGroup (Fin 2) ℝ) (τ : ℂ) :
    (autAct h τ).im = τ.im / Complex.normSq (autJ h τ) := by
  have hdet : h.1 0 0 * h.1 1 1 - h.1 0 1 * h.1 1 0 = 1 := by
    rw [← det_fin_two]
    exact h.2
  have h1 : ((h.1 0 0 : ℂ) * τ - (h.1 0 1 : ℂ)).im = h.1 0 0 * τ.im := by simp
  have h2 : ((h.1 0 0 : ℂ) * τ - (h.1 0 1 : ℂ)).re = h.1 0 0 * τ.re - h.1 0 1 := by simp
  have h3 : (autJ h τ).re = h.1 1 1 - h.1 1 0 * τ.re := by simp [autJ]
  have h4 : (autJ h τ).im = -(h.1 1 0 * τ.im) := by simp [autJ]
  rw [autAct, Complex.div_im, ← sub_div, h1, h2, h3, h4]
  congr 1
  linear_combination τ.im * hdet

lemma autAct_im_pos (h : SpecialLinearGroup (Fin 2) ℝ) {τ : ℂ} (hτ : 0 < τ.im) :
    0 < (autAct h τ).im := by
  rw [autAct_im h τ]
  exact div_pos hτ (Complex.normSq_pos.2 (autJ_ne_zero h hτ))

/-- The explicit rule holds for `h`. -/
def ExplicitOn (h : SpecialLinearGroup (Fin 2) ℝ) : Prop :=
  ∀ (τ : ℂ) (hτ : 0 < τ.im) {ι : Type} [Fintype ι] (D : RealWeilDatum ι),
    D.weilRep h (D.gvec (-(2 * Real.pi * I) * τ) (re_tau_pos hτ)) =
      ((autJ h τ)⁻¹) ^ D.m •
        D.gvec (-(2 * Real.pi * I) * autAct h τ) (re_tau_pos (autAct_im_pos h hτ))

lemma autJ_mul (h₁ h₂ : SpecialLinearGroup (Fin 2) ℝ) {τ : ℂ} (hτ : 0 < τ.im) :
    autJ (h₁ * h₂) τ = autJ h₁ (autAct h₂ τ) * autJ h₂ τ := by
  have hJ := autJ_ne_zero h₂ hτ
  unfold autAct
  unfold autJ at hJ ⊢
  rw [sl2_mul_apply, sl2_mul_apply]
  push_cast
  field_simp
  ring

lemma autAct_mul (h₁ h₂ : SpecialLinearGroup (Fin 2) ℝ) {τ : ℂ} (hτ : 0 < τ.im) :
    autAct (h₁ * h₂) τ = autAct h₁ (autAct h₂ τ) := by
  have hJ := autJ_ne_zero h₂ hτ
  have hJ₁ := autJ_ne_zero h₁ (autAct_im_pos h₂ hτ)
  have hJ₁₂ := autJ_ne_zero (h₁ * h₂) hτ
  have hmul := autJ_mul h₁ h₂ hτ
  rw [autAct, autAct, div_eq_div_iff hJ₁₂ hJ₁, hmul]
  unfold autAct
  unfold autJ at hJ ⊢
  rw [sl2_mul_apply, sl2_mul_apply]
  push_cast
  field_simp
  ring

lemma explicitOn_sl2N (b : ℝ) : ExplicitOn (sl2N b) := by
  intro τ hτ ι _ D
  have hJ : autJ (sl2N b) τ = 1 := by simp [autJ, sl2N]
  have hA : autAct (sl2N b) τ = τ - b := by
    rw [autAct, hJ, div_one]
    simp [sl2N]
  rw [weilRep_sl2N, rN_gvec, hJ, inv_one, one_pow, one_smul]
  refine D.gvec_congr ?_
  rw [hA]
  ring

lemma explicitOn_sl2M (t : ℝˣ) : ExplicitOn (sl2M t) := by
  intro τ hτ ι _ D
  have ht : ((t : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 t.ne_zero
  have hJ : autJ (sl2M t) τ = (((t : ℝ) : ℂ))⁻¹ := by simp [autJ, sl2M]
  have hA : autAct (sl2M t) τ = ((t : ℝ) : ℂ) ^ 2 * τ := by
    rw [autAct, hJ]
    simp [sl2M]
    field_simp
  rw [weilRep_sl2M, rM_gvec]
  refine D.smul_gvec_congr ?_ ?_
  · rw [hJ, inv_inv]
  · rw [hA]
    ring

lemma explicitOn_sl2W : ExplicitOn sl2W := by
  intro τ hτ ι _ D
  have hτ0 : τ ≠ 0 := by
    intro h0
    rw [h0] at hτ
    simp at hτ
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hJ : autJ sl2W τ = τ := by simp [autJ, sl2W]
  have hA : autAct sl2W τ = -1 / τ := by
    rw [autAct, hJ]
    simp [sl2W]
  rw [weilRep_sl2W, rW_gvec]
  refine D.smul_gvec_congr ?_ ?_
  · rw [hJ]
    congr 1
    field_simp
  · rw [hA]
    field_simp
    linear_combination (-4 : ℂ) * I_sq

lemma ExplicitOn.mul {h₁ h₂ : SpecialLinearGroup (Fin 2) ℝ} (H₁ : ExplicitOn h₁)
    (H₂ : ExplicitOn h₂) : ExplicitOn (h₁ * h₂) := by
  intro τ hτ ι _ D
  rw [map_mul, mul_apply_eq_comp, H₂ τ hτ D, map_smul, H₁ (autAct h₂ τ) (autAct_im_pos h₂ hτ) D,
    smul_smul]
  refine D.smul_gvec_congr ?_ ?_
  · rw [autJ_mul h₁ h₂ hτ, mul_inv, mul_pow, mul_comm]
  · rw [autAct_mul h₁ h₂ hτ]

/-- **The Weil representation of `SL₂(ℝ)` on the Gaussians**: for `h = (a b; c d)` and
`Im τ > 0`, `r(h) e^{2πi τ q} = (d - c τ)^{-m} e^{2πi (h ⋆ τ) q}`, `h ⋆ τ = (aτ - b)/(d - cτ)`,
for every positive definite form `q` of dimension `2m`. -/
theorem weilRep_tauGauss (h : SpecialLinearGroup (Fin 2) ℝ) : ExplicitOn h := by
  have hdet : h.1 0 0 * h.1 1 1 - h.1 0 1 * h.1 1 0 = 1 := by
    rw [← det_fin_two]
    exact h.2
  by_cases hc : h.1 1 0 = 0
  · have h00 : h.1 0 0 ≠ 0 := by
      intro h0
      rw [hc, h0] at hdet
      simp at hdet
    have hg : h = sl2N (h.1 0 1 * h.1 0 0) * sl2M (Units.mk0 _ h00) := by
      have h11 : h.1 1 1 = (h.1 0 0)⁻¹ := by
        rw [hc, mul_zero, sub_zero] at hdet
        exact eq_inv_of_mul_eq_one_right hdet
      refine sl2_ext ?_ ?_ ?_ ?_
      · rw [sl2_mul_apply]
        simp [sl2N, sl2M]
      · rw [sl2_mul_apply]
        simp [sl2N, sl2M, h00]
      · rw [sl2_mul_apply]
        simp [sl2N, sl2M, hc]
      · rw [sl2_mul_apply]
        simp [sl2N, sl2M, h11]
    rw [hg]
    exact (explicitOn_sl2N _).mul (explicitOn_sl2M _)
  · rw [WeilDatum.sl2_eq_bigCell h (Units.mk0 _ hc) rfl]
    exact (((explicitOn_sl2N _).mul (explicitOn_sl2M _)).mul explicitOn_sl2W).mul
      (explicitOn_sl2N _)

end RealWeilDatum

end ERH.Colmez
