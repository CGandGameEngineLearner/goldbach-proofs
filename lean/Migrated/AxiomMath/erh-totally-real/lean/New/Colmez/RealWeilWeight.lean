import New.Colmez.RealWeilHom

/-!
# The weight of the standard Gaussian under `SO(2)`

For a positive definite diagonal form of dimension `2m` on `ℝ^ι` and the Weil representation
`RealWeilDatum.weilRep` of `SL₂(ℝ)` on the span of Gaussians (character `ψ_∞(t) = e^{-2πi t}`):
the standard Gaussian `exp(-2π q)` is an eigenvector of the rotations
`k_θ = (cos θ, sin θ; -sin θ, cos θ)`,

`weilRep k_θ (exp(-2π q)) = (e^{-iθ})^m · exp(-2π q)`   (`weilRep_rot_stdGauss`).

Source: Yuan–Zhang §6.1 — the archimedean Schwartz function is the standard Gaussian, of weight
`m = dim V / 2` under the maximal compact subgroup (the sign of the weight is the one of the
character `ψ_∞`); used for the weight of the theta series and of `ρ_∞` in Lemma 6.1.
-/

noncomputable section

namespace ERH.Colmez

open Complex MeasureTheory Matrix

variable {ι : Type*} [Fintype ι]

/-- The rotation `k_θ = (cos θ, sin θ; -sin θ, cos θ)` in `SL₂(ℝ)`. -/
def sl2Rot (θ : ℝ) : SpecialLinearGroup (Fin 2) ℝ :=
  ⟨!![Real.cos θ, Real.sin θ; -Real.sin θ, Real.cos θ], by
    rw [det_fin_two_of]
    have := Real.cos_sq_add_sin_sq θ
    nlinarith⟩

/-- The Bruhat decomposition of a rotation with `sin θ ≠ 0`. -/
lemma sl2Rot_eq {θ : ℝ} (hS : Real.sin θ ≠ 0) :
    sl2Rot θ = sl2N (-(Real.cos θ / Real.sin θ)) * sl2M (Units.mk0 (Real.sin θ)⁻¹ (inv_ne_zero hS)) *
      sl2W * sl2N (-(Real.cos θ / Real.sin θ)) := by
  have hCS := Real.cos_sq_add_sin_sq θ
  have e := sl2_nmwn_coe (-(Real.cos θ / Real.sin θ)) (Units.mk0 (Real.sin θ)⁻¹ (inv_ne_zero hS))
    (-(Real.cos θ / Real.sin θ))
  simp only [Units.val_mk0, inv_inv] at e
  refine sl2_ext ?_ ?_ ?_ ?_
  · rw [congrFun (congrFun e 0) 0]
    change Real.cos θ = -(-(Real.cos θ / Real.sin θ) * Real.sin θ)
    field_simp
  · rw [congrFun (congrFun e 0) 1]
    change Real.sin θ = (Real.sin θ)⁻¹ -
      -(Real.cos θ / Real.sin θ) * Real.sin θ * -(Real.cos θ / Real.sin θ)
    field_simp
    nlinarith
  · rw [congrFun (congrFun e 1) 0]
    rfl
  · rw [congrFun (congrFun e 1) 1]
    change Real.cos θ = -(Real.sin θ * -(Real.cos θ / Real.sin θ))
    field_simp

namespace RealWeilDatum

variable (D : RealWeilDatum ι)

omit [Fintype ι] in
lemma re_two_pi_pos : 0 < (2 * (Real.pi : ℂ)).re := by
  have : (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
  rw [this, ofReal_re]
  positivity

/-- The standard Gaussian `exp(-2π q)` as an element of the span of Gaussians. -/
def stdGauss : D.gaussSpace := D.gvec (2 * Real.pi) re_two_pi_pos

/-- **The standard Gaussian has weight `m` under `SO(2)`** (rotations with `sin θ ≠ 0`). -/
theorem weilRep_rot_stdGauss {θ : ℝ} (hS : Real.sin θ ≠ 0) :
    D.weilRep (sl2Rot θ) D.stdGauss = (cexp (-(θ * I)) ^ D.m) • D.stdGauss := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hS' : ((Real.sin θ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hS
  have hCS : ((Real.cos θ : ℝ) : ℂ) ^ 2 + ((Real.sin θ : ℝ) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq θ
  have hI : I * I = -1 := I_mul_I
  have hK : 2 * (Real.pi : ℂ) + 2 * Real.pi * I *
      -(((Real.cos θ : ℝ) : ℂ) / ((Real.sin θ : ℝ) : ℂ)) =
      2 * Real.pi * (((Real.sin θ : ℝ) : ℂ) - I * ((Real.cos θ : ℝ) : ℂ)) /
        ((Real.sin θ : ℝ) : ℂ) := by
    field_simp
    ring
  have hden' : ((Real.sin θ : ℝ) : ℂ) - I * ((Real.cos θ : ℝ) : ℂ) ≠ 0 := by
    intro h
    have h1 := re_pos_N (re_two_pi_pos) (-(Real.cos θ / Real.sin θ))
    simp only [ofReal_neg, ofReal_div] at h1
    rw [hK, h, mul_zero, zero_div] at h1
    simp at h1
  have hexp : cexp (-(θ * I)) = (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * I := by
    rw [← neg_mul, ← ofReal_neg, exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  rw [sl2Rot_eq hS, map_mul, map_mul, map_mul, weilRep_sl2N, weilRep_sl2M, weilRep_sl2W]
  change D.rN _ (D.rM _ (D.rW (D.rN _ (D.gvec (2 * Real.pi) re_two_pi_pos)))) = _
  rw [rN_gvec, rW_gvec, map_smul, rM_gvec, smul_smul, map_smul, rN_gvec]
  refine D.smul_gvec_congr ?_ ?_
  · rw [← mul_pow]
    congr 1
    rw [hexp, Units.val_mk0]
    simp only [ofReal_neg, ofReal_div, ofReal_inv]
    rw [hK]
    field_simp
    grind
  · rw [Units.val_mk0]
    simp only [ofReal_neg, ofReal_div, ofReal_inv]
    rw [hK]
    field_simp
    grind

omit [Fintype ι] in
lemma cexp_neg_mul_I (θ : ℝ) :
    cexp (-(θ * I)) = ((Real.cos θ : ℝ) : ℂ) - ((Real.sin θ : ℝ) : ℂ) * I := by
  rw [← neg_mul, ← ofReal_neg, exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast
  ring

/-- **The standard Gaussian has weight `m` under `SO(2)`**: every rotation. -/
theorem weilRep_rot_stdGauss' (θ : ℝ) :
    D.weilRep (sl2Rot θ) D.stdGauss = (cexp (-(θ * I)) ^ D.m) • D.stdGauss := by
  by_cases hS : Real.sin θ = 0
  · have hC : Real.cos θ = 1 ∨ Real.cos θ = -1 := by
      have h := Real.cos_sq_add_sin_sq θ
      rw [hS] at h
      have h1 : (Real.cos θ - 1) * (Real.cos θ + 1) = 0 := by nlinarith
      rcases mul_eq_zero.1 h1 with h2 | h2
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    rcases hC with hC | hC
    · have h1 : sl2Rot θ = 1 := by
        refine sl2_ext ?_ ?_ ?_ ?_ <;> simp [sl2Rot, hS, hC]
      rw [h1, map_one, cexp_neg_mul_I, hS, hC]
      simp
    · have h1 : sl2Rot θ = sl2M (-1) := by
        refine sl2_ext ?_ ?_ ?_ ?_ <;> simp [sl2Rot, sl2M, hS, hC]
      rw [h1, weilRep_sl2M, cexp_neg_mul_I, hS, hC]
      change D.rM (-1) (D.gvec (2 * Real.pi) re_two_pi_pos) = _
      rw [rM_gvec]
      exact D.smul_gvec_congr (by simp) (by simp)
  · exact D.weilRep_rot_stdGauss hS

end RealWeilDatum

end ERH.Colmez
