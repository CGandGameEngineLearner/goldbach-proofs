import New.Colmez.RealWeilTensorGL

/-!
# The value at the origin of the standard Gaussian under `GL₂(ℝ)`, and `ρ`, `δ`

Yuan–Zhang, *On the averaged Colmez conjecture*, §6.2: at a real place `r_V(g) φ = ρ(g)^{d/2}
δ(g)^{d/2} · …` for the standard Gaussian. In this development the real additive character is
`e^{-2πi t}` (`LocalWeilUnipotent.lean`), so the standard Gaussian has weight `-m` under the
rotations (`RealWeilDatum.weilRep_rot_stdGauss'`) and the invariant that appears is the complex
conjugate of `ρ` (`realRho`):

* `weilRep_stdGauss_zero`: for `h = (a b; c d) ∈ SL₂(ℝ)`, `(r(h) φ)(0) = (d - i c)^{-m}`;
* **`simRepGL_stdSim_zero`**: for `g ∈ GL₂(ℝ)` and `u ∈ ℝ^×`,
  `(r(g) Φ)(0, u) = (conj ρ(g) · δ(g))^m` if `u / det g > 0`, and `0` otherwise;
* **`simRepGL_stdSim_sum_restrict'`**: for `V = V₁ ⊕ V₂` and `x ∈ V₁`,
  `r_V(g) Φ_V ((x, 0), u) = (conj ρ(g) δ(g))^{m₂} · r_{V₁}(g) Φ_{V₁} (x, u)`
  — the identity (6.2.1) of Yuan–Zhang at a real place (both sides vanish for `u / det g < 0`).
-/

noncomputable section

namespace ERH.Colmez

open Complex Matrix

open scoped Real ComplexConjugate

/-- An element of `SL₂(ℝ)` with lower left entry `0` is `n(b a) m(a)`. -/
lemma sl2_eq_sl2N_mul_sl2M (g : SpecialLinearGroup (Fin 2) ℝ) (hc : g.1 1 0 = 0)
    (h00 : g.1 0 0 ≠ 0) : g = sl2N (g.1 0 1 * g.1 0 0) * sl2M (Units.mk0 _ h00) := by
  have hdet : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
    rw [← det_fin_two]
    exact g.2
  have h11 : g.1 1 1 = (g.1 0 0)⁻¹ := by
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

namespace RealWeilDatum

variable {ι : Type*} [Fintype ι] (D : RealWeilDatum ι)

/-- `(r(n(x) m(t)) φ)(0) = t^m`. -/
lemma weilRep_sl2N_mul_sl2M_stdGauss_zero (x : ℝ) (t : ℝˣ) :
    (D.weilRep (sl2N x * sl2M t) D.stdGauss).1 0 = ((t : ℝ) : ℂ) ^ D.m := by
  rw [map_mul, mul_apply_eq_comp, weilRep_sl2N, weilRep_sl2M, stdGauss, rM_gvec, map_smul,
    rN_gvec]
  change ((t : ℝ) : ℂ) ^ D.m * D.gauss _ 0 = _
  rw [gauss_zero, mul_one]

/-- `(r(n(x₁) m(t) w n(x₂)) φ)(0) = (t · (-i) / (1 + i x₂))^m`. -/
lemma weilRep_bigCell_stdGauss_zero (x₁ x₂ : ℝ) (t : ℝˣ) :
    (D.weilRep (sl2N x₁ * sl2M t * sl2W * sl2N x₂) D.stdGauss).1 0 =
      (((t : ℝ) : ℂ) * (-I / (1 + I * x₂))) ^ D.m := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [map_mul, map_mul, map_mul]
  simp only [mul_apply_eq_comp]
  rw [weilRep_sl2N, weilRep_sl2M, weilRep_sl2W, weilRep_sl2N, stdGauss, rN_gvec, rW_gvec]
  simp only [map_smul]
  rw [rM_gvec]
  simp only [map_smul]
  rw [rN_gvec]
  change (-(2 * Real.pi * I) / (2 * Real.pi + 2 * Real.pi * I * x₂)) ^ D.m *
    (((t : ℝ) : ℂ) ^ D.m * D.gauss _ 0) = _
  rw [gauss_zero, mul_one, mul_pow, mul_comm]
  congr 2
  rw [show (2 * (Real.pi : ℂ) + 2 * Real.pi * I * x₂) = 2 * Real.pi * (1 + I * x₂) by ring,
    show -(2 * (Real.pi : ℂ) * I) = 2 * Real.pi * -I by ring,
    mul_div_mul_left _ _ (mul_ne_zero two_ne_zero hpi)]

/-- **The value at the origin of the standard Gaussian under `SL₂(ℝ)`**: for `h = (a b; c d)`,
`(r(h) φ)(0) = (d - i c)^{-m}`. -/
theorem weilRep_stdGauss_zero (h : SpecialLinearGroup (Fin 2) ℝ) :
    (D.weilRep h D.stdGauss).1 0 =
      ((((h.1 1 1 : ℝ) : ℂ) - ((h.1 1 0 : ℝ) : ℂ) * I)⁻¹) ^ D.m := by
  have hdet : h.1 0 0 * h.1 1 1 - h.1 0 1 * h.1 1 0 = 1 := by
    rw [← det_fin_two]
    exact h.2
  by_cases hc : h.1 1 0 = 0
  · have h00 : h.1 0 0 ≠ 0 := by
      intro h0
      rw [hc, h0] at hdet
      simp at hdet
    have h11 : h.1 1 1 = (h.1 0 0)⁻¹ := by
      rw [hc, mul_zero, sub_zero] at hdet
      exact eq_inv_of_mul_eq_one_right hdet
    have e := D.weilRep_sl2N_mul_sl2M_stdGauss_zero (h.1 0 1 * h.1 0 0) (Units.mk0 _ h00)
    rw [← sl2_eq_sl2N_mul_sl2M h hc h00] at e
    rw [e, hc, h11]
    congr 1
    simp
  · have e := D.weilRep_bigCell_stdGauss_zero
      (h.1 0 0 * (((Units.mk0 _ hc)⁻¹ : ℝˣ) : ℝ)) (h.1 1 1 * (((Units.mk0 _ hc)⁻¹ : ℝˣ) : ℝ))
      (-(Units.mk0 _ hc)⁻¹)
    rw [← WeilDatum.sl2_eq_bigCell h (Units.mk0 _ hc) rfl] at e
    rw [e]
    congr 1
    have hcC : ((h.1 1 0 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hc
    have hne : ((h.1 1 1 : ℝ) : ℂ) - ((h.1 1 0 : ℝ) : ℂ) * I ≠ 0 := by
      intro h0
      have h1 := congrArg Complex.im h0
      simp at h1
      exact hc h1
    have hne' : (1 : ℂ) + I * ((h.1 1 1 * (h.1 1 0)⁻¹ : ℝ) : ℂ) ≠ 0 := by
      intro h0
      have h1 := congrArg Complex.re h0
      simp at h1
    have hne3 : ((h.1 1 0 : ℝ) : ℂ) + I * ((h.1 1 1 : ℝ) : ℂ) ≠ 0 := by
      intro h0
      have h1 := congrArg Complex.re h0
      simp at h1
      exact hc h1
    simp only [Units.val_neg, Units.val_inv_eq_inv_val, Units.val_mk0]
    refine eq_inv_of_mul_eq_one_left ?_
    push_cast
    have hX : (1 : ℂ) + I * (((h.1 1 1 : ℝ) : ℂ) * (((h.1 1 0 : ℝ) : ℂ))⁻¹) =
        (((h.1 1 0 : ℝ) : ℂ) + I * ((h.1 1 1 : ℝ) : ℂ)) * (((h.1 1 0 : ℝ) : ℂ))⁻¹ := by
      field_simp
    rw [hX]
    field_simp
    linear_combination (-((h.1 1 0 : ℝ) : ℂ)) * I_sq

end RealWeilDatum

/-- `conj ρ(g) · δ(g) = sign(det g) |det g|^{1/2} / (d - i c)` for `g = (a b; c d) ∈ GL₂(ℝ)`. -/
lemma conj_realRho_mul_realDelta (g : GL (Fin 2) ℝ) :
    conj (realRho g.1) * ((realDelta g.1 : ℝ) : ℂ) =
      (if 0 < g.1.det then 1 else -1) * ((√|g.1.det| : ℝ) : ℂ) /
        (((g.1 1 1 : ℝ) : ℂ) - ((g.1 1 0 : ℝ) : ℂ) * I) := by
  have hdet : g.1.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det _).1 g.isUnit |>.ne_zero
  have hrow : 0 < g.1 1 0 ^ 2 + g.1 1 1 ^ 2 := by
    by_contra hcon
    have h0 : g.1 1 0 ^ 2 + g.1 1 1 ^ 2 = 0 := le_antisymm (not_lt.1 hcon) (by positivity)
    have hc : g.1 1 0 = 0 := by nlinarith [sq_nonneg (g.1 1 0), sq_nonneg (g.1 1 1)]
    have hd : g.1 1 1 = 0 := by nlinarith [sq_nonneg (g.1 1 0), sq_nonneg (g.1 1 1)]
    rw [det_fin_two, hc, hd] at hdet
    simp at hdet
  have hR : (√(g.1 1 0 ^ 2 + g.1 1 1 ^ 2) : ℝ) ≠ 0 := (Real.sqrt_pos.2 hrow).ne'
  have hRR : ((√(g.1 1 0 ^ 2 + g.1 1 1 ^ 2) : ℝ) : ℂ) * ((√(g.1 1 0 ^ 2 + g.1 1 1 ^ 2) : ℝ) : ℂ) =
      ((g.1 1 0 : ℝ) : ℂ) ^ 2 + ((g.1 1 1 : ℝ) : ℂ) ^ 2 := by
    rw [← ofReal_mul, Real.mul_self_sqrt hrow.le]
    push_cast
    ring
  have hne : ((g.1 1 1 : ℝ) : ℂ) - ((g.1 1 0 : ℝ) : ℂ) * I ≠ 0 := by
    intro h0
    have h1 := congrArg Complex.re h0
    have h2 := congrArg Complex.im h0
    simp at h1 h2
    rw [h1, h2] at hrow
    simp at hrow
  have hRC : ((√(g.1 1 0 ^ 2 + g.1 1 1 ^ 2) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hR
  have hne2 : ((g.1 1 1 : ℝ) : ℂ) + ((g.1 1 0 : ℝ) : ℂ) * I ≠ 0 := by
    intro h0
    have h1 := congrArg Complex.re h0
    have h2 := congrArg Complex.im h0
    simp at h1 h2
    rw [h1, h2] at hrow
    simp at hrow
  have hfac : (((g.1 1 1 : ℝ) : ℂ) - ((g.1 1 0 : ℝ) : ℂ) * I) *
      (((g.1 1 1 : ℝ) : ℂ) + ((g.1 1 0 : ℝ) : ℂ) * I) =
      ((√(g.1 1 0 ^ 2 + g.1 1 1 ^ 2) : ℝ) : ℂ) * ((√(g.1 1 0 ^ 2 + g.1 1 1 ^ 2) : ℝ) : ℂ) := by
    rw [hRR]
    linear_combination (-(((g.1 1 0 : ℝ) : ℂ) ^ 2)) * I_sq
  have hsgn : conj (if 0 < g.1.det then (1 : ℂ) else -1) = if 0 < g.1.det then (1 : ℂ) else -1 := by
    split_ifs <;> simp
  unfold realRho realDelta
  rw [map_div₀, map_mul, hsgn, map_sub, map_mul, conj_ofReal, conj_ofReal, conj_ofReal, conj_I,
    ofReal_div]
  calc (if 0 < g.1.det then (1 : ℂ) else -1) * (((g.1 1 1 : ℝ) : ℂ) - ((g.1 1 0 : ℝ) : ℂ) * -I) /
        ((√(g.1 1 0 ^ 2 + g.1 1 1 ^ 2) : ℝ) : ℂ) *
        (((√|g.1.det| : ℝ) : ℂ) / ((√(g.1 1 0 ^ 2 + g.1 1 1 ^ 2) : ℝ) : ℂ))
      = (if 0 < g.1.det then (1 : ℂ) else -1) * ((√|g.1.det| : ℝ) : ℂ) *
          (((g.1 1 1 : ℝ) : ℂ) + ((g.1 1 0 : ℝ) : ℂ) * I) /
          (((√(g.1 1 0 ^ 2 + g.1 1 1 ^ 2) : ℝ) : ℂ) * ((√(g.1 1 0 ^ 2 + g.1 1 1 ^ 2) : ℝ) : ℂ)) := by
        field_simp
        ring
    _ = (if 0 < g.1.det then (1 : ℂ) else -1) * ((√|g.1.det| : ℝ) : ℂ) /
          (((g.1 1 1 : ℝ) : ℂ) - ((g.1 1 0 : ℝ) : ℂ) * I) := by
        rw [← hfac]
        field_simp

namespace RealWeilDatum

variable {ι : Type} [Fintype ι] (D : RealWeilDatum ι)

/-- **The value at the origin of the standard function under `GL₂(ℝ)`**:
`(r(g) Φ)(0, u) = (conj ρ(g) δ(g))^m` if `u / det g > 0`, and `0` otherwise. -/
theorem simRepGL_stdSim_zero (g : GL (Fin 2) ℝ) (u : ℝˣ) :
    (D.simRepGL g D.stdSim : (ι → ℝ) × ℝˣ → ℂ) (0, u) =
      if 0 < ((((GeneralLinearGroup.det g)⁻¹ * u : ℝˣ)) : ℝ)
      then (conj (realRho g.1) * ((realDelta g.1 : ℝ) : ℂ)) ^ D.m else 0 := by
  by_cases hpos : 0 < ((((GeneralLinearGroup.det g)⁻¹ * u : ℝˣ)) : ℝ)
  · rw [ite_eq_left hpos, D.simRepGL_stdSim_zero_of_pos g hpos, weilRep_stdGauss_zero,
      gl2NormSL_one_zero, gl2NormSL_one_one, conj_realRho_mul_realDelta, simScalar_eq_pow,
      ← mul_pow]
    congr 1
    have hdet : g.1.det = ((GeneralLinearGroup.det g : ℝˣ) : ℝ) := by
      rw [GeneralLinearGroup.val_det_apply]
    have hd0 : ((GeneralLinearGroup.det g : ℝˣ) : ℝ) ≠ 0 := Units.ne_zero _
    have hne : ((g.1 1 1 : ℝ) : ℂ) - ((g.1 1 0 : ℝ) : ℂ) * I ≠ 0 := by
      intro h0
      have h1 := congrArg Complex.re h0
      have h2 := congrArg Complex.im h0
      simp at h1 h2
      have h3 : g.1.det = 0 := by rw [det_fin_two, h1, h2]; ring
      rw [hdet] at h3
      exact hd0 h3
    rw [hdet, Units.val_inv_eq_inv_val]
    have habs : (|((GeneralLinearGroup.det g : ℝˣ) : ℝ)| ^ (-(1 / 2 : ℝ)) : ℝ) =
        (√|((GeneralLinearGroup.det g : ℝˣ) : ℝ)|)⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (abs_nonneg _)]
    rw [habs]
    obtain ⟨a, ha⟩ : ∃ a : ℝ, a = ((GeneralLinearGroup.det g : ℝˣ) : ℝ) := ⟨_, rfl⟩
    rw [← ha] at hd0 ⊢
    have hs : (0 : ℝ) < √|a| := Real.sqrt_pos.2 (abs_pos.2 hd0)
    have hsC : ((√|a| : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    have haC : (a : ℂ) ≠ 0 := by exact_mod_cast hd0
    have hsq : ((√|a| : ℝ) : ℂ) * ((√|a| : ℝ) : ℂ) = ((|a| : ℝ) : ℂ) := by
      rw [← ofReal_mul, Real.mul_self_sqrt (abs_nonneg _)]
    have key : (((g.1 1 1 * a⁻¹ : ℝ) : ℂ) - ((a⁻¹ * g.1 1 0 : ℝ) : ℂ) * I)⁻¹ =
        (a : ℂ) / (((g.1 1 1 : ℝ) : ℂ) - ((g.1 1 0 : ℝ) : ℂ) * I) := by
      push_cast
      field_simp
    rw [key]
    push_cast
    by_cases hap : 0 < a
    · rw [ite_eq_left hap, abs_of_pos hap] at *
      field_simp
      rw [pow_two, hsq]
    · have han : a < 0 := lt_of_le_of_ne (not_lt.1 hap) hd0
      rw [ite_eq_right hap, abs_of_neg han] at *
      field_simp
      rw [pow_two, hsq]
      push_cast
      ring
  · have hneg : ((((GeneralLinearGroup.det g)⁻¹ * u : ℝˣ)) : ℝ) < 0 :=
      lt_of_le_of_ne (not_lt.1 hpos) (Units.ne_zero _)
    rw [ite_eq_right hpos, D.simRepGL_stdSim_zero_of_neg g hneg]

end RealWeilDatum

namespace RealWeilDatum

variable {ι ι' : Type} [Fintype ι] [Fintype ι'] (D : RealWeilDatum ι) (D' : RealWeilDatum ι')

/-- **Yuan–Zhang (6.2.1) at a real place**: for `V = V₁ ⊕ V₂`, `g ∈ GL₂(ℝ)`, `x ∈ V₁` and
`u ∈ ℝ^×`, `r_V(g) Φ_V ((x, 0), u) = (conj ρ(g) δ(g))^{m₂} · r_{V₁}(g) Φ_{V₁} (x, u)`. -/
theorem simRepGL_stdSim_sum_restrict' (g : GL (Fin 2) ℝ) (x : ι → ℝ) (u : ℝˣ) :
    ((D.sum D').simRepGL g (D.sum D').stdSim : (ι ⊕ ι' → ℝ) × ℝˣ → ℂ) (Sum.elim x 0, u) =
      (conj (realRho g.1) * ((realDelta g.1 : ℝ) : ℂ)) ^ D'.m *
        (D.simRepGL g D.stdSim : (ι → ℝ) × ℝˣ → ℂ) (x, u) := by
  rw [simRepGL_stdSim_sum_restrict, D'.simRepGL_stdSim_zero]
  by_cases hpos : 0 < ((((GeneralLinearGroup.det g)⁻¹ * u : ℝˣ)) : ℝ)
  · rw [ite_eq_left hpos]
  · obtain ⟨c, A, h⟩ := exists_simRepGL_stdSim g u
    rw [ite_eq_right hpos, h D, ite_eq_right hpos, zero_mul, mul_zero]

end RealWeilDatum

end ERH.Colmez
