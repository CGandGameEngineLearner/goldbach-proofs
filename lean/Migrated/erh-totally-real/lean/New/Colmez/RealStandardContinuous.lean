import New.Colmez.RealWeilExplicit

/-!
# The standard function at a real place under `GL₂(ℝ)`: explicit formula and continuity

For a positive definite form `q` of dimension `2m`, the standard function
`Φ(x, u) = e^{-2π u q(x)} 1_{u > 0}` and `g ∈ GL₂(ℝ)`, `u ∈ ℝ^×`:

`r(g) Φ (x, u) = c(g, u)^m · e^{2πi A(g, u) q(x)}` if `u / det g > 0`, and `0` otherwise
(`simRepGL_stdSim_explicit`), where `c = stdC g u` and `A = stdA g u` are explicit rational
expressions in the entries of `g` and `|det g|^{1/2}`, with `Im A > 0`. Consequences:

* `continuous_simRepGL_stdSim`: `g ↦ r(g) Φ (x, u)` is continuous on `GL₂(ℝ)`;
* `exists_bound_simRepGL_stdSim`: near every `g₀` there is a Gaussian bound
  `|r(g) Φ (x, u)| ≤ C^m e^{-t q(x)}` with `C`, `t > 0` independent of `g`, `x` and of the form.

Consumer: the continuity of the theta series on `GL₂(𝔸)` (`ThetaContinuous.lean`).
-/

noncomputable section

namespace ERH.Colmez

open Complex Matrix Topology Filter

open scoped Real

namespace RealWeilDatum

/-- The point `i / |det g|` of the upper half plane. -/
def stdTau (g : GL (Fin 2) ℝ) : ℂ := I / ((|g.1.det| : ℝ) : ℂ)

lemma det_ne_zero_of_GL (g : GL (Fin 2) ℝ) : g.1.det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero

lemma stdTau_im (g : GL (Fin 2) ℝ) : (stdTau g).im = |g.1.det|⁻¹ := by
  have h : stdTau g = ((|g.1.det|⁻¹ : ℝ) : ℂ) * I := by
    unfold stdTau
    push_cast
    rw [div_eq_mul_inv, mul_comm]
  rw [h, im_ofReal_mul, I_im, mul_one]

lemma stdTau_im_pos (g : GL (Fin 2) ℝ) : 0 < (stdTau g).im := by
  rw [stdTau_im]
  exact inv_pos.2 (abs_pos.2 (det_ne_zero_of_GL g))

/-- The element of `SL₂(ℝ)` acting on the slice at `u`. -/
def stdH (g : GL (Fin 2) ℝ) (u : ℝˣ) : SpecialLinearGroup (Fin 2) ℝ :=
  sl2ConjD (sgnU u) (gl2ToSL g)

/-- The scalar `c(g, u)`: `|det g|^{-1/2} / J`. -/
def stdC (g : GL (Fin 2) ℝ) (u : ℝˣ) : ℂ :=
  ((|g.1.det| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (autJ (stdH g u) (stdTau g))⁻¹

/-- The parameter `A(g, u)` of the Gaussian `e^{2πi A q}`. -/
def stdA (g : GL (Fin 2) ℝ) (u : ℝˣ) : ℂ :=
  ((|(u : ℝ)| : ℝ) : ℂ) * autAct (stdH g u) (stdTau g)

lemma stdA_im_pos (g : GL (Fin 2) ℝ) (u : ℝˣ) : 0 < (stdA g u).im := by
  unfold stdA
  rw [im_ofReal_mul]
  exact mul_pos (abs_pos.2 u.ne_zero) (autAct_im_pos _ (stdTau_im_pos g))

variable {ι : Type} [Fintype ι] (D : RealWeilDatum ι)

/-- **The standard function under `GL₂(ℝ)`, explicitly**:
`r(g) Φ (x, u) = c(g, u)^m e^{2πi A(g, u) q(x)}` if `u / det g > 0`, and `0` otherwise. -/
theorem simRepGL_stdSim_explicit (g : GL (Fin 2) ℝ) (u : ℝˣ) (x : ι → ℝ) :
    (D.simRepGL g D.stdSim : (ι → ℝ) × ℝˣ → ℂ) (x, u) =
      if 0 < ((((GeneralLinearGroup.det g)⁻¹ * u : ℝˣ)) : ℝ)
      then stdC g u ^ D.m * D.gauss (-(2 * Real.pi * I) * stdA g u) x else 0 := by
  obtain ⟨v, hv⟩ : ∃ v : ℝˣ, v = (GeneralLinearGroup.det g)⁻¹ * u := ⟨_, rfl⟩
  have hdet : ((GeneralLinearGroup.det g : ℝˣ) : ℝ) = g.1.det := GeneralLinearGroup.val_det_apply g
  rw [← hv]
  by_cases hpos : 0 < (v : ℝ)
  · have hα : 0 < ((((absU v : ℝˣ) : ℝ) : ℂ) * (2 * Real.pi)).re :=
      re_pos_dil (absU_pos v) re_two_pi_pos
    have hτ := stdTau_im_pos g
    rw [ite_eq_left hpos, simRepGL_apply]
    change (D.realScaleRep u (gl2ToSL g)
      (D.slice (D.RD (GeneralLinearGroup.det g) D.stdSim) u) : (ι → ℝ) → ℂ) x = _
    rw [slice_RD, map_smul, ← hv, slice_stdSim_of_pos D hpos, stdSlice_eq_gvec]
    have hpar : ((((absU u : ℝˣ) : ℝ)⁻¹ : ℝ) : ℂ) * ((((absU v : ℝˣ) : ℝ) : ℂ) * (2 * Real.pi)) =
        -(2 * Real.pi * I) * stdTau g := by
      have habs : ((absU v : ℝˣ) : ℝ) = |g.1.det|⁻¹ * ((absU u : ℝˣ) : ℝ) := by
        rw [hv]
        change |((((GeneralLinearGroup.det g)⁻¹ * u : ℝˣ)) : ℝ)| = |g.1.det|⁻¹ * |(u : ℝ)|
        rw [Units.val_mul, Units.val_inv_eq_inv_val, hdet, abs_mul, abs_inv]
      have hu0 : (((absU u : ℝˣ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (absU_pos u).ne'
      have hd0 : ((|g.1.det| : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (abs_pos.2 (det_ne_zero_of_GL g)).ne'
      have hI : -(2 * Real.pi * I) * (I / ((|g.1.det| : ℝ) : ℂ)) =
          2 * Real.pi / ((|g.1.det| : ℝ) : ℂ) := by
        rw [neg_mul, mul_div_assoc', mul_assoc, I_mul_I]
        ring
      rw [habs, stdTau, hI]
      push_cast
      field_simp
    have key : D.realScaleRep u (gl2ToSL g)
        (D.gvec ((((absU v : ℝˣ) : ℝ) : ℂ) * (2 * Real.pi)) hα) =
        ((autJ (stdH g u) (stdTau g))⁻¹) ^ D.m •
          D.gvec (-(2 * Real.pi * I) * stdA g u) (re_tau_pos (stdA_im_pos g u)) := by
      change D.rDil ((absU u : ℝˣ) : ℝ) (absU_pos u)
        (D.weilRep (sl2ConjD (sgnU u) (gl2ToSL g))
          (D.rDil ((absU u : ℝˣ) : ℝ)⁻¹ (inv_pos.2 (absU_pos u))
            (D.gvec ((((absU v : ℝˣ) : ℝ) : ℂ) * (2 * Real.pi)) hα))) = _
      rw [rDil_gvec, D.gvec_congr (h₂ := re_tau_pos hτ) hpar]
      have hexp := weilRep_tauGauss (sl2ConjD (sgnU u) (gl2ToSL g)) (stdTau g) hτ D
      rw [hexp, map_smul, rDil_gvec]
      refine D.smul_gvec_congr rfl ?_
      unfold stdA stdH
      change ((|(u : ℝ)| : ℝ) : ℂ) * _ = _
      ring
    rw [key, smul_smul, simScalar_eq_pow, ← mul_pow, hdet]
    rfl
  · have hneg : (v : ℝ) < 0 := lt_of_le_of_ne (not_lt.1 hpos) v.ne_zero
    rw [ite_eq_right hpos, simRepGL_apply]
    change (D.realScaleRep u (gl2ToSL g)
      (D.slice (D.RD (GeneralLinearGroup.det g) D.stdSim) u) : (ι → ℝ) → ℂ) x = _
    rw [slice_RD, ← hv, slice_stdSim_of_neg D hneg, smul_zero, map_zero]
    rfl

/-! ### Continuity in `g` -/

omit [Fintype ι] in
lemma continuous_entry (i j : Fin 2) : Continuous fun g : GL (Fin 2) ℝ ↦ g.1 i j :=
  Continuous.matrix_elem Units.continuous_val i j

omit [Fintype ι] in
lemma continuous_det_GL : Continuous fun g : GL (Fin 2) ℝ ↦ g.1.det :=
  Continuous.matrix_det Units.continuous_val

omit [Fintype ι] in
lemma continuous_stdTau : Continuous stdTau :=
  continuous_const.div (continuous_ofReal.comp continuous_det_GL.abs) fun g ↦ by
    exact_mod_cast (abs_pos.2 (det_ne_zero_of_GL g)).ne'

omit [Fintype ι] in
lemma continuous_autJ_stdH (u : ℝˣ) : Continuous fun g ↦ autJ (stdH g u) (stdTau g) := by
  have h : (fun g ↦ autJ (stdH g u) (stdTau g)) = fun g : GL (Fin 2) ℝ ↦
      ((g.1 1 1 * (g.1.det)⁻¹ : ℝ) : ℂ) - ((((sgnU u : ℝˣ) : ℝ) * g.1 1 0 : ℝ) : ℂ) * stdTau g :=
    funext fun g ↦ by
      unfold autJ stdH
      rw [sl2ConjD_apply, sl2ConjDFun_11, sl2ConjDFun_10, gl2ToSL_11, gl2ToSL_10,
        Units.val_inv_eq_inv_val, GeneralLinearGroup.val_det_apply]
  rw [h]
  exact (continuous_ofReal.comp ((continuous_entry 1 1).mul
    (continuous_det_GL.inv₀ det_ne_zero_of_GL))).sub
    ((continuous_ofReal.comp (continuous_const.mul (continuous_entry 1 0))).mul continuous_stdTau)

omit [Fintype ι] in
lemma continuous_stdC (u : ℝˣ) : Continuous fun g ↦ stdC g u := by
  unfold stdC
  refine (continuous_ofReal.comp (continuous_det_GL.abs.rpow_const fun g ↦
    Or.inl (abs_pos.2 (det_ne_zero_of_GL g)).ne')).mul
    ((continuous_autJ_stdH u).inv₀ fun g ↦ autJ_ne_zero _ (stdTau_im_pos g))

omit [Fintype ι] in
lemma continuous_stdA (u : ℝˣ) : Continuous fun g ↦ stdA g u := by
  have h : (fun g ↦ stdA g u) = fun g : GL (Fin 2) ℝ ↦
      ((|(u : ℝ)| : ℝ) : ℂ) * ((((g.1 0 0 : ℝ) : ℂ) * stdTau g -
        (((((sgnU u)⁻¹ : ℝˣ) : ℝ) * (g.1 0 1 * (g.1.det)⁻¹) : ℝ) : ℂ)) /
          autJ (stdH g u) (stdTau g)) :=
    funext fun g ↦ by
      have h00 : (stdH g u).1 0 0 = g.1 0 0 := by
        unfold stdH
        rw [sl2ConjD_apply, sl2ConjDFun_00, gl2ToSL_00]
      have h01 : (stdH g u).1 0 1 = (((sgnU u)⁻¹ : ℝˣ) : ℝ) * (g.1 0 1 * (g.1.det)⁻¹) := by
        unfold stdH
        have hd : (((GeneralLinearGroup.det g)⁻¹ : ℝˣ) : ℝ) = (g.1.det)⁻¹ := by
          rw [Units.val_inv_eq_inv_val, GeneralLinearGroup.val_det_apply]
        rw [sl2ConjD_apply, sl2ConjDFun_01, gl2ToSL_01, hd]
      unfold stdA autAct
      rw [h00, h01]
  rw [h]
  exact continuous_const.mul ((((continuous_ofReal.comp (continuous_entry 0 0)).mul
    continuous_stdTau).sub (continuous_ofReal.comp (continuous_const.mul
      ((continuous_entry 0 1).mul (continuous_det_GL.inv₀ det_ne_zero_of_GL))))).div
    (continuous_autJ_stdH u) fun g ↦ autJ_ne_zero _ (stdTau_im_pos g))

omit [Fintype ι] in
lemma continuous_detInv_mul (u : ℝˣ) :
    Continuous fun g : GL (Fin 2) ℝ ↦ ((((GeneralLinearGroup.det g)⁻¹ * u : ℝˣ)) : ℝ) := by
  have h : (fun g : GL (Fin 2) ℝ ↦ ((((GeneralLinearGroup.det g)⁻¹ * u : ℝˣ)) : ℝ)) =
      fun g ↦ (g.1.det)⁻¹ * (u : ℝ) := funext fun g ↦ by
    rw [Units.val_mul, Units.val_inv_eq_inv_val, GeneralLinearGroup.val_det_apply]
  rw [h]
  exact (continuous_det_GL.inv₀ det_ne_zero_of_GL).mul continuous_const

lemma q_nonneg (x : ι → ℝ) : 0 ≤ D.q x :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (D.pos i).le (sq_nonneg _)

lemma norm_gauss (a : ℂ) (x : ι → ℝ) : ‖D.gauss a x‖ = Real.exp (-a.re * D.q x) := by
  unfold gauss
  rw [Complex.norm_exp]
  congr 1
  simp [mul_re]

lemma re_tau (A : ℂ) : (-(2 * Real.pi * I) * A).re = 2 * Real.pi * A.im := by
  simp [mul_re, mul_im]

/-- **`g ↦ r(g) Φ (x, u)` is continuous on `GL₂(ℝ)`** (standard function `Φ`). -/
theorem continuous_simRepGL_stdSim (x : ι → ℝ) (u : ℝˣ) :
    Continuous fun g : GL (Fin 2) ℝ ↦
      (D.simRepGL g D.stdSim : (ι → ℝ) × ℝˣ → ℂ) (x, u) := by
  have hmain : Continuous fun g : GL (Fin 2) ℝ ↦
      stdC g u ^ D.m * D.gauss (-(2 * Real.pi * I) * stdA g u) x := by
    unfold gauss
    exact ((continuous_stdC u).pow _).mul
      (((continuous_const.mul (continuous_stdA u)).neg.mul continuous_const).cexp)
  refine continuous_iff_continuousAt.2 fun g₀ ↦ ?_
  have hs := (continuous_detInv_mul u).continuousAt (x := g₀)
  by_cases hpos : 0 < ((((GeneralLinearGroup.det g₀)⁻¹ * u : ℝˣ)) : ℝ)
  · refine hmain.continuousAt.congr ?_
    filter_upwards [hs.eventually (lt_mem_nhds hpos)] with g hg
    rw [D.simRepGL_stdSim_explicit g u x, ite_eq_left hg]
  · have hneg : ((((GeneralLinearGroup.det g₀)⁻¹ * u : ℝˣ)) : ℝ) < 0 :=
      lt_of_le_of_ne (not_lt.1 hpos) (Units.ne_zero _)
    refine (continuousAt_const (y := (0 : ℂ))).congr ?_
    filter_upwards [hs.eventually (gt_mem_nhds hneg)] with g hg
    rw [D.simRepGL_stdSim_explicit g u x, ite_eq_right (not_lt.2 hg.le)]

end RealWeilDatum

/-- **A Gaussian bound for `r(g) Φ (x, u)`, uniform for `g` near `g₀`**: there are `t > 0` and
`C` with `|r(g) Φ (x, u)| ≤ C^m e^{-t q(x)}` for all `g` in a neighbourhood of `g₀`, all `x`, and
all positive definite forms `q` (of dimension `2m`). -/
theorem RealWeilDatum.exists_bound_simRepGL_stdSim (g₀ : GL (Fin 2) ℝ) (u : ℝˣ) :
    ∃ t C : ℝ, 0 < t ∧ 0 ≤ C ∧ ∀ᶠ g in 𝓝 g₀, ∀ {ι : Type} [Fintype ι] (D : RealWeilDatum ι)
      (x : ι → ℝ), ‖(D.simRepGL g D.stdSim : (ι → ℝ) × ℝˣ → ℂ) (x, u)‖ ≤
        C ^ D.m * Real.exp (-t * D.q x) := by
  have hA := RealWeilDatum.stdA_im_pos g₀ u
  refine ⟨Real.pi * (RealWeilDatum.stdA g₀ u).im, ‖RealWeilDatum.stdC g₀ u‖ + 1,
    mul_pos Real.pi_pos hA, by positivity, ?_⟩
  have h1 : ∀ᶠ g in 𝓝 g₀, ‖RealWeilDatum.stdC g u‖ < ‖RealWeilDatum.stdC g₀ u‖ + 1 :=
    (RealWeilDatum.continuous_stdC u).norm.continuousAt.eventually
      (gt_mem_nhds (lt_add_one _))
  have h2 : ∀ᶠ g in 𝓝 g₀, (RealWeilDatum.stdA g₀ u).im / 2 < (RealWeilDatum.stdA g u).im :=
    (Complex.continuous_im.comp (RealWeilDatum.continuous_stdA u)).continuousAt.eventually
      (lt_mem_nhds (half_lt_self hA))
  filter_upwards [h1, h2] with g hg1 hg2
  intro ι _ D x
  rw [D.simRepGL_stdSim_explicit g u x]
  by_cases hpos : 0 < ((((GeneralLinearGroup.det g)⁻¹ * u : ℝˣ)) : ℝ)
  · rw [ite_eq_left hpos, norm_mul, norm_pow, D.norm_gauss, RealWeilDatum.re_tau]
    refine mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hg1.le _) ?_ (Real.exp_pos _).le
      (by positivity)
    refine Real.exp_le_exp.2 ?_
    have hq := D.q_nonneg x
    have hπ := Real.pi_pos
    nlinarith [mul_nonneg hq hπ.le, mul_nonneg (mul_nonneg hq hπ.le)
      (sub_nonneg.2 hg2.le)]
  · rw [ite_eq_right hpos, norm_zero]
    positivity


end ERH.Colmez
