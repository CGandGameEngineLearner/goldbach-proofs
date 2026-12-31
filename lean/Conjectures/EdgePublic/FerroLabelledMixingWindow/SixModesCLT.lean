import Conjectures.EdgePublic.FerroLabelledMixingWindow.SixModesVar

namespace FerroPermCmp

open Finset BigOperators

section ComplexTaylorAndODE

private lemma cos_taylor_bound (θ : ℝ) :
    |Real.cos θ - 1 + θ ^ 2 / 2| ≤ |θ| ^ 3 / 6 := by
  have hnonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ Real.cos x - 1 + x ^ 2 / 2 ∧
      Real.cos x - 1 + x ^ 2 / 2 ≤ x ^ 3 / 6 := by
    intro x hx
    have h1_mono : MonotoneOn (fun t : ℝ => t - Real.sin t) (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact (continuous_id.sub Real.continuous_sin).continuousOn
      · exact (differentiable_id.sub Real.differentiable_sin).differentiableOn
      · intro t _
        have hd : HasDerivAt (fun s : ℝ => s - Real.sin s) (1 - Real.cos t) t :=
          (hasDerivAt_id t).sub (Real.hasDerivAt_sin t)
        rw [hd.deriv]; linarith [Real.cos_le_one t]
    have h1_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ t - Real.sin t := fun t ht => by
      have := h1_mono (Set.mem_Ici.mpr le_rfl) ht ht
      simpa using this
    have h2_mono : MonotoneOn (fun t : ℝ => Real.cos t - 1 + t ^ 2 / 2) (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact ((Real.continuous_cos.sub continuous_const).add ((continuous_pow 2).div_const 2)).continuousOn
      · exact ((Real.differentiable_cos.sub (differentiable_const 1)).add
          ((differentiable_pow 2).div_const 2)).differentiableOn
      · intro t ht
        have hd : HasDerivAt (fun s : ℝ => Real.cos s - 1 + s ^ 2 / 2) (-Real.sin t + t) t := by
          have h1 := (Real.hasDerivAt_cos t).sub (hasDerivAt_const t (1 : ℝ))
          have h2 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) (2 * t ^ 1 / 2) t :=
            (hasDerivAt_pow 2 t).div_const 2
          convert h1.add h2 using 1; ring
        rw [hd.deriv]
        have := h1_nn t (Set.mem_Ici.mp (interior_subset ht))
        linarith
    have hlow : 0 ≤ Real.cos x - 1 + x ^ 2 / 2 := by
      have := h2_mono (Set.mem_Ici.mpr le_rfl) hx hx
      simpa using this
    have h3_mono : MonotoneOn (fun t : ℝ => t + Real.cos t - 1) (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact ((continuous_id.add Real.continuous_cos).sub continuous_const).continuousOn
      · exact ((differentiable_id.add Real.differentiable_cos).sub (differentiable_const 1)).differentiableOn
      · intro t _
        have hd : HasDerivAt (fun s : ℝ => s + Real.cos s - 1) (1 + -Real.sin t) t :=
          ((hasDerivAt_id t).add (Real.hasDerivAt_cos t)).sub_const 1
        rw [hd.deriv]; linarith [Real.sin_le_one t]
    have h3_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ t + Real.cos t - 1 := fun t ht => by
      have := h3_mono (Set.mem_Ici.mpr le_rfl) ht ht
      simpa using this
    have h4_mono : MonotoneOn (fun t : ℝ => t ^ 2 / 2 + Real.sin t - t) (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact (((continuous_pow 2).div_const 2).add Real.continuous_sin |>.sub continuous_id).continuousOn
      · exact (((differentiable_pow 2).div_const 2).add Real.differentiable_sin |>.sub differentiable_id).differentiableOn
      · intro t ht
        have hd : HasDerivAt (fun s : ℝ => s ^ 2 / 2 + Real.sin s - s) (t + Real.cos t - 1) t := by
          have h1 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) (2 * t ^ 1 / 2) t :=
            (hasDerivAt_pow 2 t).div_const 2
          have h12 : HasDerivAt (fun s : ℝ => s ^ 2 / 2 + Real.sin s) (2 * t ^ 1 / 2 + Real.cos t) t :=
            h1.add (Real.hasDerivAt_sin t)
          have h123 : HasDerivAt (fun s : ℝ => s ^ 2 / 2 + Real.sin s - s) (2 * t ^ 1 / 2 + Real.cos t - 1) t :=
            h12.sub (hasDerivAt_id t)
          convert h123 using 1; ring
        rw [hd.deriv]
        exact h3_nn t (Set.mem_Ici.mp (interior_subset ht))
    have h4_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ t ^ 2 / 2 + Real.sin t - t := fun t ht => by
      have := h4_mono (Set.mem_Ici.mpr le_rfl) ht ht
      simpa using this
    have h5_mono : MonotoneOn (fun t : ℝ => t ^ 3 / 6 - (Real.cos t - 1 + t ^ 2 / 2)) (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact (((continuous_pow 3).div_const 6).sub
          ((Real.continuous_cos.sub continuous_const).add ((continuous_pow 2).div_const 2))).continuousOn
      · exact (((differentiable_pow 3).div_const 6).sub
          ((Real.differentiable_cos.sub (differentiable_const 1)).add
            ((differentiable_pow 2).div_const 2))).differentiableOn
      · intro t ht
        have hd : HasDerivAt (fun s : ℝ => s ^ 3 / 6 - (Real.cos s - 1 + s ^ 2 / 2))
            (t ^ 2 / 2 + Real.sin t - t) t := by
          have h1 : HasDerivAt (fun s : ℝ => s ^ 3 / 6) (3 * t ^ 2 / 6) t :=
            (hasDerivAt_pow 3 t).div_const 6
          have h2 : HasDerivAt (fun s : ℝ => Real.cos s - 1 + s ^ 2 / 2) (-Real.sin t + t) t := by
            have ha := (Real.hasDerivAt_cos t).sub (hasDerivAt_const t (1 : ℝ))
            have hb : HasDerivAt (fun s : ℝ => s ^ 2 / 2) (2 * t ^ 1 / 2) t :=
              (hasDerivAt_pow 2 t).div_const 2
            convert ha.add hb using 1; ring
          convert h1.sub h2 using 1; ring
        rw [hd.deriv]
        exact h4_nn t (Set.mem_Ici.mp (interior_subset ht))
    have hup : 0 ≤ x ^ 3 / 6 - (Real.cos x - 1 + x ^ 2 / 2) := by
      have := h5_mono (Set.mem_Ici.mpr le_rfl) hx hx
      simpa using this
    exact ⟨hlow, by linarith⟩
  have h := hnonneg |θ| (abs_nonneg θ)
  rw [Real.cos_abs, sq_abs] at h
  rw [abs_of_nonneg h.1]
  exact h.2

private lemma sin_taylor_bound (θ : ℝ) :
    |Real.sin θ - θ| ≤ |θ| ^ 3 / 6 := by
  have hnonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ x - Real.sin x ∧ x - Real.sin x ≤ x ^ 3 / 6 := by
    intro x hx
    have h1_mono : MonotoneOn (fun t : ℝ => t - Real.sin t) (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact (continuous_id.sub Real.continuous_sin).continuousOn
      · exact (differentiable_id.sub Real.differentiable_sin).differentiableOn
      · intro t _
        have hd : HasDerivAt (fun s : ℝ => s - Real.sin s) (1 - Real.cos t) t :=
          (hasDerivAt_id t).sub (Real.hasDerivAt_sin t)
        rw [hd.deriv]; linarith [Real.cos_le_one t]
    have hlow : 0 ≤ x - Real.sin x := by
      have := h1_mono (Set.mem_Ici.mpr le_rfl) hx hx
      simpa using this
    have h2_mono : MonotoneOn (fun t : ℝ => t ^ 3 / 6 - (t - Real.sin t)) (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact (((continuous_pow 3).div_const 6).sub (continuous_id.sub Real.continuous_sin)).continuousOn
      · exact (((differentiable_pow 3).div_const 6).sub (differentiable_id.sub Real.differentiable_sin)).differentiableOn
      · intro t ht
        have hd : HasDerivAt (fun s : ℝ => s ^ 3 / 6 - (s - Real.sin s))
            (Real.cos t - 1 + t ^ 2 / 2) t := by
          have h1 : HasDerivAt (fun s : ℝ => s ^ 3 / 6) (3 * t ^ 2 / 6) t :=
            (hasDerivAt_pow 3 t).div_const 6
          have h2 : HasDerivAt (fun s : ℝ => s - Real.sin s) (1 - Real.cos t) t :=
            (hasDerivAt_id t).sub (Real.hasDerivAt_sin t)
          convert h1.sub h2 using 1; ring
        rw [hd.deriv]
        have hcb := cos_taylor_bound t
        have ht_nn : 0 ≤ t := Set.mem_Ici.mp (interior_subset ht)
        have h2m : MonotoneOn (fun s : ℝ => Real.cos s - 1 + s ^ 2 / 2) (Set.Ici 0) := by
          apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
          · exact ((Real.continuous_cos.sub continuous_const).add ((continuous_pow 2).div_const 2)).continuousOn
          · exact ((Real.differentiable_cos.sub (differentiable_const 1)).add
              ((differentiable_pow 2).div_const 2)).differentiableOn
          · intro s hs
            have hd2 : HasDerivAt (fun r : ℝ => Real.cos r - 1 + r ^ 2 / 2) (s - Real.sin s) s := by
              have ha := (Real.hasDerivAt_cos s).sub (hasDerivAt_const s (1 : ℝ))
              have hb : HasDerivAt (fun r : ℝ => r ^ 2 / 2) (2 * s ^ 1 / 2) s :=
                (hasDerivAt_pow 2 s).div_const 2
              convert ha.add hb using 1; ring
            rw [hd2.deriv]
            have := h1_mono (Set.mem_Ici.mpr le_rfl) (interior_subset hs) (interior_subset hs)
            simpa using this
        have := h2m (Set.mem_Ici.mpr le_rfl) ht_nn ht_nn
        simpa using this
    have hup : 0 ≤ x ^ 3 / 6 - (x - Real.sin x) := by
      have := h2_mono (Set.mem_Ici.mpr le_rfl) hx hx
      simpa using this
    exact ⟨hlow, by linarith⟩
  rcases le_total 0 θ with hθ | hθ
  · have h := hnonneg θ hθ
    rw [abs_sub_comm, abs_of_nonneg h.1, abs_of_nonneg hθ]
    exact h.2
  · have h := hnonneg (-θ) (by linarith)
    rw [Real.sin_neg] at h
    have heq : Real.sin θ - θ = -θ - -Real.sin θ := by ring
    rw [heq, abs_of_nonneg h.1, abs_of_nonpos hθ]
    exact h.2

lemma norm_exp_I_sub_quad_le (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1 - (θ : ℂ) * Complex.I + ((θ ^ 2 / 2 : ℝ) : ℂ)‖ ≤
      |θ| ^ 3 / 3 := by
  set z : ℂ := Complex.exp ((θ : ℂ) * Complex.I) - 1 - (θ : ℂ) * Complex.I + ((θ ^ 2 / 2 : ℝ) : ℂ)
  have hre : z.re = Real.cos θ - 1 + θ ^ 2 / 2 := by
    dsimp only [z]
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.one_re, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
  have him : z.im = Real.sin θ - θ := by
    dsimp only [z]
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.one_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add]
  have hle : ‖z‖ ≤ |z.re| + |z.im| := by
    have hsq : ‖z‖ ^ 2 ≤ (|z.re| + |z.im|) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      nlinarith [abs_nonneg z.re, abs_nonneg z.im, sq_abs z.re, sq_abs z.im]
    nlinarith [norm_nonneg z, abs_nonneg z.re, abs_nonneg z.im]
  rw [hre, him] at hle
  linarith [cos_taylor_bound θ, sin_taylor_bound θ]

lemma norm_exp_I_sub_one_le (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ |θ| := by
  have hsq : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 = 2 * (1 - Real.cos θ) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.one_re,
      Complex.sub_im, Complex.add_im, Complex.mul_im, zero_add, Complex.one_im, sub_zero]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have h1 := one_sub_cos_le_half_sq θ
  have hle : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 ≤ |θ| ^ 2 := by
    rw [hsq, sq_abs]; linarith
  nlinarith [norm_nonneg (Complex.exp ((θ : ℂ) * Complex.I) - 1), abs_nonneg θ]

private lemma charfun_ode_sym_gen (l : ℕ) (ps : ESpace (Equiv.Perm (Torus l))) (w : ℝ) :
    ∑ σ : Equiv.Perm (Torus l),
      ((-(torusGen l (permAct l) ps).ofLp σ : ℝ) : ℂ) *
        Complex.exp (((w * F_modes l σ : ℝ) : ℂ) * Complex.I) =
    ∑ σ : Equiv.Perm (Torus l),
      ((ps.ofLp σ : ℝ) : ℂ) *
        ((1 / 2 : ℂ) * ∑ e : Torus l × Fin 3,
          (Complex.exp (((w * F_modes l ((permAct l).act (Equiv.swap e.1 (edgeTip e.1 e.2)) σ) : ℝ) : ℂ) * Complex.I) -
           Complex.exp (((w * F_modes l σ : ℝ) : ℂ) * Complex.I))) := by
  have hpart : ∀ g : Equiv.Perm (Torus l) → ℝ,
      ∑ σ : Equiv.Perm (Torus l), (-(torusGen l (permAct l) ps).ofLp σ) * g σ =
      ∑ σ : Equiv.Perm (Torus l), ps.ofLp σ *
        ((1 / 2 : ℝ) * ∑ e : Torus l × Fin 3,
          (g ((permAct l).act (Equiv.swap e.1 (edgeTip e.1 e.2)) σ) - g σ)) := by
    intro g
    have h1 : ∑ σ : Equiv.Perm (Torus l), (torusGen l (permAct l) ps).ofLp σ * g σ =
        ∑ σ : Equiv.Perm (Torus l), ps.ofLp σ * (torusGen l (permAct l) (toE g)).ofLp σ := by
      have hs := torusGen_isSymmetric l (permAct l) ps (toE g)
      rw [inner_eq_sum, inner_eq_sum] at hs
      simpa [toE] using hs
    have hneg : ∑ σ : Equiv.Perm (Torus l), (-(torusGen l (permAct l) ps).ofLp σ) * g σ =
        -(∑ σ : Equiv.Perm (Torus l), (torusGen l (permAct l) ps).ofLp σ * g σ) := by
      rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro σ _; ring
    rw [hneg, h1, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro σ _
    rw [torusGen_apply]
    simp only [toE, WithLp.ofLp_toLp]
    have hsum_neg : -(∑ e : Torus l × Fin 3, (g σ - g ((permAct l).act (Equiv.swap e.1 (edgeTip e.1 e.2)) σ))) =
        ∑ e : Torus l × Fin 3, (g ((permAct l).act (Equiv.swap e.1 (edgeTip e.1 e.2)) σ) - g σ) := by
      rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro e _; ring
    rw [← hsum_neg]; ring
  apply Complex.ext
  · rw [Complex.re_sum, Complex.re_sum]
    have hre := hpart (fun σ => Real.cos (w * F_modes l σ))
    have hL : ∑ σ : Equiv.Perm (Torus l),
        (((-(torusGen l (permAct l) ps).ofLp σ : ℝ) : ℂ) *
          Complex.exp (((w * F_modes l σ : ℝ) : ℂ) * Complex.I)).re =
        ∑ σ : Equiv.Perm (Torus l), (-(torusGen l (permAct l) ps).ofLp σ) * Real.cos (w * F_modes l σ) := by
      apply Finset.sum_congr rfl; intro σ _
      rw [Complex.re_ofReal_mul, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im]; ring
    have hR : ∑ σ : Equiv.Perm (Torus l),
        (((ps.ofLp σ : ℝ) : ℂ) * ((1 / 2 : ℂ) * ∑ e : Torus l × Fin 3,
          (Complex.exp (((w * F_modes l ((permAct l).act (Equiv.swap e.1 (edgeTip e.1 e.2)) σ) : ℝ) : ℂ) * Complex.I) -
           Complex.exp (((w * F_modes l σ : ℝ) : ℂ) * Complex.I)))).re =
        ∑ σ : Equiv.Perm (Torus l), ps.ofLp σ *
          ((1 / 2 : ℝ) * ∑ e : Torus l × Fin 3,
            (Real.cos (w * F_modes l ((permAct l).act (Equiv.swap e.1 (edgeTip e.1 e.2)) σ)) -
             Real.cos (w * F_modes l σ))) := by
      apply Finset.sum_congr rfl; intro σ _
      have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [hhalf, ← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul, Complex.re_sum, mul_assoc]
      apply congrArg (ps.ofLp σ * ·); apply congrArg ((1 / 2 : ℝ) * ·)
      apply Finset.sum_congr rfl; intro e _
      rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.I_im, Complex.ofReal_im]; ring
    rw [hL, hR]; exact hre
  · rw [Complex.im_sum, Complex.im_sum]
    have him := hpart (fun σ => Real.sin (w * F_modes l σ))
    have hL : ∑ σ : Equiv.Perm (Torus l),
        (((-(torusGen l (permAct l) ps).ofLp σ : ℝ) : ℂ) *
          Complex.exp (((w * F_modes l σ : ℝ) : ℂ) * Complex.I)).im =
        ∑ σ : Equiv.Perm (Torus l), (-(torusGen l (permAct l) ps).ofLp σ) * Real.sin (w * F_modes l σ) := by
      apply Finset.sum_congr rfl; intro σ _
      rw [Complex.im_ofReal_mul, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re]; ring
    have hR : ∑ σ : Equiv.Perm (Torus l),
        (((ps.ofLp σ : ℝ) : ℂ) * ((1 / 2 : ℂ) * ∑ e : Torus l × Fin 3,
          (Complex.exp (((w * F_modes l ((permAct l).act (Equiv.swap e.1 (edgeTip e.1 e.2)) σ) : ℝ) : ℂ) * Complex.I) -
           Complex.exp (((w * F_modes l σ : ℝ) : ℂ) * Complex.I)))).im =
        ∑ σ : Equiv.Perm (Torus l), ps.ofLp σ *
          ((1 / 2 : ℝ) * ∑ e : Torus l × Fin 3,
            (Real.sin (w * F_modes l ((permAct l).act (Equiv.swap e.1 (edgeTip e.1 e.2)) σ)) -
             Real.sin (w * F_modes l σ))) := by
      apply Finset.sum_congr rfl; intro σ _
      have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [hhalf, ← mul_assoc, ← Complex.ofReal_mul, Complex.im_ofReal_mul, Complex.im_sum, mul_assoc]
      apply congrArg (ps.ofLp σ * ·); apply congrArg ((1 / 2 : ℝ) * ·)
      apply Finset.sum_congr rfl; intro e _
      rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
        Complex.I_im, Complex.ofReal_re]; ring
    rw [hL, hR]; exact him

private noncomputable def charfunR3 (l : ℕ) (w : ℝ) (σ : Equiv.Perm (Torus l)) : ℂ :=
  (1 / 2 : ℂ) * ∑ e : Torus l × Fin 3,
    let Δ := w * (F_modes l ((permAct l).act (Equiv.swap e.1 (edgeTip e.1 e.2)) σ) - F_modes l σ)
    (Complex.exp ((Δ : ℂ) * Complex.I) - 1 - (Δ : ℂ) * Complex.I + ((Δ ^ 2 / 2 : ℝ) : ℂ))

private lemma charfunR3_norm_le (l : ℕ) (w : ℝ) (σ : Equiv.Perm (Torus l)) :
    ‖charfunR3 l w σ‖ ≤
      (256 * Real.pi ^ 3 / (((l : ℝ) + 3) ^ 3 * Real.sqrt (((l + 3) ^ 3 : ℕ) : ℝ))) * |w| ^ 3 := by
  unfold charfunR3
  rw [norm_mul]
  have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [hhalf]
  have hterm : ∀ e : Torus l × Fin 3,
      ‖Complex.exp (((w * (F_modes l ((permAct l).act (Equiv.swap e.1 (edgeTip e.1 e.2)) σ) - F_modes l σ) : ℝ) : ℂ) * Complex.I) -
        1 - ((w * (F_modes l ((permAct l).act (Equiv.swap e.1 (edgeTip e.1 e.2)) σ) - F_modes l σ) : ℝ) : ℂ) * Complex.I +
        (((w * (F_modes l ((permAct l).act (Equiv.swap e.1 (edgeTip e.1 e.2)) σ) - F_modes l σ)) ^ 2 / 2 : ℝ) : ℂ)‖ ≤
      (|w| * (8 * Real.pi / (((l : ℝ) + 3) * Real.sqrt (((l + 3) ^ 3 : ℕ) : ℝ)))) ^ 3 / 3 := by
    intro e
    refine (norm_exp_I_sub_quad_le _).trans ?_
    apply div_le_div_of_nonneg_right _ (by norm_num)
    rw [abs_mul]
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (F_modes_step_bound l σ e) (abs_nonneg _)) 3
  have hsum : ‖∑ e : Torus l × Fin 3,
        (Complex.exp (((w * (F_modes l ((permAct l).act (Equiv.swap e.1 (edgeTip e.1 e.2)) σ) - F_modes l σ) : ℝ) : ℂ) * Complex.I) -
          1 - ((w * (F_modes l ((permAct l).act (Equiv.swap e.1 (edgeTip e.1 e.2)) σ) - F_modes l σ) : ℝ) : ℂ) * Complex.I +
          (((w * (F_modes l ((permAct l).act (Equiv.swap e.1 (edgeTip e.1 e.2)) σ) - F_modes l σ)) ^ 2 / 2 : ℝ) : ℂ))‖ ≤
      ∑ _e : Torus l × Fin 3,
        (|w| * (8 * Real.pi / (((l : ℝ) + 3) * Real.sqrt (((l + 3) ^ 3 : ℕ) : ℝ)))) ^ 3 / 3 :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun e _ => hterm e)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hT : Fintype.card (Torus l) = (l + 3) ^ 3 := by simp [Torus]
  rw [hT] at hsum
  have h1 := mul_le_mul_of_nonneg_left hsum (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  refine h1.trans (le_of_eq ?_)
  have hN_pos : (0 : ℝ) < (((l + 3) ^ 3 : ℕ) : ℝ) := by positivity
  have hsq3 : Real.sqrt (((l + 3) ^ 3 : ℕ) : ℝ) ^ 3 =
      (((l + 3) ^ 3 : ℕ) : ℝ) * Real.sqrt (((l + 3) ^ 3 : ℕ) : ℝ) := by
    rw [pow_succ, Real.sq_sqrt hN_pos.le]
  rw [mul_pow, div_pow, mul_pow, mul_pow, hsq3]
  have hN_ne : (((l + 3) ^ 3 : ℕ) : ℝ) ≠ 0 := hN_pos.ne'
  have hR_ne : ((l : ℝ) + 3) ^ 3 ≠ 0 := by positivity
  have hsN_ne : Real.sqrt (((l + 3) ^ 3 : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
  push_cast; field_simp; ring

private lemma charfun_ode_psi_simp (l : ℕ) (ps : ESpace (Equiv.Perm (Torus l))) (w : ℝ) :
    let gap : ℝ := 1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3))
    (∑ σ : Equiv.Perm (Torus l),
      (((-(torusGen l (permAct l) ps).ofLp σ : ℝ) : ℂ) *
        Complex.exp (((w * F_modes l σ : ℝ) : ℂ) * Complex.I) +
      ((ps.ofLp σ : ℝ) : ℂ) *
        (Complex.exp (((w * F_modes l σ : ℝ) : ℂ) * Complex.I) *
          (((gap * w * F_modes l σ : ℝ) : ℂ) * Complex.I)))) =
    ∑ σ : Equiv.Perm (Torus l),
      ((ps.ofLp σ : ℝ) : ℂ) * Complex.exp (((w * F_modes l σ : ℝ) : ℂ) * Complex.I) *
        ((-((w ^ 2 * Q_var l σ : ℝ) : ℂ)) + charfunR3 l w σ) := by
  intro gap
  rw [Finset.sum_add_distrib, charfun_ode_sym_gen l ps w, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro σ _
  have hgenF : gap * F_modes l σ =
      (1 / 2 : ℝ) * ∑ e : Torus l × Fin 3,
        (F_modes l σ - F_modes l ((permAct l).act (Equiv.swap e.1 (edgeTip e.1 e.2)) σ)) := by
    have h1 := congr_arg (fun v : ESpace (Equiv.Perm (Torus l)) => v.ofLp σ) (torusGen_F_modes l)
    simpa [torusGen_apply, toE, gap] using h1.symm
  have hlin_cancel : (((gap * w * F_modes l σ : ℝ) : ℂ) * Complex.I) =
      -((1 / 2 : ℂ) * ∑ e : Torus l × Fin 3,
        ((w * (F_modes l ((permAct l).act (Equiv.swap e.1 (edgeTip e.1 e.2)) σ) - F_modes l σ) : ℝ) : ℂ) * Complex.I) := by
    have hR : gap * w * F_modes l σ =
        -((1 / 2 : ℝ) * ∑ e : Torus l × Fin 3,
          w * (F_modes l ((permAct l).act (Equiv.swap e.1 (edgeTip e.1 e.2)) σ) - F_modes l σ)) := by
      calc gap * w * F_modes l σ = w * (gap * F_modes l σ) := by ring
        _ = w * ((1 / 2 : ℝ) * ∑ e : Torus l × Fin 3,
              (F_modes l σ - F_modes l ((permAct l).act (Equiv.swap e.1 (edgeTip e.1 e.2)) σ))) := by rw [hgenF]
        _ = -((1 / 2 : ℝ) * ∑ e : Torus l × Fin 3,
              w * (F_modes l ((permAct l).act (Equiv.swap e.1 (edgeTip e.1 e.2)) σ) - F_modes l σ)) := by
            rw [mul_left_comm, Finset.mul_sum]
            conv_rhs => rw [← mul_neg, ← Finset.sum_neg_distrib]
            apply congrArg ((1 / 2 : ℝ) * ·)
            apply Finset.sum_congr rfl; intro e _; ring
    rw [hR]
    push_cast
    rw [← Finset.sum_mul]; ring
  have hquad_eq : ((w ^ 2 * Q_var l σ : ℝ) : ℂ) =
      (1 / 2 : ℂ) * ∑ e : Torus l × Fin 3,
        (((w * (F_modes l ((permAct l).act (Equiv.swap e.1 (edgeTip e.1 e.2)) σ) - F_modes l σ)) ^ 2 / 2 : ℝ) : ℂ) := by
    unfold Q_var
    have hR : w ^ 2 * ((1 / 4 : ℝ) * ∑ e : Torus l × Fin 3,
          (F_modes l ((permAct l).act (Equiv.swap e.1 (edgeTip e.1 e.2)) σ) - F_modes l σ) ^ 2) =
        (1 / 2 : ℝ) * ∑ e : Torus l × Fin 3,
          (w * (F_modes l ((permAct l).act (Equiv.swap e.1 (edgeTip e.1 e.2)) σ) - F_modes l σ)) ^ 2 / 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro e _; ring
    rw [hR]; push_cast; rfl
  have hexp_diff : ∀ e : Torus l × Fin 3,
      Complex.exp (((w * F_modes l ((permAct l).act (Equiv.swap e.1 (edgeTip e.1 e.2)) σ) : ℝ) : ℂ) * Complex.I) -
      Complex.exp (((w * F_modes l σ : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((w * F_modes l σ : ℝ) : ℂ) * Complex.I) *
        (Complex.exp (((w * (F_modes l ((permAct l).act (Equiv.swap e.1 (edgeTip e.1 e.2)) σ) - F_modes l σ) : ℝ) : ℂ) * Complex.I) - 1) := by
    intro e
    rw [mul_sub, mul_one, ← Complex.exp_add]
    have harg : (((w * F_modes l σ : ℝ) : ℂ) * Complex.I) +
          (((w * (F_modes l ((permAct l).act (Equiv.swap e.1 (edgeTip e.1 e.2)) σ) - F_modes l σ) : ℝ) : ℂ) * Complex.I) =
        (((w * F_modes l ((permAct l).act (Equiv.swap e.1 (edgeTip e.1 e.2)) σ) : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [harg]
  have hsum_diff : ∑ e : Torus l × Fin 3,
        (Complex.exp (((w * F_modes l ((permAct l).act (Equiv.swap e.1 (edgeTip e.1 e.2)) σ) : ℝ) : ℂ) * Complex.I) -
         Complex.exp (((w * F_modes l σ : ℝ) : ℂ) * Complex.I)) =
      Complex.exp (((w * F_modes l σ : ℝ) : ℂ) * Complex.I) *
        ∑ e : Torus l × Fin 3,
          (Complex.exp (((w * (F_modes l ((permAct l).act (Equiv.swap e.1 (edgeTip e.1 e.2)) σ) - F_modes l σ) : ℝ) : ℂ) * Complex.I) - 1) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun e _ => hexp_diff e
  rw [hsum_diff]
  have hfactor : ((ps.ofLp σ : ℝ) : ℂ) *
        ((1 / 2 : ℂ) * (Complex.exp (((w * F_modes l σ : ℝ) : ℂ) * Complex.I) *
          ∑ e : Torus l × Fin 3,
            (Complex.exp (((w * (F_modes l ((permAct l).act (Equiv.swap e.1 (edgeTip e.1 e.2)) σ) - F_modes l σ) : ℝ) : ℂ) * Complex.I) - 1))) +
      ((ps.ofLp σ : ℝ) : ℂ) *
        (Complex.exp (((w * F_modes l σ : ℝ) : ℂ) * Complex.I) *
          (((gap * w * F_modes l σ : ℝ) : ℂ) * Complex.I)) =
      ((ps.ofLp σ : ℝ) : ℂ) * Complex.exp (((w * F_modes l σ : ℝ) : ℂ) * Complex.I) *
        ((1 / 2 : ℂ) * ∑ e : Torus l × Fin 3,
            (Complex.exp (((w * (F_modes l ((permAct l).act (Equiv.swap e.1 (edgeTip e.1 e.2)) σ) - F_modes l σ) : ℝ) : ℂ) * Complex.I) - 1) +
          (((gap * w * F_modes l σ : ℝ) : ℂ) * Complex.I)) := by ring
  rw [hfactor]
  apply congrArg (((ps.ofLp σ : ℝ) : ℂ) * Complex.exp (((w * F_modes l σ : ℝ) : ℂ) * Complex.I) * ·)
  rw [hlin_cancel, hquad_eq]
  unfold charfunR3
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

private lemma charfun_ode_deriv (l : ℕ) (p0 : ESpace (Equiv.Perm (Torus l))) (t u : ℝ) :
    let gap : ℝ := 1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3))
    let uS : ℝ → ℝ := fun s => u * Real.exp (-gap * (t - s))
    let Φ : ℝ → ℂ := fun s =>
      Complex.exp ((3 * (uS s) ^ 2 : ℝ) : ℂ) *
        ∑ σ : Equiv.Perm (Torus l),
          ((heatOp l (permAct l) s p0).ofLp σ : ℂ) *
            Complex.exp (((uS s * F_modes l σ : ℝ) : ℂ) * Complex.I)
    ∀ s : ℝ,
      ∃ dΦ : ℂ, HasDerivAt Φ dΦ s ∧
        ‖dΦ‖ ≤ Real.exp (3 * (uS s) ^ 2) *
          ((uS s) ^ 2 * ∑ σ : Equiv.Perm (Torus l),
              |(heatOp l (permAct l) s p0).ofLp σ| * |Q_var l σ - 6 * gap| +
            (256 * Real.pi ^ 3 / (((l : ℝ) + 3) ^ 3 * Real.sqrt (((l + 3) ^ 3 : ℕ) : ℝ))) * |uS s| ^ 3 *
              ∑ σ : Equiv.Perm (Torus l), |(heatOp l (permAct l) s p0).ofLp σ|) := by
  intro gap uS Φ s
  have huS_deriv : HasDerivAt uS (gap * uS s) s := by
    have h1 : HasDerivAt (fun r : ℝ => -gap * (t - r)) gap s := by
      have ha : HasDerivAt (fun r : ℝ => t - r) (-1) s := by
        have h0 : HasDerivAt (fun r : ℝ => t - r) (0 - 1) s :=
          (hasDerivAt_const s t).sub (hasDerivAt_id s)
        convert h0 using 1; ring
      convert ha.const_mul (-gap) using 1; ring
    have h2 := ((Real.hasDerivAt_exp (-gap * (t - s))).comp s h1).const_mul u
    convert h2 using 1; dsimp [uS]; ring
  have hpre_deriv : HasDerivAt (fun r : ℝ => Complex.exp ((3 * (uS r) ^ 2 : ℝ) : ℂ))
      (Complex.exp ((3 * (uS s) ^ 2 : ℝ) : ℂ) * ((6 * gap * (uS s) ^ 2 : ℝ) : ℂ)) s := by
    have h1 : HasDerivAt (fun r : ℝ => (3 * (uS r) ^ 2 : ℝ)) (6 * gap * (uS s) ^ 2) s := by
      have hsq := huS_deriv.mul huS_deriv
      have h3 := hsq.const_mul (3 : ℝ)
      convert h3 using 1
      · funext r; simp only [Pi.mul_apply]; ring
      · ring
    have h2 : HasDerivAt (fun r : ℝ => ((3 * (uS r) ^ 2 : ℝ) : ℂ)) ((6 * gap * (uS s) ^ 2 : ℝ) : ℂ) s :=
      h1.ofReal_comp
    exact (Complex.hasDerivAt_exp _).comp s h2
  let ψ : ℝ → ℂ := fun r =>
    ∑ σ : Equiv.Perm (Torus l),
      ((heatOp l (permAct l) r p0).ofLp σ : ℂ) *
        Complex.exp (((uS r * F_modes l σ : ℝ) : ℂ) * Complex.I)
  have hψ_deriv_raw : HasDerivAt ψ
      (∑ σ : Equiv.Perm (Torus l),
        (((-(torusGen l (permAct l) (heatOp l (permAct l) s p0)).ofLp σ : ℝ) : ℂ) *
          Complex.exp (((uS s * F_modes l σ : ℝ) : ℂ) * Complex.I) +
        ((heatOp l (permAct l) s p0).ofLp σ : ℂ) *
          (Complex.exp (((uS s * F_modes l σ : ℝ) : ℂ) * Complex.I) *
            (((gap * uS s * F_modes l σ : ℝ) : ℂ) * Complex.I)))) s := by
    have hterm : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Torus l))),
        HasDerivAt (fun r : ℝ => ((heatOp l (permAct l) r p0).ofLp σ : ℂ) *
          Complex.exp (((uS r * F_modes l σ : ℝ) : ℂ) * Complex.I))
          (((-(torusGen l (permAct l) (heatOp l (permAct l) s p0)).ofLp σ : ℝ) : ℂ) *
            Complex.exp (((uS s * F_modes l σ : ℝ) : ℂ) * Complex.I) +
          ((heatOp l (permAct l) s p0).ofLp σ : ℂ) *
            (Complex.exp (((uS s * F_modes l σ : ℝ) : ℂ) * Complex.I) *
              (((gap * uS s * F_modes l σ : ℝ) : ℂ) * Complex.I))) s := by
      intro σ _
      have hp : HasDerivAt (fun r : ℝ => ((heatOp l (permAct l) r p0).ofLp σ : ℂ))
          ((-(torusGen l (permAct l) (heatOp l (permAct l) s p0)).ofLp σ : ℝ) : ℂ) s :=
        (heatOp_hasDerivAt_coord l (permAct l) p0 σ s).ofReal_comp
      have he : HasDerivAt (fun r : ℝ => Complex.exp (((uS r * F_modes l σ : ℝ) : ℂ) * Complex.I))
          (Complex.exp (((uS s * F_modes l σ : ℝ) : ℂ) * Complex.I) *
            (((gap * uS s * F_modes l σ : ℝ) : ℂ) * Complex.I)) s := by
        have harg : HasDerivAt (fun r : ℝ => ((uS r * F_modes l σ : ℝ) : ℂ) * Complex.I)
            (((gap * uS s * F_modes l σ : ℝ) : ℂ) * Complex.I) s :=
          ((huS_deriv.mul_const (F_modes l σ)).ofReal_comp).mul_const Complex.I
        exact (Complex.hasDerivAt_exp _).comp s harg
      exact hp.mul he
    exact HasDerivAt.fun_sum hterm
  let ps := heatOp l (permAct l) s p0
  have hΦ_deriv := hpre_deriv.mul hψ_deriv_raw
  refine ⟨_, hΦ_deriv, ?_⟩
  have hcomb : Complex.exp ((3 * (uS s) ^ 2 : ℝ) : ℂ) * ((6 * gap * (uS s) ^ 2 : ℝ) : ℂ) * ψ s +
      Complex.exp ((3 * (uS s) ^ 2 : ℝ) : ℂ) *
        (∑ σ : Equiv.Perm (Torus l),
          (((-(torusGen l (permAct l) ps).ofLp σ : ℝ) : ℂ) *
            Complex.exp (((uS s * F_modes l σ : ℝ) : ℂ) * Complex.I) +
          ((ps.ofLp σ : ℝ) : ℂ) *
            (Complex.exp (((uS s * F_modes l σ : ℝ) : ℂ) * Complex.I) *
              (((gap * uS s * F_modes l σ : ℝ) : ℂ) * Complex.I)))) =
      Complex.exp ((3 * (uS s) ^ 2 : ℝ) : ℂ) *
        ∑ σ : Equiv.Perm (Torus l),
          ((ps.ofLp σ : ℝ) : ℂ) * Complex.exp (((uS s * F_modes l σ : ℝ) : ℂ) * Complex.I) *
            ((((uS s) ^ 2 * (6 * gap - Q_var l σ) : ℝ) : ℂ) + charfunR3 l (uS s) σ) := by
    rw [charfun_ode_psi_simp l ps (uS s)]
    dsimp only [ψ]
    rw [mul_assoc (Complex.exp ((3 * (uS s) ^ 2 : ℝ) : ℂ)), ← mul_add]
    apply congrArg (Complex.exp ((3 * (uS s) ^ 2 : ℝ) : ℂ) * ·)
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro σ _
    push_cast; ring
  change ‖Complex.exp ((3 * (uS s) ^ 2 : ℝ) : ℂ) * ((6 * gap * (uS s) ^ 2 : ℝ) : ℂ) * ψ s + _‖ ≤ _
  rw [hcomb, norm_mul, ← Complex.ofReal_exp, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  refine (norm_sum_le _ _).trans ?_
  have hterm_σ : ∀ σ : Equiv.Perm (Torus l),
      ‖((ps.ofLp σ : ℝ) : ℂ) * Complex.exp (((uS s * F_modes l σ : ℝ) : ℂ) * Complex.I) *
          ((((uS s) ^ 2 * (6 * gap - Q_var l σ) : ℝ) : ℂ) + charfunR3 l (uS s) σ)‖ ≤
        (uS s) ^ 2 * (|ps.ofLp σ| * |Q_var l σ - 6 * gap|) +
        (256 * Real.pi ^ 3 / (((l : ℝ) + 3) ^ 3 * Real.sqrt (((l + 3) ^ 3 : ℕ) : ℝ))) * |uS s| ^ 3 * |ps.ofLp σ| := by
    intro σ
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I, mul_one]
    have htri := norm_add_le ((((uS s) ^ 2 * (6 * gap - Q_var l σ) : ℝ) : ℂ)) (charfunR3 l (uS s) σ)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), abs_sub_comm] at htri
    have hR3 := charfunR3_norm_le l (uS s) σ
    have hsum_le : ‖((((uS s) ^ 2 * (6 * gap - Q_var l σ) : ℝ) : ℂ) + charfunR3 l (uS s) σ)‖ ≤
        (uS s) ^ 2 * |Q_var l σ - 6 * gap| +
          (256 * Real.pi ^ 3 / (((l : ℝ) + 3) ^ 3 * Real.sqrt (((l + 3) ^ 3 : ℕ) : ℝ))) * |uS s| ^ 3 :=
      htri.trans (add_le_add le_rfl hR3)
    have h1 := mul_le_mul_of_nonneg_left hsum_le (abs_nonneg (ps.ofLp σ))
    exact h1.trans (le_of_eq (by ring))
  have hsum_σ : ∑ σ : Equiv.Perm (Torus l),
        ‖((ps.ofLp σ : ℝ) : ℂ) * Complex.exp (((uS s * F_modes l σ : ℝ) : ℂ) * Complex.I) *
            ((((uS s) ^ 2 * (6 * gap - Q_var l σ) : ℝ) : ℂ) + charfunR3 l (uS s) σ)‖ ≤
      ∑ σ : Equiv.Perm (Torus l),
        ((uS s) ^ 2 * (|ps.ofLp σ| * |Q_var l σ - 6 * gap|) +
          (256 * Real.pi ^ 3 / (((l : ℝ) + 3) ^ 3 * Real.sqrt (((l + 3) ^ 3 : ℕ) : ℝ))) * |uS s| ^ 3 * |ps.ofLp σ|) :=
    Finset.sum_le_sum fun σ _ => hterm_σ σ
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_σ
  exact hsum_σ

private lemma charfun_ode_window (l : ℕ) (p0 : ESpace (Equiv.Perm (Torus l)))
    (hp0_nn : ∀ σ, 0 ≤ p0.ofLp σ) (hp0_sum : ∑ σ : Equiv.Perm (Torus l), p0.ofLp σ = 1)
    {t : ℝ} (ht : 0 ≤ t) (u : ℝ) {c1 c2 : ℝ} (_hc1 : 0 ≤ c1) (_hc2 : 0 ≤ c2)
    (gap u0 : ℝ) (hgap : gap = 1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3)))
    (hu0 : u0 = u * Real.exp (-gap * t))
    (hB1 : ∀ s ∈ Set.Icc (0 : ℝ) (t / 2),
      ∑ σ : Equiv.Perm (Torus l), (heatOp l (permAct l) s p0).ofLp σ * |Q_var l σ - 6 * gap| ≤ c1)
    (hB2 : ∀ s ∈ Set.Icc (t / 2) t,
      ∑ σ : Equiv.Perm (Torus l), (heatOp l (permAct l) s p0).ofLp σ * |Q_var l σ - 6 * gap| ≤ c2) :
    ‖Complex.exp ((3 * u ^ 2 : ℝ) : ℂ) *
        (∑ σ : Equiv.Perm (Torus l), ((heatOp l (permAct l) t p0).ofLp σ : ℂ) *
          Complex.exp (((u * F_modes l σ : ℝ) : ℂ) * Complex.I)) -
      Complex.exp ((3 * u0 ^ 2 : ℝ) : ℂ) *
        (∑ σ : Equiv.Perm (Torus l), (p0.ofLp σ : ℂ) *
          Complex.exp (((u0 * F_modes l σ : ℝ) : ℂ) * Complex.I))‖ ≤
      Real.exp (3 * u ^ 2) *
        ((u ^ 2 * Real.exp (-gap * t) * c1 + u ^ 2 * c2) * (t / 2) +
          (256 * Real.pi ^ 3 / (((l : ℝ) + 3) ^ 3 * Real.sqrt (((l + 3) ^ 3 : ℕ) : ℝ))) * |u| ^ 3 * t) := by
  have hgap_nn : 0 ≤ gap := by rw [hgap]; linarith [Real.cos_le_one (2 * Real.pi / ((l : ℝ) + 3))]
  let uS : ℝ → ℝ := fun s => u * Real.exp (-gap * (t - s))
  let Φ : ℝ → ℂ := fun s =>
    Complex.exp ((3 * (uS s) ^ 2 : ℝ) : ℂ) *
      ∑ σ : Equiv.Perm (Torus l),
        ((heatOp l (permAct l) s p0).ofLp σ : ℂ) *
          Complex.exp (((uS s * F_modes l σ : ℝ) : ℂ) * Complex.I)
  have hΦ_t : Φ t = Complex.exp ((3 * u ^ 2 : ℝ) : ℂ) *
      ∑ σ : Equiv.Perm (Torus l), ((heatOp l (permAct l) t p0).ofLp σ : ℂ) *
        Complex.exp (((u * F_modes l σ : ℝ) : ℂ) * Complex.I) := by
    simp [Φ, uS]
  have hΦ_0 : Φ 0 = Complex.exp ((3 * u0 ^ 2 : ℝ) : ℂ) *
      ∑ σ : Equiv.Perm (Torus l), (p0.ofLp σ : ℂ) *
        Complex.exp (((u0 * F_modes l σ : ℝ) : ℂ) * Complex.I) := by
    simp [Φ, uS, hu0, heatOp_zero]
  rw [← hΦ_t, ← hΦ_0]
  have hp_abs_sum : ∀ {s : ℝ}, 0 ≤ s →
      ∑ σ : Equiv.Perm (Torus l), |(heatOp l (permAct l) s p0).ofLp σ| = 1 := fun {s} hs => by
    have hnn : ∀ σ, 0 ≤ (heatOp l (permAct l) s p0).ofLp σ := heatOp_nonneg l (permAct l) hs hp0_nn
    simp_rw [abs_of_nonneg (hnn _)]
    rw [heatOp_sum_const, hp0_sum]
  have huS_le : ∀ {s : ℝ}, s ≤ t → |uS s| ≤ |u| ∧ (uS s) ^ 2 ≤ u ^ 2 := fun {s} hst => by
    have hexp_le : Real.exp (-gap * (t - s)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have h1 : |uS s| ≤ |u| := by
      dsimp only [uS]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul_of_nonneg_left hexp_le (abs_nonneg u)).trans (by linarith)
    have h2 : (uS s) ^ 2 ≤ u ^ 2 := by
      rw [← sq_abs (uS s), ← sq_abs u]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    exact ⟨h1, h2⟩
  have hode := charfun_ode_deriv l p0 t u
  rw [← hgap] at hode
  let R3C : ℝ := (256 * Real.pi ^ 3 / (((l : ℝ) + 3) ^ 3 * Real.sqrt (((l + 3) ^ 3 : ℕ) : ℝ))) * |u| ^ 3
  have hR3C_nn : 0 ≤ R3C := by dsimp [R3C]; positivity
  let M1 : ℝ := Real.exp (3 * u ^ 2) * (u ^ 2 * Real.exp (-gap * t) * c1 + R3C)
  let M2 : ℝ := Real.exp (3 * u ^ 2) * (u ^ 2 * c2 + R3C)
  have hseg1 : ‖Φ (t / 2) - Φ 0‖ ≤ M1 * (t / 2) := by
    have hbd : ∀ s ∈ Set.Icc (0 : ℝ) (t / 2), ‖deriv Φ s‖ ≤ M1 := by
      intro s hs
      obtain ⟨dΦ, hdΦ, hd_le⟩ := hode s
      rw [hdΦ.deriv]
      have hst : s ≤ t := by linarith [hs.2, ht]
      have hnn : ∀ σ, 0 ≤ (heatOp l (permAct l) s p0).ofLp σ := heatOp_nonneg l (permAct l) hs.1 hp0_nn
      have habs_Q : ∑ σ : Equiv.Perm (Torus l),
          |(heatOp l (permAct l) s p0).ofLp σ| * |Q_var l σ - 6 * gap| ≤ c1 := by
        have heq : ∑ σ : Equiv.Perm (Torus l), |(heatOp l (permAct l) s p0).ofLp σ| * |Q_var l σ - 6 * gap| =
            ∑ σ : Equiv.Perm (Torus l), (heatOp l (permAct l) s p0).ofLp σ * |Q_var l σ - 6 * gap| :=
          Finset.sum_congr rfl fun σ _ => by rw [abs_of_nonneg (hnn σ)]
        rw [heq]; exact hB1 s hs
      have huS_sq1 : (uS s) ^ 2 ≤ u ^ 2 * Real.exp (-gap * t) := by
        dsimp only [uS]; rw [mul_pow, ← Real.exp_nat_mul]
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg u)
        apply Real.exp_le_exp.mpr
        have : (2 : ℕ) * (-gap * (t - s)) = -gap * t - gap * (t - 2 * s) := by push_cast; ring
        have h2s : 0 ≤ t - 2 * s := by linarith [hs.2]
        nlinarith [hs.2]
      have h1 : Real.exp (3 * (uS s) ^ 2) ≤ Real.exp (3 * u ^ 2) :=
        Real.exp_le_exp.mpr (by linarith [(huS_le hst).2])
      have h2 : (uS s) ^ 2 * ∑ σ, |(heatOp l (permAct l) s p0).ofLp σ| * |Q_var l σ - 6 * gap| ≤
          u ^ 2 * Real.exp (-gap * t) * c1 :=
        mul_le_mul huS_sq1 habs_Q (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      have h3 : (256 * Real.pi ^ 3 / (((l : ℝ) + 3) ^ 3 * Real.sqrt (((l + 3) ^ 3 : ℕ) : ℝ))) * |uS s| ^ 3 *
            ∑ σ, |(heatOp l (permAct l) s p0).ofLp σ| ≤ R3C := by
        rw [hp_abs_sum hs.1, mul_one]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (huS_le hst).1 3) (by positivity)
      exact hd_le.trans (mul_le_mul h1 (add_le_add h2 h3) (by positivity) (Real.exp_pos _).le)
    have hdiff : ∀ s ∈ Set.Icc (0 : ℝ) (t / 2), HasDerivWithinAt Φ (deriv Φ s) (Set.Icc 0 (t / 2)) s := by
      intro s _
      obtain ⟨dΦ, hdΦ, _⟩ := hode s
      rw [hdΦ.deriv]; exact hdΦ.hasDerivWithinAt
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hdiff hbd
      (convex_Icc (0 : ℝ) (t / 2))
      (⟨le_rfl, by linarith⟩ : (0 : ℝ) ∈ Set.Icc 0 (t / 2))
      (⟨by linarith, le_rfl⟩ : t / 2 ∈ Set.Icc 0 (t / 2))
    rw [sub_zero, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ t / 2)] at hmvt
    exact hmvt
  have hseg2 : ‖Φ t - Φ (t / 2)‖ ≤ M2 * (t / 2) := by
    have hbd : ∀ s ∈ Set.Icc (t / 2) t, ‖deriv Φ s‖ ≤ M2 := by
      intro s hs
      obtain ⟨dΦ, hdΦ, hd_le⟩ := hode s
      rw [hdΦ.deriv]
      have hs0 : 0 ≤ s := by linarith [hs.1, ht]
      have hnn : ∀ σ, 0 ≤ (heatOp l (permAct l) s p0).ofLp σ := heatOp_nonneg l (permAct l) hs0 hp0_nn
      have habs_Q : ∑ σ : Equiv.Perm (Torus l),
          |(heatOp l (permAct l) s p0).ofLp σ| * |Q_var l σ - 6 * gap| ≤ c2 := by
        have heq : ∑ σ : Equiv.Perm (Torus l), |(heatOp l (permAct l) s p0).ofLp σ| * |Q_var l σ - 6 * gap| =
            ∑ σ : Equiv.Perm (Torus l), (heatOp l (permAct l) s p0).ofLp σ * |Q_var l σ - 6 * gap| :=
          Finset.sum_congr rfl fun σ _ => by rw [abs_of_nonneg (hnn σ)]
        rw [heq]; exact hB2 s hs
      have h1 : Real.exp (3 * (uS s) ^ 2) ≤ Real.exp (3 * u ^ 2) :=
        Real.exp_le_exp.mpr (by linarith [(huS_le hs.2).2])
      have h2 : (uS s) ^ 2 * ∑ σ, |(heatOp l (permAct l) s p0).ofLp σ| * |Q_var l σ - 6 * gap| ≤ u ^ 2 * c2 :=
        mul_le_mul (huS_le hs.2).2 habs_Q (Finset.sum_nonneg fun _ _ => by positivity) (sq_nonneg u)
      have h3 : (256 * Real.pi ^ 3 / (((l : ℝ) + 3) ^ 3 * Real.sqrt (((l + 3) ^ 3 : ℕ) : ℝ))) * |uS s| ^ 3 *
            ∑ σ, |(heatOp l (permAct l) s p0).ofLp σ| ≤ R3C := by
        rw [hp_abs_sum hs0, mul_one]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (huS_le hs.2).1 3) (by positivity)
      exact hd_le.trans (mul_le_mul h1 (add_le_add h2 h3) (by positivity) (Real.exp_pos _).le)
    have hdiff : ∀ s ∈ Set.Icc (t / 2) t, HasDerivWithinAt Φ (deriv Φ s) (Set.Icc (t / 2) t) s := by
      intro s _
      obtain ⟨dΦ, hdΦ, _⟩ := hode s
      rw [hdΦ.deriv]; exact hdΦ.hasDerivWithinAt
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hdiff hbd
      (convex_Icc (t / 2) t)
      (⟨le_rfl, by linarith⟩ : t / 2 ∈ Set.Icc (t / 2) t)
      (⟨by linarith, le_rfl⟩ : t ∈ Set.Icc (t / 2) t)
    have hdist : ‖t - t / 2‖ = t / 2 := by
      rw [Real.norm_eq_abs, show t - t / 2 = t / 2 by ring, abs_of_nonneg (by linarith)]
    rwa [hdist] at hmvt
  have htri : ‖Φ t - Φ 0‖ ≤ ‖Φ t - Φ (t / 2)‖ + ‖Φ (t / 2) - Φ 0‖ := by
    have : Φ t - Φ 0 = (Φ t - Φ (t / 2)) + (Φ (t / 2) - Φ 0) := by ring
    rw [this]; exact norm_add_le _ _
  refine (htri.trans (add_le_add hseg2 hseg1)).trans (le_of_eq ?_)
  dsimp only [M1, M2, R3C]; ring

end ComplexTaylorAndODE

section CharFunLimits

private lemma weighted_l1_le_sqrt_l2 {α : Type*} [Fintype α] {p f : α → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hsum : ∑ x, p x = 1) :
    ∑ x, p x * |f x| ≤ Real.sqrt (∑ x, p x * (f x) ^ 2) := by
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset α)
    (fun x => Real.sqrt (p x)) (fun x => Real.sqrt (p x) * |f x|)
  have hL : ∑ x, Real.sqrt (p x) * (Real.sqrt (p x) * |f x|) = ∑ x, p x * |f x| := by
    apply Finset.sum_congr rfl; intro x _
    rw [← mul_assoc, Real.mul_self_sqrt (hp x)]
  have hR1 : ∑ x, Real.sqrt (p x) ^ 2 = 1 := by
    simp_rw [Real.sq_sqrt (hp _)]; exact hsum
  have hR2 : ∑ x, (Real.sqrt (p x) * |f x|) ^ 2 = ∑ x, p x * (f x) ^ 2 := by
    apply Finset.sum_congr rfl; intro x _
    rw [mul_pow, Real.sq_sqrt (hp x), sq_abs]
  rw [hL, hR1, Real.sqrt_one, one_mul, hR2] at hcs
  exact hcs

private lemma tendsto_log_div_rpow_zero {α : ℝ} (hα : 0 < α) :
    Filter.Tendsto (fun l : ℕ => Real.log (((l + 3) ^ 3 : ℕ) : ℝ) / ((((l + 3) ^ 3 : ℕ) : ℝ)) ^ α)
      Filter.atTop (nhds 0) := by
  have hN_lim : Filter.Tendsto (fun l : ℕ => (((l + 3) ^ 3 : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun l => by
      have : l ≤ (l + 3) ^ 3 := le_trans (by omega) (Nat.le_self_pow (by norm_num) (l + 3))
      exact_mod_cast this) tendsto_natCast_atTop_atTop
  have hdom : Filter.Tendsto (fun l : ℕ => (2 / α) * ((((l + 3) ^ 3 : ℕ) : ℝ)) ^ (-(α / 2)))
      Filter.atTop (nhds 0) := by
    have h := (tendsto_rpow_neg_atTop (half_pos hα)).comp hN_lim
    simpa [Function.comp_apply] using h.const_mul (2 / α)
  refine squeeze_zero (fun l => div_nonneg (Real.log_nonneg (by
      have : 1 ≤ (l + 3) ^ 3 := Nat.one_le_pow 3 (l + 3) (by omega)
      exact_mod_cast this)) (by positivity)) (fun l => ?_) hdom
  have hNp : (0 : ℝ) < (((l + 3) ^ 3 : ℕ) : ℝ) := by positivity
  have hlogp : (α / 2) * Real.log (((l + 3) ^ 3 : ℕ) : ℝ) ≤ ((((l + 3) ^ 3 : ℕ) : ℝ)) ^ (α / 2) := by
    have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hNp (α / 2))
    rw [Real.log_rpow hNp] at h; linarith
  rw [div_le_iff₀ (Real.rpow_pos_of_pos hNp α)]
  have hmul : ((((l + 3) ^ 3 : ℕ) : ℝ)) ^ (-(α / 2)) * ((((l + 3) ^ 3 : ℕ) : ℝ)) ^ α =
      ((((l + 3) ^ 3 : ℕ) : ℝ)) ^ (α / 2) := by
    rw [← Real.rpow_add hNp]; congr 1; ring
  rw [mul_assoc, hmul]
  have hlog_le : Real.log (((l + 3) ^ 3 : ℕ) : ℝ) ≤ (2 / α) * ((((l + 3) ^ 3 : ℕ) : ℝ)) ^ (α / 2) := by
    have h1 := mul_le_mul_of_nonneg_left hlogp (show (0 : ℝ) ≤ 2 / α by positivity)
    have h2 : (2 / α) * ((α / 2) * Real.log (((l + 3) ^ 3 : ℕ) : ℝ)) = Real.log (((l + 3) ^ 3 : ℕ) : ℝ) := by
      field_simp
    linarith
  exact hlog_le

theorem tendsto_charfun_pi (a u : ℝ) :
    Filter.Tendsto
      (fun l : ℕ =>
        let N : ℕ := (l + 3) ^ 3
        let gap : ℝ := 1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3))
        let t : ℝ := (Real.log (N : ℝ) + 2 * a) / (2 * gap)
        ∑ σ : Equiv.Perm (Torus l),
          ((heatOp l (permAct l) t (deltaVec (1 : Equiv.Perm (Torus l)))).ofLp σ : ℂ) *
            Complex.exp (((u * F_modes l σ : ℝ) : ℂ) * Complex.I))
      Filter.atTop (nhds (Complex.exp ((((6 * Real.exp (-a) * u : ℝ) : ℂ) * Complex.I) - ((3 * u ^ 2 : ℝ) : ℂ)))) := by
  let z : ℝ := Real.exp (-a)
  have hR_lim : Filter.Tendsto (fun l : ℕ => (l : ℝ) + 3) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun l => by linarith) tendsto_natCast_atTop_atTop
  have hN_lim : Filter.Tendsto (fun l : ℕ => (((l + 3) ^ 3 : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun l => by
      have : l ≤ (l + 3) ^ 3 := le_trans (by omega) (Nat.le_self_pow (by norm_num) (l + 3))
      exact_mod_cast this) tendsto_natCast_atTop_atTop
  have hlog_lim : Filter.Tendsto (fun l : ℕ => Real.log (((l + 3) ^ 3 : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp hN_lim
  let err (l : ℕ) : ℝ :=
    let N : ℕ := (l + 3) ^ 3
    let gap : ℝ := 1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3))
    let t : ℝ := (Real.log (N : ℝ) + 2 * a) / (2 * gap)
    Real.exp (3 * u ^ 2) *
      ((u ^ 2 * (z / Real.sqrt (N : ℝ)) * (71 * gap) +
        u ^ 2 * (Real.sqrt (100000 / (N : ℝ) + mixVarConst * Real.exp (5 - a / 8) * ((N : ℝ) ^ (-(1 / 16 : ℝ)))) * gap)) * (t / 2) +
        (256 * Real.pi ^ 3 / (((l : ℝ) + 3) ^ 3 * Real.sqrt (N : ℝ))) * |u| ^ 3 * t)
  have herr_zero : Filter.Tendsto err Filter.atTop (nhds 0) := by
    have hA : Filter.Tendsto (fun l : ℕ =>
        (Real.log (((l + 3) ^ 3 : ℕ) : ℝ) + 2 * a) / Real.sqrt (((l + 3) ^ 3 : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
      have h1 := tendsto_log_div_rpow_zero (show (0 : ℝ) < 1 / 2 by norm_num)
      have h1' : Filter.Tendsto (fun l : ℕ => Real.log (((l + 3) ^ 3 : ℕ) : ℝ) / Real.sqrt (((l + 3) ^ 3 : ℕ) : ℝ))
          Filter.atTop (nhds 0) := by
        simpa [Real.sqrt_eq_rpow] using h1
      have h2 : Filter.Tendsto (fun l : ℕ => (2 * a) / Real.sqrt (((l + 3) ^ 3 : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
        simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hN_lim)).const_mul (2 * a)
      simpa [add_div] using h1'.add h2
    have hB : Filter.Tendsto (fun l : ℕ =>
        Real.sqrt (100000 / (((l + 3) ^ 3 : ℕ) : ℝ) +
          mixVarConst * Real.exp (5 - a / 8) * ((((l + 3) ^ 3 : ℕ) : ℝ)) ^ (-(1 / 16 : ℝ))) *
        (Real.log (((l + 3) ^ 3 : ℕ) : ℝ) + 2 * a)) Filter.atTop (nhds 0) := by
      have hC_pos : 0 < 100000 + mixVarConst * Real.exp (5 - a / 8) := by
        have := mixVarConst_pos; positivity
      have hdom : Filter.Tendsto (fun l : ℕ =>
          Real.sqrt (100000 + mixVarConst * Real.exp (5 - a / 8)) *
            ((Real.log (((l + 3) ^ 3 : ℕ) : ℝ) + 2 * |a|) / ((((l + 3) ^ 3 : ℕ) : ℝ)) ^ (1 / 32 : ℝ)))
          Filter.atTop (nhds 0) := by
        have h1 := tendsto_log_div_rpow_zero (show (0 : ℝ) < 1 / 32 by norm_num)
        have h2 : Filter.Tendsto (fun l : ℕ => (2 * |a|) / ((((l + 3) ^ 3 : ℕ) : ℝ)) ^ (1 / 32 : ℝ))
            Filter.atTop (nhds 0) := by
          have hr := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 32 by norm_num)).comp hN_lim
          have hm := hr.const_mul (2 * |a|)
          rw [mul_zero] at hm
          refine hm.congr' ?_
          filter_upwards with l
          simp only [Function.comp_apply, Real.rpow_neg (by positivity : (0 : ℝ) ≤ (((l + 3) ^ 3 : ℕ) : ℝ)), div_eq_mul_inv]
        have hsum := h1.add h2
        rw [add_zero] at hsum
        simpa [add_div, mul_zero] using hsum.const_mul (Real.sqrt (100000 + mixVarConst * Real.exp (5 - a / 8)))
      refine squeeze_zero_norm' ?_ hdom
      filter_upwards [hlog_lim.eventually (Filter.eventually_ge_atTop (2 * |a|))] with l hlg
      have hN1 : (1 : ℝ) ≤ (((l + 3) ^ 3 : ℕ) : ℝ) := by
        have : 1 ≤ (l + 3) ^ 3 := Nat.one_le_pow 3 (l + 3) (by omega); exact_mod_cast this
      have hNp : (0 : ℝ) < (((l + 3) ^ 3 : ℕ) : ℝ) := by linarith
      have hinv_le : 1 / (((l + 3) ^ 3 : ℕ) : ℝ) ≤ ((((l + 3) ^ 3 : ℕ) : ℝ)) ^ (-(1 / 16 : ℝ)) := by
        rw [one_div, ← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
      have hinside : 100000 / (((l + 3) ^ 3 : ℕ) : ℝ) +
            mixVarConst * Real.exp (5 - a / 8) * ((((l + 3) ^ 3 : ℕ) : ℝ)) ^ (-(1 / 16 : ℝ)) ≤
          (100000 + mixVarConst * Real.exp (5 - a / 8)) * ((((l + 3) ^ 3 : ℕ) : ℝ)) ^ (-(1 / 16 : ℝ)) := by
        have h1 : 100000 / (((l + 3) ^ 3 : ℕ) : ℝ) = 100000 * (1 / (((l + 3) ^ 3 : ℕ) : ℝ)) := by ring
        rw [h1]; nlinarith
      have hsq : Real.sqrt (100000 / (((l + 3) ^ 3 : ℕ) : ℝ) +
            mixVarConst * Real.exp (5 - a / 8) * ((((l + 3) ^ 3 : ℕ) : ℝ)) ^ (-(1 / 16 : ℝ))) ≤
          Real.sqrt (100000 + mixVarConst * Real.exp (5 - a / 8)) * ((((l + 3) ^ 3 : ℕ) : ℝ)) ^ (-(1 / 32 : ℝ)) := by
        refine (Real.sqrt_le_sqrt hinside).trans (le_of_eq ?_)
        rw [Real.sqrt_mul hC_pos.le]
        congr 1
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hNp.le]
        congr 1; norm_num
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
        abs_of_nonneg (by linarith [neg_abs_le a])]
      have hlg_le : Real.log (((l + 3) ^ 3 : ℕ) : ℝ) + 2 * a ≤ Real.log (((l + 3) ^ 3 : ℕ) : ℝ) + 2 * |a| := by
        linarith [le_abs_self a]
      have hmul := mul_le_mul hsq hlg_le (by linarith [neg_abs_le a]) (by positivity)
      refine hmul.trans (le_of_eq ?_)
      rw [Real.rpow_neg hNp.le, div_eq_mul_inv]; ring
    have hC : Filter.Tendsto (fun l : ℕ =>
        (256 * Real.pi ^ 3 / (((l : ℝ) + 3) ^ 3 * Real.sqrt (((l + 3) ^ 3 : ℕ) : ℝ))) * |u| ^ 3 *
          ((Real.log (((l + 3) ^ 3 : ℕ) : ℝ) + 2 * a) / (2 * (1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3))))))
        Filter.atTop (nhds 0) := by
      have hdom : Filter.Tendsto (fun l : ℕ =>
          16 * Real.pi ^ 3 * |u| ^ 3 *
            ((Real.log (((l + 3) ^ 3 : ℕ) : ℝ) + 2 * |a|) / ((((l + 3) ^ 3 : ℕ) : ℝ)) ^ (1 / 2 : ℝ)))
          Filter.atTop (nhds 0) := by
        have h1 := tendsto_log_div_rpow_zero (show (0 : ℝ) < 1 / 2 by norm_num)
        have h2 : Filter.Tendsto (fun l : ℕ => (2 * |a|) / ((((l + 3) ^ 3 : ℕ) : ℝ)) ^ (1 / 2 : ℝ))
            Filter.atTop (nhds 0) := by
          have hr := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).comp hN_lim
          have hm := hr.const_mul (2 * |a|)
          rw [mul_zero] at hm
          refine hm.congr' ?_
          filter_upwards with l
          simp only [Function.comp_apply, Real.rpow_neg (by positivity : (0 : ℝ) ≤ (((l + 3) ^ 3 : ℕ) : ℝ)), div_eq_mul_inv]
        have hsum := h1.add h2
        rw [add_zero] at hsum
        simpa [add_div, mul_zero] using hsum.const_mul (16 * Real.pi ^ 3 * |u| ^ 3)
      refine squeeze_zero_norm' ?_ hdom
      filter_upwards [hlog_lim.eventually (Filter.eventually_ge_atTop (2 * |a|))] with l hlg
      have hR_pos : (0 : ℝ) < (l : ℝ) + 3 := by positivity
      have hN_pos : (0 : ℝ) < (((l + 3) ^ 3 : ℕ) : ℝ) := by positivity
      have hgap_ge := gap_ge_eight_div_Rsq l
      have hgap_pos : 0 < 1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3)) := lt_of_lt_of_le (by positivity) hgap_ge
      have hlg_nn : 0 ≤ Real.log (((l + 3) ^ 3 : ℕ) : ℝ) + 2 * a := by linarith [neg_abs_le a]
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hinv_gap : 1 / (2 * (1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3)))) ≤ ((l : ℝ) + 3) ^ 2 / 16 := by
        have h1 : 16 / ((l : ℝ) + 3) ^ 2 ≤ 2 * (1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3))) := by
          linarith [hgap_ge, show (16 : ℝ) / ((l : ℝ) + 3) ^ 2 = 2 * (8 / ((l : ℝ) + 3) ^ 2) by ring]
        have h2 := one_div_le_one_div_of_le (by positivity : 0 < 16 / ((l : ℝ) + 3) ^ 2) h1
        refine h2.trans (le_of_eq ?_); field_simp
      have hlg_le : Real.log (((l + 3) ^ 3 : ℕ) : ℝ) + 2 * a ≤ Real.log (((l + 3) ^ 3 : ℕ) : ℝ) + 2 * |a| := by
        linarith [le_abs_self a]
      have hdiv_le : (Real.log (((l + 3) ^ 3 : ℕ) : ℝ) + 2 * a) / (2 * (1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3)))) ≤
          (Real.log (((l + 3) ^ 3 : ℕ) : ℝ) + 2 * |a|) * (((l : ℝ) + 3) ^ 2 / 16) := by
        rw [div_eq_mul_one_div]
        exact mul_le_mul hlg_le hinv_gap (by positivity) (by linarith)
      have hmul := mul_le_mul_of_nonneg_left hdiv_le (by positivity : 0 ≤ (256 * Real.pi ^ 3 / (((l : ℝ) + 3) ^ 3 * Real.sqrt (((l + 3) ^ 3 : ℕ) : ℝ))) * |u| ^ 3)
      refine hmul.trans ?_
      have hR1 : (1 : ℝ) ≤ (l : ℝ) + 3 := by linarith
      have hcancel : (256 * Real.pi ^ 3 / (((l : ℝ) + 3) ^ 3 * Real.sqrt (((l + 3) ^ 3 : ℕ) : ℝ))) * |u| ^ 3 *
            ((Real.log (((l + 3) ^ 3 : ℕ) : ℝ) + 2 * |a|) * (((l : ℝ) + 3) ^ 2 / 16)) =
          (1 / ((l : ℝ) + 3)) * (16 * Real.pi ^ 3 * |u| ^ 3 *
            ((Real.log (((l + 3) ^ 3 : ℕ) : ℝ) + 2 * |a|) / ((((l + 3) ^ 3 : ℕ) : ℝ)) ^ (1 / 2 : ℝ))) := by
        rw [← Real.sqrt_eq_rpow]
        have hR_ne : (l : ℝ) + 3 ≠ 0 := hR_pos.ne'
        have hs_ne : Real.sqrt (((l + 3) ^ 3 : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
        field_simp; ring
      rw [hcancel]
      have hle1 : 1 / ((l : ℝ) + 3) ≤ 1 := div_le_one_of_le₀ hR1 hR_pos.le
      have hnn : 0 ≤ 16 * Real.pi ^ 3 * |u| ^ 3 *
          ((Real.log (((l + 3) ^ 3 : ℕ) : ℝ) + 2 * |a|) / ((((l + 3) ^ 3 : ℕ) : ℝ)) ^ (1 / 2 : ℝ)) := by
        have : 0 ≤ Real.log (((l + 3) ^ 3 : ℕ) : ℝ) + 2 * |a| := by linarith [abs_nonneg a]
        positivity
      calc (1 / ((l : ℝ) + 3)) * (16 * Real.pi ^ 3 * |u| ^ 3 *
              ((Real.log (((l + 3) ^ 3 : ℕ) : ℝ) + 2 * |a|) / ((((l + 3) ^ 3 : ℕ) : ℝ)) ^ (1 / 2 : ℝ)))
          ≤ 1 * (16 * Real.pi ^ 3 * |u| ^ 3 *
              ((Real.log (((l + 3) ^ 3 : ℕ) : ℝ) + 2 * |a|) / ((((l + 3) ^ 3 : ℕ) : ℝ)) ^ (1 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_right hle1 hnn
        _ = _ := one_mul _
    have hA' := hA.const_mul (u ^ 2 * z * 71 / 4)
    have hB' := hB.const_mul (u ^ 2 / 4)
    have hsum := ((hA'.add hB').add hC).const_mul (Real.exp (3 * u ^ 2))
    simp only [mul_zero, add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards with l
    have hgap_pos : 0 < 1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3)) :=
      lt_of_lt_of_le (by positivity) (gap_ge_eight_div_Rsq l)
    have hgap_ne : 1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3)) ≠ 0 := hgap_pos.ne'
    dsimp only [err]
    field_simp [hgap_ne]; ring
  have hev_eps : ∀ᶠ l : ℕ in Filter.atTop, (30000 : ℝ) * ((l : ℝ) + 3) ^ (-(4 : ℝ) / 13) ≤ 1 / 2 := by
    have h0 := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 4 / 13 by norm_num)).comp hR_lim
    have h1 := h0.const_mul (30000 : ℝ)
    rw [mul_zero] at h1
    filter_upwards [h1.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with l hl
    simpa [Function.comp_apply, show -((4 : ℝ) / 13) = -(4 : ℝ) / 13 by ring] using hl.le
  have hev_log : ∀ᶠ l : ℕ in Filter.atTop, 80 + 2 * |a| ≤ Real.log (((l + 3) ^ 3 : ℕ) : ℝ) :=
    hlog_lim.eventually (Filter.eventually_ge_atTop (80 + 2 * |a|))
  have hmain_diff : Filter.Tendsto
      (fun l : ℕ =>
        let N : ℕ := (l + 3) ^ 3
        let gap : ℝ := 1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3))
        let t : ℝ := (Real.log (N : ℝ) + 2 * a) / (2 * gap)
        let u0 : ℝ := u * Real.exp (-gap * t)
        Complex.exp ((3 * u ^ 2 : ℝ) : ℂ) *
          (∑ σ : Equiv.Perm (Torus l), ((heatOp l (permAct l) t (deltaVec (1 : Equiv.Perm (Torus l)))).ofLp σ : ℂ) *
            Complex.exp (((u * F_modes l σ : ℝ) : ℂ) * Complex.I)) -
        Complex.exp ((3 * u0 ^ 2 : ℝ) : ℂ) * Complex.exp ((((6 * z * u : ℝ) : ℂ) * Complex.I)))
      Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ herr_zero
    filter_upwards [Filter.eventually_ge_atTop 1, hev_eps, hev_log] with l hl1 heps hlg
    let N : ℕ := (l + 3) ^ 3
    let R : ℝ := (l : ℝ) + 3
    let gap : ℝ := 1 - Real.cos (2 * Real.pi / R)
    let t : ℝ := (Real.log (N : ℝ) + 2 * a) / (2 * gap)
    let u0 : ℝ := u * Real.exp (-gap * t)
    have hR_pos : 0 < R := by dsimp [R]; positivity
    have hN_pos : (0 : ℝ) < (N : ℝ) := by dsimp [N]; positivity
    have hgap_pos : 0 < gap := lt_of_lt_of_le (by positivity) (gap_ge_eight_div_Rsq l)
    have ht_gap : gap * t = (Real.log (N : ℝ) + 2 * a) / 2 := by dsimp [t]; field_simp
    have ht_nn : 0 ≤ t := by
      dsimp only [t]; exact div_nonneg (by linarith [neg_abs_le a]) (by positivity)
    have hR2_gap : R ^ 2 * gap ≤ 20 := by
      have h1 := one_sub_cos_le_half_sq (2 * Real.pi / R)
      have hpi : Real.pi < 3.15 := Real.pi_lt_d2
      have h2 : R ^ 2 * ((2 * Real.pi / R) ^ 2 / 2) = 2 * Real.pi ^ 2 := by field_simp
      have h3 : R ^ 2 * gap ≤ 2 * Real.pi ^ 2 := by
        have := mul_le_mul_of_nonneg_left h1 (sq_nonneg R)
        dsimp only [gap]; linarith
      nlinarith [Real.pi_pos]
    have ht2_ge_R2 : R ^ 2 ≤ t / 2 := by
      have h1 : R ^ 2 * gap ≤ (t / 2) * gap := by
        have hgt : (t / 2) * gap = (Real.log (N : ℝ) + 2 * a) / 4 := by linarith [ht_gap]
        linarith [neg_abs_le a]
      exact le_of_mul_le_mul_right h1 hgap_pos
    have hexp_t : Real.exp (-gap * t) = z / Real.sqrt (N : ℝ) := by
      have harg : -gap * t = -a - (1 / 2 : ℝ) * Real.log (N : ℝ) := by linarith [ht_gap]
      rw [harg, Real.exp_sub, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hN_pos, mul_comm (1 / 2 : ℝ)]
    have hu0F1 : u0 * F_modes l 1 = 6 * z * u := by
      dsimp only [u0]
      rw [hexp_t, F_modes_one]
      have hs_ne : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
      dsimp only [N]; field_simp
    have hinit : ∑ σ : Equiv.Perm (Torus l),
          ((deltaVec (1 : Equiv.Perm (Torus l))).ofLp σ : ℂ) *
            Complex.exp (((u0 * F_modes l σ : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((((6 * z * u : ℝ) : ℂ) * Complex.I)) := by
      rw [Finset.sum_eq_single (1 : Equiv.Perm (Torus l))]
      · simp [deltaVec_apply, hu0F1]
      · intro σ _ hne; simp [deltaVec_apply, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hB1 : ∀ s ∈ Set.Icc (0 : ℝ) (t / 2),
        ∑ σ : Equiv.Perm (Torus l),
          (heatOp l (permAct l) s (deltaVec 1)).ofLp σ * |Q_var l σ - 6 * gap| ≤ 71 * gap := by
      intro s hs
      have hterm : ∀ σ : Equiv.Perm (Torus l),
          (heatOp l (permAct l) s (deltaVec 1)).ofLp σ * |Q_var l σ - 6 * gap| ≤
          (heatOp l (permAct l) s (deltaVec 1)).ofLp σ * (71 * gap) := fun σ => by
        apply mul_le_mul_of_nonneg_left _ (pi_nonneg l hs.1 σ)
        rw [abs_le]
        exact ⟨by linarith [Q_var_nonneg l σ], by linarith [Q_var_le_65_gap l σ]⟩
      calc ∑ σ : Equiv.Perm (Torus l), (heatOp l (permAct l) s (deltaVec 1)).ofLp σ * |Q_var l σ - 6 * gap|
          ≤ ∑ σ : Equiv.Perm (Torus l), (heatOp l (permAct l) s (deltaVec 1)).ofLp σ * (71 * gap) :=
            Finset.sum_le_sum fun σ _ => hterm σ
        _ = (∑ σ : Equiv.Perm (Torus l), (heatOp l (permAct l) s (deltaVec 1)).ofLp σ) * (71 * gap) :=
            (Finset.sum_mul _ _ _).symm
        _ = 71 * gap := by rw [pi_sum_one, one_mul]
    have hB2 : ∀ s ∈ Set.Icc (t / 2) t,
        ∑ σ : Equiv.Perm (Torus l),
          (heatOp l (permAct l) s (deltaVec 1)).ofLp σ * |Q_var l σ - 6 * gap| ≤
        Real.sqrt (100000 / (N : ℝ) + mixVarConst * Real.exp (5 - a / 8) * ((N : ℝ) ^ (-(1 / 16 : ℝ)))) * gap := by
      intro s hs
      have hs0 : 0 ≤ s := by linarith [hs.1, ht_nn]
      have hsR2 : R ^ 2 ≤ s := ht2_ge_R2.trans hs.1
      have hcs := weighted_l1_le_sqrt_l2 (p := fun σ => (heatOp l (permAct l) s (deltaVec 1)).ofLp σ)
        (f := fun σ => Q_var l σ - 6 * gap) (pi_nonneg l hs0) (pi_sum_one l s)
      have hmix := pi_Q_var_sub_6gap_sq l (by omega) heps hsR2
      have hdec : Real.exp (-(1 / 4 : ℝ) * gap * (s - R ^ 2)) ≤
          Real.exp (5 - a / 8) * ((N : ℝ) ^ (-(1 / 16 : ℝ))) := by
        have harg : -(1 / 4 : ℝ) * gap * (s - R ^ 2) ≤ (5 - a / 8) + (-(1 / 16 : ℝ)) * Real.log (N : ℝ) := by
          have h1 : -(1 / 4 : ℝ) * gap * (s - R ^ 2) ≤ -(1 / 4 : ℝ) * gap * (t / 2 - R ^ 2) := by
            have := mul_le_mul_of_nonneg_left hs.1 (show (0 : ℝ) ≤ (1 / 4 : ℝ) * gap by positivity)
            linarith
          have h2 : -(1 / 4 : ℝ) * gap * (t / 2 - R ^ 2) =
              -(1 / 8 : ℝ) * (gap * t) + (1 / 4 : ℝ) * (R ^ 2 * gap) := by ring
          rw [h2, ht_gap] at h1
          linarith
        calc Real.exp (-(1 / 4 : ℝ) * gap * (s - R ^ 2))
            ≤ Real.exp ((5 - a / 8) + (-(1 / 16 : ℝ)) * Real.log (N : ℝ)) := Real.exp_le_exp.mpr harg
          _ = Real.exp (5 - a / 8) * ((N : ℝ) ^ (-(1 / 16 : ℝ))) := by
              rw [Real.exp_add, Real.rpow_def_of_pos hN_pos, mul_comm (-(1 / 16 : ℝ))]
      have hle2 : 100000 * gap ^ 2 / (N : ℝ) + mixVarConst * gap ^ 2 * Real.exp (-(1 / 4 : ℝ) * gap * (s - R ^ 2)) ≤
          (100000 / (N : ℝ) + mixVarConst * Real.exp (5 - a / 8) * ((N : ℝ) ^ (-(1 / 16 : ℝ)))) * gap ^ 2 := by
        have h1 := mul_le_mul_of_nonneg_left hdec (show (0 : ℝ) ≤ mixVarConst * gap ^ 2 by have := mixVarConst_pos; positivity)
        linarith [show 100000 * gap ^ 2 / (N : ℝ) = (100000 / (N : ℝ)) * gap ^ 2 by ring]
      refine hcs.trans ((Real.sqrt_le_sqrt (hmix.trans hle2)).trans (le_of_eq ?_))
      rw [Real.sqrt_mul (by have := mixVarConst_pos; positivity), Real.sqrt_sq hgap_pos.le]
    have hwin := charfun_ode_window l (deltaVec (1 : Equiv.Perm (Torus l)))
      (fun σ => by simp only [deltaVec_apply]; split_ifs <;> norm_num)
      (by
        rw [Finset.sum_eq_single (1 : Equiv.Perm (Torus l))]
        · simp [deltaVec_apply]
        · intro σ _ hne; simp [deltaVec_apply, hne]
        · intro h; exact absurd (Finset.mem_univ _) h)
      ht_nn u (by positivity) (by have := mixVarConst_pos; positivity) gap u0 rfl rfl hB1 hB2
    rw [hinit, hexp_t] at hwin
    exact hwin
  have hu0_zero : Filter.Tendsto
      (fun l : ℕ =>
        let N : ℕ := (l + 3) ^ 3
        let gap : ℝ := 1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3))
        let t : ℝ := (Real.log (N : ℝ) + 2 * a) / (2 * gap)
        u * Real.exp (-gap * t)) Filter.atTop (nhds 0) := by
    have h0 := (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hN_lim)).const_mul (u * z)
    rw [mul_zero] at h0
    refine h0.congr' ?_
    filter_upwards with l
    dsimp only [Function.comp_apply]
    have hN_pos : (0 : ℝ) < (((l + 3) ^ 3 : ℕ) : ℝ) := by positivity
    have hgap_pos : 0 < 1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3)) :=
      lt_of_lt_of_le (by positivity) (gap_ge_eight_div_Rsq l)
    have ht_gap : (1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3))) *
        ((Real.log (((l + 3) ^ 3 : ℕ) : ℝ) + 2 * a) / (2 * (1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3))))) =
        (Real.log (((l + 3) ^ 3 : ℕ) : ℝ) + 2 * a) / 2 := by field_simp
    have harg : -((1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3))) *
        ((Real.log (((l + 3) ^ 3 : ℕ) : ℝ) + 2 * a) / (2 * (1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3)))))) =
        -a - (1 / 2 : ℝ) * Real.log (((l + 3) ^ 3 : ℕ) : ℝ) := by linarith
    have hexp : Real.exp (-(1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3))) *
        ((Real.log (((l + 3) ^ 3 : ℕ) : ℝ) + 2 * a) / (2 * (1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3)))))) =
        z / Real.sqrt (((l + 3) ^ 3 : ℕ) : ℝ) := by
      rw [show -(1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3))) *
          ((Real.log (((l + 3) ^ 3 : ℕ) : ℝ) + 2 * a) / (2 * (1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3))))) =
          -a - (1 / 2 : ℝ) * Real.log (((l + 3) ^ 3 : ℕ) : ℝ) by linarith [harg]]
      rw [Real.exp_sub, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hN_pos, mul_comm (1 / 2 : ℝ)]
    rw [hexp, div_eq_mul_inv]; ring
  have hinit_lim : Filter.Tendsto
      (fun l : ℕ =>
        let N : ℕ := (l + 3) ^ 3
        let gap : ℝ := 1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3))
        let t : ℝ := (Real.log (N : ℝ) + 2 * a) / (2 * gap)
        let u0 : ℝ := u * Real.exp (-gap * t)
        Complex.exp ((3 * u0 ^ 2 : ℝ) : ℂ) * Complex.exp ((((6 * z * u : ℝ) : ℂ) * Complex.I)))
      Filter.atTop (nhds (Complex.exp ((((6 * z * u : ℝ) : ℂ) * Complex.I)))) := by
    have hsq : Filter.Tendsto (fun l : ℕ =>
        let N : ℕ := (l + 3) ^ 3
        let gap : ℝ := 1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3))
        let t : ℝ := (Real.log (N : ℝ) + 2 * a) / (2 * gap)
        3 * (u * Real.exp (-gap * t)) ^ 2) Filter.atTop (nhds 0) := by
      have h := (hu0_zero.mul hu0_zero).const_mul (3 : ℝ)
      rw [mul_zero, mul_zero] at h
      exact h.congr fun l => by dsimp only; ring
    have hexp : Filter.Tendsto (fun l : ℕ =>
        let N : ℕ := (l + 3) ^ 3
        let gap : ℝ := 1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3))
        let t : ℝ := (Real.log (N : ℝ) + 2 * a) / (2 * gap)
        Complex.exp ((3 * (u * Real.exp (-gap * t)) ^ 2 : ℝ) : ℂ)) Filter.atTop (nhds 1) := by
      have h := (Complex.continuous_exp.comp Complex.continuous_ofReal).continuousAt.tendsto.comp hsq
      rw [Function.comp_apply, Complex.ofReal_zero, Complex.exp_zero] at h
      exact h
    have hm := hexp.mul_const (Complex.exp ((((6 * z * u : ℝ) : ℂ) * Complex.I)))
    rw [one_mul] at hm
    exact hm
  have hprod_lim := hmain_diff.add hinit_lim
  rw [zero_add] at hprod_lim
  have hscale := hprod_lim.const_mul (Complex.exp (-((3 * u ^ 2 : ℝ) : ℂ)))
  have htarget : Complex.exp (-((3 * u ^ 2 : ℝ) : ℂ)) * Complex.exp ((((6 * z * u : ℝ) : ℂ) * Complex.I)) =
      Complex.exp ((((6 * Real.exp (-a) * u : ℝ) : ℂ) * Complex.I) - ((3 * u ^ 2 : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; dsimp [z]; ring
  rw [htarget] at hscale
  refine hscale.congr' ?_
  filter_upwards with l
  have hcancel : Complex.exp (-((3 * u ^ 2 : ℝ) : ℂ)) * Complex.exp ((3 * u ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have hsub_add : ∀ x y : ℂ, (x - y) + y = x := fun _ _ => sub_add_cancel _ _
  rw [hsub_add, ← mul_assoc, hcancel, one_mul]

theorem tendsto_charfun_U (u : ℝ) :
    Filter.Tendsto
      (fun l : ℕ =>
        let N : ℕ := (l + 3) ^ 3
        (∑ σ : Equiv.Perm (Torus l), Complex.exp (((u * F_modes l σ : ℝ) : ℂ) * Complex.I)) /
          (N.factorial : ℂ))
      Filter.atTop (nhds (Complex.exp (-((3 * u ^ 2 : ℝ) : ℂ)))) := by
  have hN_lim : Filter.Tendsto (fun l : ℕ => (((l + 3) ^ 3 : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun l => by
      have : l ≤ (l + 3) ^ 3 := le_trans (by omega) (Nat.le_self_pow (by norm_num) (l + 3))
      exact_mod_cast this) tendsto_natCast_atTop_atTop
  let errU (l : ℕ) : ℝ :=
    let N : ℕ := (l + 3) ^ 3
    let gap : ℝ := 1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3))
    let t : ℝ := Real.log (N : ℝ) / (2 * gap)
    Real.exp (3 * u ^ 2) *
      ((u ^ 2 * (1 / Real.sqrt (N : ℝ)) * (Real.sqrt (100000 / (N : ℝ)) * gap) +
        u ^ 2 * (Real.sqrt (100000 / (N : ℝ)) * gap)) * (t / 2) +
        (256 * Real.pi ^ 3 / (((l : ℝ) + 3) ^ 3 * Real.sqrt (N : ℝ))) * |u| ^ 3 * t)
  have herrU_zero : Filter.Tendsto errU Filter.atTop (nhds 0) := by
    have hlog_sqrt : Filter.Tendsto (fun l : ℕ =>
        Real.log (((l + 3) ^ 3 : ℕ) : ℝ) / Real.sqrt (((l + 3) ^ 3 : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
      simpa [Real.sqrt_eq_rpow] using tendsto_log_div_rpow_zero (show (0 : ℝ) < 1 / 2 by norm_num)
    have hdom : Filter.Tendsto (fun l : ℕ =>
        Real.exp (3 * u ^ 2) * (u ^ 2 * Real.sqrt 100000 / 2 + 16 * Real.pi ^ 3 * |u| ^ 3) *
          (Real.log (((l + 3) ^ 3 : ℕ) : ℝ) / Real.sqrt (((l + 3) ^ 3 : ℕ) : ℝ))) Filter.atTop (nhds 0) := by
      simpa [mul_zero] using hlog_sqrt.const_mul (Real.exp (3 * u ^ 2) * (u ^ 2 * Real.sqrt 100000 / 2 + 16 * Real.pi ^ 3 * |u| ^ 3))
    refine squeeze_zero (fun l => by
      dsimp only [errU]
      have hN1 : (1 : ℝ) ≤ (((l + 3) ^ 3 : ℕ) : ℝ) := by
        have : 1 ≤ (l + 3) ^ 3 := Nat.one_le_pow 3 (l + 3) (by omega); exact_mod_cast this
      have hlog_nn : 0 ≤ Real.log (((l + 3) ^ 3 : ℕ) : ℝ) := Real.log_nonneg hN1
      have hgap_pos : 0 < 1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3)) :=
        lt_of_lt_of_le (by positivity) (gap_ge_eight_div_Rsq l)
      positivity) (fun l => ?_) hdom
    dsimp only [errU]
    let N : ℕ := (l + 3) ^ 3
    let R : ℝ := (l : ℝ) + 3
    let gap : ℝ := 1 - Real.cos (2 * Real.pi / R)
    let t : ℝ := Real.log (N : ℝ) / (2 * gap)
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
      have : 1 ≤ N := Nat.one_le_pow 3 (l + 3) (by omega); exact_mod_cast this
    have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
    have hR_pos : 0 < R := by dsimp [R]; positivity
    have hR1 : (1 : ℝ) ≤ R := by dsimp [R]; linarith
    have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
    have hgap_ge := gap_ge_eight_div_Rsq l
    have hgap_pos : 0 < gap := lt_of_lt_of_le (by positivity) hgap_ge
    have hsqrt_le1 : 1 / Real.sqrt (N : ℝ) ≤ 1 := by
      have : 1 ≤ Real.sqrt (N : ℝ) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hN1
      exact div_le_one_of_le₀ this (Real.sqrt_pos.mpr hN_pos).le
    have hgt : gap * (t / 2) = Real.log (N : ℝ) / 4 := by dsimp [t]; field_simp; ring
    have hpart1 : (u ^ 2 * (1 / Real.sqrt (N : ℝ)) * (Real.sqrt (100000 / (N : ℝ)) * gap) +
          u ^ 2 * (Real.sqrt (100000 / (N : ℝ)) * gap)) * (t / 2) ≤
        (u ^ 2 * Real.sqrt 100000 / 2) * (Real.log (N : ℝ) / Real.sqrt (N : ℝ)) := by
      have h1 : (u ^ 2 * (1 / Real.sqrt (N : ℝ)) * (Real.sqrt (100000 / (N : ℝ)) * gap) +
            u ^ 2 * (Real.sqrt (100000 / (N : ℝ)) * gap)) * (t / 2) =
          (1 / Real.sqrt (N : ℝ) + 1) * u ^ 2 * Real.sqrt (100000 / (N : ℝ)) * (gap * (t / 2)) := by ring
      rw [h1, hgt, Real.sqrt_div (by norm_num)]
      have hle2 : 1 / Real.sqrt (N : ℝ) + 1 ≤ 2 := by linarith
      have h2 := mul_le_mul_of_nonneg_right hle2
        (show 0 ≤ u ^ 2 * (Real.sqrt 100000 / Real.sqrt (N : ℝ)) * (Real.log (N : ℝ) / 4) by positivity)
      refine (by linarith [h2] : (1 / Real.sqrt (N : ℝ) + 1) * u ^ 2 * (Real.sqrt 100000 / Real.sqrt (N : ℝ)) * (Real.log (N : ℝ) / 4) ≤
        2 * (u ^ 2 * (Real.sqrt 100000 / Real.sqrt (N : ℝ)) * (Real.log (N : ℝ) / 4))).trans (le_of_eq (by ring))
    have hpart2 : (256 * Real.pi ^ 3 / (R ^ 3 * Real.sqrt (N : ℝ))) * |u| ^ 3 * t ≤
        (16 * Real.pi ^ 3 * |u| ^ 3) * (Real.log (N : ℝ) / Real.sqrt (N : ℝ)) := by
      have hinv : 1 / (2 * gap) ≤ R ^ 2 / 16 := by
        have h1 : 16 / R ^ 2 ≤ 2 * gap := by
          dsimp [R, gap]
          linarith [hgap_ge, show (16 : ℝ) / ((l : ℝ) + 3) ^ 2 = 2 * (8 / ((l : ℝ) + 3) ^ 2) by ring]
        have h2 := one_div_le_one_div_of_le (by positivity : 0 < 16 / R ^ 2) h1
        refine h2.trans (le_of_eq ?_); field_simp
      have ht_le : t ≤ Real.log (N : ℝ) * (R ^ 2 / 16) := by
        dsimp only [t]; rw [div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left hinv hlog_nn
      have hmul := mul_le_mul_of_nonneg_left ht_le
        (show 0 ≤ (256 * Real.pi ^ 3 / (R ^ 3 * Real.sqrt (N : ℝ))) * |u| ^ 3 by positivity)
      refine hmul.trans ?_
      have hR_ne : R ≠ 0 := hR_pos.ne'
      have hs_ne : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
      have hrew : (256 * Real.pi ^ 3 / (R ^ 3 * Real.sqrt (N : ℝ))) * |u| ^ 3 * (Real.log (N : ℝ) * (R ^ 2 / 16)) =
          (1 / R) * ((16 * Real.pi ^ 3 * |u| ^ 3) * (Real.log (N : ℝ) / Real.sqrt (N : ℝ))) := by
        field_simp; ring
      rw [hrew]
      have hle1 : 1 / R ≤ 1 := div_le_one_of_le₀ hR1 hR_pos.le
      have hnn : 0 ≤ (16 * Real.pi ^ 3 * |u| ^ 3) * (Real.log (N : ℝ) / Real.sqrt (N : ℝ)) := by positivity
      calc (1 / R) * ((16 * Real.pi ^ 3 * |u| ^ 3) * (Real.log (N : ℝ) / Real.sqrt (N : ℝ)))
          ≤ 1 * ((16 * Real.pi ^ 3 * |u| ^ 3) * (Real.log (N : ℝ) / Real.sqrt (N : ℝ))) :=
            mul_le_mul_of_nonneg_right hle1 hnn
        _ = _ := one_mul _
    have hadd := add_le_add hpart1 hpart2
    have hmul := mul_le_mul_of_nonneg_left hadd (Real.exp_pos (3 * u ^ 2)).le
    refine hmul.trans (le_of_eq (by ring))
  have hdiff_zero : Filter.Tendsto
      (fun l : ℕ =>
        let N : ℕ := (l + 3) ^ 3
        let gap : ℝ := 1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3))
        let t : ℝ := Real.log (N : ℝ) / (2 * gap)
        let u0 : ℝ := u * Real.exp (-gap * t)
        Complex.exp ((3 * u ^ 2 : ℝ) : ℂ) *
          ((∑ σ : Equiv.Perm (Torus l), Complex.exp (((u * F_modes l σ : ℝ) : ℂ) * Complex.I)) / (N.factorial : ℂ)) -
        Complex.exp ((3 * u0 ^ 2 : ℝ) : ℂ) *
          ((∑ σ : Equiv.Perm (Torus l), Complex.exp (((u0 * F_modes l σ : ℝ) : ℂ) * Complex.I)) / (N.factorial : ℂ)))
      Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ herrU_zero
    filter_upwards with l
    let N : ℕ := (l + 3) ^ 3
    let gap : ℝ := 1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3))
    let t : ℝ := Real.log (N : ℝ) / (2 * gap)
    let u0 : ℝ := u * Real.exp (-gap * t)
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
      have : 1 ≤ N := Nat.one_le_pow 3 (l + 3) (by omega); exact_mod_cast this
    have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
    have hgap_pos : 0 < gap := lt_of_lt_of_le (by positivity) (gap_ge_eight_div_Rsq l)
    have ht_nn : 0 ≤ t := div_nonneg (Real.log_nonneg hN1) (by positivity)
    have hcard : (Fintype.card (Equiv.Perm (Torus l)) : ℝ) = (N.factorial : ℝ) := by
      rw [Fintype.card_perm]; simp [Torus, N]
    have hNf_pos : (0 : ℝ) < (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos N
    let unif : ESpace (Equiv.Perm (Torus l)) := toE fun _ => 1 / (N.factorial : ℝ)
    have hunif_sum : ∑ σ : Equiv.Perm (Torus l), unif.ofLp σ = 1 := by
      simp only [unif, toE, WithLp.ofLp_toLp, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
      field_simp
    have hQ_bd : ∀ s : ℝ,
        ∑ σ : Equiv.Perm (Torus l), (heatOp l (permAct l) s unif).ofLp σ * |Q_var l σ - 6 * gap| ≤
        Real.sqrt (100000 / (N : ℝ)) * gap := by
      intro s
      rw [heatOp_const]
      have hcs := weighted_l1_le_sqrt_l2 (p := fun σ => unif.ofLp σ) (f := fun σ => Q_var l σ - 6 * gap)
        (fun _ => by dsimp [unif, toE]; positivity) hunif_sum
      have hU := U_Q_var_sub_6gap_sq l
      have hsum_eq : ∑ σ : Equiv.Perm (Torus l), unif.ofLp σ * (Q_var l σ - 6 * gap) ^ 2 =
          (∑ σ : Equiv.Perm (Torus l), (Q_var l σ - 6 * gap) ^ 2) / (N.factorial : ℝ) := by
        simp only [unif, toE, WithLp.ofLp_toLp]
        rw [← Finset.mul_sum, one_div, inv_mul_eq_div]
      rw [hsum_eq] at hcs
      refine hcs.trans ((Real.sqrt_le_sqrt hU).trans (le_of_eq ?_))
      have hrew : 100000 * gap ^ 2 / (N : ℝ) = (100000 / (N : ℝ)) * gap ^ 2 := by ring
      rw [hrew, Real.sqrt_mul (by positivity), Real.sqrt_sq hgap_pos.le]
    have hwin := charfun_ode_window l unif (fun _ => by dsimp [unif, toE]; positivity) hunif_sum
      ht_nn u (by positivity) (by positivity) gap u0 rfl rfl (fun s _ => hQ_bd s) (fun s _ => hQ_bd s)
    rw [heatOp_const] at hwin
    have hexp_t : Real.exp (-gap * t) = 1 / Real.sqrt (N : ℝ) := by
      have hgt : -gap * t = -(1 / 2 : ℝ) * Real.log (N : ℝ) := by dsimp [t]; field_simp
      rw [hgt, Real.sqrt_eq_rpow, show (1 : ℝ) / (N : ℝ) ^ (1 / 2 : ℝ) = ((N : ℝ) ^ (1 / 2 : ℝ))⁻¹ from one_div _,
        ← Real.rpow_neg hN_pos.le, Real.rpow_def_of_pos hN_pos]
      congr 1; ring
    have hrew_sum : ∀ v : ℝ,
        ∑ σ : Equiv.Perm (Torus l), (unif.ofLp σ : ℂ) * Complex.exp (((v * F_modes l σ : ℝ) : ℂ) * Complex.I) =
        (∑ σ : Equiv.Perm (Torus l), Complex.exp (((v * F_modes l σ : ℝ) : ℂ) * Complex.I)) / (N.factorial : ℂ) := by
      intro v
      simp only [unif, toE, WithLp.ofLp_toLp, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]
      rw [← Finset.mul_sum, one_div, inv_mul_eq_div]
    rw [hrew_sum u, hrew_sum u0, hexp_t] at hwin
    exact hwin
  have hinit_lim : Filter.Tendsto
      (fun l : ℕ =>
        let N : ℕ := (l + 3) ^ 3
        let gap : ℝ := 1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3))
        let t : ℝ := Real.log (N : ℝ) / (2 * gap)
        let u0 : ℝ := u * Real.exp (-gap * t)
        Complex.exp ((3 * u0 ^ 2 : ℝ) : ℂ) *
          ((∑ σ : Equiv.Perm (Torus l), Complex.exp (((u0 * F_modes l σ : ℝ) : ℂ) * Complex.I)) / (N.factorial : ℂ)))
      Filter.atTop (nhds 1) := by
    have hu0_eq : ∀ l : ℕ,
        let N : ℕ := (l + 3) ^ 3
        let gap : ℝ := 1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3))
        let t : ℝ := Real.log (N : ℝ) / (2 * gap)
        u * Real.exp (-gap * t) = u / Real.sqrt (N : ℝ) := fun l => by
      intro N gap t
      have hN_pos : (0 : ℝ) < (N : ℝ) := by dsimp [N]; positivity
      have hgap_pos : 0 < gap := lt_of_lt_of_le (by positivity) (gap_ge_eight_div_Rsq l)
      have hgt : -gap * t = -(1 / 2 : ℝ) * Real.log (N : ℝ) := by dsimp [t]; field_simp
      rw [hgt, Real.sqrt_eq_rpow,
        show u / (N : ℝ) ^ (1 / 2 : ℝ) = u * ((N : ℝ) ^ (1 / 2 : ℝ))⁻¹ from div_eq_mul_inv _ _,
        ← Real.rpow_neg hN_pos.le, Real.rpow_def_of_pos hN_pos]
      congr 2; ring
    have hfac1 : Filter.Tendsto (fun l : ℕ =>
        Complex.exp ((3 * (u / Real.sqrt (((l + 3) ^ 3 : ℕ) : ℝ)) ^ 2 : ℝ) : ℂ)) Filter.atTop (nhds 1) := by
      have h0 : Filter.Tendsto (fun l : ℕ => u / Real.sqrt (((l + 3) ^ 3 : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
        have h := (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hN_lim)).const_mul u
        rw [mul_zero] at h
        exact h.congr fun l => by simp only [Function.comp_apply, div_eq_mul_inv]
      have hsq : Filter.Tendsto (fun l : ℕ => 3 * (u / Real.sqrt (((l + 3) ^ 3 : ℕ) : ℝ)) ^ 2)
          Filter.atTop (nhds 0) := by
        have h := (h0.mul h0).const_mul (3 : ℝ)
        rw [mul_zero, mul_zero] at h
        exact h.congr fun l => by ring
      have he := (Complex.continuous_exp.comp Complex.continuous_ofReal).continuousAt.tendsto.comp hsq
      rw [Function.comp_apply, Complex.ofReal_zero, Complex.exp_zero] at he
      exact he
    have hfac2 : Filter.Tendsto (fun l : ℕ =>
        (∑ σ : Equiv.Perm (Torus l),
          Complex.exp ((((u / Real.sqrt (((l + 3) ^ 3 : ℕ) : ℝ)) * F_modes l σ : ℝ) : ℂ) * Complex.I)) /
          ((((l + 3) ^ 3).factorial : ℕ) : ℂ)) Filter.atTop (nhds 1) := by
      have hsub_zero : Filter.Tendsto (fun l : ℕ =>
          (∑ σ : Equiv.Perm (Torus l),
            Complex.exp ((((u / Real.sqrt (((l + 3) ^ 3 : ℕ) : ℝ)) * F_modes l σ : ℝ) : ℂ) * Complex.I)) /
            ((((l + 3) ^ 3).factorial : ℕ) : ℂ) - 1) Filter.atTop (nhds 0) := by
        have hdom : Filter.Tendsto (fun l : ℕ => (|u| * Real.sqrt 12) / Real.sqrt (((l + 3) ^ 3 : ℕ) : ℝ))
            Filter.atTop (nhds 0) := by
          simpa [div_eq_mul_inv, mul_zero] using
            (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hN_lim)).const_mul (|u| * Real.sqrt 12)
        refine squeeze_zero_norm' ?_ hdom
        filter_upwards with l
        let N : ℕ := (l + 3) ^ 3
        have hN27 : 27 ≤ N := by
          dsimp only [N]; calc 27 = 3 ^ 3 := by norm_num
            _ ≤ (l + 3) ^ 3 := Nat.pow_le_pow_left (by omega) 3
        have hcardC : (Fintype.card (Equiv.Perm (Torus l)) : ℂ) = (N.factorial : ℂ) := by
          rw [Fintype.card_perm]; simp [Torus, N]
        have hcardR : (Fintype.card (Equiv.Perm (Torus l)) : ℝ) = (N.factorial : ℝ) := by
          rw [Fintype.card_perm]; simp [Torus, N]
        have hNf_pos : (0 : ℝ) < (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos N
        have hNfC_ne : (N.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos N).ne'
        have hrew : (∑ σ : Equiv.Perm (Torus l),
              Complex.exp ((((u / Real.sqrt (N : ℝ)) * F_modes l σ : ℝ) : ℂ) * Complex.I)) / (N.factorial : ℂ) - 1 =
            (∑ σ : Equiv.Perm (Torus l),
              (Complex.exp ((((u / Real.sqrt (N : ℝ)) * F_modes l σ : ℝ) : ℂ) * Complex.I) - 1)) / (N.factorial : ℂ) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
            hcardC, sub_div, div_self hNfC_ne]
        rw [hrew, norm_div, Complex.norm_natCast]
        have hsum_bd : ‖∑ σ : Equiv.Perm (Torus l),
              (Complex.exp ((((u / Real.sqrt (N : ℝ)) * F_modes l σ : ℝ) : ℂ) * Complex.I) - 1)‖ ≤
            (|u| / Real.sqrt (N : ℝ)) * ∑ σ : Equiv.Perm (Torus l), |F_modes l σ| := by
          refine (norm_sum_le _ _).trans ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun σ _ => (norm_exp_I_sub_one_le _).trans (le_of_eq ?_)
          rw [abs_mul, abs_div, abs_of_pos (Real.sqrt_pos.mpr (by dsimp [N]; positivity))]
        have hcs := weighted_l1_le_sqrt_l2 (p := fun _ : Equiv.Perm (Torus l) => 1 / (N.factorial : ℝ))
          (f := F_modes l) (fun _ => by positivity) (by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardR]; field_simp)
        have hL1 : (∑ σ : Equiv.Perm (Torus l), |F_modes l σ|) / (N.factorial : ℝ) ≤ Real.sqrt 12 := by
          have h1 : (∑ σ : Equiv.Perm (Torus l), |F_modes l σ|) / (N.factorial : ℝ) =
              ∑ σ : Equiv.Perm (Torus l), (1 / (N.factorial : ℝ)) * |F_modes l σ| := by
            rw [← Finset.mul_sum, one_div, inv_mul_eq_div]
          have h2 : ∑ σ : Equiv.Perm (Torus l), (1 / (N.factorial : ℝ)) * (F_modes l σ) ^ 2 =
              6 * (N : ℝ) / ((N : ℝ) - 1) := by
            rw [← Finset.mul_sum, one_div, inv_mul_eq_div]; exact U_F_modes_sq l
          rw [h1]
          refine hcs.trans ?_
          rw [h2]
          apply Real.sqrt_le_sqrt
          have hNR : (27 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN27
          rw [div_le_iff₀ (by linarith)]; linarith
        calc ‖∑ σ : Equiv.Perm (Torus l),
              (Complex.exp ((((u / Real.sqrt (N : ℝ)) * F_modes l σ : ℝ) : ℂ) * Complex.I) - 1)‖ / (N.factorial : ℝ)
            ≤ ((|u| / Real.sqrt (N : ℝ)) * ∑ σ : Equiv.Perm (Torus l), |F_modes l σ|) / (N.factorial : ℝ) :=
              div_le_div_of_nonneg_right hsum_bd hNf_pos.le
          _ = (|u| / Real.sqrt (N : ℝ)) * ((∑ σ : Equiv.Perm (Torus l), |F_modes l σ|) / (N.factorial : ℝ)) := by ring
          _ ≤ (|u| / Real.sqrt (N : ℝ)) * Real.sqrt 12 :=
              mul_le_mul_of_nonneg_left hL1 (by positivity)
          _ = (|u| * Real.sqrt 12) / Real.sqrt (N : ℝ) := by ring
      have h1 := hsub_zero.add_const (1 : ℂ)
      rw [zero_add] at h1
      exact h1.congr fun l => sub_add_cancel _ _
    have hmul := hfac1.mul hfac2
    rw [mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards with l
    dsimp only
    rw [hu0_eq l]
  have hprod := hdiff_zero.add hinit_lim
  rw [zero_add] at hprod
  have hscale := hprod.const_mul (Complex.exp (-((3 * u ^ 2 : ℝ) : ℂ)))
  rw [mul_one] at hscale
  refine hscale.congr' ?_
  filter_upwards with l
  have hcancel : Complex.exp (-((3 * u ^ 2 : ℝ) : ℂ)) * Complex.exp ((3 * u ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  rw [sub_add_cancel, ← mul_assoc, hcancel, one_mul]

end CharFunLimits

section SubGaussianMGF

private lemma cosh_le_exp_half_sq (y : ℝ) : Real.cosh y ≤ Real.exp (y ^ 2 / 2) := by
  have hnonneg : ∀ x : ℝ, 0 ≤ x → Real.cosh x ≤ Real.exp (x ^ 2 / 2) := by
    intro x hx
    have h1_mono : MonotoneOn (fun t : ℝ => t * Real.cosh t - Real.sinh t) (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact ((continuous_id.mul Real.continuous_cosh).sub Real.continuous_sinh).continuousOn
      · exact ((differentiable_id.mul Real.differentiable_cosh).sub Real.differentiable_sinh).differentiableOn
      · intro t ht
        have hd : HasDerivAt (fun s : ℝ => s * Real.cosh s - Real.sinh s) (t * Real.sinh t) t := by
          have ha : HasDerivAt (fun s : ℝ => s * Real.cosh s) (1 * Real.cosh t + t * Real.sinh t) t :=
            (hasDerivAt_id t).mul (Real.hasDerivAt_cosh t)
          have hb : HasDerivAt (fun s : ℝ => s * Real.cosh s - Real.sinh s)
              (1 * Real.cosh t + t * Real.sinh t - Real.cosh t) t :=
            ha.sub (Real.hasDerivAt_sinh t)
          convert hb using 1; ring
        rw [hd.deriv]
        have ht0 : 0 ≤ t := Set.mem_Ici.mp (interior_subset ht)
        exact mul_nonneg ht0 (Real.sinh_nonneg_iff.mpr ht0)
    have hsinh_le : ∀ t : ℝ, 0 ≤ t → Real.sinh t ≤ t * Real.cosh t := fun t ht => by
      have := h1_mono (Set.mem_Ici.mpr le_rfl) ht ht
      simp only [zero_mul, Real.sinh_zero, sub_self] at this; linarith
    have h2_mono : MonotoneOn (fun t : ℝ => Real.exp (t ^ 2 / 2) - Real.cosh t) (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact ((Real.continuous_exp.comp ((continuous_pow 2).div_const 2)).sub Real.continuous_cosh).continuousOn
      · exact ((Real.differentiable_exp.comp ((differentiable_pow 2).div_const 2)).sub Real.differentiable_cosh).differentiableOn
      · intro t ht
        have ht0 : 0 ≤ t := Set.mem_Ici.mp (interior_subset ht)
        have hratio_anti : AntitoneOn (fun s : ℝ => Real.log (Real.cosh s) - s ^ 2 / 2) (Set.Ici 0) := by
          apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
          · exact ((Real.continuous_cosh.log fun s => (Real.cosh_pos s).ne').sub
              ((continuous_pow 2).div_const 2)).continuousOn
          · intro s _
            have hd : HasDerivAt (fun r : ℝ => Real.log (Real.cosh r) - r ^ 2 / 2)
                (Real.sinh s / Real.cosh s - s) s := by
              have h1 := (Real.hasDerivAt_cosh s).log (Real.cosh_pos s).ne'
              have h2 : HasDerivAt (fun r : ℝ => r ^ 2 / 2) (2 * s ^ 1 / 2) s :=
                (hasDerivAt_pow 2 s).div_const 2
              convert h1.sub h2 using 1; ring
            exact hd.differentiableAt.differentiableWithinAt
          · intro s hs
            have hs0 : 0 ≤ s := Set.mem_Ici.mp (interior_subset hs)
            have hd : HasDerivAt (fun r : ℝ => Real.log (Real.cosh r) - r ^ 2 / 2)
                (Real.sinh s / Real.cosh s - s) s := by
              have h1 := (Real.hasDerivAt_cosh s).log (Real.cosh_pos s).ne'
              have h2 : HasDerivAt (fun r : ℝ => r ^ 2 / 2) (2 * s ^ 1 / 2) s :=
                (hasDerivAt_pow 2 s).div_const 2
              convert h1.sub h2 using 1; ring
            rw [hd.deriv]
            have hle : Real.sinh s / Real.cosh s ≤ s := (div_le_iff₀ (Real.cosh_pos s)).mpr (hsinh_le s hs0)
            linarith
        have hlog_le : Real.log (Real.cosh t) ≤ t ^ 2 / 2 := by
          have := hratio_anti (Set.mem_Ici.mpr le_rfl) ht0 ht0
          simp only [Real.cosh_zero, Real.log_one, zero_pow (by norm_num : 2 ≠ 0), zero_div, sub_self] at this
          linarith
        have hce : Real.cosh t ≤ Real.exp (t ^ 2 / 2) := by
          rw [← Real.exp_log (Real.cosh_pos t)]; exact Real.exp_le_exp.mpr hlog_le
        have hd : HasDerivAt (fun s : ℝ => Real.exp (s ^ 2 / 2) - Real.cosh s)
            (t * Real.exp (t ^ 2 / 2) - Real.sinh t) t := by
          have h1 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) (2 * t ^ 1 / 2) t :=
            (hasDerivAt_pow 2 t).div_const 2
          have h2 : HasDerivAt (fun s : ℝ => Real.exp (s ^ 2 / 2)) (Real.exp (t ^ 2 / 2) * (2 * t ^ 1 / 2)) t :=
            h1.exp
          have h3 : HasDerivAt (fun s : ℝ => Real.exp (s ^ 2 / 2) - Real.cosh s)
              (Real.exp (t ^ 2 / 2) * (2 * t ^ 1 / 2) - Real.sinh t) t :=
            h2.sub (Real.hasDerivAt_cosh t)
          convert h3 using 1; ring
        rw [hd.deriv]
        have := mul_le_mul_of_nonneg_left hce ht0
        linarith [hsinh_le t ht0]
    have h0 := h2_mono (Set.mem_Ici.mpr le_rfl) hx hx
    simp only [zero_pow (by norm_num : 2 ≠ 0), zero_div, Real.exp_zero, Real.cosh_zero, sub_self] at h0
    linarith
  have h := hnonneg |y| (abs_nonneg y)
  rwa [Real.cosh_abs, sq_abs] at h

private lemma hoeffding_finset_avg {α : Type*} {S : Finset α} (hS : S.Nonempty)
    (f : α → ℝ) {B : ℝ} (hB : 0 ≤ B) (hmean : ∑ x ∈ S, f x = 0)
    (hbd : ∀ x ∈ S, |f x| ≤ B) (u : ℝ) :
    (∑ x ∈ S, Real.exp (u * f x)) / (S.card : ℝ) ≤ Real.exp (u ^ 2 * B ^ 2 / 2) := by
  have hcard_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS.card_pos
  by_cases hB0 : B = 0
  · subst hB0
    have hf0 : ∀ x ∈ S, f x = 0 := fun x hx => abs_nonpos_iff.mp (hbd x hx)
    have hsum : ∑ x ∈ S, Real.exp (u * f x) = (S.card : ℝ) := by
      have : ∀ x ∈ S, Real.exp (u * f x) = 1 := fun x hx => by rw [hf0 x hx, mul_zero, Real.exp_zero]
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsum, div_self hcard_pos.ne']
    simp
  · have hB_pos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
    have hconv : ∀ x ∈ S,
        Real.exp (u * f x) ≤
          ((B - f x) / (2 * B)) * Real.exp (u * (-B)) + ((B + f x) / (2 * B)) * Real.exp (u * B) := by
      intro x hx
      have hle := abs_le.mp (hbd x hx)
      have ha : 0 ≤ (B - f x) / (2 * B) := div_nonneg (by linarith) (by positivity)
      have hb : 0 ≤ (B + f x) / (2 * B) := div_nonneg (by linarith) (by positivity)
      have hab : (B - f x) / (2 * B) + (B + f x) / (2 * B) = 1 := by field_simp; ring
      have hpt := convexOn_exp.2 (Set.mem_univ (u * (-B))) (Set.mem_univ (u * B)) ha hb hab
      have hcomb : ((B - f x) / (2 * B)) * (u * (-B)) + ((B + f x) / (2 * B)) * (u * B) = u * f x := by
        field_simp; ring
      simpa only [smul_eq_mul, hcomb] using hpt
    have hsum := Finset.sum_le_sum hconv
    rw [Finset.sum_add_distrib] at hsum
    have hL1 : ∑ x ∈ S, ((B - f x) / (2 * B)) * Real.exp (u * (-B)) =
        ((S.card : ℝ) / 2) * Real.exp (u * (-B)) := by
      rw [← Finset.sum_mul, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const,
        nsmul_eq_mul, hmean, sub_zero]
      field_simp
    have hL2 : ∑ x ∈ S, ((B + f x) / (2 * B)) * Real.exp (u * B) =
        ((S.card : ℝ) / 2) * Real.exp (u * B) := by
      rw [← Finset.sum_mul, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const,
        nsmul_eq_mul, hmean, add_zero]
      field_simp
    rw [hL1, hL2] at hsum
    have hdiv := div_le_div_of_nonneg_right hsum hcard_pos.le
    have hcosh : (((S.card : ℝ) / 2) * Real.exp (u * (-B)) + ((S.card : ℝ) / 2) * Real.exp (u * B)) / (S.card : ℝ) =
        Real.cosh (u * B) := by
      rw [Real.cosh_eq, show u * (-B) = -(u * B) by ring]
      field_simp; ring
    rw [hcosh] at hdiv
    refine hdiv.trans ((cosh_le_exp_half_sq (u * B)).trans (le_of_eq ?_))
    congr 1; ring

private lemma F_modes_any_swap_bound (l : ℕ) (σ : Equiv.Perm (Torus l)) (y₁ y₂ : Torus l) :
    |F_modes l (σ.trans (Equiv.swap y₁ y₂)) - F_modes l σ| ≤
      24 / Real.sqrt (((l + 3) ^ 3 : ℕ) : ℝ) := by
  unfold F_modes
  rw [← sub_div, ← Finset.sum_sub_distrib, abs_div,
    abs_of_pos (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < (((l + 3) ^ 3 : ℕ) : ℝ)))]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  let x1 := σ⁻¹ y₁
  let x2 := σ⁻¹ y₂
  have hterm : ∀ x : Torus l,
      |(∑ i : Fin 3, 2 * Real.cos (2 * Real.pi * ((((σ.trans (Equiv.swap y₁ y₂)) x i).val : ℝ) - ((x i).val : ℝ)) / ((l : ℝ) + 3))) -
       (∑ i : Fin 3, 2 * Real.cos (2 * Real.pi * (((σ x i).val : ℝ) - ((x i).val : ℝ)) / ((l : ℝ) + 3)))| ≤
      if x = x1 ∨ x = x2 then 12 else 0 := by
    intro x
    by_cases hx : x = x1 ∨ x = x2
    · rw [ite_eq_left_iff.mpr fun h => absurd hx h, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have h3 : ∑ i : Fin 3,
          |2 * Real.cos (2 * Real.pi * ((((σ.trans (Equiv.swap y₁ y₂)) x i).val : ℝ) - ((x i).val : ℝ)) / ((l : ℝ) + 3)) -
           2 * Real.cos (2 * Real.pi * (((σ x i).val : ℝ) - ((x i).val : ℝ)) / ((l : ℝ) + 3))| ≤
          ∑ _i : Fin 3, (4 : ℝ) := Finset.sum_le_sum fun i _ => by
        have h1 := Real.abs_cos_le_one (2 * Real.pi * ((((σ.trans (Equiv.swap y₁ y₂)) x i).val : ℝ) - ((x i).val : ℝ)) / ((l : ℝ) + 3))
        have h2 := Real.abs_cos_le_one (2 * Real.pi * (((σ x i).val : ℝ) - ((x i).val : ℝ)) / ((l : ℝ) + 3))
        have htri := abs_sub
          (2 * Real.cos (2 * Real.pi * ((((σ.trans (Equiv.swap y₁ y₂)) x i).val : ℝ) - ((x i).val : ℝ)) / ((l : ℝ) + 3)))
          (2 * Real.cos (2 * Real.pi * (((σ x i).val : ℝ) - ((x i).val : ℝ)) / ((l : ℝ) + 3)))
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
        linarith
      exact h3.trans (by simp; norm_num)
    · rw [ite_eq_right_iff.mpr fun h => absurd h hx]
      push Not at hx
      have hne1 : σ x ≠ y₁ := fun h => hx.1 (by dsimp only [x1]; rw [← h]; exact (σ.symm_apply_apply x).symm)
      have hne2 : σ x ≠ y₂ := fun h => hx.2 (by dsimp only [x2]; rw [← h]; exact (σ.symm_apply_apply x).symm)
      have heq : (σ.trans (Equiv.swap y₁ y₂)) x = σ x := by
        simp only [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
      rw [heq, sub_self, abs_zero]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hterm x
  refine hsum.trans ?_
  have hfilt : ∑ x : Torus l, (if x = x1 ∨ x = x2 then (12 : ℝ) else 0) =
      ∑ _x ∈ ({x1, x2} : Finset (Torus l)), (12 : ℝ) := by
    rw [← Finset.sum_subset (Finset.subset_univ ({x1, x2} : Finset (Torus l)))]
    · apply Finset.sum_congr rfl; intro x hx
      have : x = x1 ∨ x = x2 := by simpa using hx
      simp [this]
    · intro x _ hx
      have : ¬ (x = x1 ∨ x = x2) := by simpa using hx
      simp [this]
  rw [hfilt, Finset.sum_const, nsmul_eq_mul]
  have hcard : (({x1, x2} : Finset (Torus l)).card : ℝ) ≤ 2 := by
    exact_mod_cast (Finset.card_insert_le x1 {x2}).trans (by simp)
  linarith

private lemma U_F_modes_zero (l : ℕ) :
    ∑ σ : Equiv.Perm (Torus l), F_modes l σ = 0 := by
  unfold F_modes
  rw [← Finset.sum_div, Finset.sum_comm]
  have hinner : ∀ x : Torus l,
      ∑ σ : Equiv.Perm (Torus l), ∑ i : Fin 3,
        2 * Real.cos (2 * Real.pi * (((σ x i).val : ℝ) - ((x i).val : ℝ)) / ((l : ℝ) + 3)) = 0 := by
    intro x
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero; intro i _
    let x1 : OmegaK l 1 := ⟨fun _ => x, fun a b _ => Subsingleton.elim a b⟩
    have hev := U_eval_omegaK_card l 1 x1 (fun z =>
      2 * Real.cos (2 * Real.pi * (((z.1 0 i).val : ℝ) - ((x i).val : ℝ)) / ((l : ℝ) + 3)))
    have hsum_zero : ∑ z : OmegaK l 1,
        2 * Real.cos (2 * Real.pi * (((z.1 0 i).val : ℝ) - ((x i).val : ℝ)) / ((l : ℝ) + 3)) = 0 := by
      have hbij : ∑ z : OmegaK l 1,
          2 * Real.cos (2 * Real.pi * (((z.1 0 i).val : ℝ) - ((x i).val : ℝ)) / ((l : ℝ) + 3)) =
          ∑ u : Torus l, 2 * Real.cos (2 * Real.pi * (((u i).val : ℝ) - ((x i).val : ℝ)) / ((l : ℝ) + 3)) := by
        let e1 : OmegaK l 1 ≃ Torus l :=
          { toFun := fun z => z.1 0
            invFun := fun u => ⟨fun _ => u, fun a b _ => Subsingleton.elim a b⟩
            left_inv := fun z => by apply Subtype.ext; funext j; rw [Subsingleton.elim j 0]
            right_inv := fun _ => rfl }
        exact Fintype.sum_equiv e1
          (fun z => 2 * Real.cos (2 * Real.pi * (((z.1 0 i).val : ℝ) - ((x i).val : ℝ)) / ((l : ℝ) + 3)))
          (fun u => 2 * Real.cos (2 * Real.pi * (((u i).val : ℝ) - ((x i).val : ℝ)) / ((l : ℝ) + 3)))
          fun _ => rfl
      rw [hbij]
      have hcos : ∀ u : Torus l,
          2 * Real.cos (2 * Real.pi * (((u i).val : ℝ) - ((x i).val : ℝ)) / ((l : ℝ) + 3)) =
          2 * Real.cos (2 * Real.pi * ((x i).val : ℝ) / ((l : ℝ) + 3)) *
            Real.cos (2 * Real.pi * ((u i).val : ℝ) / ((l : ℝ) + 3)) +
          2 * Real.sin (2 * Real.pi * ((x i).val : ℝ) / ((l : ℝ) + 3)) *
            Real.sin (2 * Real.pi * ((u i).val : ℝ) / ((l : ℝ) + 3)) := fun u => by
        have harg : 2 * Real.pi * (((u i).val : ℝ) - ((x i).val : ℝ)) / ((l : ℝ) + 3) =
            2 * Real.pi * ((u i).val : ℝ) / ((l : ℝ) + 3) -
            2 * Real.pi * ((x i).val : ℝ) / ((l : ℝ) + 3) := by ring
        rw [harg, Real.cos_sub]; ring
      simp_rw [hcos, Finset.sum_add_distrib, ← Finset.mul_sum]
      have h1D : ∑ y : ZMod (l + 3), Real.cos (2 * Real.pi * (y.val : ℝ) / ((l : ℝ) + 3)) = 0 ∧
          ∑ y : ZMod (l + 3), Real.sin (2 * Real.pi * (y.val : ℝ) / ((l : ℝ) + 3)) = 0 := by
        have horth := zmodChar_sum_orth l 1 0
        have : Fact (1 < l + 3) := ⟨by omega⟩
        have h1ne : (1 : ZMod (l + 3)) ≠ 0 := fun h => by
          have := congr_arg ZMod.val h
          rw [ZMod.val_one, ZMod.val_zero] at this; omega
        rw [ite_eq_right_iff.mpr fun h => absurd h h1ne] at horth
        have hterm : ∀ y : ZMod (l + 3),
            zmodChar (l + 3) 1 y * starRingEnd ℂ (zmodChar (l + 3) 0 y) =
            Complex.exp (((2 * Real.pi * (y.val : ℝ) / ((l : ℝ) + 3) : ℝ) : ℂ) * Complex.I) := fun y => by
          unfold zmodChar
          rw [ZMod.val_zero, ZMod.val_one]
          simp only [Nat.cast_zero, zero_mul, zero_div, Complex.ofReal_zero, mul_zero,
            Complex.exp_zero, map_one, mul_one, Nat.cast_one]
          congr 2; push_cast; ring
        simp_rw [hterm] at horth
        have hre := congr_arg Complex.re horth
        have him := congr_arg Complex.im horth
        rw [Complex.re_sum, Complex.zero_re] at hre
        rw [Complex.im_sum, Complex.zero_im] at him
        have hcr : ∀ y : ZMod (l + 3),
            (Complex.exp (((2 * Real.pi * (y.val : ℝ) / ((l : ℝ) + 3) : ℝ) : ℂ) * Complex.I)).re =
            Real.cos (2 * Real.pi * (y.val : ℝ) / ((l : ℝ) + 3)) := fun y => by
          rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
          simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
            Complex.ofReal_im]; ring
        have hci : ∀ y : ZMod (l + 3),
            (Complex.exp (((2 * Real.pi * (y.val : ℝ) / ((l : ℝ) + 3) : ℝ) : ℂ) * Complex.I)).im =
            Real.sin (2 * Real.pi * (y.val : ℝ) / ((l : ℝ) + 3)) := fun y => by
          rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
          simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
            Complex.ofReal_re]; ring
        simp_rw [hcr] at hre; simp_rw [hci] at him
        exact ⟨hre, him⟩
      have hprod_sum : ∀ g : ZMod (l + 3) → ℝ,
          ∑ u : Torus l, g (u i) = ∏ j : Fin 3, ∑ y : ZMod (l + 3), if j = i then g y else 1 := by
        intro g
        have hf : ∀ u : Torus l, g (u i) = ∏ j : Fin 3, if j = i then g (u j) else 1 := fun u => by
          rw [Finset.prod_eq_single i]
          · simp
          · intro j _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ i) h
        simp_rw [hf]
        exact (Fintype.prod_sum (fun (j : Fin 3) (y : ZMod (l + 3)) => if j = i then g y else 1)).symm
      have h1 : ∑ u : Torus l, Real.cos (2 * Real.pi * ((u i).val : ℝ) / ((l : ℝ) + 3)) = 0 := by
        rw [hprod_sum (fun y => Real.cos (2 * Real.pi * (y.val : ℝ) / ((l : ℝ) + 3)))]
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        simp only [ite_true]; exact h1D.1
      have h2 : ∑ u : Torus l, Real.sin (2 * Real.pi * ((u i).val : ℝ) / ((l : ℝ) + 3)) = 0 := by
        rw [hprod_sum (fun y => Real.sin (2 * Real.pi * (y.val : ℝ) / ((l : ℝ) + 3)))]
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        simp only [ite_true]; exact h1D.2
      rw [h1, h2, mul_zero, mul_zero, add_zero]
    rw [hsum_zero, mul_zero] at hev
    have hcard_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Torus l)) : ℝ) := by exact_mod_cast Fintype.card_pos
    exact (div_eq_zero_iff.mp hev).resolve_right hcard_pos.ne'
  simp_rw [hinner, Finset.sum_const_zero, zero_div]

private lemma azuma_perm_induction (l : ℕ) (eN : Fin ((l + 3) ^ 3) ≃ Torus l) (u : ℝ) :
    ∀ d : ℕ, ∀ (m : ℕ) (hm : m + d = (l + 3) ^ 3) (p : Fin m → Torus l) (_hp : Function.Injective p),
      let Fib : Finset (Equiv.Perm (Torus l)) :=
        Finset.univ.filter fun σ => ∀ j : Fin m, σ (eN ⟨j.1, by omega⟩) = p j
      let avg : ℝ := (∑ σ ∈ Fib, F_modes l σ) / (Fib.card : ℝ)
      (∑ σ ∈ Fib, Real.exp (u * (F_modes l σ - avg))) / (Fib.card : ℝ) ≤
        Real.exp (u ^ 2 * (24 / Real.sqrt (((l + 3) ^ 3 : ℕ) : ℝ)) ^ 2 / 2 * (d : ℝ)) := by
  intro d
  induction d with
  | zero =>
    intro m hm p hp Fib avg
    have hm_eq : m = (l + 3) ^ 3 := by omega
    have hsub : ∀ σ₁ ∈ Fib, ∀ σ₂ ∈ Fib, σ₁ = σ₂ := by
      intro σ₁ h1 σ₂ h2
      refine Equiv.ext fun x => ?_
      let idx := eN.symm x
      have hlt : idx.1 < m := by omega
      have h1' := (Finset.mem_filter.mp h1).2 ⟨idx.1, hlt⟩
      have h2' := (Finset.mem_filter.mp h2).2 ⟨idx.1, hlt⟩
      have he : eN ⟨idx.1, by omega⟩ = x := by
        have : (⟨idx.1, by omega⟩ : Fin ((l + 3) ^ 3)) = idx := Fin.ext rfl
        rw [this]; exact eN.apply_symm_apply x
      rw [he] at h1' h2'
      exact h1'.trans h2'.symm
    have hne : Fib.Nonempty := by
      let x0 : OmegaK l m := ⟨fun j => eN ⟨j.1, by omega⟩, fun a b h => by
        have := eN.injective h; ext; exact congr_arg (Fin.val : Fin ((l + 3) ^ 3) → ℕ) this⟩
      obtain ⟨ρ, hρ⟩ := exists_perm_mapping l m x0 ⟨p, hp⟩
      exact ⟨ρ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hρ⟩⟩
    obtain ⟨σ₀, hσ₀⟩ := hne
    have hFib_eq : Fib = {σ₀} := by
      ext σ; simp only [Finset.mem_singleton]
      exact ⟨fun h => hsub σ h σ₀ hσ₀, fun h => h ▸ hσ₀⟩
    dsimp only [avg]
    rw [hFib_eq]
    simp
  | succ d ih =>
    intro m hm p hp Fib avg
    let xm : Torus l := eN ⟨m, by omega⟩
    let Rem : Finset (Torus l) := Finset.univ \ (Finset.univ.image p)
    have hRem_card : Rem.card = d + 1 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
        Finset.card_image_of_injective _ hp, Finset.card_univ, Fintype.card_fin]
      have hT : Fintype.card (Torus l) = (l + 3) ^ 3 := by simp [Torus]
      rw [hT]; omega
    have hRem_ne : Rem.Nonempty := Finset.card_pos.mp (by omega)
    let extP (y : Torus l) : Fin (m + 1) → Torus l := fun j =>
      if h : j.1 < m then p ⟨j.1, h⟩ else y
    have hextP_inj : ∀ y ∈ Rem, Function.Injective (extP y) := by
      intro y hy a b hab
      have hy_not : y ∉ Finset.univ.image p := (Finset.mem_sdiff.mp hy).2
      dsimp only [extP] at hab
      split_ifs at hab with ha hb hb
      · have := hp hab; ext; exact congr_arg (Fin.val : Fin m → ℕ) this
      · exfalso; exact hy_not (Finset.mem_image.mpr ⟨⟨a.1, ha⟩, Finset.mem_univ _, hab⟩)
      · exfalso; exact hy_not (Finset.mem_image.mpr ⟨⟨b.1, hb⟩, Finset.mem_univ _, hab.symm⟩)
      · ext; omega
    let FibY (y : Torus l) : Finset (Equiv.Perm (Torus l)) :=
      Finset.univ.filter fun σ => ∀ j : Fin (m + 1), σ (eN ⟨j.1, by omega⟩) = extP y j
    let avgY (y : Torus l) : ℝ := (∑ σ ∈ FibY y, F_modes l σ) / ((FibY y).card : ℝ)
    have hFibY_ne : ∀ y ∈ Rem, (FibY y).Nonempty := by
      intro y hy
      let x0 : OmegaK l (m + 1) := ⟨fun j => eN ⟨j.1, by omega⟩, fun a b h => by
        have := eN.injective h; ext; exact congr_arg (Fin.val : Fin ((l + 3) ^ 3) → ℕ) this⟩
      obtain ⟨ρ, hρ⟩ := exists_perm_mapping l (m + 1) x0 ⟨extP y, hextP_inj y hy⟩
      exact ⟨ρ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hρ⟩⟩
    have hswap_bij : ∀ y₁ ∈ Rem, ∀ y₂ ∈ Rem,
        (FibY y₁).card = (FibY y₂).card ∧ |avgY y₁ - avgY y₂| ≤ 24 / Real.sqrt (((l + 3) ^ 3 : ℕ) : ℝ) := by
      intro y₁ hy₁ y₂ hy₂
      have hnot1 : y₁ ∉ Finset.univ.image p := (Finset.mem_sdiff.mp hy₁).2
      have hnot2 : y₂ ∉ Finset.univ.image p := (Finset.mem_sdiff.mp hy₂).2
      have hmap : ∀ σ ∈ FibY y₁, σ.trans (Equiv.swap y₁ y₂) ∈ FibY y₂ := by
        intro σ hσ
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩
        have hj := (Finset.mem_filter.mp hσ).2 j
        change Equiv.swap y₁ y₂ (σ (eN ⟨j.1, by omega⟩)) = extP y₂ j
        rw [hj]
        dsimp only [extP]
        by_cases hlt : j.1 < m
        · simp only [hlt, ↓reduceDIte]
          have hne1 : p ⟨j.1, hlt⟩ ≠ y₁ := fun h => hnot1 (Finset.mem_image.mpr ⟨⟨j.1, hlt⟩, Finset.mem_univ _, h⟩)
          have hne2 : p ⟨j.1, hlt⟩ ≠ y₂ := fun h => hnot2 (Finset.mem_image.mpr ⟨⟨j.1, hlt⟩, Finset.mem_univ _, h⟩)
          exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
        · simp only [hlt, ↓reduceDIte, Equiv.swap_apply_left]
      have hmap_inv : ∀ τ ∈ FibY y₂, τ.trans (Equiv.swap y₁ y₂) ∈ FibY y₁ := by
        intro τ hτ
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩
        have hj := (Finset.mem_filter.mp hτ).2 j
        change Equiv.swap y₁ y₂ (τ (eN ⟨j.1, by omega⟩)) = extP y₁ j
        rw [hj]
        dsimp only [extP]
        by_cases hlt : j.1 < m
        · simp only [hlt, ↓reduceDIte]
          have hne1 : p ⟨j.1, hlt⟩ ≠ y₁ := fun h => hnot1 (Finset.mem_image.mpr ⟨⟨j.1, hlt⟩, Finset.mem_univ _, h⟩)
          have hne2 : p ⟨j.1, hlt⟩ ≠ y₂ := fun h => hnot2 (Finset.mem_image.mpr ⟨⟨j.1, hlt⟩, Finset.mem_univ _, h⟩)
          exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
        · simp only [hlt, ↓reduceDIte, Equiv.swap_apply_right]
      have hcard_eq : (FibY y₁).card = (FibY y₂).card :=
        Finset.card_bij (fun σ _ => σ.trans (Equiv.swap y₁ y₂)) hmap
          (fun σ₁ _ σ₂ _ h => by
            refine Equiv.ext fun x => ?_
            have := congr_arg (fun τ : Equiv.Perm (Torus l) => Equiv.swap y₁ y₂ (τ x)) h
            simpa [Equiv.trans_apply] using this)
          (fun τ hτ => ⟨τ.trans (Equiv.swap y₁ y₂), hmap_inv τ hτ, by
            refine Equiv.ext fun x => ?_; simp [Equiv.trans_apply]⟩)
      have hsum_eq : ∑ τ ∈ FibY y₂, F_modes l τ = ∑ σ ∈ FibY y₁, F_modes l (σ.trans (Equiv.swap y₁ y₂)) := by
        symm
        refine Finset.sum_bij (fun σ _ => σ.trans (Equiv.swap y₁ y₂)) hmap
          (fun σ₁ _ σ₂ _ h => by
            refine Equiv.ext fun x => ?_
            have := congr_arg (fun τ : Equiv.Perm (Torus l) => Equiv.swap y₁ y₂ (τ x)) h
            simpa [Equiv.trans_apply] using this)
          (fun τ hτ => ⟨τ.trans (Equiv.swap y₁ y₂), hmap_inv τ hτ, by
            refine Equiv.ext fun x => ?_; simp [Equiv.trans_apply]⟩)
          (fun _ _ => rfl)
      refine ⟨hcard_eq, ?_⟩
      have hc_pos : (0 : ℝ) < ((FibY y₁).card : ℝ) := by exact_mod_cast (hFibY_ne y₁ hy₁).card_pos
      dsimp only [avgY]
      rw [← hcard_eq, hsum_eq, ← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hc_pos,
        div_le_iff₀ hc_pos]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hs : ∑ σ ∈ FibY y₁, |F_modes l σ - F_modes l (σ.trans (Equiv.swap y₁ y₂))| ≤
          ∑ _σ ∈ FibY y₁, 24 / Real.sqrt (((l + 3) ^ 3 : ℕ) : ℝ) :=
        Finset.sum_le_sum fun σ _ => by
          rw [abs_sub_comm]; exact F_modes_any_swap_bound l σ y₁ y₂
      rw [Finset.sum_const, nsmul_eq_mul] at hs
      linarith
    have ⟨y₀, hy₀⟩ := hRem_ne
    have hpart_fib : ∀ g : Equiv.Perm (Torus l) → ℝ,
        ∑ σ ∈ Fib, g σ = ∑ y ∈ Rem, ∑ σ ∈ FibY y, g σ := by
      intro g
      rw [← Finset.sum_fiberwise_of_maps_to (s := Fib) (t := Rem) (g := fun σ => σ xm)]
      · apply Finset.sum_congr rfl; intro y hy
        apply Finset.sum_congr _ fun _ _ => rfl
        ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fib, FibY]
        constructor
        · intro ⟨h1, h2⟩ j
          dsimp only [extP]
          by_cases hlt : j.1 < m
          · simp only [hlt, ↓reduceDIte]; exact h1 ⟨j.1, hlt⟩
          · simp only [hlt, ↓reduceDIte]
            have hj_eq : j.1 = m := by omega
            have he : (⟨j.1, by omega⟩ : Fin ((l + 3) ^ 3)) = ⟨m, by omega⟩ := Fin.ext hj_eq
            rw [he]; exact h2
        · intro h
          refine ⟨fun j => ?_, ?_⟩
          · have h1 := h ⟨j.1, by omega⟩
            have hjlt : j.1 < m := j.2
            simpa only [extP, hjlt, ↓reduceDIte] using h1
          · have h2 := h ⟨m, by omega⟩
            have hnot : ¬ m < m := by omega
            simpa only [extP, hnot, ↓reduceDIte] using h2
      · intro σ hσ
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem => ?_⟩
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
        have h1 := (Finset.mem_filter.mp hσ).2 j
        have h2 : σ (eN ⟨j.1, by omega⟩) = σ xm := h1.trans hj
        have h3 := eN.injective (σ.injective h2)
        have h4 := congr_arg (Fin.val : Fin ((l + 3) ^ 3) → ℕ) h3
        dsimp at h4; omega
    have hFib_card : (Fib.card : ℝ) = (Rem.card : ℝ) * ((FibY y₀).card : ℝ) := by
      have h1 := hpart_fib (fun _ => (1 : ℝ))
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h1
      have hc : ∀ y ∈ Rem, ((FibY y).card : ℝ) = ((FibY y₀).card : ℝ) := fun y hy => by
        exact_mod_cast (hswap_bij y hy y₀ hy₀).1
      rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul] at h1
      exact h1
    have havg_eq : avg = (∑ y ∈ Rem, avgY y) / (Rem.card : ℝ) := by
      dsimp only [avg, avgY]
      rw [hpart_fib, hFib_card]
      have hRem_pos : (0 : ℝ) < (Rem.card : ℝ) := by exact_mod_cast hRem_ne.card_pos
      have hc0_pos : (0 : ℝ) < ((FibY y₀).card : ℝ) := by exact_mod_cast (hFibY_ne y₀ hy₀).card_pos
      have hrew : ∑ y ∈ Rem, (∑ σ ∈ FibY y, F_modes l σ) / ((FibY y).card : ℝ) =
          (∑ y ∈ Rem, ∑ σ ∈ FibY y, F_modes l σ) / ((FibY y₀).card : ℝ) := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl; intro y hy
        have hc : ((FibY y).card : ℝ) = ((FibY y₀).card : ℝ) := by
          exact_mod_cast (hswap_bij y hy y₀ hy₀).1
        rw [hc]
      rw [hrew, div_div, mul_comm]
    have hmean_diff : ∑ y ∈ Rem, (avgY y - avg) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, havg_eq]
      have hRem_ne0 : (Rem.card : ℝ) ≠ 0 := by exact_mod_cast hRem_ne.card_pos.ne'
      field_simp; ring
    have hbd_diff : ∀ y ∈ Rem, |avgY y - avg| ≤ 24 / Real.sqrt (((l + 3) ^ 3 : ℕ) : ℝ) := by
      intro y hy
      have hRem_pos : (0 : ℝ) < (Rem.card : ℝ) := by exact_mod_cast hRem_ne.card_pos
      have hrew : avgY y - avg = (∑ y' ∈ Rem, (avgY y - avgY y')) / (Rem.card : ℝ) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, sub_div,
          mul_div_cancel_left₀ _ hRem_pos.ne', havg_eq]
      rw [hrew, abs_div, abs_of_pos hRem_pos, div_le_iff₀ hRem_pos]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hs := Finset.sum_le_sum fun y' hy' => (hswap_bij y hy y' hy').2
      rw [Finset.sum_const, nsmul_eq_mul] at hs
      linarith
    have hhoeff := hoeffding_finset_avg hRem_ne (fun y => avgY y - avg)
      (by positivity) hmean_diff hbd_diff u
    have hRem_pos : (0 : ℝ) < (Rem.card : ℝ) := by exact_mod_cast hRem_ne.card_pos
    have hc0_pos : (0 : ℝ) < ((FibY y₀).card : ℝ) := by exact_mod_cast (hFibY_ne y₀ hy₀).card_pos
    rw [hpart_fib, hFib_card]
    have hstep_y : ∀ y ∈ Rem,
        (∑ σ ∈ FibY y, Real.exp (u * (F_modes l σ - avg))) / ((FibY y₀).card : ℝ) ≤
        Real.exp (u * (avgY y - avg)) *
          Real.exp (u ^ 2 * (24 / Real.sqrt (((l + 3) ^ 3 : ℕ) : ℝ)) ^ 2 / 2 * (d : ℝ)) := by
      intro y hy
      have hcard_y : ((FibY y).card : ℝ) = ((FibY y₀).card : ℝ) := by
        exact_mod_cast (hswap_bij y hy y₀ hy₀).1
      rw [← hcard_y]
      have hfac : ∑ σ ∈ FibY y, Real.exp (u * (F_modes l σ - avg)) =
          Real.exp (u * (avgY y - avg)) * ∑ σ ∈ FibY y, Real.exp (u * (F_modes l σ - avgY y)) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro σ _
        rw [← Real.exp_add]; congr 1; ring
      rw [hfac, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (ih (m + 1) (by omega) (extP y) (hextP_inj y hy)) (Real.exp_pos _).le
    have hdiv_all : (∑ y ∈ Rem, ∑ σ ∈ FibY y, Real.exp (u * (F_modes l σ - avg))) /
          ((Rem.card : ℝ) * ((FibY y₀).card : ℝ)) =
        (∑ y ∈ Rem, (∑ σ ∈ FibY y, Real.exp (u * (F_modes l σ - avg))) / ((FibY y₀).card : ℝ)) / (Rem.card : ℝ) := by
      rw [Finset.sum_div]
      conv_rhs => rw [Finset.sum_div]
      apply Finset.sum_congr rfl; intro y _
      rw [div_div, mul_comm]
    rw [hdiv_all]
    have hsum_le := Finset.sum_le_sum hstep_y
    rw [← Finset.sum_mul] at hsum_le
    have h1 := div_le_div_of_nonneg_right hsum_le hRem_pos.le
    rw [mul_div_right_comm] at h1
    refine h1.trans ((mul_le_mul_of_nonneg_right hhoeff (Real.exp_pos _).le).trans (le_of_eq ?_))
    rw [← Real.exp_add]; congr 1; push_cast; ring

theorem U_exp_F_modes_le (l : ℕ) (u : ℝ) :
    let N : ℕ := (l + 3) ^ 3
    (∑ σ : Equiv.Perm (Torus l), Real.exp (u * F_modes l σ)) / (N.factorial : ℝ) ≤
      Real.exp (288 * u ^ 2) := by
  intro N
  have hT : Fintype.card (Torus l) = N := by simp [Torus, N]
  let eN : Fin N ≃ Torus l := (Fintype.equivFinOfCardEq hT).symm
  have haz := azuma_perm_induction l eN u N 0 (by omega) Fin.elim0 (fun a => a.elim0)
  have hFib : (Finset.univ.filter fun σ : Equiv.Perm (Torus l) => ∀ j : Fin 0, σ (eN ⟨j.1, by omega⟩) = Fin.elim0 j) =
      Finset.univ := by
    ext σ; simp
  have hcard : (Fintype.card (Equiv.Perm (Torus l)) : ℝ) = (N.factorial : ℝ) := by
    rw [Fintype.card_perm]; simp [Torus, N]
  simp only [hFib, U_F_modes_zero, zero_div, sub_zero, Finset.card_univ, hcard] at haz
  refine haz.trans (le_of_eq ?_)
  congr 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by dsimp [N]; positivity
  rw [div_pow, Real.sq_sqrt hN_pos.le]
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  dsimp only [N] at hN_ne ⊢
  field_simp; ring

end SubGaussianMGF

end FerroPermCmp
