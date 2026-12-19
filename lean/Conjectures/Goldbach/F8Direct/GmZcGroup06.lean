import Conjectures.Goldbach.F8Direct.GmZcGroup05

namespace Conjectures.Goldbach.GmDirichletZeroCountAux
-- RSBounds.BacklundReflection
section
noncomputable section
open Complex Real
open scoped Topology

namespace TernaryGoldbach.RSBounds.BacklundReflection

theorem logDeriv_pi_cpow_neg_half (s : ℂ) :
    logDeriv (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2)) s = -(Real.log Real.pi : ℂ) / 2 := by
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hf : HasDerivAt (fun z : ℂ => -z / 2) (-1 / 2 : ℂ) s := by
    simpa using ((hasDerivAt_id s).neg.div_const 2)
  have hg : HasDerivAt (fun y : ℂ => (Real.pi : ℂ) ^ y)
      ((Real.pi : ℂ) ^ (-s / 2) * Complex.log (Real.pi : ℂ)) (-s / 2) :=
    (hasStrictDerivAt_const_cpow (Or.inl hπ)).hasDerivAt
  have hd : HasDerivAt (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2))
      ((Real.pi : ℂ) ^ (-s / 2) * Complex.log (Real.pi : ℂ) * (-1 / 2)) s := by
    have := hg.comp s hf
    exact this
  have hval : (Real.pi : ℂ) ^ (-s / 2) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero hπ]; exact Complex.exp_ne_zero _
  rw [logDeriv_apply, hd.deriv, Complex.ofReal_log Real.pi_pos.le]
  field_simp

theorem im_logDeriv_pi_cpow_neg_half (s : ℂ) :
    (logDeriv (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2)) s).im = 0 := by
  rw [logDeriv_pi_cpow_neg_half]
  simp

theorem logDeriv_completedZeta_one_sub {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    logDeriv completedRiemannZeta (1 - s) = -logDeriv completedRiemannZeta s := by
  have hfe : completedRiemannZeta ∘ (fun z : ℂ => 1 - z) = completedRiemannZeta := by
    funext z; exact completedRiemannZeta_one_sub z
  have h1s0 : (1 : ℂ) - s ≠ 0 := fun h => hs1 (by linear_combination -h)
  have h1s1 : (1 : ℂ) - s ≠ 1 := fun h => hs0 (by linear_combination -h)
  have hf : DifferentiableAt ℂ completedRiemannZeta (1 - s) :=
    differentiableAt_completedZeta h1s0 h1s1
  have hg : DifferentiableAt ℂ (fun z : ℂ => 1 - z) s := differentiableAt_id.const_sub 1
  have hderiv_g : deriv (fun z : ℂ => 1 - z) s = -1 :=
    ((hasDerivAt_id s).const_sub 1).deriv
  have hcomp := logDeriv_comp hf hg
  rw [hfe, hderiv_g] at hcomp

  rw [hcomp]; ring

theorem logDeriv_completedZeta_conj (s : ℂ) :
    logDeriv completedRiemannZeta (starRingEnd ℂ s)
      = starRingEnd ℂ (logDeriv completedRiemannZeta s) := by
  have hf : (starRingEnd ℂ ∘ completedRiemannZeta ∘ starRingEnd ℂ) =
      completedRiemannZeta := by
    funext w
    simp [Function.comp, completedRiemannZeta_conj]
  have hd := deriv_conj_conj (f := completedRiemannZeta)
  rw [hf] at hd
  have h2 : deriv completedRiemannZeta (starRingEnd ℂ s) =
      starRingEnd ℂ (deriv completedRiemannZeta s) := by
    rw [congrFun hd (starRingEnd ℂ s)]
    simp [Function.comp]
  rw [logDeriv_apply, logDeriv_apply, h2, completedRiemannZeta_conj, map_div₀]

theorem im_logDeriv_completedZeta_reflect (σ T : ℝ) (hT : T ≠ 0) :
    (logDeriv completedRiemannZeta ((1 - σ : ℝ) + T * Complex.I)).im
      = (logDeriv completedRiemannZeta ((σ : ℝ) + T * Complex.I)).im := by
  set s : ℂ := (σ : ℝ) + T * Complex.I with hs_def
  have hsim : s.im ≠ 0 := by rw [hs_def]; simp [hT]
  have hs0 : s ≠ 0 := fun h => hsim (by rw [h]; rfl)
  have hs1 : s ≠ 1 := by
    intro h; apply hsim; rw [h]; simp

  have hrewrite : ((1 - σ : ℝ) + T * Complex.I) = 1 - starRingEnd ℂ s := by
    rw [hs_def]; simp only [Complex.conj_ofReal, map_add, map_mul, Complex.conj_I]
    push_cast; ring
  rw [hrewrite]

  have hcs0 : starRingEnd ℂ s ≠ 0 := by rw [ne_eq, map_eq_zero]; exact hs0
  have hcs1 : starRingEnd ℂ s ≠ 1 := by
    intro h; apply hs1
    have := congrArg (starRingEnd ℂ) h
    rwa [Complex.conj_conj, map_one] at this
  rw [logDeriv_completedZeta_one_sub hcs0 hcs1, logDeriv_completedZeta_conj s]

  simp [Complex.neg_im, Complex.conj_im]

theorem im_logDeriv_zeta_decomp {σ T : ℝ} (hT : T ≠ 0)
    (hζ : riemannZeta ((σ : ℂ) + T * Complex.I) ≠ 0) :
    (logDeriv riemannZeta ((σ : ℂ) + T * Complex.I)).im
      = (logDeriv completedRiemannZeta ((σ : ℂ) + T * Complex.I)).im
        - (logDeriv (fun z : ℂ => Complex.Gamma (z / 2))
            ((σ : ℂ) + T * Complex.I)).im := by
  set s : ℂ := (σ : ℂ) + T * Complex.I with hs_def
  have hsim : s.im ≠ 0 := by rw [hs_def]; simp [hT]
  have hs0 : s ≠ 0 := fun h => hsim (by rw [h]; exact Complex.zero_im)
  have hs1 : s ≠ 1 := fun h => hsim (by rw [h]; exact Complex.one_im)
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero

  have hhalf : ∀ m : ℕ, s / 2 ≠ -(m : ℂ) := by
    intro m h
    apply hsim
    have him := congrArg Complex.im h
    simp only [Complex.div_ofNat_im, Complex.neg_im, Complex.natCast_im,
      neg_zero] at him
    linarith

  have hP_diff : DifferentiableAt ℂ (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2)) s := by
    have hf : HasDerivAt (fun z : ℂ => -z / 2) (-1 / 2 : ℂ) s := by
      simpa using ((hasDerivAt_id s).neg.div_const 2)
    have hg : HasDerivAt (fun y : ℂ => (Real.pi : ℂ) ^ y)
        ((Real.pi : ℂ) ^ (-s / 2) * Complex.log (Real.pi : ℂ)) (-s / 2) :=
      (hasStrictDerivAt_const_cpow (Or.inl hπ)).hasDerivAt
    have hd : HasDerivAt (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2))
        ((Real.pi : ℂ) ^ (-s / 2) * Complex.log (Real.pi : ℂ) * (-1 / 2)) s := by
      exact hf.const_cpow (Or.inl hπ)
    exact hd.differentiableAt
  have hG_diff : DifferentiableAt ℂ (fun z : ℂ => Complex.Gamma (z / 2)) s := by
    have h1 : DifferentiableAt ℂ Complex.Gamma (s / 2) :=
      Complex.differentiableAt_Gamma _ hhalf
    have h2 : DifferentiableAt ℂ (fun z : ℂ => z / 2) s :=
      differentiableAt_id.div_const 2
    exact DifferentiableAt.comp (g := Complex.Gamma) (f := fun z : ℂ => z / 2) s h1 h2
  have hP_ne : (Real.pi : ℂ) ^ (-s / 2) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero hπ]
    exact Complex.exp_ne_zero _
  have hG_ne : Complex.Gamma (s / 2) ≠ 0 := Complex.Gamma_ne_zero hhalf
  have hΛ_ne : completedRiemannZeta s ≠ 0 := by
    intro h
    apply hζ
    rw [riemannZeta_def_of_ne_zero hs0, h, zero_div]
  have hΛ_diff : DifferentiableAt ℂ completedRiemannZeta s :=
    differentiableAt_completedZeta hs0 hs1
  have hPG_ne : (Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2) ≠ 0 :=
    mul_ne_zero hP_ne hG_ne
  have hPG_diff : DifferentiableAt ℂ
      (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2) * Complex.Gamma (z / 2)) s :=
    hP_diff.mul hG_diff

  have hopen : IsOpen {z : ℂ | z.im ≠ 0} := isOpen_ne.preimage Complex.continuous_im
  have hEq : riemannZeta =ᶠ[nhds s]
      fun z => completedRiemannZeta z
        / ((Real.pi : ℂ) ^ (-z / 2) * Complex.Gamma (z / 2)) := by
    filter_upwards [hopen.mem_nhds hsim] with z hz
    have hz0 : z ≠ 0 := fun h => hz (by rw [h]; exact Complex.zero_im)
    rw [riemannZeta_def_of_ne_zero hz0, Complex.Gammaℝ_def]
  have hlog_eq : logDeriv riemannZeta s
      = logDeriv (fun z => completedRiemannZeta z
          / ((Real.pi : ℂ) ^ (-z / 2) * Complex.Gamma (z / 2))) s := by
    rw [logDeriv_apply, logDeriv_apply, hEq.deriv_eq, hEq.self_of_nhds]
  have hdiv := logDeriv_div (f := completedRiemannZeta)
      (g := fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2) * Complex.Gamma (z / 2))
      s hΛ_ne hPG_ne hΛ_diff hPG_diff
  have hmul := logDeriv_mul (f := fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2))
      (g := fun z : ℂ => Complex.Gamma (z / 2))
      s hP_ne hG_ne hP_diff hG_diff
  simp only [Pi.div_def, Pi.mul_def] at hdiv hmul
  have hkey : logDeriv riemannZeta s
      = logDeriv completedRiemannZeta s
        - (logDeriv (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2)) s
            + logDeriv (fun z : ℂ => Complex.Gamma (z / 2)) s) := by
    rw [hlog_eq, hdiv, hmul]
  rw [hkey, Complex.sub_im, Complex.add_im, im_logDeriv_pi_cpow_neg_half s]
  ring

theorem im_logDeriv_zeta_reflect_diff {T : ℝ} (hT : T ≠ 0) (σ : ℝ)
    (hζ : riemannZeta ((σ : ℂ) + T * Complex.I) ≠ 0)
    (hζ' : riemannZeta (((1 - σ : ℝ) : ℂ) + T * Complex.I) ≠ 0) :
    (logDeriv riemannZeta ((σ : ℂ) + T * Complex.I)).im
        - (logDeriv riemannZeta (((1 - σ : ℝ) : ℂ) + T * Complex.I)).im
      = (logDeriv (fun z : ℂ => Complex.Gamma (z / 2))
            (((1 - σ : ℝ) : ℂ) + T * Complex.I)).im
        - (logDeriv (fun z : ℂ => Complex.Gamma (z / 2))
            ((σ : ℂ) + T * Complex.I)).im := by
  have h1 := im_logDeriv_zeta_decomp hT hζ
  have h2 := im_logDeriv_zeta_decomp hT hζ'
  have hrefl := im_logDeriv_completedZeta_reflect σ T hT
  linarith

lemma logDeriv_Gamma_half {p : ℂ} (hp : p.im ≠ 0) :
    logDeriv (fun s : ℂ => Complex.Gamma (s / 2)) p
      = (1 / 2 : ℂ) * Complex.digamma (p / 2) := by
  have hp2ne : ∀ m : ℕ, (p / 2) ≠ -(m : ℂ) := by
    intro m heq
    apply hp
    have h2 : p = (2 : ℂ) * (p / 2) := by ring
    rw [heq] at h2
    rw [h2]; simp
  have hf : DifferentiableAt ℂ Complex.Gamma (p / 2) :=
    Complex.differentiableAt_Gamma _ hp2ne
  have hg : DifferentiableAt ℂ (fun s : ℂ => s / 2) p := by fun_prop
  have hcomp :
      logDeriv (Complex.Gamma ∘ (fun s : ℂ => s / 2)) p
        = logDeriv Complex.Gamma (p / 2) * deriv (fun s : ℂ => s / 2) p :=
    logDeriv_comp hf hg
  have hderiv2 : deriv (fun s : ℂ => s / 2) p = 1 / 2 := by
    rw [deriv_div_const]; simp
  have hcompeq : (Complex.Gamma ∘ (fun s : ℂ => s / 2)) = (fun s => Complex.Gamma (s / 2)) :=
    rfl
  rw [← hcompeq, hcomp, hderiv2, ← Complex.digamma_def]
  ring

theorem im_logDeriv_zeta_reflect_digamma {T : ℝ} (hT : T ≠ 0) (σ : ℝ)
    (hζ : riemannZeta ((σ : ℂ) + T * Complex.I) ≠ 0)
    (hζ' : riemannZeta (((1 - σ : ℝ) : ℂ) + T * Complex.I) ≠ 0) :
    (logDeriv riemannZeta ((σ : ℂ) + T * Complex.I)).im
        - (logDeriv riemannZeta (((1 - σ : ℝ) : ℂ) + T * Complex.I)).im
      = (1 / 2 : ℝ) *
        (Complex.digamma ((((1 - σ : ℝ) : ℂ) + T * Complex.I) / 2)
          - Complex.digamma (((σ : ℂ) + T * Complex.I) / 2)).im := by
  rw [im_logDeriv_zeta_reflect_diff hT σ hζ hζ',
    logDeriv_Gamma_half (by simpa using hT),
    logDeriv_Gamma_half (by simpa using hT)]
  simp only [Complex.mul_im, Complex.div_ofNat_re, Complex.one_re,
    Complex.div_ofNat_im, Complex.one_im, Complex.sub_im]
  ring

end TernaryGoldbach.RSBounds.BacklundReflection
end
end


end Conjectures.Goldbach.GmDirichletZeroCountAux

namespace Conjectures.Goldbach.GmDirichletZeroCountAux
-- RSBounds.BacklundGammaReflection
section
open Complex Filter Set MeasureTheory
open scoped Real Topology Interval

namespace TernaryGoldbach.RSBounds.BacklundGammaReflection

theorem norm_digamma_sub_le_of_one_le_re {z₁ z₂ : ℂ}
    (h1 : 1 ≤ z₁.re) (h2 : 1 ≤ z₂.re) :
    ‖Complex.digamma z₁ - Complex.digamma z₂‖ ≤ 2 * ‖z₁ - z₂‖ := by
  have hn1 := GammaSolution.ne_neg_natCast_of_mem
    (GammaSolution.mem_rightHalfPlane_iff.mpr (by linarith : 0 < z₁.re))
  have hn2 := GammaSolution.ne_neg_natCast_of_mem
    (GammaSolution.mem_rightHalfPlane_iff.mpr (by linarith : 0 < z₂.re))
  have hs1 := GammaSolution.summable_gaussTerm hn1
  have hs2 := GammaSolution.summable_gaussTerm hn2
  have hdiff : Complex.digamma z₁ - Complex.digamma z₂ =
      ∑' k, (GammaSolution.gaussTerm z₁ k - GammaSolution.gaussTerm z₂ k) := by
    rw [GammaSolution.digamma_eq_gaussSum (by linarith),
      GammaSolution.digamma_eq_gaussSum (by linarith),
      GammaSolution.gaussSum, GammaSolution.gaussSum, hs1.tsum_sub hs2]
    ring
  have hk : ∀ k : ℕ, ‖GammaSolution.gaussTerm z₁ k - GammaSolution.gaussTerm z₂ k‖ ≤
      ‖z₁ - z₂‖ * (2 * (((k : ℝ) + 1) * ((k : ℝ) + 1 + 1))⁻¹) := by
    intro k
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hk1 : (0 : ℝ) < k + 1 := by positivity
    have hz1 : ((k : ℂ) + z₁) ≠ 0 := fun h => hn1 k (by linear_combination h)
    have hz2 : ((k : ℂ) + z₂) ≠ 0 := fun h => hn2 k (by linear_combination h)
    have he : GammaSolution.gaussTerm z₁ k - GammaSolution.gaussTerm z₂ k =
        (z₁ - z₂) / (((k : ℂ) + z₁) * ((k : ℂ) + z₂)) := by
      simp only [GammaSolution.gaussTerm]
      field_simp
      ring
    have hnz1 : (k : ℝ) + 1 ≤ ‖(k : ℂ) + z₁‖ := by
      have hh := Complex.re_le_norm ((k : ℂ) + z₁)
      simp only [add_re, natCast_re] at hh
      linarith
    have hnz2 : (k : ℝ) + 1 ≤ ‖(k : ℂ) + z₂‖ := by
      have hh := Complex.re_le_norm ((k : ℂ) + z₂)
      simp only [add_re, natCast_re] at hh
      linarith
    have hp : ((k : ℝ) + 1) ^ 2 ≤ ‖((k : ℂ) + z₁) * ((k : ℂ) + z₂)‖ := by
      rw [norm_mul, pow_two]
      exact mul_le_mul hnz1 hnz2 hk1.le (norm_nonneg _)
    have hc : 1 / ((k : ℝ) + 1) ^ 2 ≤
        2 * (((k : ℝ) + 1) * ((k : ℝ) + 1 + 1))⁻¹ := by
      change 1 / ((k : ℝ) + 1) ^ 2 ≤
        2 / (((k : ℝ) + 1) * ((k : ℝ) + 1 + 1))
      rw [div_le_div_iff₀ (sq_pos_of_pos hk1) (by positivity)]
      nlinarith
    rw [he, norm_div]
    calc
      _ ≤ ‖z₁ - z₂‖ / ((k : ℝ) + 1) ^ 2 :=
        div_le_div_of_nonneg_left (norm_nonneg _) (sq_pos_of_pos hk1) hp
      _ = ‖z₁ - z₂‖ * (1 / ((k : ℝ) + 1) ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hc (norm_nonneg _)
  have htele := GammaSolution.hasSum_comparison (t := 1) le_rfl ‖z₁ - z₂‖
  have hsumn : Summable (fun k : ℕ =>
      ‖GammaSolution.gaussTerm z₁ k - GammaSolution.gaussTerm z₂ k‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hk htele.summable
  rw [hdiff]
  calc
    _ ≤ ∑' k, ‖GammaSolution.gaussTerm z₁ k - GammaSolution.gaussTerm z₂ k‖ :=
      norm_tsum_le_tsum_norm hsumn
    _ ≤ ‖z₁ - z₂‖ * (2 * (1 : ℝ)⁻¹) := by
      rw [← htele.tsum_eq]
      exact Summable.tsum_le_tsum hk hsumn htele.summable
    _ = _ := by ring

theorem digamma_eq_add_two_of_im_ne_zero {z : ℂ} (hz : z.im ≠ 0) :
    Complex.digamma z = Complex.digamma (z + 2) - z⁻¹ - (z + 1)⁻¹ := by
  have hn : ∀ m : ℕ, z ≠ -(m : ℂ) := by
    intro m he
    have hh := congrArg Complex.im he
    simp only [neg_im, natCast_im, neg_zero] at hh
    exact hz hh
  have hn1 : ∀ m : ℕ, z + 1 ≠ -(m : ℂ) := by
    intro m he
    have hh := congrArg Complex.im he
    simp only [add_im, one_im, add_zero, neg_im, natCast_im, neg_zero] at hh
    exact hz hh
  have h1 := Complex.digamma_apply_add_one z hn
  have h2 := Complex.digamma_apply_add_one (z + 1) hn1
  rw [show z + 2 = z + 1 + 1 by ring, h2, h1]
  ring

noncomputable def reflectedArg (σ T : ℝ) : ℂ := ((1 - σ : ℝ) + T * I) / 2
noncomputable def directArg (σ T : ℝ) : ℂ := ((σ : ℝ) + T * I) / 2

theorem reflectedArg_im (σ T : ℝ) : (reflectedArg σ T).im = T / 2 := by
  simp [reflectedArg, div_ofNat_im]

theorem directArg_im (σ T : ℝ) : (directArg σ T).im = T / 2 := by
  simp [directArg, div_ofNat_im]

theorem norm_arg_difference {σ T : ℝ} (hσ : 1 / 2 ≤ σ) :
    ‖reflectedArg σ T - directArg σ T‖ = σ - 1 / 2 := by
  have he : reflectedArg σ T - directArg σ T = ((1 / 2 - σ : ℝ) : ℂ) := by
    unfold reflectedArg directArg
    push_cast
    ring
  rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
  ring

theorem norm_inverse_difference {z₁ z₂ : ℂ} {b : ℝ}
    (hb : 0 < b) (h1 : z₁.im = b) (h2 : z₂.im = b) :
    ‖z₁⁻¹ - z₂⁻¹‖ ≤ ‖z₁ - z₂‖ / b ^ 2 := by
  have hn1 : b ≤ ‖z₁‖ := by
    simpa only [h1, abs_of_pos hb] using Complex.abs_im_le_norm z₁
  have hn2 : b ≤ ‖z₂‖ := by
    simpa only [h2, abs_of_pos hb] using Complex.abs_im_le_norm z₂
  have hz1 : z₁ ≠ 0 := norm_pos_iff.mp (hb.trans_le hn1)
  have hz2 : z₂ ≠ 0 := norm_pos_iff.mp (hb.trans_le hn2)
  have he : z₁⁻¹ - z₂⁻¹ = (z₂ - z₁) / (z₁ * z₂) := by field_simp
  rw [he, norm_div, norm_sub_rev, norm_mul]
  exact div_le_div_of_nonneg_left (norm_nonneg _) (sq_pos_of_pos hb)
    (by rw [pow_two]; exact mul_le_mul hn1 hn2 hb.le (norm_nonneg _))

theorem norm_digamma_reflection_le {σ T : ℝ}
    (hT : 1 ≤ T) (hσ0 : 1 / 2 ≤ σ) (hσ1 : σ ≤ 5 / 4) :
    ‖Complex.digamma (reflectedArg σ T) - Complex.digamma (directArg σ T)‖ ≤
      16 * (σ - 1 / 2) / T := by
  have hT0 : 0 < T := by linarith
  have hb : 0 < T / 2 := by positivity
  have hσ : 0 ≤ σ - 1 / 2 := by linarith
  have h1re : 1 ≤ (reflectedArg σ T + 2).re := by
    simp [reflectedArg, div_ofNat_re]
    linarith
  have h2re : 1 ≤ (directArg σ T + 2).re := by
    simp [directArg, div_ofNat_re]
    linarith
  have hnorm : ‖(reflectedArg σ T + 2) - (directArg σ T + 2)‖ = σ - 1 / 2 := by
    rw [add_sub_add_right_eq_sub, norm_arg_difference hσ0]
  have hshift : ‖Complex.digamma (reflectedArg σ T + 2) -
      Complex.digamma (directArg σ T + 2)‖ ≤ 8 * (σ - 1 / 2) / T := by
    by_cases hT4 : T ≤ 4
    · have hh := norm_digamma_sub_le_of_one_le_re h1re h2re
      rw [hnorm] at hh
      refine hh.trans ?_
      rw [le_div_iff₀ hT0]
      nlinarith
    · have hh := CH2Section81.norm_digamma_sub_le
        (show 0 < (reflectedArg σ T + 2).re by linarith)
        (show 0 < (directArg σ T + 2).re by linarith)
        (by simp [reflectedArg_im, directArg_im])
        (by simp [reflectedArg_im]; linarith : 2 ≤ (reflectedArg σ T + 2).im)
      rw [hnorm] at hh
      norm_num [reflectedArg_im] at hh
      convert hh using 1; ring
  have hrec0 := norm_inverse_difference hb (reflectedArg_im σ T) (directArg_im σ T)
  rw [norm_arg_difference hσ0] at hrec0
  have hrec1 := norm_inverse_difference hb
    (show (reflectedArg σ T + 1).im = T / 2 by simp [reflectedArg_im])
    (show (directArg σ T + 1).im = T / 2 by simp [directArg_im])
  rw [add_sub_add_right_eq_sub, norm_arg_difference hσ0] at hrec1
  rw [digamma_eq_add_two_of_im_ne_zero (z := reflectedArg σ T) (by rw [reflectedArg_im]; exact hb.ne'),
    digamma_eq_add_two_of_im_ne_zero (z := directArg σ T) (by rw [directArg_im]; exact hb.ne')]
  have he : (Complex.digamma (reflectedArg σ T + 2) - (reflectedArg σ T)⁻¹ -
      (reflectedArg σ T + 1)⁻¹) - (Complex.digamma (directArg σ T + 2) -
      (directArg σ T)⁻¹ - (directArg σ T + 1)⁻¹) =
      (Complex.digamma (reflectedArg σ T + 2) - Complex.digamma (directArg σ T + 2)) -
      ((reflectedArg σ T)⁻¹ - (directArg σ T)⁻¹) -
      ((reflectedArg σ T + 1)⁻¹ - (directArg σ T + 1)⁻¹) := by ring
  rw [he]
  refine (norm_sub_le _ _).trans ?_
  have htri := norm_sub_le (Complex.digamma (reflectedArg σ T + 2) -
    Complex.digamma (directArg σ T + 2)) ((reflectedArg σ T)⁻¹ - (directArg σ T)⁻¹)
  have hsmall : 2 * ((σ - 1 / 2) / (T / 2) ^ 2) ≤ 8 * (σ - 1 / 2) / T := by
    field_simp
    nlinarith
  calc
    _ ≤ (‖Complex.digamma (reflectedArg σ T + 2) -
      Complex.digamma (directArg σ T + 2)‖ +
      ‖(reflectedArg σ T)⁻¹ - (directArg σ T)⁻¹‖) +
      ‖(reflectedArg σ T + 1)⁻¹ - (directArg σ T + 1)⁻¹‖ := add_le_add htri le_rfl
    _ ≤ (8 * (σ - 1 / 2) / T + (σ - 1 / 2) / (T / 2) ^ 2) +
      (σ - 1 / 2) / (T / 2) ^ 2 := add_le_add (add_le_add hshift hrec0) hrec1
    _ = 8 * (σ - 1 / 2) / T + 2 * ((σ - 1 / 2) / (T / 2) ^ 2) := by ring
    _ ≤ 8 * (σ - 1 / 2) / T + 8 * (σ - 1 / 2) / T := add_le_add le_rfl hsmall
    _ = _ := by ring

noncomputable def gammaReflectionDifference (σ T : ℝ) : ℝ :=
  (1 / 2) * (Complex.digamma (reflectedArg σ T) -
    Complex.digamma (directArg σ T)).im

noncomputable def zetaReflectionDifference (σ T : ℝ) : ℝ :=
  (logDeriv riemannZeta ((σ : ℂ) + T * I)).im -
    (logDeriv riemannZeta (((1 - σ : ℝ) : ℂ) + T * I)).im

theorem zetaReflectionDifference_eq_gamma {T : ℝ} (hT : T ≠ 0) (σ : ℝ)
    (hζ : riemannZeta ((σ : ℂ) + T * I) ≠ 0)
    (hζ' : riemannZeta (((1 - σ : ℝ) : ℂ) + T * I) ≠ 0) :
    zetaReflectionDifference σ T = gammaReflectionDifference σ T :=
  BacklundReflection.im_logDeriv_zeta_reflect_digamma hT σ hζ hζ'

theorem abs_gammaReflectionDifference_le {σ T : ℝ}
    (hT : 1 ≤ T) (hσ0 : 1 / 2 ≤ σ) (hσ1 : σ ≤ 5 / 4) :
    |gammaReflectionDifference σ T| ≤ 8 * (σ - 1 / 2) / T := by
  unfold gammaReflectionDifference
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  calc
    _ ≤ (1 / 2) * ‖Complex.digamma (reflectedArg σ T) -
        Complex.digamma (directArg σ T)‖ :=
      mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) (by norm_num)
    _ ≤ (1 / 2) * (16 * (σ - 1 / 2) / T) :=
      mul_le_mul_of_nonneg_left (norm_digamma_reflection_le hT hσ0 hσ1) (by norm_num)
    _ = _ := by ring

theorem integral_linear_majorant (T δ : ℝ) :
    (∫ σ in (1 / 2 : ℝ)..(1 / 2 + δ), 8 * (σ - 1 / 2) / T) =
      4 * δ ^ 2 / T := by
  rw [intervalIntegral.integral_div, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub
      (f := fun σ : ℝ => σ) (g := fun _ => (1 / 2 : ℝ))
      (continuous_id.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
    integral_id, intervalIntegral.integral_const]
  ring

theorem abs_integral_gammaReflectionDifference_le {T δ : ℝ}
    (hT : 1 ≤ T) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 3 / 4) :
    |∫ σ in (1 / 2 : ℝ)..(1 / 2 + δ), gammaReflectionDifference σ T| ≤
      4 * δ ^ 2 / T := by
  rw [← Real.norm_eq_abs, ← integral_linear_majorant]
  apply intervalIntegral.norm_integral_le_of_norm_le (by linarith)
  · filter_upwards [] with σ hσ
    rw [Real.norm_eq_abs]
    exact abs_gammaReflectionDifference_le hT hσ.1.le (by linarith [hσ.2])
  · exact (show Continuous (fun σ : ℝ => 8 * (σ - 1 / 2) / T) by
      fun_prop).intervalIntegrable _ _

theorem abs_integral_zetaReflectionDifference_le {T δ : ℝ}
    (hT : 1 ≤ T) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 3 / 4)
    (hζ : ∀ σ ∈ Icc (1 / 2) (1 / 2 + δ),
      riemannZeta ((σ : ℂ) + T * I) ≠ 0 ∧
      riemannZeta (((1 - σ : ℝ) : ℂ) + T * I) ≠ 0) :
    |∫ σ in (1 / 2 : ℝ)..(1 / 2 + δ), zetaReflectionDifference σ T| ≤
      4 * δ ^ 2 / T := by
  have he : (∫ σ in (1 / 2 : ℝ)..(1 / 2 + δ), zetaReflectionDifference σ T) =
      ∫ σ in (1 / 2 : ℝ)..(1 / 2 + δ), gammaReflectionDifference σ T := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by linarith : (1 / 2 : ℝ) ≤ 1 / 2 + δ)]
    intro σ hσ
    exact zetaReflectionDifference_eq_gamma (by linarith) σ (hζ σ hσ).1 (hζ σ hσ).2
  rw [he]
  exact abs_integral_gammaReflectionDifference_le hT hδ0 hδ1

end TernaryGoldbach.RSBounds.BacklundGammaReflection
end


end Conjectures.Goldbach.GmDirichletZeroCountAux

namespace Conjectures.Goldbach.GmDirichletZeroCountAux
-- RSBounds.BacklundPhase
section
open Filter Complex Metric
open scoped Topology

namespace TernaryGoldbach.RSBounds

theorem circle_powers_subsequence_one (u : Circle) :
    ∃ n : ℕ → ℕ, StrictMono n ∧
      Tendsto (fun j => (u : ℂ) ^ n j) atTop (𝓝 1) := by
  obtain ⟨n, hn, ht⟩ := (mapClusterPt_one_atTop_pow u).tendsto_subseq
  refine ⟨n, hn, ?_⟩
  have hc : Continuous ((↑) : Circle → ℂ) := continuous_subtype_val
  have h := (hc.tendsto (1 : Circle)).comp ht
  change Tendsto (fun j => ((u ^ n j : Circle) : ℂ)) atTop (𝓝 (1 : ℂ)) at h
  exact h

theorem complex_powers_phase_subsequence {z : ℂ} (hz : z ≠ 0) :
    ∃ n : ℕ → ℕ, StrictMono n ∧
      Tendsto (fun j => (z / (‖z‖ : ℂ)) ^ n j) atTop (𝓝 1) := by
  let u : Circle := ⟨z / (‖z‖ : ℂ), mem_sphere_zero_iff_norm.2 (by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr hz)])⟩
  exact circle_powers_subsequence_one u

theorem real_power_ratio_tendsto {z : ℂ} {n : ℕ → ℕ}
    (hp : Tendsto (fun j => (z / (‖z‖ : ℂ)) ^ n j) atTop (𝓝 1)) :
    Tendsto (fun j => (z ^ n j).re / ‖z‖ ^ n j) atTop (𝓝 (1 : ℝ)) := by
  have h := (Complex.continuous_re.tendsto (1 : ℂ)).comp hp
  simpa only [Function.comp_def, div_pow, ← Complex.ofReal_pow,
    Complex.div_ofReal_re, Complex.one_re] using h

theorem log_real_pow_div_tendsto {z : ℂ} (hz : z ≠ 0) {n : ℕ → ℕ}
    (hn : StrictMono n)
    (hp : Tendsto (fun j => (z / (‖z‖ : ℂ)) ^ n j) atTop (𝓝 1)) :
    Tendsto (fun j => Real.log |(z ^ n j).re| / (n j : ℝ))
      atTop (𝓝 (Real.log ‖z‖)) := by
  let w : ℂ := z / (‖z‖ : ℂ)
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hrc : (‖z‖ : ℂ) ≠ 0 := by simpa using hr.ne'
  have hdecomp : z = (‖z‖ : ℂ) * w := (mul_div_cancel₀ z hrc).symm
  have hpow (m : ℕ) : (z ^ m).re = ‖z‖ ^ m * (w ^ m).re := by
    calc (z ^ m).re = (((‖z‖ : ℂ) * w) ^ m).re := congrArg (fun t : ℂ => (t ^ m).re) hdecomp
      _ = ‖z‖ ^ m * (w ^ m).re := by
        rw [mul_pow]
        have hc : (‖z‖ : ℂ) ^ m = ((‖z‖ ^ m : ℝ) : ℂ) :=
          (Complex.ofReal_pow ‖z‖ m).symm
        rw [hc]
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
  have hre : Tendsto (fun j => (w ^ n j).re) atTop (𝓝 (1 : ℝ)) := by
    simpa only [Function.comp_def, Complex.one_re] using
      (Complex.continuous_re.tendsto (1 : ℂ)).comp hp
  have hlog : Tendsto (fun j => Real.log ((w ^ n j).re)) atTop (𝓝 0) := by
    simpa using hre.log (one_ne_zero : (1 : ℝ) ≠ 0)
  have hnTop : Tendsto (fun j => (n j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hn.tendsto_atTop
  have hlim : Tendsto (fun j => Real.log ‖z‖ + Real.log ((w ^ n j).re) / (n j : ℝ))
      atTop (𝓝 (Real.log ‖z‖)) := by
    have hconst : Tendsto (fun _ : ℕ => Real.log ‖z‖) atTop (𝓝 (Real.log ‖z‖)) :=
      tendsto_const_nhds
    simpa using hconst.add (hlog.div_atTop hnTop)
  have heq : (fun j => Real.log |(z ^ n j).re| / (n j : ℝ)) =ᶠ[atTop]
      (fun j => Real.log ‖z‖ + Real.log ((w ^ n j).re) / (n j : ℝ)) := by
    filter_upwards [hre.eventually (lt_mem_nhds (zero_lt_one : (0 : ℝ) < 1)),
      hnTop.eventually (eventually_gt_atTop (0 : ℝ))] with j hj hnj
    rw [Real.log_abs, hpow, Real.log_mul (pow_ne_zero _ hr.ne') hj.ne', Real.log_pow]
    rw [add_div, mul_div_cancel_left₀ _ hnj.ne']
  exact (Filter.tendsto_congr' heq).2 hlim

theorem exists_backlund_phase_sequence {z : ℂ} (hz : z ≠ 0) :
    ∃ n : ℕ → ℕ, StrictMono n ∧
      Tendsto (fun j => (z / (‖z‖ : ℂ)) ^ n j) atTop (𝓝 1) ∧
      Tendsto (fun j => Real.log |(z ^ n j).re| / (n j : ℝ))
        atTop (𝓝 (Real.log ‖z‖)) := by
  obtain ⟨n, hn, hp⟩ := complex_powers_phase_subsequence hz
  exact ⟨n, hn, hp, log_real_pow_div_tendsto hz hn hp⟩

end TernaryGoldbach.RSBounds
end


end Conjectures.Goldbach.GmDirichletZeroCountAux

namespace Conjectures.Goldbach.GmDirichletZeroCountAux
-- RSBounds.BacklundJensen
section
open Filter MeromorphicAt MeasureTheory MeromorphicOn Metric Real Set Topology Complex
open scoped ComplexConjugate

namespace TernaryGoldbach.RSBounds.BacklundJensen

noncomputable def zeroCount (f : ℂ → ℂ) (c : ℂ) (r : ℝ) : ℝ :=
  ∑ᶠ u, (divisor f (closedBall c r) u : ℝ)

theorem zeroCount_mul_log_le_circleAverage {c : ℂ} {r R : ℝ} {f : ℂ → ℂ}
    (hr : 0 < r) (hrR : r < R)
    (hf : AnalyticOnNhd ℂ f (closedBall c R)) (hfc : f c ≠ 0) :
    zeroCount f c r * Real.log (R / r) ≤
      circleAverage (fun z => Real.log ‖f z‖) c R - Real.log ‖f c‖ := by
  have hR : 0 < R := hr.trans hrR
  have hfa : AnalyticOnNhd ℂ f (closedBall c |R|) := by simpa [abs_of_pos hR] using hf
  have hJ := hfa.circleAverage_log_norm hfc
  rw [abs_of_pos hR] at hJ
  rw [hJ, add_sub_cancel_right, zeroCount, finsum_mul]
  refine finsum_le_finsum ?_ ?_ fun u => ?_
  · exact (divisor f (closedBall c r)).finiteSupport (isCompact_closedBall ..) |>.subset
      fun _ _ => (by simp_all)
  · exact (divisor f (closedBall c R)).finiteSupport (isCompact_closedBall ..) |>.subset
      fun _ _ => (by simp_all)
  · by_cases hbig : u ∈ closedBall c R
    · by_cases hsmall : u ∈ closedBall c r
      · simp only [hf.mono (closedBall_subset_closedBall hrR.le), hsmall,
          AnalyticOnNhd.divisor_apply, hf, hbig]
        by_cases huc : u = c
        · rw [huc, (hf c (by simp; positivity)).analyticOrderAt_eq_zero.mpr hfc]
          simp
        have hdist : 0 < ‖c - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm huc))
        have hdistR : ‖c - u‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm'] using hsmall
        apply mul_le_mul_of_nonneg_left ?_ (by simp)
        apply Real.log_le_log (div_pos hR hr)
        rw [← div_eq_mul_inv]
        exact div_le_div_of_nonneg_left hR.le hdist hdistR
      · simp only [hsmall, not_false_eq_true,
          Function.locallyFinsuppWithin.apply_eq_zero_of_notMem, Int.cast_zero, zero_mul]
        refine mul_nonneg (mod_cast hf.divisor_nonneg ..) ?_
        have hdist : 0 < ‖c - u‖ := by
          have : r < ‖c - u‖ := by simpa [mem_closedBall, dist_eq_norm', not_le] using hsmall
          linarith
        apply Real.log_nonneg
        rw [← div_eq_mul_inv, one_le_div hdist]
        simpa [mem_closedBall, dist_eq_norm'] using hbig
    · have hsmall : u ∉ closedBall c r := fun hu =>
        hbig (closedBall_subset_closedBall hrR.le hu)
      simp [hbig, hsmall]

noncomputable def powerAverage (f g : ℂ → ℂ) (n : ℕ) (s : ℂ) : ℂ :=
  (f s ^ n + g s ^ n) / 2

theorem powerAverage_center {f g : ℂ → ℂ} {c : ℂ}
    (hc : g c = conj (f c)) (n : ℕ) :
    powerAverage f g n c = ((f c ^ n).re : ℂ) := by
  unfold powerAverage
  rw [hc, ← map_pow]
  rw [Complex.add_conj]
  push_cast
  ring

theorem analyticOnNhd_powerAverage {f g : ℂ → ℂ} {s : Set ℂ}
    (hf : AnalyticOnNhd ℂ f s) (hg : AnalyticOnNhd ℂ g s) (n : ℕ) :
    AnalyticOnNhd ℂ (powerAverage f g n) s := by
  intro z hz
  unfold powerAverage
  exact ((hf z hz).pow n |>.add ((hg z hz).pow n)).div_const (c := 2)

theorem norm_powerAverage_le {f g : ℂ → ℂ} {s : ℂ} {B : ℝ}
    (hf : ‖f s‖ ≤ Real.exp B) (hg : ‖g s‖ ≤ Real.exp B) (n : ℕ) :
    ‖powerAverage f g n s‖ ≤ Real.exp ((n : ℝ) * B) := by
  rw [powerAverage, norm_div, Complex.norm_ofNat]
  have h1 := norm_add_le (f s ^ n) (g s ^ n)
  rw [norm_pow, norm_pow] at h1
  have hp1 := pow_le_pow_left₀ (norm_nonneg (f s)) hf n
  have hp2 := pow_le_pow_left₀ (norm_nonneg (g s)) hg n
  rw [Real.exp_nat_mul]
  linarith

theorem log_norm_powerAverage_le {f g : ℂ → ℂ} {s : ℂ} {B : ℝ}
    (hB : 0 ≤ B) (hf : ‖f s‖ ≤ Real.exp B) (hg : ‖g s‖ ≤ Real.exp B) (n : ℕ) :
    Real.log ‖powerAverage f g n s‖ ≤ (n : ℝ) * B := by
  by_cases hz : powerAverage f g n s = 0
  · simp [hz]
    positivity
  · have h := Real.log_le_log (norm_pos_iff.mpr hz) (norm_powerAverage_le hf hg n)
    simpa using h

end TernaryGoldbach.RSBounds.BacklundJensen
end


end Conjectures.Goldbach.GmDirichletZeroCountAux

namespace Conjectures.Goldbach.GmDirichletZeroCountAux
-- RSBounds.BacklundPairedJensen
section
open Real Complex Metric MeasureTheory MeromorphicOn Set

namespace TernaryGoldbach.RSBounds.BacklundPairedJensen

theorem divisor_at_zero_ge_one {f : ℂ → ℂ} {c u : ℂ} {R : ℝ}
    (hR : 0 ≤ R) (hf : AnalyticOnNhd ℂ f (closedBall c R)) (hfc : f c ≠ 0)
    (hu : u ∈ closedBall c R) (hzero : f u = 0) :
    1 ≤ divisor f (closedBall c R) u := by
  rw [MeromorphicOn.divisor_apply hf.meromorphicOn hu, (hf u hu).meromorphicOrderAt_eq]
  have hz := (hf u hu).analyticOrderAt_ne_zero.mpr hzero
  have hc : c ∈ closedBall c R := by simpa using hR
  have hct : analyticOrderAt f c ≠ ⊤ := by
    rw [(hf c hc).analyticOrderAt_eq_zero.mpr hfc]
    exact ENat.natCast_ne_top 0
  have hut := hf.analyticOrderAt_ne_top_of_isPreconnected
    (convex_closedBall _ _).isPreconnected hc hu hct
  cases h : analyticOrderAt f u with
  | top => exact absurd h hut
  | coe n =>
    simp only [ENat.map_natCast, WithTop.untop₀_coe]
    have hn : 0 < n := by
      rw [h] at hz
      have : n ≠ 0 := by rintro rfl; exact hz rfl
      omega
    exact_mod_cast hn

theorem reflected_distance_product_le {a b : ℝ}
    (ha : a < 5 / 4) (hb : 1 - a ≤ b) :
    (5 / 4 - a) * (5 / 4 - b) ≤ (3 / 4 : ℝ) ^ 2 := by
  have h := mul_le_mul_of_nonneg_left (show 5 / 4 - b ≤ 1 / 4 + a by linarith)
    (show 0 ≤ 5 / 4 - a by linarith)
  nlinarith [sq_nonneg (a - 1 / 2)]

theorem paired_log_weight {R a b : ℝ} (hR : 0 < R)
    (ha : a < 5 / 4) (hb : b ≤ 1 / 2) (hpair : 1 - a ≤ b) :
    2 * Real.log (R / (3 / 4)) ≤
      Real.log (R / (5 / 4 - a)) + Real.log (R / (5 / 4 - b)) := by
  have hu : 0 < 5 / 4 - a := by linarith
  have hv : 0 < 5 / 4 - b := by linarith
  have hp := reflected_distance_product_le ha hpair
  have hh : (R / (3 / 4)) ^ 2 ≤ (R / (5 / 4 - a)) * (R / (5 / 4 - b)) := by
    rw [div_mul_div_comm, le_div_iff₀ (mul_pos hu hv)]
    nlinarith [mul_le_mul_of_nonneg_left hp (sq_nonneg R)]
  have hl := Real.log_le_log (show 0 < (R / (3 / 4)) ^ 2 by positivity) hh
  rw [Real.log_pow, Real.log_mul (ne_of_gt (div_pos hR hu))
    (ne_of_gt (div_pos hR hv))] at hl
  simpa using hl

theorem far_log_weight {R a b : ℝ} (hR : 0 < R)
    (ha : a < 5 / 4) (hpair : 1 - a ≤ b) (hout : R < 5 / 4 - b) :
    2 * Real.log (R / (3 / 4)) ≤ Real.log (R / (5 / 4 - a)) := by
  have hu : 0 < 5 / 4 - a := by linarith
  have hp := reflected_distance_product_le ha hpair
  have hRu : R * (5 / 4 - a) ≤ (3 / 4 : ℝ) ^ 2 := by
    nlinarith [mul_lt_mul_of_pos_left hout hu]
  have hh : (R / (3 / 4)) ^ 2 ≤ R / (5 / 4 - a) := by
    rw [le_div_iff₀ hu]
    nlinarith [mul_le_mul_of_nonneg_left hRu hR.le]
  have hl := Real.log_le_log (show 0 < (R / (3 / 4)) ^ 2 by positivity) hh
  simpa only [Real.log_pow, Nat.cast_ofNat] using hl

theorem paired_jensen_with_unpaired_lower {f : ℂ → ℂ} {R : ℝ} (hR : 3 / 4 < R)
    (hf : AnalyticOnNhd ℂ f (closedBall (5 / 4 : ℂ) R))
    (hfc : f (5 / 4 : ℂ) ≠ 0) {k n : ℕ} {a b : ℕ → ℝ}
    (ha_zero : ∀ i, i < k + n → f (a i : ℂ) = 0)
    (ha_lo : ∀ i, i < k + n → 1 / 2 ≤ a i)
    (ha_hi : ∀ i, i < k + n → a i < 5 / 4)
    (ha_inj : ∀ i j, i < k + n → j < k + n → a i = a j → i = j)
    (hb_zero : ∀ i, i < n → f (b i : ℂ) = 0)
    (hb_pair : ∀ i, i < n → 1 - a (i + k) ≤ b i)
    (hb_hi : ∀ i, i < n → b i ≤ 1 / 2)
    (hb_inj : ∀ i j, i < n → j < n → b i = b j → i = j)
    (hdisj : ∀ i j, i < k + n → j < n → a i ≠ b j) :
    (2 * (n : ℝ) + k) * Real.log (R / (3 / 4)) ≤
      circleAverage (fun z => Real.log ‖f z‖) (5 / 4 : ℂ) R -
        Real.log ‖f (5 / 4 : ℂ)‖ := by
  classical
  have hR0 : 0 < R := by linarith
  let c : ℂ := 5 / 4
  let D := divisor f (closedBall c R)
  let w : ℂ → ℝ := fun u => (D u : ℝ) * Real.log (R * ‖c - u‖⁻¹)
  have hDfin : (D.support : Set ℂ).Finite := D.finiteSupport (isCompact_closedBall c R)
  have hwfin : w.support.Finite := hDfin.subset (by
    intro u hu
    simp only [Function.mem_support, w, ne_eq, mul_eq_zero, not_or, Int.cast_eq_zero] at hu
    exact hu.1)
  have hw_nonneg : ∀ u, 0 ≤ w u := by
    intro u
    by_cases hDu : D u = 0
    · simp [w, hDu]
    have hu : u ∈ closedBall c R := D.supportWithinDomain (by
      simpa only [Function.mem_support] using hDu)
    have huc : c ≠ u := by
      intro he
      apply hDu
      subst u
      change divisor f (closedBall c R) c = 0
      rw [MeromorphicOn.divisor_apply hf.meromorphicOn hu,
        (hf c hu).meromorphicOrderAt_eq, (hf c hu).analyticOrderAt_eq_zero.mpr hfc]
      rfl
    have hd : 0 < ‖c - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr huc)
    apply mul_nonneg (by exact_mod_cast (hf.divisor_nonneg u))
    apply Real.log_nonneg
    rw [← div_eq_mul_inv, one_le_div hd]
    simpa only [mem_closedBall, dist_eq_norm'] using hu
  have hj : (∑ᶠ u, w u) = circleAverage (fun z => Real.log ‖f z‖) c R - Real.log ‖f c‖ := by
    have hfa : AnalyticOnNhd ℂ f (closedBall c |R|) := by simpa [abs_of_pos hR0] using hf
    have h := hfa.circleAverage_log_norm hfc
    rw [abs_of_pos hR0] at h
    simpa only [w, D] using (eq_sub_iff_add_eq.mpr h.symm)
  have hnrm (x : ℝ) (hx : x < 5 / 4) : ‖c - (x : ℂ)‖ = 5 / 4 - x := by
    have he : c - (x : ℂ) = ((5 / 4 - x : ℝ) : ℂ) := by dsimp [c]; push_cast; ring
    rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hw_real (x : ℝ) (hx : x < 5 / 4) (hd : 5 / 4 - x ≤ R) (hz : f (x : ℂ) = 0) :
      Real.log (R / (5 / 4 - x)) ≤ w (x : ℂ) := by
    have hu : (x : ℂ) ∈ closedBall c R := by
      simpa only [mem_closedBall, dist_eq_norm', hnrm x hx] using hd
    have hD1 : (1 : ℝ) ≤ (D (x : ℂ) : ℝ) := by
      exact_mod_cast divisor_at_zero_ge_one hR0.le hf hfc hu hz
    have hl : 0 ≤ Real.log (R / (5 / 4 - x)) :=
      Real.log_nonneg ((one_le_div (by linarith)).mpr hd)
    dsimp [w]
    rw [hnrm x hx, ← div_eq_mul_inv]
    exact le_mul_of_one_le_left hl hD1
  have hp (i : ℕ) (hi : i < n) :
      2 * Real.log (R / (3 / 4)) ≤ w (a (i + k) : ℂ) + w (b i : ℂ) := by
    have hik : i + k < k + n := by omega
    have ha := hw_real (a (i + k)) (ha_hi (i + k) hik)
      (by linarith [ha_lo (i + k) hik]) (ha_zero (i + k) hik)
    by_cases hb : 5 / 4 - b i ≤ R
    · have hbw := hw_real (b i) (by linarith [hb_hi i hi]) hb (hb_zero i hi)
      linarith [paired_log_weight hR0 (ha_hi (i + k) (by omega)) (hb_hi i hi) (hb_pair i hi)]
    · have hw := hw_nonneg (b i : ℂ)
      linarith [far_log_weight hR0 (ha_hi (i + k) (by omega)) (hb_pair i hi) (lt_of_not_ge hb)]
  let Za : Finset ℂ := (Finset.range (k + n)).image (fun i => (a i : ℂ))
  let Zb : Finset ℂ := (Finset.range n).image (fun i => (b i : ℂ))
  have hai : ∀ i ∈ Finset.range (k + n), ∀ j ∈ Finset.range (k + n), (a i : ℂ) = (a j : ℂ) → i = j := by
    intro i hi j hj he
    exact ha_inj i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) (by exact_mod_cast he)
  have hbi : ∀ i ∈ Finset.range n, ∀ j ∈ Finset.range n, (b i : ℂ) = (b j : ℂ) → i = j := by
    intro i hi j hj he
    exact hb_inj i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) (by exact_mod_cast he)
  have hdj : Disjoint Za Zb := by
    rw [Finset.disjoint_left]
    intro z hza hzb
    obtain ⟨i, hi, he⟩ := Finset.mem_image.mp hza
    obtain ⟨j, hj, he'⟩ := Finset.mem_image.mp hzb
    exact hdisj i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
      (by exact_mod_cast (he.trans he'.symm))
  have hsingle (i : ℕ) (hi : i < k) : Real.log (R / (3 / 4)) ≤ w (a i : ℂ) := by
    have hii : i < k + n := by omega
    have ha := hw_real (a i) (ha_hi i hii) (by linarith [ha_lo i hii]) (ha_zero i hii)
    have hd : 0 < 5 / 4 - a i := by linarith [ha_hi i hii]
    have hh : R / (3 / 4) ≤ R / (5 / 4 - a i) :=
      div_le_div_of_nonneg_left hR0.le hd (by linarith [ha_lo i hii])
    exact (Real.log_le_log (by positivity) hh).trans ha
  have hsingle_sum : (k : ℝ) * Real.log (R / (3 / 4)) ≤ ∑ i ∈ Finset.range k, w (a i : ℂ) := by
    have hh := Finset.sum_le_sum (fun i hi => hsingle i (Finset.mem_range.mp hi))
    simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using hh
  have hpair_sum : 2 * (n : ℝ) * Real.log (R / (3 / 4)) ≤
      ∑ i ∈ Finset.range n, (w (a (i + k) : ℂ) + w (b i : ℂ)) := by
    have hh := Finset.sum_le_sum (fun i hi => hp i (Finset.mem_range.mp hi))
    simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc,
      mul_left_comm] using hh
  have hsum : (2 * (n : ℝ) + k) * Real.log (R / (3 / 4)) ≤ ∑ z ∈ Za ∪ Zb, w z := by
    rw [Finset.sum_union hdj, Finset.sum_image hai, Finset.sum_image hbi,
      Finset.sum_range_add, add_assoc, ← Finset.sum_add_distrib]
    simp only [Nat.add_comm k] at *
    nlinarith [hsingle_sum, hpair_sum]
  let F := hwfin.toFinset
  have hsum_le : ∑ z ∈ Za ∪ Zb, w z ≤ ∑ z ∈ F, w z := by
    calc
      _ ≤ ∑ z ∈ (Za ∪ Zb) ∪ F, w z :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun z _ _ => hw_nonneg z)
      _ = ∑ z ∈ F, w z := by
        symm
        apply Finset.sum_subset Finset.subset_union_right
        intro z _ hz
        have hz' : z ∉ w.support := by simpa only [F, Set.Finite.mem_toFinset] using hz
        simpa only [Function.mem_support, not_not] using hz'
  have hfinsum : (∑ᶠ u, w u) = ∑ z ∈ F, w z :=
    finsum_eq_sum_of_support_subset_of_finite w (le_refl _) hwfin
  exact hsum.trans (hsum_le.trans_eq (hfinsum.symm.trans hj))

end TernaryGoldbach.RSBounds.BacklundPairedJensen
end


end Conjectures.Goldbach.GmDirichletZeroCountAux

namespace Conjectures.Goldbach.GmDirichletZeroCountAux
-- RSBounds.BacklundFirstCrossing
section
namespace TernaryGoldbach.RSBounds.BacklundFirstCrossing

open Set

theorem exists_firstCrossing {φ : ℝ → ℝ} {a b ℓ : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn φ (Set.Icc a b)) (hlo : φ a < ℓ) (hhi : ℓ < φ b) :
    ∃ c ∈ Set.Ioo a b, φ c = ℓ ∧ ∀ x ∈ Set.Ico a c, φ x < ℓ := by
  set S : Set ℝ := Set.Icc a b ∩ φ ⁻¹' {ℓ} with hSdef

  have hSne : S.Nonempty := by
    obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc hab hcont ⟨hlo.le, hhi.le⟩
    exact ⟨x, hx, hfx⟩

  have hSclosed : IsClosed S :=
    hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hSbdd : BddBelow S := ⟨a, fun x hx => hx.1.1⟩
  set c : ℝ := sInf S with hcdef
  have hcS : c ∈ S := hSclosed.csInf_mem hSne hSbdd
  have hcIcc : c ∈ Set.Icc a b := hcS.1
  have hφc : φ c = ℓ := hcS.2
  have hac : a < c := by
    refine hcIcc.1.lt_of_ne ?_
    intro h
    exact hlo.ne (by rw [h]; exact hφc)
  have hcb : c < b := by
    refine hcIcc.2.lt_of_ne ?_
    intro h
    exact hhi.ne' (by rw [← h]; exact hφc)
  refine ⟨c, ⟨hac, hcb⟩, hφc, ?_⟩

  intro x hx
  have hxb : x ∈ Set.Icc a b := ⟨hx.1, hx.2.le.trans hcIcc.2⟩
  by_contra hge
  push Not at hge
  have hne : φ x ≠ ℓ := by
    intro heq
    have hxS : x ∈ S := ⟨hxb, heq⟩
    exact absurd hx.2 (not_lt.mpr (csInf_le hSbdd hxS))
  have hlt : ℓ < φ x := lt_of_le_of_ne hge (Ne.symm hne)

  have hsub : Set.Icc a x ⊆ Set.Icc a b := Set.Icc_subset_Icc le_rfl hxb.2
  obtain ⟨y, hy, hfy⟩ :=
    intermediate_value_Icc hx.1 (hcont.mono hsub) ⟨hlo.le, hlt.le⟩
  have hyS : y ∈ S := ⟨⟨hy.1, hy.2.trans hxb.2⟩, hfy⟩
  have hcy : c ≤ y := csInf_le hSbdd hyS
  exact absurd (hcy.trans hy.2) (not_le.mpr hx.2)

theorem exists_lastCrossing {φ : ℝ → ℝ} {a b ℓ : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn φ (Set.Icc a b)) (hlo : φ a < ℓ) (hhi : ℓ < φ b) :
    ∃ c ∈ Set.Ioo a b, φ c = ℓ ∧ ∀ x ∈ Set.Ioc c b, ℓ < φ x := by
  set S : Set ℝ := Set.Icc a b ∩ φ ⁻¹' {ℓ} with hSdef
  have hSne : S.Nonempty := by
    obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc hab hcont ⟨hlo.le, hhi.le⟩
    exact ⟨x, hx, hfx⟩
  have hSclosed : IsClosed S :=
    hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hSbdd : BddAbove S := ⟨b, fun x hx => hx.1.2⟩
  set c : ℝ := sSup S with hcdef
  have hcS : c ∈ S := hSclosed.csSup_mem hSne hSbdd
  have hcIcc : c ∈ Set.Icc a b := hcS.1
  have hφc : φ c = ℓ := hcS.2
  have hac : a < c := by
    refine hcIcc.1.lt_of_ne ?_
    intro h
    exact hlo.ne (by rw [h]; exact hφc)
  have hcb : c < b := by
    refine hcIcc.2.lt_of_ne ?_
    intro h
    exact hhi.ne' (by rw [← h]; exact hφc)
  refine ⟨c, ⟨hac, hcb⟩, hφc, ?_⟩

  intro x hx
  have hxb : x ∈ Set.Icc a b := ⟨hcIcc.1.trans hx.1.le, hx.2⟩
  by_contra hge
  push Not at hge
  have hne : φ x ≠ ℓ := by
    intro heq
    have hxS : x ∈ S := ⟨hxb, heq⟩
    exact absurd hx.1 (not_lt.mpr (le_csSup hSbdd hxS))
  have hlt : φ x < ℓ := lt_of_le_of_ne hge hne

  have hsub : Set.Icc x b ⊆ Set.Icc a b := Set.Icc_subset_Icc hxb.1 le_rfl
  obtain ⟨y, hy, hfy⟩ :=
    intermediate_value_Icc hx.2 (hcont.mono hsub) ⟨hlt.le, hhi.le⟩
  have hyS : y ∈ S := ⟨⟨hxb.1.trans hy.1, hy.2⟩, hfy⟩
  have hyc : y ≤ c := le_csSup hSbdd hyS
  exact absurd (hy.1.trans hyc) (not_le.mpr hx.1)

theorem exists_firstCrossing_family {φ : ℝ → ℝ} {a b ℓ₀ : ℝ} {m : ℕ}
    (hab : a ≤ b) (hcont : ContinuousOn φ (Set.Icc a b))
    (hℓ₀ : φ a < ℓ₀) (htop : ℓ₀ + ((m : ℝ) - 1) * Real.pi < φ b) :
    ∃ c : ℕ → ℝ,
      (∀ i, i < m → c i ∈ Set.Ioo a b) ∧
      (∀ i j, i < j → j < m → c i < c j) ∧
      (∀ i, i < m → φ (c i) = ℓ₀ + (i : ℝ) * Real.pi) ∧
      (∀ i, i < m → ∀ x ∈ Set.Ico a (c i), φ x < ℓ₀ + (i : ℝ) * Real.pi) := by
  have hpi := Real.pi_pos
  have key : ∀ i : ℕ, i < m →
      ∃ c ∈ Set.Ioo a b, φ c = ℓ₀ + (i : ℝ) * Real.pi ∧
        ∀ x ∈ Set.Ico a c, φ x < ℓ₀ + (i : ℝ) * Real.pi := by
    intro i hi
    have hi0 : (0 : ℝ) ≤ (i : ℝ) * Real.pi :=
      mul_nonneg (Nat.cast_nonneg i) hpi.le
    have hlo : φ a < ℓ₀ + (i : ℝ) * Real.pi := by linarith
    have hcast : (i : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hi
    have hmul : (i : ℝ) * Real.pi ≤ ((m : ℝ) - 1) * Real.pi :=
      mul_le_mul_of_nonneg_right (by linarith) hpi.le
    have hhi : ℓ₀ + (i : ℝ) * Real.pi < φ b := by linarith
    exact exists_firstCrossing hab hcont hlo hhi
  choose! c hmem hval hmin using key
  refine ⟨c, hmem, ?_, hval, hmin⟩
  intro i j hij hjm
  have him : i < m := hij.trans hjm
  have hstep : (i : ℝ) * Real.pi < (j : ℝ) * Real.pi := by
    have : (i : ℝ) < (j : ℝ) := by exact_mod_cast hij
    exact mul_lt_mul_of_pos_right this hpi
  by_contra hle
  push Not at hle
  rcases lt_or_eq_of_le hle with hlt | heq
  ·
    have h1 : φ (c j) < ℓ₀ + (i : ℝ) * Real.pi :=
      hmin i him (c j) ⟨(hmem j hjm).1.le, hlt⟩
    have h2 : φ (c j) = ℓ₀ + (j : ℝ) * Real.pi := hval j hjm
    linarith
  ·
    have h1 : φ (c i) = ℓ₀ + (i : ℝ) * Real.pi := hval i him
    have h2 : φ (c j) = ℓ₀ + (j : ℝ) * Real.pi := hval j hjm
    rw [heq] at h2
    linarith

theorem exists_lastCrossing_family {φ : ℝ → ℝ} {a b ℓ₀ : ℝ} {m : ℕ}
    (hab : a ≤ b) (hcont : ContinuousOn φ (Set.Icc a b))
    (hℓ₀ : ℓ₀ < φ b) (hbot : φ a < ℓ₀ - ((m : ℝ) - 1) * Real.pi) :
    ∃ c : ℕ → ℝ,
      (∀ i, i < m → c i ∈ Set.Ioo a b) ∧
      (∀ i j, i < j → j < m → c j < c i) ∧
      (∀ i, i < m → φ (c i) = ℓ₀ - (i : ℝ) * Real.pi) ∧
      (∀ i, i < m → ∀ x ∈ Set.Ioc (c i) b, ℓ₀ - (i : ℝ) * Real.pi < φ x) := by
  have hpi := Real.pi_pos
  have key : ∀ i : ℕ, i < m →
      ∃ c ∈ Set.Ioo a b, φ c = ℓ₀ - (i : ℝ) * Real.pi ∧
        ∀ x ∈ Set.Ioc c b, ℓ₀ - (i : ℝ) * Real.pi < φ x := by
    intro i hi
    have hi0 : (0 : ℝ) ≤ (i : ℝ) * Real.pi :=
      mul_nonneg (Nat.cast_nonneg i) hpi.le
    have hcast : (i : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hi
    have hmul : (i : ℝ) * Real.pi ≤ ((m : ℝ) - 1) * Real.pi :=
      mul_le_mul_of_nonneg_right (by linarith) hpi.le
    have hlo : φ a < ℓ₀ - (i : ℝ) * Real.pi := by linarith
    have hhi : ℓ₀ - (i : ℝ) * Real.pi < φ b := by linarith
    exact exists_lastCrossing hab hcont hlo hhi
  choose! c hmem hval hmax using key
  refine ⟨c, hmem, ?_, hval, hmax⟩
  intro i j hij hjm
  have him : i < m := hij.trans hjm
  have hstep : (i : ℝ) * Real.pi < (j : ℝ) * Real.pi := by
    have : (i : ℝ) < (j : ℝ) := by exact_mod_cast hij
    exact mul_lt_mul_of_pos_right this hpi
  by_contra hle
  push Not at hle
  rcases lt_or_eq_of_le hle with hlt | heq
  ·
    have h1 : ℓ₀ - (i : ℝ) * Real.pi < φ (c j) :=
      hmax i him (c j) ⟨hlt, (hmem j hjm).2.le⟩
    have h2 : φ (c j) = ℓ₀ - (j : ℝ) * Real.pi := hval j hjm
    linarith
  ·
    have h1 : φ (c i) = ℓ₀ - (i : ℝ) * Real.pi := hval i him
    have h2 : φ (c j) = ℓ₀ - (j : ℝ) * Real.pi := hval j hjm
    rw [← heq] at h2
    linarith

theorem exists_first_halfturn_level (x : ℝ) :
    ∃ ℓ : ℝ, (∃ k : ℤ, ℓ = Real.pi / 2 + (k : ℝ) * Real.pi) ∧
      x < ℓ ∧ ℓ ≤ x + Real.pi := by
  have hpi := Real.pi_pos
  set y : ℝ := (x - Real.pi / 2) / Real.pi with hy
  have hyπ : y * Real.pi = x - Real.pi / 2 := div_mul_cancel₀ _ hpi.ne'
  refine ⟨Real.pi / 2 + ((⌊y⌋ + 1 : ℤ) : ℝ) * Real.pi, ⟨⌊y⌋ + 1, rfl⟩, ?_, ?_⟩
  · have h1 : y < (⌊y⌋ : ℝ) + 1 := Int.lt_floor_add_one y
    have h3 : y * Real.pi < ((⌊y⌋ : ℝ) + 1) * Real.pi :=
      mul_lt_mul_of_pos_right h1 hpi
    push_cast
    linarith
  · have h1 : (⌊y⌋ : ℝ) ≤ y := Int.floor_le y
    have h3 : (⌊y⌋ : ℝ) * Real.pi ≤ y * Real.pi :=
      mul_le_mul_of_nonneg_right h1 hpi.le
    push_cast
    linarith

theorem exists_last_halfturn_level (x : ℝ) :
    ∃ ℓ : ℝ, (∃ k : ℤ, ℓ = Real.pi / 2 + (k : ℝ) * Real.pi) ∧
      ℓ < x ∧ x - Real.pi ≤ ℓ := by
  have hpi := Real.pi_pos
  set y : ℝ := (x - Real.pi / 2) / Real.pi with hy
  have hyπ : y * Real.pi = x - Real.pi / 2 := div_mul_cancel₀ _ hpi.ne'
  refine ⟨Real.pi / 2 + ((⌈y⌉ - 1 : ℤ) : ℝ) * Real.pi, ⟨⌈y⌉ - 1, rfl⟩, ?_, ?_⟩
  · have h1 : (⌈y⌉ : ℝ) < y + 1 := Int.ceil_lt_add_one y
    have h3 : ((⌈y⌉ : ℝ) - 1) * Real.pi < y * Real.pi :=
      mul_lt_mul_of_pos_right (by linarith) hpi
    push_cast
    linarith
  · have h1 : y ≤ (⌈y⌉ : ℝ) := Int.le_ceil y
    have h3 : (y - 1) * Real.pi ≤ ((⌈y⌉ : ℝ) - 1) * Real.pi :=
      mul_le_mul_of_nonneg_right (by linarith) hpi.le
    push_cast
    linarith

theorem cos_eq_zero_of_halfturn {ℓ : ℝ}
    (h : ∃ k : ℤ, ℓ = Real.pi / 2 + (k : ℝ) * Real.pi) : Real.cos ℓ = 0 := by
  obtain ⟨k, rfl⟩ := h
  rw [Real.cos_eq_zero_iff]
  exact ⟨k, by ring⟩

theorem halfturn_add_nat_mul {ℓ : ℝ}
    (h : ∃ k : ℤ, ℓ = Real.pi / 2 + (k : ℝ) * Real.pi) (n : ℕ) :
    ∃ k : ℤ, ℓ + (n : ℝ) * Real.pi = Real.pi / 2 + (k : ℝ) * Real.pi := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨k + n, by push_cast; ring⟩

theorem halfturn_sub_nat_mul {ℓ : ℝ}
    (h : ∃ k : ℤ, ℓ = Real.pi / 2 + (k : ℝ) * Real.pi) (n : ℕ) :
    ∃ k : ℤ, ℓ - (n : ℝ) * Real.pi = Real.pi / 2 + (k : ℝ) * Real.pi := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨k - n, by push_cast; ring⟩

end TernaryGoldbach.RSBounds.BacklundFirstCrossing
end


end Conjectures.Goldbach.GmDirichletZeroCountAux

namespace Conjectures.Goldbach.GmDirichletZeroCountAux
-- RSBounds.BacklundPairedCrossing
section
open Real Complex Metric MeasureTheory MeromorphicOn Set
open TernaryGoldbach.RSBounds.BacklundFirstCrossing
open TernaryGoldbach.RSBounds.BacklundPairedJensen

namespace TernaryGoldbach.RSBounds.BacklundPairedCrossing

theorem crossing_count_le {f : ℂ → ℂ} {R E : ℝ}
    (hR : 3 / 4 < R) (hE : 0 < E)
    (hf : AnalyticOnNhd ℂ f (closedBall (5 / 4 : ℂ) R))
    (hfc : f (5 / 4 : ℂ) ≠ 0) {ψ : ℝ → ℝ}
    (hψcont : ContinuousOn ψ (Icc (-1 / 4 : ℝ) (5 / 4 : ℝ)))
    (hψzero : ∀ x ∈ Icc (-1 / 4 : ℝ) (5 / 4 : ℝ),
      Real.cos (ψ x) = 0 → f (x : ℂ) = 0)
    (hψdelta : ∀ δ : ℝ, 0 < δ → δ ≤ 3 / 4 →
      |(ψ (1 / 2 + δ) - ψ (1 / 2)) - (ψ (1 / 2) - ψ (1 / 2 - δ))| ≤ E)
    {m₁ : ℕ} (hsweep : (m₁ : ℝ) * Real.pi < ψ (5 / 4) - ψ (1 / 2)) :
    (m₁ : ℝ) ≤ (circleAverage (fun z => Real.log ‖f z‖) (5 / 4 : ℂ) R -
      Real.log ‖f (5 / 4 : ℂ)‖) / (2 * Real.log (R / (3 / 4))) + 1 + E / (2 * Real.pi) := by
  let J := circleAverage (fun z => Real.log ‖f z‖) (5 / 4 : ℂ) R -
    Real.log ‖f (5 / 4 : ℂ)‖
  have hlog : 0 < Real.log (R / (3 / 4)) :=
    Real.log_pos ((one_lt_div (by norm_num)).mpr hR)
  have hJ : 0 ≤ J := by
    have hh := BacklundJensen.zeroCount_mul_log_le_circleAverage
      (by norm_num : (0 : ℝ) < 3 / 4) hR hf hfc
    have hn : 0 ≤ BacklundJensen.zeroCount f (5 / 4 : ℂ) (3 / 4) := by
      unfold BacklundJensen.zeroCount
      apply finsum_nonneg
      intro u
      exact_mod_cast (hf.mono (closedBall_subset_closedBall hR.le)).divisor_nonneg u
    exact le_trans (mul_nonneg hn hlog.le) hh
  have hJnonneg : 0 ≤ J / (2 * Real.log (R / (3 / 4))) := div_nonneg hJ (by positivity)
  have hπ : (0 : ℝ) < Real.pi := Real.pi_pos

  set D : ℕ := 1 + ⌈E / Real.pi⌉₊ with hD_def
  have hD_cast : (D : ℝ) = 1 + (⌈E / Real.pi⌉₊ : ℝ) := by
    rw [hD_def]; push_cast; ring
  have hceil_ge : E
      ≤ (⌈E / Real.pi⌉₊ : ℝ) * Real.pi := by
    have h1 : E / Real.pi
        ≤ (⌈E / Real.pi⌉₊ : ℝ) := Nat.le_ceil _
    have h2 := mul_le_mul_of_nonneg_right h1 hπ.le
    rwa [div_mul_cancel₀ _ hπ.ne'] at h2
  have hDπ_ge : E + Real.pi ≤ (D : ℝ) * Real.pi := by
    have hexp : (D : ℝ) * Real.pi
        = Real.pi + (⌈E / Real.pi⌉₊ : ℝ) * Real.pi := by
      rw [hD_cast]; ring
    linarith [hceil_ge]
  have hD_le : (D : ℝ) ≤ 2 + E / Real.pi := by
    have h0 : (0 : ℝ) ≤ E / Real.pi := by positivity
    have h1 : (⌈E / Real.pi⌉₊ : ℝ)
        < E / Real.pi + 1 := Nat.ceil_lt_add_one h0
    linarith [hD_cast, h1]

  obtain ⟨ℓ₀, hℓ₀_ht, hℓ₀_gt, hℓ₀_le⟩ := exists_first_halfturn_level (ψ (1 / 2))
  have hsub_right : Set.Icc (1 / 2 : ℝ) (5 / 4 : ℝ)
      ⊆ Set.Icc (-1 / 4 : ℝ) (5 / 4 : ℝ) := Set.Icc_subset_Icc (by norm_num) le_rfl
  have htop : ℓ₀ + ((m₁ : ℝ) - 1) * Real.pi < ψ (5 / 4) := by
    have hexp : ℓ₀ + ((m₁ : ℝ) - 1) * Real.pi
        = ℓ₀ + (m₁ : ℝ) * Real.pi - Real.pi := by ring
    linarith [hℓ₀_le, hsweep, hexp]
  obtain ⟨c, hc_mem, hc_mono, hc_val, _hc_min⟩ :=
    exists_firstCrossing_family (by norm_num : (1 / 2 : ℝ) ≤ 5 / 4)
      (hψcont.mono hsub_right) hℓ₀_gt htop
  have hc_zero : ∀ i, i < m₁ → f (c i : ℂ) = 0 := by
    intro i hi
    have hmem := hc_mem i hi
    refine hψzero (c i) ⟨by linarith [hmem.1], hmem.2.le⟩ ?_
    rw [hc_val i hi]
    exact cos_eq_zero_of_halfturn (halfturn_add_nat_mul hℓ₀_ht i)
  have hc_inj : ∀ i j, i < m₁ → j < m₁ → c i = c j → i = j := by
    intro i j hi hj heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hij | hji
    · exact (ne_of_lt (hc_mono i j hij hj)) heq
    · exact (ne_of_lt (hc_mono j i hji hi)) heq.symm
  have hJmul : J / (2 * Real.log (R / (3 / 4))) * (2 * Real.log (R / (3 / 4))) = J :=
    div_mul_cancel₀ _ (by positivity)
  have hEdiv : E / (2 * Real.pi) = (E / Real.pi) / 2 := by ring
  by_cases hm₁D : m₁ ≤ D
  · have hm₁R : (m₁ : ℝ) ≤ (D : ℝ) := by exact_mod_cast hm₁D
    have hj := paired_jensen_with_unpaired_lower (k := m₁) (n := 0)
      (a := c) (b := fun _ => 0) hR hf hfc
      (fun i hi => hc_zero i (by simpa using hi))
      (fun i hi => (hc_mem i (by simpa using hi)).1.le)
      (fun i hi => (hc_mem i (by simpa using hi)).2)
      (fun i j hi hj he => hc_inj i j (by simpa using hi) (by simpa using hj) he)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    have hcnt : (m₁ : ℝ) ≤ J / (2 * Real.log (R / (3 / 4))) + (D : ℝ) / 2 := by
      have hm := mul_le_mul_of_nonneg_right hm₁R hlog.le
      dsimp [J] at hJmul ⊢
      norm_num only [Nat.cast_zero, zero_mul, zero_add] at hj
      nlinarith
    linarith [hD_le, hEdiv]
  ·
    have hDlt : D < m₁ := not_le.mp hm₁D
    set n' : ℕ := m₁ - D with hn'_def
    have hn'_cast : (n' : ℝ) = (m₁ : ℝ) - (D : ℝ) := by
      have h : n' + D = m₁ := by omega
      have h2 : (n' : ℝ) + (D : ℝ) = (m₁ : ℝ) := by exact_mod_cast h
      linarith
    have hn'π : (n' : ℝ) * Real.pi = (m₁ : ℝ) * Real.pi - (D : ℝ) * Real.pi := by
      rw [hn'_cast]; ring
    have hdelta34 := hψdelta (3 / 4) (by norm_num) le_rfl
    rw [show (1 / 2 : ℝ) + 3 / 4 = 5 / 4 by norm_num,
      show (1 / 2 : ℝ) - 3 / 4 = -1 / 4 by norm_num] at hdelta34
    have hVL34 : (m₁ : ℝ) * Real.pi - E
        < ψ (1 / 2) - ψ (-1 / 4) := by
      have h2 := (abs_le.mp hdelta34).2
      linarith [hsweep]
    obtain ⟨ℓ'₀, hℓ'₀_ht, hℓ'₀_lt, hℓ'₀_ge⟩ := exists_last_halfturn_level (ψ (1 / 2))
    have hsub_left : Set.Icc (-1 / 4 : ℝ) (1 / 2 : ℝ)
        ⊆ Set.Icc (-1 / 4 : ℝ) (5 / 4 : ℝ) := Set.Icc_subset_Icc le_rfl (by norm_num)
    have hbot : ψ (-1 / 4) < ℓ'₀ - ((n' : ℝ) - 1) * Real.pi := by
      have hexp : ℓ'₀ - ((n' : ℝ) - 1) * Real.pi
          = ℓ'₀ - (n' : ℝ) * Real.pi + Real.pi := by ring
      linarith [hℓ'₀_ge, hDπ_ge, hVL34, hn'π, hexp]
    obtain ⟨l, hl_mem, hl_anti, hl_val, hl_max⟩ :=
      exists_lastCrossing_family (by norm_num : (-1 / 4 : ℝ) ≤ 1 / 2)
        (hψcont.mono hsub_left) hℓ'₀_lt hbot
    have hl_zero : ∀ j, j < n' → f (l j : ℂ) = 0 := by
      intro j hj
      have hmem := hl_mem j hj
      refine hψzero (l j) ⟨hmem.1.le, by linarith [hmem.2]⟩ ?_
      rw [hl_val j hj]
      exact cos_eq_zero_of_halfturn (halfturn_sub_nat_mul hℓ'₀_ht j)
    have hinterlace : ∀ k, k < n' → 1 - c (k + D) ≤ l k := by
      intro k hk
      have hkD : k + D < m₁ := by omega
      have hmemc := hc_mem (k + D) hkD
      set δ : ℝ := c (k + D) - 1 / 2 with hδ_def
      have hδ_pos : 0 < δ := by rw [hδ_def]; linarith [hmemc.1]
      have hδ_le : δ ≤ 3 / 4 := by rw [hδ_def]; linarith [hmemc.2]
      have h12δ : (1 / 2 : ℝ) + δ = c (k + D) := by rw [hδ_def]; ring
      have hd := hψdelta δ hδ_pos hδ_le
      rw [h12δ] at hd
      have hval := hc_val (k + D) hkD
      have hcastπ : ((k + D : ℕ) : ℝ) * Real.pi
          = (k : ℝ) * Real.pi + (D : ℝ) * Real.pi := by push_cast; ring
      have hVL_gt : ((k : ℝ) + 1) * Real.pi < ψ (1 / 2) - ψ (1 / 2 - δ) := by
        have h2 := (abs_le.mp hd).2
        linarith [hℓ₀_gt, hDπ_ge, hval, hcastπ]
      have hlt : ψ (1 / 2 - δ) < ℓ'₀ - (k : ℝ) * Real.pi := by
        linarith [hVL_gt, hℓ'₀_ge]
      by_contra hcon
      push Not at hcon
      have h1c : (1 : ℝ) - c (k + D) = 1 / 2 - δ := by rw [hδ_def]; ring
      have hxmem : (1 / 2 - δ : ℝ) ∈ Set.Ioc (l k) (1 / 2 : ℝ) :=
        Set.mem_Ioc.mpr ⟨by rw [← h1c]; exact hcon, by linarith⟩
      have hgt := hl_max k hk (1 / 2 - δ) hxmem
      linarith [hlt, hgt]
    have ha_inj : ∀ i j, i < n' → j < n' → c (i + D) = c (j + D) → i = j := by
      intro i j hi hj heq
      by_contra hne'
      rcases Nat.lt_or_ge i j with hlt | hge
      · exact absurd heq (ne_of_lt (hc_mono (i + D) (j + D) (by omega) (by omega)))
      · have hgt : j < i := lt_of_le_of_ne hge (Ne.symm hne')
        exact absurd heq.symm
          (ne_of_lt (hc_mono (j + D) (i + D) (by omega) (by omega)))
    have ha'_inj : ∀ i j, i < n' → j < n' → l i = l j → i = j := by
      intro i j hi hj heq
      by_contra hne'
      rcases Nat.lt_or_ge i j with hlt | hge
      · exact absurd heq (ne_of_gt (hl_anti i j hlt hj))
      · have hgt : j < i := lt_of_le_of_ne hge (Ne.symm hne')
        exact absurd heq.symm (ne_of_gt (hl_anti j i hgt hi))
    have hdisj : ∀ i j, i < n' → j < n' → c (i + D) ≠ l j := by
      intro i j hi hj
      have h1 : (1 / 2 : ℝ) < c (i + D) := (hc_mem (i + D) (by omega)).1
      have h2 : l j < 1 / 2 := (hl_mem j hj).2
      exact ne_of_gt (lt_trans h2 h1)
    have hdisj_all : ∀ i j, i < D + n' → j < n' → c i ≠ l j := by
      intro i j hi hj
      have h1 := (hc_mem i (by omega)).1
      have h2 := (hl_mem j hj).2
      exact ne_of_gt (lt_trans h2 h1)
    have hj := paired_jensen_with_unpaired_lower (k := D) (n := n')
      (a := c) (b := l) hR hf hfc
      (fun i hi => hc_zero i (by omega))
      (fun i hi => ((hc_mem i (by omega)).1).le)
      (fun i hi => (hc_mem i (by omega)).2)
      (fun i j hi hj he => hc_inj i j (by omega) (by omega) he)
      hl_zero hinterlace (fun i hi => ((hl_mem i hi).2).le) ha'_inj hdisj_all
    have hcnt : (m₁ : ℝ) ≤ J / (2 * Real.log (R / (3 / 4))) + (D : ℝ) / 2 := by
      dsimp [J] at hJmul ⊢
      nlinarith [hj, hn'_cast]
    linarith [hcnt, hD_le, hEdiv]

theorem abs_argument_le {f : ℂ → ℂ} {R E : ℝ}
    (hR : 3 / 4 < R) (hE : 0 < E)
    (hf : AnalyticOnNhd ℂ f (closedBall (5 / 4 : ℂ) R))
    (hfc : f (5 / 4 : ℂ) ≠ 0) {ψ : ℝ → ℝ}
    (hψcont : ContinuousOn ψ (Icc (-1 / 4 : ℝ) (5 / 4 : ℝ)))
    (hψzero : ∀ x ∈ Icc (-1 / 4 : ℝ) (5 / 4 : ℝ),
      Real.cos (ψ x) = 0 → f (x : ℂ) = 0)
    (hψdelta : ∀ δ : ℝ, 0 < δ → δ ≤ 3 / 4 →
      |(ψ (1 / 2 + δ) - ψ (1 / 2)) - (ψ (1 / 2) - ψ (1 / 2 - δ))| ≤ E) :
    |ψ (5 / 4) - ψ (1 / 2)| / Real.pi ≤
      (circleAverage (fun z => Real.log ‖f z‖) (5 / 4 : ℂ) R -
        Real.log ‖f (5 / 4 : ℂ)‖) / (2 * Real.log (R / (3 / 4))) + 2 + E / (2 * Real.pi) := by
  let B := (circleAverage (fun z => Real.log ‖f z‖) (5 / 4 : ℂ) R -
    Real.log ‖f (5 / 4 : ℂ)‖) / (2 * Real.log (R / (3 / 4))) + 1 + E / (2 * Real.pi)
  have hc (m : ℕ) (hm : (m : ℝ) * Real.pi < |ψ (5 / 4) - ψ (1 / 2)|) : (m : ℝ) ≤ B := by
    rcases lt_abs.mp hm with hp | hn
    · exact crossing_count_le hR hE hf hfc hψcont hψzero hψdelta hp
    · apply crossing_count_le hR hE hf hfc hψcont.neg
        (ψ := fun x => -ψ x)
      · intro x hx hz
        exact hψzero x hx (by simpa only [Real.cos_neg] using hz)
      · intro δ hδ0 hδ1
        convert hψdelta δ hδ0 hδ1 using 1
        rw [show (-ψ (1 / 2 + δ) - -ψ (1 / 2)) -
            (-ψ (1 / 2) - -ψ (1 / 2 - δ)) =
            -((ψ (1 / 2 + δ) - ψ (1 / 2)) -
              (ψ (1 / 2) - ψ (1 / 2 - δ))) by ring, abs_neg]
      · linarith
  by_cases hz : |ψ (5 / 4) - ψ (1 / 2)| = 0
  · have hlog : 0 < Real.log (R / (3 / 4)) := Real.log_pos ((one_lt_div (by norm_num)).mpr hR)
    have hh := BacklundJensen.zeroCount_mul_log_le_circleAverage
      (by norm_num : (0 : ℝ) < 3 / 4) hR hf hfc
    have hn : 0 ≤ BacklundJensen.zeroCount f (5 / 4 : ℂ) (3 / 4) := by
      unfold BacklundJensen.zeroCount
      apply finsum_nonneg
      intro u
      exact_mod_cast (hf.mono (closedBall_subset_closedBall hR.le)).divisor_nonneg u
    have hj : 0 ≤ (circleAverage (fun z => Real.log ‖f z‖) (5 / 4 : ℂ) R -
        Real.log ‖f (5 / 4 : ℂ)‖) / (2 * Real.log (R / (3 / 4))) :=
      div_nonneg ((mul_nonneg hn hlog.le).trans hh) (by positivity)
    rw [hz, zero_div]
    positivity
  have hpos : 0 < |ψ (5 / 4) - ψ (1 / 2)| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hz)
  have hB : 0 ≤ B := by simpa only [Nat.cast_zero] using hc 0 (by simpa using hpos)
  have hfinal : |ψ (5 / 4) - ψ (1 / 2)| / Real.pi ≤ B + 1 := by
    by_contra hn
    have hlt : B + 1 < |ψ (5 / 4) - ψ (1 / 2)| / Real.pi := lt_of_not_ge hn
    have hfl := Nat.floor_le (show 0 ≤ B + 1 by linarith)
    have hfr := Nat.lt_floor_add_one (B + 1)
    have hsw : (⌊B + 1⌋₊ : ℝ) * Real.pi < |ψ (5 / 4) - ψ (1 / 2)| := by
      apply (lt_div_iff₀ Real.pi_pos).mp
      exact hfl.trans_lt hlt
    linarith [hc ⌊B + 1⌋₊ hsw]
  dsimp [B] at hfinal
  linarith

end TernaryGoldbach.RSBounds.BacklundPairedCrossing
end


end Conjectures.Goldbach.GmDirichletZeroCountAux

namespace Conjectures.Goldbach.GmDirichletZeroCountAux
-- RSBounds.BacklundPairedPower
section
open Filter Real Complex Metric MeasureTheory MeromorphicOn Set Topology
open scoped ComplexConjugate
open TernaryGoldbach.RSBounds.BacklundJensen
open TernaryGoldbach.RSBounds.BacklundPairedCrossing

namespace TernaryGoldbach.RSBounds.BacklundPairedPower

theorem normalized_power_argument_le {f g : ℂ → ℂ} {B : ℂ → ℝ} {θ : ℝ → ℝ}
    {R E : ℝ} {n : ℕ} (hR : 3 / 4 < R) (hE : 0 < E) (hn : 0 < n)
    (hf : AnalyticOnNhd ℂ f (closedBall (5 / 4 : ℂ) R))
    (hg : AnalyticOnNhd ℂ g (closedBall (5 / 4 : ℂ) R))
    (hfc : powerAverage f g n (5 / 4 : ℂ) ≠ 0)
    (hB : CircleIntegrable B (5 / 4 : ℂ) R)
    (hB0 : ∀ z ∈ sphere (5 / 4 : ℂ) R, 0 ≤ B z)
    (hfb : ∀ z ∈ sphere (5 / 4 : ℂ) R, ‖f z‖ ≤ Real.exp (B z))
    (hgb : ∀ z ∈ sphere (5 / 4 : ℂ) R, ‖g z‖ ≤ Real.exp (B z))
    (hθ : ContinuousOn θ (Icc (-1 / 4 : ℝ) (5 / 4 : ℝ)))
    (hzero : ∀ x ∈ Icc (-1 / 4 : ℝ) (5 / 4 : ℝ),
      Real.cos ((n : ℝ) * θ x) = 0 → powerAverage f g n (x : ℂ) = 0)
    (hdelta : ∀ δ : ℝ, 0 < δ → δ ≤ 3 / 4 →
      |(θ (1 / 2 + δ) - θ (1 / 2)) - (θ (1 / 2) - θ (1 / 2 - δ))| ≤ E) :
    |θ (5 / 4) - θ (1 / 2)| / Real.pi ≤
      (circleAverage B (5 / 4 : ℂ) R -
        Real.log ‖powerAverage f g n (5 / 4 : ℂ)‖ / n) / (2 * Real.log (R / (3 / 4))) +
        2 / n + E / (2 * Real.pi) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hR0 : 0 < R := by linarith
  have hlog : 0 < Real.log (R / (3 / 4)) := Real.log_pos ((one_lt_div (by norm_num)).mpr hR)
  have hpow := analyticOnNhd_powerAverage hf hg n
  have hpowa : AnalyticOnNhd ℂ (powerAverage f g n) (closedBall (5 / 4 : ℂ) |R|) := by
    simpa only [abs_of_pos hR0] using hpow
  have hi := (hpowa.mono sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm
  have hiB : CircleIntegrable (fun z => (n : ℝ) * B z) (5 / 4 : ℂ) R := by
    unfold CircleIntegrable at hB ⊢
    exact hB.const_mul (n : ℝ)
  have havg := circleAverage_mono hi hiB (by
    rw [abs_of_pos hR0]
    exact fun z hz => log_norm_powerAverage_le (hB0 z hz) (hfb z hz) (hgb z hz) n)
  rw [show circleAverage (fun z => (n : ℝ) * B z) (5 / 4 : ℂ) R =
    (n : ℝ) * circleAverage B (5 / 4 : ℂ) R by
      simpa only [smul_eq_mul] using (circleAverage_fun_smul (a := (n : ℝ))
        (f := B) (c := (5 / 4 : ℂ)) (R := R))] at havg
  have hh := abs_argument_le hR (mul_pos hn0 hE) hpow hfc (hθ.const_mul (n : ℝ)) hzero
    (fun δ hδ0 hδ1 => by
      rw [show ((n : ℝ) * θ (1 / 2 + δ) - n * θ (1 / 2)) -
        (n * θ (1 / 2) - n * θ (1 / 2 - δ)) =
        n * ((θ (1 / 2 + δ) - θ (1 / 2)) -
          (θ (1 / 2) - θ (1 / 2 - δ))) by ring, abs_mul, Nat.abs_cast]
      exact mul_le_mul_of_nonneg_left (hdelta δ hδ0 hδ1) hn0.le)
  rw [show (n : ℝ) * θ (5 / 4) - n * θ (1 / 2) =
    n * (θ (5 / 4) - θ (1 / 2)) by ring, abs_mul, Nat.abs_cast] at hh
  have hh' : (n : ℝ) * |θ (5 / 4) - θ (1 / 2)| / Real.pi ≤
      ((n : ℝ) * circleAverage B (5 / 4 : ℂ) R -
        Real.log ‖powerAverage f g n (5 / 4 : ℂ)‖) / (2 * Real.log (R / (3 / 4))) +
        2 + (n : ℝ) * E / (2 * Real.pi) := by
    exact hh.trans (by gcongr)
  have hh'' := div_le_div_of_nonneg_right hh' hn0.le
  convert hh'' using 1 <;> field_simp [hn0.ne', hlog.ne', Real.pi_ne_zero]

theorem argument_bound {f g : ℂ → ℂ} {B : ℂ → ℝ} {θ : ℝ → ℝ} {R E : ℝ}
    (hR : 3 / 4 < R) (hE : 0 < E)
    (hf : AnalyticOnNhd ℂ f (closedBall (5 / 4 : ℂ) R))
    (hg : AnalyticOnNhd ℂ g (closedBall (5 / 4 : ℂ) R))
    (hfc : f (5 / 4 : ℂ) ≠ 0) (hconj : g (5 / 4 : ℂ) = conj (f (5 / 4 : ℂ)))
    (hB : CircleIntegrable B (5 / 4 : ℂ) R)
    (hB0 : ∀ z ∈ sphere (5 / 4 : ℂ) R, 0 ≤ B z)
    (hfb : ∀ z ∈ sphere (5 / 4 : ℂ) R, ‖f z‖ ≤ Real.exp (B z))
    (hgb : ∀ z ∈ sphere (5 / 4 : ℂ) R, ‖g z‖ ≤ Real.exp (B z))
    (hθ : ContinuousOn θ (Icc (-1 / 4 : ℝ) (5 / 4 : ℝ)))
    (hzero : ∀ n : ℕ, ∀ x ∈ Icc (-1 / 4 : ℝ) (5 / 4 : ℝ),
      Real.cos ((n : ℝ) * θ x) = 0 → powerAverage f g n (x : ℂ) = 0)
    (hdelta : ∀ δ : ℝ, 0 < δ → δ ≤ 3 / 4 →
      |(θ (1 / 2 + δ) - θ (1 / 2)) - (θ (1 / 2) - θ (1 / 2 - δ))| ≤ E) :
    |θ (5 / 4) - θ (1 / 2)| / Real.pi ≤
      (circleAverage B (5 / 4 : ℂ) R - Real.log ‖f (5 / 4 : ℂ)‖) /
        (2 * Real.log (R / (3 / 4))) + E / (2 * Real.pi) := by
  obtain ⟨n, hn, hp, hl⟩ := TernaryGoldbach.RSBounds.exists_backlund_phase_sequence hfc
  have hnTop : Tendsto (fun j => (n j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hn.tendsto_atTop
  have hnpos : ∀ᶠ j in atTop, 0 < n j := by
    filter_upwards [hnTop.eventually (eventually_gt_atTop (0 : ℝ))] with j hj
    exact_mod_cast hj
  have hratio := TernaryGoldbach.RSBounds.real_power_ratio_tendsto hp
  have hnonzero : ∀ᶠ j in atTop, powerAverage f g (n j) (5 / 4 : ℂ) ≠ 0 := by
    filter_upwards [hratio.eventually (lt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))]
      with j hj
    rw [powerAverage_center hconj]
    apply Complex.ofReal_ne_zero.mpr
    intro hz
    rw [hz, zero_div] at hj
    exact lt_irrefl _ hj
  have hnorm (j : ℕ) : ‖powerAverage f g (n j) (5 / 4 : ℂ)‖ =
      |(f (5 / 4 : ℂ) ^ n j).re| := by
    rw [powerAverage_center hconj, Complex.norm_real, Real.norm_eq_abs]
  have hlim : Tendsto
      (fun j => (circleAverage B (5 / 4 : ℂ) R -
        Real.log ‖powerAverage f g (n j) (5 / 4 : ℂ)‖ / (n j : ℝ)) /
        (2 * Real.log (R / (3 / 4))) + 2 / (n j : ℝ) + E / (2 * Real.pi))
      atTop (𝓝 ((circleAverage B (5 / 4 : ℂ) R - Real.log ‖f (5 / 4 : ℂ)‖) /
        (2 * Real.log (R / (3 / 4))) + E / (2 * Real.pi))) := by
    simp_rw [hnorm]
    have hz : Tendsto (fun j => (2 : ℝ) / (n j : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hnTop
    simpa using (((tendsto_const_nhds.sub hl).div_const _).add hz).add_const (E / (2 * Real.pi))
  apply ge_of_tendsto hlim
  filter_upwards [hnpos, hnonzero] with j hj hnz
  exact normalized_power_argument_le hR hE hj hf hg hnz hB hB0 hfb hgb hθ (hzero (n j)) hdelta

end TernaryGoldbach.RSBounds.BacklundPairedPower
end


end Conjectures.Goldbach.GmDirichletZeroCountAux
