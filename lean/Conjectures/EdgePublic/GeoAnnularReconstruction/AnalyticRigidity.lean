import Conjectures.EdgePublic.GeoAnnularReconstruction.AnalyticField

noncomputable section
open scoped Topology BigOperators
open Filter

namespace GeoAnnular

/-! ### 6. Main Euclidean Rigidity Theorem (`limit_field_rigidity`) -/

private lemma poly_fderiv_le {m : ℕ} (π : Poly2D m) (d : ℕ)
    (hdeg : ∀ p : {p : ℕ × ℕ // p ∈ monoFinset m}, d < p.val.1 + p.val.2 → π p = 0) :
    ∃ C_p : ℝ, 0 ≤ C_p ∧ ∀ z : ℂ, 1 ≤ ‖z‖ →
      ‖fderiv ℝ (polyEval π) z‖ ≤ C_p * ‖z‖ ^ (d - 1) ∧
      ‖polyEval π z‖ ≤ C_p * ‖z‖ ^ d := by
  have hpn : 0 ≤ polyNorm π := polyNorm_nonneg π
  set C_p := (d + 1 : ℝ) * polyNorm π
  refine ⟨C_p, by positivity, fun z hz => ?_⟩
  have hterm_fd : ∀ p : {p : ℕ × ℕ // p ∈ monoFinset m},
      ‖fderiv ℝ (fun w : ℂ => π p * (w.re : ℂ) ^ p.val.1 * (w.im : ℂ) ^ p.val.2) z‖ ≤
      (d : ℝ) * ‖π p‖ * ‖z‖ ^ (d - 1) := by
    intro p
    by_cases hp_gt : d < p.val.1 + p.val.2
    · rw [hdeg p hp_gt]
      have h0 : (fun w : ℂ => (0 : ℂ) * (w.re : ℂ) ^ p.val.1 * (w.im : ℂ) ^ p.val.2) = fun _ => 0 := by
        ext w; simp
      rw [h0, fderiv_const_apply, norm_zero]
      positivity
    · have hp_le : p.val.1 + p.val.2 ≤ d := not_lt.mp hp_gt
      have hre_fd : HasFDerivAt (fun w : ℂ => (w.re : ℂ)) (Complex.ofRealCLM.comp Complex.reCLM) z :=
        Complex.ofRealCLM.hasFDerivAt.comp z Complex.reCLM.hasFDerivAt
      have him_fd : HasFDerivAt (fun w : ℂ => (w.im : ℂ)) (Complex.ofRealCLM.comp Complex.imCLM) z :=
        Complex.ofRealCLM.hasFDerivAt.comp z Complex.imCLM.hasFDerivAt
      have hpow1 := hre_fd.pow p.val.1
      have hpow2 := him_fd.pow p.val.2
      have hprod' := ((hasFDerivAt_const (π p) z).mul hpow1).mul hpow2
      have hprod : HasFDerivAt (fun w : ℂ => π p * (w.re : ℂ) ^ p.val.1 * (w.im : ℂ) ^ p.val.2) _ z := hprod'
      rw [hprod.fderiv]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
      simp only [add_apply, smul_apply,
        ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, Complex.reCLM_apply,
        Complex.imCLM_apply, smul_zero, add_zero,
        Pi.mul_apply, smul_eq_mul, nsmul_eq_mul]
      have hre_le : |(z.re : ℝ)| ≤ ‖z‖ := Complex.abs_re_le_norm z
      have him_le : |(z.im : ℝ)| ≤ ‖z‖ := Complex.abs_im_le_norm z
      have hure_le : |(u.re : ℝ)| ≤ ‖u‖ := Complex.abs_re_le_norm u
      have huim_le : |(u.im : ℝ)| ≤ ‖u‖ := Complex.abs_im_le_norm u
      have hterm1 : ‖(p.val.1 : ℂ) * (z.re : ℂ) ^ (p.val.1 - 1) * (u.re : ℂ) * (π p * (z.im : ℂ) ^ p.val.2)‖ ≤
          (p.val.1 : ℝ) * ‖π p‖ * ‖z‖ ^ (d - 1) * ‖u‖ := by
        by_cases ha0 : p.val.1 = 0
        · simp [ha0]
        · have hsub : p.val.1 - 1 + p.val.2 ≤ d - 1 := by omega
          simp only [norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs]
          calc (p.val.1 : ℝ) * |z.re| ^ (p.val.1 - 1) * |u.re| * (‖π p‖ * |z.im| ^ p.val.2)
              ≤ (p.val.1 : ℝ) * ‖z‖ ^ (p.val.1 - 1) * ‖u‖ * (‖π p‖ * ‖z‖ ^ p.val.2) := by gcongr
            _ = (p.val.1 : ℝ) * ‖π p‖ * ‖z‖ ^ (p.val.1 - 1 + p.val.2) * ‖u‖ := by rw [pow_add]; ring
            _ ≤ (p.val.1 : ℝ) * ‖π p‖ * ‖z‖ ^ (d - 1) * ‖u‖ := by gcongr
      have hterm2 : ‖(p.val.2 : ℂ) * (z.im : ℂ) ^ (p.val.2 - 1) * (u.im : ℂ) * (π p * (z.re : ℂ) ^ p.val.1)‖ ≤
          (p.val.2 : ℝ) * ‖π p‖ * ‖z‖ ^ (d - 1) * ‖u‖ := by
        by_cases hb0 : p.val.2 = 0
        · simp [hb0]
        · have hsub : p.val.1 + (p.val.2 - 1) ≤ d - 1 := by omega
          simp only [norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs]
          calc (p.val.2 : ℝ) * |z.im| ^ (p.val.2 - 1) * |u.im| * (‖π p‖ * |z.re| ^ p.val.1)
              ≤ (p.val.2 : ℝ) * ‖z‖ ^ (p.val.2 - 1) * ‖u‖ * (‖π p‖ * ‖z‖ ^ p.val.1) := by gcongr
            _ = (p.val.2 : ℝ) * ‖π p‖ * ‖z‖ ^ (p.val.1 + (p.val.2 - 1)) * ‖u‖ := by rw [pow_add]; ring
            _ ≤ (p.val.2 : ℝ) * ‖π p‖ * ‖z‖ ^ (d - 1) * ‖u‖ := by gcongr
      have htri : ‖(π p * (z.re : ℂ) ^ p.val.1) * ((p.val.2 : ℂ) * (z.im : ℂ) ^ (p.val.2 - 1) * (u.im : ℂ)) +
          ((z.im : ℂ) ^ p.val.2 * (π p * ((p.val.1 : ℂ) * (z.re : ℂ) ^ (p.val.1 - 1) * (u.re : ℂ))))‖ ≤
          ((p.val.1 : ℝ) + (p.val.2 : ℝ)) * ‖π p‖ * ‖z‖ ^ (d - 1) * ‖u‖ := by
        have heq1 : (π p * (z.re : ℂ) ^ p.val.1) * ((p.val.2 : ℂ) * (z.im : ℂ) ^ (p.val.2 - 1) * (u.im : ℂ)) =
            (p.val.2 : ℂ) * (z.im : ℂ) ^ (p.val.2 - 1) * (u.im : ℂ) * (π p * (z.re : ℂ) ^ p.val.1) := by ring
        have heq2 : (z.im : ℂ) ^ p.val.2 * (π p * ((p.val.1 : ℂ) * (z.re : ℂ) ^ (p.val.1 - 1) * (u.re : ℂ))) =
            (p.val.1 : ℂ) * (z.re : ℂ) ^ (p.val.1 - 1) * (u.re : ℂ) * (π p * (z.im : ℂ) ^ p.val.2) := by ring
        rw [heq1, heq2]
        exact (norm_add_le _ _).trans (by linarith)
      have hsum_le : ((p.val.1 : ℝ) + (p.val.2 : ℝ)) ≤ (d : ℝ) := by exact_mod_cast hp_le
      have hfin : ((p.val.1 : ℝ) + (p.val.2 : ℝ)) * ‖π p‖ * ‖z‖ ^ (d - 1) * ‖u‖ ≤
          (d : ℝ) * ‖π p‖ * ‖z‖ ^ (d - 1) * ‖u‖ := by gcongr
      exact htri.trans hfin
  constructor
  · have hsum_fd : fderiv ℝ (polyEval π) z =
        ∑ p : {p : ℕ × ℕ // p ∈ monoFinset m},
          fderiv ℝ (fun w : ℂ => π p * (w.re : ℂ) ^ p.val.1 * (w.im : ℂ) ^ p.val.2) z := by
      unfold polyEval
      refine fderiv_fun_sum fun p _ => ?_
      have hre : DifferentiableAt ℝ (fun w : ℂ => (w.re : ℂ)) z :=
        Complex.ofRealCLM.differentiableAt.comp z Complex.reCLM.differentiableAt
      have him : DifferentiableAt ℝ (fun w : ℂ => (w.im : ℂ)) z :=
        Complex.ofRealCLM.differentiableAt.comp z Complex.imCLM.differentiableAt
      exact ((differentiableAt_const _).mul (hre.pow _)).mul (him.pow _)
    rw [hsum_fd]
    calc ‖∑ p, fderiv ℝ (fun w : ℂ => π p * (w.re : ℂ) ^ p.val.1 * (w.im : ℂ) ^ p.val.2) z‖
        ≤ ∑ p, ‖fderiv ℝ (fun w : ℂ => π p * (w.re : ℂ) ^ p.val.1 * (w.im : ℂ) ^ p.val.2) z‖ := norm_sum_le _ _
      _ ≤ ∑ p, (d : ℝ) * ‖π p‖ * ‖z‖ ^ (d - 1) := Finset.sum_le_sum fun p _ => hterm_fd p
      _ = (d : ℝ) * polyNorm π * ‖z‖ ^ (d - 1) := by
          unfold polyNorm; rw [Finset.mul_sum, Finset.sum_mul]
      _ ≤ C_p * ‖z‖ ^ (d - 1) := by
          dsimp [C_p]
          have hnn : 0 ≤ polyNorm π * ‖z‖ ^ (d - 1) := by positivity
          nlinarith
  · unfold polyEval
    calc ‖∑ p, π p * (z.re : ℂ) ^ p.val.1 * (z.im : ℂ) ^ p.val.2‖
        ≤ ∑ p, ‖π p * (z.re : ℂ) ^ p.val.1 * (z.im : ℂ) ^ p.val.2‖ := norm_sum_le _ _
      _ ≤ ∑ p, ‖π p‖ * ‖z‖ ^ d := Finset.sum_le_sum fun p _ => by
          by_cases hp_gt : d < p.val.1 + p.val.2
          · rw [hdeg p hp_gt]; simp
          · have hp_le : p.val.1 + p.val.2 ≤ d := not_lt.mp hp_gt
            simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
            calc ‖π p‖ * |z.re| ^ p.val.1 * |z.im| ^ p.val.2
                ≤ ‖π p‖ * ‖z‖ ^ p.val.1 * ‖z‖ ^ p.val.2 := by
                    gcongr; exact Complex.abs_re_le_norm z; exact Complex.abs_im_le_norm z
              _ = ‖π p‖ * ‖z‖ ^ (p.val.1 + p.val.2) := by rw [pow_add]; ring
              _ ≤ ‖π p‖ * ‖z‖ ^ d := by gcongr
      _ = polyNorm π * ‖z‖ ^ d := by unfold polyNorm; rw [Finset.sum_mul]
      _ ≤ C_p * ‖z‖ ^ d := by
          dsimp [C_p]
          have hnn : 0 ≤ polyNorm π * ‖z‖ ^ d := by positivity
          nlinarith

private lemma tendsto_sub_rpow_neg {M p : ℝ} (hp : 0 < p) :
    Tendsto (fun t : ℝ => (t - M) ^ (-p)) atTop (𝓝 0) := by
  have hsub : Tendsto (fun t : ℝ => t - M) atTop atTop :=
    (tendsto_atTop_add_const_right atTop (-M) tendsto_id).congr fun t => (sub_eq_add_neg t M).symm
  exact (tendsto_rpow_neg_atTop hp).comp hsub

private lemma mvt_cover_bound (F : ℂ → ℂ) {b M : ℝ} (hb : 0 < b) (hM : 0 < M) {Y : Set ℂ}
    (hcov : ∀ z : ℂ, 2 * b + 2 + M < ‖z‖ → ∃ y ∈ Y, ‖y - z‖ ≤ M)
    (hvan : ∀ y ∈ Y, 2 * b + 2 < ‖y‖ → F y = 0)
    {θ : ℂ} (hθ : ‖θ‖ = 1) {t B : ℝ}
    (ht_lo : max (8 * b + 2 * M + 2) (2 * b + 2 + 2 * M + 2) ≤ t)
    (hB_nn : 0 ≤ B)
    (hdiff : ∀ w ∈ Metric.closedBall (t • θ) M, DifferentiableAt ℝ F w)
    (hfd : ∀ w ∈ Metric.closedBall (t • θ) M, ‖fderiv ℝ F w‖ ≤ B) :
    ‖F (t • θ)‖ ≤ M * B := by
  have ht2 : 2 * b + 2 + 2 * M + 2 ≤ t := (le_max_right _ _).trans ht_lo
  have ht_pos : 0 < t := by
    have : 8 * b + 2 * M + 2 ≤ t := (le_max_left _ _).trans ht_lo
    linarith
  have hnt : ‖t • θ‖ = t := by rw [norm_smul, Real.norm_of_nonneg ht_pos.le, hθ, mul_one]
  obtain ⟨y, hyY, hyz⟩ := hcov (t • θ) (by rw [hnt]; linarith)
  have hy_norm : 2 * b + 2 < ‖y‖ := by
    have := norm_sub_norm_le (t • θ) y; rw [norm_sub_rev] at this; linarith
  have hFy : F y = 0 := hvan y hyY hy_norm
  have hmvt : ‖F (t • θ) - F y‖ ≤ B * ‖t • θ - y‖ :=
    Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) hdiff hfd (convex_closedBall (t • θ) M)
      (by simpa [Metric.mem_closedBall, dist_eq_norm] using hyz)
      (by simp [Metric.mem_closedBall, hM.le])
  rw [hFy, sub_zero, norm_sub_rev] at hmvt
  calc ‖F (t • θ)‖ ≤ B * ‖y - t • θ‖ := hmvt
    _ ≤ B * M := mul_le_mul_of_nonneg_left hyz hB_nn
    _ = M * B := mul_comm _ _

private lemma phase1_kill_poly_deg_pos {s b M : ℝ} (hs : -2 < s) (hb : 0 < b) (hM : 0 < M)
    {m : ℕ} {S : Finset ℂ} (hS : ∀ u ∈ S, ‖u‖ ≤ b) (c : ℂ → ℝ) (v : ℂ → ℂ) (π : Poly2D m)
    {Y : Set ℂ}
    (hcov : ∀ z : ℂ, 2 * b + 2 + M < ‖z‖ → ∃ y ∈ Y, ‖y - z‖ ≤ M)
    (hvan : ∀ y ∈ Y, 2 * b + 2 < ‖y‖ → euclField s S c v y + polyEval π y = 0) :
    ∀ p : {p : ℕ × ℕ // p ∈ monoFinset m}, 1 ≤ p.val.1 + p.val.2 → π p = 0 := by
  let E := euclField s S c v
  obtain ⟨CE0, hCE0, hE0_bd⟩ := euclField_decay_of_vanishing_jets hb hS c v 0 (fun j hj => by omega)
  suffices ∀ k : ℕ, k ≤ m → ∀ p : {p : ℕ × ℕ // p ∈ monoFinset m}, m - k < p.val.1 + p.val.2 → π p = 0 by
    intro p hp
    exact this m le_rfl p (by omega)
  intro k
  induction k with
  | zero =>
    intro _ p hp
    have := mem_monoFinset_iff.mp p.property
    omega
  | succ k ih =>
    intro hkm p hp
    set d := m - k
    have hd_pos : 1 ≤ d := by omega
    have hhi : ∀ q : {q : ℕ × ℕ // q ∈ monoFinset m}, d < q.val.1 + q.val.2 → π q = 0 :=
      ih (by omega)
    by_cases hpd : p.val.1 + p.val.2 = d
    · refine poly_homog_eq_zero_of_circle π (fun θ hθ => ?_) p hpd
      obtain ⟨Cp, hCp_nn, hCp⟩ := poly_fderiv_le π d hhi
      set R_big := max (max (8 * b + 2 * M + 2) (2 * b + 2 + 2 * M + 2)) 4
      have hF_bd : ∀ t : ℝ, R_big ≤ t →
          ‖E (t • θ) + polyEval π (t • θ)‖ ≤
            M * (CE0 * (t - M) ^ (-s - 2) + Cp * (t + M) ^ (d - 1)) := by
        intro t ht
        have ht_pos : 0 < t := by linarith [le_max_right (max (8 * b + 2 * M + 2) (2 * b + 2 + 2 * M + 2)) 4]
        have hnt : ‖t • θ‖ = t := by rw [norm_smul, Real.norm_of_nonneg ht_pos.le, hθ, mul_one]
        have htm : 0 < t - M := by
          have : 2 * b + 2 + 2 * M + 2 ≤ R_big := (le_max_right _ _).trans (le_max_left _ _)
          linarith
        refine mvt_cover_bound (fun w => E w + polyEval π w) hb hM hcov hvan hθ
          ((le_max_left _ _).trans ht) (by positivity) ?_ ?_
        · intro w hw
          rw [Metric.mem_closedBall, dist_eq_norm] at hw
          have hw_lo : 8 * b ≤ ‖w‖ := by
            have := norm_sub_norm_le (t • θ) w; rw [norm_sub_rev] at this
            have : 8 * b + 2 * M + 2 ≤ R_big := (le_max_left _ _).trans (le_max_left _ _)
            linarith
          have hE_diff : DifferentiableAt ℝ E w :=
            (euclField_analyticOnNhd s S c v w fun hu => by linarith [hS w hu]).differentiableAt
          have hP_diff : DifferentiableAt ℝ (polyEval π) w := by
            unfold polyEval
            refine DifferentiableAt.fun_sum fun q _ => ?_
            have hre := Complex.ofRealCLM.differentiableAt.comp w Complex.reCLM.differentiableAt
            have him := Complex.ofRealCLM.differentiableAt.comp w Complex.imCLM.differentiableAt
            exact ((differentiableAt_const _).mul (hre.pow _)).mul (him.pow _)
          exact hE_diff.add hP_diff
        · intro w hw
          rw [Metric.mem_closedBall, dist_eq_norm] at hw
          have hw_lo : t - M ≤ ‖w‖ := by
            have := norm_sub_norm_le (t • θ) w; rw [norm_sub_rev] at this; linarith
          have hw_hi : ‖w‖ ≤ t + M := by
            have := norm_add_le (t • θ) (w - t • θ); rw [add_sub_cancel] at this; linarith
          have hw_8b : 8 * b ≤ ‖w‖ := by
            have : 8 * b + 2 * M + 2 ≤ R_big := (le_max_left _ _).trans (le_max_left _ _)
            linarith
          have hw_1 : 1 ≤ ‖w‖ := by
            have : 4 ≤ R_big := le_max_right _ _
            have : 2 * b + 2 + 2 * M + 2 ≤ R_big := (le_max_right _ _).trans (le_max_left _ _)
            linarith
          have hE_diff : DifferentiableAt ℝ E w :=
            (euclField_analyticOnNhd s S c v w fun hu => by linarith [hS w hu]).differentiableAt
          have hP_diff : DifferentiableAt ℝ (polyEval π) w := by
            unfold polyEval
            refine DifferentiableAt.fun_sum fun q _ => ?_
            have hre := Complex.ofRealCLM.differentiableAt.comp w Complex.reCLM.differentiableAt
            have him := Complex.ofRealCLM.differentiableAt.comp w Complex.imCLM.differentiableAt
            exact ((differentiableAt_const _).mul (hre.pow _)).mul (him.pow _)
          rw [fderiv_fun_add hE_diff hP_diff]
          have h1 := (hE0_bd w hw_8b).2
          simp only [Nat.cast_zero, sub_zero] at h1
          have h1' : CE0 * ‖w‖ ^ (-s - 2) ≤ CE0 * (t - M) ^ (-s - 2) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos htm hw_lo (by linarith)) hCE0.le
          have h2 := (hCp w hw_1).1
          have h2' : Cp * ‖w‖ ^ (d - 1) ≤ Cp * (t + M) ^ (d - 1) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hw_hi _) hCp_nn
          exact (norm_add_le _ _).trans (add_le_add (h1.trans h1') (h2.trans h2'))
      -- Divide `E(t θ) + polyEval π (t θ)` by `t^d` and let `t → ∞`!
      set H_d := ∑ q ∈ (Finset.univ : Finset {q : ℕ × ℕ // q ∈ monoFinset m}).filter (fun q => q.val.1 + q.val.2 = d),
          π q * (θ.re : ℂ) ^ q.val.1 * (θ.im : ℂ) ^ q.val.2
      have hdecomp_poly : ∀ t : ℝ, 1 ≤ t →
          ‖(t ^ d : ℝ)⁻¹ • polyEval π (t • θ) - H_d‖ ≤ polyNorm π / t := by
        intro t ht
        have ht_pos : 0 < t := by linarith
        unfold polyEval
        rw [Finset.smul_sum]
        have hsplit_sum : (∑ q : {q : ℕ × ℕ // q ∈ monoFinset m},
            (t ^ d : ℝ)⁻¹ • (π q * ((t • θ).re : ℂ) ^ q.val.1 * ((t • θ).im : ℂ) ^ q.val.2)) - H_d =
            ∑ q ∈ Finset.univ.filter (fun q : {q : ℕ × ℕ // q ∈ monoFinset m} => q.val.1 + q.val.2 < d),
              (t ^ d : ℝ)⁻¹ • (π q * ((t • θ).re : ℂ) ^ q.val.1 * ((t • θ).im : ℂ) ^ q.val.2) := by
          have hpart : ∀ q : {q : ℕ × ℕ // q ∈ monoFinset m},
              (t ^ d : ℝ)⁻¹ • (π q * ((t • θ).re : ℂ) ^ q.val.1 * ((t • θ).im : ℂ) ^ q.val.2) =
              ((t ^ (q.val.1 + q.val.2) / t ^ d : ℝ) : ℂ) * (π q * (θ.re : ℂ) ^ q.val.1 * (θ.im : ℂ) ^ q.val.2) := by
            intro q
            simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
              zero_mul, sub_zero, Complex.mul_im, add_zero]
            push_cast
            rw [mul_pow, mul_pow, pow_add]; ring
          have heq_d : H_d = ∑ q ∈ Finset.univ.filter (fun q : {q : ℕ × ℕ // q ∈ monoFinset m} => q.val.1 + q.val.2 = d),
              (t ^ d : ℝ)⁻¹ • (π q * ((t • θ).re : ℂ) ^ q.val.1 * ((t • θ).im : ℂ) ^ q.val.2) := by
            dsimp [H_d]
            refine Finset.sum_congr rfl fun q hq => ?_
            have hp := hpart q
            rw [(Finset.mem_filter.mp hq).2, div_self (pow_pos ht_pos d).ne', Complex.ofReal_one, one_mul] at hp
            exact hp.symm
          rw [heq_d]
          have hsub := Finset.sum_sdiff (s₁ := Finset.univ.filter (fun q : {q : ℕ × ℕ // q ∈ monoFinset m} => q.val.1 + q.val.2 = d))
            (s₂ := Finset.univ) (Finset.subset_univ _)
            (f := fun q => (t ^ d : ℝ)⁻¹ • (π q * ((t • θ).re : ℂ) ^ q.val.1 * ((t • θ).im : ℂ) ^ q.val.2))
          have hdiff_eq : (∑ q : {q : ℕ × ℕ // q ∈ monoFinset m},
              (t ^ d : ℝ)⁻¹ • (π q * ((t • θ).re : ℂ) ^ q.val.1 * ((t • θ).im : ℂ) ^ q.val.2)) -
              (∑ q ∈ Finset.univ.filter (fun q : {q : ℕ × ℕ // q ∈ monoFinset m} => q.val.1 + q.val.2 = d),
              (t ^ d : ℝ)⁻¹ • (π q * ((t • θ).re : ℂ) ^ q.val.1 * ((t • θ).im : ℂ) ^ q.val.2)) =
              ∑ q ∈ Finset.univ \ Finset.univ.filter (fun q : {q : ℕ × ℕ // q ∈ monoFinset m} => q.val.1 + q.val.2 = d),
              (t ^ d : ℝ)⁻¹ • (π q * ((t • θ).re : ℂ) ^ q.val.1 * ((t • θ).im : ℂ) ^ q.val.2) :=
            (eq_sub_of_add_eq hsub).symm
          rw [hdiff_eq]
          refine (Finset.sum_subset (fun q hq => by
            simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and] at hq ⊢
            omega) (fun q hq hnot => ?_)).symm
          simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and] at hq hnot
          rw [hhi q (by omega)]; simp
        rw [hsplit_sum]
        calc ‖∑ q ∈ Finset.univ.filter (fun q : {q : ℕ × ℕ // q ∈ monoFinset m} => q.val.1 + q.val.2 < d),
              (t ^ d : ℝ)⁻¹ • (π q * ((t • θ).re : ℂ) ^ q.val.1 * ((t • θ).im : ℂ) ^ q.val.2)‖
            ≤ ∑ q ∈ Finset.univ.filter (fun q : {q : ℕ × ℕ // q ∈ monoFinset m} => q.val.1 + q.val.2 < d),
              ‖(t ^ d : ℝ)⁻¹ • (π q * ((t • θ).re : ℂ) ^ q.val.1 * ((t • θ).im : ℂ) ^ q.val.2)‖ := norm_sum_le _ _
          _ ≤ ∑ q ∈ Finset.univ.filter (fun q : {q : ℕ × ℕ // q ∈ monoFinset m} => q.val.1 + q.val.2 < d),
              ‖π q‖ / t := Finset.sum_le_sum fun q hq => by
                have hlt : q.val.1 + q.val.2 ≤ d - 1 := by
                  have := (Finset.mem_filter.mp hq).2; omega
                rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg ht_pos.le d)),
                  norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Complex.norm_real,
                  Real.norm_eq_abs, Real.norm_eq_abs]
                have hr1 : |(t • θ).re| ≤ t := by
                  have := Complex.abs_re_le_norm (t • θ)
                  rwa [norm_smul, Real.norm_of_nonneg ht_pos.le, hθ, mul_one] at this
                have hi1 : |(t • θ).im| ≤ t := by
                  have := Complex.abs_im_le_norm (t • θ)
                  rwa [norm_smul, Real.norm_of_nonneg ht_pos.le, hθ, mul_one] at this
                calc (t ^ d)⁻¹ * (‖π q‖ * |(t • θ).re| ^ q.val.1 * |(t • θ).im| ^ q.val.2)
                    ≤ (t ^ d)⁻¹ * (‖π q‖ * t ^ q.val.1 * t ^ q.val.2) := by gcongr
                  _ = ‖π q‖ * (t ^ (q.val.1 + q.val.2) / t ^ d) := by rw [pow_add]; ring
                  _ ≤ ‖π q‖ * (t ^ (d - 1) / t ^ d) := by gcongr
                  _ = ‖π q‖ / t := by
                      have htd : t ^ d = t ^ (d - 1) * t := by
                        conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
                      rw [htd]; field_simp [ht_pos.ne']
          _ ≤ ∑ q : {q : ℕ × ℕ // q ∈ monoFinset m}, ‖π q‖ / t :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity
          _ = polyNorm π / t := by unfold polyNorm; rw [Finset.sum_div]
      -- Show `‖H_d‖ = 0` by letting `t → ∞`!
      by_contra hHd
      have hHd_pos : 0 < ‖H_d‖ := norm_pos_iff.mpr hHd
      -- For large `t`, `‖H_d‖ ≤ ‖(t^d)⁻¹ • (E(t θ) + polyEval π (t θ))‖ + ‖(t^d)⁻¹ • E(t θ)‖ + polyNorm π / t → 0`!
      have hlim : Tendsto (fun t : ℝ =>
          (t ^ d)⁻¹ * (M * (CE0 * (t - M) ^ (-s - 2) + Cp * (t + M) ^ (d - 1))) +
          (t ^ d)⁻¹ * (CE0 * t ^ (-s - 1)) + polyNorm π / t) atTop (𝓝 0) := by
        -- Every term decays like a negative power of `t`!
        have ht1 : Tendsto (fun t : ℝ => (t ^ d)⁻¹ * (M * CE0 * (t - M) ^ (-s - 2))) atTop (𝓝 0) := by
          have h1 : Tendsto (fun t : ℝ => (t ^ d)⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by omega))
          have h2 : Tendsto (fun t : ℝ => (t - M) ^ (-s - 2)) atTop (𝓝 0) := by
            have h := tendsto_sub_rpow_neg (M := M) (p := s + 2) (by linarith)
            exact h.congr fun t => by congr 1; ring
          simpa [mul_assoc] using h1.mul ((tendsto_const_nhds (x := M * CE0)).mul h2)
        have ht2 : Tendsto (fun t : ℝ => (t ^ d)⁻¹ * (M * Cp * (t + M) ^ (d - 1))) atTop (𝓝 0) := by
          have heq : ∀ᶠ t : ℝ in atTop,
              (t ^ d)⁻¹ * (M * Cp * (t + M) ^ (d - 1)) =
              (M * Cp) * (1 + M / t) ^ (d - 1) * t⁻¹ := by
            filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
            have htd : t ^ d = t ^ (d - 1) * t := by
              conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
            have htm : t + M = t * (1 + M / t) := by field_simp [ht.ne']
            rw [htd, htm, mul_pow]
            field_simp [ht.ne']
          refine Tendsto.congr' (heq.mono fun _ h => h.symm) ?_
          have h1 : Tendsto (fun t : ℝ => (1 + M / t) ^ (d - 1)) atTop (𝓝 ((1 + 0) ^ (d - 1))) :=
            (((tendsto_const_nhds (x := (1 : ℝ))).add ((tendsto_const_nhds (x := M)).div_atTop tendsto_id)).pow (d - 1))
          simpa using (((tendsto_const_nhds (x := M * Cp)).mul h1).mul tendsto_inv_atTop_zero)
        have ht3 : Tendsto (fun t : ℝ => (t ^ d)⁻¹ * (CE0 * t ^ (-s - 1))) atTop (𝓝 0) := by
          have heq : ∀ᶠ t : ℝ in atTop,
              (t ^ d)⁻¹ * (CE0 * t ^ (-s - 1)) = CE0 * t ^ (-(s + 1 + (d : ℝ))) := by
            filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
            rw [← Real.rpow_natCast t d, ← Real.rpow_neg ht.le]
            calc t ^ (-(d : ℝ)) * (CE0 * t ^ (-s - 1)) = CE0 * (t ^ (-(d : ℝ)) * t ^ (-s - 1)) := by ring
              _ = CE0 * t ^ (-(s + 1 + (d : ℝ))) := by rw [← Real.rpow_add ht]; congr 2; ring
          refine Tendsto.congr' (heq.mono fun _ h => h.symm) ?_
          have hpos_e : 0 < s + 1 + (d : ℝ) := by
            have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
            linarith
          simpa using tendsto_const_nhds.mul (tendsto_rpow_neg_atTop hpos_e)
        have ht4 : Tendsto (fun t : ℝ => polyNorm π / t) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_id
        have hsum := ((ht1.add ht2).add ht3).add ht4
        simp only [add_zero] at hsum
        refine hsum.congr fun t => by ring
      obtain ⟨t, ht_big, hlt⟩ :=
        ((eventually_ge_atTop (max R_big 1)).and (hlim.eventually (gt_mem_nhds hHd_pos))).exists
      have htR : R_big ≤ t := (le_max_left _ _).trans ht_big
      have ht1 : 1 ≤ t := (le_max_right _ _).trans ht_big
      have ht_pos : 0 < t := by linarith
      have htri : ‖H_d‖ ≤ ‖(t ^ d : ℝ)⁻¹ • (E (t • θ) + polyEval π (t • θ))‖ +
          ‖(t ^ d : ℝ)⁻¹ • E (t • θ)‖ + ‖(t ^ d : ℝ)⁻¹ • polyEval π (t • θ) - H_d‖ := by
        have hEq : H_d = (t ^ d : ℝ)⁻¹ • (E (t • θ) + polyEval π (t • θ)) -
            (t ^ d : ℝ)⁻¹ • E (t • θ) - ((t ^ d : ℝ)⁻¹ • polyEval π (t • θ) - H_d) := by
          rw [smul_add]; abel
        calc ‖H_d‖ = ‖((t ^ d : ℝ)⁻¹ • (E (t • θ) + polyEval π (t • θ)) -
                (t ^ d : ℝ)⁻¹ • E (t • θ)) - ((t ^ d : ℝ)⁻¹ • polyEval π (t • θ) - H_d)‖ := by rw [← hEq]
          _ ≤ ‖(t ^ d : ℝ)⁻¹ • (E (t • θ) + polyEval π (t • θ)) - (t ^ d : ℝ)⁻¹ • E (t • θ)‖ +
              ‖(t ^ d : ℝ)⁻¹ • polyEval π (t • θ) - H_d‖ := norm_sub_le _ _
          _ ≤ ‖(t ^ d : ℝ)⁻¹ • (E (t • θ) + polyEval π (t • θ))‖ + ‖(t ^ d : ℝ)⁻¹ • E (t • θ)‖ +
              ‖(t ^ d : ℝ)⁻¹ • polyEval π (t • θ) - H_d‖ := by gcongr; exact norm_sub_le _ _
      have h1 : ‖(t ^ d : ℝ)⁻¹ • (E (t • θ) + polyEval π (t • θ))‖ ≤
          (t ^ d)⁻¹ * (M * (CE0 * (t - M) ^ (-s - 2) + Cp * (t + M) ^ (d - 1))) := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg ht_pos.le d))]
        exact mul_le_mul_of_nonneg_left (hF_bd t htR) (inv_nonneg.mpr (pow_nonneg ht_pos.le d))
      have h2 : ‖(t ^ d : ℝ)⁻¹ • E (t • θ)‖ ≤ (t ^ d)⁻¹ * (CE0 * t ^ (-s - 1)) := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg ht_pos.le d))]
        have ht8 : 8 * b ≤ ‖t • θ‖ := by
          rw [norm_smul, Real.norm_of_nonneg ht_pos.le, hθ, mul_one]
          have : 8 * b + 2 * M + 2 ≤ R_big := (le_max_left _ _).trans (le_max_left _ _)
          linarith
        have he := (hE0_bd (t • θ) ht8).1
        rw [norm_smul, Real.norm_of_nonneg ht_pos.le, hθ, mul_one] at he
        simp only [Nat.cast_zero, sub_zero] at he
        exact mul_le_mul_of_nonneg_left he (inv_nonneg.mpr (pow_nonneg ht_pos.le d))
      have h3 := hdecomp_poly t ht1
      linarith
    · exact hhi p (by omega)

private lemma phase2_kill_const {s b M : ℝ} (hs : -2 < s) (hb : 0 < b) (hM : 0 < M)
    {S : Finset ℂ} (hS : ∀ u ∈ S, ‖u‖ ≤ b) (c : ℂ → ℝ) (v : ℂ → ℂ) (c₀ : ℂ)
    {Y : Set ℂ}
    (hcov : ∀ z : ℂ, 2 * b + 2 + M < ‖z‖ → ∃ y ∈ Y, ‖y - z‖ ≤ M)
    (hvan : ∀ y ∈ Y, 2 * b + 2 < ‖y‖ → euclField s S c v y + c₀ = 0) :
    c₀ = 0 := by
  let E := euclField s S c v
  obtain ⟨CE0, hCE0, hE0_bd⟩ := euclField_decay_of_vanishing_jets hb hS c v 0 (fun j hj => by omega)
  set R_big := max (8 * b + 2 * M + 2) (2 * b + 2 + 2 * M + 2)
  have hEc_bd : ∀ θ : ℂ, ‖θ‖ = 1 → ∀ t : ℝ, R_big ≤ t →
      ‖E (t • θ) + c₀‖ ≤ M * CE0 * (t - M) ^ (-s - 2) := by
    intro θ hθ t ht
    have ht_pos : 0 < t := by linarith [le_max_right (8 * b + 2 * M + 2) (2 * b + 2 + 2 * M + 2)]
    have hnt : ‖t • θ‖ = t := by rw [norm_smul, Real.norm_of_nonneg ht_pos.le, hθ, mul_one]
    obtain ⟨y, hyY, hyz⟩ := hcov (t • θ) (by rw [hnt]; linarith [le_max_right (8 * b + 2 * M + 2) (2 * b + 2 + 2 * M + 2)])
    have hy_norm : 2 * b + 2 < ‖y‖ := by
      have := norm_sub_norm_le (t • θ) y; rw [norm_sub_rev] at this
      linarith [le_max_right (8 * b + 2 * M + 2) (2 * b + 2 + 2 * M + 2)]
    have hFy : E y + c₀ = 0 := hvan y hyY hy_norm
    have hmvt : ‖E (t • θ) - E y‖ ≤ (CE0 * (t - M) ^ (-s - 2)) * ‖t • θ - y‖ := by
      refine Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) ?_ ?_ (convex_closedBall (t • θ) M)
        (by simpa [Metric.mem_closedBall, dist_eq_norm] using hyz)
        (by simp [Metric.mem_closedBall, hM.le])
      · intro w hw
        rw [Metric.mem_closedBall, dist_eq_norm] at hw
        have hw_lo : 8 * b ≤ ‖w‖ := by
          have := norm_sub_norm_le (t • θ) w; rw [norm_sub_rev] at this
          linarith [le_max_left (8 * b + 2 * M + 2) (2 * b + 2 + 2 * M + 2)]
        exact (euclField_analyticOnNhd s S c v w fun hu => by linarith [hS w hu]).differentiableAt
      · intro w hw
        rw [Metric.mem_closedBall, dist_eq_norm] at hw
        have hw_lo : t - M ≤ ‖w‖ := by
          have := norm_sub_norm_le (t • θ) w; rw [norm_sub_rev] at this; linarith
        have hw_8b : 8 * b ≤ ‖w‖ := by linarith [le_max_left (8 * b + 2 * M + 2) (2 * b + 2 + 2 * M + 2)]
        have h1 := (hE0_bd w hw_8b).2
        simp only [Nat.cast_zero, sub_zero] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (by linarith [le_max_right (8 * b + 2 * M + 2) (2 * b + 2 + 2 * M + 2)]) hw_lo (by linarith)) hCE0.le)
    have heq : E (t • θ) + c₀ = E (t • θ) - E y := by linear_combination hFy
    rw [heq, norm_sub_rev] at *
    have hnn : 0 ≤ CE0 * (t - M) ^ (-s - 2) := by
      have : 0 < t - M := by linarith [le_max_right (8 * b + 2 * M + 2) (2 * b + 2 + 2 * M + 2)]
      positivity
    nlinarith
  rcases lt_trichotomy s (-1) with hlt | rfl | hgt
  · -- Case `-2 < s < -1`: first show `G_ext s S c v θ 0 = 0` for all `‖θ‖ = 1`!
    have hG0 : ∀ θ : ℂ, ‖θ‖ = 1 → G_ext s S c v θ 0 = 0 := by
      intro θ hθ
      have htend_G : Tendsto (fun t : ℝ => G_ext s S c v θ (t⁻¹)) atTop (𝓝 (G_ext s S c v θ 0)) :=
        ((G_ext_analyticAt_zero hb hS c v hθ).continuousAt.tendsto).comp tendsto_inv_atTop_zero
      have htend_0 : Tendsto (fun t : ℝ => G_ext s S c v θ (t⁻¹)) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero_norm' ?_ (by
          have h1 : Tendsto (fun t : ℝ => M * CE0 * (t - M) ^ (-s - 2) * t ^ (s + 1)) atTop (𝓝 0) := by
            have heq : ∀ᶠ t : ℝ in atTop,
                M * CE0 * (t - M) ^ (-s - 2) * t ^ (s + 1) =
                M * CE0 * (1 - M / t) ^ (-s - 2) * t⁻¹ := by
              filter_upwards [eventually_gt_atTop (2 * M)] with t ht
              have ht_pos : 0 < t := by linarith
              have htm : t - M = t * (1 - M / t) := by field_simp [ht_pos.ne']
              rw [htm, Real.mul_rpow ht_pos.le (by
                have : M / t < 1 / 2 := (div_lt_iff₀ ht_pos).mpr (by linarith)
                linarith)]
              have hpow : t ^ (-s - 2) * t ^ (s + 1) = t⁻¹ := by
                rw [← Real.rpow_add ht_pos]; rw [show -s - 2 + (s + 1) = -1 by ring, Real.rpow_neg_one]
              calc M * CE0 * (t ^ (-s - 2) * (1 - M / t) ^ (-s - 2)) * t ^ (s + 1)
                  = M * CE0 * (1 - M / t) ^ (-s - 2) * (t ^ (-s - 2) * t ^ (s + 1)) := by ring
                _ = M * CE0 * (1 - M / t) ^ (-s - 2) * t⁻¹ := by rw [hpow]
            refine Tendsto.congr' (heq.mono fun _ h => h.symm) ?_
            have hsub : Tendsto (fun t : ℝ => 1 - M / t) atTop (𝓝 1) := by
              simpa only [sub_zero, id_eq] using (tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_const_nhds (x := M)).div_atTop tendsto_id)
            have hlim1 : Tendsto (fun t : ℝ => (1 - M / t) ^ (-s - 2)) atTop (𝓝 ((1 : ℝ) ^ (-s - 2))) :=
              (Real.continuousAt_rpow_const (1 : ℝ) (-s - 2) (Or.inl one_ne_zero)).tendsto.comp hsub
            simpa using (((tendsto_const_nhds (x := M * CE0)).mul hlim1).mul tendsto_inv_atTop_zero)
          have h2 : Tendsto (fun t : ℝ => ‖c₀‖ * t ^ (s + 1)) atTop (𝓝 0) := by
            have hpow : Tendsto (fun t : ℝ => t ^ (s + 1)) atTop (𝓝 0) := by
              have := tendsto_rpow_neg_atTop (show 0 < -(s + 1) by linarith)
              simpa [neg_neg] using this
            simpa using (tendsto_const_nhds (x := ‖c₀‖)).mul hpow
          simpa using h1.add h2)
        filter_upwards [eventually_ge_atTop (max R_big 1)] with t ht
        have htR : R_big ≤ t := (le_max_left _ _).trans ht
        have ht_pos : 0 < t := by linarith [le_max_right R_big 1]
        have hnt : ‖t • θ‖ = t := by rw [norm_smul, Real.norm_of_nonneg ht_pos.le, hθ, mul_one]
        have hnotin : ∀ u ∈ S, t • θ ≠ u := fun u hu h => by
          have := congrArg norm h; rw [hnt] at this
          linarith [hS u hu, le_max_left (8 * b + 2 * M + 2) (2 * b + 2 + 2 * M + 2)]
        have hEq := euclField_eq_G_ext (s := s) (S := S) (c := c) (v := v) (z := t • θ) (by linarith) hnotin
        rw [hnt] at hEq
        have hunit : (t⁻¹ : ℝ) • (t • θ) = θ := by rw [smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul]
        rw [hunit] at hEq
        have hG_eq : G_ext s S c v θ t⁻¹ = (t ^ (s + 1) : ℝ) • E (t • θ) := by
          change G_ext s S c v θ t⁻¹ = (t ^ (s + 1) : ℝ) • euclField s S c v (t • θ)
          rw [hEq, smul_smul, ← Real.rpow_add ht_pos]; norm_num
        rw [Real.norm_of_nonneg (norm_nonneg _), hG_eq, norm_smul,
          Real.norm_of_nonneg (Real.rpow_nonneg ht_pos.le _)]
        have htri : ‖E (t • θ)‖ ≤ ‖E (t • θ) + c₀‖ + ‖c₀‖ := by
          have := norm_sub_le (E (t • θ) + c₀) c₀; simpa using this
        have hbd := hEc_bd θ hθ t htR
        calc t ^ (s + 1) * ‖E (t • θ)‖
            ≤ t ^ (s + 1) * (M * CE0 * (t - M) ^ (-s - 2) + ‖c₀‖) := by gcongr; linarith
          _ = M * CE0 * (t - M) ^ (-s - 2) * t ^ (s + 1) + ‖c₀‖ * t ^ (s + 1) := by ring
      exact tendsto_nhds_unique htend_G htend_0
    -- Now use `n = 1` decay: `‖E(z)‖ ≤ CE1 * ‖z‖ ^ (-s - 2) → 0` (since `-s - 2 < 0`)!
    obtain ⟨CE1, hCE1, hE1_bd⟩ := euclField_decay_of_vanishing_jets hb hS c v 1
      (fun j hj θ hθ => by
        have hj0 : j = 0 := by omega
        subst hj0; simpa using hG0 θ hθ)
    by_contra hc_ne
    have hpos : 0 < ‖c₀‖ := norm_pos_iff.mpr hc_ne
    have hlim : Tendsto (fun t : ℝ => M * CE0 * (t - M) ^ (-s - 2) + CE1 * t ^ (-s - 2)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => M * CE0 * (t - M) ^ (-s - 2)) atTop (𝓝 0) := by
        have h : Tendsto (fun t : ℝ => (t - M) ^ (-s - 2)) atTop (𝓝 0) := by
          rw [show -s - 2 = -(s + 2) by ring]; exact tendsto_sub_rpow_neg (by linarith)
        simpa using (tendsto_const_nhds (x := M * CE0)).mul h
      have h2 : Tendsto (fun t : ℝ => CE1 * t ^ (-s - 2)) atTop (𝓝 0) := by
        have h : Tendsto (fun t : ℝ => t ^ (-s - 2)) atTop (𝓝 0) := by
          rw [show -s - 2 = -(s + 2) by ring]; exact tendsto_rpow_neg_atTop (show 0 < s + 2 by linarith)
        simpa using (tendsto_const_nhds (x := CE1)).mul h
      simpa using h1.add h2
    obtain ⟨t, ht, hlt⟩ := ((eventually_ge_atTop (max R_big 1)).and (hlim.eventually (gt_mem_nhds hpos))).exists
    have ht_pos : 0 < t := by linarith [le_max_right R_big 1]
    have htri : ‖c₀‖ ≤ ‖E (t • (1 : ℂ)) + c₀‖ + ‖E (t • (1 : ℂ))‖ := by
      have := norm_sub_le (E (t • (1 : ℂ)) + c₀) (E (t • (1 : ℂ))); simpa using this
    have h1 := hEc_bd 1 (by simp) t ((le_max_left _ _).trans ht)
    have h2 := (hE1_bd (t • (1 : ℂ)) (by
      rw [norm_smul, Real.norm_of_nonneg ht_pos.le, norm_one, mul_one]
      linarith [(le_max_left _ _).trans ht, le_max_left (8 * b + 2 * M + 2) (2 * b + 2 + 2 * M + 2)])).1
    rw [norm_smul, Real.norm_of_nonneg ht_pos.le, norm_one, mul_one] at h2
    have hsub2 : -s - 1 - ((1 : ℕ) : ℝ) = -s - 2 := by norm_num; ring
    rw [hsub2] at h2
    linarith
  · -- Case `s = -1`: `G_ext (-1) S c v θ 0 + c₀ = 0` for `θ = 1` and `θ = -1`; add them!
    have hlim_theta : ∀ θ : ℂ, ‖θ‖ = 1 → G_ext (-1) S c v θ 0 + c₀ = 0 := by
      intro θ hθ
      have htend_G : Tendsto (fun t : ℝ => G_ext (-1) S c v θ (t⁻¹) + c₀) atTop (𝓝 (G_ext (-1) S c v θ 0 + c₀)) :=
        (((G_ext_analyticAt_zero hb hS c v hθ).continuousAt.tendsto).comp tendsto_inv_atTop_zero).add tendsto_const_nhds
      have htend_0 : Tendsto (fun t : ℝ => G_ext (-1) S c v θ (t⁻¹) + c₀) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero_norm' ?_ (by
          have h1 : Tendsto (fun t : ℝ => M * CE0 * (t - M) ^ (-(-1 : ℝ) - 2)) atTop (𝓝 0) := by
            have hpow : Tendsto (fun t : ℝ => (t - M) ^ (-1 : ℝ)) atTop (𝓝 0) :=
              tendsto_sub_rpow_neg one_pos
            have : (-(-1 : ℝ) - 2) = -1 := by norm_num
            rw [this]; simpa using (tendsto_const_nhds (x := M * CE0)).mul hpow
          exact h1)
        filter_upwards [eventually_ge_atTop (max R_big 1)] with t ht
        have htR : R_big ≤ t := (le_max_left _ _).trans ht
        have ht_pos : 0 < t := by linarith [le_max_right R_big 1]
        have hnt : ‖t • θ‖ = t := by rw [norm_smul, Real.norm_of_nonneg ht_pos.le, hθ, mul_one]
        have hnotin : ∀ u ∈ S, t • θ ≠ u := fun u hu h => by
          have := congrArg norm h; rw [hnt] at this
          linarith [hS u hu, le_max_left (8 * b + 2 * M + 2) (2 * b + 2 + 2 * M + 2)]
        have hEq := euclField_eq_G_ext (s := -1) (S := S) (c := c) (v := v) (z := t • θ) (by linarith) hnotin
        rw [hnt] at hEq
        have hunit : (t⁻¹ : ℝ) • (t • θ) = θ := by rw [smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul]
        rw [hunit] at hEq
        have hpow0 : -(-1 : ℝ) - 1 = 0 := by norm_num
        rw [hpow0, Real.rpow_zero, one_smul] at hEq
        rw [Real.norm_of_nonneg (norm_nonneg _), ← hEq]
        exact hEc_bd θ hθ t htR
      exact tendsto_nhds_unique htend_G htend_0
    have h1 := hlim_theta 1 (by simp)
    have h2 := hlim_theta (-1) (by simp)
    have hodd : G_ext (-1) S c v (-1) 0 = -G_ext (-1) S c v 1 0 := by
      unfold G_ext
      simp only [zero_smul, sub_zero, norm_neg, norm_one, one_pow, zero_mul, mul_zero,
        neg_zero, smul_zero, Finset.sum_const_zero, add_zero, smul_neg, mul_neg, Finset.sum_neg_distrib]
    rw [hodd] at h2
    have : (2 : ℂ) * c₀ = 0 := by linear_combination h1 + h2
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  · -- Case `-1 < s`: `E(t • 1) → 0` directly!
    by_contra hc_ne
    have hpos : 0 < ‖c₀‖ := norm_pos_iff.mpr hc_ne
    have hlim : Tendsto (fun t : ℝ => M * CE0 * (t - M) ^ (-s - 2) + CE0 * t ^ (-s - 1)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => M * CE0 * (t - M) ^ (-s - 2)) atTop (𝓝 0) := by
        have h : Tendsto (fun t : ℝ => (t - M) ^ (-s - 2)) atTop (𝓝 0) := by
          rw [show -s - 2 = -(s + 2) by ring]; exact tendsto_sub_rpow_neg (by linarith)
        simpa using (tendsto_const_nhds (x := M * CE0)).mul h
      have h2 : Tendsto (fun t : ℝ => CE0 * t ^ (-s - 1)) atTop (𝓝 0) := by
        have h : Tendsto (fun t : ℝ => t ^ (-s - 1)) atTop (𝓝 0) := by
          rw [show -s - 1 = -(s + 1) by ring]; exact tendsto_rpow_neg_atTop (show 0 < s + 1 by linarith)
        simpa using (tendsto_const_nhds (x := CE0)).mul h
      simpa using h1.add h2
    obtain ⟨t, ht, hlt⟩ := ((eventually_ge_atTop (max R_big 1)).and (hlim.eventually (gt_mem_nhds hpos))).exists
    have ht_pos : 0 < t := by linarith [le_max_right R_big 1]
    have htri : ‖c₀‖ ≤ ‖E (t • (1 : ℂ)) + c₀‖ + ‖E (t • (1 : ℂ))‖ := by
      have := norm_sub_le (E (t • (1 : ℂ)) + c₀) (E (t • (1 : ℂ))); simpa using this
    have h1 := hEc_bd 1 (by simp) t ((le_max_left _ _).trans ht)
    have h2 := (hE0_bd (t • (1 : ℂ)) (by
      rw [norm_smul, Real.norm_of_nonneg ht_pos.le, norm_one, mul_one]
      linarith [(le_max_left _ _).trans ht, le_max_left (8 * b + 2 * M + 2) (2 * b + 2 + 2 * M + 2)])).1
    rw [norm_smul, Real.norm_of_nonneg ht_pos.le, norm_one, mul_one] at h2
    simp only [Nat.cast_zero, sub_zero] at h2
    linarith

private lemma phase3_kill_all_jets {s b M : ℝ} (hs : -2 < s) (hb : 0 < b) (hM : 0 < M)
    {S : Finset ℂ} (hS : ∀ u ∈ S, ‖u‖ ≤ b) (c : ℂ → ℝ) (v : ℂ → ℂ)
    {Y : Set ℂ}
    (hcov : ∀ z : ℂ, 2 * b + 2 + M < ‖z‖ → ∃ y ∈ Y, ‖y - z‖ ≤ M)
    (hE_van : ∀ y ∈ Y, 2 * b + 2 < ‖y‖ → euclField s S c v y = 0) :
    ∀ n : ℕ, ∀ θ : ℂ, ‖θ‖ = 1 → iteratedDeriv n (fun τ => G_ext s S c v θ τ) 0 = 0 := by
  let E := euclField s S c v
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro θ hθ
      obtain ⟨Cn, hCn, hEn_bd⟩ := euclField_decay_of_vanishing_jets hb hS c v n ih
      -- For large `t`, `‖G_ext θ (1/t)‖ = t^(s+1) * ‖E(t θ)‖ ≤ M * Cn * t^(s+1) * (t - M)^(-s - 2 - n) = O(t^(-n - 1))`.
      set R_big := max (8 * b + 2 * M + 2) (2 * b + 2 + 2 * M + 2)
      have hG_small : ∀ t : ℝ, R_big ≤ t →
          ‖G_ext s S c v θ t⁻¹‖ ≤ M * Cn * t ^ (s + 1) * (t - M) ^ (-s - 2 - (n : ℝ)) := by
        intro t ht
        have ht_pos : 0 < t := by linarith [le_max_right (8 * b + 2 * M + 2) (2 * b + 2 + 2 * M + 2)]
        have hnt : ‖t • θ‖ = t := by rw [norm_smul, Real.norm_of_nonneg ht_pos.le, hθ, mul_one]
        obtain ⟨y, hyY, hyz⟩ := hcov (t • θ) (by rw [hnt]; linarith [le_max_right (8 * b + 2 * M + 2) (2 * b + 2 + 2 * M + 2)])
        have hy_norm : 2 * b + 2 < ‖y‖ := by
          have := norm_sub_norm_le (t • θ) y; rw [norm_sub_rev] at this
          linarith [le_max_right (8 * b + 2 * M + 2) (2 * b + 2 + 2 * M + 2)]
        have hEy : E y = 0 := hE_van y hyY hy_norm
        have hmvt : ‖E (t • θ) - E y‖ ≤ (Cn * (t - M) ^ (-s - 2 - (n : ℝ))) * ‖t • θ - y‖ := by
          refine Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) ?_ ?_ (convex_closedBall (t • θ) M)
            (by simpa [Metric.mem_closedBall, dist_eq_norm] using hyz)
            (by simp [Metric.mem_closedBall, hM.le])
          · intro w hw
            rw [Metric.mem_closedBall, dist_eq_norm] at hw
            have hw_lo : 8 * b ≤ ‖w‖ := by
              have := norm_sub_norm_le (t • θ) w; rw [norm_sub_rev] at this
              linarith [le_max_left (8 * b + 2 * M + 2) (2 * b + 2 + 2 * M + 2)]
            exact (euclField_analyticOnNhd s S c v w fun hu => by linarith [hS w hu]).differentiableAt
          · intro w hw
            rw [Metric.mem_closedBall, dist_eq_norm] at hw
            have hw_lo : t - M ≤ ‖w‖ := by
              have := norm_sub_norm_le (t • θ) w; rw [norm_sub_rev] at this; linarith
            have hw_8b : 8 * b ≤ ‖w‖ := by linarith [le_max_left (8 * b + 2 * M + 2) (2 * b + 2 + 2 * M + 2)]
            have h1 := (hEn_bd w hw_8b).2
            exact h1.trans (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos (by linarith [le_max_right (8 * b + 2 * M + 2) (2 * b + 2 + 2 * M + 2)]) hw_lo (by linarith)) hCn.le)
        rw [hEy, sub_zero, norm_sub_rev] at hmvt
        have hnotin : ∀ u ∈ S, t • θ ≠ u := fun u hu h => by
          have := congrArg norm h; rw [hnt] at this
          linarith [hS u hu, le_max_left (8 * b + 2 * M + 2) (2 * b + 2 + 2 * M + 2)]
        have hEq := euclField_eq_G_ext (s := s) (S := S) (c := c) (v := v) (z := t • θ) (by linarith) hnotin
        rw [hnt] at hEq
        have hunit : (t⁻¹ : ℝ) • (t • θ) = θ := by rw [smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul]
        rw [hunit] at hEq
        have hG_eq : G_ext s S c v θ t⁻¹ = (t ^ (s + 1) : ℝ) • E (t • θ) := by
          change G_ext s S c v θ t⁻¹ = (t ^ (s + 1) : ℝ) • euclField s S c v (t • θ)
          rw [hEq, smul_smul, ← Real.rpow_add ht_pos]; norm_num
        rw [hG_eq, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg ht_pos.le _)]
        have hE_le : ‖E (t • θ)‖ ≤ M * Cn * (t - M) ^ (-s - 2 - (n : ℝ)) := by
          have hnn : 0 ≤ Cn * (t - M) ^ (-s - 2 - (n : ℝ)) := by
            have : 0 < t - M := by linarith [le_max_right (8 * b + 2 * M + 2) (2 * b + 2 + 2 * M + 2)]
            positivity
          nlinarith
        calc t ^ (s + 1) * ‖E (t • θ)‖
            ≤ t ^ (s + 1) * (M * Cn * (t - M) ^ (-s - 2 - (n : ℝ))) := by gcongr
          _ = M * Cn * t ^ (s + 1) * (t - M) ^ (-s - 2 - (n : ℝ)) := by ring
      -- Compare `t^n • G_ext θ (t⁻¹) → 0` with Taylor expansion `t^n • G_ext θ (t⁻¹) → (n!)⁻¹ • iteratedDeriv n (G_ext θ) 0`!
      have htend_0 : Tendsto (fun t : ℝ => (t ^ n : ℝ) • G_ext s S c v θ t⁻¹) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero_norm' ?_ (by
          have heq : ∀ᶠ t : ℝ in atTop,
              t ^ n * (M * Cn * t ^ (s + 1) * (t - M) ^ (-s - 2 - (n : ℝ))) =
              M * Cn * (1 - M / t) ^ (-s - 2 - (n : ℝ)) * t⁻¹ := by
            filter_upwards [eventually_gt_atTop (2 * M)] with t ht
            have ht_pos : 0 < t := by linarith
            have htm : t - M = t * (1 - M / t) := by field_simp [ht_pos.ne']
            rw [htm, Real.mul_rpow ht_pos.le (by
              have : M / t < 1 / 2 := (div_lt_iff₀ ht_pos).mpr (by linarith); linarith),
              ← Real.rpow_natCast t n]
            have hpow : t ^ (n : ℝ) * t ^ (s + 1) * t ^ (-s - 2 - (n : ℝ)) = t⁻¹ := by
              rw [← Real.rpow_add ht_pos, ← Real.rpow_add ht_pos]
              rw [show (n : ℝ) + (s + 1) + (-s - 2 - (n : ℝ)) = -1 by ring, Real.rpow_neg_one]
            calc t ^ (n : ℝ) * (M * Cn * t ^ (s + 1) * (t ^ (-s - 2 - (n : ℝ)) * (1 - M / t) ^ (-s - 2 - (n : ℝ))))
                = M * Cn * (1 - M / t) ^ (-s - 2 - (n : ℝ)) * (t ^ (n : ℝ) * t ^ (s + 1) * t ^ (-s - 2 - (n : ℝ))) := by ring
              _ = M * Cn * (1 - M / t) ^ (-s - 2 - (n : ℝ)) * t⁻¹ := by rw [hpow]
          refine Tendsto.congr' (heq.mono fun _ h => h.symm) ?_
          have hsub : Tendsto (fun t : ℝ => 1 - M / t) atTop (𝓝 1) := by
            simpa only [sub_zero, id_eq] using (tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_const_nhds (x := M)).div_atTop tendsto_id)
          have hlim1 : Tendsto (fun t : ℝ => (1 - M / t) ^ (-s - 2 - (n : ℝ))) atTop (𝓝 ((1 : ℝ) ^ (-s - 2 - (n : ℝ)))) :=
            (Real.continuousAt_rpow_const (1 : ℝ) (-s - 2 - (n : ℝ)) (Or.inl one_ne_zero)).tendsto.comp hsub
          simpa using (((tendsto_const_nhds (x := M * Cn)).mul hlim1).mul tendsto_inv_atTop_zero))
        filter_upwards [eventually_ge_atTop (max R_big 1)] with t ht
        have ht_pos : 0 < t := by linarith [le_max_right R_big 1]
        rw [Real.norm_of_nonneg (norm_nonneg _), norm_smul, Real.norm_of_nonneg (pow_nonneg ht_pos.le n)]
        exact mul_le_mul_of_nonneg_left (hG_small t ((le_max_left _ _).trans ht)) (pow_nonneg ht_pos.le n)
      -- By Taylor's theorem of order `n` on `[0, 1/(8b)]`, `‖G_ext θ τ - (n!)⁻¹ • τ^n • iteratedDeriv n (G_ext θ) 0‖ ≤ C * τ^(n+1)`.
      set τ₁ := 1 / (8 * b)
      have hτ₁ : 0 < τ₁ := by positivity
      have hG_cd : ContDiffOn ℝ ((n : ℕ) + 1) (fun τ => G_ext s S c v θ τ) (Set.Icc 0 τ₁) := by
        intro τ hτ
        have h1 := G_ext_contDiffAt (s := s) hb hS c v (q := (θ, τ)) (by linarith) (by
          rw [abs_of_nonneg hτ.1]
          exact lt_of_le_of_lt hτ.2 (by dsimp [τ₁]; rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith))
        exact ((h1.comp τ (contDiffAt_const.prodMk contDiffAt_id)).of_le (by exact_mod_cast le_top)).contDiffWithinAt
      have hcont_d : ContinuousOn (fun τ => ‖iteratedDerivWithin (n + 1) (fun u => G_ext s S c v θ u) (Set.Icc 0 τ₁) τ‖)
          (Set.Icc 0 τ₁) := by
        intro τ hτ
        have hev : (fun u => iteratedDerivWithin (n + 1) (fun x => G_ext s S c v θ x) (Set.Icc 0 τ₁) u) =ᶠ[𝓝[Set.Icc 0 τ₁] τ]
            fun u => iteratedDeriv (n + 1) (fun x => G_ext s S c v θ x) u := by
          filter_upwards [self_mem_nhdsWithin] with u hu
          have h1 := G_ext_contDiffAt (s := s) hb hS c v (q := (θ, u)) (by linarith) (by
            rw [abs_of_nonneg hu.1]
            exact lt_of_le_of_lt hu.2 (by dsimp [τ₁]; rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith))
          have hcd_u : ContDiffAt ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (fun x => G_ext s S c v θ x) u :=
            (h1.comp u (contDiffAt_const.prodMk contDiffAt_id)).of_le
              (WithTop.coe_le_coe.mpr (le_top : ((n + 1 : ℕ) : ℕ∞) ≤ ⊤))
          exact iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hτ₁) hcd_u hu
        have h1 := G_ext_contDiffAt (s := s) hb hS c v (q := (θ, τ)) (by linarith) (by
          rw [abs_of_nonneg hτ.1]
          exact lt_of_le_of_lt hτ.2 (by dsimp [τ₁]; rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith))
        have hcd_top : ContDiffAt ℝ (⊤ : ℕ∞) (fun x => G_ext s S c v θ x) τ :=
          h1.comp τ (contDiffAt_const.prodMk contDiffAt_id)
        have hcont_it : ContinuousAt (iteratedDeriv (n + 1) fun x => G_ext s S c v θ x) τ := by
          have h1 := hcd_top.continuousAt_iteratedFDeriv (k := n + 1) (by exact_mod_cast le_top)
          have heq : (iteratedDeriv (n + 1) fun x => G_ext s S c v θ x) =
              fun t => iteratedFDeriv ℝ (n + 1) (fun x => G_ext s S c v θ x) t (fun _ => 1) := by
            ext t; exact iteratedDeriv_eq_iteratedFDeriv
          rw [heq]
          exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (n + 1) => ℝ) ℂ (fun _ => 1)).continuous.continuousAt.comp h1
        exact (hcont_it.norm.continuousWithinAt.congr_of_eventuallyEq (hev.mono fun _ h => congrArg norm h)
          (by
            have hEq := iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hτ₁)
              (hcd_top.of_le (WithTop.coe_le_coe.mpr (le_top : ((n + 1 : ℕ) : ℕ∞) ≤ ⊤))) hτ
            exact congrArg norm hEq))
      obtain ⟨M_t, hMt⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_d
      set C_t := max M_t 0
      have htend_val : Tendsto (fun t : ℝ => (t ^ n : ℝ) • G_ext s S c v θ t⁻¹) atTop
          (𝓝 (((n.factorial : ℝ)⁻¹) • iteratedDeriv n (fun τ => G_ext s S c v θ τ) 0)) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero_norm' ?_ (by
          have h1 : Tendsto (fun t : ℝ => (C_t / (n.factorial : ℝ)) * t⁻¹) atTop (𝓝 0) := by
            simpa using (tendsto_const_nhds (x := C_t / (n.factorial : ℝ))).mul tendsto_inv_atTop_zero
          exact h1)
        filter_upwards [eventually_ge_atTop (max (8 * b) 1)] with t ht
        have ht_pos : 0 < t := by linarith [le_max_right (8 * b) 1]
        have hτ_mem : t⁻¹ ∈ Set.Icc (0 : ℝ) τ₁ :=
          ⟨inv_nonneg.mpr ht_pos.le, by dsimp [τ₁]; rw [one_div]; exact inv_anti₀ (by positivity) ((le_max_left _ _).trans ht)⟩
        have hrem := taylor_mean_remainder_bound (f := fun τ => G_ext s S c v θ τ) (a := 0) (b := τ₁)
          (x := t⁻¹) (n := n) (C := C_t) (by simpa using hG_cd) hτ_mem (fun u hu => by
            have h1 := hMt u hu; rw [Real.norm_of_nonneg (norm_nonneg _)] at h1; exact h1.trans (le_max_left _ _))
        have htay_eq : taylorWithinEval (fun τ => G_ext s S c v θ τ) n (Set.Icc 0 τ₁) 0 t⁻¹ =
            ((t⁻¹) ^ n * (n.factorial : ℝ)⁻¹) • iteratedDeriv n (fun τ => G_ext s S c v θ τ) 0 := by
          rw [taylor_within_apply, Finset.sum_range_succ]
          have hprev : ∑ i ∈ Finset.range n,
              ((i.factorial : ℝ)⁻¹ * (t⁻¹ - 0) ^ i) •
                iteratedDerivWithin i (fun τ => G_ext s S c v θ τ) (Set.Icc 0 τ₁) 0 = 0 := by
            refine Finset.sum_eq_zero fun i hi => ?_
            have hin : i < n := Finset.mem_range.mp hi
            have h1 := G_ext_contDiffAt (s := s) hb hS c v (q := (θ, 0)) (by linarith) (by dsimp; rw [abs_zero]; positivity)
            have hcd_0 : ContDiffAt ℝ ((i : ℕ) : WithTop ℕ∞) (fun τ => G_ext s S c v θ τ) 0 :=
              (h1.comp 0 (contDiffAt_const.prodMk contDiffAt_id)).of_le
                (WithTop.coe_le_coe.mpr (le_top : (i : ℕ∞) ≤ ⊤))
            rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hτ₁) hcd_0 ⟨le_rfl, hτ₁.le⟩]
            rw [ih i hin θ hθ, smul_zero]
          rw [hprev, zero_add, sub_zero]
          have h1 := G_ext_contDiffAt (s := s) hb hS c v (q := (θ, 0)) (by linarith) (by dsimp; rw [abs_zero]; positivity)
          have hcd_n : ContDiffAt ℝ ((n : ℕ) : WithTop ℕ∞) (fun τ => G_ext s S c v θ τ) 0 :=
            (h1.comp 0 (contDiffAt_const.prodMk contDiffAt_id)).of_le
              (WithTop.coe_le_coe.mpr (le_top : (n : ℕ∞) ≤ ⊤))
          rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hτ₁) hcd_n ⟨le_rfl, hτ₁.le⟩]
          congr 1; ring
        rw [htay_eq, sub_zero] at hrem
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        have hsm : (t ^ n : ℝ) • G_ext s S c v θ t⁻¹ -
            ((n.factorial : ℝ)⁻¹) • iteratedDeriv n (fun τ => G_ext s S c v θ τ) 0 =
            (t ^ n : ℝ) • (G_ext s S c v θ t⁻¹ -
              ((t⁻¹) ^ n * (n.factorial : ℝ)⁻¹) • iteratedDeriv n (fun τ => G_ext s S c v θ τ) 0) := by
          rw [smul_sub, smul_smul]
          congr 2
          rw [inv_pow]; field_simp [(pow_pos ht_pos n).ne']
        rw [hsm, norm_smul, Real.norm_of_nonneg (pow_nonneg ht_pos.le n)]
        calc t ^ n * ‖G_ext s S c v θ t⁻¹ -
              ((t⁻¹) ^ n * (n.factorial : ℝ)⁻¹) • iteratedDeriv n (fun τ => G_ext s S c v θ τ) 0‖
            ≤ t ^ n * (C_t * (t⁻¹) ^ (n + 1) / (n.factorial : ℝ)) := by gcongr
          _ = C_t / (n.factorial : ℝ) * t⁻¹ := by
              rw [pow_succ, inv_pow]; field_simp [(pow_pos ht_pos n).ne']
      have hEq := tendsto_nhds_unique htend_val htend_0
      have hfact_ne : ((n.factorial : ℝ)⁻¹) ≠ 0 := inv_ne_zero (by exact_mod_cast (Nat.factorial_pos n).ne')
      exact (smul_eq_zero.mp hEq).resolve_left hfact_ne

/-- If `euclField s S c v + polyEval π` vanishes on an `M`-covering set `Y` of `{‖z‖ > 2b + 2 + M}`,
then `c = 0`, `v = 0` on `S`, and `π = 0`. -/
theorem limit_field_rigidity {s b M : ℝ} (hs : -2 < s) (hb : 0 < b) (hM : 0 < M)
    {m : ℕ} {S : Finset ℂ} (hS : ∀ u ∈ S, ‖u‖ ≤ b) (c : ℂ → ℝ) (v : ℂ → ℂ) (π : Poly2D m)
    {Y : Set ℂ}
    (hcov : ∀ z : ℂ, 2 * b + 2 + M < ‖z‖ → ∃ y ∈ Y, ‖y - z‖ ≤ M)
    (hvan : ∀ y ∈ Y, 2 * b + 2 < ‖y‖ → euclField s S c v y + polyEval π y = 0) :
    (∀ u ∈ S, c u = 0 ∧ v u = 0) ∧ π = 0 := by
  let E := euclField s S c v
  have hpoly_deg0 := phase1_kill_poly_deg_pos hs hb hM hS c v π hcov hvan
  set p0 : {p : ℕ × ℕ // p ∈ monoFinset m} := ⟨(0, 0), mem_monoFinset_iff.mpr (Nat.zero_le m)⟩
  set c₀ : ℂ := π p0
  have hpoly_const : ∀ z : ℂ, polyEval π z = c₀ := by
    intro z
    unfold polyEval
    rw [Finset.sum_eq_single p0]
    · simp [p0, c₀]
    · intro p _ hne
      have hpos : 1 ≤ p.val.1 + p.val.2 := by
        by_contra h0; apply hne; ext : 1; exact Prod.ext (by dsimp [p0]; omega) (by dsimp [p0]; omega)
      rw [hpoly_deg0 p hpos]; simp
    · intro h; exact absurd (Finset.mem_univ p0) h
  have hc0_zero : c₀ = 0 :=
    phase2_kill_const hs hb hM hS c v c₀ hcov fun y hy hyb => by
      simpa [hpoly_const y] using hvan y hy hyb
  have hpi_zero : π = 0 := by
    ext p
    by_cases hp0 : p = p0
    · rw [hp0]; exact hc0_zero
    · have hpos : 1 ≤ p.val.1 + p.val.2 := by
        by_contra h0; apply hp0; ext : 1; exact Prod.ext (by dsimp [p0]; omega) (by dsimp [p0]; omega)
      exact hpoly_deg0 p hpos
  have hE_van : ∀ y ∈ Y, 2 * b + 2 < ‖y‖ → E y = 0 := fun y hy hyb => by
    simpa [hpoly_const y, hc0_zero] using hvan y hy hyb
  have hall_jets := phase3_kill_all_jets hs hb hM hS c v hcov hE_van
  -- Phase 4: Real-analyticity at `0` implies `G_ext s S c v θ τ = 0` near `τ = 0`, so `E(z) = 0` on a ball in `Sᶜ`,
  -- hence `E ≡ 0` on ALL of `Sᶜ` by analytic continuation!
  have hE_ev_zero : ∀ᶠ z in 𝓝 (((4 * b + 4 : ℝ) : ℂ)), E z = 0 := by
    -- Actually even simpler: on the open set `{‖z‖ > 4*b + 2}`, `E` is real-analytic and vanishes along the ray `t • 1` for large `t`!
    -- Wait: we know `∀ θ (‖θ‖ = 1), ∀ᶠ τ in 𝓝 0, G_ext s S c v θ τ = 0`!
    -- Even better: for `θ = 1`, `G_ext s S c v 1 τ = 0` for `|τ| < δ_0`, so `E` vanishes on `(R_1, ∞)`?
    -- NO, for `E` on `ℂ` (2D!), vanishing on a 1D ray isn't enough for `eventuallyEq_zero`; we want an open set in `ℂ`!
    -- And we HAVE `∀ θ (‖θ‖ = 1)`!! Better: prove `G_ext` is `AnalyticAt ℝ` in `(p, τ)` at `(1, 0)` with ALL partials zero, OR
    -- even simpler: `∀ z` near `(4 * b + 4)`, `E(z) = 0`? Wait: `∀ θ, ∃ δ(θ) > 0, ∀ |τ| < δ(θ), G_ext θ τ = 0` —
    -- does `δ(θ)` depend on `θ`? NO!! The power series of `1 + q(τ)` converges on `|q(τ)| < 1`, which holds uniformly
    -- for ALL `‖θ‖ = 1` and `|τ| < 1 / (8 * b)`!!
    -- EVEN SIMPLER!! Use `AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero` on `τ ↦ G_ext s S c v θ τ`
    -- on `(-1 / (4 * b), 1 / (4 * b))` (which is CONNECTED and independent of `θ`!!):
    -- 1. `G_ext θ` is `AnalyticOnNhd ℝ` on `(-1 / (4 * b), 1 / (4 * b))` (same proof as at `0`!),
    -- 2. `G_ext θ =ᶠ[𝓝 0] 0` (since all `iteratedDeriv n (G_ext θ) 0 = 0`!),
    -- 3. Therefore `G_ext θ τ = 0` for ALL `|τ| < 1 / (4 * b)` AND ALL `‖θ‖ = 1`!!
    -- 4. Therefore `E(z) = 0` for ALL `‖z‖ > 4 * b`!!
    have hE_far : ∀ z : ℂ, 4 * b < ‖z‖ → E z = 0 := by
      intro z hz
      have hz_pos : 0 < ‖z‖ := by linarith
      set θ : ℂ := (‖z‖⁻¹ : ℝ) • z
      have hθ : ‖θ‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hz_pos.le), inv_mul_cancel₀ hz_pos.ne']
      have hG_anOn : AnalyticOnNhd ℝ (fun τ : ℝ => G_ext s S c v θ τ) (Set.Ioo (-(1 / (4 * b))) (1 / (4 * b))) := by
        intro τ₀ hτ₀
        have hpos_d : ∀ u ∈ S, 0 < ‖θ - τ₀ • u‖ ^ 2 := by
          intro u hu
          have h1 : 1 / 2 < ‖θ - τ₀ • u‖ := by
            have htri := norm_sub_norm_le θ (τ₀ • u)
            have htu : ‖τ₀ • u‖ < 1 / 4 := by
              rw [norm_smul, Real.norm_eq_abs]
              have habs : |τ₀| < 1 / (4 * b) := abs_lt.mpr hτ₀
              have h3 : |τ₀| * b < 1 / 4 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * b)).mp habs |> fun h => by linarith
              have h4 : |τ₀| * ‖u‖ ≤ |τ₀| * b := mul_le_mul_of_nonneg_left (hS u hu) (abs_nonneg _)
              linarith
            linarith
          nlinarith
        have hrpow_an : ∀ u ∈ S, ∀ a : ℝ, AnalyticAt ℝ (fun τ : ℝ => (‖θ - τ • u‖ ^ 2) ^ a) τ₀ := by
          intro u hu a
          set d0 := ‖θ - τ₀ • u‖ ^ 2
          have hd0 : 0 < d0 := hpos_d u hu
          let q : ℝ → ℝ := fun τ =>
            (-2 * ((θ.re - τ₀ * u.re) * u.re + (θ.im - τ₀ * u.im) * u.im) * (τ - τ₀) +
              ‖u‖ ^ 2 * (τ - τ₀) ^ 2) / d0
          have hq0 : q τ₀ = 0 := by simp [q]
          have hq_an : AnalyticAt ℝ q τ₀ :=
            ((analyticAt_const.mul (analyticAt_id.sub analyticAt_const)).add
              (analyticAt_const.mul ((analyticAt_id.sub analyticAt_const).pow 2))).div analyticAt_const hd0.ne'
          have hbase : AnalyticAt ℝ (fun x : ℝ => (1 + x) ^ a) (q τ₀) := by
            rw [hq0]; exact (Real.one_add_rpow_hasFPowerSeriesAt_zero (a := a)).analyticAt
          refine ((analyticAt_const (v := d0 ^ a)).mul (hbase.comp hq_an)).congr ?_
          filter_upwards [Filter.Eventually.of_forall fun _ : ℝ => trivial] with τ _
          change d0 ^ a * (1 + q τ) ^ a = (‖θ - τ • u‖ ^ 2) ^ a
          have hnorm_eq : ‖θ - τ • u‖ ^ 2 = d0 * (1 + q τ) := by
            have h1 : ‖θ - (τ : ℂ) * u‖ ^ 2 = (θ.re - τ * u.re) ^ 2 + (θ.im - τ * u.im) ^ 2 := by
              rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
            have h2 : d0 = (θ.re - τ₀ * u.re) ^ 2 + (θ.im - τ₀ * u.im) ^ 2 := by
              dsimp [d0]; rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
            have h3 : ‖u‖ ^ 2 = u.re ^ 2 + u.im ^ 2 := by
              rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
            dsimp [q]; field_simp [hd0.ne']; rw [h1, h2, h3]; ring
          rw [hnorm_eq, Real.mul_rpow hd0.le (by
            have hnn : 0 ≤ ‖θ - τ • u‖ ^ 2 := sq_nonneg _
            rw [hnorm_eq] at hnn; exact nonneg_of_mul_nonneg_right hnn hd0)]
        have hsub_an : ∀ u : ℂ, AnalyticAt ℝ (fun τ : ℝ => θ - τ • u) τ₀ := fun u =>
          analyticAt_const.sub (analyticAt_id.smul analyticAt_const)
        have hinn_an : ∀ u : ℂ, AnalyticAt ℝ (fun τ : ℝ => inner ℝ (θ - τ • u) (v u)) τ₀ := fun u => by
          have heq : (fun τ : ℝ => inner ℝ (θ - τ • u) (v u)) =
              fun τ => (θ.re - τ * u.re) * (v u).re + (θ.im - τ * u.im) * (v u).im := by
            ext τ; simp [Complex.inner, mul_comm]; ring
          rw [heq]
          exact ((analyticAt_const.sub (analyticAt_id.mul analyticAt_const)).mul analyticAt_const).add
            ((analyticAt_const.sub (analyticAt_id.mul analyticAt_const)).mul analyticAt_const)
        unfold G_ext
        refine (Finset.analyticAt_fun_sum S fun u hu => ?_).add (Finset.analyticAt_fun_sum S fun u hu => ?_)
        · have h1 : AnalyticAt ℝ (fun τ : ℝ => (sCoeff s * (‖θ - τ • u‖ ^ 2) ^ (-(s + 2) / 2)) • (θ - τ • u)) τ₀ :=
            (analyticAt_const.mul (hrpow_an u hu (-(s + 2) / 2))).smul (hsub_an u)
          exact analyticAt_const.mul h1
        · have h1 : AnalyticAt ℝ (fun τ : ℝ => (τ * (‖θ - τ • u‖ ^ 2) ^ (-(s + 2) / 2)) • v u) τ₀ :=
            (analyticAt_id.mul (hrpow_an u hu (-(s + 2) / 2))).smul analyticAt_const
          have h2 : AnalyticAt ℝ (fun τ : ℝ =>
              ((s + 2) * τ * (‖θ - τ • u‖ ^ 2) ^ (-(s + 4) / 2) * inner ℝ (θ - τ • u) (v u)) • (θ - τ • u)) τ₀ :=
            (((analyticAt_const.mul analyticAt_id).mul (hrpow_an u hu (-(s + 4) / 2))).mul (hinn_an u)).smul (hsub_an u)
          have hc_an : AnalyticAt ℝ (fun _ : ℝ => (-sCoeff s : ℝ)) τ₀ := analyticAt_const
          exact hc_an.smul (h1.sub h2)
      have hG_ev0 : (fun τ : ℝ => G_ext s S c v θ τ) =ᶠ[𝓝 0] 0 := by
        have han0 := G_ext_analyticAt_zero (s := s) hb hS c v hθ
        have hord : analyticOrderAt (fun τ : ℝ => G_ext s S c v θ τ) 0 = ⊤ := by
          by_contra hne
          obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne
          have hle : ((n + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt (fun τ : ℝ => G_ext s S c v θ τ) 0 :=
            (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero han0).mpr fun j _ => hall_jets j θ hθ
          rw [← hn] at hle
          exact absurd (Nat.cast_le.mp hle) (by omega)
        exact (analyticOrderAt_eq_top.mp hord)
      have hG_zero : G_ext s S c v θ (‖z‖⁻¹) = 0 := by
        have hmem : ‖z‖⁻¹ ∈ Set.Ioo (-(1 / (4 * b))) (1 / (4 * b)) := by
          refine ⟨by linarith [inv_pos.mpr hz_pos, show (0 : ℝ) < 1 / (4 * b) by positivity], ?_⟩
          rw [one_div]; exact inv_strictAnti₀ (by positivity) hz
        exact hG_anOn.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Ioo
          ⟨by linarith [show (0 : ℝ) < 1 / (4 * b) by positivity], by positivity⟩ hG_ev0 hmem
      have hnotin : ∀ u ∈ S, z ≠ u := fun u hu h => by subst h; linarith [hS z hu]
      change euclField s S c v z = 0
      rw [euclField_eq_G_ext hz_pos hnotin, hG_zero, smul_zero]
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds (show 4 * b < ‖((4 * b + 4 : ℝ) : ℂ)‖ by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith))] with z hz
    exact hE_far z hz
  have hE_all_zero : ∀ z : ℂ, z ∉ S → E z = 0 := by
    intro z hz
    have hpt : ((4 * b + 4 : ℝ) : ℂ) ∈ (S : Set ℂ)ᶜ := fun h => by
      have := hS _ h
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at this
      linarith
    exact (euclField_analyticOnNhd s S c v).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (isPreconnected_compl_finset S) hpt hE_ev_zero hz
  -- Phase 5: Local singularity kills `c u` and `v u` for every `u ∈ S`!
  exact ⟨coeff_dipole_eq_zero_of_euclField_zero hs hE_all_zero, hpi_zero⟩

end GeoAnnular
end
