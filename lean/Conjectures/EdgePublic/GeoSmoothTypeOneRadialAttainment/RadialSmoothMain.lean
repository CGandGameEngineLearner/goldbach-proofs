import Conjectures.EdgePublic.GeoSmoothTypeOneRadialAttainment.RadialSmoothApprox

/-!
  Proof of `radInf_le_of_C1_radial` (V01/paper.md section JT3):
  Given `0 < ell`, `0 < k : ℕ`, `0 < r₀ < r₁`, and a `C^1` radial profile `(f, a)` on `[r₀, r₁]`
  with derivatives `(vc, uc)` and endpoints `(0, 0) → (1, k)`:
    `radInf ell (k : ℤ) ≤ Real.pi * (radEnergy ell (k : ℝ) r₀ r₁ vc uc + ell * r₀ ^ 2 / 8)`.
-/

noncomputable section
namespace GeoSmoothTypeOne

open MeasureTheory Set Filter Topology Real Complex
open scoped BigOperators Classical ENNReal

/-! ### 1. Piecewise Lipschitz cutoff `chiCut M` -/

private def chiCut (M s : ℝ) : ℝ := max 0 (min 1 (2 - s / M))

private lemma chiCut_bounds (M s : ℝ) : 0 ≤ chiCut M s ∧ chiCut M s ≤ 1 := by
  unfold chiCut; exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private lemma chiCut_of_le {M s : ℝ} (hM : 0 < M) (hs : s ≤ M) : chiCut M s = 1 := by
  unfold chiCut
  have h1 : 1 ≤ 2 - s / M := by linarith [(div_le_one hM).mpr hs]
  rw [min_eq_left h1, max_eq_right zero_le_one]

private lemma chiCut_of_ge {M s : ℝ} (hM : 0 < M) (hs : 2 * M ≤ s) : chiCut M s = 0 := by
  unfold chiCut
  have h1 : 2 - s / M ≤ 0 := by linarith [(le_div_iff₀ hM).mpr hs]
  rw [min_eq_right (h1.trans zero_le_one), max_eq_left h1]

private lemma chiCut_lip {M : ℝ} (hM : 0 < M) (x y : ℝ) :
    |chiCut M x - chiCut M y| ≤ (1 / M) * |x - y| := by
  unfold chiCut
  have hmin : ∀ a b : ℝ, |min 1 a - min 1 b| ≤ |a - b| := fun a b => by
    rcases le_total 1 a with ha | ha <;> rcases le_total 1 b with hb | hb
    · rw [min_eq_left ha, min_eq_left hb, sub_self, abs_zero]; exact abs_nonneg _
    · rw [min_eq_left ha, min_eq_right hb]; exact abs_le.mpr ⟨by linarith [abs_nonneg (a - b), hb], by linarith [le_abs_self (a - b), ha]⟩
    · rw [min_eq_right ha, min_eq_left hb]; exact abs_le.mpr ⟨by linarith [neg_le_abs (a - b), hb], by linarith [abs_nonneg (a - b), ha]⟩
    · rw [min_eq_right ha, min_eq_right hb]
  have hmax : ∀ a b : ℝ, |max 0 a - max 0 b| ≤ |a - b| := fun a b => by
    rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
    · rw [max_eq_right ha, max_eq_right hb]
    · rw [max_eq_right ha, max_eq_left hb]; exact abs_le.mpr ⟨by linarith [abs_nonneg (a - b), ha], by linarith [le_abs_self (a - b), hb]⟩
    · rw [max_eq_left ha, max_eq_right hb]; exact abs_le.mpr ⟨by linarith [neg_le_abs (a - b), ha], by linarith [abs_nonneg (a - b), hb]⟩
    · rw [max_eq_left ha, max_eq_left hb, sub_self, abs_zero]; exact abs_nonneg _
  calc |max 0 (min 1 (2 - x / M)) - max 0 (min 1 (2 - y / M))|
      ≤ |min 1 (2 - x / M) - min 1 (2 - y / M)| := hmax _ _
    _ ≤ |(2 - x / M) - (2 - y / M)| := hmin _ _
    _ = (1 / M) * |x - y| := by
        rw [show (2 - x / M) - (2 - y / M) = -((x - y) / M) by ring, abs_neg, abs_div, abs_of_pos hM]; ring

private lemma chiCut_hasDerivAt_lt {M s : ℝ} (hM : 0 < M) (hs : s < M) :
    HasDerivAt (chiCut M) 0 s :=
  (hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq
    (by filter_upwards [gt_mem_nhds hs] with t ht; exact chiCut_of_le hM ht.le)

private lemma chiCut_hasDerivAt_gt {M s : ℝ} (hM : 0 < M) (hs : 2 * M < s) :
    HasDerivAt (chiCut M) 0 s :=
  (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
    (by filter_upwards [lt_mem_nhds hs] with t ht; exact chiCut_of_ge hM ht.le)

private lemma chiCut_hasDerivAt_oo {M s : ℝ} (hM : 0 < M) (hs : s ∈ Ioo M (2 * M)) :
    HasDerivAt (chiCut M) (-(1 / M)) s := by
  have hd : HasDerivAt (fun t : ℝ => 2 - t / M) (-(1 / M)) s := by
    simpa [one_div] using ((hasDerivAt_id s).div_const M).const_sub 2
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
  unfold chiCut
  have h1 : 2 - t / M ≤ 1 := by linarith [(one_le_div hM).mpr ht.1.le]
  have h0 : 0 ≤ 2 - t / M := by linarith [(div_le_iff₀ hM).mpr ht.2.le]
  rw [min_eq_right h1, max_eq_right h0]

private lemma chiCut_continuous {M : ℝ} (hM : 0 < M) : Continuous (chiCut M) :=
  (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (1 / M)) fun a b => by
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal (1 / M) (by positivity)]
    exact chiCut_lip hM a b).continuous

/-! ### 2. Piecewise Lipschitz helper -/

private lemma lip_abs_of_three_pieces {φ : ℝ → ℝ} {s₀ s₁ L : ℝ} (h0 : 0 ≤ s₀) (h01 : s₀ ≤ s₁)
    (hL : 0 ≤ L)
    (hp1 : ∀ x ∈ Icc 0 s₀, ∀ y ∈ Icc 0 s₀, |φ x - φ y| ≤ L * |x - y|)
    (hp2 : ∀ x ∈ Icc s₀ s₁, ∀ y ∈ Icc s₀ s₁, |φ x - φ y| ≤ L * |x - y|)
    (hp3 : ∀ x ∈ Ici s₁, ∀ y ∈ Ici s₁, |φ x - φ y| ≤ L * |x - y|) :
    ∀ x y : ℝ, |φ (|x|) - φ (|y|)| ≤ L * |x - y| := by
  have hnn : ∀ x y : ℝ, 0 ≤ x → x ≤ y → |φ x - φ y| ≤ L * (y - x) := by
    intro x y hx hxy
    by_cases hx0 : x ≤ s₀
    · by_cases hy0 : y ≤ s₀
      · have := hp1 x ⟨hx, hx0⟩ y ⟨hx.trans hxy, hy0⟩
        rwa [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)] at this
      · by_cases hy1 : y ≤ s₁
        · have h1 := hp1 x ⟨hx, hx0⟩ s₀ ⟨h0, le_rfl⟩
          have h2 := hp2 s₀ ⟨le_rfl, h01⟩ y ⟨le_of_not_ge hy0, hy1⟩
          rw [abs_sub_comm x s₀, abs_of_nonneg (sub_nonneg.mpr hx0)] at h1
          rw [abs_sub_comm s₀ y, abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hy0))] at h2
          linarith [abs_sub_le (φ x) (φ s₀) (φ y)]
        · have h1 := hp1 x ⟨hx, hx0⟩ s₀ ⟨h0, le_rfl⟩
          have h2 := hp2 s₀ ⟨le_rfl, h01⟩ s₁ ⟨h01, le_rfl⟩
          have h3 := hp3 s₁ (show s₁ ≤ s₁ from le_rfl) y (le_of_not_ge hy1)
          rw [abs_sub_comm x s₀, abs_of_nonneg (sub_nonneg.mpr hx0)] at h1
          rw [abs_sub_comm s₀ s₁, abs_of_nonneg (sub_nonneg.mpr h01)] at h2
          rw [abs_sub_comm s₁ y, abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hy1))] at h3
          linarith [abs_sub_le (φ x) (φ s₀) (φ y), abs_sub_le (φ s₀) (φ s₁) (φ y)]
    · by_cases hx1 : x ≤ s₁
      · by_cases hy1 : y ≤ s₁
        · have := hp2 x ⟨le_of_not_ge hx0, hx1⟩ y ⟨le_of_not_ge (by linarith), hy1⟩
          rwa [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)] at this
        · have h2 := hp2 x ⟨le_of_not_ge hx0, hx1⟩ s₁ ⟨h01, le_rfl⟩
          have h3 := hp3 s₁ (show s₁ ≤ s₁ from le_rfl) y (le_of_not_ge hy1)
          rw [abs_sub_comm x s₁, abs_of_nonneg (sub_nonneg.mpr hx1)] at h2
          rw [abs_sub_comm s₁ y, abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hy1))] at h3
          linarith [abs_sub_le (φ x) (φ s₁) (φ y)]
      · have := hp3 x (le_of_not_ge hx1) y (le_trans (le_of_not_ge hx1) hxy)
        rwa [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)] at this
  intro x y
  have h1 : |φ (|x|) - φ (|y|)| ≤ L * |(|x|) - (|y|)| := by
    rcases le_total |x| |y| with h | h
    · rw [abs_sub_comm (|x|) (|y|), abs_of_nonneg (sub_nonneg.mpr h)]; exact hnn |x| |y| (abs_nonneg _) h
    · rw [abs_sub_comm (φ (|x|)), abs_of_nonneg (sub_nonneg.mpr h)]; exact hnn |y| |x| (abs_nonneg _) h
  exact h1.trans (mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub x y) hL)

/-! ### 3. Derivative of `radFieldOf` profiles at any point where `Q, P` are differentiable -/

private lemma radFieldOf_f_a_hasDerivAt {k : ℕ} (hk : 0 < k) {Q P : ℝ → ℝ} {r dQ dP : ℝ}
    (hr : 0 < r) (hQ : HasDerivAt Q dQ (r ^ 2)) (hP : HasDerivAt P dP (r ^ 2)) :
    let f : ℝ → ℝ := fun t => t ^ k * (1 + t ^ 2) ^ (-(k : ℝ) / 2) * (1 + Q (t ^ 2))
    let a : ℝ → ℝ := fun t => t ^ 2 * ((k : ℝ) + P (t ^ 2)) / (1 + t ^ 2)
    HasDerivAt f ((k : ℝ) * r ^ (k - 1) * (1 + r ^ 2) ^ (-(k : ℝ) / 2 - 1) * (1 + Q (r ^ 2)) +
      2 * r * (r ^ k * (1 + r ^ 2) ^ (-(k : ℝ) / 2)) * dQ) r ∧
    HasDerivAt a (2 * r * ((k : ℝ) + P (r ^ 2)) / (1 + r ^ 2) ^ 2 +
      2 * r ^ 3 * dP / (1 + r ^ 2)) r := by
  intro f a
  have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * r) r := by simpa [pow_one] using hasDerivAt_pow 2 r
  constructor
  · have h1 : HasDerivAt (fun t : ℝ => t ^ k) ((k : ℝ) * r ^ (k - 1)) r := by simpa using hasDerivAt_pow k r
    have h2 : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * r) r := hsq.const_add 1
    have h3 : HasDerivAt (fun t : ℝ => (1 + t ^ 2) ^ (-(k : ℝ) / 2))
        ((-(k : ℝ) / 2) * (1 + r ^ 2) ^ (-(k : ℝ) / 2 - 1) * (2 * r)) r :=
      (h2.rpow_const (Or.inl (by positivity : (1 + r ^ 2 : ℝ) ≠ 0))).congr_deriv (by ring)
    have hfs : HasDerivAt (fun t : ℝ => t ^ k * (1 + t ^ 2) ^ (-(k : ℝ) / 2))
        ((k : ℝ) * r ^ (k - 1) * (1 + r ^ 2) ^ (-(k : ℝ) / 2 - 1)) r := by
      refine (h1.mul h3).congr_deriv ?_
      have hrk : r ^ k = r ^ (k - 1) * r := by rw [← pow_succ, Nat.sub_add_cancel hk]
      have hpw : (1 + r ^ 2) ^ (-(k : ℝ) / 2) = (1 + r ^ 2) ^ (-(k : ℝ) / 2 - 1) * (1 + r ^ 2) := by
        rw [← Real.rpow_add_one (by positivity : (1 + r ^ 2 : ℝ) ≠ 0)]; congr 1; ring
      rw [hrk, hpw]; ring
    exact (hfs.mul ((hQ.comp r hsq).const_add 1)).congr_deriv (by dsimp only [Function.comp_def]; ring)
  · have hnum := hsq.mul ((hP.comp r hsq).const_add (k : ℝ))
    have hden := hsq.const_add 1
    exact (hnum.div hden (by positivity : (1 + r ^ 2 : ℝ) ≠ 0)).congr_deriv
      (by dsimp only [Function.comp_def, Pi.mul_apply]; field_simp [show (1 + r ^ 2 : ℝ) ≠ 0 by positivity]; ring)

private lemma rpow_one_add_sq_contDiff (p : ℝ) :
    ContDiff ℝ 1 (fun t : ℝ => (1 + t ^ 2) ^ p) := by
  have hd : ∀ t : ℝ, HasDerivAt (fun x : ℝ => (1 + x ^ 2) ^ p)
      (p * (1 + t ^ 2) ^ (p - 1) * (2 * t)) t := fun t => by
    have h1 : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * t) t := by
      simpa [pow_one] using (hasDerivAt_pow 2 t).const_add 1
    exact (h1.rpow_const (Or.inl (by positivity : (1 + t ^ 2 : ℝ) ≠ 0))).congr_deriv (by ring)
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t => (hd t).differentiableAt, ?_⟩
  have hdeq : deriv (fun x : ℝ => (1 + x ^ 2) ^ p) =
      fun t : ℝ => p * (1 + t ^ 2) ^ (p - 1) * (2 * t) := funext fun t => (hd t).deriv
  rw [hdeq]
  exact (continuous_const.mul
    ((continuous_const.add (continuous_id.pow 2)).rpow_const fun t =>
      Or.inl (by positivity : (1 + t ^ 2 : ℝ) ≠ 0))).mul (continuous_const.mul continuous_id)

private lemma integrableOn_r_div_one_add_sq_sq_m {C : ℝ} (hC : 0 ≤ C) :
    IntegrableOn (fun r : ℝ => r * (C / (1 + r ^ 2) ^ 2)) (Ioi 0) := by
  have hd : ∀ r : ℝ, HasDerivAt (fun t : ℝ => -(C / 2) * (1 + t ^ 2)⁻¹)
      (r * (C / (1 + r ^ 2) ^ 2)) r := fun r => by
    have h1 : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * r) r := by
      simpa [pow_one] using (hasDerivAt_pow 2 r).const_add 1
    exact ((h1.inv (by positivity)).const_mul (-(C / 2))).congr_deriv
      (by field_simp [show (1 + r ^ 2 : ℝ) ≠ 0 by positivity])
  have ht : Tendsto (fun t : ℝ => -(C / 2) * (1 + t ^ 2)⁻¹) atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := -(C / 2))).mul
      (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ 1 (tendsto_pow_atTop (by norm_num : 2 ≠ 0))))
  have hcont : Continuous (fun t : ℝ => -(C / 2) * (1 + t ^ 2)⁻¹) :=
    continuous_const.mul ((continuous_const.add (continuous_id.pow 2)).inv₀ fun t =>
      show 1 + t ^ 2 ≠ 0 by linarith [sq_nonneg t])
  exact integrableOn_Ioi_deriv_of_nonneg hcont.continuousWithinAt
    (fun r _ => hd r) (fun r hr => mul_nonneg (show 0 < r from hr).le (by positivity)) ht

private lemma radInf_le_lim_of_compact_lip {ell : ℝ} (hell : 0 < ell) {k : ℕ} (hk : 0 < k)
    {qM pM : ℝ → ℝ} (hqM_c : Continuous qM) (hpM_c : Continuous pM)
    {R B L : ℝ} (hR : 1 ≤ R) (hB_nn : 0 ≤ B) (hL_nn : 0 ≤ L)
    (hqM_supp : ∀ t : ℝ, R < |t| → qM t = 0) (hpM_supp : ∀ t : ℝ, R < |t| → pM t = 0)
    (hqM_bd : ∀ t : ℝ, |qM t| ≤ B) (hpM_bd : ∀ t : ℝ, |pM t| ≤ B)
    (hqM_lip : ∀ x y : ℝ, |qM x - qM y| ≤ L * |x - y|)
    (hpM_lip : ∀ x y : ℝ, |pM x - pM y| ≤ L * |x - y|)
    (hdiff_ae : ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))),
      ∃ dq dp : ℝ, HasDerivAt qM dq (r ^ 2) ∧ HasDerivAt pM dp (r ^ 2)) :
    let fM : ℝ → ℝ := fun r => r ^ k * (1 + r ^ 2) ^ (-(k : ℝ) / 2) * (1 + qM (r ^ 2))
    let aM : ℝ → ℝ := fun r => r ^ 2 * ((k : ℝ) + pM (r ^ 2)) / (1 + r ^ 2)
    let gLim : ℝ → ℝ := fun r => radDens ell (k : ℝ) r (fM r) (deriv fM r) (aM r) (deriv aM r)
    radInf ell (k : ℤ) ≤ Real.pi * ∫ r in Ioi (0 : ℝ), gLim r ∧ IntegrableOn gLim (Ioi 0) := by
  intro fM aM gLim
  have hR_pos : 0 < R := by linarith
  obtain ⟨Cdom, hCdom_nn, hdom_bd⟩ := radFieldOf_dens_uniform_bound hell hk hqM_c hpM_c
    hR hB_nn hL_nn hqM_supp hpM_supp hqM_bd hpM_bd hqM_lip hpM_lip
  have hE_le : ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
      radInf ell (k : ℤ) ≤ Real.pi * ∫ r in Ioi (0 : ℝ),
        radDens ell (k : ℝ) r
          (r ^ k * (1 + r ^ 2) ^ (-(k : ℝ) / 2) * (1 + gConv ε qM (r ^ 2)))
          (deriv (fun t => t ^ k * (1 + t ^ 2) ^ (-(k : ℝ) / 2) * (1 + gConv ε qM (t ^ 2))) r)
          (r ^ 2 * ((k : ℝ) + gConv ε pM (r ^ 2)) / (1 + r ^ 2))
          (deriv (fun t => t ^ 2 * ((k : ℝ) + gConv ε pM (t ^ 2)) / (1 + t ^ 2)) r) := by
    intro ε hε0 hε1
    let U := radFieldOf k (gConv ε qM) (gConv ε pM)
    have hQ_cd := gConv_contDiff_top hqM_c hR_pos.le hε0 hqM_supp
    have hP_cd := gConv_contDiff_top hpM_c hR_pos.le hε0 hpM_supp
    obtain ⟨hden, hdeg_i, hdeg_eq⟩ := radFieldOf_integrable_and_deg hell hk hqM_c hpM_c
      hR hB_nn hL_nn hε0 hε1 hqM_supp hpM_supp hqM_bd hpM_bd hqM_lip hpM_lip
    have hmem : en ell U ∈ radSet ell (k : ℤ) :=
      ⟨U, radFieldOf_ok k hQ_cd hP_cd, radFieldOf_radial k hQ_cd hP_cd, hden, hdeg_i, hdeg_eq, rfl⟩
    have hle_inf : radInf ell (k : ℤ) ≤ en ell U :=
      csInf_le ((allSet_bddBelow hell.le (k : ℤ)).mono (radSet_subset_allSet ell (k : ℤ))) hmem
    have hen_eq : en ell U = Real.pi * ∫ r in Ioi (0 : ℝ),
        radDens ell (k : ℝ) r
          (r ^ k * (1 + r ^ 2) ^ (-(k : ℝ) / 2) * (1 + gConv ε qM (r ^ 2)))
          (deriv (fun t => t ^ k * (1 + t ^ 2) ^ (-(k : ℝ) / 2) * (1 + gConv ε qM (t ^ 2))) r)
          (r ^ 2 * ((k : ℝ) + gConv ε pM (r ^ 2)) / (1 + r ^ 2))
          (deriv (fun t => t ^ 2 * ((k : ℝ) + gConv ε pM (t ^ 2)) / (1 + t ^ 2)) r) := by
      unfold en; rw [polar_integral_eq hden, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
      have hθ : ∀ θ : ℝ, r * dens ell U ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) =
          radDens ell (k : ℝ) r
            (r ^ k * (1 + r ^ 2) ^ (-(k : ℝ) / 2) * (1 + gConv ε qM (r ^ 2)))
            (deriv (fun t => t ^ k * (1 + t ^ 2) ^ (-(k : ℝ) / 2) * (1 + gConv ε qM (t ^ 2))) r)
            (r ^ 2 * ((k : ℝ) + gConv ε pM (r ^ 2)) / (1 + r ^ 2))
            (deriv (fun t => t ^ 2 * ((k : ℝ) + gConv ε pM (t ^ 2)) / (1 + t ^ 2)) r) / 2 :=
        radFieldOf_dens_eq hk hQ_cd hP_cd hr
      rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_congr fun θ _ => hθ θ,
        intervalIntegral.integral_const, smul_eq_mul, sub_zero]; ring
    linarith
  have hmeas_ε : ∀ ε : ℝ, 0 < ε → AEStronglyMeasurable (fun r =>
      radDens ell (k : ℝ) r
        (r ^ k * (1 + r ^ 2) ^ (-(k : ℝ) / 2) * (1 + gConv ε qM (r ^ 2)))
        (deriv (fun t => t ^ k * (1 + t ^ 2) ^ (-(k : ℝ) / 2) * (1 + gConv ε qM (t ^ 2))) r)
        (r ^ 2 * ((k : ℝ) + gConv ε pM (r ^ 2)) / (1 + r ^ 2))
        (deriv (fun t => t ^ 2 * ((k : ℝ) + gConv ε pM (t ^ 2)) / (1 + t ^ 2)) r)) (volume.restrict (Ioi 0)) := by
    intro ε hε0
    have hQ1 : ContDiff ℝ 1 (gConv ε qM) := (gConv_contDiff_top hqM_c hR_pos.le hε0 hqM_supp).of_le le_top
    have hP1 : ContDiff ℝ 1 (gConv ε pM) := (gConv_contDiff_top hpM_c hR_pos.le hε0 hpM_supp).of_le le_top
    have hpow_cd : ContDiff ℝ 1 (fun t : ℝ => (1 + t ^ 2) ^ (-(k : ℝ) / 2)) :=
      rpow_one_add_sq_contDiff (-(k : ℝ) / 2)
    have hsq_cd : ContDiff ℝ 1 (fun t : ℝ => t ^ 2) := contDiff_id.pow 2
    have hf_cd : ContDiff ℝ 1 (fun t : ℝ => t ^ k * (1 + t ^ 2) ^ (-(k : ℝ) / 2) * (1 + gConv ε qM (t ^ 2))) :=
      ((contDiff_id.pow k).mul hpow_cd).mul (contDiff_const.add (hQ1.comp hsq_cd))
    have ha_cd : ContDiff ℝ 1 (fun t : ℝ => t ^ 2 * ((k : ℝ) + gConv ε pM (t ^ 2)) / (1 + t ^ 2)) :=
      (hsq_cd.mul (contDiff_const.add (hP1.comp hsq_cd))).div
        (contDiff_const.add hsq_cd) (fun t => by positivity)
    have hfc_ε : Continuous _ := hf_cd.continuous
    have hdfc_ε : Continuous _ := hf_cd.continuous_deriv le_rfl
    have hac_ε : Continuous _ := ha_cd.continuous
    have hdac_ε : Continuous _ := ha_cd.continuous_deriv le_rfl
    have hc : ContinuousOn (fun r => radDens ell (k : ℝ) r
        (r ^ k * (1 + r ^ 2) ^ (-(k : ℝ) / 2) * (1 + gConv ε qM (r ^ 2)))
        (deriv (fun t => t ^ k * (1 + t ^ 2) ^ (-(k : ℝ) / 2) * (1 + gConv ε qM (t ^ 2))) r)
        (r ^ 2 * ((k : ℝ) + gConv ε pM (r ^ 2)) / (1 + r ^ 2))
        (deriv (fun t => t ^ 2 * ((k : ℝ) + gConv ε pM (t ^ 2)) / (1 + t ^ 2)) r)) (Ioi 0) := by
      intro r (hr : 0 < r)
      have hrc : ContinuousAt (fun x : ℝ => radDens ell (k : ℝ) x
          (x ^ k * (1 + x ^ 2) ^ (-(k : ℝ) / 2) * (1 + gConv ε qM (x ^ 2)))
          (deriv (fun t => t ^ k * (1 + t ^ 2) ^ (-(k : ℝ) / 2) * (1 + gConv ε qM (t ^ 2))) x)
          (x ^ 2 * ((k : ℝ) + gConv ε pM (x ^ 2)) / (1 + x ^ 2))
          (deriv (fun t => t ^ 2 * ((k : ℝ) + gConv ε pM (t ^ 2)) / (1 + t ^ 2)) x)) r := by
        unfold radDens wPot
        exact (((continuousAt_id.mul ((hdfc_ε.continuousAt.sub
          (((continuousAt_const.sub hac_ε.continuousAt).mul hfc_ε.continuousAt).div continuousAt_id hr.ne')).pow 2)).add
          (((continuousAt_const.mul (continuousAt_const.sub hac_ε.continuousAt)).mul hfc_ε.continuousAt).mul hdfc_ε.continuousAt)).add
          ((hdac_ε.continuousAt.pow 2).div continuousAt_id hr.ne')).add
          ((continuousAt_const.mul continuousAt_id).mul (((continuousAt_const.sub (hfc_ε.continuousAt.pow 2)).div_const 2).pow 2))
      exact hrc.continuousWithinAt
    exact hc.aestronglyMeasurable measurableSet_Ioi
  have hpt_rad : ∀ {r dq dp : ℝ}, 0 < r → HasDerivAt qM dq (r ^ 2) → HasDerivAt pM dp (r ^ 2) →
      Tendsto (fun ε : ℝ => radDens ell (k : ℝ) r
        (r ^ k * (1 + r ^ 2) ^ (-(k : ℝ) / 2) * (1 + gConv ε qM (r ^ 2)))
        (deriv (fun t => t ^ k * (1 + t ^ 2) ^ (-(k : ℝ) / 2) * (1 + gConv ε qM (t ^ 2))) r)
        (r ^ 2 * ((k : ℝ) + gConv ε pM (r ^ 2)) / (1 + r ^ 2))
        (deriv (fun t => t ^ 2 * ((k : ℝ) + gConv ε pM (t ^ 2)) / (1 + t ^ 2)) r))
        (nhdsWithin 0 (Ioi 0)) (nhds (gLim r)) := by
    intro r dq dp hr hdq hdp
    have hQ_t : Tendsto (fun ε : ℝ => gConv ε qM (r ^ 2)) (nhdsWithin 0 (Ioi 0)) (nhds (qM (r ^ 2))) :=
      tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero_norm'
        (by filter_upwards [self_mem_nhdsWithin] with ε (hε0 : 0 < ε)
            simpa [Real.norm_eq_abs] using gConv_uniform_tendsto hqM_c hε0 hL_nn hqM_supp hqM_lip (r ^ 2))
        (by simpa using ((Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds).const_mul L))
    have hP_t : Tendsto (fun ε : ℝ => gConv ε pM (r ^ 2)) (nhdsWithin 0 (Ioi 0)) (nhds (pM (r ^ 2))) :=
      tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero_norm'
        (by filter_upwards [self_mem_nhdsWithin] with ε (hε0 : 0 < ε)
            simpa [Real.norm_eq_abs] using gConv_uniform_tendsto hpM_c hε0 hL_nn hpM_supp hpM_lip (r ^ 2))
        (by simpa using ((Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds).const_mul L))
    have hQd_t := gConv_deriv_tendsto_of_hasDerivAt hqM_c hR_pos.le hL_nn hqM_supp hqM_lip hdq
    have hPd_t := gConv_deriv_tendsto_of_hasDerivAt hpM_c hR_pos.le hL_nn hpM_supp hpM_lip hdp
    have hfm_da := radFieldOf_f_a_hasDerivAt hk hr hdq hdp
    have hdf_ev : ∀ᶠ ε : ℝ in nhdsWithin 0 (Ioi 0),
        deriv (fun t => t ^ k * (1 + t ^ 2) ^ (-(k : ℝ) / 2) * (1 + gConv ε qM (t ^ 2))) r =
        (k : ℝ) * r ^ (k - 1) * (1 + r ^ 2) ^ (-(k : ℝ) / 2 - 1) * (1 + gConv ε qM (r ^ 2)) +
          2 * r * (r ^ k * (1 + r ^ 2) ^ (-(k : ℝ) / 2)) * deriv (gConv ε qM) (r ^ 2) := by
      filter_upwards [self_mem_nhdsWithin] with ε (hε0 : 0 < ε)
      have hQc := gConv_contDiff_top hqM_c hR_pos.le hε0 hqM_supp
      have hPc := gConv_contDiff_top hpM_c hR_pos.le hε0 hpM_supp
      exact (radFieldOf_f_a_hasDerivAt hk hr
        (hQc.differentiable (by simp) (r ^ 2)).hasDerivAt
        (hPc.differentiable (by simp) (r ^ 2)).hasDerivAt).1.deriv
    have hda_ev : ∀ᶠ ε : ℝ in nhdsWithin 0 (Ioi 0),
        deriv (fun t => t ^ 2 * ((k : ℝ) + gConv ε pM (t ^ 2)) / (1 + t ^ 2)) r =
        2 * r * ((k : ℝ) + gConv ε pM (r ^ 2)) / (1 + r ^ 2) ^ 2 +
          2 * r ^ 3 * deriv (gConv ε pM) (r ^ 2) / (1 + r ^ 2) := by
      filter_upwards [self_mem_nhdsWithin] with ε (hε0 : 0 < ε)
      have hQc := gConv_contDiff_top hqM_c hR_pos.le hε0 hqM_supp
      have hPc := gConv_contDiff_top hpM_c hR_pos.le hε0 hpM_supp
      exact (radFieldOf_f_a_hasDerivAt hk hr
        (hQc.differentiable (by simp) (r ^ 2)).hasDerivAt
        (hPc.differentiable (by simp) (r ^ 2)).hasDerivAt).2.deriv
    have hf_t := (hQ_t.const_add 1).const_mul (r ^ k * (1 + r ^ 2) ^ (-(k : ℝ) / 2))
    have ha_t := ((hP_t.const_add (k : ℝ)).const_mul (r ^ 2)).div_const (1 + r ^ 2)
    have hdf_t := (((hQ_t.const_add 1).const_mul ((k : ℝ) * r ^ (k - 1) * (1 + r ^ 2) ^ (-(k : ℝ) / 2 - 1))).add
      (hQd_t.const_mul (2 * r * (r ^ k * (1 + r ^ 2) ^ (-(k : ℝ) / 2))))).congr' (hdf_ev.mono fun _ h => h.symm)
    have hda_t := ((((hP_t.const_add (k : ℝ)).const_mul (2 * r)).div_const ((1 + r ^ 2) ^ 2)).add
      ((hPd_t.const_mul (2 * r ^ 3)).div_const (1 + r ^ 2))).congr' (hda_ev.mono fun _ h => h.symm)
    have hsub1 := ((hdf_t.sub (((tendsto_const_nhds (x := (k : ℝ))).sub ha_t).mul hf_t |>.div_const r)).pow 2).const_mul r
    have hsub2 := (((tendsto_const_nhds (x := (k : ℝ))).sub ha_t).const_mul 2 |>.mul hf_t).mul hdf_t
    have hsub3 := (hda_t.pow 2).div_const r
    have hsub4 := (((tendsto_const_nhds (x := (1 : ℝ))).sub (hf_t.pow 2)).div_const 2 |>.pow 2).const_mul (ell * r)
    dsimp only [gLim, radDens, wPot, fM, aM]; rw [hfm_da.1.deriv, hfm_da.2.deriv]
    exact ((hsub1.add hsub2).add hsub3).add hsub4
  have hdct : Tendsto (fun ε : ℝ => ∫ r in Ioi (0 : ℝ),
      radDens ell (k : ℝ) r
        (r ^ k * (1 + r ^ 2) ^ (-(k : ℝ) / 2) * (1 + gConv ε qM (r ^ 2)))
        (deriv (fun t => t ^ k * (1 + t ^ 2) ^ (-(k : ℝ) / 2) * (1 + gConv ε qM (t ^ 2))) r)
        (r ^ 2 * ((k : ℝ) + gConv ε pM (r ^ 2)) / (1 + r ^ 2))
        (deriv (fun t => t ^ 2 * ((k : ℝ) + gConv ε pM (t ^ 2)) / (1 + t ^ 2)) r))
      (nhdsWithin 0 (Ioi 0)) (nhds (∫ r in Ioi (0 : ℝ), gLim r)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun r => r * (Cdom / (1 + r ^ 2) ^ 2)) ?_ ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with ε (hε0 : 0 < ε)
      exact hmeas_ε ε hε0
    · filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) one_pos), self_mem_nhdsWithin] with ε hεb (hε0 : 0 < ε)
      have hε1 : ε ≤ 1 := by
        have habs : |ε| < 1 := by simpa [Real.dist_eq] using hεb
        linarith [le_abs_self ε]
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
      have hcomm : Cdom * (r / (1 + r ^ 2) ^ 2) = r * (Cdom / (1 + r ^ 2) ^ 2) := by ring
      rw [Real.norm_eq_abs]
      exact le_trans (hdom_bd hε0 hε1 r hr) (le_of_eq hcomm)
    · exact integrableOn_r_div_one_add_sq_sq_m hCdom_nn
    · filter_upwards [ae_restrict_mem measurableSet_Ioi, hdiff_ae] with r (hr : 0 < r) ⟨dq, dp, hdq, hdp⟩
      exact hpt_rad hr hdq hdp
  refine ⟨?_, ?_⟩
  · exact ge_of_tendsto (hdct.const_mul Real.pi)
      (by
        filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) one_pos), self_mem_nhdsWithin] with ε hεb hε0
        have habs : |ε| < 1 := by simpa [Real.dist_eq] using hεb
        exact hE_le hε0 (by linarith [le_abs_self ε]))
  · let εn : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
    have hε_t : Tendsto εn atTop (nhdsWithin 0 (Ioi 0)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        (Eventually.of_forall fun n => by show 0 < 1 / ((n : ℝ) + 1); positivity)
    have hmeas_g : AEStronglyMeasurable gLim (volume.restrict (Ioi 0)) :=
      aestronglyMeasurable_of_tendsto_ae atTop (fun n => hmeas_ε (εn n) (by show 0 < 1 / ((n : ℝ) + 1); positivity))
        (by filter_upwards [ae_restrict_mem measurableSet_Ioi, hdiff_ae] with r (hr : 0 < r) ⟨dq, dp, hdq, hdp⟩
            exact (hpt_rad hr hdq hdp).comp hε_t)
    refine (integrableOn_r_div_one_add_sq_sq_m hCdom_nn).mono' hmeas_g ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hdiff_ae] with r (hr : 0 < r) ⟨dq, dp, hdq, hdp⟩
    have hcomm : Cdom * (r / (1 + r ^ 2) ^ 2) = r * (Cdom / (1 + r ^ 2) ^ 2) := by ring
    exact le_of_tendsto ((hpt_rad hr hdq hdp).comp hε_t).norm (Eventually.of_forall fun n => by
      rw [Real.norm_eq_abs]
      exact le_trans (hdom_bd (by show 0 < 1 / ((n : ℝ) + 1); positivity)
        (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg n (α := ℝ)]) (by positivity)) r hr) (le_of_eq hcomm))

private lemma fs_bounds {k : ℕ} (hk : 0 < k) {r : ℝ} (hrp : 0 < r) :
    let s := r ^ 2
    let fs := r ^ k * (1 + s) ^ (-(k : ℝ) / 2)
    0 ≤ fs ∧ fs ≤ 1 ∧ fs ≤ r ∧ fs ^ 2 = (s / (1 + s)) ^ k ∧
    (k : ℝ) * r ^ (k - 1) * (1 + s) ^ (-(k : ℝ) / 2 - 1) ≤ (k : ℝ) / (1 + s) ∧
    1 - fs ^ 2 ≤ (k : ℝ) / (1 + s) := by
  intro s fs
  have h1s : 0 < 1 + s := by dsimp only [s]; positivity
  have hfs_nn : 0 ≤ fs := mul_nonneg (pow_nonneg hrp.le k) (Real.rpow_nonneg h1s.le _)
  have hfs_sq : fs ^ 2 = (s / (1 + s)) ^ k := by
    dsimp only [fs, s]
    rw [mul_pow, show ((1 + r ^ 2) ^ (-(k : ℝ) / 2)) ^ 2 = (1 + r ^ 2) ^ (-(k : ℝ)) by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; congr 1; push_cast; ring,
      Real.rpow_neg (by positivity), Real.rpow_natCast, div_pow, show (r ^ k) ^ 2 = (r ^ 2) ^ k by ring,
      div_eq_mul_inv]
  have hfs_le1 : fs ≤ 1 := by
    have hsq : fs ^ 2 ≤ 1 := by
      rw [hfs_sq]; exact pow_le_one₀ (by positivity) (div_le_one_of_le₀ (le_add_of_nonneg_left zero_le_one) h1s.le)
    nlinarith only [hsq, hfs_nn]
  have hfs_le_r : fs ≤ r := by
    have h1 : fs = (r / Real.sqrt (1 + s)) ^ k := by
      dsimp only [fs]
      rw [div_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast ((1 + s) ^ (1 / 2 : ℝ)) k,
        ← Real.rpow_mul h1s.le, show (1 / 2 : ℝ) * (k : ℝ) = (k : ℝ) / 2 by ring,
        show -(k : ℝ) / 2 = -((k : ℝ) / 2) by ring, Real.rpow_neg h1s.le, ← div_eq_mul_inv]
    rw [h1]
    have hle1 : r / Real.sqrt (1 + s) ≤ 1 :=
      div_le_one_of_le₀ (Real.le_sqrt_of_sq_le (le_add_of_nonneg_left zero_le_one)) (Real.sqrt_nonneg _)
    have hge1 : 1 ≤ Real.sqrt (1 + s) :=
      Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg r))
    exact (pow_le_pow_of_le_one (div_nonneg hrp.le (Real.sqrt_nonneg _)) hle1 hk).trans
      (by rw [pow_one]; exact div_le_self hrp.le hge1)
  have hfs_d_le : (k : ℝ) * r ^ (k - 1) * (1 + s) ^ (-(k : ℝ) / 2 - 1) ≤ (k : ℝ) / (1 + s) := by
    have h1 : r ^ (k - 1) * (1 + s) ^ (-(k : ℝ) / 2 - 1) = (fs / r) / (1 + s) := by
      dsimp only [fs]
      have hrk : r ^ k = r ^ (k - 1) * r := by rw [← pow_succ, Nat.sub_add_cancel hk]
      rw [show -(k : ℝ) / 2 - 1 = -(k : ℝ) / 2 + (-1) by ring, Real.rpow_add h1s, Real.rpow_neg_one, hrk]
      field_simp [hrp.ne', h1s.ne']
    rw [mul_assoc, h1, ← mul_one_div (k : ℝ)]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ((div_le_one hrp).mpr hfs_le_r) h1s.le) (Nat.cast_nonneg k)
  have h1_sub : 1 - fs ^ 2 ≤ (k : ℝ) / (1 + s) := by
    rw [hfs_sq, show s / (1 + s) = 1 - 1 / (1 + s) by field_simp [h1s.ne']; ring]
    have hx0 : 0 ≤ 1 / (1 + s) := by positivity
    have hx1 : 1 / (1 + s) ≤ 1 := div_le_one_of_le₀ (le_add_of_nonneg_right (sq_nonneg r)) h1s.le
    have hbern : ∀ n : ℕ, 1 - (1 - 1 / (1 + s)) ^ n ≤ (n : ℝ) * (1 / (1 + s)) := fun n => by
      induction n with
      | zero => simp
      | succ n ih =>
        push_cast; rw [pow_succ]
        have hp : 0 ≤ (1 - 1 / (1 + s)) ^ n := pow_nonneg (by linarith only [hx1]) n
        have hp1 : (1 - 1 / (1 + s)) ^ n ≤ 1 := pow_le_one₀ (by linarith only [hx1]) (by linarith only [hx0])
        nlinarith only [ih, hp, hp1, hx0, hx1]
    simpa [mul_one_div, div_eq_mul_inv] using hbern k
  exact ⟨hfs_nn, hfs_le1, hfs_le_r, hfs_sq, hfs_d_le, h1_sub⟩

private lemma piece4_pointwise_bd {ell : ℝ} (hell : 0 < ell) {k : ℕ} (hk : 0 < k)
    {M Cq Cq0 r : ℝ} (hM_1 : 1 ≤ M) (hCq_nn : 0 ≤ Cq) (hCq0_nn : 0 ≤ Cq0)
    (hr : r ∈ Ioo (Real.sqrt M) (Real.sqrt (2 * M)))
    {q0 p0 : ℝ → ℝ}
    (hq0_d : HasDerivAt (fun t => q0 |t|) (-(k : ℝ) / 2 * (1 + (r ^ 2)⁻¹) ^ ((k : ℝ) / 2 - 1) * (r ^ 2)⁻¹ ^ 2) (r ^ 2))
    (hp0_d : HasDerivAt (fun t => p0 |t|) (-(k : ℝ) * (r ^ 2)⁻¹ ^ 2) (r ^ 2))
    (hchi_d : HasDerivAt (fun t => chiCut M |t|) (-(1 / M)) (r ^ 2))
    (hq0_tail : |q0 (r ^ 2)| ≤ Cq * 2 / r ^ 2)
    (hp0_eq : p0 (r ^ 2) = (k : ℝ) * (r ^ 2)⁻¹)
    (hpw_bd : (k : ℝ) / 2 * (1 + (r ^ 2)⁻¹) ^ ((k : ℝ) / 2 - 1) * (r ^ 2)⁻¹ ^ 2 ≤ Cq0 / (r ^ 2) ^ 2) :
    let K_mid : ℝ := 8 * (k : ℝ) + 4 * (k : ℝ) * Cq + 4 * Cq0 + 12 * Cq + 4 * Cq ^ 2 + 1
    let qM : ℝ → ℝ := fun t => q0 |t| * chiCut M |t|
    let pM : ℝ → ℝ := fun t => p0 |t| * chiCut M |t|
    let fM : ℝ → ℝ := fun t => t ^ k * (1 + t ^ 2) ^ (-(k : ℝ) / 2) * (1 + qM (t ^ 2))
    let aM : ℝ → ℝ := fun t => t ^ 2 * ((k : ℝ) + pM (t ^ 2)) / (1 + t ^ 2)
    radDens ell (k : ℝ) r (fM r) (deriv fM r) (aM r) (deriv aM r) ≤ (3 + ell) * K_mid ^ 2 / M ^ 2 * r := by
  intro K_mid qM pM fM aM
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hM_pos : 0 < M := by linarith only [hM_1]
  have hrp : 0 < r := lt_trans (Real.sqrt_pos.mpr hM_pos) hr.1
  set s : ℝ := r ^ 2
  have hsM : M < s := by have := Real.sq_sqrt hM_pos.le; nlinarith only [hr.1, Real.sqrt_nonneg M, this]
  have hs2M : s < 2 * M := by have := Real.sq_sqrt (by linarith only [hM_pos] : 0 ≤ 2 * M); nlinarith only [hrp, hr.2, this]
  have hsp : 0 < s := by linarith only [hM_pos, hsM]
  have hfm_da := radFieldOf_f_a_hasDerivAt hk hrp (hq0_d.mul hchi_d) (hp0_d.mul hchi_d)
  have hfM_deriv : deriv fM r = (k : ℝ) * r ^ (k - 1) * (1 + s) ^ (-(k : ℝ) / 2 - 1) * (1 + qM s) +
      2 * r * (r ^ k * (1 + s) ^ (-(k : ℝ) / 2)) *
        ((-(k : ℝ) / 2 * (1 + s⁻¹) ^ ((k : ℝ) / 2 - 1) * s⁻¹ ^ 2) * chiCut M s + q0 s * (-(1 / M))) := by
    have heq := hfm_da.1.deriv
    have hfn : (fun t : ℝ => t ^ k * (1 + t ^ 2) ^ (-(k : ℝ) / 2) *
        (1 + ((fun u => q0 |u|) * (fun u => chiCut M |u|)) (t ^ 2))) = fM := rfl
    rw [hfn] at heq
    exact heq.trans (by rw [show |r ^ 2| = s from abs_of_pos hsp]; rfl)
  have haM_deriv : deriv aM r = 2 * r * ((k : ℝ) + pM s) / (1 + s) ^ 2 +
      2 * r ^ 3 * ((-(k : ℝ) * s⁻¹ ^ 2) * chiCut M s + p0 s * (-(1 / M))) / (1 + s) := by
    have heq := hfm_da.2.deriv
    have hfn : (fun t : ℝ => t ^ 2 * ((k : ℝ) + ((fun u => p0 |u|) * (fun u => chiCut M |u|)) (t ^ 2)) / (1 + t ^ 2)) = aM := rfl
    rw [hfn] at heq
    exact heq.trans (by rw [show |r ^ 2| = s from abs_of_pos hsp]; rfl)
  set fs : ℝ := r ^ k * (1 + s) ^ (-(k : ℝ) / 2)
  obtain ⟨hfs_nn, hfs_le1, hfs_le_r, _, hfs_d_le, hfs_d⟩ := fs_bounds hk hrp
  have hchi01 := chiCut_bounds M s
  have hq0_s_bd : |q0 s| ≤ 2 * Cq / M :=
    hq0_tail.trans (by rw [mul_comm Cq 2]; exact div_le_div_of_nonneg_left (by positivity) hM_pos hsM.le)
  have hqM_bd' : |qM s| ≤ 2 * Cq / M := by
    dsimp only [qM]; rw [abs_of_pos hsp, abs_mul, abs_of_nonneg hchi01.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) hchi01.2).trans hq0_s_bd
  have hqM_le_2Cq : |qM s| ≤ 2 * Cq := hqM_bd'.trans (div_le_self (by positivity) hM_1)
  have hdqM_bd : |(-(k : ℝ) / 2 * (1 + s⁻¹) ^ ((k : ℝ) / 2 - 1) * s⁻¹ ^ 2) * chiCut M s + q0 s * (-(1 / M))| ≤ (Cq0 + 2 * Cq) / M ^ 2 := by
    have hpw_nn : 0 ≤ (k : ℝ) / 2 * (1 + s⁻¹) ^ ((k : ℝ) / 2 - 1) * s⁻¹ ^ 2 :=
      mul_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg k) two_pos.le)
        (Real.rpow_nonneg (add_nonneg zero_le_one (inv_nonneg.mpr hsp.le)) _)) (sq_nonneg _)
    have h1 : |(-(k : ℝ) / 2 * (1 + s⁻¹) ^ ((k : ℝ) / 2 - 1) * s⁻¹ ^ 2) * chiCut M s| ≤ Cq0 / M ^ 2 := by
      rw [abs_mul, abs_of_nonneg hchi01.1, show -(k : ℝ) / 2 * (1 + s⁻¹) ^ ((k : ℝ) / 2 - 1) * s⁻¹ ^ 2 =
        -((k : ℝ) / 2 * (1 + s⁻¹) ^ ((k : ℝ) / 2 - 1) * s⁻¹ ^ 2) by ring, abs_neg, abs_of_nonneg hpw_nn]
      exact (mul_le_of_le_one_right hpw_nn hchi01.2).trans
        (hpw_bd.trans (div_le_div_of_nonneg_left hCq0_nn (sq_pos_of_pos hM_pos) (by nlinarith only [hM_pos, hsM])))
    have h2 : |q0 s * (-(1 / M))| ≤ 2 * Cq / M ^ 2 := by
      rw [abs_mul (q0 s), abs_neg, abs_of_pos (one_div_pos.mpr hM_pos)]
      calc |q0 s| * (1 / M) ≤ (2 * Cq / M) * (1 / M) :=
            mul_le_mul_of_nonneg_right hq0_s_bd (one_div_nonneg.mpr hM_pos.le)
        _ = 2 * Cq / M ^ 2 := by ring
    exact (abs_add_le _ _).trans (by linarith only [h1, h2, add_div Cq0 (2 * Cq) (M ^ 2)])
  have hpM_bd' : |pM s| ≤ (k : ℝ) / M := by
    dsimp only [pM]; rw [abs_of_pos hsp, hp0_eq, abs_mul, abs_of_pos (by positivity), abs_of_nonneg hchi01.1]
    exact (mul_le_of_le_one_right (by positivity) hchi01.2).trans
      (by rw [← div_eq_mul_inv]; exact div_le_div_of_nonneg_left hk_pos.le hM_pos hsM.le)
  have hdpM_bd : |(-(k : ℝ) * s⁻¹ ^ 2) * chiCut M s + p0 s * (-(1 / M))| ≤ 2 * (k : ℝ) / M ^ 2 := by
    have h1 : |(-(k : ℝ) * s⁻¹ ^ 2) * chiCut M s| ≤ (k : ℝ) / M ^ 2 := by
      rw [abs_mul, abs_of_nonneg hchi01.1, abs_mul, abs_neg, abs_of_pos hk_pos, abs_of_nonneg (sq_nonneg _), inv_pow, ← div_eq_mul_inv]
      exact (mul_le_of_le_one_right (by positivity) hchi01.2).trans
        (div_le_div_of_nonneg_left hk_pos.le (sq_pos_of_pos hM_pos) (by nlinarith only [hM_pos, hsM]))
    have h2 : |p0 s * (-(1 / M))| ≤ (k : ℝ) / M ^ 2 := by
      rw [hp0_eq, abs_mul, abs_neg, abs_of_pos (by positivity), abs_of_pos (one_div_pos.mpr hM_pos), ← div_eq_mul_inv]
      calc (k : ℝ) / s * (1 / M) ≤ (k : ℝ) / M * (1 / M) :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hk_pos.le hM_pos hsM.le) (one_div_nonneg.mpr hM_pos.le)
        _ = (k : ℝ) / M ^ 2 := by ring
    exact (abs_add_le _ _).trans (by
      have he : (k : ℝ) / M ^ 2 + (k : ℝ) / M ^ 2 = 2 * (k : ℝ) / M ^ 2 := by ring
      linarith only [h1, h2, he])
  have h1q : |1 + qM s| ≤ 1 + 2 * Cq := by
    have := abs_add_le (1 : ℝ) (qM s); rw [abs_one] at this; linarith only [this, hqM_le_2Cq]
  have ht1 : |deriv fM r| ≤ K_mid / M := by
    rw [hfM_deriv]; refine (abs_add_le _ _).trans ?_
    have ha : |(k : ℝ) * r ^ (k - 1) * (1 + s) ^ (-(k : ℝ) / 2 - 1) * (1 + qM s)| ≤ (k : ℝ) * (1 + 2 * Cq) / M := by
      have hnn : 0 ≤ (k : ℝ) * r ^ (k - 1) * (1 + s) ^ (-(k : ℝ) / 2 - 1) := by positivity
      rw [abs_mul, abs_of_nonneg hnn]
      calc (k : ℝ) * r ^ (k - 1) * (1 + s) ^ (-(k : ℝ) / 2 - 1) * |1 + qM s|
          ≤ ((k : ℝ) / (1 + s)) * (1 + 2 * Cq) := mul_le_mul hfs_d_le h1q (abs_nonneg _) (by positivity)
        _ ≤ ((k : ℝ) / M) * (1 + 2 * Cq) :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hk_pos.le hM_pos (by linarith only [hsM])) (by positivity)
        _ = (k : ℝ) * (1 + 2 * Cq) / M := by ring
    have hb : |2 * r * fs * ((-(k : ℝ) / 2 * (1 + s⁻¹) ^ ((k : ℝ) / 2 - 1) * s⁻¹ ^ 2) * chiCut M s + q0 s * (-(1 / M)))| ≤
        4 * (Cq0 + 2 * Cq) / M := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg (by positivity) hfs_nn)]
      have hr_le : r ≤ 2 * M := by nlinarith only [hM_1, hs2M]
      calc 2 * r * fs * |(-(k : ℝ) / 2 * (1 + s⁻¹) ^ ((k : ℝ) / 2 - 1) * s⁻¹ ^ 2) * chiCut M s + q0 s * (-(1 / M))|
          ≤ (2 * (2 * M) * 1) * ((Cq0 + 2 * Cq) / M ^ 2) :=
            mul_le_mul (mul_le_mul (by linarith only [hr_le]) hfs_le1 hfs_nn (by positivity)) hdqM_bd (abs_nonneg _) (by positivity)
        _ = 4 * (Cq0 + 2 * Cq) / M := by field_simp [hM_pos.ne']; ring
    have hsum : (k : ℝ) * (1 + 2 * Cq) + 4 * (Cq0 + 2 * Cq) ≤ K_mid := by
      dsimp only [K_mid]; nlinarith only [hk_pos, hCq_nn, hCq0_nn, sq_nonneg Cq]
    exact (add_le_add ha hb).trans (by rw [← add_div]; exact div_le_div_of_nonneg_right hsum hM_pos.le)
  have ht2 : |((k : ℝ) - aM r) * fM r / r| ≤ K_mid / M := by
    have hka : ((k : ℝ) - aM r) * fM r / r = ((k : ℝ) - s * pM s) * ((fs / r) * (1 + qM s)) / (1 + s) := by
      dsimp only [aM, fM, fs, s]; field_simp [hrp.ne', show (1 + r ^ 2 : ℝ) ≠ 0 by positivity]; ring
    rw [hka, abs_div, abs_of_pos (by positivity : 0 < 1 + s), abs_mul, abs_mul, abs_of_nonneg (div_nonneg hfs_nn hrp.le)]
    have hsp_bd : |s * pM s| ≤ (k : ℝ) := by
      dsimp only [pM]; rw [abs_of_pos hsp, hp0_eq, abs_mul, abs_mul, abs_of_pos hsp, abs_of_pos (by positivity), abs_of_nonneg hchi01.1,
        show s * ((k : ℝ) * s⁻¹ * chiCut M s) = (k : ℝ) * chiCut M s by field_simp [hsp.ne']]
      exact mul_le_of_le_one_right hk_pos.le hchi01.2
    have hks : |(k : ℝ) - s * pM s| ≤ 2 * (k : ℝ) :=
      (abs_sub _ _).trans (by rw [abs_of_pos hk_pos]; linarith only [hsp_bd])
    have hs_sum : 2 * (k : ℝ) * (1 + 2 * Cq) ≤ K_mid := by
      dsimp only [K_mid]; nlinarith only [hk_pos, hCq_nn, hCq0_nn, sq_nonneg Cq]
    calc |(k : ℝ) - s * pM s| * (fs / r * |1 + qM s|) / (1 + s)
        ≤ (2 * (k : ℝ)) * (1 * (1 + 2 * Cq)) / M :=
          div_le_div₀ (by positivity)
            (mul_le_mul hks (mul_le_mul ((div_le_one hrp).mpr hfs_le_r) h1q (abs_nonneg _) zero_le_one)
              (mul_nonneg (div_nonneg hfs_nn hrp.le) (abs_nonneg _)) (by positivity))
            hM_pos (by linarith only [hsM])
      _ = 2 * (k : ℝ) * (1 + 2 * Cq) / M := by ring
      _ ≤ K_mid / M := div_le_div_of_nonneg_right hs_sum hM_pos.le
  have ht3 : |deriv aM r / r| ≤ K_mid / M := by
    rw [haM_deriv, add_div,
      show 2 * r * ((k : ℝ) + pM s) / (1 + s) ^ 2 / r = 2 * ((k : ℝ) + pM s) / (1 + s) ^ 2 by field_simp [hrp.ne'],
      show 2 * r ^ 3 * ((-(k : ℝ) * s⁻¹ ^ 2) * chiCut M s + p0 s * -(1 / M)) / (1 + s) / r =
        2 * s * ((-(k : ℝ) * s⁻¹ ^ 2) * chiCut M s + p0 s * -(1 / M)) / (1 + s) by dsimp only [s]; field_simp [hrp.ne']]
    refine (abs_add_le _ _).trans ?_
    have ha : |2 * ((k : ℝ) + pM s) / (1 + s) ^ 2| ≤ 4 * (k : ℝ) / M := by
      rw [abs_div, abs_of_pos (by positivity : 0 < (1 + s) ^ 2), abs_mul, abs_of_pos two_pos]
      have hkp : |(k : ℝ) + pM s| ≤ 2 * (k : ℝ) := by
        have := abs_add_le (k : ℝ) (pM s); rw [abs_of_pos hk_pos] at this
        linarith only [this, hpM_bd'.trans (div_le_self hk_pos.le hM_1)]
      calc 2 * |(k : ℝ) + pM s| / (1 + s) ^ 2
          ≤ 4 * (k : ℝ) / (1 + s) ^ 2 := div_le_div_of_nonneg_right (by linarith only [hkp]) (by positivity)
        _ ≤ 4 * (k : ℝ) / M := div_le_div_of_nonneg_left (by positivity) hM_pos (by nlinarith only [hsM, hM_1])
    have hb : |2 * s * ((-(k : ℝ) * s⁻¹ ^ 2) * chiCut M s + p0 s * (-(1 / M))) / (1 + s)| ≤ 4 * (k : ℝ) / M := by
      rw [abs_div, abs_of_pos (by positivity : 0 < 1 + s), abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * s)]
      have h2s : 2 * s / (1 + s) ≤ 2 := by rw [div_le_iff₀ (by positivity)]; linarith only [hsp]
      calc 2 * s * |(-(k : ℝ) * s⁻¹ ^ 2) * chiCut M s + p0 s * (-(1 / M))| / (1 + s)
          = (2 * s / (1 + s)) * |(-(k : ℝ) * s⁻¹ ^ 2) * chiCut M s + p0 s * (-(1 / M))| := by ring
        _ ≤ 2 * (2 * (k : ℝ) / M ^ 2) := mul_le_mul h2s hdpM_bd (abs_nonneg _) two_pos.le
        _ = 4 * (k : ℝ) / M ^ 2 := by ring
        _ ≤ 4 * (k : ℝ) / M := div_le_div_of_nonneg_left (by positivity) hM_pos (by nlinarith only [hM_1])
    have hs_sum : 8 * (k : ℝ) ≤ K_mid := by
      dsimp only [K_mid]; nlinarith only [hk_pos, hCq_nn, hCq0_nn, sq_nonneg Cq]
    exact (add_le_add ha hb).trans (by rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith only [hs_sum]) hM_pos.le)
  have ht4 : |wPot (fM r)| ≤ K_mid / M := by
    unfold wPot; rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    have hfs_nn' : 0 ≤ 1 - fs ^ 2 := by nlinarith only [hfs_nn, hfs_le1]
    rw [show 1 - fM r ^ 2 = (1 - fs ^ 2) - fs ^ 2 * (2 * qM s + qM s ^ 2) by dsimp only [fM, fs, s]; ring]
    have htri := abs_sub (1 - fs ^ 2) (fs ^ 2 * (2 * qM s + qM s ^ 2))
    rw [abs_of_nonneg hfs_nn', abs_mul, abs_of_nonneg (sq_nonneg fs)] at htri
    have hq2 : fs ^ 2 * |2 * qM s + qM s ^ 2| ≤ (2 + 2 * Cq) * (2 * Cq) / M := by
      have h1 : |2 * qM s + qM s ^ 2| ≤ (2 + 2 * Cq) * |qM s| := by
        rw [show 2 * qM s + qM s ^ 2 = (2 + qM s) * qM s by ring, abs_mul]
        exact mul_le_mul_of_nonneg_right
          ((abs_add_le _ _).trans (by rw [abs_of_pos two_pos]; linarith only [hqM_le_2Cq])) (abs_nonneg _)
      have h2 : fs ^ 2 ≤ 1 := by nlinarith only [hfs_nn, hfs_le1]
      calc fs ^ 2 * |2 * qM s + qM s ^ 2|
          ≤ 1 * ((2 + 2 * Cq) * |qM s|) := mul_le_mul h2 h1 (abs_nonneg _) zero_le_one
        _ ≤ (2 + 2 * Cq) * (2 * Cq / M) := by rw [one_mul]; exact mul_le_mul_of_nonneg_left hqM_bd' (by positivity)
        _ = (2 + 2 * Cq) * (2 * Cq) / M := by ring
    have hsum : ((k : ℝ) + (2 + 2 * Cq) * (2 * Cq)) / 2 ≤ K_mid := by
      dsimp only [K_mid]; nlinarith only [hk_pos, hCq_nn, hCq0_nn, sq_nonneg Cq]
    have hfs_dM : 1 - fs ^ 2 ≤ (k : ℝ) / M :=
      hfs_d.trans (div_le_div_of_nonneg_left hk_pos.le hM_pos (by linarith only [hsM]))
    calc |(1 - fs ^ 2) - fs ^ 2 * (2 * qM s + qM s ^ 2)| / 2
        ≤ ((k : ℝ) / M + (2 + 2 * Cq) * (2 * Cq) / M) / 2 :=
          div_le_div_of_nonneg_right (htri.trans (add_le_add hfs_dM hq2)) two_pos.le
      _ = (((k : ℝ) + (2 + 2 * Cq) * (2 * Cq)) / 2) / M := by ring
      _ ≤ K_mid / M := div_le_div_of_nonneg_right hsum hM_pos.le
  have hsq_b : ∀ x : ℝ, |x| ≤ K_mid / M → x ^ 2 ≤ K_mid ^ 2 / M ^ 2 := fun x hx => by
    have : |x| ^ 2 ≤ (K_mid / M) ^ 2 := by nlinarith only [hx, abs_nonneg x]
    rwa [sq_abs, div_pow] at this
  rw [radDens_eq ell (k : ℝ) r (fM r) (deriv fM r) (aM r) (deriv aM r) hrp.ne',
    show r * deriv fM r ^ 2 + ((k : ℝ) - aM r) ^ 2 * fM r ^ 2 / r + deriv aM r ^ 2 / r + ell * r * wPot (fM r) ^ 2 =
      r * (deriv fM r ^ 2 + (((k : ℝ) - aM r) * fM r / r) ^ 2 + (deriv aM r / r) ^ 2 + ell * wPot (fM r) ^ 2) by
      field_simp [hrp.ne']]
  have hs1 := hsq_b _ ht1; have hs2 := hsq_b _ ht2; have hs3 := hsq_b _ ht3; have hs4 := hsq_b _ ht4
  calc r * (deriv fM r ^ 2 + (((k : ℝ) - aM r) * fM r / r) ^ 2 + (deriv aM r / r) ^ 2 + ell * wPot (fM r) ^ 2)
      ≤ r * (K_mid ^ 2 / M ^ 2 + K_mid ^ 2 / M ^ 2 + K_mid ^ 2 / M ^ 2 + ell * (K_mid ^ 2 / M ^ 2)) :=
        mul_le_mul_of_nonneg_left (by nlinarith only [hs1, hs2, hs3, hs4, hell]) hrp.le
    _ = (3 + ell) * K_mid ^ 2 / M ^ 2 * r := by ring

private lemma piece5_pointwise_bd {ell : ℝ} (hell : 0 < ell) {k : ℕ} (hk : 0 < k)
    {M r : ℝ} (hM_pos : 0 < M) (hr : r ∈ Ioi (Real.sqrt (2 * M))) {q0 p0 : ℝ → ℝ} :
    let qM : ℝ → ℝ := fun t => q0 |t| * chiCut M |t|
    let pM : ℝ → ℝ := fun t => p0 |t| * chiCut M |t|
    let fM : ℝ → ℝ := fun t => t ^ k * (1 + t ^ 2) ^ (-(k : ℝ) / 2) * (1 + qM (t ^ 2))
    let aM : ℝ → ℝ := fun t => t ^ 2 * ((k : ℝ) + pM (t ^ 2)) / (1 + t ^ 2)
    radDens ell (k : ℝ) r (fM r) (deriv fM r) (aM r) (deriv aM r) ≤
      r * ((3 + ell) * (2 * (k : ℝ)) ^ 2 / (1 + r ^ 2) ^ 2) := by
  intro qM pM fM aM
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hrp : 0 < r := lt_trans (Real.sqrt_pos.mpr (by linarith only [hM_pos] : 0 < 2 * M)) hr
  have hs_gt : 2 * M < r ^ 2 := by
    have := Real.sq_sqrt (by linarith only [hM_pos] : 0 ≤ 2 * M)
    nlinarith only [Real.sqrt_nonneg (2 * M), hr.out, this]
  have hq_ev : qM =ᶠ[nhds (r ^ 2)] fun _ => (0 : ℝ) := by
    filter_upwards [lt_mem_nhds hs_gt] with t ht
    dsimp only [qM]; rw [abs_of_pos (by linarith only [hM_pos, ht] : 0 < t), chiCut_of_ge hM_pos ht.le, mul_zero]
  have hp_ev : pM =ᶠ[nhds (r ^ 2)] fun _ => (0 : ℝ) := by
    filter_upwards [lt_mem_nhds hs_gt] with t ht
    dsimp only [pM]; rw [abs_of_pos (by linarith only [hM_pos, ht] : 0 < t), chiCut_of_ge hM_pos ht.le, mul_zero]
  have hfm_da := radFieldOf_f_a_hasDerivAt hk hrp
    ((hasDerivAt_const (r ^ 2) (0 : ℝ)).congr_of_eventuallyEq hq_ev)
    ((hasDerivAt_const (r ^ 2) (0 : ℝ)).congr_of_eventuallyEq hp_ev)
  set s : ℝ := r ^ 2
  set fs : ℝ := r ^ k * (1 + s) ^ (-(k : ℝ) / 2)
  obtain ⟨hfs_nn, hfs_le1, hfs_le_r, _, hfs_d_le, hfs_d⟩ := fs_bounds hk hrp
  have h1s_pos : 0 < 1 + s := by dsimp only [s]; positivity
  have ht1 : deriv fM r ^ 2 ≤ (2 * (k : ℝ)) ^ 2 / (1 + s) ^ 2 := by
    rw [hfm_da.1.deriv, hq_ev.self_of_nhds, add_zero, mul_one, mul_zero, add_zero]
    have hle : (k : ℝ) * r ^ (k - 1) * (1 + s) ^ (-(k : ℝ) / 2 - 1) ≤ 2 * (k : ℝ) / (1 + s) :=
      hfs_d_le.trans (div_le_div_of_nonneg_right (by linarith only [hk_pos]) h1s_pos.le)
    have hnn : 0 ≤ (k : ℝ) * r ^ (k - 1) * (1 + s) ^ (-(k : ℝ) / 2 - 1) := by positivity
    exact (by nlinarith only [hle, hnn] : ((k : ℝ) * r ^ (k - 1) * (1 + s) ^ (-(k : ℝ) / 2 - 1)) ^ 2 ≤ (2 * (k : ℝ) / (1 + s)) ^ 2).trans_eq (div_pow _ _ _)
  have ht2 : ((k : ℝ) - aM r) ^ 2 * fM r ^ 2 / r ^ 2 ≤ (2 * (k : ℝ)) ^ 2 / (1 + s) ^ 2 := by
    dsimp only [aM, fM]; rw [hp_ev.self_of_nhds, hq_ev.self_of_nhds, add_zero, add_zero, mul_one]
    have heq : ((k : ℝ) - r ^ 2 * (k : ℝ) / (1 + r ^ 2)) * fs / r = (k : ℝ) * (fs / r) / (1 + s) := by
      dsimp only [s]; field_simp [hrp.ne', show (1 + r ^ 2 : ℝ) ≠ 0 by positivity]; ring
    rw [show ((k : ℝ) - r ^ 2 * (k : ℝ) / (1 + r ^ 2)) ^ 2 * fs ^ 2 / r ^ 2 =
      (((k : ℝ) - r ^ 2 * (k : ℝ) / (1 + r ^ 2)) * fs / r) ^ 2 by ring, heq, div_pow]
    have h1 : (k : ℝ) * (fs / r) ≤ 2 * (k : ℝ) := by nlinarith only [hk_pos, (div_le_one hrp).mpr hfs_le_r]
    exact div_le_div_of_nonneg_right (by nlinarith only [h1, mul_nonneg hk_pos.le (div_nonneg hfs_nn hrp.le)]) (by positivity)
  have ht3 : (deriv aM r / r) ^ 2 ≤ (2 * (k : ℝ)) ^ 2 / (1 + s) ^ 2 := by
    rw [hfm_da.2.deriv, hp_ev.self_of_nhds, add_zero, mul_zero, zero_div, add_zero,
      show 2 * r * (k : ℝ) / (1 + s) ^ 2 / r = 2 * (k : ℝ) / (1 + s) ^ 2 by field_simp [hrp.ne'], div_pow]
    have h1s_ge : 1 ≤ 1 + s := le_add_of_nonneg_right (sq_nonneg r)
    have h1s_sq_ge : 1 ≤ (1 + s) ^ 2 := by nlinarith only [h1s_ge]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos h1s_pos) (by nlinarith only [h1s_sq_ge])
  have ht4 : wPot (fM r) ^ 2 ≤ (2 * (k : ℝ)) ^ 2 / (1 + s) ^ 2 := by
    dsimp only [fM]; rw [hq_ev.self_of_nhds, add_zero, mul_one]; unfold wPot
    have hfs_nn' : 0 ≤ 1 - fs ^ 2 := by nlinarith only [hfs_nn, hfs_le1]
    have h1 : (1 - fs ^ 2) / 2 ≤ 2 * (k : ℝ) / (1 + s) := by
      linarith only [hfs_d, div_le_div_of_nonneg_right (by linarith only [hk_pos] : (k : ℝ) ≤ 2 * (k : ℝ)) h1s_pos.le,
        div_nonneg hk_pos.le h1s_pos.le]
    exact (by nlinarith only [h1, hfs_nn'] : ((1 - fs ^ 2) / 2) ^ 2 ≤ (2 * (k : ℝ) / (1 + s)) ^ 2).trans_eq (div_pow _ _ _)
  rw [radDens_eq ell (k : ℝ) r (fM r) (deriv fM r) (aM r) (deriv aM r) hrp.ne',
    show r * deriv fM r ^ 2 + ((k : ℝ) - aM r) ^ 2 * fM r ^ 2 / r + deriv aM r ^ 2 / r + ell * r * wPot (fM r) ^ 2 =
      r * (deriv fM r ^ 2 + ((k : ℝ) - aM r) ^ 2 * fM r ^ 2 / r ^ 2 + (deriv aM r / r) ^ 2 + ell * wPot (fM r) ^ 2) by
      field_simp [hrp.ne']]
  calc r * (deriv fM r ^ 2 + ((k : ℝ) - aM r) ^ 2 * fM r ^ 2 / r ^ 2 + (deriv aM r / r) ^ 2 + ell * wPot (fM r) ^ 2)
      ≤ r * ((2 * (k : ℝ)) ^ 2 / (1 + s) ^ 2 + (2 * (k : ℝ)) ^ 2 / (1 + s) ^ 2 + (2 * (k : ℝ)) ^ 2 / (1 + s) ^ 2 +
          ell * ((2 * (k : ℝ)) ^ 2 / (1 + s) ^ 2)) :=
        mul_le_mul_of_nonneg_left (by nlinarith only [ht1, ht2, ht3, ht4, hell]) hrp.le
    _ = r * ((3 + ell) * (2 * (k : ℝ)) ^ 2 / (1 + r ^ 2) ^ 2) := by dsimp only [s]; ring

private lemma sqrt_interval_integral_id {M : ℝ} (hM_pos : 0 < M) :
    (∫ r in Real.sqrt M..Real.sqrt (2 * M), r) = M / 2 := by
  have hd : ∀ t : ℝ, HasDerivAt (fun x : ℝ => x ^ 2 / 2) t t := fun t =>
    ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (continuous_id.intervalIntegrable _ _),
    Real.sq_sqrt (by linarith only [hM_pos] : 0 ≤ 2 * M), Real.sq_sqrt hM_pos.le]
  ring

private lemma tail_integral_sqrt_eq {M Ct : ℝ} (hM_pos : 0 < M) (hCt : 0 ≤ Ct) :
    (∫ r in Ioi (Real.sqrt (2 * M)), r * (Ct / (1 + r ^ 2) ^ 2)) = Ct / (2 * (1 + 2 * M)) := by
  have hd : ∀ r : ℝ, HasDerivAt (fun t : ℝ => -(Ct / 2) * (1 + t ^ 2)⁻¹) (r * (Ct / (1 + r ^ 2) ^ 2)) r := fun r => by
    have h1 : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * r) r := by
      simpa [pow_one] using (hasDerivAt_pow 2 r).const_add 1
    exact ((h1.inv (by positivity)).const_mul (-(Ct / 2))).congr_deriv
      (by field_simp [show (1 + r ^ 2 : ℝ) ≠ 0 by positivity])
  have ht : Tendsto (fun t : ℝ => -(Ct / 2) * (1 + t ^ 2)⁻¹) atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := -(Ct / 2))).mul
      (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ 1 (tendsto_pow_atTop (by norm_num : 2 ≠ 0))))
  have hi := integral_Ioi_of_hasDerivAt_of_nonneg' (fun r _ => hd r)
    (fun r hr => mul_nonneg (lt_trans (Real.sqrt_pos.mpr (by linarith only [hM_pos] : 0 < 2 * M)) hr).le (by positivity)) ht
  rw [Real.sq_sqrt (by linarith only [hM_pos] : 0 ≤ 2 * M)] at hi
  rw [hi]; field_simp [show 1 + 2 * M ≠ 0 by linarith only [hM_pos]]; ring

private lemma five_piece_integral_split {g : ℝ → ℝ} {a b c d : ℝ}
    (ha : 0 < a) (hab : a < b) (hbc : b < c) (hcd : c < d) (hg : IntegrableOn g (Ioi 0)) :
    (∫ r in Ioi (0 : ℝ), g r) =
      (∫ r in Ioc 0 a, g r) + (∫ r in Ioc a b, g r) + (∫ r in Ioc b c, g r) +
      (∫ r in Ioc c d, g r) + (∫ r in Ioi d, g r) := by
  have hU : Ioi (0 : ℝ) = Ioc 0 a ∪ (Ioc a b ∪ (Ioc b c ∪ (Ioc c d ∪ Ioi d))) := by
    ext r; simp only [mem_Ioi, mem_union, mem_Ioc]; constructor
    · intro hr
      by_cases h1 : r ≤ a; exact Or.inl ⟨hr, h1⟩
      by_cases h2 : r ≤ b; exact Or.inr (Or.inl ⟨lt_of_not_ge h1, h2⟩)
      by_cases h3 : r ≤ c; exact Or.inr (Or.inr (Or.inl ⟨lt_of_not_ge h2, h3⟩))
      by_cases h4 : r ≤ d; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨lt_of_not_ge h3, h4⟩)))
      exact Or.inr (Or.inr (Or.inr (Or.inr (lt_of_not_ge h4))))
    · rintro (⟨hr, _⟩ | ⟨hr, _⟩ | ⟨hr, _⟩ | ⟨hr, _⟩ | hr) <;> linarith only [ha, hab, hbc, hcd, hr]
  have hi1 := hg.mono_set (fun (r : ℝ) (hr : r ∈ Ioc 0 a) => hr.1 : Ioc 0 a ⊆ Ioi 0)
  have hi2 := hg.mono_set (fun (r : ℝ) (hr : r ∈ Ioc a b) => lt_trans ha hr.1 : Ioc a b ⊆ Ioi 0)
  have hi3 := hg.mono_set (fun (r : ℝ) (hr : r ∈ Ioc b c) => lt_trans (lt_trans ha hab) hr.1 : Ioc b c ⊆ Ioi 0)
  have hi4 := hg.mono_set (fun (r : ℝ) (hr : r ∈ Ioc c d) => lt_trans (lt_trans (lt_trans ha hab) hbc) hr.1 : Ioc c d ⊆ Ioi 0)
  have hi5 := hg.mono_set (fun (r : ℝ) (hr : r ∈ Ioi d) => lt_trans (lt_trans (lt_trans (lt_trans ha hab) hbc) hcd) hr : Ioi d ⊆ Ioi 0)
  have hm45 : MeasurableSet (Ioc c d ∪ Ioi d) := measurableSet_Ioc.union measurableSet_Ioi
  have hm345 : MeasurableSet (Ioc b c ∪ (Ioc c d ∪ Ioi d)) := measurableSet_Ioc.union hm45
  have hm2345 : MeasurableSet (Ioc a b ∪ (Ioc b c ∪ (Ioc c d ∪ Ioi d))) := measurableSet_Ioc.union hm345
  rw [hU,
    setIntegral_union (disjoint_left.mpr fun r h1 h2 => by
      rcases h2 with h | h | h | h
      · linarith only [h1.2, h.1]
      · linarith only [h1.2, hab, h.1]
      · linarith only [h1.2, hab, hbc, h.1]
      · linarith only [h1.2, hab, hbc, hcd, show d < r from h])
      hm2345 hi1 (hi2.union (hi3.union (hi4.union hi5))),
    setIntegral_union (disjoint_left.mpr fun r h1 h2 => by
      rcases h2 with h | h | h
      · linarith only [h1.2, h.1]
      · linarith only [h1.2, hbc, h.1]
      · linarith only [h1.2, hbc, hcd, show d < r from h])
      hm345 hi2 (hi3.union (hi4.union hi5)),
    setIntegral_union (disjoint_left.mpr fun r h1 h2 => by
      rcases h2 with h | h
      · linarith only [h1.2, h.1]
      · linarith only [h1.2, hcd, show d < r from h])
      hm45 hi3 (hi4.union hi5),
    setIntegral_union (disjoint_left.mpr fun (r : ℝ) (h1 : r ∈ Ioc c d) (h2 : r ∈ Ioi d) => not_lt_of_ge h1.2 h2)
      measurableSet_Ioi hi4 hi5]
  ring

private lemma mid_piece_integral_le {g : ℝ → ℝ} {ell K_mid M : ℝ} (hM_pos : 0 < M)
    (hi : IntegrableOn g (Ioc (Real.sqrt M) (Real.sqrt (2 * M))))
    (hbd : ∀ r ∈ Ioo (Real.sqrt M) (Real.sqrt (2 * M)), g r ≤ (3 + ell) * K_mid ^ 2 / M ^ 2 * r) :
    (∫ r in Ioc (Real.sqrt M) (Real.sqrt (2 * M)), g r) ≤ (3 + ell) * K_mid ^ 2 / (2 * M) := by
  have hsM_lt_s2M : Real.sqrt M < Real.sqrt (2 * M) := Real.sqrt_lt_sqrt hM_pos.le (by linarith only [hM_pos])
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
  calc ∫ r in Ioo (Real.sqrt M) (Real.sqrt (2 * M)), g r
      ≤ ∫ r in Ioo (Real.sqrt M) (Real.sqrt (2 * M)), (3 + ell) * K_mid ^ 2 / M ^ 2 * r :=
        setIntegral_mono_on (hi.congr_set_ae Ioo_ae_eq_Ioc)
          ((continuous_const.mul continuous_id).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self) measurableSet_Ioo hbd
    _ = (3 + ell) * K_mid ^ 2 / M ^ 2 * (∫ r in Real.sqrt M..Real.sqrt (2 * M), r) := by
        rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hsM_lt_s2M.le, intervalIntegral.integral_const_mul]
    _ = (3 + ell) * K_mid ^ 2 / (2 * M) := by
        rw [sqrt_interval_integral_id hM_pos, div_mul_div_comm,
          show M ^ 2 * 2 = (2 * M) * M by ring, mul_div_mul_right _ _ hM_pos.ne']

private lemma tail_piece_integral_le {g : ℝ → ℝ} {ell k_r M : ℝ} (hell : 0 < ell) (hM_pos : 0 < M)
    (hi : IntegrableOn g (Ioi (Real.sqrt (2 * M))))
    (hbd : ∀ r ∈ Ioi (Real.sqrt (2 * M)), g r ≤ r * ((3 + ell) * (2 * k_r) ^ 2 / (1 + r ^ 2) ^ 2)) :
    (∫ r in Ioi (Real.sqrt (2 * M)), g r) ≤ (3 + ell) * (2 * k_r) ^ 2 / (4 * M) := by
  let Ct := (3 + ell) * (2 * k_r) ^ 2
  have hCt_nn : 0 ≤ Ct := by dsimp only [Ct]; positivity
  calc ∫ r in Ioi (Real.sqrt (2 * M)), g r
      ≤ ∫ r in Ioi (Real.sqrt (2 * M)), r * (Ct / (1 + r ^ 2) ^ 2) :=
        setIntegral_mono_on hi
          ((integrableOn_r_div_one_add_sq_sq_m hCt_nn).mono_set
            (fun r hr => lt_trans (Real.sqrt_pos.mpr (by linarith only [hM_pos] : 0 < 2 * M)) hr))
          measurableSet_Ioi hbd
    _ = Ct / (2 * (1 + 2 * M)) := tail_integral_sqrt_eq hM_pos hCt_nn
    _ ≤ Ct / (4 * M) := div_le_div_of_nonneg_left hCt_nn (by linarith only [hM_pos]) (by linarith only [hM_pos])

/-! ### 4. Main theorem: `radInf ell k ≤ π * (radEnergy + ell * r₀^2 / 8)` -/

theorem radInf_le_of_C1_radial {ell : ℝ} (hell : 0 < ell) {k : ℕ} (hk : 0 < k)
    {r₀ r₁ : ℝ} (hr₀ : 0 < r₀) (h01 : r₀ < r₁)
    {f a vc uc : ℝ → ℝ}
    (hvc : ContinuousOn vc (Icc r₀ r₁)) (huc : ContinuousOn uc (Icc r₀ r₁))
    (hf_eq : ∀ r ∈ Icc r₀ r₁, f r = prim r₀ vc r)
    (ha_eq : ∀ r ∈ Icc r₀ r₁, a r = prim r₀ uc r)
    (hf0 : f r₀ = 0) (hf1 : f r₁ = 1) (ha0 : a r₀ = 0) (ha1 : a r₁ = (k : ℝ))
    (hf_bd : ∀ r ∈ Icc r₀ r₁, 0 ≤ f r ∧ f r ≤ 1)
    (ha_bd : ∀ r ∈ Icc r₀ r₁, 0 ≤ a r ∧ a r ≤ (k : ℝ)) :
    radInf ell (k : ℤ) ≤ Real.pi * (radEnergy ell (k : ℝ) r₀ r₁ vc uc + ell * r₀ ^ 2 / 8) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hfc : ContinuousOn f (Icc r₀ r₁) := by
    have h1 := prim_continuousOn h01.le (hvc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    exact h1.congr fun r hr => hf_eq r hr
  have hac : ContinuousOn a (Icc r₀ r₁) := by
    have h1 := prim_continuousOn h01.le (huc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    exact h1.congr fun r hr => ha_eq r hr
  have hf_d : ∀ r ∈ Ioo r₀ r₁, HasDerivAt f (vc r) r := fun r hr => by
    have hp : HasDerivAt (prim r₀ vc) (vc r) r :=
      intervalIntegral.integral_hasDerivAt_right
        ((hvc.mono (Icc_subset_Icc_right hr.2.le)).intervalIntegrable_of_Icc hr.1.le)
        ⟨Icc r₀ r₁, Icc_mem_nhds hr.1 hr.2, hvc.aestronglyMeasurable measurableSet_Icc⟩
        (hvc.continuousAt (Icc_mem_nhds hr.1 hr.2))
    exact hp.congr_of_eventuallyEq (by filter_upwards [Icc_mem_nhds hr.1 hr.2] with t ht; exact hf_eq t ht)
  have ha_d : ∀ r ∈ Ioo r₀ r₁, HasDerivAt a (uc r) r := fun r hr => by
    have hp : HasDerivAt (prim r₀ uc) (uc r) r :=
      intervalIntegral.integral_hasDerivAt_right
        ((huc.mono (Icc_subset_Icc_right hr.2.le)).intervalIntegrable_of_Icc hr.1.le)
        ⟨Icc r₀ r₁, Icc_mem_nhds hr.1 hr.2, huc.aestronglyMeasurable measurableSet_Icc⟩
        (huc.continuousAt (Icc_mem_nhds hr.1 hr.2))
    exact hp.congr_of_eventuallyEq (by filter_upwards [Icc_mem_nhds hr.1 hr.2] with t ht; exact ha_eq t ht)
  -- Extension functions `q0, p0` on `[0, ∞)`
  let s₀ : ℝ := r₀ ^ 2
  let s₁ : ℝ := r₁ ^ 2
  have hs₀_pos : 0 < s₀ := sq_pos_of_pos hr₀
  have hs01 : s₀ < s₁ := by dsimp [s₀, s₁]; nlinarith
  let wQ : ℝ → ℝ := fun s => (1 + s) ^ ((k : ℝ) / 2) * s ^ (-(k : ℝ) / 2)
  have hwQ_eq : ∀ s : ℝ, 0 < s → wQ s = (1 + s⁻¹) ^ ((k : ℝ) / 2) := fun s hs => by
    dsimp [wQ]; rw [show 1 + s⁻¹ = (1 + s) / s by field_simp [hs.ne']; ring,
      Real.div_rpow (by positivity) hs.le,
      show -(k : ℝ) / 2 = -((k : ℝ) / 2) by ring, Real.rpow_neg hs.le, ← div_eq_mul_inv]
  have hwQ_ge1 : ∀ s : ℝ, 0 < s → 1 ≤ wQ s := fun s hs => by
    rw [hwQ_eq s hs]; exact Real.one_le_rpow (by linarith [inv_pos.mpr hs]) (by positivity)
  have hwQ_rpow_inv : ∀ r : ℝ, 0 < r → (r ^ k * (1 + r ^ 2) ^ (-(k : ℝ) / 2)) * wQ (r ^ 2) = 1 := fun r hr => by
    dsimp [wQ]
    have hrp : (r ^ 2) ^ (-(k : ℝ) / 2) = (r ^ k)⁻¹ := by
      rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le, show ((2 : ℕ) : ℝ) * (-(k : ℝ) / 2) = -(k : ℝ) by push_cast; ring,
        Real.rpow_neg hr.le, Real.rpow_natCast]
    rw [hrp, mul_assoc (r ^ k), ← mul_assoc ((1 + r ^ 2) ^ (-(k : ℝ) / 2)),
      ← Real.rpow_add (by positivity : 0 < 1 + r ^ 2),
      show -(k : ℝ) / 2 + (k : ℝ) / 2 = 0 by ring, Real.rpow_zero, one_mul, mul_inv_cancel₀ (pow_ne_zero k hr.ne')]
  have hwQ_d : ∀ s : ℝ, 0 < s → HasDerivAt wQ (-(k : ℝ) / 2 * (1 + s⁻¹) ^ ((k : ℝ) / 2 - 1) * s⁻¹ ^ 2) s := fun s hs => by
    have h1 : HasDerivAt (fun t : ℝ => 1 + t⁻¹) (-s⁻¹ ^ 2) s := by
      simpa using (hasDerivAt_inv hs.ne').const_add 1
    have h2 : HasDerivAt (fun t : ℝ => (1 + t⁻¹) ^ ((k : ℝ) / 2))
        (((k : ℝ) / 2) * (1 + s⁻¹) ^ ((k : ℝ) / 2 - 1) * (-s⁻¹ ^ 2)) s :=
      (h1.rpow_const (Or.inl (by positivity : 1 + s⁻¹ ≠ 0))).congr_deriv (by ring)
    exact (h2.congr_deriv (by ring)).congr_of_eventuallyEq
      (by filter_upwards [lt_mem_nhds hs] with t ht; exact hwQ_eq t ht)
  let q0 : ℝ → ℝ := fun s =>
    if s ≤ s₀ then -1 else if s ≤ s₁ then f (Real.sqrt s) * wQ s - 1 else wQ s - 1
  let p0 : ℝ → ℝ := fun s =>
    if s ≤ s₀ then -(k : ℝ) else if s ≤ s₁ then a (Real.sqrt s) * (1 + s⁻¹) - (k : ℝ) else (k : ℝ) * s⁻¹
  -- Derivative formulas and Lipschitz bounds for `q0` and `p0`
  have hq0_bound : ∀ s : ℝ, 0 ≤ s → |q0 s| ≤ wQ (max s s₀) := fun s hs => by
    dsimp [q0]; split_ifs with h1 h2
    · rw [max_eq_right h1, abs_neg, abs_one]; exact hwQ_ge1 s₀ hs₀_pos
    · have hsp : 0 < s := lt_of_lt_of_le hs₀_pos (le_of_not_ge h1)
      have hsq : Real.sqrt s ∈ Icc r₀ r₁ :=
        ⟨by rw [← Real.sqrt_sq hr₀.le]; exact Real.sqrt_le_sqrt (le_of_not_ge h1),
         by rw [← Real.sqrt_sq (lt_trans hr₀ h01).le]; exact Real.sqrt_le_sqrt h2⟩
      have hf_m := hf_bd _ hsq; have hw1 := hwQ_ge1 s hsp
      rw [max_eq_left (le_of_not_ge h1)]
      exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    · have hsp : 0 < s := lt_trans (lt_trans hs₀_pos hs01) (lt_of_not_ge h2)
      have hw1 := hwQ_ge1 s hsp
      rw [max_eq_left (le_of_not_ge h1), abs_of_nonneg (by linarith)]; linarith
  let Bq : ℝ := wQ s₀
  let Bp : ℝ := (k : ℝ) * (1 + s₀⁻¹)
  have hBq_nn : 0 ≤ Bq := by dsimp [Bq]; linarith [hwQ_ge1 s₀ hs₀_pos]
  have hBp_nn : 0 ≤ Bp := by positivity
  have hq0_le_Bq : ∀ s : ℝ, 0 ≤ s → |q0 s| ≤ Bq := fun s hs =>
    (hq0_bound s hs).trans (by
      rw [hwQ_eq _ (lt_of_lt_of_le hs₀_pos (le_max_right s s₀))]
      dsimp only [Bq]; rw [hwQ_eq s₀ hs₀_pos]
      exact Real.rpow_le_rpow (by positivity) (by gcongr; exact le_max_right s s₀) (by positivity))
  have hp0_le_Bp : ∀ s : ℝ, 0 ≤ s → |p0 s| ≤ Bp := fun s hs => by
    dsimp [p0, Bp]; split_ifs with h1 h2
    · rw [abs_neg, abs_of_pos hk_pos]; nlinarith [inv_pos.mpr hs₀_pos]
    · have hsp : 0 < s := lt_of_lt_of_le hs₀_pos (le_of_not_ge h1)
      have hsq : Real.sqrt s ∈ Icc r₀ r₁ :=
        ⟨by rw [← Real.sqrt_sq hr₀.le]; exact Real.sqrt_le_sqrt (le_of_not_ge h1),
         by rw [← Real.sqrt_sq (lt_trans hr₀ h01).le]; exact Real.sqrt_le_sqrt h2⟩
      have ha_m := ha_bd _ hsq
      have hinv : s⁻¹ ≤ s₀⁻¹ := inv_anti₀ hs₀_pos (le_of_not_ge h1)
      exact abs_le.mpr ⟨by nlinarith [inv_pos.mpr hsp, inv_pos.mpr hs₀_pos], by nlinarith [inv_pos.mpr hsp]⟩
    · have hsp : 0 < s := lt_trans (lt_trans hs₀_pos hs01) (lt_of_not_ge h2)
      rw [abs_of_pos (by positivity)]
      have hinv : s⁻¹ ≤ s₀⁻¹ := inv_anti₀ hs₀_pos (le_trans hs01.le (le_of_not_ge h2))
      nlinarith
  -- Tail derivative constant `Cq` for `q0` on `[s₁, ∞)`
  let Cq : ℝ := (k : ℝ) / 2 * (1 + s₁⁻¹) ^ ((k : ℝ) / 2)
  have hCq_nn : 0 ≤ Cq := by positivity
  have hq0_tail_bd : ∀ s : ℝ, s₁ ≤ s → |q0 s| ≤ Cq * 2 / s := fun s hs => by
    have hsp : 0 < s := lt_of_lt_of_le (lt_trans hs₀_pos hs01) hs
    have hq_eq : q0 s = (1 + s⁻¹) ^ ((k : ℝ) / 2) - 1 := by
      dsimp [q0]; rw [← hwQ_eq s hsp, ite_eq_right (not_le_of_gt (lt_of_lt_of_le hs01 hs))]
      by_cases h : s ≤ s₁
      · have he : s = s₁ := le_antisymm h hs; subst he
        rw [ite_eq_left le_rfl, show Real.sqrt s₁ = r₁ from Real.sqrt_sq (lt_trans hr₀ h01).le, hf1, one_mul]
      · rw [ite_eq_right h]
    rw [hq_eq, abs_of_nonneg (by linarith [Real.one_le_rpow (by linarith [inv_pos.mpr hsp] : 1 ≤ 1 + s⁻¹) (by positivity : 0 ≤ (k : ℝ) / 2)])]
    -- MVT on `[0, s⁻¹]` for `t ↦ (1 + t)^{k/2}`!
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t : ℝ => (1 + t) ^ ((k : ℝ) / 2))
      (f' := fun t : ℝ => (k : ℝ) / 2 * (1 + t) ^ ((k : ℝ) / 2 - 1))
      (s := Icc 0 s₁⁻¹) (C := Cq)
      (fun t ht => (((hasDerivAt_id t).const_add 1).rpow_const (Or.inl (by linarith [ht.1] : 1 + t ≠ 0))
        |>.congr_deriv (by dsimp only [id_eq]; ring)).hasDerivWithinAt)
      (fun t ht => by
        rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith [ht.1]) _))]
        have h1 : (1 + t) ^ ((k : ℝ) / 2 - 1) ≤ (1 + s₁⁻¹) ^ ((k : ℝ) / 2) := by
          calc (1 + t) ^ ((k : ℝ) / 2 - 1)
              ≤ (1 + t) ^ ((k : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le (by linarith [ht.1]) (by linarith)
            _ ≤ (1 + s₁⁻¹) ^ ((k : ℝ) / 2) := Real.rpow_le_rpow (by linarith [ht.1]) (by linarith [ht.2]) (by positivity)
        dsimp [Cq]; gcongr)
      (convex_Icc 0 s₁⁻¹) ⟨le_rfl, by positivity⟩ ⟨by positivity, inv_anti₀ (lt_trans hs₀_pos hs01) hs⟩
    simp only [add_zero, Real.one_rpow, Real.norm_eq_abs, sub_zero, abs_of_pos (inv_pos.mpr hsp)] at hmvt
    rw [abs_of_nonneg (by linarith [Real.one_le_rpow (by linarith [inv_pos.mpr hsp] : 1 ≤ 1 + s⁻¹) (by positivity : 0 ≤ (k : ℝ) / 2)])] at hmvt
    calc (1 + s⁻¹) ^ ((k : ℝ) / 2) - 1 ≤ Cq * s⁻¹ := hmvt
      _ ≤ Cq * 2 / s := by rw [← div_eq_mul_inv]; gcongr; linarith
  -- Global Lipschitz constant `L₀` for `q0` and `p0` on `[0, ∞)`
  obtain ⟨Bvc, hBvc⟩ := isCompact_Icc.exists_bound_of_continuousOn hvc
  obtain ⟨Buc, hBuc⟩ := isCompact_Icc.exists_bound_of_continuousOn huc
  let Cq0 : ℝ := (k : ℝ) / 2 * (1 + s₀⁻¹) ^ ((k : ℝ) / 2)
  let Lvc : ℝ := max Bvc 0
  let Luc : ℝ := max Buc 0
  let Lq2 : ℝ := Lvc / (2 * r₀) * Bq + Cq0 / s₀ ^ 2
  let Lp2 : ℝ := Luc / (2 * r₀) * (1 + s₀⁻¹) + (k : ℝ) / s₀ ^ 2
  let Lq3 : ℝ := Cq0 / s₁ ^ 2
  let Lp3 : ℝ := (k : ℝ) / s₁ ^ 2
  let L₀ : ℝ := max (max Lq2 Lq3) (max Lp2 Lp3)
  have hL₀_nn : 0 ≤ L₀ := by positivity
  have hq0_d_oo : ∀ s ∈ Ioo s₀ s₁,
      HasDerivAt q0 (vc (Real.sqrt s) / (2 * Real.sqrt s) * wQ s +
        f (Real.sqrt s) * (-(k : ℝ) / 2 * (1 + s⁻¹) ^ ((k : ℝ) / 2 - 1) * s⁻¹ ^ 2)) s := fun s hs => by
    have hsp : 0 < s := lt_trans hs₀_pos hs.1
    have hsq_oo : Real.sqrt s ∈ Ioo r₀ r₁ :=
      ⟨by rw [← Real.sqrt_sq hr₀.le]; exact Real.sqrt_lt_sqrt hs₀_pos.le hs.1,
       by rw [← Real.sqrt_sq (lt_trans hr₀ h01).le]; exact Real.sqrt_lt_sqrt hsp.le hs.2⟩
    have hfs_d := (hf_d _ hsq_oo).comp s (Real.hasDerivAt_sqrt hsp.ne')
    refine (((hfs_d.mul (hwQ_d s hsp)).sub_const 1).congr_deriv (by dsimp only [Function.comp_def]; ring)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
    dsimp [q0]; rw [ite_eq_right (not_le_of_gt ht.1), ite_eq_left ht.2.le]
  have hq0_d_gt : ∀ s : ℝ, s₁ < s →
      HasDerivAt q0 (-(k : ℝ) / 2 * (1 + s⁻¹) ^ ((k : ℝ) / 2 - 1) * s⁻¹ ^ 2) s := fun s hs => by
    have hsp : 0 < s := lt_trans (lt_trans hs₀_pos hs01) hs
    exact ((hwQ_d s hsp).sub_const 1).congr_of_eventuallyEq
      (by filter_upwards [lt_mem_nhds hs] with t ht
          dsimp [q0]; rw [ite_eq_right (not_le_of_gt (lt_trans hs01 ht)), ite_eq_right (not_le_of_gt ht)])
  have hp0_d_oo : ∀ s ∈ Ioo s₀ s₁,
      HasDerivAt p0 (uc (Real.sqrt s) / (2 * Real.sqrt s) * (1 + s⁻¹) - a (Real.sqrt s) * s⁻¹ ^ 2) s := fun s hs => by
    have hsp : 0 < s := lt_trans hs₀_pos hs.1
    have hsq_oo : Real.sqrt s ∈ Ioo r₀ r₁ :=
      ⟨by rw [← Real.sqrt_sq hr₀.le]; exact Real.sqrt_lt_sqrt hs₀_pos.le hs.1,
       by rw [← Real.sqrt_sq (lt_trans hr₀ h01).le]; exact Real.sqrt_lt_sqrt hsp.le hs.2⟩
    have has_d := (ha_d _ hsq_oo).comp s (Real.hasDerivAt_sqrt hsp.ne')
    have hinv_d : HasDerivAt (fun t : ℝ => 1 + t⁻¹) (-s⁻¹ ^ 2) s := by simpa using (hasDerivAt_inv hsp.ne').const_add 1
    refine (((has_d.mul hinv_d).sub_const (k : ℝ)).congr_deriv (by dsimp only [Function.comp_def]; ring)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
    dsimp [p0]; rw [ite_eq_right (not_le_of_gt ht.1), ite_eq_left ht.2.le]
  have hp0_d_gt : ∀ s : ℝ, s₁ < s → HasDerivAt p0 (-(k : ℝ) * s⁻¹ ^ 2) s := fun s hs => by
    have hsp : 0 < s := lt_trans (lt_trans hs₀_pos hs01) hs
    exact (((hasDerivAt_inv hsp.ne').const_mul (k : ℝ)).congr_deriv (by ring)).congr_of_eventuallyEq
      (by filter_upwards [lt_mem_nhds hs] with t ht
          dsimp [p0]; rw [ite_eq_right (not_le_of_gt (lt_trans hs01 ht)), ite_eq_right (not_le_of_gt ht)])
  have hmvt_piece : ∀ {φ φ' : ℝ → ℝ} {u v K : ℝ}, u ≤ v → ContinuousOn φ (Icc u v) →
      (∀ t ∈ Ioo u v, HasDerivAt φ (φ' t) t) → (∀ t ∈ Ioo u v, |φ' t| ≤ K) → 0 ≤ K →
      ∀ x ∈ Icc u v, ∀ y ∈ Icc u v, |φ x - φ y| ≤ K * |x - y| := by
    intro φ φ' u v K huv hcont hd hbd hK x hx y hy
    have hstep : ∀ a b : ℝ, a ∈ Icc u v → b ∈ Icc u v → a ≤ b → |φ b - φ a| ≤ K * (b - a) := fun a b ha hb hab => by
      by_cases he : a = b
      · subst he; simp
      · have hlt : a < b := lt_of_le_of_ne hab he
        obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope φ φ' hlt (hcont.mono (Icc_subset_Icc ha.1 hb.2))
          (fun t ht => hd t ⟨lt_of_le_of_lt ha.1 ht.1, lt_of_lt_of_le ht.2 hb.2⟩)
        have hc_bd := hbd c ⟨lt_of_le_of_lt ha.1 hc.1, lt_of_lt_of_le hc.2 hb.2⟩
        rw [hce, abs_div, abs_of_pos (sub_pos.mpr hlt), div_le_iff₀ (sub_pos.mpr hlt)] at hc_bd
        exact hc_bd
    rcases le_total x y with h | h
    · rw [abs_sub_comm (φ x), abs_sub_comm x, abs_of_nonneg (sub_nonneg.mpr h)]; exact hstep x y hx hy h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]; exact hstep y x hy hx h
  have hpw_bd : ∀ s : ℝ, s₀ ≤ s → (k : ℝ) / 2 * (1 + s⁻¹) ^ ((k : ℝ) / 2 - 1) * s⁻¹ ^ 2 ≤ Cq0 / s ^ 2 := fun s hs => by
    have hsp : 0 < s := lt_of_lt_of_le hs₀_pos hs
    have h1 : (1 + s⁻¹) ^ ((k : ℝ) / 2 - 1) ≤ (1 + s₀⁻¹) ^ ((k : ℝ) / 2) :=
      (Real.rpow_le_rpow_of_exponent_le (by linarith [inv_pos.mpr hsp]) (by linarith)).trans
        (Real.rpow_le_rpow (by positivity) (by gcongr) (by positivity))
    calc (k : ℝ) / 2 * (1 + s⁻¹) ^ ((k : ℝ) / 2 - 1) * s⁻¹ ^ 2
        ≤ Cq0 * s⁻¹ ^ 2 := by dsimp [Cq0]; gcongr
      _ = Cq0 / s ^ 2 := by rw [inv_pow, div_eq_mul_inv]
  have hq0_c2 : ContinuousOn q0 (Icc s₀ s₁) := by
    have hsq_m : ∀ t ∈ Icc s₀ s₁, Real.sqrt t ∈ Icc r₀ r₁ := fun t ht =>
      ⟨by rw [← Real.sqrt_sq hr₀.le]; exact Real.sqrt_le_sqrt ht.1,
       by rw [← Real.sqrt_sq (lt_trans hr₀ h01).le]; exact Real.sqrt_le_sqrt ht.2⟩
    have hinv_c2 : ContinuousOn (fun t : ℝ => 1 + t⁻¹) (Icc s₀ s₁) :=
      continuousOn_const.add (continuousOn_inv₀.mono fun (t : ℝ) (ht : t ∈ Icc s₀ s₁) => (lt_of_lt_of_le hs₀_pos ht.1).ne')
    have hwQ_c2 : ContinuousOn wQ (Icc s₀ s₁) :=
      (hinv_c2.rpow_const fun (t : ℝ) (ht : t ∈ Icc s₀ s₁) =>
        Or.inl (ne_of_gt (add_pos one_pos (inv_pos.mpr (lt_of_lt_of_le hs₀_pos ht.1))))).congr
        fun (t : ℝ) (ht : t ∈ Icc s₀ s₁) => hwQ_eq t (lt_of_lt_of_le hs₀_pos ht.1)
    have hc_mid : ContinuousOn (fun t => f (Real.sqrt t) * wQ t - 1) (Icc s₀ s₁) :=
      ((hfc.comp Real.continuous_sqrt.continuousOn hsq_m).mul hwQ_c2).sub continuousOn_const
    exact hc_mid.congr fun t ht => by
      dsimp [q0]; by_cases h : t ≤ s₀
      · have he : t = s₀ := le_antisymm h ht.1; subst he
        rw [ite_eq_left le_rfl, show Real.sqrt s₀ = r₀ from Real.sqrt_sq hr₀.le, hf0, zero_mul, zero_sub]
      · rw [ite_eq_right h, ite_eq_left ht.2]
  have hq0_c3 : ContinuousOn q0 (Ici s₁) := by
    have hinv_c3 : ContinuousOn (fun t : ℝ => 1 + t⁻¹) (Ici s₁) :=
      continuousOn_const.add (continuousOn_inv₀.mono fun (t : ℝ) (ht : t ∈ Ici s₁) =>
        (lt_of_lt_of_le (lt_trans hs₀_pos hs01) ht).ne')
    have hwQ_c3 : ContinuousOn wQ (Ici s₁) :=
      (hinv_c3.rpow_const fun (t : ℝ) (ht : t ∈ Ici s₁) =>
        Or.inl (ne_of_gt (add_pos one_pos (inv_pos.mpr (lt_of_lt_of_le (lt_trans hs₀_pos hs01) ht))))).congr
        fun (t : ℝ) (ht : t ∈ Ici s₁) => hwQ_eq t (lt_of_lt_of_le (lt_trans hs₀_pos hs01) ht)
    have hc_hi : ContinuousOn (fun t => wQ t - 1) (Ici s₁) := hwQ_c3.sub continuousOn_const
    exact hc_hi.congr fun t ht => by
      dsimp [q0]; rw [ite_eq_right (not_le_of_gt (lt_of_lt_of_le hs01 ht))]
      by_cases h : t ≤ s₁
      · have he : t = s₁ := le_antisymm h ht; subst he
        rw [ite_eq_left le_rfl, show Real.sqrt s₁ = r₁ from Real.sqrt_sq (lt_trans hr₀ h01).le, hf1, one_mul]
      · rw [ite_eq_right h]
  have hp0_c2 : ContinuousOn p0 (Icc s₀ s₁) := by
    have hsq_m : ∀ t ∈ Icc s₀ s₁, Real.sqrt t ∈ Icc r₀ r₁ := fun t ht =>
      ⟨by rw [← Real.sqrt_sq hr₀.le]; exact Real.sqrt_le_sqrt ht.1,
       by rw [← Real.sqrt_sq (lt_trans hr₀ h01).le]; exact Real.sqrt_le_sqrt ht.2⟩
    have hc_mid : ContinuousOn (fun t => a (Real.sqrt t) * (1 + t⁻¹) - (k : ℝ)) (Icc s₀ s₁) :=
      ((hac.comp Real.continuous_sqrt.continuousOn hsq_m).mul
        (continuousOn_const.add (continuousOn_inv₀.mono fun (t : ℝ) (ht : t ∈ Icc s₀ s₁) =>
          (lt_of_lt_of_le hs₀_pos ht.1).ne'))).sub continuousOn_const
    exact hc_mid.congr fun t ht => by
      dsimp [p0]; by_cases h : t ≤ s₀
      · have he : t = s₀ := le_antisymm h ht.1; subst he
        rw [ite_eq_left le_rfl, show Real.sqrt s₀ = r₀ from Real.sqrt_sq hr₀.le, ha0, zero_mul, zero_sub]
      · rw [ite_eq_right h, ite_eq_left ht.2]
  have hp0_c3 : ContinuousOn p0 (Ici s₁) := by
    have hc_hi : ContinuousOn (fun t => (k : ℝ) * t⁻¹) (Ici s₁) :=
      continuousOn_const.mul (continuousOn_inv₀.mono fun (t : ℝ) (ht : t ∈ Ici s₁) =>
        (lt_of_lt_of_le (lt_trans hs₀_pos hs01) ht).ne')
    exact hc_hi.congr fun t ht => by
      dsimp [p0]; rw [ite_eq_right (not_le_of_gt (lt_of_lt_of_le hs01 ht))]
      by_cases h : t ≤ s₁
      · have he : t = s₁ := le_antisymm h ht; subst he
        rw [ite_eq_left le_rfl, show Real.sqrt s₁ = r₁ from Real.sqrt_sq (lt_trans hr₀ h01).le, ha1]; ring
      · rw [ite_eq_right h]
  have hq0_lip : ∀ x y : ℝ, |q0 (|x|) - q0 (|y|)| ≤ L₀ * |x - y| := by
    refine lip_abs_of_three_pieces hs₀_pos.le hs01.le hL₀_nn ?_ ?_ ?_
    · intro x hx y hy; dsimp [q0]; rw [ite_eq_left hx.2, ite_eq_left hy.2, sub_self, abs_zero]; positivity
    · exact hmvt_piece hs01.le hq0_c2 hq0_d_oo (fun s hs => by
        have hsp : 0 < s := lt_trans hs₀_pos hs.1
        have hsq_m : Real.sqrt s ∈ Icc r₀ r₁ :=
          ⟨by rw [← Real.sqrt_sq hr₀.le]; exact Real.sqrt_le_sqrt hs.1.le,
           by rw [← Real.sqrt_sq (lt_trans hr₀ h01).le]; exact Real.sqrt_le_sqrt hs.2.le⟩
        have hvc_s : |vc (Real.sqrt s)| ≤ Lvc := by
          have := (hBvc _ hsq_m).trans (le_max_left Bvc 0)
          rwa [Real.norm_eq_abs] at this
        have hw_le : wQ s ≤ Bq := by
          rw [hwQ_eq s hsp]; dsimp [Bq]; rw [hwQ_eq s₀ hs₀_pos]
          exact Real.rpow_le_rpow (by positivity) (by gcongr; exact hs.1.le) (by positivity)
        have hf_m := hf_bd _ hsq_m
        have ht1 : |vc (Real.sqrt s) / (2 * Real.sqrt s) * wQ s| ≤ Lvc / (2 * r₀) * Bq := by
          rw [abs_mul, abs_div, abs_of_pos (mul_pos two_pos (Real.sqrt_pos.mpr hsp)),
              abs_of_pos (lt_of_lt_of_le one_pos (hwQ_ge1 s hsp))]
          have h1 : |vc (Real.sqrt s)| / (2 * Real.sqrt s) ≤ Lvc / (2 * r₀) :=
            div_le_div₀ (le_max_right _ _) hvc_s (mul_pos two_pos hr₀) (by linarith only [hsq_m.1])
          exact mul_le_mul h1 hw_le (by linarith only [hwQ_ge1 s hsp]) (by positivity)
        have ht2 : |f (Real.sqrt s) * (-(k : ℝ) / 2 * (1 + s⁻¹) ^ ((k : ℝ) / 2 - 1) * s⁻¹ ^ 2)| ≤ Cq0 / s₀ ^ 2 := by
          have : 0 ≤ (k : ℝ) / 2 * (1 + s⁻¹) ^ ((k : ℝ) / 2 - 1) * s⁻¹ ^ 2 := by positivity
          rw [abs_mul, abs_of_nonneg hf_m.1, show -(k : ℝ) / 2 * (1 + s⁻¹) ^ ((k : ℝ) / 2 - 1) * s⁻¹ ^ 2 =
            -((k : ℝ) / 2 * (1 + s⁻¹) ^ ((k : ℝ) / 2 - 1) * s⁻¹ ^ 2) by ring, abs_neg, abs_of_nonneg this]
          calc f (Real.sqrt s) * ((k : ℝ) / 2 * (1 + s⁻¹) ^ ((k : ℝ) / 2 - 1) * s⁻¹ ^ 2)
              ≤ 1 * (Cq0 / s ^ 2) := mul_le_mul hf_m.2 (hpw_bd s hs.1.le) this zero_le_one
            _ ≤ Cq0 / s₀ ^ 2 := by rw [one_mul]; exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith [hs.1])
        exact (abs_add_le _ _).trans (by dsimp [L₀, Lq2]; linarith [le_max_left Lq2 Lq3, le_max_left (max Lq2 Lq3) (max Lp2 Lp3)])) hL₀_nn
    · intro x hx y hy
      exact hmvt_piece min_le_max
        (hq0_c3.mono (fun t ht => le_trans (le_min hx hy) ht.1))
        (fun s hs => hq0_d_gt s (lt_of_le_of_lt (le_min hx hy) hs.1))
        (fun s hs => by
          have hgt : s₁ ≤ s := le_trans (le_min hx hy) hs.1.le
          have hsp : 0 < s := lt_of_lt_of_le (lt_trans hs₀_pos hs01) hgt
          have hpw_nn : 0 ≤ (k : ℝ) / 2 * (1 + s⁻¹) ^ ((k : ℝ) / 2 - 1) * s⁻¹ ^ 2 :=
            mul_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg k) two_pos.le)
              (Real.rpow_nonneg (add_nonneg zero_le_one (inv_nonneg.mpr hsp.le)) _)) (sq_nonneg _)
          rw [show -(k : ℝ) / 2 * (1 + s⁻¹) ^ ((k : ℝ) / 2 - 1) * s⁻¹ ^ 2 =
            -((k : ℝ) / 2 * (1 + s⁻¹) ^ ((k : ℝ) / 2 - 1) * s⁻¹ ^ 2) by ring, abs_neg,
            abs_of_nonneg hpw_nn]
          exact (hpw_bd s (hs01.le.trans hgt)).trans
            ((div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos (lt_trans hs₀_pos hs01))
              (by nlinarith only [hgt, lt_trans hs₀_pos hs01])).trans
              (le_trans (le_max_right Lq2 Lq3) (le_max_left _ _))))
        hL₀_nn x ⟨min_le_left _ _, le_max_left _ _⟩ y ⟨min_le_right _ _, le_max_right _ _⟩
  have hp0_lip : ∀ x y : ℝ, |p0 (|x|) - p0 (|y|)| ≤ L₀ * |x - y| := by
    refine lip_abs_of_three_pieces hs₀_pos.le hs01.le hL₀_nn ?_ ?_ ?_
    · intro x hx y hy; dsimp [p0]; rw [ite_eq_left hx.2, ite_eq_left hy.2, sub_self, abs_zero]; positivity
    · exact hmvt_piece hs01.le hp0_c2 hp0_d_oo (fun s hs => by
        have hsp : 0 < s := lt_trans hs₀_pos hs.1
        have hsq_m : Real.sqrt s ∈ Icc r₀ r₁ :=
          ⟨by rw [← Real.sqrt_sq hr₀.le]; exact Real.sqrt_le_sqrt hs.1.le,
           by rw [← Real.sqrt_sq (lt_trans hr₀ h01).le]; exact Real.sqrt_le_sqrt hs.2.le⟩
        have huc_s : |uc (Real.sqrt s)| ≤ Luc := by
          have := (hBuc _ hsq_m).trans (le_max_left Buc 0)
          rwa [Real.norm_eq_abs] at this
        have ha_m := ha_bd _ hsq_m
        have hinv : s⁻¹ ≤ s₀⁻¹ := inv_anti₀ hs₀_pos hs.1.le
        have ht1 : |uc (Real.sqrt s) / (2 * Real.sqrt s) * (1 + s⁻¹)| ≤ Luc / (2 * r₀) * (1 + s₀⁻¹) := by
          rw [abs_mul, abs_div, abs_of_pos (mul_pos two_pos (Real.sqrt_pos.mpr hsp)),
              abs_of_pos (add_pos one_pos (inv_pos.mpr hsp))]
          have h1 : |uc (Real.sqrt s)| / (2 * Real.sqrt s) ≤ Luc / (2 * r₀) :=
            div_le_div₀ (le_max_right _ _) huc_s (mul_pos two_pos hr₀) (by linarith only [hsq_m.1])
          exact mul_le_mul h1 (by linarith only [hinv]) (by positivity) (by positivity)
        have ht2 : |a (Real.sqrt s) * s⁻¹ ^ 2| ≤ (k : ℝ) / s₀ ^ 2 := by
          rw [abs_mul, abs_of_nonneg ha_m.1, abs_of_nonneg (sq_nonneg _), inv_pow, ← div_eq_mul_inv]
          exact div_le_div₀ hk_pos.le ha_m.2 (by positivity) (by nlinarith [hs.1])
        exact (abs_sub _ _).trans (by dsimp [L₀, Lp2]; linarith [le_max_left Lp2 Lp3, le_max_right (max Lq2 Lq3) (max Lp2 Lp3)])) hL₀_nn
    · intro x hx y hy
      exact hmvt_piece min_le_max (hp0_c3.mono (fun t ht => le_trans (le_min hx hy) ht.1))
        (fun s hs => hp0_d_gt s (lt_of_le_of_lt (le_min hx hy) hs.1))
        (fun s hs => by
          have hgt : s₁ ≤ s := le_trans (le_min hx hy) hs.1.le
          have hs1_p : 0 < s₁ := lt_trans hs₀_pos hs01
          rw [show -(k : ℝ) * s⁻¹ ^ 2 = -((k : ℝ) / s ^ 2) by rw [inv_pow]; ring, abs_neg,
            abs_of_nonneg (div_nonneg hk_pos.le (sq_nonneg s))]
          exact (div_le_div_of_nonneg_left hk_pos.le (sq_pos_of_pos hs1_p) (by nlinarith only [hgt, hs1_p])).trans
            (le_trans (le_max_right Lp2 Lp3) (le_max_right _ _)))
        hL₀_nn x ⟨min_le_left _ _, le_max_left _ _⟩ y ⟨min_le_right _ _, le_max_right _ _⟩
  -- For any `M ≥ max (s₁ + 1) 1`, cutoff `qM = q0 |·| * chiCut M |·|` and `pM = p0 |·| * chiCut M |·|`
  let K_mid : ℝ := 8 * (k : ℝ) + 4 * (k : ℝ) * Cq + 4 * Cq0 + 12 * Cq + 4 * Cq ^ 2 + 1
  let K_M : ℝ := (3 + ell) * (K_mid ^ 2 + (2 * (k : ℝ)) ^ 2)
  have hM_bound : ∀ M : ℝ, max (s₁ + 1) 1 ≤ M →
      radInf ell (k : ℤ) ≤ Real.pi * (radEnergy ell (k : ℝ) r₀ r₁ vc uc + ell * r₀ ^ 2 / 8 + K_M / M) := by
    intro M hM_ge
    have hM_s1 : s₁ + 1 ≤ M := le_trans (le_max_left _ _) hM_ge
    have hM_1 : 1 ≤ M := le_trans (le_max_right _ _) hM_ge
    have hM_pos : 0 < M := by linarith
    let qM : ℝ → ℝ := fun s => q0 |s| * chiCut M |s|
    let pM : ℝ → ℝ := fun s => p0 |s| * chiCut M |s|
    let B : ℝ := max Bq Bp
    let L : ℝ := max (L₀ + Bq) (L₀ + Bp)
    have hB_nn : 0 ≤ B := le_trans hBq_nn (le_max_left _ _)
    have hL_nn : 0 ≤ L := le_trans (by positivity) (le_max_left _ _)
    have hqM_supp : ∀ t : ℝ, 2 * M < |t| → qM t = 0 := fun t ht => by dsimp [qM]; rw [chiCut_of_ge hM_pos ht.le, mul_zero]
    have hpM_supp : ∀ t : ℝ, 2 * M < |t| → pM t = 0 := fun t ht => by dsimp [pM]; rw [chiCut_of_ge hM_pos ht.le, mul_zero]
    have hqM_bd : ∀ t : ℝ, |qM t| ≤ B := fun t => by
      dsimp [qM]; rw [abs_mul, abs_of_nonneg (chiCut_bounds M |t|).1]
      exact (mul_le_of_le_one_right (abs_nonneg _) (chiCut_bounds M |t|).2).trans ((hq0_le_Bq |t| (abs_nonneg t)).trans (le_max_left _ _))
    have hpM_bd : ∀ t : ℝ, |pM t| ≤ B := fun t => by
      dsimp [pM]; rw [abs_mul, abs_of_nonneg (chiCut_bounds M |t|).1]
      exact (mul_le_of_le_one_right (abs_nonneg _) (chiCut_bounds M |t|).2).trans ((hp0_le_Bp |t| (abs_nonneg t)).trans (le_max_right _ _))
    have hqM_lip : ∀ x y : ℝ, |qM x - qM y| ≤ L * |x - y| := fun x y => by
      dsimp [qM]
      have h1 : |q0 (|x|) * chiCut M (|x|) - q0 (|y|) * chiCut M (|y|)| ≤
          |q0 (|x|) - q0 (|y|)| * chiCut M (|x|) + |q0 (|y|)| * |chiCut M (|x|) - chiCut M (|y|)| := by
        rw [show q0 (|x|) * chiCut M (|x|) - q0 (|y|) * chiCut M (|y|) =
          (q0 (|x|) - q0 (|y|)) * chiCut M (|x|) + q0 (|y|) * (chiCut M (|x|) - chiCut M (|y|)) by ring]
        exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg (chiCut_bounds M (|x|)).1])
      have h2 := mul_le_mul (hq0_lip x y) (chiCut_bounds M (|x|)).2 (chiCut_bounds M (|x|)).1 (by positivity)
      have h3 : |q0 (|y|)| * |chiCut M (|x|) - chiCut M (|y|)| ≤ Bq * |x - y| :=
        mul_le_mul (hq0_le_Bq (|y|) (abs_nonneg y))
          ((chiCut_lip hM_pos (|x|) (|y|)).trans ((mul_le_of_le_one_left (abs_nonneg _) (div_le_one_of_le₀ hM_1 hM_pos.le)).trans (abs_abs_sub_abs_le_abs_sub x y)))
          (abs_nonneg _) hBq_nn
      exact (h1.trans (by linarith)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
    have hpM_lip : ∀ x y : ℝ, |pM x - pM y| ≤ L * |x - y| := fun x y => by
      dsimp [pM]
      have h1 : |p0 (|x|) * chiCut M (|x|) - p0 (|y|) * chiCut M (|y|)| ≤
          |p0 (|x|) - p0 (|y|)| * chiCut M (|x|) + |p0 (|y|)| * |chiCut M (|x|) - chiCut M (|y|)| := by
        rw [show p0 (|x|) * chiCut M (|x|) - p0 (|y|) * chiCut M (|y|) =
          (p0 (|x|) - p0 (|y|)) * chiCut M (|x|) + p0 (|y|) * (chiCut M (|x|) - chiCut M (|y|)) by ring]
        exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg (chiCut_bounds M (|x|)).1])
      have h2 := mul_le_mul (hp0_lip x y) (chiCut_bounds M (|x|)).2 (chiCut_bounds M (|x|)).1 (by positivity)
      have h3 : |p0 (|y|)| * |chiCut M (|x|) - chiCut M (|y|)| ≤ Bp * |x - y| :=
        mul_le_mul (hp0_le_Bp (|y|) (abs_nonneg y))
          ((chiCut_lip hM_pos (|x|) (|y|)).trans ((mul_le_of_le_one_left (abs_nonneg _) (div_le_one_of_le₀ hM_1 hM_pos.le)).trans (abs_abs_sub_abs_le_abs_sub x y)))
          (abs_nonneg _) hBp_nn
      exact (h1.trans (by linarith)).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
    have hqM_c : Continuous qM :=
      (LipschitzWith.of_dist_le_mul (K := Real.toNNReal L) fun x y => by
        simpa [Real.dist_eq, Real.coe_toNNReal L hL_nn] using hqM_lip x y).continuous
    have hpM_c : Continuous pM :=
      (LipschitzWith.of_dist_le_mul (K := Real.toNNReal L) fun x y => by
        simpa [Real.dist_eq, Real.coe_toNNReal L hL_nn] using hpM_lip x y).continuous
    -- Limiting radial density `gLim r` on `Ioi 0`
    let fM : ℝ → ℝ := fun r => r ^ k * (1 + r ^ 2) ^ (-(k : ℝ) / 2) * (1 + qM (r ^ 2))
    let aM : ℝ → ℝ := fun r => r ^ 2 * ((k : ℝ) + pM (r ^ 2)) / (1 + r ^ 2)
    let dfM : ℝ → ℝ := fun r => deriv fM r
    let daM : ℝ → ℝ := fun r => deriv aM r
    let gLim : ℝ → ℝ := fun r => radDens ell (k : ℝ) r (fM r) (dfM r) (aM r) (daM r)
    -- Differentiability of `qM, pM` at every `s = r^2` with `r > 0` and `r ∉ {r₀, r₁, √M, √(2M)}`
    have hbad_null : volume ({r₀, r₁, Real.sqrt M, Real.sqrt (2 * M)} : Set ℝ) = 0 :=
      (Set.toFinite _).measure_zero _
    have hdiff_ae : ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))),
        (∃ dq dp : ℝ, HasDerivAt qM dq (r ^ 2) ∧ HasDerivAt pM dp (r ^ 2)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi,
        ae_restrict_of_ae (show ∀ᵐ r : ℝ, r ∉ ({r₀, r₁, Real.sqrt M, Real.sqrt (2 * M)} : Set ℝ) by
          rw [ae_iff]; push Not; exact hbad_null)] with r (hr : 0 < r) hnb
      simp only [mem_insert_iff, mem_singleton_iff, not_or] at hnb
      obtain ⟨h0ne, h1ne, hMne, h2Mne⟩ := hnb
      set s : ℝ := r ^ 2
      have hsp : 0 < s := sq_pos_of_pos hr
      have hs0ne : s ≠ s₀ := fun h => h0ne (by dsimp only [s, s₀] at h; nlinarith only [hr, hr₀, h])
      have hs1ne : s ≠ s₁ := fun h => h1ne (by dsimp only [s, s₁] at h; nlinarith only [hr, hr₀, h01, h])
      have hsMne : s ≠ M := fun h => hMne (by rw [← h, Real.sqrt_sq hr.le])
      have hs2Mne : s ≠ 2 * M := fun h => h2Mne (by rw [← h, Real.sqrt_sq hr.le])
      have hq0_d : ∃ dq0 : ℝ, HasDerivAt (fun t => q0 |t|) dq0 s := by
        rcases lt_or_gt_of_ne hs0ne with hlt | hgt
        · exact ⟨0, (hasDerivAt_const s (-1 : ℝ)).congr_of_eventuallyEq
            (by filter_upwards [Ioo_mem_nhds hsp hlt] with t ht
                dsimp [q0]; rw [abs_of_pos ht.1, ite_eq_left ht.2.le])⟩
        · rcases lt_or_gt_of_ne hs1ne with hlt1 | hgt1
          · exact ⟨_, ((hq0_d_oo s ⟨hgt, hlt1⟩).congr_of_eventuallyEq
              (by filter_upwards [lt_mem_nhds hsp] with t ht; rw [abs_of_pos ht]))⟩
          · exact ⟨_, ((hq0_d_gt s hgt1).congr_of_eventuallyEq
              (by filter_upwards [lt_mem_nhds hsp] with t ht; rw [abs_of_pos ht]))⟩
      have hp0_d : ∃ dp0 : ℝ, HasDerivAt (fun t => p0 |t|) dp0 s := by
        rcases lt_or_gt_of_ne hs0ne with hlt | hgt
        · exact ⟨0, (hasDerivAt_const s (-(k : ℝ))).congr_of_eventuallyEq
            (by filter_upwards [Ioo_mem_nhds hsp hlt] with t ht
                dsimp [p0]; rw [abs_of_pos ht.1, ite_eq_left ht.2.le])⟩
        · rcases lt_or_gt_of_ne hs1ne with hlt1 | hgt1
          · exact ⟨_, ((hp0_d_oo s ⟨hgt, hlt1⟩).congr_of_eventuallyEq
              (by filter_upwards [lt_mem_nhds hsp] with t ht; rw [abs_of_pos ht]))⟩
          · exact ⟨_, ((hp0_d_gt s hgt1).congr_of_eventuallyEq
              (by filter_upwards [lt_mem_nhds hsp] with t ht; rw [abs_of_pos ht]))⟩
      have hchi_d : ∃ dc : ℝ, HasDerivAt (fun t => chiCut M |t|) dc s := by
        rcases lt_or_gt_of_ne hsMne with hlt | hgt
        · exact ⟨0, (chiCut_hasDerivAt_lt hM_pos hlt).congr_of_eventuallyEq
            (by filter_upwards [lt_mem_nhds hsp] with t ht; rw [abs_of_pos ht])⟩
        · rcases lt_or_gt_of_ne hs2Mne with hlt2 | hgt2
          · exact ⟨-(1 / M), (chiCut_hasDerivAt_oo hM_pos ⟨hgt, hlt2⟩).congr_of_eventuallyEq
              (by filter_upwards [lt_mem_nhds hsp] with t ht; rw [abs_of_pos ht])⟩
          · exact ⟨0, (chiCut_hasDerivAt_gt hM_pos hgt2).congr_of_eventuallyEq
              (by filter_upwards [lt_mem_nhds hsp] with t ht; rw [abs_of_pos ht])⟩
      obtain ⟨dq0, hdq0⟩ := hq0_d; obtain ⟨dp0, hdp0⟩ := hp0_d; obtain ⟨dc, hdc⟩ := hchi_d
      exact ⟨_, _, hdq0.mul hdc, hdp0.mul hdc⟩
    obtain ⟨hinf_le_lim, hgLim_int⟩ := radInf_le_lim_of_compact_lip hell hk hqM_c hpM_c
      (by linarith : 1 ≤ 2 * M) hB_nn hL_nn hqM_supp hpM_supp hqM_bd hpM_bd hqM_lip hpM_lip hdiff_ae
    have hsplit : (∫ r in Ioi (0 : ℝ), gLim r) ≤
        radEnergy ell (k : ℝ) r₀ r₁ vc uc + ell * r₀ ^ 2 / 8 + K_M / M := by
      have hr1_lt_sM : r₁ < Real.sqrt M := by rw [← Real.sqrt_sq (lt_trans hr₀ h01).le]; exact Real.sqrt_lt_sqrt (by positivity) (by dsimp [s₁] at hM_s1; linarith)
      have hsM_lt_s2M : Real.sqrt M < Real.sqrt (2 * M) := Real.sqrt_lt_sqrt hM_pos.le (by linarith)
      have hdecomp := five_piece_integral_split hr₀ h01 hr1_lt_sM hsM_lt_s2M hgLim_int
      have hi4 := hgLim_int.mono_set (fun (r : ℝ) (hr : r ∈ Ioc (Real.sqrt M) (Real.sqrt (2 * M))) => lt_trans (Real.sqrt_pos.mpr hM_pos) hr.1 : Ioc (Real.sqrt M) (Real.sqrt (2 * M)) ⊆ Ioi 0)
      have hi5 := hgLim_int.mono_set (fun (r : ℝ) (hr : r ∈ Ioi (Real.sqrt (2 * M))) => lt_trans (Real.sqrt_pos.mpr (by linarith only [hM_pos] : 0 < 2 * M)) hr : Ioi (Real.sqrt (2 * M)) ⊆ Ioi 0)
      -- Piece 1: `Ioc 0 r₀` → `ell * r₀^2 / 8`
      have hI1 : ∫ r in Ioc 0 r₀, gLim r = ell * r₀ ^ 2 / 8 := by
        rw [setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
        have heq : EqOn gLim (fun r => ell * r / 4) (Ioo 0 r₀) := fun r hr => by
          have hf_ev : fM =ᶠ[nhds r] fun _ => (0 : ℝ) := by
            filter_upwards [Ioo_mem_nhds hr.1 hr.2] with t ht
            have ht_s0 : t ^ 2 ≤ s₀ := by dsimp only [s₀]; nlinarith only [ht.1, ht.2, hr₀]
            have ht_M : t ^ 2 ≤ M := by
              have hs01' : r₀ ^ 2 ≤ r₁ ^ 2 := by nlinarith only [hr₀, h01]
              dsimp only [s₀, s₁] at ht_s0 hM_s1; linarith only [ht_s0, hs01', hM_s1]
            dsimp [fM, qM]; rw [abs_of_pos (sq_pos_of_pos ht.1), chiCut_of_le hM_pos ht_M]
            dsimp [q0]; rw [ite_eq_left ht_s0, mul_one, add_neg_cancel, mul_zero]
          have ha_ev : aM =ᶠ[nhds r] fun _ => (0 : ℝ) := by
            filter_upwards [Ioo_mem_nhds hr.1 hr.2] with t ht
            have ht_s0 : t ^ 2 ≤ s₀ := by dsimp only [s₀]; nlinarith only [ht.1, ht.2, hr₀]
            have ht_M : t ^ 2 ≤ M := by
              have hs01' : r₀ ^ 2 ≤ r₁ ^ 2 := by nlinarith only [hr₀, h01]
              dsimp only [s₀, s₁] at ht_s0 hM_s1; linarith only [ht_s0, hs01', hM_s1]
            dsimp [aM, pM]; rw [abs_of_pos (sq_pos_of_pos ht.1), chiCut_of_le hM_pos ht_M]
            dsimp [p0]; rw [ite_eq_left ht_s0, mul_one, add_neg_cancel, mul_zero, zero_div]
          dsimp only [gLim, dfM, daM]; rw [hf_ev.self_of_nhds, ha_ev.self_of_nhds, hf_ev.deriv_eq, ha_ev.deriv_eq, deriv_const]
          dsimp only; unfold radDens wPot; norm_num; ring
        rw [setIntegral_congr_fun measurableSet_Ioo heq, setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hr₀.le]
        have hd : ∀ t : ℝ, HasDerivAt (fun x => ell * x ^ 2 / 8) (ell * t / 4) t := fun t => by
          simpa using ((hasDerivAt_pow 2 t).const_mul ell).div_const 8 |>.congr_deriv (by ring)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) ((continuous_const.mul continuous_id |>.div_const 4).intervalIntegrable _ _)]
        ring
      -- Piece 2: `Ioc r₀ r₁` → `radEnergy ell k r₀ r₁ vc uc`
      have hI2 : ∫ r in Ioc r₀ r₁, gLim r = radEnergy ell (k : ℝ) r₀ r₁ vc uc := by
        rw [setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
        have heq : EqOn gLim (fun r => radDens ell (k : ℝ) r (prim r₀ vc r) (vc r) (prim r₀ uc r) (uc r)) (Ioo r₀ r₁) := fun r hr => by
          have hrp : 0 < r := lt_trans hr₀ hr.1
          have hf_ev : fM =ᶠ[nhds r] f := by
            filter_upwards [Ioo_mem_nhds hr.1 hr.2] with t ht
            have htp : 0 < t := lt_trans hr₀ ht.1
            have ht_M : t ^ 2 ≤ M := by
              have h1 : t ^ 2 ≤ r₁ ^ 2 := by nlinarith only [htp, ht.2]
              dsimp only [s₁] at hM_s1; linarith only [h1, hM_s1]
            have ht_gt : ¬(t ^ 2 ≤ s₀) := not_le_of_gt (by dsimp only [s₀]; nlinarith only [hr₀, ht.1])
            have ht_le : t ^ 2 ≤ s₁ := by dsimp only [s₁]; nlinarith only [htp, ht.2]
            dsimp [fM, qM]; rw [abs_of_pos (sq_pos_of_pos htp), chiCut_of_le hM_pos ht_M]
            dsimp [q0]; rw [ite_eq_right ht_gt, ite_eq_left ht_le, mul_one,
              Real.sqrt_sq htp.le, add_sub_cancel]
            calc t ^ k * (1 + t ^ 2) ^ (-(k : ℝ) / 2) * (f t * wQ (t ^ 2))
                = f t * ((t ^ k * (1 + t ^ 2) ^ (-(k : ℝ) / 2)) * wQ (t ^ 2)) := by ring
              _ = f t := by rw [hwQ_rpow_inv t htp, mul_one]
          have ha_ev : aM =ᶠ[nhds r] a := by
            filter_upwards [Ioo_mem_nhds hr.1 hr.2] with t ht
            have htp : 0 < t := lt_trans hr₀ ht.1
            have ht_M : t ^ 2 ≤ M := by
              have h1 : t ^ 2 ≤ r₁ ^ 2 := by nlinarith only [htp, ht.2]
              dsimp only [s₁] at hM_s1; linarith only [h1, hM_s1]
            have ht_gt : ¬(t ^ 2 ≤ s₀) := not_le_of_gt (by dsimp only [s₀]; nlinarith only [hr₀, ht.1])
            have ht_le : t ^ 2 ≤ s₁ := by dsimp only [s₁]; nlinarith only [htp, ht.2]
            dsimp [aM, pM]; rw [abs_of_pos (sq_pos_of_pos htp), chiCut_of_le hM_pos ht_M]
            dsimp [p0]; rw [ite_eq_right ht_gt, ite_eq_left ht_le, mul_one,
              Real.sqrt_sq htp.le, add_sub_cancel]
            field_simp [htp.ne', show (1 + t ^ 2 : ℝ) ≠ 0 by positivity]; ring
          dsimp [gLim, dfM, daM]; rw [hf_ev.self_of_nhds, ha_ev.self_of_nhds, hf_ev.deriv_eq, ha_ev.deriv_eq,
            (hf_d r hr).deriv, (ha_d r hr).deriv, hf_eq r (Ioo_subset_Icc_self hr), ha_eq r (Ioo_subset_Icc_self hr)]
        rw [setIntegral_congr_fun measurableSet_Ioo heq, setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le h01.le]; rfl
      -- Piece 3: `Ioc r₁ √M` → `0`
      have hI3 : ∫ r in Ioc r₁ (Real.sqrt M), gLim r = 0 := by
        rw [setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
        have heq : EqOn gLim (fun _ => (0 : ℝ)) (Ioo r₁ (Real.sqrt M)) := fun r hr => by
          have hrp : 0 < r := lt_trans (lt_trans hr₀ h01) hr.1
          have hf_ev : fM =ᶠ[nhds r] fun _ => (1 : ℝ) := by
            filter_upwards [Ioo_mem_nhds hr.1 hr.2] with t ht
            have htp : 0 < t := lt_trans (lt_trans hr₀ h01) ht.1
            have htM : t ^ 2 ≤ M := by have := Real.sq_sqrt hM_pos.le; nlinarith only [htp, ht.2, this]
            have ht_gt0 : ¬(t ^ 2 ≤ s₀) := not_le_of_gt (by dsimp only [s₀]; nlinarith only [hr₀, h01, ht.1])
            have ht_gt1 : ¬(t ^ 2 ≤ s₁) := not_le_of_gt (by dsimp only [s₁]; nlinarith only [hr₀, h01, ht.1])
            dsimp [fM, qM]; rw [abs_of_pos (sq_pos_of_pos htp), chiCut_of_le hM_pos htM]
            dsimp [q0]; rw [ite_eq_right ht_gt0, ite_eq_right ht_gt1, mul_one, add_sub_cancel, hwQ_rpow_inv t htp]
          have ha_ev : aM =ᶠ[nhds r] fun _ => (k : ℝ) := by
            filter_upwards [Ioo_mem_nhds hr.1 hr.2] with t ht
            have htp : 0 < t := lt_trans (lt_trans hr₀ h01) ht.1
            have htM : t ^ 2 ≤ M := by have := Real.sq_sqrt hM_pos.le; nlinarith only [htp, ht.2, this]
            have ht_gt0 : ¬(t ^ 2 ≤ s₀) := not_le_of_gt (by dsimp only [s₀]; nlinarith only [hr₀, h01, ht.1])
            have ht_gt1 : ¬(t ^ 2 ≤ s₁) := not_le_of_gt (by dsimp only [s₁]; nlinarith only [hr₀, h01, ht.1])
            dsimp [aM, pM]; rw [abs_of_pos (sq_pos_of_pos htp), chiCut_of_le hM_pos htM]
            dsimp [p0]; rw [ite_eq_right ht_gt0, ite_eq_right ht_gt1, mul_one]
            field_simp [htp.ne', show (1 + t ^ 2 : ℝ) ≠ 0 by positivity]; ring
          dsimp only [gLim, dfM, daM]; rw [hf_ev.self_of_nhds, ha_ev.self_of_nhds, hf_ev.deriv_eq, ha_ev.deriv_eq, deriv_const]
          dsimp only; unfold radDens wPot; simp
        rw [setIntegral_congr_fun measurableSet_Ioo heq, integral_zero]
      -- Piece 4: `Ioc √M √(2M)` → `≤ (3 + ell) * K_mid^2 / (2 * M)`
      have hI4 : ∫ r in Ioc (Real.sqrt M) (Real.sqrt (2 * M)), gLim r ≤ (3 + ell) * K_mid ^ 2 / (2 * M) :=
        mid_piece_integral_le hM_pos hi4 fun r hr => by
          have hrp : 0 < r := lt_trans (Real.sqrt_pos.mpr hM_pos) hr.1
          set s : ℝ := r ^ 2
          have hsM : M < s := by have := Real.sq_sqrt hM_pos.le; nlinarith only [hr.1, Real.sqrt_nonneg M, this]
          have hs2M : s < 2 * M := by have := Real.sq_sqrt (by linarith only [hM_pos] : 0 ≤ 2 * M); nlinarith only [hrp, hr.2, this]
          have hs_s1 : s₁ ≤ s := by linarith only [hM_s1, hsM]
          have hsp : 0 < s := by linarith only [hM_pos, hsM]
          have hq0_ev : HasDerivAt (fun t => q0 |t|) (-(k : ℝ) / 2 * (1 + s⁻¹) ^ ((k : ℝ) / 2 - 1) * s⁻¹ ^ 2) s :=
            (hq0_d_gt s (by linarith only [hM_s1, hsM])).congr_of_eventuallyEq
              (by filter_upwards [lt_mem_nhds hsp] with t ht; rw [abs_of_pos ht])
          have hp0_ev : HasDerivAt (fun t => p0 |t|) (-(k : ℝ) * s⁻¹ ^ 2) s :=
            (hp0_d_gt s (by linarith only [hM_s1, hsM])).congr_of_eventuallyEq
              (by filter_upwards [lt_mem_nhds hsp] with t ht; rw [abs_of_pos ht])
          have hchi_ev : HasDerivAt (fun t => chiCut M |t|) (-(1 / M)) s :=
            (chiCut_hasDerivAt_oo hM_pos ⟨hsM, hs2M⟩).congr_of_eventuallyEq
              (by filter_upwards [lt_mem_nhds hsp] with t ht; rw [abs_of_pos ht])
          have hp0_eq_s : p0 s = (k : ℝ) * s⁻¹ := by
            dsimp [p0]; rw [ite_eq_right (not_le_of_gt (lt_of_lt_of_le hs01 hs_s1)), ite_eq_right (not_le_of_gt (by linarith only [hM_s1, hsM] : s₁ < s))]
          exact piece4_pointwise_bd hell hk hM_1 hCq_nn (by positivity) hr
            hq0_ev hp0_ev hchi_ev (hq0_tail_bd s hs_s1) hp0_eq_s (hpw_bd s (hs01.le.trans hs_s1))
      -- Piece 5: `Ioi √(2M)` → `≤ (3 + ell) * (2k)^2 / (4 * M)`
      have hI5 : ∫ r in Ioi (Real.sqrt (2 * M)), gLim r ≤ (3 + ell) * (2 * (k : ℝ)) ^ 2 / (4 * M) :=
        tail_piece_integral_le hell hM_pos hi5 fun r hr => piece5_pointwise_bd hell hk hM_pos hr
      rw [hdecomp, hI1, hI2, hI3]
      have hKM : (3 + ell) * K_mid ^ 2 / (2 * M) + (3 + ell) * (2 * (k : ℝ)) ^ 2 / (4 * M) ≤ K_M / M := by
        have h1 : (3 + ell) * K_mid ^ 2 / (2 * M) ≤ (3 + ell) * K_mid ^ 2 / M :=
          div_le_div_of_nonneg_left (by positivity) hM_pos (by linarith only [hM_pos])
        have h2 : (3 + ell) * (2 * (k : ℝ)) ^ 2 / (4 * M) ≤ (3 + ell) * (2 * (k : ℝ)) ^ 2 / M :=
          div_le_div_of_nonneg_left (by positivity) hM_pos (by linarith only [hM_pos])
        dsimp only [K_M]; rw [mul_add, add_div]
        linarith only [h1, h2]
      linarith only [hI4, hI5, hKM]
    exact hinf_le_lim.trans (mul_le_mul_of_nonneg_left hsplit Real.pi_pos.le)
  -- Let `M → ∞`!
  have htend : Tendsto (fun M : ℝ => Real.pi * (radEnergy ell (k : ℝ) r₀ r₁ vc uc + ell * r₀ ^ 2 / 8 + K_M / M))
      atTop (nhds (Real.pi * (radEnergy ell (k : ℝ) r₀ r₁ vc uc + ell * r₀ ^ 2 / 8))) := by
    have h0 : Tendsto (fun M : ℝ => K_M / M) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa using (((tendsto_const_nhds (x := radEnergy ell (k : ℝ) r₀ r₁ vc uc + ell * r₀ ^ 2 / 8)).add h0).const_mul Real.pi)
  exact ge_of_tendsto htend (by filter_upwards [eventually_ge_atTop (max (s₁ + 1) 1)] with M hM; exact hM_bound M hM)

end GeoSmoothTypeOne
