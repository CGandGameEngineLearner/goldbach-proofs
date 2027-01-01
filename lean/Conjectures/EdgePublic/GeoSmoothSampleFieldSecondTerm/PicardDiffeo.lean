import Mathlib
import Conjectures.EdgePublic.GeoSmoothSampleFieldSecondTerm.PicardBounds

open MeasureTheory Filter Topology

namespace GeoSampleMI1

open GeoFreeBdy GeoFreeBdy.IntReg GeoMovingDisc

/-!
# Global Smooth Diffeomorphism `picardMap` / `picardInv` and `(MT5)` Bounds

Builds on `PicardBounds` to construct the global smooth inverse `G = picardInv W1 W2 J N`
of `F = picardMap W1 W2 J N`, proves `(MT5)` bounds on `G`, `DF(G y)`, `DG(y)`, `jacDet G y`,
global change of variables on `Ω`, and the exact zero-integral identity
`∫_Ω (1 - jacDet G - div W) = 0`.
-/

/-- The displacement `x ↦ picardMap W1 W2 J N x - x` is `(1/2)`-Lipschitz globally on `ℂ`. -/
lemma picardMap_sub_id_lipschitz {z : ℂ} {d h : ℝ} {S : Set ℂ} {C_W C_J : ℝ} {W1 W2 J : ℂ → ℝ}
    (H : TransportHyp z d h S C_W C_J W1 W2 J) (N : ℕ) (x₁ x₂ : ℂ) :
    ‖(picardMap W1 W2 J N x₂ - x₂) - (picardMap W1 W2 J N x₁ - x₁)‖ ≤ (1 / 2 : ℝ) * ‖x₂ - x₁‖ := by
  let φ : ℂ → ℂ := fun w => picardMap W1 W2 J N w - w
  have hF_cd := contDiff_picardMap H N
  have hφ_cd : ContDiff ℝ smTop φ := hF_cd.sub contDiff_id
  have hre_cd : ContDiff ℝ smTop (fun w => (φ w).re) := Complex.reCLM.contDiff.comp hφ_cd
  have him_cd : ContDiff ℝ smTop (fun w => (φ w).im) := Complex.imCLM.contDiff.comp hφ_cd
  have hFre : ContDiff ℝ smTop (fun u : ℂ => (picardMap W1 W2 J N u).re) := Complex.reCLM.contDiff.comp hF_cd
  have hFim : ContDiff ℝ smTop (fun u : ℂ => (picardMap W1 W2 J N u).im) := Complex.imCLM.contDiff.comp hF_cd
  have hre_id : ContDiff ℝ smTop (fun u : ℂ => u.re) := Complex.reCLM.contDiff
  have him_id : ContDiff ℝ smTop (fun u : ℂ => u.im) := Complex.imCLM.contDiff
  have hgrad_re : ∀ w : ℂ, |dx (fun u => (φ u).re) w| ≤ 1 / 8 ∧ |dy (fun u => (φ u).re) w| ≤ 1 / 8 := fun w => by
    have hb := picardF_disp_and_deriv H N ⟨zero_le_one, le_rfl⟩ w
    have hCWη : C_W * etaW z d h w ≤ 1 / 10 ^ 5 := by
      have hsm := small_CW_eta H w
      nlinarith only [hsm, H.hCJ, etaW_pos (z := z) H.hd H.hh w]
    have hdx_eq : dx (fun u => (φ u).re) w = D11 (picardMap W1 W2 J N) w - 1 := by
      have heq : (fun u => (φ u).re) = fun u => (picardMap W1 W2 J N u).re + (-1) * u.re :=
        funext fun u => by simp [φ]; ring
      rw [heq, congrFun (dx_add_eq hFre ((contDiff_const (c := (-1 : ℝ))).mul hre_id)) w,
          congrFun (dx_const_mul_eq (-1) hre_id) w]
      change D11 (picardMap W1 W2 J N) w + (-1) * D11 id w = _
      rw [(D_id w).1]; ring
    have hdy_eq : dy (fun u => (φ u).re) w = D12 (picardMap W1 W2 J N) w := by
      have heq : (fun u => (φ u).re) = fun u => (picardMap W1 W2 J N u).re + (-1) * u.re :=
        funext fun u => by simp [φ]; ring
      rw [heq, congrFun (dy_add_eq hFre ((contDiff_const (c := (-1 : ℝ))).mul hre_id)) w,
          congrFun (dy_const_mul_eq (-1) hre_id) w]
      change D12 (picardMap W1 W2 J N) w + (-1) * D12 id w = _
      rw [(D_id w).2.1]; ring
    rw [hdx_eq, hdy_eq]
    exact ⟨hb.2.1.trans (by linarith only [hCWη]), hb.2.2.1.trans (by linarith only [hCWη])⟩
  have hgrad_im : ∀ w : ℂ, |dx (fun u => (φ u).im) w| ≤ 1 / 8 ∧ |dy (fun u => (φ u).im) w| ≤ 1 / 8 := fun w => by
    have hb := picardF_disp_and_deriv H N ⟨zero_le_one, le_rfl⟩ w
    have hCWη : C_W * etaW z d h w ≤ 1 / 10 ^ 5 := by
      have hsm := small_CW_eta H w
      nlinarith only [hsm, H.hCJ, etaW_pos (z := z) H.hd H.hh w]
    have hdx_eq : dx (fun u => (φ u).im) w = D21 (picardMap W1 W2 J N) w := by
      have heq : (fun u => (φ u).im) = fun u => (picardMap W1 W2 J N u).im + (-1) * u.im :=
        funext fun u => by simp [φ]; ring
      rw [heq, congrFun (dx_add_eq hFim ((contDiff_const (c := (-1 : ℝ))).mul him_id)) w,
          congrFun (dx_const_mul_eq (-1) him_id) w]
      change D21 (picardMap W1 W2 J N) w + (-1) * D21 id w = _
      rw [(D_id w).2.2.1]; ring
    have hdy_eq : dy (fun u => (φ u).im) w = D22 (picardMap W1 W2 J N) w - 1 := by
      have heq : (fun u => (φ u).im) = fun u => (picardMap W1 W2 J N u).im + (-1) * u.im :=
        funext fun u => by simp [φ]; ring
      rw [heq, congrFun (dy_add_eq hFim ((contDiff_const (c := (-1 : ℝ))).mul him_id)) w,
          congrFun (dy_const_mul_eq (-1) him_id) w]
      change D22 (picardMap W1 W2 J N) w + (-1) * D22 id w = _
      rw [(D_id w).2.2.2]; ring
    rw [hdx_eq, hdy_eq]
    exact ⟨hb.2.2.2.1.trans (by linarith only [hCWη]), hb.2.2.2.2.trans (by linarith only [hCWη])⟩
  have hre := segment_mvt_real hre_cd (x₁ := x₁) (x₂ := x₂) (M := 1 / 8) (by norm_num) fun s _ => hgrad_re _
  have him := segment_mvt_real him_cd (x₁ := x₁) (x₂ := x₂) (M := 1 / 8) (by norm_num) fun s _ => hgrad_im _
  calc ‖φ x₂ - φ x₁‖ ≤ |(φ x₂ - φ x₁).re| + |(φ x₂ - φ x₁).im| := complex_norm_le_abs_re_add_abs_im _
    _ = |(φ x₂).re - (φ x₁).re| + |(φ x₂).im - (φ x₁).im| := by simp
    _ ≤ (1 / 2 : ℝ) * ‖x₂ - x₁‖ := by linarith only [hre, him]

lemma picardMap_bijective {z : ℂ} {d h : ℝ} {S : Set ℂ} {C_W C_J : ℝ} {W1 W2 J : ℂ → ℝ}
    (H : TransportHyp z d h S C_W C_J W1 W2 J) (N : ℕ) :
    Function.Bijective (picardMap W1 W2 J N) := by
  let F := picardMap W1 W2 J N
  constructor
  · intro x₁ x₂ heq
    have hlip := picardMap_sub_id_lipschitz H N x₁ x₂
    have hsub : (F x₂ - x₂) - (F x₁ - x₁) = -(x₂ - x₁) := by dsimp [F]; rw [heq]; ring
    rw [hsub, norm_neg] at hlip
    have h0 : ‖x₂ - x₁‖ = 0 := by linarith only [hlip, norm_nonneg (x₂ - x₁)]
    exact (sub_eq_zero.mp (norm_eq_zero.mp h0)).symm
  · intro y
    let T : ℂ → ℂ := fun x => y - (F x - x)
    have hcon : ContractingWith (1 / 2 : NNReal) T := by
      refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x₁ x₂ => ?_⟩
      rw [dist_eq_norm, dist_eq_norm]
      have heq : T x₁ - T x₂ = -((F x₁ - x₁) - (F x₂ - x₂)) := by dsimp [T]; ring
      rw [heq, norm_neg]
      simpa using picardMap_sub_id_lipschitz H N x₂ x₁
    refine ⟨hcon.fixedPoint T, ?_⟩
    have hfp : T (hcon.fixedPoint T) = hcon.fixedPoint T := hcon.fixedPoint_isFixedPt
    dsimp [T] at hfp
    linear_combination -hfp

lemma picardMap_jacDet_pos {z : ℂ} {d h : ℝ} {S : Set ℂ} {C_W C_J : ℝ} {W1 W2 J : ℂ → ℝ}
    (H : TransportHyp z d h S C_W C_J W1 W2 J) (N : ℕ) (x : ℂ) :
    1 / 2 ≤ jacDet (picardMap W1 W2 J N) x ∧ jacDet (picardMap W1 W2 J N) x ≤ 3 / 2 := by
  have hb := picardF_disp_and_deriv H N ⟨zero_le_one, le_rfl⟩ x
  have hCWη : C_W * etaW z d h x ≤ 1 / 10 ^ 5 := by
    have hsm := small_CW_eta H x
    nlinarith only [hsm, H.hCJ, etaW_pos (z := z) H.hd H.hh x]
  have h11 : |D11 (picardMap W1 W2 J N) x - 1| ≤ 1 / 100 := hb.2.1.trans (by linarith only [hCWη])
  have h12 : |D12 (picardMap W1 W2 J N) x| ≤ 1 / 100 := hb.2.2.1.trans (by linarith only [hCWη])
  have h21 : |D21 (picardMap W1 W2 J N) x| ≤ 1 / 100 := hb.2.2.2.1.trans (by linarith only [hCWη])
  have h22 : |D22 (picardMap W1 W2 J N) x - 1| ≤ 1 / 100 := hb.2.2.2.2.trans (by linarith only [hCWη])
  have b11 := abs_le.mp h11
  have b12 := abs_le.mp h12
  have b21 := abs_le.mp h21
  have b22 := abs_le.mp h22
  dsimp [jacDet]
  constructor <;> nlinarith only [b11.1, b11.2, b12.1, b12.2, b21.1, b21.2, b22.1, b22.2]

lemma picardInv_left_inv {z : ℂ} {d h : ℝ} {S : Set ℂ} {C_W C_J : ℝ} {W1 W2 J : ℂ → ℝ}
    (H : TransportHyp z d h S C_W C_J W1 W2 J) (N : ℕ) (x : ℂ) :
    picardInv W1 W2 J N (picardMap W1 W2 J N x) = x :=
  Function.leftInverse_invFun (picardMap_bijective H N).1 x

lemma picardInv_right_inv {z : ℂ} {d h : ℝ} {S : Set ℂ} {C_W C_J : ℝ} {W1 W2 J : ℂ → ℝ}
    (H : TransportHyp z d h S C_W C_J W1 W2 J) (N : ℕ) (y : ℂ) :
    picardMap W1 W2 J N (picardInv W1 W2 J N y) = y :=
  Function.rightInverse_invFun (picardMap_bijective H N).2 y

lemma contDiff_picardInv {z : ℂ} {d h : ℝ} {S : Set ℂ} {C_W C_J : ℝ} {W1 W2 J : ℂ → ℝ}
    (H : TransportHyp z d h S C_W C_J W1 W2 J) (N : ℕ) :
    ContDiff ℝ smTop (picardInv W1 W2 J N) := by
  let F := picardMap W1 W2 J N
  let G := picardInv W1 W2 J N
  have hF_cd : ContDiff ℝ smTop F := contDiff_picardMap H N
  refine contDiff_iff_contDiffAt.mpr fun y => ?_
  set x := G y
  have hFx : F x = y := picardInv_right_inv H N y
  have hdet_pos : 0 < jacDet F x := by linarith only [(picardMap_jacDet_pos H N x).1]
  have hbij_L : Function.Bijective (fderiv ℝ F x) := by
    have hinj : Function.Injective (fderiv ℝ F x) := by
      intro v₁ v₂ hv
      set v := v₁ - v₂
      have h0 : fderiv ℝ F x v = 0 := by rw [map_sub, hv, sub_self]
      have hlin := fderiv_complex_apply hF_cd x v
      rw [h0] at hlin
      have hre : D11 F x * v.re + D12 F x * v.im = 0 := by
        have := congrArg Complex.re hlin; simpa using this.symm
      have him : D21 F x * v.re + D22 F x * v.im = 0 := by
        have := congrArg Complex.im hlin; simpa using this.symm
      have hre0 : jacDet F x * v.re = 0 := by dsimp [jacDet]; linear_combination D22 F x * hre - D12 F x * him
      have him0 : jacDet F x * v.im = 0 := by dsimp [jacDet]; linear_combination -D21 F x * hre + D11 F x * him
      have h1 : v.re = 0 := (mul_eq_zero.mp hre0).resolve_left hdet_pos.ne'
      have h2 : v.im = 0 := (mul_eq_zero.mp him0).resolve_left hdet_pos.ne'
      exact sub_eq_zero.mp (Complex.ext h1 h2)
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let e : ℂ ≃L[ℝ] ℂ := ContinuousLinearEquiv.ofBijective (fderiv ℝ F x)
    (LinearMap.ker_eq_bot.mpr hbij_L.1) (LinearMap.range_eq_top.mpr hbij_L.2)
  have hF_at : ContDiffAt ℝ smTop F x := hF_cd.contDiffAt
  have hstrict : HasStrictFDerivAt F (e : ℂ →L[ℝ] ℂ) x :=
    hF_at.hasStrictFDerivAt (hF_cd.differentiable smTop_ne_zero x).hasFDerivAt smTop_ne_zero
  have hcd_inv : ContDiffAt ℝ smTop (hF_at.localInverse hstrict.hasFDerivAt smTop_ne_zero) (F x) :=
    hF_at.to_localInverse hstrict.hasFDerivAt smTop_ne_zero
  have hev_1 : hF_at.localInverse hstrict.hasFDerivAt smTop_ne_zero =ᶠ[𝓝 (F x)] hstrict.localInverse F e x :=
    hstrict.localInverse_unique (show HasStrictFDerivAt F (e : ℂ →L[ℝ] ℂ) x from hstrict).eventually_left_inverse
  have hev_2 : G =ᶠ[𝓝 (F x)] hstrict.localInverse F e x :=
    hstrict.localInverse_unique (Eventually.of_forall (picardInv_left_inv H N))
  have hev_eq : G =ᶠ[𝓝 (F x)] hF_at.localInverse hstrict.hasFDerivAt smTop_ne_zero := hev_2.trans hev_1.symm
  rw [hFx] at hcd_inv hev_eq
  exact hcd_inv.congr_of_eventuallyEq hev_eq

lemma picardInv_fixed_in {z : ℂ} {d h : ℝ} {S : Set ℂ} {C_W C_J : ℝ} {W1 W2 J : ℂ → ℝ}
    (H : TransportHyp z d h S C_W C_J W1 W2 J) (N : ℕ) {x : ℂ} (hx : x ∈ Metric.ball z (d / 4)) :
    picardInv W1 W2 J N x = x := by
  have hF : picardMap W1 W2 J N x = x := picardF_fixed_in H N 1 hx
  conv_lhs => rw [← hF]
  exact picardInv_left_inv H N x

lemma picardInv_fixed_out {z : ℂ} {d h : ℝ} {S : Set ℂ} {C_W C_J : ℝ} {W1 W2 J : ℂ → ℝ}
    (H : TransportHyp z d h S C_W C_J W1 W2 J) (N : ℕ) {x : ℂ} (hx : x ∉ S) :
    picardInv W1 W2 J N x = x := by
  have hF : picardMap W1 W2 J N x = x := picardF_fixed_out H N 1 hx
  conv_lhs => rw [← hF]
  exact picardInv_left_inv H N x

lemma picardMap_image_eq {z : ℂ} {d h : ℝ} {S Ω : Set ℂ} {C_W C_J : ℝ} {W1 W2 J : ℂ → ℝ}
    (H : TransportHyp z d h S C_W C_J W1 W2 J) (N : ℕ) (hSΩ : S ⊆ Ω) :
    picardMap W1 W2 J N '' Ω = Ω ∧ picardInv W1 W2 J N '' Ω = Ω := by
  have hmem : ∀ y : ℂ, y ∈ Ω ↔ picardInv W1 W2 J N y ∈ Ω := fun y => by
    by_cases hyS : y ∈ S
    · constructor
      · intro _
        by_contra hnot
        have hnotS : picardInv W1 W2 J N y ∉ S := fun hS => hnot (hSΩ hS)
        have heq := picardF_fixed_out H N 1 hnotS
        change picardMap W1 W2 J N (picardInv W1 W2 J N y) = picardInv W1 W2 J N y at heq
        rw [picardInv_right_inv H N y] at heq
        exact hnot (heq ▸ hSΩ hyS)
      · intro _; exact hSΩ hyS
    · rw [picardInv_fixed_out H N hyS]
  constructor
  · ext y; constructor
    · rintro ⟨x, hx, rfl⟩; rw [hmem, picardInv_left_inv H N x]; exact hx
    · intro hy; exact ⟨picardInv W1 W2 J N y, (hmem y).mp hy, picardInv_right_inv H N y⟩
  · ext x; constructor
    · rintro ⟨y, hy, rfl⟩; exact (hmem y).mp hy
    · intro hx; exact ⟨picardMap W1 W2 J N x, by rw [hmem, picardInv_left_inv H N x]; exact hx, picardInv_left_inv H N x⟩

/-- Chain rule for `DF(G y) * DG(y) = I`, explicit inverse Jacobian entries, and `(MT5)` bounds. -/
lemma picardInv_mt5_bounds {z : ℂ} {d h : ℝ} {S : Set ℂ} {C_W C_J : ℝ} {W1 W2 J : ℂ → ℝ}
    (H : TransportHyp z d h S C_W C_J W1 W2 J) (k : ℕ) (y : ℂ) :
    let F := picardMap W1 W2 J (k + 1)
    let G := picardInv W1 W2 J (k + 1)
    let r := rScale z d y
    let η := etaW z d h y
    ‖G y - y‖ ≤ 16 * C_W * r * η ∧
    jacDet G y = (jacDet F (G y))⁻¹ ∧
    D11 G y = D22 F (G y) / jacDet F (G y) ∧
    D12 G y = -D12 F (G y) / jacDet F (G y) ∧
    D21 G y = -D21 F (G y) / jacDet F (G y) ∧
    D22 G y = D11 F (G y) / jacDet F (G y) ∧
    |D11 F (G y) - (1 + dx W1 y)| ≤ 400000 * (C_W + C_J) ^ 2 * η ^ 2 ∧
    |D12 F (G y) - dy W1 y| ≤ 400000 * (C_W + C_J) ^ 2 * η ^ 2 ∧
    |D21 F (G y) - dx W2 y| ≤ 400000 * (C_W + C_J) ^ 2 * η ^ 2 ∧
    |D22 F (G y) - (1 + dy W2 y)| ≤ 400000 * (C_W + C_J) ^ 2 * η ^ 2 ∧
    |jacDet G y - (1 - (dx W1 y + dy W2 y))| ≤ 2000000 * (C_W + C_J) ^ 2 * η ^ 2 := by
  dsimp only
  set F := picardMap W1 W2 J (k + 1)
  set G := picardInv W1 W2 J (k + 1)
  set x := G y
  set r := rScale z d y
  set η := etaW z d h y
  have hFx : F x = y := picardInv_right_inv H (k + 1) y
  have hr_pos : 0 < r := rScale_pos H.hd y
  have hη_pos : 0 < η := etaW_pos H.hd H.hh y
  have hCW_pos : 0 < C_W := by linarith only [H.hCW]
  have hCJ_pos : 0 < C_J := by linarith only [H.hCJ]
  have hsm_y : (C_W + C_J) * η ≤ 1 / 10 ^ 5 := small_CW_eta H y
  have hsm_x : (C_W + C_J) * etaW z d h x ≤ 1 / 10 ^ 5 := small_CW_eta H x
  have hFx_disp : ‖y - x‖ ≤ 8 * C_W * rScale z d x * etaW z d h x := by
    rw [← hFx]; exact (picardF_disp_and_deriv H (k + 1) ⟨zero_le_one, le_rfl⟩ x).1
  have hrx_pos : 0 < rScale z d x := rScale_pos H.hd x
  have hCWηx : C_W * etaW z d h x ≤ 1 / 10 ^ 5 := by nlinarith only [hsm_x, hCJ_pos, etaW_pos (z := z) H.hd H.hh x]
  have hyx_q : ‖y - x‖ ≤ rScale z d x / 4 := by
    calc ‖y - x‖ ≤ 8 * (C_W * etaW z d h x) * rScale z d x := by linarith only [hFx_disp]
      _ ≤ 8 * (1 / 10 ^ 5) * rScale z d x := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCWηx (by norm_num)) hrx_pos.le
      _ ≤ rScale z d x / 4 := by linarith only [hrx_pos]
  have hrx_le_2r : rScale z d x ≤ 2 * r ∧ r / 2 ≤ rScale z d x := by
    have ht1 : ‖x - z‖ ≤ ‖y - z‖ + ‖y - x‖ := by
      calc ‖x - z‖ = ‖(y - z) - (y - x)‖ := by congr 1; ring
        _ ≤ _ := norm_sub_le _ _
    have ht2 : ‖y - z‖ ≤ ‖x - z‖ + ‖y - x‖ := by
      calc ‖y - z‖ = ‖(x - z) + (y - x)‖ := by congr 1; ring
        _ ≤ _ := norm_add_le _ _
    dsimp [r, rScale] at hyx_q ⊢
    exact ⟨by linarith only [ht1, hyx_q, H.hd, norm_nonneg (y - z)],
      by linarith only [ht2, hyx_q, H.hd, norm_nonneg (x - z)]⟩
  have hxy_half : ‖x - y‖ ≤ r / 2 := by
    rw [norm_sub_rev]; linarith only [hyx_q, hrx_le_2r.1]
  have hG_disp : ‖x - y‖ ≤ 16 * C_W * r * η := by
    rw [norm_sub_rev]
    have hpr := rScale_etaW_prod_near H.hd H.hh hxy_half
    calc ‖y - x‖ ≤ 8 * C_W * (rScale z d x * etaW z d h x) := by linarith only [hFx_disp]
      _ ≤ 8 * C_W * (2 * (r * η)) := mul_le_mul_of_nonneg_left hpr (by positivity)
      _ = 16 * C_W * r * η := by ring
  have hF_cd : ContDiff ℝ smTop F := contDiff_picardMap H (k + 1)
  have hG_cd : ContDiff ℝ smTop G := contDiff_picardInv H (k + 1)
  have hcomp_id : fderiv ℝ F x ∘L fderiv ℝ G y = ContinuousLinearMap.id ℝ ℂ := by
    have h1 := ((hF_cd.differentiable smTop_ne_zero x).hasFDerivAt.comp y
      (by simpa [x, hFx] using (hG_cd.differentiable smTop_ne_zero y).hasFDerivAt)).fderiv
    have hFG : F ∘ G = id := funext fun w => picardInv_right_inv H (k + 1) w
    rw [hFG, fderiv_id] at h1; exact h1.symm
  have hmat1 : D11 F x * D11 G y + D12 F x * D21 G y = 1 ∧ D21 F x * D11 G y + D22 F x * D21 G y = 0 := by
    have h := congrArg (fun L : ℂ →L[ℝ] ℂ => L 1) hcomp_id
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h
    rw [fderiv_complex_apply hG_cd y 1, fderiv_complex_apply hF_cd x] at h
    exact ⟨by have := congrArg Complex.re h; simpa using this, by have := congrArg Complex.im h; simpa using this⟩
  have hmat2 : D11 F x * D12 G y + D12 F x * D22 G y = 0 ∧ D21 F x * D12 G y + D22 F x * D22 G y = 1 := by
    have h := congrArg (fun L : ℂ →L[ℝ] ℂ => L Complex.I) hcomp_id
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h
    rw [fderiv_complex_apply hG_cd y Complex.I, fderiv_complex_apply hF_cd x] at h
    exact ⟨by have := congrArg Complex.re h; simpa using this, by have := congrArg Complex.im h; simpa using this⟩
  have hdetF_pos : 0 < jacDet F x := by linarith only [(picardMap_jacDet_pos H (k + 1) x).1]
  have hdet_ne : jacDet F x ≠ 0 := hdetF_pos.ne'
  have hG11 : D11 G y = D22 F x / jacDet F x := by
    rw [eq_div_iff hdet_ne]; dsimp [jacDet]; linear_combination D22 F x * hmat1.1 - D12 F x * hmat1.2
  have hG21 : D21 G y = -D21 F x / jacDet F x := by
    rw [eq_div_iff hdet_ne]; dsimp [jacDet]; linear_combination -D21 F x * hmat1.1 + D11 F x * hmat1.2
  have hG12 : D12 G y = -D12 F x / jacDet F x := by
    rw [eq_div_iff hdet_ne]; dsimp [jacDet]; linear_combination D22 F x * hmat2.1 - D12 F x * hmat2.2
  have hG22 : D22 G y = D11 F x / jacDet F x := by
    rw [eq_div_iff hdet_ne]; dsimp [jacDet]; linear_combination -D21 F x * hmat2.1 + D11 F x * hmat2.2
  have hdetG : jacDet G y = (jacDet F x)⁻¹ := by
    dsimp [jacDet] at hdet_ne ⊢; rw [hG11, hG12, hG21, hG22]; dsimp [jacDet]; field_simp [hdet_ne]
  have hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖(y + (s : ℂ) * (x - y)) - y‖ ≤ r / 2 := fun s hs => by
    rw [add_sub_cancel_left, norm_mul, Complex.norm_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans hxy_half
  have hDW_lip : |dx W1 x - dx W1 y| ≤ 256 * C_W ^ 2 * η ^ 2 ∧
      |dy W1 x - dy W1 y| ≤ 256 * C_W ^ 2 * η ^ 2 ∧
      |dx W2 x - dx W2 y| ≤ 256 * C_W ^ 2 * η ^ 2 ∧
      |dy W2 x - dy W2 y| ≤ 256 * C_W ^ 2 * η ^ 2 := by
    have hstep_W : ∀ {f : ℂ → ℝ} (hf : ContDiff ℝ smTop f),
        (∀ w : ℂ, |dx f w| ≤ C_W * etaW z d h w / rScale z d w ∧ |dy f w| ≤ C_W * etaW z d h w / rScale z d w) →
        |f x - f y| ≤ 256 * C_W ^ 2 * η ^ 2 := fun {f} hf hfb => by
      have hm := segment_mvt_real hf (x₁ := y) (x₂ := x) (M := 8 * C_W * (η / r)) (by positivity) fun s hs => by
        have hnr := (rScale_etaW_near H.hd H.hh (hseg s hs)).2.2.2
        have h1 : C_W * etaW z d h (y + (s : ℂ) * (x - y)) / rScale z d (y + (s : ℂ) * (x - y)) ≤ 8 * C_W * (η / r) := by
          rw [show C_W * etaW z d h _ / rScale z d _ = C_W * (etaW z d h _ / rScale z d _) by ring,
              show 8 * C_W * (η / r) = C_W * (8 * η / r) by ring]
          exact mul_le_mul_of_nonneg_left hnr hCW_pos.le
        exact ⟨(hfb _).1.trans h1, (hfb _).2.trans h1⟩
      calc |f x - f y| ≤ 2 * (8 * C_W * (η / r)) * ‖x - y‖ := hm
        _ ≤ 2 * (8 * C_W * (η / r)) * (16 * C_W * r * η) := mul_le_mul_of_nonneg_left hG_disp (by positivity)
        _ = 256 * C_W ^ 2 * η ^ 2 := by field_simp [hr_pos.ne']; ring
    exact ⟨hstep_W (contDiff_dx H.hW1) (fun w => ⟨(H.hW_bd w).2.2.2.2.2.2.1, (H.hW_bd w).2.2.2.2.2.2.2.2.1⟩),
      hstep_W (contDiff_dy H.hW1) (fun w => ⟨(H.hW_bd w).2.2.2.2.2.2.2.1, (H.hW_bd w).2.2.2.2.2.2.2.2.2.1⟩),
      hstep_W (contDiff_dx H.hW2) (fun w => ⟨(H.hW_bd w).2.2.2.2.2.2.2.2.2.2.1, (H.hW_bd w).2.2.2.2.2.2.2.2.2.2.2.2.1⟩),
      hstep_W (contDiff_dy H.hW2) (fun w => ⟨(H.hW_bd w).2.2.2.2.2.2.2.2.2.2.2.1, (H.hW_bd w).2.2.2.2.2.2.2.2.2.2.2.2.2⟩)⟩
  have hηx_le : etaW z d h x ≤ 4 * η := (rScale_etaW_near H.hd H.hh hxy_half).2.2.1
  have hηx_sq : etaW z d h x ^ 2 ≤ 16 * η ^ 2 := by
    have := pow_le_pow_left₀ (etaW_pos (z := z) H.hd H.hh x).le hηx_le 2; linarith only [this]
  have htay := picardMap_taylor H k x
  have hC2_nn : 0 ≤ (C_W + C_J) ^ 2 * η ^ 2 := by positivity
  have hCW2_le : C_W ^ 2 * η ^ 2 ≤ (C_W + C_J) ^ 2 * η ^ 2 :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hCW_pos.le (by linarith only [hCJ_pos]) 2) (sq_nonneg η)
  have hF11 : |D11 F x - (1 + dx W1 y)| ≤ 400000 * (C_W + C_J) ^ 2 * η ^ 2 := by
    calc |D11 F x - (1 + dx W1 y)| = |(D11 F x - (1 + dx W1 x)) + (dx W1 x - dx W1 y)| := by congr 1; ring
      _ ≤ |D11 F x - (1 + dx W1 x)| + |dx W1 x - dx W1 y| := abs_add_le _ _
      _ ≤ 20000 * (C_W + C_J) ^ 2 * (16 * η ^ 2) + 256 * C_W ^ 2 * η ^ 2 := by
          have := mul_le_mul_of_nonneg_left hηx_sq (by positivity : 0 ≤ 20000 * (C_W + C_J) ^ 2)
          linarith only [htay.1, this, hDW_lip.1]
      _ ≤ 400000 * (C_W + C_J) ^ 2 * η ^ 2 := by linarith only [hCW2_le, hC2_nn]
  have hF12 : |D12 F x - dy W1 y| ≤ 400000 * (C_W + C_J) ^ 2 * η ^ 2 := by
    calc |D12 F x - dy W1 y| = |(D12 F x - dy W1 x) + (dy W1 x - dy W1 y)| := by congr 1; ring
      _ ≤ |D12 F x - dy W1 x| + |dy W1 x - dy W1 y| := abs_add_le _ _
      _ ≤ 20000 * (C_W + C_J) ^ 2 * (16 * η ^ 2) + 256 * C_W ^ 2 * η ^ 2 := by
          have := mul_le_mul_of_nonneg_left hηx_sq (by positivity : 0 ≤ 20000 * (C_W + C_J) ^ 2)
          linarith only [htay.2.1, this, hDW_lip.2.1]
      _ ≤ 400000 * (C_W + C_J) ^ 2 * η ^ 2 := by linarith only [hCW2_le, hC2_nn]
  have hF21 : |D21 F x - dx W2 y| ≤ 400000 * (C_W + C_J) ^ 2 * η ^ 2 := by
    calc |D21 F x - dx W2 y| = |(D21 F x - dx W2 x) + (dx W2 x - dx W2 y)| := by congr 1; ring
      _ ≤ |D21 F x - dx W2 x| + |dx W2 x - dx W2 y| := abs_add_le _ _
      _ ≤ 20000 * (C_W + C_J) ^ 2 * (16 * η ^ 2) + 256 * C_W ^ 2 * η ^ 2 := by
          have := mul_le_mul_of_nonneg_left hηx_sq (by positivity : 0 ≤ 20000 * (C_W + C_J) ^ 2)
          linarith only [htay.2.2.1, this, hDW_lip.2.2.1]
      _ ≤ 400000 * (C_W + C_J) ^ 2 * η ^ 2 := by linarith only [hCW2_le, hC2_nn]
  have hF22 : |D22 F x - (1 + dy W2 y)| ≤ 400000 * (C_W + C_J) ^ 2 * η ^ 2 := by
    calc |D22 F x - (1 + dy W2 y)| = |(D22 F x - (1 + dy W2 x)) + (dy W2 x - dy W2 y)| := by congr 1; ring
      _ ≤ |D22 F x - (1 + dy W2 x)| + |dy W2 x - dy W2 y| := abs_add_le _ _
      _ ≤ 20000 * (C_W + C_J) ^ 2 * (16 * η ^ 2) + 256 * C_W ^ 2 * η ^ 2 := by
          have := mul_le_mul_of_nonneg_left hηx_sq (by positivity : 0 ≤ 20000 * (C_W + C_J) ^ 2)
          linarith only [htay.2.2.2, this, hDW_lip.2.2.2]
      _ ≤ 400000 * (C_W + C_J) ^ 2 * η ^ 2 := by linarith only [hCW2_le, hC2_nn]
  have hdetF_tay : |jacDet F x - (1 + (dx W1 y + dy W2 y))| ≤ 950000 * (C_W + C_J) ^ 2 * η ^ 2 := by
    have hfx := picardF_disp_and_deriv H (k + 1) ⟨zero_le_one, le_rfl⟩ x
    have hD12x_bd : |D12 F x| ≤ 256 * C_W * η := hfx.2.2.1.trans (by nlinarith only [hηx_le, hCW_pos])
    have hD21x_bd : |D21 F x| ≤ 256 * C_W * η := hfx.2.2.2.1.trans (by nlinarith only [hηx_le, hCW_pos])
    have t4 : |D12 F x * D21 F x| ≤ 65536 * C_W ^ 2 * η ^ 2 := by
      rw [abs_mul]
      calc _ ≤ (256 * C_W * η) * (256 * C_W * η) := mul_le_mul hD12x_bd hD21x_bd (abs_nonneg _) (by positivity)
        _ = 65536 * C_W ^ 2 * η ^ 2 := by ring
    have hsp2 : jacDet F x - (1 + (dx W1 y + dy W2 y)) =
        (D11 F x - (1 + dx W1 y)) + (D22 F x - (1 + dy W2 y)) +
        (D11 F x - 1) * (D22 F x - 1) - D12 F x * D21 F x := by dsimp [jacDet]; ring
    rw [hsp2]
    have t3' : |(D11 F x - 1) * (D22 F x - 1)| ≤ 65536 * C_W ^ 2 * η ^ 2 := by
      have ha' : |D11 F x - 1| ≤ 256 * C_W * η := hfx.2.1.trans (by nlinarith only [hηx_le, hCW_pos])
      have hd' : |D22 F x - 1| ≤ 256 * C_W * η := hfx.2.2.2.2.trans (by nlinarith only [hηx_le, hCW_pos])
      rw [abs_mul]
      calc _ ≤ (256 * C_W * η) * (256 * C_W * η) := mul_le_mul ha' hd' (abs_nonneg _) (by positivity)
        _ = 65536 * C_W ^ 2 * η ^ 2 := by ring
    calc _ ≤ |(D11 F x - (1 + dx W1 y)) + (D22 F x - (1 + dy W2 y)) + (D11 F x - 1) * (D22 F x - 1)| + |D12 F x * D21 F x| := abs_sub _ _
      _ ≤ (|(D11 F x - (1 + dx W1 y)) + (D22 F x - (1 + dy W2 y))| + |(D11 F x - 1) * (D22 F x - 1)|) + |D12 F x * D21 F x| := by
          exact add_le_add (abs_add_le _ _) le_rfl
      _ ≤ ((|D11 F x - (1 + dx W1 y)| + |D22 F x - (1 + dy W2 y)|) + |(D11 F x - 1) * (D22 F x - 1)|) + |D12 F x * D21 F x| := by
          exact add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
      _ ≤ 950000 * (C_W + C_J) ^ 2 * η ^ 2 := by linarith only [hF11, hF22, t3', t4, hCW2_le, hC2_nn]
  have hdetG_tay : |jacDet G y - (1 - (dx W1 y + dy W2 y))| ≤ 2000000 * (C_W + C_J) ^ 2 * η ^ 2 := by
    have hWy1 : |dx W1 y| ≤ C_W * η := (H.hW_bd y).2.2.1
    have hWy2 : |dy W2 y| ≤ C_W * η := (H.hW_bd y).2.2.2.2.2.1
    have hdiv_bd : |dx W1 y + dy W2 y| ≤ 2 * C_W * η := (abs_add_le _ _).trans (by linarith only [hWy1, hWy2])
    have heq : jacDet G y - (1 - (dx W1 y + dy W2 y)) =
        ((1 + (dx W1 y + dy W2 y) - jacDet F x) * (1 - (dx W1 y + dy W2 y)) + (dx W1 y + dy W2 y) ^ 2) / jacDet F x := by
      rw [hdetG]; field_simp [hdet_ne]; ring
    rw [heq, abs_div, abs_of_pos hdetF_pos, div_eq_mul_inv]
    have hinv_le : (jacDet F x)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ hdetF_pos (by norm_num)]
      linarith only [(picardMap_jacDet_pos H (k + 1) x).1]
    have h1m : |1 - (dx W1 y + dy W2 y)| ≤ 101 / 100 := by
      have h2 : 2 * C_W * η ≤ 1 / 100 := by nlinarith only [hsm_y, hCJ_pos, hη_pos]
      have h1a : |(1 : ℝ)| = 1 := abs_one
      exact (abs_sub _ _).trans (by linarith only [h1a, hdiv_bd, h2])
    have hnum1 : |(1 + (dx W1 y + dy W2 y) - jacDet F x) * (1 - (dx W1 y + dy W2 y))| ≤
        959500 * (C_W + C_J) ^ 2 * η ^ 2 := by
      rw [abs_mul, abs_sub_comm]
      calc _ ≤ (950000 * (C_W + C_J) ^ 2 * η ^ 2) * (101 / 100) := mul_le_mul hdetF_tay h1m (abs_nonneg _) (by positivity)
        _ = 959500 * (C_W + C_J) ^ 2 * η ^ 2 := by ring
    have hnum2 : |(dx W1 y + dy W2 y) ^ 2| ≤ 4 * C_W ^ 2 * η ^ 2 := by
      rw [abs_pow]
      calc |dx W1 y + dy W2 y| ^ 2 ≤ (2 * C_W * η) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hdiv_bd 2
        _ = 4 * C_W ^ 2 * η ^ 2 := by ring
    have hnum : |(1 + (dx W1 y + dy W2 y) - jacDet F x) * (1 - (dx W1 y + dy W2 y)) + (dx W1 y + dy W2 y) ^ 2| ≤
        1000000 * (C_W + C_J) ^ 2 * η ^ 2 :=
      (abs_add_le _ _).trans (by linarith only [hnum1, hnum2, hCW2_le, hC2_nn])
    calc _ ≤ (1000000 * (C_W + C_J) ^ 2 * η ^ 2) * 2 := mul_le_mul hnum hinv_le (by positivity) (by positivity)
      _ = 2000000 * (C_W + C_J) ^ 2 * η ^ 2 := by ring
  exact ⟨hG_disp, hdetG, hG11, hG12, hG21, hG22, hF11, hF12, hF21, hF22, hdetG_tay⟩

/-- Global change-of-variables formula on `Ω` for `F = picardMap W1 W2 J N` when `S ⊆ Ω`. -/
lemma picardMap_integral_change {z : ℂ} {d h : ℝ} {S Ω : Set ℂ} {C_W C_J : ℝ} {W1 W2 J : ℂ → ℝ}
    (H : TransportHyp z d h S C_W C_J W1 W2 J) (N : ℕ) (hΩ_m : MeasurableSet Ω) (hSΩ : S ⊆ Ω)
    (g : ℂ → ℝ) :
    ∫ y in Ω, g y = ∫ x in Ω, jacDet (picardMap W1 W2 J N) x * g (picardMap W1 W2 J N x) := by
  let F := picardMap W1 W2 J N
  have hF_cd : ContDiff ℝ smTop F := contDiff_picardMap H N
  have himg : F '' Ω = Ω := (picardMap_image_eq H N hSΩ).1
  conv_lhs => rw [← himg]
  rw [MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume hΩ_m
    (fun x _ => (hF_cd.differentiable smTop_ne_zero x).hasFDerivAt.hasFDerivWithinAt)
    (picardMap_bijective H N).1.injOn]
  refine setIntegral_congr_fun hΩ_m fun x _ => ?_
  have hpos : 0 < jacDet F x := by linarith only [(picardMap_jacDet_pos H N x).1]
  rw [smul_eq_mul, fderiv_det_eq_jacDet hF_cd x, abs_of_pos hpos]

/-- Exact integral identity `∫_Ω (1 - jacDet G - div W) = 0` for EVERY `N : ℕ` (assuming `S ⊆ Ω`). -/
lemma picardInv_integral_one_sub_det_sub_div {z : ℂ} {d h : ℝ} {S Ω : Set ℂ} {C_W C_J : ℝ} {W1 W2 J : ℂ → ℝ}
    (H : TransportHyp z d h S C_W C_J W1 W2 J) (N : ℕ) (hΩ : SmoothDom Ω) (hSΩ : S ⊆ Ω) :
    ∫ y in Ω, (1 - jacDet (picardInv W1 W2 J N) y - (dx W1 y + dy W2 y)) = 0 := by
  let F := picardMap W1 W2 J N
  let G := picardInv W1 W2 J N
  have hF_cd : ContDiff ℝ smTop F := contDiff_picardMap H N
  have hG_cd : ContDiff ℝ smTop G := contDiff_picardInv H N
  have hdetG_pos : ∀ y, 0 < jacDet G y := fun y => by
    have h1 := ((hF_cd.differentiable smTop_ne_zero (G y)).hasFDerivAt.comp y
      (by simpa [picardInv_right_inv H N y] using (hG_cd.differentiable smTop_ne_zero y).hasFDerivAt)).fderiv
    have hFG : F ∘ G = id := funext fun w => picardInv_right_inv H N w
    rw [hFG, fderiv_id] at h1
    have hdet_mul : LinearMap.det ((fderiv ℝ F (G y)).toLinearMap.comp (fderiv ℝ G y).toLinearMap) =
        LinearMap.det (LinearMap.id : ℂ →ₗ[ℝ] ℂ) := by
      have := congrArg (fun L : ℂ →L[ℝ] ℂ => LinearMap.det L.toLinearMap) h1
      exact this.symm
    rw [LinearMap.det_comp, LinearMap.det_id] at hdet_mul
    change (fderiv ℝ F (G y)).det * (fderiv ℝ G y).det = 1 at hdet_mul
    rw [fderiv_det_eq_jacDet hF_cd (G y), fderiv_det_eq_jacDet hG_cd y] at hdet_mul
    have hF_pos : 0 < jacDet F (G y) := by linarith only [(picardMap_jacDet_pos H N (G y)).1]
    nlinarith only [hdet_mul, hF_pos]
  have hint_detG : ∫ y in Ω, jacDet G y = ∫ _ in Ω, (1 : ℝ) := by
    have himg : G '' Ω = Ω := (picardMap_image_eq H N hSΩ).2
    have hbijG : Function.Bijective G :=
      ⟨Function.LeftInverse.injective (picardInv_right_inv H N),
       Function.RightInverse.surjective (picardInv_left_inv H N)⟩
    have hcv := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume hΩ.1.measurableSet
      (fun y _ => (hG_cd.differentiable smTop_ne_zero y).hasFDerivAt.hasFDerivWithinAt)
      hbijG.1.injOn (fun _ => (1 : ℝ))
    rw [himg] at hcv
    rw [hcv]
    refine setIntegral_congr_fun hΩ.1.measurableSet fun y _ => ?_
    rw [smul_eq_mul, mul_one, fderiv_det_eq_jacDet hG_cd y, abs_of_pos (hdetG_pos y)]
  have hdiv_zero : ∫ y in Ω, (dx W1 y + dy W2 y) = 0 := by
    have hfr1 : ∀ y ∈ frontier Ω, W1 y = 0 := fun y hy => by
      have hnotΩ : y ∉ Ω := fun h => (hΩ.1.interior_eq ▸ hy.2) h
      exact (H.hzero_out y (fun hS => hnotΩ (hSΩ hS))).1
    have hfr2 : ∀ y ∈ frontier Ω, W2 y = 0 := fun y hy => by
      have hnotΩ : y ∉ Ω := fun h => (hΩ.1.interior_eq ▸ hy.2) h
      exact (H.hzero_out y (fun hS => hnotΩ (hSΩ hS))).2.1
    have h1 := EL.integral_mul_dx_eq_neg hΩ (contDiff_const (c := (1 : ℝ))) H.hW1
      (fun y hy => by rw [hfr1 y hy, mul_zero])
    have h2 := EL.integral_mul_dy_eq_neg hΩ (contDiff_const (c := (1 : ℝ))) H.hW2
      (fun y hy => by rw [hfr2 y hy, mul_zero])
    have hd1 : dx (fun _ : ℂ => (1 : ℝ)) = fun _ => 0 := funext fun y => by dsimp [dx]; exact deriv_const 0 1
    have hd2 : dy (fun _ : ℂ => (1 : ℝ)) = fun _ => 0 := funext fun y => by dsimp [dy]; exact deriv_const 0 1
    simp only [one_mul, hd1, hd2, zero_mul, integral_zero, neg_zero] at h1 h2
    have hi1 : IntegrableOn (dx W1) Ω := intOn_of_contOn_compact hΩ.2.2.1 (contDiff_dx H.hW1).continuous.continuousOn
    have hi2 : IntegrableOn (dy W2) Ω := intOn_of_contOn_compact hΩ.2.2.1 (contDiff_dy H.hW2).continuous.continuousOn
    rw [MeasureTheory.integral_add hi1 hi2, h1, h2, add_zero]
  have hG_re_cd : ContDiff ℝ smTop (fun w => (G w).re) := Complex.reCLM.contDiff.comp hG_cd
  have hG_im_cd : ContDiff ℝ smTop (fun w => (G w).im) := Complex.imCLM.contDiff.comp hG_cd
  have hdetG_cont : Continuous (jacDet G) :=
    ((contDiff_dx hG_re_cd).continuous.mul (contDiff_dy hG_im_cd).continuous).sub
      ((contDiff_dy hG_re_cd).continuous.mul (contDiff_dx hG_im_cd).continuous)
  have hi_one : IntegrableOn (fun _ : ℂ => (1 : ℝ)) Ω := intOn_of_contOn_compact hΩ.2.2.1 continuousOn_const
  have hi_det : IntegrableOn (jacDet G) Ω := intOn_of_contOn_compact hΩ.2.2.1 hdetG_cont.continuousOn
  have hi_sub : IntegrableOn (fun y : ℂ => 1 - jacDet G y) Ω := hi_one.sub hi_det
  have hi_div : IntegrableOn (fun y => dx W1 y + dy W2 y) Ω :=
    (intOn_of_contOn_compact hΩ.2.2.1 (contDiff_dx H.hW1).continuous.continuousOn).add
      (intOn_of_contOn_compact hΩ.2.2.1 (contDiff_dy H.hW2).continuous.continuousOn)
  change ∫ y in Ω, ((1 - jacDet G y) - (dx W1 y + dy W2 y)) = 0
  rw [MeasureTheory.integral_sub hi_sub hi_div, MeasureTheory.integral_sub hi_one hi_det,
      hint_detG, hdiv_zero, sub_self, sub_zero]

end GeoSampleMI1
