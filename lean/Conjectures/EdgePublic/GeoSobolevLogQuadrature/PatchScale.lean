import Conjectures.EdgePublic.GeoSobolevLogQuadrature.PatchFamily

noncomputable section
namespace GSQ.Patch
open Set Filter Topology Metric
open scoped ContDiff

variable {R T W r : ℝ} {p q d : ℂ}

lemma window_smul (r W : ℝ) (d : ℂ) :
    window W (r • d) = window 1 ((r/W) • d) := by
  rw [window,window,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    mul_pow,mul_pow,sq_abs,sq_abs,div_pow]
  congr 1
  ring

lemma window_clip {s : ℝ} (h : 1/2 ≤ ‖d‖) :
    window 1 (s • d) = window 1 (min s 4 • d) := by
  rcases le_total s 4 with hs|hs
  · rw [min_eq_left hs]
  have he (a : ℝ) (ha : 4 ≤ a) : window 1 (a • d) = 0 := by
    apply window_out (by norm_num)
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by linarith : 0 < a)]
    nlinarith
  rw [min_eq_right hs,he s hs,he 4 le_rfl]

lemma window_damping {s : ℝ} (hs : 0 < s) (hl : 1/2 ≤ ‖d‖) (hu : ‖d‖ ≤ 2) :
    1 - window 1 (s • d) =
      s * (damping s * (1 - window 1 (min s 4 • d))) := by
  rw [← window_clip hl, damping]
  split
  · rename_i h
    have he : ‖s • d‖ ≤ 1 := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hs]
      nlinarith
    have hw : window 1 (s • d) = 1 := bump_eq_one (by nlinarith [norm_nonneg (s • d)])
    rw [hw,sub_self,zero_mul,mul_zero]
  · rw [← mul_assoc,mul_inv_cancel₀ hs.ne',one_mul]

lemma base_eq (R W r : ℝ) (p d : ℂ) (ht : 0 < T) (y : ℂ × ℂ) :
    p + r • y.1 = T • base (y, pack R T W r p d) := by
  change p + r • y.1 = T • (p / T + (r/T) • y.1)
  rw [smul_add,smul_smul,mul_div_cancel₀ _ ht.ne', add_left_inj,Complex.real_smul,
    mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr ht.ne')]

lemma axis_eq (R T W : ℝ) (he : p-q = r • d) (y : ℂ × ℂ) :
    p + r • y.1 - (q + r • y.2) = r • axis (y,pack R T W r p d) := by
  change p + r • y.1 - (q + r • y.2) = r • (d + y.1 - y.2)
  rw [smul_sub,smul_add,← he]
  abel

lemma rescale (R : ℝ) (ht : 0 < T) (hw : 0 < W)
    (hr : 0 < r) (he : p-q = r • d) (y : ℂ × ℂ)
    (hl : 1/2 ≤ ‖axis (y,pack R T W r p d)‖) (hu : ‖axis (y,pack R T W r p d)‖ ≤ 2) :
    residual R T W (p + r • y.1) (q + r • y.2) - traceV R T (p + r • y.1) =
      (r/W/T^2) * raw (y,pack R T W r p d) := by
  let x := (y,pack R T W r p d)
  have hd : axis x ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hl)
  have hdif := axis_eq R T W he y
  have hz := base_eq R W r p d ht y
  have hwin : 1 - window W (p + r • y.1 - (q + r • y.2)) = (r/W)*(leaf 3 x * (1-cut 5 x)) := by
    rw [hdif,window_smul]
    exact window_damping (div_pos hr hw) hl hu
  rw [res_split R W ht hr hd hz hdif,hwin]
  have hrw : r/T = r/W * (W/T) := by field_simp
  change (r/T * rest (r/T) (kappa R T) (base x) (axis x) +
    r/W * (leaf 3 x * (1-cut 5 x)) * angle (kappa R T) (base x) (axis x)) / T^2 =
    r/W/T^2 * (W/T * rest (r/T) (kappa R T) (base x) (axis x) +
      leaf 3 x * (1-cut 5 x) * angle (kappa R T) (base x) (axis x))
  rw [hrw]
  ring

def centered (R T W : ℝ) (p q : ℂ) := patched R T W p q - traceV R T p

lemma centered_lap (R T W : ℝ) (p q : ℂ) :
    lapPair (centered R T W) p q = lapPair (patched R T W) p q := by
  have he : lapY (centered R T W) = lapY (patched R T W) := by
    funext x y
    change lap (fun z => patched R T W x z - traceV R T x) y = lap (patched R T W x) y
    simp only [lap,fderiv_sub_const]
  rw [lapPair,he,lapPair]

lemma centered_eq (R T W : ℝ) (p q : ℂ) :
    centered R T W p q =
      (1-window 1 (p-q)) * (residual R T W p q - traceV R T p) := by
  unfold centered patched
  ring

lemma centered_scale (R : ℝ) (ht : 0 < T) (hw : 0 < W)
    (hr : 0 < r) (he : p-q = r • d) (hd : ‖d‖ = 1) :
    ∀ᶠ y : ℂ × ℂ in 𝓝 (0,0), centered R T W (p + r • y.1) (q + r • y.2) =
      (r/W/T^2) * trim (y,pack R T W r p d) := by
  let u := pack R T W r p d
  have h0 : ‖axis ((0,0),u)‖ = 1 := by
    change ‖d + 0 - 0‖ = 1
    rwa [add_zero,sub_zero]
  have hc : Continuous (fun y : ℂ × ℂ => ‖axis (y,u)‖) :=
    (axis_smooth.continuous.comp (continuous_id.prodMk continuous_const)).norm
  have hu := hc.tendsto (0,0)
  rw [h0] at hu
  filter_upwards [hu.eventually (Ioo_mem_nhds (by norm_num : (1:ℝ)/2 < 1)
    (by norm_num : (1:ℝ) < 2))] with y hy
  have hl : 1/2 ≤ ‖axis (y,u)‖ := hy.1.le
  have hm : ‖axis (y,u)‖ ≤ 2 := hy.2.le
  have hz : window 1 (p + r • y.1 - (q + r • y.2)) = cut 4 (y,u) := by
    rw [axis_eq R T W he]
    exact window_clip hl
  rw [centered_eq, hz, rescale R ht hw hr he y hl hm, trim]
  exact mul_left_comm _ _ _

lemma lap_inside (R T W : ℝ) (h : ‖p-q‖ < 1) :
    lapPair (patched R T W) p q = 0 := by
  have hc : Continuous (fun z : ℂ × ℂ => ‖z.1-z.2‖) := by fun_prop
  have he : ∀ᶠ z : ℂ × ℂ in 𝓝 (p,q), centered R T W z.1 z.2 = 0 := by
    filter_upwards [hc.continuousAt.eventually (gt_mem_nhds h)] with z hz
    rw [centered,patched_inner R T W hz.le,sub_self]
  rw [← centered_lap,Green.lapPair_congr (K := fun _ _ => 0) he]
  simp [lapPair,lapY,lap]

end GSQ.Patch
