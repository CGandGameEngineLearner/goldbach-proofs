import Conjectures.EdgePublic.GeoSobolevLogQuadrature.PatchIdentity

noncomputable section
namespace GSQ.Patch
open Set Filter Topology Metric
open scoped ContDiff

abbrev Datum := ℂ × ℂ × (Fin 6 → ℝ)
abbrev Frame := (ℂ × ℂ) × Datum

def damping (v : ℝ) : ℝ := if v ≤ 1/2 then 0 else v⁻¹

def pack (R T W r : ℝ) (p d : ℂ) : Datum :=
  (p / T,d,![r/T, kappa R T, W/T, damping (r/W), min r 4, min (r/W) 4])

def box : Set Datum :=
  closedBall 0 128 ×ˢ sphere 0 1 ×ˢ closedBall 0 256

lemma box_compact : IsCompact box :=
  (isCompact_closedBall _ _).prod ((isCompact_sphere _ _).prod (isCompact_closedBall _ _))

lemma damping_bound (v : ℝ) : ‖damping v‖ ≤ 256 := by
  rw [damping]
  split
  · norm_num
  · rename_i h
    have hv : 0 < v := by linarith
    rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hv),← one_div,div_le_iff₀ hv]
    linarith

lemma pack_mem {R T W r : ℝ} {p d : ℂ} (ht : 1 ≤ T) (hR : T ≤ R/8)
    (hw : 0 < W) (hw' : W ≤ T) (hr : 0 < r) (hr' : r ≤ 256*T)
    (hp : ‖p‖ ≤ 128*T) (hd : ‖d‖ = 1) : pack R T W r p d ∈ box := by
  have ht' := zero_lt_one.trans_le ht
  have hR' : 0 < R := by linarith
  have hz : ‖p/T‖ ≤ 128 := by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht',div_le_iff₀ ht']
    exact hp
  refine ⟨mem_closedBall_zero_iff.mpr hz,mem_sphere_zero_iff_norm.mpr hd,
    mem_closedBall_zero_iff.mpr ?_⟩
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 256)).mpr
  intro i
  fin_cases i
  · change ‖r/T‖ ≤ 256
    rw [Real.norm_eq_abs, abs_of_pos (div_pos hr ht'), div_le_iff₀ ht']
    exact hr'
  · change ‖T^2/(4*R^2)‖ ≤ 256
    rw [Real.norm_eq_abs, abs_of_pos (by positivity : 0 < T^2/(4*R^2)),
      div_le_iff₀ (by positivity : 0 < 4*R^2)]
    nlinarith [sq_le_sq₀ ht'.le hR'.le |>.2 (show T ≤ R by linarith)]
  · change ‖W/T‖ ≤ 256
    rw [Real.norm_eq_abs, abs_of_pos (div_pos hw ht'), div_le_iff₀ ht']
    linarith
  · exact damping_bound (r/W)
  · change ‖min r 4‖ ≤ 256
    rw [Real.norm_eq_abs, abs_of_pos (by positivity : 0 < min r 4)]
    linarith [min_le_right r 4]
  · change ‖min (r/W) 4‖ ≤ 256
    rw [Real.norm_eq_abs, abs_of_pos (by positivity : 0 < min (r/W) 4)]
    linarith [min_le_right (r/W) 4]

def leaf (i : Fin 6) (u : Frame) := u.2.2.2 i
def base (u : Frame) : ℂ := u.2.1 + leaf 0 u • u.1.1
def axis (u : Frame) : ℂ := u.2.2.1 + u.1.1 - u.1.2
def cut (i : Fin 6) (u : Frame) := window 1 (leaf i u • axis u)

def raw (u : Frame) :=
  leaf 2 u * rest (leaf 0 u) (leaf 1 u) (base u) (axis u) +
    leaf 3 u * (1 - cut 5 u) * angle (leaf 1 u) (base u) (axis u)

def trim (u : Frame) := (1 - cut 4 u) * raw u

lemma leaf_smooth (i : Fin 6) : ContDiff ℝ ∞ (leaf i) := by
  have h : ContDiff ℝ ∞ (fun u : Frame => u.2.2.2) := by fun_prop
  exact (contDiff_apply ℝ (fun _ : Fin 6 => ℝ) i).comp h

lemma base_smooth : ContDiff ℝ ∞ base := by
  have h : ContDiff ℝ ∞ (fun u : Frame => u.2.1) := by fun_prop
  have h1 : ContDiff ℝ ∞ (fun u : Frame => u.1.1) := by fun_prop
  exact h.add ((leaf_smooth 0).smul h1)

lemma axis_smooth : ContDiff ℝ ∞ axis := by
  unfold axis
  fun_prop

lemma cut_smooth (i : Fin 6) : ContDiff ℝ ∞ (cut i) :=
  (smooth_window 1).comp (f := fun u => leaf i u • axis u) ((leaf_smooth i).smul axis_smooth)

lemma raw_smooth {u : Frame} (hu : axis u ≠ 0) : ContDiffAt ℝ ∞ raw u := by
  have h0 := (leaf_smooth 0).contDiffAt (x := u)
  have h1 := (leaf_smooth 1).contDiffAt (x := u)
  have hz := base_smooth.contDiffAt (x := u)
  have hd := axis_smooth.contDiffAt (x := u)
  exact ((leaf_smooth 2).contDiffAt.mul (rest_smooth h0 h1 hz hd hu)).add
    (((leaf_smooth 3).contDiffAt.mul (contDiffAt_const.sub (cut_smooth 5).contDiffAt)).mul
      (angle_smooth h1 hz hd hu))

lemma axis_ne {u : Datum} (hu : u ∈ box) : axis ((0,0),u) ≠ 0 := by
  have hd : ‖u.2.1‖ = 1 := mem_sphere_zero_iff_norm.mp hu.2.1
  simp only [axis,add_zero,sub_zero]
  exact norm_ne_zero_iff.mp (by rw [hd]; norm_num)

lemma raw_bound : ∃ C : ℝ, 0 < C ∧ ∀ u ∈ box, |raw ((0,0),u)| ≤ C := by
  have hc : ContinuousOn (fun u : Datum => raw ((0,0),u)) box := by
    intro u hu
    exact ((raw_smooth (axis_ne hu)).continuousAt.comp (f := fun z => ((0,0),z))
      (x := u) (by fun_prop)).continuousWithinAt
  obtain ⟨B,hB⟩ := box_compact.exists_bound_of_continuousOn hc
  exact ⟨max 1 B,by positivity,fun u hu =>
    (Real.norm_eq_abs _).ge.trans ((hB u hu).trans (le_max_right _ _))⟩

lemma trim_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ u ∈ box, ∀ (H : ℂ → ℂ → ℝ) (p q : ℂ) (t A : ℝ),
      (∀ᶠ z : ℂ × ℂ in 𝓝 (0,0), H (p + t • z.1) (q + t • z.2) = A * trim (z,u)) →
      t^4 * |lapPair H p q| ≤ C * |A| := by
  apply lapPair_local_bound box_compact
  intro u hu
  have hh : ContDiffAt ℝ ∞ trim ((0,0),u) :=
    (contDiffAt_const.sub (cut_smooth 4).contDiffAt).mul (raw_smooth (axis_ne hu))
  exact hh.of_le (by simp)

end GSQ.Patch
