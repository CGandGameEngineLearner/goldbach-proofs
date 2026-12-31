import Conjectures.EdgePublic.GeoGreenSmallPowerLimit.Green

noncomputable section
namespace GLim.Heat
open MeasureTheory Set Filter Topology Metric
open scoped ComplexConjugate Real

private def den (w x : Y) := (lift x).1*conj (lift w).1 + (lift x).2*conj (lift w).2
def stereo (H : ℝ) (w x : Y) :=
  ((2*H:ℝ):ℂ) * lin (lift x) (lift w) / den w x

private lemma den_sq (w x : Y) : ‖den w x‖^2 = (1+dot w x)/2 := by
  rw [den,dot_lift,dot_comm]

private lemma den_ne {w x : Y} (hx : 0 < dot w x) : den w x ≠ 0 := by
  intro h
  have hs := den_sq w x
  rw [h,norm_zero] at hs
  linarith

private lemma den_le (w x : Y) : ‖den w x‖ ≤ 1 := by
  nlinarith [den_sq w x,(dot_range w x).2]

lemma stereo_sq {H : ℝ} (hH : 0 < H) {w x : Y} (_hx : 0 < dot w x) :
    ‖stereo H w x‖^2 = 4*H^2*(1-dot w x)/(1+dot w x) := by
  rw [stereo,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity),
    div_pow,mul_pow,den_sq,lin_dist,dist_comm x w]
  have he : (dist w x / 2)^2 = (1-dot w x)/2 := by rw [dot_dist]; ring
  rw [he]
  field_simp
  ring

private lemma determinant (w x y : Y) :
    lin (lift x) (lift w)*den w y - lin (lift y) (lift w)*den w x =
      lin (lift x) (lift y) := by
  have h : (lift w).1*conj (lift w).1 + (lift w).2*conj (lift w).2 = 1 := by
    rw [Complex.mul_conj,Complex.mul_conj,Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq,← Complex.ofReal_add,unit_lift,Complex.ofReal_one]
  unfold lin den
  linear_combination ((lift x).1 * (lift y).2 - (lift x).2 * (lift y).1) * h

lemma stereo_expands {H : ℝ} (hH : 0 < H) {w x y : Y}
    (hx : 0 < dot w x) (hy : 0 < dot w y) :
    H * dist x y ≤ ‖stereo H w x - stereo H w y‖ := by
  have h1 := den_ne hx
  have h2 := den_ne hy
  have hd : 0 < ‖den w x * den w y‖ := norm_pos_iff.mpr (mul_ne_zero h1 h2)
  have hl : ‖den w x * den w y‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (den_le w x)).trans (den_le w y)
  rw [stereo,stereo,div_sub_div _ _ h1 h2,mul_assoc,
    mul_comm (den w x) (((2*H:ℝ):ℂ)*lin (lift y) (lift w)),mul_assoc ((2*H:ℝ):ℂ),
    ← mul_sub,determinant,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (by positivity),lin_dist,le_div_iff₀ hd]
  exact (mul_le_of_le_one_right (by positivity) hl).trans_eq (by ring)

def taper (k t : ℝ) := if 0 < t then g k t else 0

lemma taper_nonneg (k t : ℝ) : 0 ≤ taper k t := by
  unfold taper
  split
  · exact (g_pos _ _).le
  exact le_rfl

lemma taper_sq (k t : ℝ) : taper k t ^ 2 ≤ g (2*k) t := by
  unfold taper
  split
  · rw [sq,g,g,← Real.exp_add]
    exact le_of_eq (by congr 1; ring)
  simpa using (g_pos (2*k) t).le

private lemma taper_near {H k δ t : ℝ} (hH : 0 < H) (hk : 0 < k) (hd : 0 < δ)
    (ht : 0 < t) (ht1 : t ≤ 1) (hn : 1-t ≤ δ/2) :
    g ((2+δ)*k) t ≤ taper k t * Real.exp (-(4*H^2*(1-t)/(1+t))/(2*H^2/k)) := by
  have he : -(4*H^2*(1-t)/(1+t))/(2*H^2/k) = -(2*k*(1-t)/(1+t)) := by
    field_simp
    ring
  have h1 : 2*k*(1-t)/(1+t) ≤ (1+δ)*k*(1-t) := by
    rw [div_le_iff₀ (by positivity)]
    have h : 2 ≤ (1+δ)*(1+t) := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right h (mul_nonneg hk.le (sub_nonneg.mpr ht1))]
  rw [he,taper,ite_eq_left ht,g,g,← Real.exp_add,Real.exp_le_exp]
  linarith

theorem taper_lower {H k δ : ℝ} (hH : 0 < H) (hk : 0 < k) (hd : 0 < δ)
    (hd1 : δ ≤ 1) (w x : Y) :
    g ((2+δ)*k) (dot w x) - Real.exp (-k*δ/2) ≤
      taper k (dot w x) * Real.exp (-‖stereo H w x‖^2/(2*H^2/k)) := by
  rcases le_total (1-dot w x) (δ/2) with h|h
  · have hv : 0 < dot w x := by linarith
    rw [stereo_sq hH hv]
    exact (sub_le_self _ (Real.exp_pos _).le).trans (taper_near hH hk hd hv (dot_range w x).2 h)
  have hl : g ((2+δ)*k) (dot w x) ≤ Real.exp (-k*δ/2) := by
    rw [g,Real.exp_le_exp]
    have ht : δ/2 ≤ (2+δ)*(1-dot w x) :=
      h.trans (le_mul_of_one_le_left (sub_nonneg.mpr (dot_range w x).2) (by linarith))
    linarith only [mul_le_mul_of_nonneg_left ht hk.le]
  exact (sub_nonpos.mpr hl).trans (mul_nonneg (taper_nonneg _ _) (Real.exp_pos _).le)

end GLim.Heat
end
