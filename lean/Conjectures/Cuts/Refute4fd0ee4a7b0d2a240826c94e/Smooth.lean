import Conjectures.Cuts.Refute4fd0ee4a7b0d2a240826c94e.Stripes
import Conjectures.Cuts.Refute4fd0ee4a7b0d2a240826c94e.Jumps

/- A uniform estimate for the discrete floor remainder by averaging on
logarithmic intervals and accounting separately for the jumps. -/
noncomputable section
namespace Quarter
open MeasureTheory Finset
open scoped Classical

def saw (y : ℝ) := (⌊y⌋₊:ℝ) - y
lemma saw_le {y : ℝ} (hy : 0 ≤ y) : |saw y| ≤ 1 :=
  abs_le.mpr (by unfold saw; constructor <;> linarith [Nat.floor_le hy,Nat.lt_floor_add_one y])

variable {z δ F U Q B l u : ℝ}

lemma saw_change {m v : ℝ} (hm : 0 < m) (hz : 0 ≤ z) (hd : 0 ≤ δ)
    (hf : z/m ≤ F) (hv : v ∈ Set.Ioc (Real.log m) (Real.log m+δ)) :
    |saw (z/m) - saw (z*Real.exp (-v))| ≤ F*δ + jumps δ (z/m) := by
  have hl : z/m * Real.exp (-δ) ≤ z*Real.exp (-v) := by
    rw [div_eq_mul_inv,mul_assoc,←Real.exp_log hm,←Real.exp_neg,←Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hv.2])) hz
  have hu : z*Real.exp (-v) ≤ z/m := by
    rw [div_eq_mul_inv,←Real.exp_log hm,←Real.exp_neg]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hv.1])) hz
  have ht : z/m - z*Real.exp (-v) ≤ F*δ := by
    nlinarith only [hl,mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-δ))
      (by positivity : 0 ≤ z/m),mul_le_mul_of_nonneg_right hf hd]
  have hf1 : (⌊z/m * Real.exp (-δ)⌋₊:ℝ) ≤ ⌊z*Real.exp (-v)⌋₊ := by
    exact_mod_cast Nat.floor_mono hl
  have hf2 : (⌊z*Real.exp (-v)⌋₊:ℝ) ≤ ⌊z/m⌋₊ := by exact_mod_cast Nat.floor_mono hu
  unfold saw jumps
  exact abs_le.mpr (by constructor <;> linarith [mul_nonneg (show 0 ≤ F from le_trans (by positivity) hf) hd])

variable {ι : Type*} {T : Finset ι} {m : ι → ℕ} {a : ι → ℝ}

def xi (m : ι → ℕ) (i : ι) := Real.log (m i)
def remainder (T : Finset ι) (m : ι → ℕ) (a : ι → ℝ) (z : ℝ) :=
  ∑ i ∈ T, a i * saw (z / m i)

lemma avg_saw (hz : 0 ≤ z) (hd : 0 < δ)
    (hm : ∀ i ∈ T, (0:ℝ) < m i ∧ z / (m i:ℝ) ≤ F)
    (ha : ∀ i ∈ T, |a i| ≤ Q) :
    δ * |remainder T m a z| ≤ (∫ v, |stripes T (xi m) a δ v|) +
      δ * (F * δ * (∑ i ∈ T, |a i|) + Q * ∑ i ∈ T, jumps δ (z / m i)) := by
  let c (i : ι) := a i * saw (z/m i)
  let b (i : ι) := F * δ * |a i| + Q * jumps δ (z/m i)
  have h (v : ℝ) : |stripes T (xi m) c δ v| ≤
      |stripes T (xi m) a δ v| + stripes T (xi m) b δ v := by
    let f := saw (z*Real.exp (-v))
    have h₀ : |f| ≤ 1 := saw_le (by positivity)
    have h₁ : |stripes T (xi m) a δ v * f| ≤ |stripes T (xi m) a δ v| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) h₀
    have tri (A B : ℝ) : |A| ≤ |B| + |A-B| := by
      simpa using abs_add_le B (A-B)
    refine (tri _ _).trans (add_le_add h₁ ?_)
    unfold stripes
    rw [sum_mul,←sum_sub_distrib]
    refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i hi => ?_)
    have he : c i * stripe (xi m i) δ v - a i * stripe (xi m i) δ v * f =
        a i * (saw (z/m i)-f) * stripe (xi m i) δ v := by unfold c; ring
    rw [he,abs_mul,abs_of_nonneg (stripe_nn ..),abs_mul]
    by_cases hv : v ∈ Set.Ioc (xi m i) (xi m i+δ)
    · have hs : |saw (z/m i)-f| ≤ F*δ + jumps δ (z/m i) :=
        saw_change (hm i hi).1 hz hd.le (hm i hi).2 hv
      refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hs (abs_nonneg _)).trans ?_)
        (stripe_nn ..)
      have hnj : 0 ≤ jumps δ (z/m i) := by
        unfold jumps; apply sub_nonneg.mpr
        exact_mod_cast Nat.floor_mono (mul_le_of_le_one_right (by positivity : 0 ≤ z/(m i:ℝ))
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hd.le)))
      unfold b
      linarith only [mul_le_mul_of_nonneg_right (ha i hi) hnj]
    · simp [stripe,hv]
  have h' := integral_mono ((stripes_int T (xi m) c δ).abs)
    ((stripes_int T (xi m) a δ).abs.add (stripes_int T (xi m) b δ)) h
  simp only [Pi.add_apply] at h'
  have he := (abs_integral_le_integral_abs (f:=stripes T (xi m) c δ)).trans h'
  rw [stripes_mass _ _ _ hd.le,abs_mul,abs_of_pos hd,
    integral_add (stripes_int T (xi m) a δ).abs (stripes_int T (xi m) b δ),
    stripes_mass _ _ _ hd.le] at he
  simpa only [remainder,c,b,sum_add_distrib,←mul_sum] using he

lemma smooth_discrete (hinj : Set.InjOn m (↑T : Set ι)) (hd : 0 < δ) (hz : 0 ≤ z)
    (hU : 0 ≤ U) (hF : 0 ≤ F) (hQ : 0 ≤ Q) (hB : 0 < B) (hlu : l ≤ u)
    (hm : ∀ i ∈ T, (0:ℝ) < m i ∧ (m i:ℝ) ≤ U ∧ z / (m i:ℝ) ≤ F)
    (hx : ∀ i ∈ T, l ≤ xi m i ∧ xi m i+δ ≤ u) (ha : ∀ i ∈ T, |a i| ≤ Q)
    (hf : FreqBound T (xi m) a δ B) :
    |remainder T m a z| ≤ (u-l+energyConst) * B / Real.sqrt δ +
      (F * δ * (∑ i ∈ T, |a i|) + Q * (F * (1+δ*U))) := by
  have h := avg_saw hz hd (fun i hi => ⟨(hm i hi).1,(hm i hi).2.2⟩) ha
  have hp := jumps_total hinj hd.le hz hU hF hm
  have he := stripes_l1 T _ _ hB hd hlu hx hf
  refine le_of_mul_le_mul_left (h.trans ?_) hd
  conv_rhs => rw [mul_add]
  refine add_le_add (he.trans ?_) (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hp hQ)) hd.le)
  have hδ := Real.sqrt_pos.mpr hd
  exact le_of_eq (by field_simp; rw [Real.sq_sqrt hd.le])
end Quarter
