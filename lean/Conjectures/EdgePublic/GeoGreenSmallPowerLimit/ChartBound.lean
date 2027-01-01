import Conjectures.EdgePublic.GeoGreenSmallPowerLimit.GreenChart
import Conjectures.EdgePublic.GeoGreenSmallPowerLimit.Packing

noncomputable section
namespace GLim.Heat
open MeasureTheory Real Finset
open scoped Real

variable {n : ℕ} {v H k δ : ℝ} {f : ℂ → ℝ}

def pairs (a : ℝ) (x : Fin n → Y) (I : Finset (Fin n)) :=
  ∑ i ∈ I, field a x I (x i)

lemma taper_range (hk : 0 < k) (w x : Y) : 0 ≤ taper k (dot w x) ∧ taper k (dot w x) ≤ 1 := by
  rw [taper]
  split
  · exact ⟨(g_pos _ _).le, exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk.le) (sub_nonneg.mpr (dot_range w x).2))⟩
  exact ⟨le_rfl,zero_le_one⟩

private lemma taper_lower_sq (hk : 0 < k) (hd : 0 < δ) (_hd1 : δ ≤ 1) (w x : Y) :
    g ((2+δ)*k) (dot w x) - exp (-k*δ/2) ≤ taper k (dot w x)^2 := by
  rw [taper]
  split
  · rw [sq,g,g,← exp_add]
    refine (sub_le_self _ (exp_pos _).le).trans (exp_le_exp.mpr ?_)
    linarith only [mul_nonneg (mul_pos hd hk).le (sub_nonneg.mpr (dot_range w x).2)]
  next h =>
    rw [sq,zero_mul,sub_nonpos, g,exp_le_exp]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ (2+δ)*k) (le_of_not_gt h)]

private lemma compare_pair (hv : 0 < v) (hH : 0 < H) (hk : 0 < k)
    (hf : ∀ z, f z ≤ exp (-v*‖z‖^2)) (w x y : Y) :
    taper k (dot w x) * taper k (dot w y) * f (stereo H w x - stereo H w y) ≤
      (g (2*k) (dot w x) + g (2*k) (dot w y))/2 * g (2*v*H^2) (dot x y) := by
  have hn := (g_pos (2*v*H^2) (dot x y)).le
  have hn' := mul_nonneg (div_nonneg (add_nonneg (g_pos (2*k) (dot w x)).le
    (g_pos (2*k) (dot w y)).le) (by norm_num : (0:ℝ) ≤ 2)) hn
  by_cases hx : 0 < dot w x
  · by_cases hy : 0 < dot w y
    · have hb : f (stereo H w x - stereo H w y) ≤ g (2*v*H^2) (dot x y) := by
        apply (hf _).trans
        rw [g,exp_le_exp,dot_dist]
        have he := pow_le_pow_left₀ (by positivity : 0 ≤ H*dist x y)
          (stereo_expands hH hx hy) 2
        linarith only [mul_le_mul_of_nonneg_left he hv.le]
      refine (mul_le_mul_of_nonneg_left hb (mul_nonneg (taper_range hk w x).1
        (taper_range hk w y).1)).trans (mul_le_mul_of_nonneg_right ?_ hn)
      nlinarith only [sq_nonneg (taper k (dot w x)-taper k (dot w y)),
        taper_sq k (dot w x),taper_sq k (dot w y)]
    simp only [taper,ite_eq_right hy,mul_zero,zero_mul]
    exact hn'
  simp only [taper,ite_eq_right hx,zero_mul]
  exact hn'

private lemma pair_correct (I : Finset (Fin n)) (z : Fin n → ℂ)
    (c : Fin n → ℝ) (f : ℂ → ℝ) :
    (∑ i ∈ I, ∑ j ∈ I, c i * c j * f (z i - z j)) +
    (1-f 0) * (∑ i ∈ I, c i ^ 2) =
    ∑ i ∈ I, ∑ j ∈ I, (c i * c j * f (z i - z j) + if i = j then (1-f 0)*c i^2 else 0) := by
  simp only [sum_add_distrib,mul_sum]
  congr 1
  apply sum_congr rfl
  intro i hi
  simp [hi]

lemma chart_compare (hv : 0 < v) (hH : 0 < H) (hk : 0 < k)
    (hf : ∀ z, f z ≤ exp (-v*‖z‖^2)) (x : Fin n → Y) (I : Finset (Fin n)) (w : Y) :
    let c := fun i => taper k (dot w (x i))
    let z := fun i => stereo H w (x i)
    (∑ i ∈ I, ∑ j ∈ I, c i * c j * f (z i - z j)) +
      (1-f 0) * (∑ i ∈ I, c i ^ 2) ≤
    ∑ i ∈ I, g (2*k) (dot w (x i)) * field (2*v*H^2) x I (x i) := by
  intro c z
  let M := fun i j => g (2*k) (dot w (x i)) * g (2*v*H^2) (dot (x i) (x j))
  rw [pair_correct]
  have he : (∑ i ∈ I, ∑ j ∈ I, (M i j + M j i)/2) = ∑ i ∈ I, ∑ j ∈ I, M i j := by
    simp only [← sum_div,sum_add_distrib]
    rw [Finset.sum_comm (f := fun i j => M j i)]
    ring
  simp only [field,mul_sum]
  change _ ≤ ∑ i ∈ I, ∑ j ∈ I, M i j
  rw [← he]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  by_cases h : i = j
  · subst j
    simp only [ite_true,sub_self,M,dot_self,show g (2*v*H^2) 1 = 1 by simp [g]]
    change c i * c i * f 0 + (1-f 0)*c i^2 ≤ _
    linarith only [show c i ^ 2 ≤ g (2*k) (dot w (x i)) from taper_sq _ _]
  rw [ite_eq_right h, add_zero]
  refine (compare_pair hv hH hk hf w (x i) (x j)).trans_eq ?_
  unfold M
  rw [dot_comm (x j) (x i)]
  ring

/-- The planar inequality can be applied separately at every chart center. -/
theorem average_chart (hv : 0 < v) (hH : 0 < H) (hk : 0 < k)
    (hd : 0 < δ) (hd1 : δ ≤ 1) (hf : ∀ z, f z ≤ exp (-v*‖z‖^2))
    {A B : ℝ} (hA : 0 ≤ A) (x : Fin n → Y) (I : Finset (Fin n))
    (hlp : ∀ (z : Fin n → ℂ) (c : Fin n → ℝ), (∀ i, 0 ≤ c i ∧ c i ≤ 1) →
      A * (∑ i ∈ I, c i * exp (-‖z i‖^2 / (2*H^2/k))) - B ≤
       ∑ i ∈ I, ∑ j ∈ I, c i * c j * f (z i - z j)) :
    (A + 1 - f 0) * (I.card * (mass ((2+δ)*k) - exp (-k*δ/2))) - B ≤
      mass (2*k) * pairs (2*v*H^2) x I := by
  have h₀ : 0 ≤ 1-f 0 := sub_nonneg.mpr (by simpa using hf 0)
  let F (w : Y) := field ((2+δ)*k) x I w - I.card * exp (-k*δ/2)
  let R (i : Fin n) (w : Y) := g (2*k) (dot w (x i)) * field (2*v*H^2) x I (x i)
  have h (w : Y) : (A + 1 - f 0) * F w - B ≤ ∑ i ∈ I, R i w := by
    let c := fun i => taper k (dot w (x i))
    let z := fun i => stereo H w (x i)
    have e : F w = ∑ i ∈ I, (g ((2+δ)*k) (dot w (x i)) - exp (-k*δ/2)) := by
      simp only [F,field,sum_sub_distrib,sum_const,nsmul_eq_mul]
    have h₁ : F w ≤ ∑ i ∈ I, c i * exp (-‖z i‖^2 / (2*H^2/k)) := by
      rw [e]
      exact sum_le_sum fun i _ => taper_lower hH hk hd hd1 w (x i)
    have h₂ : F w ≤ ∑ i ∈ I, c i ^ 2 := by
      rw [e]
      exact sum_le_sum fun i _ => taper_lower_sq hk hd hd1 w (x i)
    refine le_trans ?_ (chart_compare hv hH hk hf x I w)
    have hp := hlp z c (fun i => taper_range hk w (x i))
    change _ ≤ (∑ i ∈ I, ∑ j ∈ I, c i * c j * f (z i - z j)) + (1-f 0) * (∑ i ∈ I, c i ^ 2)
    linarith only [hp, mul_le_mul_of_nonneg_left h₁ hA,mul_le_mul_of_nonneg_left h₂ h₀]
  have hi : Integrable (field ((2+δ)*k) x I) μ := ci (field_cont _ _ _)
  have hj : Integrable F μ := hi.sub (integrable_const _)
  have hr (i) : Integrable (R i) μ := by apply ci; unfold R g dot; fun_prop
  have hm := integral_mono ((hj.const_mul (A+1-f 0)).sub (integrable_const B))
    (integrable_finsetSum I (fun i _ => hr i)) h
  simp only [Pi.sub_apply] at hm
  rw [integral_sub (hj.const_mul _) (integrable_const _),integral_const_mul,
    integral_finsetSum I (fun i _ => hr i)] at hm
  have he (i) : (∫ w, R i w ∂μ) = mass (2*k) * field (2*v*H^2) x I (x i) := by
    unfold R
    simp_rw [dot_comm _ (x i)]
    rw [integral_mul_const,g_mass (by positivity)]
    rfl
  unfold F at hm
  rw [integral_sub hi (integrable_const _),field_mass (by positivity)] at hm
  simpa only [he,integral_const,probReal_univ,one_smul, pairs,mul_sum,mul_sub] using hm

end GLim.Heat
end
