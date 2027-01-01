import Conjectures.EdgePublic.FerroCycleDensityMagnetization.SoloDisc

noncomputable section
namespace FTOD.CD.Solo
open Finset Press Press.Disc NormedSpace
open scoped Classical
variable {l : ℕ} {J : Type} [Fintype J] {β t : ℝ}

def probe (e : J → X l) (m : ℝ) (c : J → ℝ) (u : Col l) :=
  ∑ j, c j * (spinValue (u (e j)) - m)

def gen (e : J → X l) (β t m : ℝ) (c : J → ℝ) (z : ℂ) :=
  ∑ u, (diagLaw l β t u:ℂ) * Complex.exp (z * (probe e m c u:ℂ))

lemma nonzero {e : J → X l} (he : Function.Injective e) (hb : 0 < β) (ht : 0 < t)
    (m : ℝ) (c : J → ℝ) (hc : ∀ j, |c j| ≤ 1) (z : ℂ) (hz : ‖z‖ ≤ t/2) :
    gen e β t m c z ≠ 0 := by
  let w (x : X l) := ∑ j, if e j = x then z*c j else 0
  let r (x : X l) := Complex.exp (-((t:ℂ)+w x))
  have hr : Lee.Small r := by
    intro i
    have hh : ‖w i‖ ≤ t/2 := by
      by_cases h : ∃ j, e j = i
      · obtain ⟨j,rfl⟩ := h
        simp only [w,he.eq_iff,sum_ite_eq',mem_univ,ite_true,norm_mul, Complex.norm_real,Real.norm_eq_abs]
        exact (mul_le_of_le_one_right (norm_nonneg _) (hc j)).trans hz
      simp only [w,ite_eq_right (not_exists.mp h _),sum_const_zero,norm_zero]
      positivity
    rw [show r i = Complex.exp (-((t:ℂ)+w i)) from rfl,Complex.norm_exp,Real.exp_lt_one_iff,Complex.neg_re,
      Complex.add_re,Complex.ofReal_re]
    linarith only [ht,(abs_le.mp ((Complex.abs_re_le_norm _).trans hh)).1]
  let A := ∏ x, Complex.exp (((t:ℂ)+w x)/2 - w x*m)
  have h (u : Col l) :
      (Real.exp (t * spinSum u):ℂ) * Complex.exp (z * (probe e m c u:ℂ)) =
        A * ∏ x, Lee.tag (r x) (u x) := by
    rw [Complex.ofReal_exp,← Complex.exp_add]
    have hh : ((t * spinSum u:ℝ):ℂ) + z * (probe e m c u:ℂ) =
        ∑ x, ((t:ℂ) * spinValue (u x) + w x * ((spinValue (u x)-m:ℝ):ℂ)) := by
      simp only [sum_add_distrib,spinSum,Complex.ofReal_mul,Complex.ofReal_sum,
        ← Finset.mul_sum,add_right_inj]
      simp only [probe,w,sum_mul,ite_mul,zero_mul]
      rw [sum_comm]
      simp only [sum_ite_eq,mem_univ,ite_true,Complex.ofReal_sum,Complex.ofReal_mul,
        Finset.mul_sum,mul_assoc]
    rw [hh,Complex.exp_sum]
    exact (prod_congr rfl (fun x _ => one_exp t m (w x) (u x))).trans prod_mul_distrib
  have H : gen e β t m c z = A * diagVal (exp (spinH l β)) r / (part l β t:ℂ) := by
    rw [gen,diagVal,Finset.mul_sum,Finset.sum_div]
    refine sum_congr rfl fun u _ => ?_
    rw [diagLaw,tilted_eq,Complex.ofReal_div,Complex.ofReal_mul,div_mul_eq_mul_div,
      mul_right_comm _ _ (Complex.exp _),h]
    ring1
  rw [H]
  exact div_ne_zero (mul_ne_zero (prod_ne_zero_iff.mpr fun _ _ => Complex.exp_ne_zero _)
    (diag_ne (heat_stable l hb) hr)) (Complex.ofReal_ne_zero.mpr (part_pos l hb t).ne')

lemma real_gen (e : J → X l) (β t m : ℝ) (c : J → ℝ) (d : ℝ) :
    gen e β t m c d =
      ((∑ u, diagLaw l β t u * Real.exp (d * probe e m c u) : ℝ) : ℂ) := by
  simp only [gen,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_exp]

theorem solo_cost {e : J → X l} (he : Function.Injective e) (hb : 0 < β) (ht : 0 < t)
    (c : J → ℝ) (hc : ∀ j, |c j| ≤ 1) {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ t/2/2) :
    (∑ u, diagLaw l β t u * Real.exp (d*probe e (Axis.mean l β t (spinZ (0:X l))) c u)) ≤
      Real.exp (16*d^2*Fintype.card J/t) := by
  let m := Axis.mean l β t (spinZ (0 : X l))
  have hm := magnet l hb t
  let F := gen e β t m c
  have he' : (∑ u, diagLaw l β t u * Real.exp (d*probe e m c u)) ≤ ‖F d‖ := by
    rw [show F = gen e β t m c from rfl,real_gen,Complex.norm_real, Real.norm_eq_abs]
    exact le_abs_self _
  apply he'.trans
  have hs : ∀ z ∈ Metric.sphere (0:ℂ) (t/2), ‖F z‖^2 ≤
        Real.exp (2*t*Fintype.card J) := by
    intro z hz
    rw [Metric.mem_sphere,dist_zero_right] at hz
    have hu : ‖F z‖ ≤ Real.exp (t*Fintype.card J) := by
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ u : Col l, diagLaw l β t u * Real.exp (t*Fintype.card J) := by
          refine sum_le_sum fun u _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Disc.mass_nonneg hb t u),
            Complex.norm_exp]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Disc.mass_nonneg hb t u)
          apply (Complex.re_le_norm _).trans
          rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,hz]
          refine mul_le_mul (by linarith : t/2 ≤ t) ?_ (abs_nonneg _) ht.le
          refine (abs_sum_le_sum_abs _ _).trans ?_
          have h (j : J) : |c j * (spinValue (u (e j)) - m)| ≤ 1 := by
            rw [abs_mul]
            apply (mul_le_of_le_one_left (abs_nonneg _) (hc j)).trans
            apply (abs_sub _ _).trans
            rw [abs_spin]
            exact (add_le_add le_rfl hm).trans (by norm_num)
          simpa using sum_le_sum (s:=univ) (fun j _ => h j)
        _ = _ := by rw [← sum_mul,mass_one l hb,one_mul]
    apply (pow_le_pow_left₀ (norm_nonneg _) hu 2).trans
    rw [sq,← Real.exp_add];exact le_of_eq (by congr 1;ring1)
  have h0 : ‖F 0‖^2 ≤ Real.exp 0 := by
    simp only [F,gen,zero_mul,Complex.exp_zero,mul_one,← Complex.ofReal_sum,
      mass_one l hb,Complex.ofReal_one,norm_one,one_pow,Real.exp_zero,le_refl]
  have hp := signed_one F (by positivity : 0 < t/2) hd hd'
    (fun _ _ => Finset.analyticAt_fun_sum _ fun u _ => analyticAt_const.fun_mul
      (analyticAt_id.fun_mul analyticAt_const).cexp')
    (fun z hz => nonzero he hb ht m c hc z
      (by simpa only [Metric.mem_closedBall,dist_zero_right] using hz)) h0 hs
  rw [norm_mul] at hp
  have hl : 1 ≤ ‖F (-(d:ℂ))‖ := by
    change 1 ≤ ‖gen e β t m c (-(d:ℂ))‖
    rw [← Complex.ofReal_neg,real_gen,Complex.norm_real,Real.norm_eq_abs]
    refine le_trans ?_ (le_abs_self _)
    have h : (∑ u, diagLaw l β t u * probe e m c u) = 0 := by
      unfold probe
      simp only [Finset.mul_sum]
      rw [sum_comm]
      exact sum_eq_zero fun j _ => by
        simp only [mul_left_comm (diagLaw l β t _) (c j), ← Finset.mul_sum,
          m,sum_centered l hb,mul_zero]
    calc
      1 = ∑ u : Col l, diagLaw l β t u * (-d * probe e m c u + 1) := by
        simp only [mul_add,mul_one,mul_left_comm (diagLaw l β t _) (-d),sum_add_distrib,
          ← Finset.mul_sum,h,mass_one l hb,mul_zero,zero_add]
      _ ≤ _ := sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (Real.add_one_le_exp _)
        (Disc.mass_nonneg hb t u)
  refine (le_mul_of_one_le_right (norm_nonneg _) hl).trans (hp.trans ?_)
  rw [Real.exp_le_exp]
  exact le_of_eq (by field_simp; ring1)

end FTOD.CD.Solo
