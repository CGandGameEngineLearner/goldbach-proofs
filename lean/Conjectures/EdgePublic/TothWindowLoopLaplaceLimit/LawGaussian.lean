import Mathlib

noncomputable section
namespace TothWindowLaw

open ProbabilityTheory MeasureTheory BrownianReal
open scoped NNReal

abbrev Time := Set.Icc (0 : ℚ) 1
abbrev RealPath := ℝ≥0 → ℝ
abbrev Paths (d : ℕ) := Fin 1 → Time → Fin d → ℝ

def time (t : Time) : ℝ≥0 := ⟨(t.val : ℝ), by exact_mod_cast t.property.1⟩

lemma time_le (t : Time) : time t ≤ 1 := by
  change (t.val : ℝ) ≤ ((1 : ℝ≥0) : ℝ)
  rw [NNReal.coe_one]
  exact_mod_cast t.property.2

abbrev brownian : Measure RealPath :=
  projectiveLimit (α := fun _ : ℝ≥0 => ℝ) projectiveFamily
    isProjectiveMeasureFamily_projectiveFamily

abbrev B (s : ℝ≥0) (w : RealPath) : ℝ := w s

lemma brownian_law : IsPreBrownianReal B brownian where
  hasLaw I :=
    ⟨I.measurable_restrict.aemeasurable,
      isProjectiveLimit_projectiveLimit isProjectiveMeasureFamily_projectiveFamily I⟩

def bridge (t : Time) (w : RealPath) : ℝ :=
  Real.sqrt 2 * (B (time t) w - (t.val : ℝ) * B 1 w)

lemma bridge_gaussian : IsGaussianProcess bridge brownian := by
  classical
  refine brownian_law.isGaussianProcess.of_isGaussianProcess fun t =>
    ⟨{time t, 1},
      { toFun x := Real.sqrt 2 * (x ⟨time t, by simp⟩ - (t.val : ℝ) * x ⟨1, by simp⟩)
        map_add' x y := by simp; ring
        map_smul' c x := by simp; ring },
      fun _ => rfl⟩

lemma memB (s : ℝ≥0) : MemLp (B s) 2 brownian :=
  (brownian_law.isGaussianProcess.hasGaussianLaw_eval s).memLp_two

lemma mean_bridge (t : Time) : (∫ w, bridge t w ∂brownian) = 0 := by
  unfold bridge
  rw [integral_const_mul, integral_sub (brownian_law.integrable_eval _)
    ((brownian_law.integrable_eval _).const_mul _), integral_const_mul,
    brownian_law.integral_eval, brownian_law.integral_eval]
  ring

lemma cov_bridge (s t : Time) :
    cov[bridge s, bridge t; brownian] =
      2 * (min (s.val : ℝ) (t.val : ℝ) - (s.val : ℝ) * (t.val : ℝ)) := by
  unfold bridge
  rw [covariance_const_mul_left, covariance_const_mul_right,
    covariance_fun_sub_fun_sub (memB _) ((memB _).const_mul _) (memB _) ((memB _).const_mul _)]
  simp only [covariance_const_mul_left, covariance_const_mul_right, brownian_law.covariance_eval,
    min_eq_left (time_le s), min_eq_right (time_le t), min_self, NNReal.coe_one,
    NNReal.coe_min]
  simp only [show ∀ t : Time, (time t : ℝ) = (t.val : ℝ) from fun _ => rfl]
  have h : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  linear_combination (min (s.val : ℝ) (t.val : ℝ) - (s.val : ℝ) * (t.val : ℝ)) * h

variable {n d : ℕ}

def one (t : Fin n → Time) (u : Fin n → ℝ) (w : RealPath) : ℝ :=
  ∑ j, u j * bridge (t j) w

lemma one_law (t : Fin n → Time) (u : Fin n → ℝ) :
    HasGaussianLaw (one t u) brownian :=
  ((bridge_gaussian.comp_right t).smul u).hasGaussianLaw_fun_sum

lemma one_mean (t : Fin n → Time) (u : Fin n → ℝ) :
    (∫ w, one t u w ∂brownian) = 0 := by
  unfold one
  rw [integral_finsetSum _ (fun i _ =>
    (bridge_gaussian.hasGaussianLaw_eval (t i)).integrable.const_mul (u i))]
  simp only [integral_const_mul, mean_bridge, mul_zero, Finset.sum_const_zero]

def scalar (t : Fin n → Time) (u : Fin n → ℝ) : ℝ :=
  ∑ j, ∑ l, u j * u l * (min ((t j).val : ℝ) ((t l).val : ℝ) -
    ((t j).val : ℝ) * ((t l).val : ℝ))

lemma one_var (t : Fin n → Time) (u : Fin n → ℝ) :
    Var[one t u; brownian] = 2 * scalar t u := by
  have hm (j : Fin n) : MemLp (fun w => u j * bridge (t j) w) 2 brownian :=
    (bridge_gaussian.hasGaussianLaw_eval (t j)).memLp_two.const_mul _
  rw [show one t u = (fun w => ∑ j, u j * bridge (t j) w) from rfl,
    variance_fun_sum hm, scalar, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [covariance_const_mul_left, covariance_const_mul_right, cov_bridge]
  ring

lemma one_char (t : Fin n → Time) (u : Fin n → ℝ) :
    (∫ w, Complex.exp (Complex.I * (one t u w : ℂ)) ∂brownian) =
      (Real.exp (-scalar t u) : ℂ) := by
  have h := (one_law t u).charFun_map_eq 1
  rw [charFun_apply_real, integral_map (one_law t u).aemeasurable (by fun_prop)] at h
  simp only [Complex.ofReal_one, one_mul, RCLike.inner_apply,
    conj_trivial, mul_one, one_mean, one_var] at h
  rw [Complex.ofReal_exp]
  convert h using 1
  · refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    simp only [mul_comm Complex.I]
  · push_cast
    congr 1
    ring


def toPaths (w : Fin d → RealPath) : Paths d :=
  fun _ t a => bridge t (w a)

lemma toPaths_meas : Measurable (toPaths (d := d)) := by
  refine measurable_pi_iff.mpr fun _ => measurable_pi_iff.mpr fun t =>
    measurable_pi_iff.mpr fun a => ?_
  unfold toPaths bridge B
  fun_prop

abbrev joint (d : ℕ) := Measure.pi (fun _ : Fin d => brownian)

def law (d : ℕ) : Measure (Paths d) := (joint d).map toPaths

instance law_probability (d : ℕ) : IsProbabilityMeasure (law d) :=
  ⟨by rw [law, Measure.map_apply toPaths_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

lemma law_eval (t : Fin n → Time) (u : Fin n → Fin d → ℝ) :
    (∫ w, Complex.exp (Complex.I *
      ((∑ j, ∑ a, u j a * w 0 (t j) a : ℝ) : ℂ)) ∂law d) =
      ((Real.exp (-(∑ j, ∑ l, ∑ a, u j a * u l a *
        (min ((t j).val : ℝ) ((t l).val : ℝ) - ((t j).val : ℝ) * ((t l).val : ℝ))))) : ℂ) := by
  let f (a : Fin d) (w : RealPath) := Complex.exp (Complex.I *
    (one t (fun j => u j a) w : ℂ))
  have factor (w : Fin d → RealPath) :
      Complex.exp (Complex.I * ((∑ j, ∑ a, u j a * toPaths w 0 (t j) a : ℝ) : ℂ)) =
      ∏ a, f a (w a) := by
    rw [Finset.sum_comm, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
    rfl
  rw [law, integral_map toPaths_meas.aemeasurable (by apply Measurable.aestronglyMeasurable; fun_prop)]
  simp_rw [factor]
  rw [integral_fintype_prod_eq_prod f]
  unfold f
  simp_rw [one_char]
  rw [← Complex.ofReal_prod, ← Real.exp_sum, Finset.sum_neg_distrib]
  congr 3
  unfold scalar
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

end TothWindowLaw
