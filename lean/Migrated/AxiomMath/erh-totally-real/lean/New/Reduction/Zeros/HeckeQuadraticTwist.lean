import Lib.Analytic.QuadraticTwist
import Lib.ClassField.HeckeL.EulerProduct
import Lib.ClassField.Global.QuadraticHeckeFamily
import New.Reduction.Zeros.Criterion

/-!
# Quadratic-twist zero-density estimate over arbitrary totally real number fields

This file develops the analogue over an arbitrary number field `k` (in particular, non-abelian
totally real `k`) of `Lib.Analytic.QuadraticTwist` (`erh-9`'s Theorem E, `W_0`-fold variant without
Goldmakher–Louvel or Phragmén–Lindelöf convexity):

1. **Archimedean convolution weights (`heckeWeight`, `heckeGamma`)**: `n`-fold multiplicative
   convolution of `gaussianMonomial j`, proving rapid decay `(W)` (`exists_heckeWeight_le_rpow`),
   Mellin transform `(M)` (`hasMellin_heckeWeight`), and the uniform positive lower bound on
   `(0, 2]` for the trivial-type weight `W_0` (`exists_pos_le_heckeWeight_zero`).
2. **Ideal Möbius function & ideal theta series (`idealMoebius`, `idealThetaSeries`, `idealTheta`)**:
   Dirichlet inversion on `Re s > 1`, trivial power decay `Lemma T (i)`, and Riemann's Mellin
   formula `Lemma T (ii)` (`hasMellin_idealThetaSeries`).
-/

noncomputable section

open Complex MeasureTheory Set Real Filter Topology NumberField Finset
open scoped Classical

namespace New

/-! ### Section 1: Archimedean multiplicative-convolution weights `W_a` and gamma factors `γ_a` -/

section ArchimedeanWeights

/-- Multiplicative convolution `(f *ₘ g)(y) = ∫_{0}^∞ f(y / t) g(t) dt / t` on `(0, ∞)`. -/
def multConv (f g : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ t : ℝ in Ioi 0, f (y / t) * g t / t

/-- The Archimedean weight `W_a` of a parity list `a : List (Fin 2)`: the iterated multiplicative
convolution of `gaussianMonomial j` (`j ∈ a`). For `[j]` this is `gaussianMonomial j`. -/
def heckeWeight : List (Fin 2) → ℝ → ℝ
  | [] => fun _ ↦ 0
  | [j] => gaussianMonomial j
  | j :: a => multConv (gaussianMonomial j) (heckeWeight a)

/-- The completed Archimedean gamma factor `γ_a(s) = ∏_{j ∈ a} gaussianMellin j s`. -/
def heckeGamma (a : List (Fin 2)) (s : ℂ) : ℂ :=
  (a.map fun j ↦ gaussianMellin j s).prod

lemma gaussianMonomial_nonneg (j : Fin 2) {y : ℝ} (hy : 0 ≤ y) : 0 ≤ gaussianMonomial j y := by
  unfold gaussianMonomial
  positivity

lemma measurable_gaussianMonomial (j : Fin 2) : Measurable (gaussianMonomial j) := by
  unfold gaussianMonomial
  fun_prop

lemma measurable_multConv {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (multConv f g) := by
  unfold multConv
  refine StronglyMeasurable.measurable ?_
  have h_prod : StronglyMeasurable (Function.uncurry fun y t : ℝ ↦ f (y / t) * g t / t) := by
    have h1 : Measurable fun p : ℝ × ℝ ↦ f (p.1 / p.2) :=
      hf.comp (measurable_fst.div measurable_snd)
    have h2 : Measurable fun p : ℝ × ℝ ↦ g p.2 := hg.comp measurable_snd
    exact ((h1.mul h2).div measurable_snd).stronglyMeasurable
  exact h_prod.integral_prod_right

lemma measurable_heckeWeight (a : List (Fin 2)) : Measurable (heckeWeight a) := by
  induction a with
  | nil => exact measurable_const
  | cons j l ih =>
    cases l with
    | nil => exact measurable_gaussianMonomial j
    | cons j' l' => exact measurable_multConv (measurable_gaussianMonomial j) ih

lemma heckeWeight_nonneg (a : List (Fin 2)) {y : ℝ} (hy : 0 < y) : 0 ≤ heckeWeight a y := by
  induction a generalizing y with
  | nil => simp [heckeWeight]
  | cons j l ih =>
    cases l with
    | nil => exact gaussianMonomial_nonneg j hy.le
    | cons j' l' =>
      refine setIntegral_nonneg measurableSet_Ioi fun t ht ↦ ?_
      have ht_pos : 0 < t := ht
      have h_div : 0 < y / t := div_pos hy ht_pos
      exact div_nonneg (mul_nonneg (gaussianMonomial_nonneg j h_div.le) (ih ht_pos)) ht_pos.le

/-- Rapid power decay of a multiplicative convolution: if `f` and `g` are measurable, nonnegative
on `(0, ∞)`, and satisfy `≪_α u ^ (-α)` for every `α > 0`, then so does `multConv f g`. -/
private lemma exists_multConv_le_rpow {f g : ℝ → ℝ}
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_nonneg : ∀ y : ℝ, 0 < y → 0 ≤ f y) (hg_nonneg : ∀ y : ℝ, 0 < y → 0 ≤ g y)
    (hf : ∀ α : ℝ, 0 < α → ∃ C > (0 : ℝ), ∀ y : ℝ, 0 < y → f y ≤ C * y ^ (-α))
    (hg : ∀ α : ℝ, 0 < α → ∃ C > (0 : ℝ), ∀ y : ℝ, 0 < y → g y ≤ C * y ^ (-α))
    {B : ℝ} (hB : 0 < B) :
    ∃ C > (0 : ℝ), ∀ y : ℝ, 0 < y →
      IntegrableOn (fun t : ℝ ↦ f (y / t) * g t / t) (Ioi 0) ∧
      multConv f g y ≤ C * y ^ (-B) := by
  obtain ⟨Cf₁, hCf₁_pos, hCf₁⟩ := hf (3 * B / 2) (by positivity)
  obtain ⟨Cg₁, hCg₁_pos, hCg₁⟩ := hg (B / 2) (by positivity)
  obtain ⟨Cf₂, hCf₂_pos, hCf₂⟩ := hf (B / 2) (by positivity)
  obtain ⟨Cg₂, hCg₂_pos, hCg₂⟩ := hg (3 * B / 2) (by positivity)
  let K₁ : ℝ := Cf₁ * Cg₁
  let K₂ : ℝ := Cf₂ * Cg₂
  refine ⟨(K₁ + K₂) / B, by positivity, fun y hy ↦ ?_⟩
  set r : ℝ := √y
  have hr_pos : 0 < r := sqrt_pos.2 hy
  have hmeas_int : AEStronglyMeasurable (fun t : ℝ ↦ f (y / t) * g t / t) (volume.restrict (Ioi 0)) :=
    (((hf_meas.comp (measurable_const.div measurable_id)).mul hg_meas).div
      measurable_id).aestronglyMeasurable
  -- On `(0, √y]`, bound the integrand by `K₁ * y ^ (-3B/2) * t ^ (B - 1)`.
  have h_le_left (t : ℝ) (ht : t ∈ Ioc 0 r) :
      ‖f (y / t) * g t / t‖ ≤ K₁ * y ^ (-(3 * B / 2)) * t ^ (B - 1) := by
    have ht_pos : 0 < t := ht.1
    have hyt_pos : 0 < y / t := div_pos hy ht_pos
    rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg (hf_nonneg _ hyt_pos) (hg_nonneg _ ht_pos)) ht_pos.le)]
    calc f (y / t) * g t / t
      _ ≤ (Cf₁ * (y / t) ^ (-(3 * B / 2))) * (Cg₁ * t ^ (-(B / 2))) / t := by
            gcongr
            · exact hg_nonneg _ ht_pos
            · exact hCf₁ _ hyt_pos
            · exact hCg₁ _ ht_pos
      _ = K₁ * y ^ (-(3 * B / 2)) * t ^ (B - 1) := by
            rw [div_rpow hy.le ht_pos.le, div_eq_mul_inv (y ^ _), ← rpow_neg ht_pos.le, neg_neg]
            have h1 : t ^ (3 * B / 2) * t ^ (-(B / 2)) / t = t ^ (B - 1) := by
              rw [← rpow_add ht_pos, show 3 * B / 2 + -(B / 2) = B by ring, rpow_sub_one ht_pos.ne']
            calc Cf₁ * (y ^ (-(3 * B / 2)) * t ^ (3 * B / 2)) * (Cg₁ * t ^ (-(B / 2))) / t
              _ = (Cf₁ * Cg₁) * y ^ (-(3 * B / 2)) * (t ^ (3 * B / 2) * t ^ (-(B / 2)) / t) := by ring
              _ = K₁ * y ^ (-(3 * B / 2)) * t ^ (B - 1) := by rw [h1]
  -- On `(√y, ∞)`, bound the integrand by `K₂ * y ^ (-B/2) * t ^ (-B - 1)`.
  have h_le_right (t : ℝ) (ht : t ∈ Ioi r) :
      ‖f (y / t) * g t / t‖ ≤ K₂ * y ^ (-(B / 2)) * t ^ (-B - 1) := by
    have ht_pos : 0 < t := hr_pos.trans ht
    have hyt_pos : 0 < y / t := div_pos hy ht_pos
    rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg (hf_nonneg _ hyt_pos) (hg_nonneg _ ht_pos)) ht_pos.le)]
    calc f (y / t) * g t / t
      _ ≤ (Cf₂ * (y / t) ^ (-(B / 2))) * (Cg₂ * t ^ (-(3 * B / 2))) / t := by
            gcongr
            · exact hg_nonneg _ ht_pos
            · exact hCf₂ _ hyt_pos
            · exact hCg₂ _ ht_pos
      _ = K₂ * y ^ (-(B / 2)) * t ^ (-B - 1) := by
            rw [div_rpow hy.le ht_pos.le, div_eq_mul_inv (y ^ _), ← rpow_neg ht_pos.le, neg_neg]
            have h1 : t ^ (B / 2) * t ^ (-(3 * B / 2)) / t = t ^ (-B - 1) := by
              rw [← rpow_add ht_pos, show B / 2 + -(3 * B / 2) = -B by ring, rpow_sub_one ht_pos.ne']
            calc Cf₂ * (y ^ (-(B / 2)) * t ^ (B / 2)) * (Cg₂ * t ^ (-(3 * B / 2))) / t
              _ = (Cf₂ * Cg₂) * y ^ (-(B / 2)) * (t ^ (B / 2) * t ^ (-(3 * B / 2)) / t) := by ring
              _ = K₂ * y ^ (-(B / 2)) * t ^ (-B - 1) := by rw [h1]
  have h_int_left_maj : IntegrableOn (fun t : ℝ ↦ K₁ * y ^ (-(3 * B / 2)) * t ^ (B - 1)) (Ioc 0 r) :=
    ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < B - 1)).1).const_mul _
  have h_int_right_maj : IntegrableOn (fun t : ℝ ↦ K₂ * y ^ (-(B / 2)) * t ^ (-B - 1)) (Ioi r) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) hr_pos).const_mul _
  have h_int_left : IntegrableOn (fun t : ℝ ↦ f (y / t) * g t / t) (Ioc 0 r) :=
    h_int_left_maj.mono' (hmeas_int.mono_set Ioc_subset_Ioi_self)
      (ae_restrict_of_forall_mem measurableSet_Ioc h_le_left)
  have h_int_right : IntegrableOn (fun t : ℝ ↦ f (y / t) * g t / t) (Ioi r) :=
    h_int_right_maj.mono' (hmeas_int.mono_set (Ioi_subset_Ioi hr_pos.le))
      (ae_restrict_of_forall_mem measurableSet_Ioi h_le_right)
  have h_int : IntegrableOn (fun t : ℝ ↦ f (y / t) * g t / t) (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi hr_pos.le]
    exact h_int_left.union h_int_right
  refine ⟨h_int, ?_⟩
  have h_val_left :
      ∫ t : ℝ in Ioc 0 r, K₁ * y ^ (-(3 * B / 2)) * t ^ (B - 1) = K₁ / B * y ^ (-B) := by
    rw [integral_const_mul, ← intervalIntegral.integral_of_le hr_pos.le,
      integral_rpow (Or.inl (by linarith : -1 < B - 1))]
    rw [show B - 1 + 1 = B by ring, zero_rpow hB.ne', sub_zero]
    have hrB : r ^ B = y ^ (B / 2) := by
      rw [show r = y ^ (1 / 2 : ℝ) from sqrt_eq_rpow y, ← rpow_mul hy.le]
      ring_nf
    rw [hrB]
    calc K₁ * y ^ (-(3 * B / 2)) * (y ^ (B / 2) / B)
      _ = K₁ / B * (y ^ (-(3 * B / 2)) * y ^ (B / 2)) := by ring
      _ = K₁ / B * y ^ (-B) := by rw [← rpow_add hy]; ring_nf
  have h_val_right :
      ∫ t : ℝ in Ioi r, K₂ * y ^ (-(B / 2)) * t ^ (-B - 1) = K₂ / B * y ^ (-B) := by
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hr_pos]
    rw [show -B - 1 + 1 = -B by ring]
    have hrB : r ^ (-B) = y ^ (-(B / 2)) := by
      rw [show r = y ^ (1 / 2 : ℝ) from sqrt_eq_rpow y, ← rpow_mul hy.le]
      ring_nf
    rw [hrB]
    have h_neg : -y ^ (-(B / 2)) / -B = y ^ (-(B / 2)) / B := neg_div_neg_eq _ _
    rw [h_neg]
    calc K₂ * y ^ (-(B / 2)) * (y ^ (-(B / 2)) / B)
      _ = K₂ / B * (y ^ (-(B / 2)) * y ^ (-(B / 2))) := by ring
      _ = K₂ / B * y ^ (-B) := by rw [← rpow_add hy]; ring_nf
  calc multConv f g y
    _ = (∫ t : ℝ in Ioc 0 r, f (y / t) * g t / t) + ∫ t : ℝ in Ioi r, f (y / t) * g t / t := by
          unfold multConv
          rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi h_int_left h_int_right,
            Ioc_union_Ioi_eq_Ioi hr_pos.le]
    _ ≤ (∫ t : ℝ in Ioc 0 r, K₁ * y ^ (-(3 * B / 2)) * t ^ (B - 1)) +
          ∫ t : ℝ in Ioi r, K₂ * y ^ (-(B / 2)) * t ^ (-B - 1) := by
          refine add_le_add ?_ ?_
          · exact setIntegral_mono_on h_int_left h_int_left_maj measurableSet_Ioc fun t ht ↦
              (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using h_le_left t ht)
          · exact setIntegral_mono_on h_int_right h_int_right_maj measurableSet_Ioi fun t ht ↦
              (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using h_le_right t ht)
    _ = (K₁ + K₂) / B * y ^ (-B) := by rw [h_val_left, h_val_right]; ring

/-- **Property `(W)`**: for every nonempty parity list `a` and every `B > 0`, the weight
`heckeWeight a y` is `≪_{a, B} y ^ (-B)` for all `y > 0`. -/
lemma exists_heckeWeight_le_rpow :
    ∀ {a : List (Fin 2)}, a ≠ [] → ∀ {B : ℝ}, 0 < B →
      ∃ C > (0 : ℝ), ∀ y : ℝ, 0 < y → heckeWeight a y ≤ C * y ^ (-B)
  | [], h, _, _ => absurd rfl h
  | [j], _, B, hB => by
      obtain ⟨C, hC_pos, hC⟩ := exists_abs_gaussianMonomial_le_rpow j hB
      exact ⟨C, hC_pos, fun y hy ↦ (le_abs_self _).trans (hC y hy)⟩
  | j :: j' :: l, _, B, hB => by
      have h_f : ∀ α : ℝ, 0 < α → ∃ C > (0 : ℝ), ∀ y : ℝ, 0 < y → gaussianMonomial j y ≤ C * y ^ (-α) :=
        fun α hα ↦ by
          obtain ⟨C, hC_pos, hC⟩ := exists_abs_gaussianMonomial_le_rpow j hα
          exact ⟨C, hC_pos, fun y hy ↦ (le_abs_self _).trans (hC y hy)⟩
      have h_g : ∀ α : ℝ, 0 < α → ∃ C > (0 : ℝ), ∀ y : ℝ, 0 < y → heckeWeight (j' :: l) y ≤ C * y ^ (-α) :=
        fun α hα ↦ exists_heckeWeight_le_rpow (List.cons_ne_nil j' l) hα
      obtain ⟨C, hC_pos, hC⟩ := exists_multConv_le_rpow (measurable_gaussianMonomial j)
        (measurable_heckeWeight (j' :: l)) (fun y hy ↦ gaussianMonomial_nonneg j hy.le)
        (fun y hy ↦ heckeWeight_nonneg (j' :: l) hy) h_f h_g hB
      exact ⟨C, hC_pos, fun y hy ↦ (hC y hy).2⟩

/-- The Mellin transform of a multiplicative convolution is the product of Mellin transforms. -/
private lemma hasMellin_multConv {f g : ℝ → ℝ}
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_nonneg : ∀ y : ℝ, 0 < y → 0 ≤ f y) (hg_nonneg : ∀ y : ℝ, 0 < y → 0 ≤ g y)
    (hf : ∀ α : ℝ, 0 < α → ∃ C > (0 : ℝ), ∀ y : ℝ, 0 < y → f y ≤ C * y ^ (-α))
    (hg : ∀ α : ℝ, 0 < α → ∃ C > (0 : ℝ), ∀ y : ℝ, 0 < y → g y ≤ C * y ^ (-α))
    {s : ℂ} (hs : 0 < s.re) {mf mg : ℂ}
    (hmf : HasMellin (fun y ↦ (f y : ℂ)) s mf)
    (hmg : HasMellin (fun y ↦ (g y : ℂ)) s mg) :
    HasMellin (fun y ↦ (multConv f g y : ℂ)) s (mf * mg) := by
  have hmc_nonneg (y : ℝ) (hy : 0 < y) : 0 ≤ multConv f g y :=
    setIntegral_nonneg measurableSet_Ioi fun t ht ↦
      div_nonneg (mul_nonneg (hf_nonneg _ (div_pos hy ht)) (hg_nonneg _ ht)) ht.out.le
  have hconv : MellinConvergent (fun y ↦ (multConv f g y : ℂ)) s := by
    obtain ⟨C₁, _, hC₁⟩ := exists_multConv_le_rpow hf_meas hg_meas hf_nonneg hg_nonneg hf hg
      (B := s.re / 2) (half_pos hs)
    obtain ⟨C₂, _, hC₂⟩ := exists_multConv_le_rpow hf_meas hg_meas hf_nonneg hg_nonneg hf hg
      (B := s.re + 1) (by linarith)
    have h_meas : AEStronglyMeasurable (fun y : ℝ ↦ (y : ℂ) ^ (s - 1) • (multConv f g y : ℂ))
        (volume.restrict (Ioi 0)) :=
      ((measurable_ofReal.pow_const _).smul
        (measurable_ofReal.comp (measurable_multConv hf_meas hg_meas))).aestronglyMeasurable
    have h_left : IntegrableOn (fun y : ℝ ↦ (y : ℂ) ^ (s - 1) • (multConv f g y : ℂ)) (Ioc 0 1) := by
      refine ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < s.re / 2 - 1)).1.const_mul
        C₁).mono' (h_meas.mono_set Ioc_subset_Ioi_self)
        (ae_restrict_of_forall_mem measurableSet_Ioc fun y hy ↦ ?_)
      have hy_pos : 0 < y := hy.1
      rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hy_pos, Complex.sub_re, Complex.one_re,
        Complex.norm_real, Real.norm_of_nonneg (hmc_nonneg y hy_pos)]
      calc y ^ (s.re - 1) * multConv f g y
        _ ≤ y ^ (s.re - 1) * (C₁ * y ^ (-(s.re / 2))) := by gcongr; exact (hC₁ y hy_pos).2
        _ = C₁ * y ^ (s.re / 2 - 1) := by
              rw [mul_left_comm, ← rpow_add hy_pos]; ring_nf
    have h_right : IntegrableOn (fun y : ℝ ↦ (y : ℂ) ^ (s - 1) • (multConv f g y : ℂ)) (Ioi 1) := by
      refine ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul
        C₂).mono' (h_meas.mono_set (Ioi_subset_Ioi zero_le_one))
        (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy ↦ ?_)
      have hy_pos : 0 < y := zero_lt_one.trans hy
      rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hy_pos, Complex.sub_re, Complex.one_re,
        Complex.norm_real, Real.norm_of_nonneg (hmc_nonneg y hy_pos)]
      calc y ^ (s.re - 1) * multConv f g y
        _ ≤ y ^ (s.re - 1) * (C₂ * y ^ (-(s.re + 1))) := by gcongr; exact (hC₂ y hy_pos).2
        _ = C₂ * y ^ (-2 : ℝ) := by
              rw [mul_left_comm, ← rpow_add hy_pos]; ring_nf
    rw [MellinConvergent, ← Ioc_union_Ioi_eq_Ioi zero_le_one]
    exact h_left.union h_right
  refine ⟨hconv, ?_⟩
  -- Use Fubini on `Ioi 0 × Ioi 0` with `y = t * u`.
  let μ := volume.restrict (Ioi (0 : ℝ))
  let F : ℝ × ℝ → ℂ := fun p ↦ (p.1 : ℂ) ^ (s - 1) * ((f (p.1 / p.2) * g p.2 / p.2 : ℝ) : ℂ)
  have hF_meas : AEStronglyMeasurable F (μ.prod μ) := by
    have h1 : Measurable fun p : ℝ × ℝ ↦ (p.1 : ℂ) ^ (s - 1) :=
      (measurable_ofReal.comp measurable_fst).pow_const _
    have h2 : Measurable fun p : ℝ × ℝ ↦ ((f (p.1 / p.2) * g p.2 / p.2 : ℝ) : ℂ) :=
      measurable_ofReal.comp (((hf_meas.comp (measurable_fst.div measurable_snd)).mul
        (hg_meas.comp measurable_snd)).div measurable_snd)
    exact (h1.mul h2).aestronglyMeasurable
  have hf_int_re : IntegrableOn (fun u : ℝ ↦ u ^ (s.re - 1) * f u) (Ioi 0) := by
    refine hmf.1.norm.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ ?_)
    dsimp only
    rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hu, Complex.sub_re, Complex.one_re,
      Complex.norm_real, Real.norm_of_nonneg (hf_nonneg u hu)]
  have hg_int_re : IntegrableOn (fun t : ℝ ↦ t ^ (s.re - 1) * g t) (Ioi 0) := by
    refine hmg.1.norm.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_)
    dsimp only
    rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re, Complex.one_re,
      Complex.norm_real, Real.norm_of_nonneg (hg_nonneg t ht)]
  let If : ℝ := ∫ u : ℝ in Ioi 0, u ^ (s.re - 1) * f u
  have hIf_nonneg : 0 ≤ If :=
    setIntegral_nonneg measurableSet_Ioi fun u hu ↦
      mul_nonneg (rpow_nonneg hu.out.le _) (hf_nonneg u hu)
  -- Check Tonelli integrability of `‖F‖` by integrating in `y` first via `integral_comp_mul_left_Ioi`.
  have h_inner_norm (t : ℝ) (ht : 0 < t) :
      ∫⁻ y : ℝ, ‖F (y, t)‖ₑ ∂μ = ENNReal.ofReal (t ^ (s.re - 1) * g t * If) := by
    have h_fn (y : ℝ) (hy : 0 < y) :
        ‖F (y, t)‖ = (t ^ (s.re - 1) * g t * t⁻¹) * ((t⁻¹ * y) ^ (s.re - 1) * f (t⁻¹ * y)) := by
      have hty : 0 < t⁻¹ * y := mul_pos (inv_pos.2 ht) hy
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy, Complex.sub_re, Complex.one_re,
        Complex.norm_real, Real.norm_of_nonneg (div_nonneg (mul_nonneg (hf_nonneg _ (div_pos hy ht))
          (hg_nonneg _ ht)) ht.le), div_eq_inv_mul y t, mul_rpow (inv_pos.2 ht).le hy.le,
        inv_rpow ht.le]
      have h_cancel : t ^ (s.re - 1) * (t ^ (s.re - 1))⁻¹ = 1 :=
        mul_inv_cancel₀ (rpow_pos_of_pos ht _).ne'
      calc y ^ (s.re - 1) * (f (t⁻¹ * y) * g t / t)
        _ = (t ^ (s.re - 1) * (t ^ (s.re - 1))⁻¹) * (y ^ (s.re - 1) * (f (t⁻¹ * y) * g t / t)) := by
              rw [h_cancel, one_mul]
        _ = (t ^ (s.re - 1) * g t * t⁻¹) * ((t ^ (s.re - 1))⁻¹ * y ^ (s.re - 1) * f (t⁻¹ * y)) := by
              ring
    have h_int_scaled : IntegrableOn (fun y : ℝ ↦ ‖F (y, t)‖) (Ioi 0) := by
      have h1 : IntegrableOn (fun y : ℝ ↦ (t⁻¹ * y) ^ (s.re - 1) * f (t⁻¹ * y)) (Ioi 0) :=
        (MeasureTheory.integrableOn_Ioi_comp_mul_left_iff
          (f := fun u : ℝ ↦ u ^ (s.re - 1) * f u) (c := 0) (inv_pos.2 ht)).2
          (by simpa using hf_int_re)
      exact IntegrableOn.congr_fun (h1.const_mul (t ^ (s.re - 1) * g t * t⁻¹))
        (fun y hy ↦ (h_fn y hy).symm) measurableSet_Ioi
    have h_enorm : ∀ᵐ y ∂μ, ‖F (y, t)‖ₑ = ENNReal.ofReal ‖F (y, t)‖ :=
      Eventually.of_forall fun y ↦ (ofReal_norm (F (y, t))).symm
    rw [lintegral_congr_ae h_enorm,
      ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal h_int_scaled
        (Eventually.of_forall fun _ ↦ norm_nonneg _)]
    congr 1
    rw [setIntegral_congr_fun (s := Ioi (0 : ℝ)) measurableSet_Ioi (fun y hy ↦ h_fn y hy),
      integral_const_mul]
    have h_sub := MeasureTheory.integral_comp_mul_left_Ioi
      (g := fun u : ℝ ↦ u ^ (s.re - 1) * f u) (a := 0) (inv_pos.2 ht)
    simp only [mul_zero, smul_eq_mul, inv_inv] at h_sub
    rw [h_sub]
    calc t ^ (s.re - 1) * g t * t⁻¹ * (t * If)
      _ = t ^ (s.re - 1) * g t * (t⁻¹ * t) * If := by ring
      _ = t ^ (s.re - 1) * g t * If := by rw [inv_mul_cancel₀ ht.ne', mul_one]
  have hF_int : Integrable F (μ.prod μ) := by
    refine ⟨hF_meas, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod_symm _ hF_meas.eNorm]
    have h_ae : ∀ᵐ t ∂μ, ∫⁻ y, ‖F (y, t)‖ₑ ∂μ =
        ENNReal.ofReal (t ^ (s.re - 1) * g t * If) :=
      ae_restrict_of_forall_mem measurableSet_Ioi h_inner_norm
    rw [lintegral_congr_ae h_ae]
    have h_int_t : IntegrableOn (fun t : ℝ ↦ t ^ (s.re - 1) * g t * If) (Ioi 0) :=
      hg_int_re.mul_const If
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal h_int_t
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
        mul_nonneg (mul_nonneg (rpow_nonneg ht.out.le _) (hg_nonneg t ht)) hIf_nonneg)]
    exact ENNReal.ofReal_lt_top
  -- Now swap the integrals and evaluate the inner integral by `mellin_comp_mul_left`.
  obtain ⟨_, _, h_mc_int⟩ := exists_multConv_le_rpow hf_meas hg_meas hf_nonneg hg_nonneg hf hg one_pos
  have h_lhs : mellin (fun y ↦ (multConv f g y : ℂ)) s = ∫ y, ∫ t, F (y, t) ∂μ ∂μ := by
    rw [mellin]
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
    rw [smul_eq_mul, multConv]
    have h_ofR : ((∫ t : ℝ in Ioi 0, f (y / t) * g t / t : ℝ) : ℂ) =
        ∫ t : ℝ in Ioi 0, ((f (y / t) * g t / t : ℝ) : ℂ) :=
      (Complex.ofRealCLM.integral_comp_comm (h_mc_int y hy).1).symm
    rw [h_ofR, ← integral_const_mul]
  rw [h_lhs, MeasureTheory.integral_integral_swap hF_int]
  have h_inner (t : ℝ) (ht : 0 < t) :
      ∫ y, F (y, t) ∂μ = ((t : ℂ) ^ (s - 1) * (g t : ℂ)) * mf := by
    have h_eq_mellin :
        ∫ y, F (y, t) ∂μ =
          ((g t : ℂ) / (t : ℂ)) * mellin (fun y ↦ (f (t⁻¹ * y) : ℂ)) s := by
      rw [mellin, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
      simp only [F, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_inv, div_eq_inv_mul]
      ring
    rw [h_eq_mellin, mellin_comp_mul_left (fun y ↦ (f y : ℂ)) s (inv_pos.2 ht), hmf.2, smul_eq_mul]
    have h_cpow : ((t⁻¹ : ℝ) : ℂ) ^ (-s) * (t : ℂ)⁻¹ = (t : ℂ) ^ (s - 1) := by
      rw [Complex.ofReal_inv, Complex.inv_cpow_eq_ite, ite_eq_right (by
        rw [Complex.arg_ofReal_of_nonneg ht.le]; exact Real.pi_pos.ne),
        Complex.cpow_neg, inv_inv, Complex.cpow_sub _ _ (Complex.ofReal_ne_zero.2 ht.ne'),
        Complex.cpow_one, div_eq_mul_inv]
    calc ((g t : ℂ) / (t : ℂ)) * (((t⁻¹ : ℝ) : ℂ) ^ (-s) * mf)
      _ = (((t⁻¹ : ℝ) : ℂ) ^ (-s) * (t : ℂ)⁻¹) * (g t : ℂ) * mf := by ring
      _ = ((t : ℂ) ^ (s - 1) * (g t : ℂ)) * mf := by rw [h_cpow]
  change ∫ t in Ioi (0 : ℝ), ∫ y, F (y, t) ∂μ = mf * mg
  rw [setIntegral_congr_fun (s := Ioi (0 : ℝ)) measurableSet_Ioi (fun t ht ↦ h_inner t ht),
    integral_mul_const, mul_comm]
  congr 1
  simpa [mellin, smul_eq_mul] using hmg.2

/-- **Property `(M)`**: for every nonempty parity list `a` and `0 < s.re`, the Mellin transform of
`heckeWeight a` at `s` converges absolutely and equals `heckeGamma a s`. -/
lemma hasMellin_heckeWeight :
    ∀ {a : List (Fin 2)}, a ≠ [] → ∀ {s : ℂ}, 0 < s.re →
      HasMellin (fun y ↦ (heckeWeight a y : ℂ)) s (heckeGamma a s)
  | [], h, _, _ => absurd rfl h
  | [j], _, s, hs => by
      have h_conv : MellinConvergent (fun y ↦ (gaussianMonomial j y : ℂ)) s :=
        (mellinConvergent_and_differentiableAt (D := 7 / 5)
          (fun t ht ↦ by
            simpa [Complex.norm_real] using (norm_gaussianMonomial_le (j := j) ht.le).trans
              (mul_le_mul_of_nonneg_left (pow_le_of_le_one (exp_nonneg _)
                (exp_le_one_iff.2 (neg_nonpos.2 ht.le)) two_ne_zero) (by norm_num)))
          (measurable_ofReal.comp (measurable_gaussianMonomial j)) hs).1
      refine ⟨h_conv, ?_⟩
      simp [heckeWeight, heckeGamma, gaussianMellin]
  | j :: j' :: l, _, s, hs => by
      have h_f : ∀ α : ℝ, 0 < α → ∃ C > (0 : ℝ), ∀ y : ℝ, 0 < y → gaussianMonomial j y ≤ C * y ^ (-α) :=
        fun α hα ↦ by
          obtain ⟨C, hC_pos, hC⟩ := exists_abs_gaussianMonomial_le_rpow j hα
          exact ⟨C, hC_pos, fun y hy ↦ (le_abs_self _).trans (hC y hy)⟩
      have h_g : ∀ α : ℝ, 0 < α → ∃ C > (0 : ℝ), ∀ y : ℝ, 0 < y → heckeWeight (j' :: l) y ≤ C * y ^ (-α) :=
        fun α hα ↦ exists_heckeWeight_le_rpow (List.cons_ne_nil j' l) hα
      have hmf := hasMellin_heckeWeight (a := [j]) (List.cons_ne_nil j []) hs
      have hmg := hasMellin_heckeWeight (a := j' :: l) (List.cons_ne_nil j' l) hs
      have h := hasMellin_multConv (measurable_gaussianMonomial j)
        (measurable_heckeWeight (j' :: l)) (fun y hy ↦ gaussianMonomial_nonneg j hy.le)
        (fun y hy ↦ heckeWeight_nonneg (j' :: l) hy) h_f h_g hs hmf hmg
      simpa [heckeWeight, heckeGamma] using h

/-- Uniform positive lower bound on `(0, 2]` for the trivial-type weight `W_0 = heckeWeight (replicate n 0)`. -/
lemma exists_pos_le_heckeWeight_zero :
    ∀ {n : ℕ}, 0 < n → ∃ c₀ > (0 : ℝ), ∀ y ∈ Ioc (0 : ℝ) 2, c₀ ≤ heckeWeight (List.replicate n 0) y
  | 0, h => absurd h (lt_irrefl 0)
  | 1, _ => by
      refine ⟨rexp (-4 * π), exp_pos _, fun y hy ↦ ?_⟩
      change rexp (-4 * π) ≤ gaussianMonomial 0 y
      rw [gaussianMonomial, Fin.val_zero, pow_zero, one_mul]
      refine Real.exp_le_exp.2 ?_
      have hy2 : y ^ 2 ≤ 4 := by nlinarith [hy.1, hy.2]
      nlinarith [Real.pi_pos]
  | n + 2, _ => by
      obtain ⟨c₁, hc₁_pos, hc₁⟩ := exists_pos_le_heckeWeight_zero (n := n + 1) (Nat.succ_pos n)
      let c₀ : ℝ := rexp (-4 * π)
      have hc₀_pos : 0 < c₀ := exp_pos _
      refine ⟨c₀ * c₁ * Real.log 2, mul_pos (mul_pos hc₀_pos hc₁_pos) (Real.log_pos one_lt_two),
        fun y hy ↦ ?_⟩
      have hy_pos : 0 < y := hy.1
      obtain ⟨_, _, h_mc⟩ := exists_multConv_le_rpow (measurable_gaussianMonomial 0)
        (measurable_heckeWeight (List.replicate (n + 1) 0))
        (fun u hu ↦ gaussianMonomial_nonneg 0 hu.le)
        (fun u hu ↦ heckeWeight_nonneg _ hu)
        (fun α hα ↦ by
          obtain ⟨C, hC_pos, hC⟩ := exists_abs_gaussianMonomial_le_rpow 0 hα
          exact ⟨C, hC_pos, fun u hu ↦ (le_abs_self _).trans (hC u hu)⟩)
        (fun α hα ↦ exists_heckeWeight_le_rpow (by simp) hα) one_pos
      have h_int : IntegrableOn (fun t : ℝ ↦
          gaussianMonomial 0 (y / t) * heckeWeight (List.replicate (n + 1) 0) t / t) (Ioi 0) :=
        (h_mc y hy_pos).1
      have h_sub : Ioc (y / 2) y ⊆ Ioi 0 := fun t ht ↦ lt_trans (half_pos hy_pos) ht.1
      have h_low_int : IntegrableOn (fun t : ℝ ↦ c₀ * c₁ / t) (Ioc (y / 2) y) := by
        have h_inv : IntegrableOn (fun t : ℝ ↦ t⁻¹) (Ioc (y / 2) y) :=
          (intervalIntegral.intervalIntegrable_inv (fun t ht ↦ by
            have ht_pos : 0 < t := lt_of_lt_of_le (half_pos hy_pos) (by
              rw [Set.uIcc_of_le (by linarith)] at ht; exact ht.1)
            exact ht_pos.ne') continuousOn_id).1
        exact IntegrableOn.congr_fun (h_inv.const_mul (c₀ * c₁))
          (fun t _ ↦ by simp [div_eq_mul_inv]) measurableSet_Ioc
      have h_mono :
          ∫ t : ℝ in Ioc (y / 2) y, c₀ * c₁ / t ≤
            ∫ t : ℝ in Ioc (y / 2) y,
              gaussianMonomial 0 (y / t) * heckeWeight (List.replicate (n + 1) 0) t / t := by
        refine setIntegral_mono_on h_low_int (h_int.mono_set h_sub) measurableSet_Ioc fun t ht ↦ ?_
        have ht_pos : 0 < t := lt_trans (half_pos hy_pos) ht.1
        have ht_mem : t ∈ Ioc (0 : ℝ) 2 := ⟨ht_pos, ht.2.trans hy.2⟩
        have hyt_le : y / t ≤ 2 := (div_le_iff₀ ht_pos).2 (by linarith [ht.1])
        have hyt_pos : 0 < y / t := div_pos hy_pos ht_pos
        have hf_ge : c₀ ≤ gaussianMonomial 0 (y / t) := by
          rw [gaussianMonomial, Fin.val_zero, pow_zero, one_mul]
          have hsq : (y / t) ^ 2 ≤ 4 := by nlinarith
          exact Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
        have hg_ge : c₁ ≤ heckeWeight (List.replicate (n + 1) 0) t := hc₁ t ht_mem
        exact div_le_div_of_nonneg_right (mul_le_mul hf_ge hg_ge hc₁_pos.le
          (gaussianMonomial_nonneg 0 hyt_pos.le)) ht_pos.le
      have h_eval : ∫ t : ℝ in Ioc (y / 2) y, c₀ * c₁ / t = c₀ * c₁ * Real.log 2 := by
        have h_rw : (fun t : ℝ ↦ c₀ * c₁ / t) = fun t ↦ (c₀ * c₁) * t⁻¹ :=
          funext fun t ↦ div_eq_mul_inv _ _
        rw [h_rw, integral_const_mul, ← intervalIntegral.integral_of_le (by linarith),
          integral_inv_of_pos (half_pos hy_pos) hy_pos,
          show y / (y / 2) = 2 by field_simp]
      calc c₀ * c₁ * Real.log 2
        _ = ∫ t : ℝ in Ioc (y / 2) y, c₀ * c₁ / t := h_eval.symm
        _ ≤ ∫ t : ℝ in Ioc (y / 2) y,
              gaussianMonomial 0 (y / t) * heckeWeight (List.replicate (n + 1) 0) t / t := h_mono
        _ ≤ heckeWeight (List.replicate (n + 2) 0) y := by
              change _ ≤ ∫ t : ℝ in Ioi 0,
                gaussianMonomial 0 (y / t) * heckeWeight (List.replicate (n + 1) 0) t / t
              exact setIntegral_mono_set h_int
                (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
                  div_nonneg (mul_nonneg (gaussianMonomial_nonneg 0 (div_pos hy_pos ht).le)
                    (heckeWeight_nonneg _ ht)) ht.out.le)
                (Eventually.of_forall h_sub)

/-- Holomorphy on `0 < Re z` and uniform boundedness of `heckeGamma a` on every closed vertical
strip `a₀ ≤ Re z ≤ b₀` with `0 < a₀`. -/
lemma heckeGamma_differentiableOn_and_bdd (a : List (Fin 2)) :
    DifferentiableOn ℂ (heckeGamma a) {z : ℂ | 0 < z.re} ∧
    ∀ a₀ b₀ : ℝ, 0 < a₀ → ∃ G ≥ (0 : ℝ), ∀ z : ℂ, z.re ∈ Icc a₀ b₀ → ‖heckeGamma a z‖ ≤ G := by
  induction a with
  | nil =>
    exact ⟨fun z _ ↦ by
        have h_eq : heckeGamma [] = fun _ : ℂ ↦ (1 : ℂ) := funext fun _ ↦ by simp [heckeGamma]
        rw [h_eq]; exact differentiableWithinAt_const 1,
      fun _ _ _ ↦ ⟨1, zero_le_one, fun z _ ↦ by simp [heckeGamma]⟩⟩
  | cons j l ih =>
    obtain ⟨hj_diff, hj_bdd⟩ := gaussianMellin_differentiableOn_and_bdd (j := j)
    obtain ⟨hl_diff, hl_bdd⟩ := ih
    refine ⟨?_, fun a₀ b₀ ha₀ ↦ ?_⟩
    · have h_eq : heckeGamma (j :: l) = fun z ↦ gaussianMellin j z * heckeGamma l z := by
        ext z; simp [heckeGamma]
      rw [h_eq]
      exact hj_diff.mul hl_diff
    · obtain ⟨Gj, hGj⟩ := hj_bdd a₀ b₀ ha₀
      obtain ⟨Gl, hGl_nonneg, hGl⟩ := hl_bdd a₀ b₀ ha₀
      refine ⟨max Gj 0 * Gl, mul_nonneg (le_max_right _ _) hGl_nonneg, fun z hz ↦ ?_⟩
      simp only [heckeGamma, List.map_cons, List.prod_cons, norm_mul]
      exact mul_le_mul ((hGj z hz).trans (le_max_left _ _)) (hGl z hz) (norm_nonneg _)
        (le_max_right _ _)

/-- Positive lower bound on `‖heckeGamma a s‖` on any compact subset of `Re s > 0`. -/
lemma exists_pos_le_norm_heckeGamma (a : List (Fin 2)) {K : Set ℂ} (hK : IsCompact K)
    (hK_re : ∀ s ∈ K, 0 < s.re) :
    ∃ c > 0, ∀ s ∈ K, c ≤ ‖heckeGamma a s‖ := by
  induction a with
  | nil => exact ⟨1, one_pos, fun _ _ ↦ by simp [heckeGamma]⟩
  | cons j l ih =>
    obtain ⟨cj, hcj_pos, hcj⟩ := exists_pos_le_norm_gaussianMellin (j := j) hK hK_re
    obtain ⟨cl, hcl_pos, hcl⟩ := ih
    refine ⟨cj * cl, mul_pos hcj_pos hcl_pos, fun s hs ↦ ?_⟩
    simp only [heckeGamma, List.map_cons, List.prod_cons, norm_mul]
    exact mul_le_mul (hcj s hs) (hcl s hs) hcl_pos.le (norm_nonneg _)

end ArchimedeanWeights

/-! ### Section 2: Ideal Möbius function, ideal theta series, and Lemma T (i)–(ii) -/

section IdealTheta

variable (k : Type) [Field k] [NumberField k]

/-- The Möbius function on integral ideals of `𝓞 k`: `0` on `⊥` and non-squarefree ideals, and
`(-1) ^ ω(I)` on squarefree ideals. -/
def idealMoebius (I : Ideal (𝓞 k)) : ℂ :=
  if I = ⊥ then 0
  else if Squarefree I then (-1 : ℂ) ^ (UniqueFactorizationMonoid.normalizedFactors I).card
  else 0

lemma norm_idealMoebius_le_one (I : Ideal (𝓞 k)) : ‖idealMoebius k I‖ ≤ 1 := by
  unfold idealMoebius
  split_ifs <;> simp

lemma idealMoebius_top : idealMoebius k ⊤ = 1 := by
  have hnf : UniqueFactorizationMonoid.normalizedFactors (⊤ : Ideal (𝓞 k)) = 0 := by
    rw [← Ideal.one_eq_top]
    exact UniqueFactorizationMonoid.normalizedFactors_one
  simp [idealMoebius, hnf]

private lemma idealMoebius_prime_mul_of_not_dvd {P J : Ideal (𝓞 k)} (hP : Prime P) (hPJ : ¬P ∣ J) :
    idealMoebius k (P * J) = -idealMoebius k J := by
  by_cases hJ : J = ⊥
  · exfalso; exact hPJ (by simp [hJ])
  have hPJ_ne : P * J ≠ ⊥ := mul_ne_zero hP.ne_zero hJ
  have hsq_iff : Squarefree (P * J) ↔ Squarefree J := by
    refine ⟨fun h ↦ h.of_mul_right, fun h x hx ↦ ?_⟩
    by_cases hPx : P ∣ x
    · exfalso
      have hP2 : P * P ∣ P * J := (mul_dvd_mul hPx hPx).trans hx
      exact hPJ ((mul_dvd_mul_iff_left hP.ne_zero).1 hP2)
    · have hPxx : ¬P ∣ x * x := fun hdiv ↦ (hP.dvd_or_dvd hdiv).elim hPx hPx
      have hcop : IsCoprime P (x * x) := by
        rw [Ideal.isCoprime_iff_sup_eq]
        by_contra hne
        have hmax : P.IsMaximal := (Ideal.isPrime_of_prime hP).isMaximal hP.ne_zero
        have heq : P = P ⊔ x * x := hmax.eq_of_le hne le_sup_left
        exact hPxx (Ideal.dvd_iff_le.2 (le_sup_right.trans heq.symm.le))
      exact h x (hcop.symm.dvd_of_dvd_mul_left hx)
  have hfac : UniqueFactorizationMonoid.normalizedFactors (P * J) =
      UniqueFactorizationMonoid.normalizedFactors P +
        UniqueFactorizationMonoid.normalizedFactors J :=
    UniqueFactorizationMonoid.normalizedFactors_mul hP.ne_zero hJ
  have hcardP : (UniqueFactorizationMonoid.normalizedFactors P).card = 1 := by
    rw [UniqueFactorizationMonoid.normalizedFactors_irreducible hP.irreducible,
      Multiset.card_singleton]
  unfold idealMoebius
  simp only [hJ, hPJ_ne, ↓reduceIte, hsq_iff, hfac, Multiset.card_add, hcardP, pow_add, pow_one]
  by_cases hsq : Squarefree J <;> simp [hsq]

private lemma tsum_divisors_idealMoebius {N : Ideal (𝓞 k)} (hN : N ≠ ⊥) :
    (∑' J : {J : Ideal (𝓞 k) // J ∣ N}, idealMoebius k J.1) = if N = ⊤ then 1 else 0 := by
  by_cases hN_top : N = ⊤
  · subst hN_top
    have h_uniq : ∀ J : {J : Ideal (𝓞 k) // J ∣ ⊤}, J = ⟨⊤, dvd_rfl⟩ := fun ⟨J, hJ⟩ ↦
      Subtype.ext (top_unique (Ideal.le_of_dvd hJ))
    rw [ite_eq_left rfl, tsum_eq_single ⟨⊤, dvd_rfl⟩ (fun J hJ ↦ absurd (h_uniq J) hJ)]
    exact idealMoebius_top k
  · rw [ite_eq_right hN_top]
    obtain ⟨P, hP_mem⟩ := Multiset.exists_mem_of_ne_zero
      (show UniqueFactorizationMonoid.normalizedFactors N ≠ 0 by
        intro h0
        have hprod := associated_iff_eq.1 (UniqueFactorizationMonoid.prod_normalizedFactors hN)
        rw [h0, Multiset.prod_zero, Ideal.one_eq_top] at hprod
        exact hN_top hprod.symm)
    have hP : Prime P := UniqueFactorizationMonoid.prime_of_normalized_factor P hP_mem
    -- Decompose `{J // J ∣ N}` into `A = {J // J ∣ N ∧ ¬P ∣ J}` and `B = {J // J ∣ N ∧ P ∣ J}`.
    -- For every `J ∈ A` with `Squarefree J`, `P * J` divides `N` (since `P ∣ N`, `J ∣ N`, `¬P ∣ J`).
    have h_mul_dvd (J : Ideal (𝓞 k)) (hJN : J ∣ N) (hPJ : ¬P ∣ J) : P * J ∣ N := by
      have hPN : P ∣ N := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP_mem
      have hcop : IsCoprime P J := by
        rw [Ideal.isCoprime_iff_sup_eq]
        by_contra hne
        have hmax : P.IsMaximal := (Ideal.isPrime_of_prime hP).isMaximal hP.ne_zero
        exact hPJ (Ideal.dvd_iff_le.2 (le_sup_right.trans (hmax.eq_of_le hne le_sup_left).symm.le))
      exact hcop.mul_dvd hPN hJN
    -- `{J : Ideal (𝓞 k) // J ∣ N}` is finite since every divisor satisfies `N ≤ J` and `𝓞 k ⧸ N` is finite.
    have h_fin_div : Finite {J : Ideal (𝓞 k) // J ∣ N} := by
      have : Finite (𝓞 k ⧸ N) := Ideal.finiteQuotientOfFreeOfNeBot N hN
      refine Finite.of_injective
        (fun J : {J : Ideal (𝓞 k) // J ∣ N} ↦ (J.1.map (Ideal.Quotient.mk N) : Set (𝓞 k ⧸ N)))
        fun J₁ J₂ hEq ↦ Subtype.ext ?_
      ext x
      have h_mem (J : {J : Ideal (𝓞 k) // J ∣ N}) :
          x ∈ J.1 ↔ Ideal.Quotient.mk N x ∈ (J.1.map (Ideal.Quotient.mk N) : Set (𝓞 k ⧸ N)) := by
        change x ∈ J.1 ↔ Ideal.Quotient.mk N x ∈ J.1.map (Ideal.Quotient.mk N)
        rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
        constructor
        · exact fun hx ↦ ⟨x, hx, rfl⟩
        · rintro ⟨y, hy, hyx⟩
          have hsub : x - y ∈ N := by
            rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hyx, sub_self]
          have hsubJ : x - y ∈ J.1 := Ideal.le_of_dvd J.2 hsub
          simpa using J.1.add_mem hy hsubJ
      rw [h_mem J₁, h_mem J₂]
      exact iff_of_eq (congrArg (Ideal.Quotient.mk N x ∈ ·) hEq)
    let _ : Fintype {J : Ideal (𝓞 k) // J ∣ N} := Fintype.ofFinite _
    rw [tsum_fintype]
    let A : Finset {J : Ideal (𝓞 k) // J ∣ N} := Finset.univ.filter fun J ↦ ¬P ∣ J.1
    let B : Finset {J : Ideal (𝓞 k) // J ∣ N} := Finset.univ.filter fun J ↦ P ∣ J.1
    have h_split :
        (∑ J : {J : Ideal (𝓞 k) // J ∣ N}, idealMoebius k J.1) =
          (∑ J ∈ A, idealMoebius k J.1) + ∑ J ∈ B, idealMoebius k J.1 := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun J : {J : Ideal (𝓞 k) // J ∣ N} ↦ ¬P ∣ J.1)]
      congr 1
      refine Finset.sum_congr (by ext J; simp [B]) fun _ _ ↦ rfl
    rw [h_split]
    -- Restrict `B` to `B₁ = {J ∈ B | ¬ P * P ∣ J.1}`; outside `B₁`, `idealMoebius k J.1 = 0`.
    let B₁ : Finset {J : Ideal (𝓞 k) // J ∣ N} := B.filter fun J ↦ ¬P * P ∣ J.1
    have h_B_eq_B₁ : ∑ J ∈ B, idealMoebius k J.1 = ∑ J ∈ B₁, idealMoebius k J.1 := by
      refine (Finset.sum_subset (Finset.filter_subset _ B) fun J hJB hJnB₁ ↦ ?_).symm
      have hP2 : P * P ∣ J.1 := by
        by_contra hnot
        exact hJnB₁ (Finset.mem_filter.2 ⟨hJB, hnot⟩)
      have hnsq : ¬Squarefree J.1 := fun hsq ↦ hP.not_isUnit (hsq P hP2)
      simp [idealMoebius, hnsq]
    have h_B₁_eq : ∑ J ∈ B₁, idealMoebius k J.1 = ∑ K ∈ A, idealMoebius k (P * K.1) := by
      refine (Finset.sum_nbij'
        (fun K ↦ if h : ¬P ∣ K.1 then ⟨P * K.1, h_mul_dvd K.1 K.2 h⟩ else K)
        (fun J ↦ if h : P ∣ J.1 then
          ⟨h.choose, dvd_trans ⟨P, by rw [mul_comm, ← h.choose_spec]⟩ J.2⟩ else J)
        ?_ ?_ ?_ ?_ ?_).symm
      · intro K hK
        have hPK : ¬P ∣ K.1 := (Finset.mem_filter.1 hK).2
        simp only [dite_eq_left hPK, B₁, B, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨dvd_mul_right P K.1, fun hP2 ↦ hPK ((mul_dvd_mul_iff_left hP.ne_zero).1 hP2)⟩
      · intro J hJ
        have hJB : P ∣ J.1 := (Finset.mem_filter.1 (Finset.mem_filter.1 hJ).1).2
        have hP2 : ¬P * P ∣ J.1 := (Finset.mem_filter.1 hJ).2
        simp only [dite_eq_left hJB, A, Finset.mem_filter, Finset.mem_univ, true_and]
        intro hPch
        exact hP2 (by rw [hJB.choose_spec]; exact mul_dvd_mul_left P hPch)
      · intro K hK
        have hPK : ¬P ∣ K.1 := (Finset.mem_filter.1 hK).2
        have hdvd : P ∣ P * K.1 := dvd_mul_right P K.1
        simp only [dite_eq_left hPK, dite_eq_left hdvd]
        exact Subtype.ext (mul_left_cancel₀ hP.ne_zero hdvd.choose_spec.symm)
      · intro J hJ
        have hJB : P ∣ J.1 := (Finset.mem_filter.1 (Finset.mem_filter.1 hJ).1).2
        have hP2 : ¬P * P ∣ J.1 := (Finset.mem_filter.1 hJ).2
        have hnot : ¬P ∣ hJB.choose := fun hPch ↦
          hP2 (by rw [hJB.choose_spec]; exact mul_dvd_mul_left P hPch)
        simp only [dite_eq_left hJB, dite_eq_left hnot]
        exact Subtype.ext hJB.choose_spec.symm
      · intro K hK
        have hPK : ¬P ∣ K.1 := (Finset.mem_filter.1 hK).2
        simp only [dite_eq_left hPK]
    rw [h_B_eq_B₁, h_B₁_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun K hK ↦ ?_
    rw [idealMoebius_prime_mul_of_not_dvd k hP (Finset.mem_filter.1 hK).2, add_neg_cancel]

/-- For any completely multiplicative `c : Ideal (𝓞 k) → ℂ` with `‖c I‖ ≤ 1`, `c ⊥ = 0`, `c ⊤ = 1`,
and any `s : ℂ` with `1 < s.re`, the Dirichlet series of `c * idealMoebius k` is the inverse of the
Dirichlet series of `c`. -/
lemma idealDirichletSeries_mul_moebius_eq_one
    {c : Ideal (𝓞 k) → ℂ} (hc_top : c ⊤ = 1) (hc_bot : c ⊥ = 0)
    (hc_mul : ∀ I J : Ideal (𝓞 k), c (I * J) = c I * c J) (hc_norm : ∀ I, ‖c I‖ ≤ 1)
    {s : ℂ} (hs : 1 < s.re) :
    (∑' I : Ideal (𝓞 k), c I * (I.absNorm : ℂ) ^ (-s)) *
      (∑' I : Ideal (𝓞 k), (c I * idealMoebius k I) * (I.absNorm : ℂ) ^ (-s)) = 1 := by
  let f : Ideal (𝓞 k) → ℂ := fun I ↦ c I * (I.absNorm : ℂ) ^ (-s)
  let g : Ideal (𝓞 k) → ℂ := fun I ↦ (c I * idealMoebius k I) * (I.absNorm : ℂ) ^ (-s)
  have hf_norm : Summable fun I : Ideal (𝓞 k) ↦ ‖f I‖ := by
    refine (New.summable_absNorm_rpow (K := k) hs).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun I ↦ ?_
    by_cases hI : I = ⊥
    · rw [hI]; simp only [f, hc_bot, zero_mul, norm_zero]; positivity
    · have hpos : (0 : ℝ) < I.absNorm :=
        Nat.cast_pos.2 (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 hI))
      simp only [f, norm_mul, ← Complex.ofReal_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos hpos, Complex.neg_re]
      exact mul_le_of_le_one_left (rpow_nonneg hpos.le _) (hc_norm I)
  have hg_norm : Summable fun I : Ideal (𝓞 k) ↦ ‖g I‖ := by
    refine (New.summable_absNorm_rpow (K := k) hs).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun I ↦ ?_
    by_cases hI : I = ⊥
    · rw [hI]; simp only [g, hc_bot, zero_mul, norm_zero]; positivity
    · have hpos : (0 : ℝ) < I.absNorm :=
        Nat.cast_pos.2 (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 hI))
      simp only [g, norm_mul, ← Complex.ofReal_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos hpos, Complex.neg_re]
      have h1 : ‖c I‖ * ‖idealMoebius k I‖ ≤ 1 := by
        grw [hc_norm I, norm_idealMoebius_le_one k I, mul_one]
      exact mul_le_of_le_one_left (rpow_nonneg hpos.le _) h1
  have h_prod : HasSum (fun p : Ideal (𝓞 k) × Ideal (𝓞 k) ↦ f p.1 * g p.2)
      ((∑' I, f I) * ∑' I, g I) :=
    hf_norm.of_norm.hasSum.mul hg_norm.of_norm.hasSum (summable_mul_of_summable_norm hf_norm hg_norm)
  have h_fiber := h_prod.tsum_fiberwise (fun p : Ideal (𝓞 k) × Ideal (𝓞 k) ↦ p.1 * p.2)
  change (∑' I, f I) * (∑' I, g I) = 1
  rw [← h_fiber.tsum_eq]
  have h_each (N : Ideal (𝓞 k)) :
      (∑' p : (fun p : Ideal (𝓞 k) × Ideal (𝓞 k) ↦ p.1 * p.2) ⁻¹' {N}, f p.1.1 * g p.1.2) =
        if N = ⊤ then 1 else 0 := by
    by_cases hN : N = ⊥
    · subst hN
      have hne : (⊥ : Ideal (𝓞 k)) ≠ ⊤ := bot_ne_top
      rw [ite_eq_right hne]
      have hz : ∀ p : (fun p : Ideal (𝓞 k) × Ideal (𝓞 k) ↦ p.1 * p.2) ⁻¹' {⊥},
          f p.1.1 * g p.1.2 = 0 := fun ⟨⟨I, J⟩, hIJ⟩ ↦ by
        rcases Ideal.mul_eq_bot.1 hIJ with rfl | rfl <;> simp [f, g, hc_bot]
      rw [tsum_congr hz, tsum_zero]
    · have h_term (p : (fun p : Ideal (𝓞 k) × Ideal (𝓞 k) ↦ p.1 * p.2) ⁻¹' {N}) :
          f p.1.1 * g p.1.2 = (c N * (N.absNorm : ℂ) ^ (-s)) * idealMoebius k p.1.2 := by
        rcases p with ⟨⟨I, J⟩, hIJ⟩
        change I * J = N at hIJ
        have h_norm : (N.absNorm : ℂ) ^ (-s) =
            (I.absNorm : ℂ) ^ (-s) * (J.absNorm : ℂ) ^ (-s) := by
          rw [← hIJ, map_mul, Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
        simp only [f, g]
        rw [h_norm, ← hIJ, hc_mul]
        ring
      rw [tsum_congr h_term, tsum_mul_left]
      let e : ((fun p : Ideal (𝓞 k) × Ideal (𝓞 k) ↦ p.1 * p.2) ⁻¹' {N}) ≃
          {J : Ideal (𝓞 k) // J ∣ N} :=
        { toFun p := ⟨p.1.2, ⟨p.1.1, by
            have hmul : p.1.1 * p.1.2 = N := p.2
            exact (mul_comm p.1.1 p.1.2).symm.trans hmul |>.symm⟩⟩
          invFun J := ⟨(J.2.choose, J.1), by
            change J.2.choose * J.1 = N
            rw [mul_comm, ← J.2.choose_spec]⟩
          left_inv p := by
            ext1
            have hmul : p.1.1 * p.1.2 = N := p.2
            have h2 : p.1.2 ≠ ⊥ := fun h0 ↦ hN (by rw [← hmul, h0, Ideal.mul_bot])
            have hch : p.1.2 * (⟨p.1.1, (mul_comm p.1.1 p.1.2).symm.trans hmul |>.symm⟩ :
                p.1.2 ∣ N).choose = N :=
              (⟨p.1.1, (mul_comm p.1.1 p.1.2).symm.trans hmul |>.symm⟩ : p.1.2 ∣ N).choose_spec.symm
            exact Prod.ext (mul_left_cancel₀ h2 (hch.trans (by rw [mul_comm, hmul]))) rfl
          right_inv J := Subtype.ext rfl }
      rw [show (∑' p : (fun p : Ideal (𝓞 k) × Ideal (𝓞 k) ↦ p.1 * p.2) ⁻¹' {N},
            idealMoebius k p.1.2) =
            ∑' J : {J : Ideal (𝓞 k) // J ∣ N}, idealMoebius k J.1 from
          e.tsum_eq (fun J : {J : Ideal (𝓞 k) // J ∣ N} ↦ idealMoebius k J.1),
        tsum_divisors_idealMoebius k hN]
      split_ifs with htop
      · subst htop; simp [hc_top]
      · simp
  rw [tsum_congr h_each]
  exact tsum_ite_eq ⊤ 1

/-- The ideal theta sum `∑_{I ≠ ⊥} c(I) W_a(Nm(I) * u)`. -/
def idealThetaSeries (a : List (Fin 2)) (c : Ideal (𝓞 k) → ℂ) (u : ℝ) : ℂ :=
  ∑' I : Ideal (𝓞 k), c I * (heckeWeight a (I.absNorm * u) : ℂ)

/-- The normalised ideal theta series `θ_c(u) = √u * ∑_{I ≠ ⊥} c(I) W_a(Nm(I) * u)`. -/
def idealTheta (a : List (Fin 2)) (c : Ideal (𝓞 k) → ℂ) (u : ℝ) : ℂ :=
  (√u : ℂ) * idealThetaSeries k a c u

lemma measurable_idealThetaSeries (a : List (Fin 2)) (c : Ideal (𝓞 k) → ℂ) :
    Measurable (idealThetaSeries k a c) := by
  unfold idealThetaSeries
  refine Measurable.tsum fun I ↦ measurable_const.mul ?_
  exact measurable_ofReal.comp ((measurable_heckeWeight a).comp (measurable_const.mul measurable_id))

lemma measurable_idealTheta (a : List (Fin 2)) (c : Ideal (𝓞 k) → ℂ) :
    Measurable (idealTheta k a c) :=
  (measurable_ofReal.comp continuous_sqrt.measurable).mul (measurable_idealThetaSeries k a c)

/-- **Lemma T (i)** (uniform power decay of `idealThetaSeries` and `idealTheta`): for every
nonempty parity list `a` and every `B > 1`, there is `C > 0` such that for every `c` with
`c ⊥ = 0` and `‖c I‖ ≤ 1` and every `u > 0`, the ideal theta sum converges absolutely and
`‖idealThetaSeries k a c u‖ ≤ C * u ^ (-B)` (hence `‖idealTheta k a c u‖ ≤ C * u ^ (1/2 - B)`). -/
lemma exists_norm_idealThetaSeries_le_rpow {a : List (Fin 2)} (ha : a ≠ [])
    {B : ℝ} (hB : 1 < B) :
    ∃ C > 0, ∀ {c : Ideal (𝓞 k) → ℂ}, c ⊥ = 0 → (∀ I, ‖c I‖ ≤ 1) →
      ∀ u > 0,
        Summable (fun I : Ideal (𝓞 k) ↦ c I * (heckeWeight a (I.absNorm * u) : ℂ)) ∧
        ‖idealThetaSeries k a c u‖ ≤ C * u ^ (-B) := by
  obtain ⟨Cw, hCw_pos, hCw⟩ := exists_heckeWeight_le_rpow ha (zero_lt_one.trans hB)
  have h_zeta : Summable fun I : Ideal (𝓞 k) ↦ (I.absNorm : ℝ) ^ (-B) :=
    New.summable_absNorm_rpow (K := k) hB
  let Z : ℝ := ∑' I : Ideal (𝓞 k), (I.absNorm : ℝ) ^ (-B)
  have hZ_pos : 0 < Z := by
    have h1 : (0 : ℝ) < ((⊤ : Ideal (𝓞 k)).absNorm : ℝ) ^ (-B) := by simp
    exact h1.trans_le (h_zeta.le_tsum ⊤ fun I _ ↦ by positivity)
  refine ⟨Cw * Z, mul_pos hCw_pos hZ_pos, fun {c} hc_bot hc_norm u hu ↦ ?_⟩
  have h_maj : HasSum (fun I : Ideal (𝓞 k) ↦ Cw * u ^ (-B) * (I.absNorm : ℝ) ^ (-B))
      ((Cw * u ^ (-B)) * Z) := h_zeta.hasSum.mul_left _
  have h_term (I : Ideal (𝓞 k)) :
      ‖c I * (heckeWeight a (I.absNorm * u) : ℂ)‖ ≤ Cw * u ^ (-B) * (I.absNorm : ℝ) ^ (-B) := by
    by_cases hI : I = ⊥
    · rw [hI, hc_bot, zero_mul, norm_zero]
      positivity
    · have hN_pos : (0 : ℝ) < I.absNorm :=
        Nat.cast_pos.2 (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 hI))
      have hNu_pos : 0 < (I.absNorm : ℝ) * u := mul_pos hN_pos hu
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (heckeWeight_nonneg a hNu_pos)]
      calc ‖c I‖ * heckeWeight a (I.absNorm * u)
        _ ≤ 1 * (Cw * ((I.absNorm : ℝ) * u) ^ (-B)) :=
              mul_le_mul (hc_norm I) (hCw _ hNu_pos) (heckeWeight_nonneg a hNu_pos) zero_le_one
        _ = Cw * u ^ (-B) * (I.absNorm : ℝ) ^ (-B) := by
              rw [one_mul, mul_rpow hN_pos.le hu.le]; ring
  refine ⟨h_maj.summable.of_norm_bounded h_term, ?_⟩
  calc ‖idealThetaSeries k a c u‖
    _ ≤ (Cw * u ^ (-B)) * Z := tsum_of_norm_bounded h_maj h_term
    _ = Cw * Z * u ^ (-B) := by ring

lemma norm_idealTheta (a : List (Fin 2)) (c : Ideal (𝓞 k) → ℂ) (u : ℝ) :
    ‖idealTheta k a c u‖ = √u * ‖idealThetaSeries k a c u‖ := by
  rw [idealTheta, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sqrt_nonneg u)]

lemma exists_norm_idealTheta_le_rpow {a : List (Fin 2)} (ha : a ≠ [])
    {B : ℝ} (hB : 1 < B) :
    ∃ C > (0 : ℝ), ∀ {c : Ideal (𝓞 k) → ℂ}, c ⊥ = 0 → (∀ I, ‖c I‖ ≤ 1) →
      ∀ u > (0 : ℝ), ‖idealTheta k a c u‖ ≤ C * u ^ (2⁻¹ - B) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_norm_idealThetaSeries_le_rpow k ha hB
  refine ⟨C, hC_pos, fun {c} hc_bot hc_norm u hu ↦ ?_⟩
  rw [norm_idealTheta, sqrt_eq_rpow]
  calc u ^ (1 / 2 : ℝ) * ‖idealThetaSeries k a c u‖
    _ ≤ u ^ (1 / 2 : ℝ) * (C * u ^ (-B)) :=
          mul_le_mul_of_nonneg_left (hC hc_bot hc_norm u hu).2 (rpow_nonneg hu.le _)
    _ = C * u ^ (2⁻¹ - B) := by rw [mul_left_comm, ← rpow_add hu]; ring_nf

lemma cpow_smul_idealTheta (a : List (Fin 2)) (c : Ideal (𝓞 k) → ℂ) (s : ℂ) {u : ℝ} (hu : 0 < u) :
    (u : ℂ) ^ (s - 2⁻¹ - 1) • idealTheta k a c u = (u : ℂ) ^ (s - 1) • idealThetaSeries k a c u := by
  have h_sqrt : (√u : ℂ) = (u : ℂ) ^ (2⁻¹ : ℂ) := by
    simp [sqrt_eq_rpow, Complex.ofReal_cpow hu.le]
  rw [idealTheta, h_sqrt, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.2 hu.ne')]
  ring_nf

/-- **Lemma T (ii)** (Riemann's Mellin formula for ideal theta series): for every nonempty parity
list `a`, every `c` with `c ⊥ = 0` and `‖c I‖ ≤ 1`, and every `s : ℂ` with `1 < s.re`, the Mellin
transform of `idealThetaSeries k a c` at `s` converges absolutely and equals
`heckeGamma a s * ∑' I, c I * (Nm I) ^ (-s)`. -/
lemma hasMellin_idealThetaSeries {a : List (Fin 2)} (ha : a ≠ [])
    {c : Ideal (𝓞 k) → ℂ} (hc_bot : c ⊥ = 0) (hc_norm : ∀ I, ‖c I‖ ≤ 1)
    {s : ℂ} (hs : 1 < s.re) :
    HasMellin (idealThetaSeries k a c) s
      (heckeGamma a s * ∑' I : Ideal (𝓞 k), c I * (I.absNorm : ℂ) ^ (-s)) := by
  have hs_pos : 0 < s.re := zero_lt_one.trans hs
  -- Establish absolute convergence of the Mellin integral of `idealThetaSeries k a c` at `s`.
  obtain ⟨C₁, _, hC₁⟩ := exists_norm_idealThetaSeries_le_rpow k ha (B := (1 + s.re) / 2) (by linarith)
  obtain ⟨C₂, _, hC₂⟩ := exists_norm_idealThetaSeries_le_rpow k ha (B := s.re + 1) (by linarith)
  have h_meas : AEStronglyMeasurable (fun u : ℝ ↦ (u : ℂ) ^ (s - 1) • idealThetaSeries k a c u)
      (volume.restrict (Ioi 0)) :=
    ((measurable_ofReal.pow_const _).smul (measurable_idealThetaSeries k a c)).aestronglyMeasurable
  have h_conv : MellinConvergent (idealThetaSeries k a c) s := by
    have h_left : IntegrableOn (fun u : ℝ ↦ (u : ℂ) ^ (s - 1) • idealThetaSeries k a c u) (Ioc 0 1) := by
      refine ((intervalIntegral.intervalIntegrable_rpow'
        (by linarith : -1 < (s.re - 1) / 2 - 1)).1.const_mul C₁).mono'
        (h_meas.mono_set Ioc_subset_Ioi_self)
        (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ ?_)
      rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hu.1, Complex.sub_re, Complex.one_re]
      calc u ^ (s.re - 1) * ‖idealThetaSeries k a c u‖
        _ ≤ u ^ (s.re - 1) * (C₁ * u ^ (-((1 + s.re) / 2))) :=
              mul_le_mul_of_nonneg_left (hC₁ hc_bot hc_norm u hu.1).2 (rpow_nonneg hu.1.le _)
        _ = C₁ * u ^ ((s.re - 1) / 2 - 1) := by
              rw [mul_left_comm, ← rpow_add hu.1]; ring_nf
    have h_right : IntegrableOn (fun u : ℝ ↦ (u : ℂ) ^ (s - 1) • idealThetaSeries k a c u) (Ioi 1) := by
      refine ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul
        C₂).mono' (h_meas.mono_set (Ioi_subset_Ioi zero_le_one))
        (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ ?_)
      have hu_pos : 0 < u := zero_lt_one.trans hu
      rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hu_pos, Complex.sub_re, Complex.one_re]
      calc u ^ (s.re - 1) * ‖idealThetaSeries k a c u‖
        _ ≤ u ^ (s.re - 1) * (C₂ * u ^ (-(s.re + 1))) :=
              mul_le_mul_of_nonneg_left (hC₂ hc_bot hc_norm u hu_pos).2 (rpow_nonneg hu_pos.le _)
        _ = C₂ * u ^ (-2 : ℝ) := by
              rw [mul_left_comm, ← rpow_add hu_pos]; ring_nf
    rw [MellinConvergent, ← Ioc_union_Ioi_eq_Ioi zero_le_one]
    exact h_left.union h_right
  refine ⟨h_conv, ?_⟩
  -- Termwise Mellin integration using `integral_tsum`.
  let g (I : Ideal (𝓞 k)) (u : ℝ) : ℂ :=
    (u : ℂ) ^ (s - 1) * (c I * (heckeWeight a (I.absNorm * u) : ℂ))
  have hg_meas (I : Ideal (𝓞 k)) : AEStronglyMeasurable (g I) (volume.restrict (Ioi 0)) :=
    ((measurable_ofReal.pow_const _).mul (measurable_const.mul
      (measurable_ofReal.comp ((measurable_heckeWeight a).comp
        (measurable_const.mul measurable_id))))).aestronglyMeasurable
  have hM_re := hasMellin_heckeWeight ha (s := (s.re : ℂ)) (by simpa using hs_pos)
  let M_re : ℝ := ∫ y : ℝ in Ioi 0, y ^ (s.re - 1) * heckeWeight a y
  have hM_re_int : IntegrableOn (fun y : ℝ ↦ y ^ (s.re - 1) * heckeWeight a y) (Ioi 0) := by
    have h := hM_re.1.norm
    refine h.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy ↦ ?_)
    dsimp only
    rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hy, Complex.sub_re, Complex.ofReal_re,
      Complex.one_re, Complex.norm_real, Real.norm_of_nonneg (heckeWeight_nonneg a hy)]
  have hM_re_nonneg : 0 ≤ M_re :=
    setIntegral_nonneg measurableSet_Ioi fun y hy ↦
      mul_nonneg (rpow_nonneg hy.out.le _) (heckeWeight_nonneg a hy)
  have h_each_norm (I : Ideal (𝓞 k)) :
      ∫⁻ u : ℝ in Ioi 0, ‖g I u‖ₑ ≤ ENNReal.ofReal (M_re * (I.absNorm : ℝ) ^ (-s.re)) := by
    by_cases hI : I = ⊥
    · simp [g, hI, hc_bot]
    · have hN_pos : (0 : ℝ) < I.absNorm :=
        Nat.cast_pos.2 (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 hI))
      have h_le : ∀ u ∈ Ioi (0 : ℝ),
          ‖g I u‖ₑ ≤ ENNReal.ofReal (u ^ (s.re - 1) * heckeWeight a (I.absNorm * u)) := by
        intro u hu
        rw [← ofReal_norm]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu, Complex.sub_re,
          Complex.one_re, Complex.norm_real,
          Real.norm_of_nonneg (heckeWeight_nonneg a (mul_pos hN_pos hu))]
        calc u ^ (s.re - 1) * (‖c I‖ * heckeWeight a (I.absNorm * u))
          _ ≤ u ^ (s.re - 1) * (1 * heckeWeight a (I.absNorm * u)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hc_norm I)
                  (heckeWeight_nonneg a (mul_pos hN_pos hu))) (rpow_nonneg hu.out.le _)
          _ = u ^ (s.re - 1) * heckeWeight a (I.absNorm * u) := by rw [one_mul]
      refine (setLIntegral_mono_ae' measurableSet_Ioi
        (Eventually.of_forall h_le)).trans_eq ?_
      have h_int_scaled :
          IntegrableOn (fun u : ℝ ↦ u ^ (s.re - 1) * heckeWeight a (I.absNorm * u)) (Ioi 0) := by
        have h1 := (MeasureTheory.integrableOn_Ioi_comp_mul_left_iff
          (f := fun y : ℝ ↦ y ^ (s.re - 1) * heckeWeight a y) (c := 0) hN_pos).2
          (by simpa using hM_re_int)
        refine IntegrableOn.congr_fun (h1.const_mul ((I.absNorm : ℝ) ^ (-(s.re - 1)))) (fun u hu ↦ ?_)
          measurableSet_Ioi
        rw [mul_rpow hN_pos.le hu.out.le]
        have h_cancel : (I.absNorm : ℝ) ^ (-(s.re - 1)) * (I.absNorm : ℝ) ^ (s.re - 1) = 1 := by
          rw [← rpow_add hN_pos, neg_add_cancel, rpow_zero]
        calc (I.absNorm : ℝ) ^ (-(s.re - 1)) *
              ((I.absNorm : ℝ) ^ (s.re - 1) * u ^ (s.re - 1) * heckeWeight a (I.absNorm * u))
          _ = ((I.absNorm : ℝ) ^ (-(s.re - 1)) * (I.absNorm : ℝ) ^ (s.re - 1)) *
                (u ^ (s.re - 1) * heckeWeight a (I.absNorm * u)) := by ring
          _ = u ^ (s.re - 1) * heckeWeight a (I.absNorm * u) := by rw [h_cancel, one_mul]
      rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal h_int_scaled
        (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦
          mul_nonneg (rpow_nonneg hu.out.le _) (heckeWeight_nonneg a (mul_pos hN_pos hu)))]
      congr 1
      have h_sub := MeasureTheory.integral_comp_mul_left_Ioi
        (g := fun y : ℝ ↦ y ^ (s.re - 1) * heckeWeight a y) (a := 0) hN_pos
      simp only [mul_zero, smul_eq_mul] at h_sub
      have h_congr :
          ∫ u : ℝ in Ioi 0, u ^ (s.re - 1) * heckeWeight a (I.absNorm * u) =
            ∫ u : ℝ in Ioi 0, (I.absNorm : ℝ) ^ (-(s.re - 1)) *
              (((I.absNorm : ℝ) * u) ^ (s.re - 1) * heckeWeight a (I.absNorm * u)) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
        rw [mul_rpow hN_pos.le hu.out.le]
        have h_cancel : (I.absNorm : ℝ) ^ (-(s.re - 1)) * (I.absNorm : ℝ) ^ (s.re - 1) = 1 := by
          rw [← rpow_add hN_pos, neg_add_cancel, rpow_zero]
        calc u ^ (s.re - 1) * heckeWeight a (I.absNorm * u)
          _ = ((I.absNorm : ℝ) ^ (-(s.re - 1)) * (I.absNorm : ℝ) ^ (s.re - 1)) *
                (u ^ (s.re - 1) * heckeWeight a (I.absNorm * u)) := by rw [h_cancel, one_mul]
          _ = _ := by ring
      rw [h_congr, integral_const_mul, h_sub]
      calc (I.absNorm : ℝ) ^ (-(s.re - 1)) * ((I.absNorm : ℝ)⁻¹ * M_re)
        _ = M_re * ((I.absNorm : ℝ) ^ (-(s.re - 1)) * (I.absNorm : ℝ) ^ (-1 : ℝ)) := by
              rw [rpow_neg_one]; ring
        _ = M_re * (I.absNorm : ℝ) ^ (-s.re) := by rw [← rpow_add hN_pos]; ring_nf
  have h_sum_ne_top : (∑' I : Ideal (𝓞 k), ∫⁻ u : ℝ in Ioi 0, ‖g I u‖ₑ) ≠ ⊤ := by
    refine ne_of_lt (lt_of_le_of_lt (tsum_le_tsum h_each_norm) ?_)
    have h_summ : Summable fun I : Ideal (𝓞 k) ↦ M_re * (I.absNorm : ℝ) ^ (-s.re) :=
      (New.summable_absNorm_rpow (K := k) hs).mul_left M_re
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun I ↦ mul_nonneg hM_re_nonneg (by positivity)) h_summ]
    exact ENNReal.ofReal_lt_top
  have h_eq_sum : mellin (idealThetaSeries k a c) s = ∫ u : ℝ in Ioi 0, ∑' I : Ideal (𝓞 k), g I u := by
    rw [mellin]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    rw [smul_eq_mul, idealThetaSeries, ← tsum_mul_left]
  rw [h_eq_sum, MeasureTheory.integral_tsum hg_meas h_sum_ne_top]
  have h_eval (I : Ideal (𝓞 k)) :
      ∫ u : ℝ in Ioi 0, g I u = heckeGamma a s * (c I * (I.absNorm : ℂ) ^ (-s)) := by
    by_cases hI : I = ⊥
    · simp [g, hI, hc_bot]
    · have hN_pos : (0 : ℝ) < I.absNorm :=
        Nat.cast_pos.2 (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 hI))
      have h_mul_mellin := mellin_comp_mul_left (fun y ↦ (heckeWeight a y : ℂ)) s hN_pos
      have h_eq_g : ∫ u : ℝ in Ioi 0, g I u =
          c I * mellin (fun u ↦ (heckeWeight a ((I.absNorm : ℝ) * u) : ℂ)) s := by
        rw [mellin, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
        simp only [g, smul_eq_mul]; ring
      rw [h_eq_g, h_mul_mellin, (hasMellin_heckeWeight ha hs_pos).2, smul_eq_mul]
      simp only [Complex.ofReal_natCast]
      ring
  rw [tsum_congr h_eval, tsum_mul_left]

end IdealTheta

/-! ### Section 3: Theta fold, analytic continuation of the Mellin integral, and Proposition Z -/

section PropositionZ

open HadamardThreeLines

variable (k : Type) [Field k] [NumberField k]

/-- Minimal `(F1)` theta-fold interface for a completely multiplicative ideal function `c` of
conductor scale `D ≥ 1`, parity list `a`, and entire `L`-function `L`:
* `c` is completely multiplicative with `c ⊤ = 1`, `c ⊥ = 0`, `‖c I‖ ≤ 1`;
* `L` is entire and agrees with `∑' I, c I * (Nm I) ^ (-s)` on `Re s > 1`;
* the normalised ideal theta series `θ_c(u) = √u ∑ c(I) W_a(Nm(I) u)` satisfies the symmetric
  fold identity `‖θ_c(1 / (D u))‖ = ‖θ_c(u)‖` for all `u > 0`.

From this alone we derive unconditionally: full Mellin continuation `HasMellin` on `0 < Re s < 3`,
the fold identity `∫_0^∞ ‖θ_c‖ du/u = 2 ∫_{D^{-1/2}}^∞ ‖θ_c‖ du/u`, Proposition Z (three-lines
lower bound `J(c, T) > T ^ (2 δ)`), and smooth `W_0`-fold Pólya–Vinogradov. -/
structure HasThetaFold (a : List (Fin 2)) (c : Ideal (𝓞 k) → ℂ) (L : ℂ → ℂ) (D : ℝ) : Prop where
  c_top : c ⊤ = 1
  c_bot : c ⊥ = 0
  c_mul : ∀ I J : Ideal (𝓞 k), c (I * J) = c I * c J
  c_norm : ∀ I : Ideal (𝓞 k), ‖c I‖ ≤ 1
  D_ge_one : 1 ≤ D
  L_diff : Differentiable ℂ L
  L_eq : ∀ s : ℂ, 1 < s.re → L s = ∑' I : Ideal (𝓞 k), c I * (I.absNorm : ℂ) ^ (-s)
  theta_inv : ∀ u : ℝ, 0 < u → ‖idealTheta k a c (D * u)⁻¹‖ = ‖idealTheta k a c u‖

variable {k}

/-- If `f : ℝ → ℂ` is measurable, bounded on `(0, 1]`, and `≪ u ^ (-R)` on `[1, ∞)` (`1 < R`),
then its Mellin transform is holomorphic on `0 < Re z < R` and uniformly bounded on
`1/2 ≤ Re z ≤ σ_R` for any `σ_R < R`. -/
private lemma mellin_differentiableOn_and_bdd_of_rpow {f : ℝ → ℂ} {C₀ C₁ R σ_R : ℝ}
    (hR : 1 < R) (hσ_R : σ_R < R)
    (hf_meas : Measurable f)
    (h_zero : ∀ u : ℝ, 0 < u → u ≤ 1 → ‖f u‖ ≤ C₀)
    (h_inf : ∀ u : ℝ, 1 ≤ u → ‖f u‖ ≤ C₁ * u ^ (-R)) :
    (∀ z : ℂ, 0 < z.re → z.re < R → MellinConvergent f z ∧ DifferentiableAt ℂ (mellin f) z) ∧
    ∃ G ≥ (0 : ℝ), ∀ z : ℂ, z.re ∈ Icc (2⁻¹ : ℝ) σ_R → ‖mellin f z‖ ≤ G := by
  have hC₀_nonneg : 0 ≤ C₀ := (norm_nonneg (f 1)).trans (h_zero 1 zero_lt_one le_rfl)
  have hC₁_nonneg : 0 ≤ C₁ := by
    have := (norm_nonneg (f 1)).trans (h_inf 1 le_rfl)
    simpa using this
  have hf_bdd_all (u : ℝ) (hu : 0 < u) : ‖f u‖ ≤ C₀ + C₁ := by
    rcases le_total u 1 with hu1 | hu1
    · exact (h_zero u hu hu1).trans (le_add_of_nonneg_right hC₁_nonneg)
    · have hpow : u ^ (-R) ≤ 1 := by
        rw [rpow_neg (zero_lt_one.trans_le hu1).le]
        exact inv_le_one_of_one_le₀ (one_le_rpow hu1 (by linarith))
      exact (h_inf u hu1).trans ((mul_le_of_le_one_right hC₁_nonneg hpow).trans
        (le_add_of_nonneg_left hC₀_nonneg))
  have hf_loc : LocallyIntegrableOn f (Ioi 0) := fun x _ ↦
    (volume.finiteAt_nhdsWithin x (Ioi 0)).integrableAtFilter
      hf_meas.stronglyMeasurable.stronglyMeasurableAtFilter
      ⟨C₀ + C₁, eventually_nhdsWithin_of_forall fun u hu ↦ hf_bdd_all u hu⟩
  have hf_top : f =O[atTop] fun u : ℝ ↦ u ^ (-R) := by
    refine .of_bound C₁ ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
    rw [Real.norm_of_nonneg (rpow_nonneg (zero_lt_one.trans_le hu).le _)]
    exact h_inf u hu
  have hf_bot : f =O[𝓝[>] (0 : ℝ)] fun u : ℝ ↦ u ^ (-(0 : ℝ)) := by
    refine .of_bound C₀ ?_
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with u hu
    simpa using h_zero u hu.1 hu.2
  have h_conv_diff (z : ℂ) (hz0 : 0 < z.re) (hzR : z.re < R) :
      MellinConvergent f z ∧ DifferentiableAt ℂ (mellin f) z :=
    ⟨mellinConvergent_of_isBigO_rpow hf_loc hf_top hzR hf_bot (by simpa using hz0),
     mellin_differentiableAt_of_isBigO_rpow hf_loc hf_top hzR hf_bot (by simpa using hz0)⟩
  let b_hi : ℝ := max (2⁻¹ : ℝ) σ_R
  have hb_pos : 0 < b_hi := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hb_lt : b_hi < R := max_lt (by linarith) hσ_R
  obtain ⟨h_half, -⟩ := h_conv_diff (2⁻¹ : ℂ) (by norm_num) (by simp; linarith)
  obtain ⟨h_hi, -⟩ := h_conv_diff (b_hi : ℂ) (by simpa using hb_pos) (by simpa using hb_lt)
  refine ⟨h_conv_diff, ∫ u : ℝ in Ioi 0,
      (‖(u : ℂ) ^ ((2⁻¹ : ℂ) - 1) • f u‖ + ‖(u : ℂ) ^ ((b_hi : ℂ) - 1) • f u‖),
    setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ by positivity, fun z hz ↦ ?_⟩
  refine norm_integral_le_of_norm_le (h_half.norm.add h_hi.norm)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ ?_)
  have hu_pos : 0 < u := hu
  have h_pow : u ^ (z.re - 1) ≤ u ^ ((2⁻¹ : ℝ) - 1) + u ^ (b_hi - 1) := by
    rcases le_total u 1 with hu1 | hu1
    · exact le_add_of_le_of_nonneg (rpow_le_rpow_of_exponent_ge hu_pos hu1 (by linarith [hz.1]))
        (rpow_nonneg hu_pos.le _)
    · exact le_add_of_nonneg_of_le (rpow_nonneg hu_pos.le _)
        (rpow_le_rpow_of_exponent_le hu1 (by linarith [hz.2, show σ_R ≤ b_hi from le_max_right _ _]))
  have h_eq (w : ℂ) : ‖(u : ℂ) ^ (w - 1) • f u‖ = u ^ (w.re - 1) * ‖f u‖ := by
    rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hu_pos, Complex.sub_re, Complex.one_re]
  rw [h_eq z, h_eq (2⁻¹ : ℂ), h_eq (b_hi : ℂ), ← add_mul]
  simpa using mul_le_mul_of_nonneg_right h_pow (norm_nonneg (f u))

/-- From `HasThetaFold`, the ideal theta series is bounded near `0` and decays faster than any
negative power at `∞`, so its Mellin transform continues analytically to the entire right
half-plane `0 < Re s`, equals `heckeGamma a s * L s` there, and is uniformly bounded on every
vertical strip `1/2 ≤ Re z ≤ σ_R`. -/
lemma HasThetaFold.hasMellin_idealThetaSeries {a : List (Fin 2)} (ha : a ≠ [])
    {c : Ideal (𝓞 k) → ℂ} {L : ℂ → ℂ} {D : ℝ} (h : HasThetaFold k a c L D) :
    (∀ s : ℂ, 0 < s.re → HasMellin (idealThetaSeries k a c) s (heckeGamma a s * L s)) ∧
    ∀ σ_R : ℝ, ∃ G ≥ (0 : ℝ), ∀ z : ℂ, z.re ∈ Icc (2⁻¹ : ℝ) σ_R → ‖heckeGamma a z * L z‖ ≤ G := by
  have hD_pos : 0 < D := zero_lt_one.trans_le h.D_ge_one
  have h_strip (R : ℝ) (hR : 2 < R) :
      (∀ s : ℂ, 0 < s.re → s.re < R →
        HasMellin (idealThetaSeries k a c) s (heckeGamma a s * L s)) ∧
      ∃ G ≥ (0 : ℝ), ∀ z : ℂ, z.re ∈ Icc (2⁻¹ : ℝ) (R - 1) → ‖heckeGamma a z * L z‖ ≤ G := by
    obtain ⟨C_R, hC_R_pos, hC_R⟩ := exists_norm_idealThetaSeries_le_rpow k ha (B := R) (by linarith)
    have h_zero (u : ℝ) (hu : 0 < u) (hu1 : u ≤ 1) :
        ‖idealThetaSeries k a c u‖ ≤ C_R * D ^ (R - 1 / 2) := by
      have hDu_pos : 0 < (D * u)⁻¹ := inv_pos.2 (mul_pos hD_pos hu)
      have h_fold : √u * ‖idealThetaSeries k a c u‖ =
          √((D * u)⁻¹) * ‖idealThetaSeries k a c (D * u)⁻¹‖ := by
        rw [← norm_idealTheta, ← norm_idealTheta, h.theta_inv u hu]
      have h_bd : ‖idealThetaSeries k a c (D * u)⁻¹‖ ≤ C_R * (D * u) ^ R := by
        have h1 := (hC_R h.c_bot h.c_norm (D * u)⁻¹ hDu_pos).2
        rwa [inv_rpow (mul_pos hD_pos hu).le, rpow_neg (mul_pos hD_pos hu).le, inv_inv] at h1
      have h_uR : u ^ (R - 1) ≤ 1 := rpow_le_one hu.le hu1 (by linarith)
      have h_step : √u * ‖idealThetaSeries k a c u‖ ≤ √u * (C_R * D ^ (R - 1 / 2)) := by
        calc √u * ‖idealThetaSeries k a c u‖
          _ = (D * u) ^ (-(1 / 2 : ℝ)) * ‖idealThetaSeries k a c (D * u)⁻¹‖ := by
                rw [h_fold, sqrt_eq_rpow, inv_rpow (mul_pos hD_pos hu).le,
                  ← rpow_neg (mul_pos hD_pos hu).le]
          _ ≤ (D * u) ^ (-(1 / 2 : ℝ)) * (C_R * (D * u) ^ R) :=
                mul_le_mul_of_nonneg_left h_bd (rpow_nonneg (mul_pos hD_pos hu).le _)
          _ = C_R * (D * u) ^ (R - 1 / 2) := by
                rw [mul_left_comm, ← rpow_add (mul_pos hD_pos hu)]; ring_nf
          _ = √u * (C_R * D ^ (R - 1 / 2) * u ^ (R - 1)) := by
                rw [mul_rpow hD_pos.le hu.le, sqrt_eq_rpow]
                have hu_split : u ^ (1 / 2 : ℝ) * u ^ (R - 1) = u ^ (R - 1 / 2) := by
                  rw [← rpow_add hu]; ring_nf
                calc C_R * (D ^ (R - 1 / 2) * u ^ (R - 1 / 2))
                  _ = C_R * (D ^ (R - 1 / 2) * (u ^ (1 / 2 : ℝ) * u ^ (R - 1))) := by rw [hu_split]
                  _ = u ^ (1 / 2 : ℝ) * (C_R * D ^ (R - 1 / 2) * u ^ (R - 1)) := by ring
          _ ≤ √u * (C_R * D ^ (R - 1 / 2)) :=
                mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) h_uR) (sqrt_nonneg u)
      exact le_of_mul_le_mul_left h_step (sqrt_pos.2 hu)
    have h_inf (u : ℝ) (hu : 1 ≤ u) : ‖idealThetaSeries k a c u‖ ≤ C_R * u ^ (-R) :=
      (hC_R h.c_bot h.c_norm u (zero_lt_one.trans_le hu)).2
    obtain ⟨h_cd, G, hG_nonneg, hG⟩ :=
      mellin_differentiableOn_and_bdd_of_rpow (R := R) (σ_R := R - 1) (by linarith) (by linarith)
        (measurable_idealThetaSeries k a c) h_zero h_inf
    let U : Set ℂ := {z : ℂ | 0 < z.re} ∩ {z : ℂ | z.re < R}
    have hU_open : IsOpen U :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const)
    have hU_preconn : IsPreconnected U := by
      have hU_eq : U = Complex.reCLM.toLinearMap ⁻¹' Ioo (0 : ℝ) R := by
        ext z; simp [U, Set.mem_Ioo]
      rw [hU_eq]
      exact ((convex_Ioo (0 : ℝ) R).linear_preimage Complex.reCLM.toLinearMap).isPreconnected
    have hf_diff : DifferentiableOn ℂ (mellin (idealThetaSeries k a c)) U :=
      fun z hz ↦ (h_cd z hz.1 hz.2).2.differentiableWithinAt
    have hg_diff : DifferentiableOn ℂ (fun z ↦ heckeGamma a z * L z) U :=
      ((heckeGamma_differentiableOn_and_bdd a).1.mono (fun z (hz : z ∈ U) ↦ hz.1)).mul
        h.L_diff.differentiableOn
    have h_eq_near : mellin (idealThetaSeries k a c) =ᶠ[𝓝 (2 : ℂ)] fun z ↦ heckeGamma a z * L z := by
      let V : Set ℂ := {z : ℂ | 1 < z.re} ∩ {z : ℂ | z.re < R}
      have hV : IsOpen V :=
        (isOpen_lt continuous_const Complex.continuous_re).inter
          (isOpen_lt Complex.continuous_re continuous_const)
      filter_upwards [hV.mem_nhds (show (2 : ℂ) ∈ V by simp [V]; linarith)] with z hz
      rw [(New.hasMellin_idealThetaSeries k ha h.c_bot h.c_norm hz.1).2, h.L_eq z hz.1]
    have h_eq_U : Set.EqOn (mellin (idealThetaSeries k a c)) (fun z ↦ heckeGamma a z * L z) U :=
      (hf_diff.analyticOnNhd hU_open).eqOn_of_preconnected_of_eventuallyEq
        (hg_diff.analyticOnNhd hU_open) hU_preconn (show (2 : ℂ) ∈ U by simp [U]; linarith) h_eq_near
    refine ⟨fun s hs0 hsR ↦ ⟨(h_cd s hs0 hsR).1, h_eq_U ⟨hs0, hsR⟩⟩, G, hG_nonneg, fun z hz ↦ ?_⟩
    have h_eq : mellin (idealThetaSeries k a c) z = heckeGamma a z * L z :=
      h_eq_U (show z ∈ U from ⟨lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2⁻¹) hz.1,
        show z.re < R by linarith [hz.2]⟩)
    rw [← h_eq]
    exact hG z hz
  refine ⟨fun s hs0 ↦ ?_, fun σ_R ↦ ?_⟩
  · have hR : 2 < max 3 (s.re + 1) := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    exact (h_strip (max 3 (s.re + 1)) hR).1 s hs0 (lt_of_lt_of_le (by linarith) (le_max_right _ _))
  · have hR : 2 < max 3 (σ_R + 1) := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    obtain ⟨G, hG_nn, hG⟩ := (h_strip (max 3 (σ_R + 1)) hR).2
    refine ⟨G, hG_nn, fun z hz ↦ hG z ⟨hz.1, hz.2.trans ?_⟩⟩
    linarith [le_max_right (3 : ℝ) (σ_R + 1)]

/-- **Theta fold integral**: under `HasThetaFold k a c L D`,
`∫_{u > 0} ‖θ_c(u)‖ du / u = 2 * ∫_{u > D^{-1/2}} ‖θ_c(u)‖ du / u`. -/
lemma HasThetaFold.integral_norm_idealTheta_div {a : List (Fin 2)} (ha : a ≠ [])
    {c : Ideal (𝓞 k) → ℂ} {L : ℂ → ℂ} {D : ℝ} (h : HasThetaFold k a c L D) :
    ∫ u : ℝ in Ioi 0, ‖idealTheta k a c u‖ / u =
      2 * ∫ u : ℝ in Ioi (√D)⁻¹, ‖idealTheta k a c u‖ / u := by
  let f (u : ℝ) : ℝ := ‖idealTheta k a c u‖ / u
  let r : ℝ := (√D)⁻¹
  have hD : 0 < D := zero_lt_one.trans_le h.D_ge_one
  have hr : 0 < r := by positivity
  have h_fix : (D * r)⁻¹ = r := by rw [← div_eq_mul_inv, div_sqrt]
  have h_int : IntegrableOn f (Ioi 0) := by
    have hM := (h.hasMellin_idealThetaSeries ha).1 (2⁻¹ : ℂ) (by norm_num)
    refine hM.1.norm.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ ?_)
    have hu_pos : 0 < u := hu
    dsimp only [f]
    rw [← cpow_smul_idealTheta k a c (2⁻¹ : ℂ) hu_pos, norm_smul,
      show (2⁻¹ : ℂ) - 2⁻¹ - 1 = -1 by ring, Complex.cpow_neg_one, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hu_pos.le, inv_mul_eq_div]
  have h_deriv (u : ℝ) (hu : u ∈ Ioo 0 r) :
      HasDerivWithinAt (fun u : ℝ ↦ (D * u)⁻¹) (-D / (D * u) ^ 2) (Ioo 0 r) u :=
    (hasDerivAt_const_mul _).hasDerivWithinAt.fun_inv (mul_pos hD hu.1).ne'
  have h_inj : InjOn (fun u : ℝ ↦ (D * u)⁻¹) (Ioo 0 r) := fun u _ v _ hEq ↦ by simp_all [hD.ne']
  have h_invariant (u : ℝ) (hu : u ∈ Ioo 0 r) : |-D / (D * u) ^ 2| • f (D * u)⁻¹ = f u := by
    have hu_pos : 0 < u := hu.1
    simp only [f, h.theta_inv u hu_pos, neg_div, abs_neg, smul_eq_mul]
    rw [abs_of_pos (by positivity)]
    field_simp
  have h_fold : ∫ u : ℝ in Ioi r, f u = ∫ u : ℝ in Ioc 0 r, f u := by
    rw [← image_inv_const_mul_Ioo hD hr h_fix,
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo h_deriv h_inj,
      setIntegral_congr_fun measurableSet_Ioo h_invariant, integral_Ioc_eq_integral_Ioo]
  calc ∫ u : ℝ in Ioi 0, f u = (∫ u : ℝ in Ioc 0 r, f u) + ∫ u : ℝ in Ioi r, f u := by
        rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
          (h_int.mono_set Ioc_subset_Ioi_self) (h_int.mono_set (Ioi_subset_Ioi hr.le)),
          Ioc_union_Ioi_eq_Ioi hr.le]
    _ = 2 * ∫ u : ℝ in Ioi r, f u := by rw [← h_fold, two_mul]

variable (k)

/-- The tail integral `J(c, T) = ∫_{1/T}^∞ (‖θ_c(u)‖ + ‖θ_{μc}(u)‖) du / u` over `k`. -/
def idealThetaTailIntegral (a : List (Fin 2)) (c : Ideal (𝓞 k) → ℂ) (T : ℝ) : ℝ :=
  ∫ u : ℝ in Ioi T⁻¹,
    (‖idealTheta k a c u‖ + ‖idealTheta k a (fun I ↦ c I * idealMoebius k I) u‖) / u

/-- The mollifier `𝓜_c(T, s) = ∫_{1/T}^∞ θ_{μc}(u) u ^ (s - 1/2) du / u` over `k`. -/
def idealMollifier (a : List (Fin 2)) (c : Ideal (𝓞 k) → ℂ) (T : ℝ) (s : ℂ) : ℂ :=
  ∫ u : ℝ in Ioi T⁻¹,
    (u : ℂ) ^ (s - 2⁻¹ - 1) • idealTheta k a (fun I ↦ c I * idealMoebius k I) u

variable {k}

lemma integrableOn_norm_idealTheta_div {a : List (Fin 2)} (ha : a ≠ [])
    {c : Ideal (𝓞 k) → ℂ} (hc_bot : c ⊥ = 0) (hc_norm : ∀ I, ‖c I‖ ≤ 1)
    {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun u : ℝ ↦ ‖idealTheta k a c u‖ / u) (Ioi r) := by
  obtain ⟨C, _, hC⟩ := exists_norm_idealTheta_le_rpow k ha (B := 2) (by norm_num)
  refine ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-5 / 2 : ℝ) < -1) hr).const_mul C).mono'
    ((measurable_idealTheta k a c).norm.div measurable_id).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ ?_)
  have hu_pos : 0 < u := hr.trans hu
  rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) hu_pos.le)]
  calc ‖idealTheta k a c u‖ / u
    _ ≤ (C * u ^ (2⁻¹ - 2 : ℝ)) / u := div_le_div_of_nonneg_right (hC hc_bot hc_norm u hu_pos) hu_pos.le
    _ = C * u ^ (-5 / 2 : ℝ) := by
          rw [mul_div_assoc, ← rpow_sub_one hu_pos.ne']; ring_nf

lemma idealThetaTailIntegral_eq_add {a : List (Fin 2)} (ha : a ≠ [])
    {c : Ideal (𝓞 k) → ℂ} (hc_bot : c ⊥ = 0) (hc_norm : ∀ I, ‖c I‖ ≤ 1)
    {T : ℝ} (hT : 0 < T) :
    idealThetaTailIntegral k a c T =
      (∫ u : ℝ in Ioi T⁻¹, ‖idealTheta k a c u‖ / u) +
      ∫ u : ℝ in Ioi T⁻¹, ‖idealTheta k a (fun I ↦ c I * idealMoebius k I) u‖ / u := by
  have hmc_bot : (fun I ↦ c I * idealMoebius k I) ⊥ = 0 := by simp [hc_bot]
  have hmc_norm : ∀ I, ‖c I * idealMoebius k I‖ ≤ 1 := fun I ↦ by
    grw [norm_mul, hc_norm I, norm_idealMoebius_le_one k I, mul_one]
  simp_rw [idealThetaTailIntegral, add_div]
  exact integral_add (integrableOn_norm_idealTheta_div ha hc_bot hc_norm (inv_pos.2 hT))
    (integrableOn_norm_idealTheta_div ha hmc_bot hmc_norm (inv_pos.2 hT))

lemma idealMollifier_differentiableOn_and_bdd {a : List (Fin 2)} (ha : a ≠ [])
    {c : Ideal (𝓞 k) → ℂ} (hc_bot : c ⊥ = 0) (hc_norm : ∀ I, ‖c I‖ ≤ 1)
    {T : ℝ} (hT : 0 < T) :
    DifferentiableOn ℂ (idealMollifier k a c T) {z : ℂ | 0 < z.re} ∧
    ∀ σ_R : ℝ, ∃ G ≥ (0 : ℝ), ∀ z : ℂ, z.re ∈ Icc (2⁻¹ : ℝ) σ_R → ‖idealMollifier k a c T z‖ ≤ G := by
  have hmc_bot : (fun I ↦ c I * idealMoebius k I) ⊥ = 0 := by simp [hc_bot]
  have hmc_norm : ∀ I, ‖c I * idealMoebius k I‖ ≤ 1 := fun I ↦ by
    grw [norm_mul, hc_norm I, norm_idealMoebius_le_one k I, mul_one]
  let f : ℝ → ℂ := (Ioi T⁻¹).indicator (idealThetaSeries k a fun I ↦ c I * idealMoebius k I)
  have h_sub : Ioi T⁻¹ ⊆ Ioi 0 := Ioi_subset_Ioi (inv_pos.2 hT).le
  have h_mellin : idealMollifier k a c T = mellin f := by
    ext s
    rw [mellin, ← Set.indicator_smul, setIntegral_indicator measurableSet_Ioi,
      inter_eq_right.2 h_sub]
    exact setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ cpow_smul_idealTheta k a _ s (h_sub hu)
  have h_strip (R : ℝ) (hR : 1 < R) :
      (∀ z : ℂ, 0 < z.re → z.re < R → DifferentiableAt ℂ (idealMollifier k a c T) z) ∧
      ∃ G ≥ (0 : ℝ), ∀ z : ℂ, z.re ∈ Icc (2⁻¹ : ℝ) (R - 1) → ‖idealMollifier k a c T z‖ ≤ G := by
    obtain ⟨C_R, hC_R_pos, hC_R⟩ := exists_norm_idealThetaSeries_le_rpow k ha (B := R) hR
    have hf_zero (u : ℝ) (hu : 0 < u) (_hu1 : u ≤ 1) : ‖f u‖ ≤ C_R * T ^ R := by
      by_cases hcut : u ∈ Ioi T⁻¹
      · have hu_ge : T⁻¹ ≤ u := hcut.out.le
        simp only [f, Set.indicator_of_mem hcut]
        calc ‖idealThetaSeries k a (fun I ↦ c I * idealMoebius k I) u‖
          _ ≤ C_R * u ^ (-R) := (hC_R hmc_bot hmc_norm u hu).2
          _ ≤ C_R * (T⁻¹) ^ (-R) :=
                mul_le_mul_of_nonneg_left
                  (rpow_le_rpow_of_nonpos (inv_pos.2 hT) hu_ge (by linarith : -R ≤ 0))
                  hC_R_pos.le
          _ = C_R * T ^ R := by rw [inv_rpow hT.le, rpow_neg hT.le, inv_inv]
      · simp only [f, Set.indicator_of_notMem hcut, norm_zero]; positivity
    have hf_inf (u : ℝ) (hu : 1 ≤ u) : ‖f u‖ ≤ C_R * u ^ (-R) := by
      by_cases hcut : u ∈ Ioi T⁻¹
      · simp only [f, Set.indicator_of_mem hcut]
        exact (hC_R hmc_bot hmc_norm u (zero_lt_one.trans_le hu)).2
      · simp only [f, Set.indicator_of_notMem hcut, norm_zero]; positivity
    obtain ⟨h_cd, G, hG_nonneg, hG⟩ := mellin_differentiableOn_and_bdd_of_rpow
      (R := R) (σ_R := R - 1) hR (by linarith)
      ((measurable_idealThetaSeries k a _).indicator measurableSet_Ioi) hf_zero hf_inf
    rw [h_mellin]
    exact ⟨fun z hz0 hzR ↦ (h_cd z hz0 hzR).2, G, hG_nonneg, hG⟩
  refine ⟨fun z hz ↦ ?_, fun σ_R ↦ ?_⟩
  · have hR : 1 < max 2 (z.re + 1) := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    exact ((h_strip (max 2 (z.re + 1)) hR).1 z hz
      (lt_of_lt_of_le (by linarith) (le_max_right _ _))).differentiableWithinAt
  · have hR : 1 < max 2 (σ_R + 1) := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    obtain ⟨G, hG_nn, hG⟩ := (h_strip (max 2 (σ_R + 1)) hR).2
    refine ⟨G, hG_nn, fun z hz ↦ hG z ⟨hz.1, hz.2.trans ?_⟩⟩
    linarith [le_max_right (2 : ℝ) (σ_R + 1)]

lemma norm_idealMollifier_le {a : List (Fin 2)} (ha : a ≠ [])
    {c : Ideal (𝓞 k) → ℂ} (hc_bot : c ⊥ = 0) (hc_norm : ∀ I, ‖c I‖ ≤ 1)
    {T : ℝ} (hT : 0 < T) {z : ℂ} (hz : z.re = 2⁻¹) :
    ‖idealMollifier k a c T z‖ ≤ idealThetaTailIntegral k a c T := by
  have hmc_bot : (fun I ↦ c I * idealMoebius k I) ⊥ = 0 := by simp [hc_bot]
  have hmc_norm : ∀ I, ‖c I * idealMoebius k I‖ ≤ 1 := fun I ↦ by
    grw [norm_mul, hc_norm I, norm_idealMoebius_le_one k I, mul_one]
  have h_int := integrableOn_norm_idealTheta_div ha hmc_bot hmc_norm (inv_pos.2 hT)
  calc ‖idealMollifier k a c T z‖
    _ ≤ ∫ u : ℝ in Ioi T⁻¹, ‖idealTheta k a (fun I ↦ c I * idealMoebius k I) u‖ / u := by
          refine norm_integral_le_of_norm_le h_int
            (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ ?_)
          have hu_pos : 0 < u := (inv_pos.2 hT).trans hu
          rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hu_pos]
          simp [hz, rpow_neg_one, inv_mul_eq_div]
    _ ≤ idealThetaTailIntegral k a c T := by
          rw [idealThetaTailIntegral_eq_add ha hc_bot hc_norm hT]
          exact le_add_of_nonneg_left (setIntegral_nonneg measurableSet_Ioi fun u hu ↦
            div_nonneg (norm_nonneg _) ((inv_pos.2 hT).trans hu).le)

/-- **Proposition Z (three-lines bound over `k`, arbitrary right-line interpolation)**: for every
nonempty parity list `a`, any `α > 0`, and any `σ > 1 / 2 + 2 * α`, there is `C > 0` depending only
on `(k, a, α, σ)` such that for every `T > 0` and every `(c, L, D)` satisfying
`HasThetaFold k a c L D` with `D ≤ T ^ 2` and `idealThetaTailIntegral k a c T ≤ T ^ α`, every zero
`s` of `L` with `σ ≤ s.re ≤ 1` satisfies `‖heckeGamma a s‖ ^ 2 ≤ C * T ^ (-((σ - 1 / 2 - 2 * α) / 2))`. -/
theorem three_lines_bound_of_idealL_eq_zero (k : Type) [Field k] [NumberField k]
    {a : List (Fin 2)} (ha : a ≠ []) {α σ : ℝ} (hα : 0 < α) (hσ : 1 / 2 + 2 * α < σ) :
    ∃ C > (0 : ℝ), ∀ {T : ℝ} {c : Ideal (𝓞 k) → ℂ} {L : ℂ → ℂ} {D : ℝ} {s : ℂ},
      0 < T → HasThetaFold k a c L D → D ≤ T ^ 2 →
      idealThetaTailIntegral k a c T ≤ T ^ α →
      L s = 0 → σ ≤ s.re → s.re ≤ 1 →
      ‖heckeGamma a s‖ ^ 2 ≤ C * T ^ (-((σ - 1 / 2 - 2 * α) / 2)) := by
  set t : ℝ := σ - 1 / 2
  set gap : ℝ := σ - 1 / 2 - 2 * α
  have ht_pos : 0 < t := by dsimp only [t]; linarith
  have hgap_pos : 0 < gap := by dsimp only [gap]; linarith
  set σ_R : ℝ := max 2 (1 / 2 + 2 * t / gap)
  have hσR_ge2 : 2 ≤ σ_R := le_max_left _ _
  have hσR_half : 2 * t / gap ≤ σ_R - 1 / 2 := by
    have := le_max_right (2 : ℝ) (1 / 2 + 2 * t / gap)
    linarith
  have hσR_pos : 0 < σ_R - 7 / 6 := by linarith
  obtain ⟨hΓ_diff, hΓ_bdd⟩ := heckeGamma_differentiableOn_and_bdd a
  obtain ⟨G, hG_nonneg, hG⟩ := hΓ_bdd (2⁻¹) σ_R (by norm_num)
  -- Uniform bound on `‖heckeGamma a z * L z‖` on `Re z = σ_R` (independent of `c, L, D`).
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := exists_norm_idealThetaSeries_le_rpow k ha (B := 7 / 6) (by norm_num)
  obtain ⟨C₃, hC₃_pos, hC₃⟩ :=
    exists_norm_idealThetaSeries_le_rpow k ha (B := σ_R + 1) (by linarith)
  let K_R : ℝ := C₂ / (σ_R - 7 / 6)
  let M_R : ℝ := K_R + C₃
  let C_right : ℝ := M_R * K_R
  let C : ℝ := max (2 + G ^ 2) C_right
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C, hC_pos, fun {T c L D s} hT h hD hJ h_zero h_re h_re_le ↦ ?_⟩
  have hT_one : 1 ≤ T := (one_le_sq_iff₀ hT.le).1 (h.D_ge_one.trans hD)
  have hD_pos : 0 < D := zero_lt_one.trans_le h.D_ge_one
  have hmc_bot : (fun I ↦ c I * idealMoebius k I) ⊥ = 0 := by simp [h.c_bot]
  have hmc_norm : ∀ I, ‖c I * idealMoebius k I‖ ≤ 1 := fun I ↦ by
    grw [norm_mul, h.c_norm I, norm_idealMoebius_le_one k I, mul_one]
  let Ψ (z : ℂ) : ℂ := heckeGamma a z * L z * idealMollifier k a c T z - heckeGamma a z ^ 2
  -- Left line `Re z = 1/2`.
  have h_left (z : ℂ) (hz : z.re = 2⁻¹) : ‖Ψ z‖ ≤ C * T ^ (2 * α) := by
    have h_fix : T⁻¹ ≤ (√D)⁻¹ := inv_anti₀ (sqrt_pos.2 hD_pos) (sqrt_le_iff.2 ⟨hT.le, hD⟩)
    have h_prod : ‖heckeGamma a z * L z‖ ≤ 2 * idealThetaTailIntegral k a c T := by
      have hM := (h.hasMellin_idealThetaSeries ha).1 z (by linarith)
      have h_int_all : IntegrableOn (fun u : ℝ ↦ ‖idealTheta k a c u‖ / u) (Ioi 0) := by
        refine hM.1.norm.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ ?_)
        have hu_pos : 0 < u := hu
        dsimp only
        rw [← cpow_smul_idealTheta k a c z hu_pos, norm_smul,
          Complex.norm_cpow_eq_rpow_re_of_pos hu_pos]
        simp [hz, rpow_neg_one, inv_mul_eq_div]
      calc ‖heckeGamma a z * L z‖
        _ = ‖mellin (idealThetaSeries k a c) z‖ := by rw [hM.2]
        _ ≤ ∫ u : ℝ in Ioi 0, ‖idealTheta k a c u‖ / u := by
              refine norm_integral_le_of_norm_le h_int_all
                (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ ?_)
              have hu_pos : 0 < u := hu
              rw [← cpow_smul_idealTheta k a c z hu_pos, norm_smul,
                Complex.norm_cpow_eq_rpow_re_of_pos hu_pos]
              simp [hz, rpow_neg_one, inv_mul_eq_div]
        _ = 2 * ∫ u : ℝ in Ioi (√D)⁻¹, ‖idealTheta k a c u‖ / u :=
              h.integral_norm_idealTheta_div ha
        _ ≤ 2 * ∫ u : ℝ in Ioi T⁻¹, ‖idealTheta k a c u‖ / u :=
              mul_le_mul_of_nonneg_left
                (setIntegral_mono_set
                  (integrableOn_norm_idealTheta_div ha h.c_bot h.c_norm (inv_pos.2 hT))
                  (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦
                    div_nonneg (norm_nonneg _) ((inv_pos.2 hT).trans hu).le)
                  (Eventually.of_forall (Ioi_subset_Ioi h_fix))) zero_le_two
        _ ≤ 2 * idealThetaTailIntegral k a c T := by
              gcongr
              rw [idealThetaTailIntegral_eq_add ha h.c_bot h.c_norm hT]
              exact le_add_of_nonneg_right (setIntegral_nonneg measurableSet_Ioi fun u hu ↦
                div_nonneg (norm_nonneg _) ((inv_pos.2 hT).trans hu).le)
    have h_prod' : ‖heckeGamma a z * L z‖ ≤ 2 * T ^ α := h_prod.trans (by gcongr)
    have h𝓜 : ‖idealMollifier k a c T z‖ ≤ T ^ α :=
      (norm_idealMollifier_le ha h.c_bot h.c_norm hT hz).trans hJ
    have h_sq : T ^ α * T ^ α = T ^ (2 * α) := by rw [← rpow_add hT]; ring_nf
    calc ‖Ψ z‖
      _ ≤ ‖heckeGamma a z * L z‖ * ‖idealMollifier k a c T z‖ + ‖heckeGamma a z‖ ^ 2 := by
            grw [norm_sub_le, norm_mul, norm_pow]
      _ ≤ (2 * T ^ α) * T ^ α + G ^ 2 := by
            gcongr
            exact hG z ⟨hz.ge, by linarith⟩
      _ = 2 * T ^ (2 * α) + G ^ 2 := by rw [mul_assoc, h_sq]
      _ ≤ (2 + G ^ 2) * T ^ (2 * α) := by
            nlinarith [sq_nonneg G, one_le_rpow hT_one (by positivity : (0 : ℝ) ≤ 2 * α)]
      _ ≤ C * T ^ (2 * α) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (rpow_nonneg hT.le _)
  -- Right line `Re z = σ_R`.
  have h_right (z : ℂ) (hz : z.re = σ_R) : ‖Ψ z‖ ≤ C * T ^ (-(σ_R - 7 / 6)) := by
    have hz_one : 1 < z.re := by linarith
    have h_inv : L z * (∑' I : Ideal (𝓞 k), (c I * idealMoebius k I) * (I.absNorm : ℂ) ^ (-z)) = 1 := by
      rw [h.L_eq z hz_one]
      exact idealDirichletSeries_mul_moebius_eq_one k h.c_top h.c_bot h.c_mul h.c_norm hz_one
    have hL_ne : L z ≠ 0 := left_ne_zero_of_mul_eq_one h_inv
    have hM_mc := hasMellin_idealThetaSeries k ha hmc_bot hmc_norm hz_one
    have h_head : heckeGamma a z / L z - idealMollifier k a c T z =
        ∫ u : ℝ in Ioc 0 T⁻¹, (u : ℂ) ^ (z - 1) • idealThetaSeries k a (fun I ↦ c I * idealMoebius k I) u := by
      have h_eq_div : heckeGamma a z / L z = mellin (idealThetaSeries k a (fun I ↦ c I * idealMoebius k I)) z := by
        rw [hM_mc.2, eq_inv_of_mul_eq_one_right h_inv, div_eq_mul_inv]
      have h_moll_eq : idealMollifier k a c T z =
          ∫ u : ℝ in Ioi T⁻¹, (u : ℂ) ^ (z - 1) • idealThetaSeries k a (fun I ↦ c I * idealMoebius k I) u :=
        setIntegral_congr_fun measurableSet_Ioi fun u hu ↦
          cpow_smul_idealTheta k a _ z ((inv_pos.2 hT).trans hu)
      rw [h_eq_div, h_moll_eq, mellin, ← Ioi_sdiff_Ioi,
        setIntegral_sdiff measurableSet_Ioi hM_mc.1 (Ioi_subset_Ioi (inv_pos.2 hT).le)]
    have h_head_le : ‖heckeGamma a z / L z - idealMollifier k a c T z‖ ≤
        K_R * T ^ (-(σ_R - 7 / 6)) := by
      rw [h_head]
      have h_int_maj : IntegrableOn (fun u : ℝ ↦ C₂ * u ^ (σ_R - 13 / 6)) (Ioc 0 T⁻¹) :=
        ((intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < σ_R - 13 / 6)).1).const_mul C₂
      refine (norm_integral_le_of_norm_le h_int_maj
        (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ by
          have hu_pos : 0 < u := hu.1
          have h_re1 : (z - 1).re = σ_R - 1 := by simp [hz]
          rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hu_pos, h_re1]
          calc u ^ (σ_R - 1) * ‖idealThetaSeries k a (fun I ↦ c I * idealMoebius k I) u‖
            _ ≤ u ^ (σ_R - 1) * (C₂ * u ^ (-(7 / 6 : ℝ))) :=
                  mul_le_mul_of_nonneg_left (hC₂ hmc_bot hmc_norm u hu_pos).2 (rpow_nonneg hu_pos.le _)
            _ = C₂ * u ^ (σ_R - 13 / 6) := by
                  rw [mul_left_comm, ← rpow_add hu_pos]; ring_nf)).trans_eq ?_
      rw [integral_const_mul, ← intervalIntegral.integral_of_le (inv_pos.2 hT).le,
        integral_rpow (Or.inl (by linarith : (-1 : ℝ) < σ_R - 13 / 6))]
      rw [show σ_R - 13 / 6 + 1 = σ_R - 7 / 6 by ring, zero_rpow hσR_pos.ne', sub_zero,
        inv_rpow hT.le, ← rpow_neg hT.le]
      dsimp only [K_R]; ring
    have h_prod_R : ‖heckeGamma a z * L z‖ ≤ M_R := by
      have hM_c := hasMellin_idealThetaSeries k ha h.c_bot h.c_norm hz_one
      rw [← h.L_eq z hz_one] at hM_c
      rw [← hM_c.2, mellin, ← Ioc_union_Ioi_eq_Ioi zero_le_one,
        setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
          (hM_c.1.mono_set Ioc_subset_Ioi_self) (hM_c.1.mono_set (Ioi_subset_Ioi zero_le_one))]
      have h_b1 : ‖∫ u : ℝ in Ioc 0 1, (u : ℂ) ^ (z - 1) • idealThetaSeries k a c u‖ ≤ K_R := by
        have h_maj : IntegrableOn (fun u : ℝ ↦ C₂ * u ^ (σ_R - 13 / 6)) (Ioc 0 1) :=
          ((intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < σ_R - 13 / 6)).1).const_mul C₂
        refine (norm_integral_le_of_norm_le h_maj
          (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ by
            have h_re1 : (z - 1).re = σ_R - 1 := by simp [hz]
            rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hu.1, h_re1]
            calc u ^ (σ_R - 1) * ‖idealThetaSeries k a c u‖
              _ ≤ u ^ (σ_R - 1) * (C₂ * u ^ (-(7 / 6 : ℝ))) :=
                    mul_le_mul_of_nonneg_left (hC₂ h.c_bot h.c_norm u hu.1).2 (rpow_nonneg hu.1.le _)
              _ = C₂ * u ^ (σ_R - 13 / 6) := by
                    rw [mul_left_comm, ← rpow_add hu.1]; ring_nf)).trans_eq ?_
        rw [integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one,
          integral_rpow (Or.inl (by linarith : (-1 : ℝ) < σ_R - 13 / 6)),
          show σ_R - 13 / 6 + 1 = σ_R - 7 / 6 by ring, one_rpow, zero_rpow hσR_pos.ne', sub_zero]
        dsimp only [K_R]; ring
      have h_b2 : ‖∫ u : ℝ in Ioi 1, (u : ℂ) ^ (z - 1) • idealThetaSeries k a c u‖ ≤ C₃ := by
        have h_maj : IntegrableOn (fun u : ℝ ↦ C₃ * u ^ (-2 : ℝ)) (Ioi 1) :=
          (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul C₃
        refine (norm_integral_le_of_norm_le h_maj
          (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ by
            have hu_pos : 0 < u := zero_lt_one.trans hu
            have h_re1 : (z - 1).re = σ_R - 1 := by simp [hz]
            rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hu_pos, h_re1]
            calc u ^ (σ_R - 1) * ‖idealThetaSeries k a c u‖
              _ ≤ u ^ (σ_R - 1) * (C₃ * u ^ (-(σ_R + 1))) :=
                    mul_le_mul_of_nonneg_left (hC₃ h.c_bot h.c_norm u hu_pos).2 (rpow_nonneg hu_pos.le _)
              _ = C₃ * u ^ (-2 : ℝ) := by
                    rw [mul_left_comm, ← rpow_add hu_pos]; ring_nf)).trans_eq ?_
        rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one]
        norm_num
      exact (norm_add_le _ _).trans (add_le_add h_b1 h_b2)
    have h_alg : Ψ z = heckeGamma a z * L z * (idealMollifier k a c T z - heckeGamma a z / L z) := by
      dsimp only [Ψ]; field_simp [hL_ne]
    calc ‖Ψ z‖
      _ = ‖heckeGamma a z * L z‖ * ‖heckeGamma a z / L z - idealMollifier k a c T z‖ := by
            rw [h_alg, norm_mul, norm_sub_rev]
      _ ≤ M_R * (K_R * T ^ (-(σ_R - 7 / 6))) :=
            mul_le_mul h_prod_R h_head_le (norm_nonneg _) (by positivity)
      _ = C_right * T ^ (-(σ_R - 7 / 6)) := by dsimp only [C_right]; ring
      _ ≤ C * T ^ (-(σ_R - 7 / 6)) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (rpow_nonneg hT.le _)
  -- Holomorphy and boundedness of `Ψ` on the strip `1/2 ≤ Re z ≤ σ_R`.
  obtain ⟨h𝓜_diff, h𝓜_bdd⟩ := idealMollifier_differentiableOn_and_bdd ha h.c_bot h.c_norm hT
  obtain ⟨G₂, hG₂_nonneg, hG₂⟩ := h𝓜_bdd σ_R
  obtain ⟨-, hM_bdd⟩ := h.hasMellin_idealThetaSeries ha
  obtain ⟨G₁, hG₁_nonneg, hG₁⟩ := hM_bdd σ_R
  have h_diff : DifferentiableOn ℂ Ψ (closure (verticalStrip 2⁻¹ σ_R)) := by
    let S : Set ℂ := {z : ℂ | 0 < z.re}
    have hΨ : DifferentiableOn ℂ Ψ S :=
      ((hΓ_diff.mul h.L_diff.differentiableOn).mul h𝓜_diff).sub (hΓ_diff.pow 2)
    rw [verticalStrip, closure_preimage_re, closure_Ioo (by linarith)]
    exact hΨ.mono fun z hz ↦ show 0 < z.re by linarith [hz.1]
  have h_bdd : BddAbove (norm ∘ Ψ '' verticalClosedStrip 2⁻¹ σ_R) := by
    refine ⟨G₁ * G₂ + G ^ 2, forall_mem_image.2 fun z hz ↦ ?_⟩
    change ‖Ψ z‖ ≤ G₁ * G₂ + G ^ 2
    grw [norm_sub_le, norm_mul, norm_pow, hG₁ z hz, hG₂ z hz, hG z hz]
  let weight : ℝ := (s.re - 2⁻¹) / (σ_R - 2⁻¹)
  have h_den_pos : 0 < σ_R - 2⁻¹ := by linarith
  have h_weight : t / (σ_R - 2⁻¹) ≤ weight :=
    div_le_div_of_nonneg_right (by dsimp only [t]; linarith) h_den_pos.le
  calc ‖heckeGamma a s‖ ^ 2 = ‖Ψ s‖ := by simp [Ψ, h_zero]
    _ ≤ (C * T ^ (2 * α)) ^ (1 - weight) * (C * T ^ (-(σ_R - 7 / 6))) ^ weight :=
      norm_le_interp_of_mem_verticalClosedStrip' (by linarith) ⟨by linarith, by linarith⟩
        h_diff.diffContOnCl h_bdd h_left h_right
    _ = C ^ (1 - weight + weight) * T ^ (2 * α * (1 - weight) + -(σ_R - 7 / 6) * weight) := by
      simp (disch := positivity) only [mul_rpow, rpow_add, rpow_mul]
      ring
    _ ≤ C * T ^ (-(gap / 2)) := by
      have h_mul_gap : 2 * t ≤ gap * (σ_R - 1 / 2) := (div_le_iff₀ hgap_pos).1 hσR_half |>.trans_eq (mul_comm _ _)
      have h_t_div : t / (σ_R - 2⁻¹) ≤ gap / 2 := by
        rw [div_le_div_iff₀ h_den_pos two_pos]
        linarith
      have h_step1 : 2 * α * (1 - weight) + -(σ_R - 7 / 6) * weight ≤
          2 * α - (σ_R - 7 / 6) * (t / (σ_R - 2⁻¹)) := by
        have hw_nn : 0 ≤ weight := div_nonneg (by linarith) h_den_pos.le
        nlinarith [h_weight, hα, hσR_pos]
      have h_step2 : (σ_R - 7 / 6) * (t / (σ_R - 2⁻¹)) = t - (2 / 3) * (t / (σ_R - 2⁻¹)) := by
        rw [show σ_R - 7 / 6 = (σ_R - 2⁻¹) - 2 / 3 by ring, sub_mul,
          mul_div_cancel₀ _ h_den_pos.ne']
      have h_exp : 2 * α * (1 - weight) + -(σ_R - 7 / 6) * weight ≤ -(gap / 2) := by
        dsimp only [t, gap] at h_t_div h_step2 ⊢
        linarith
      rw [sub_add_cancel, rpow_one]
      gcongr

/-- **Proposition Z (zero-box detector over `k`)**: for every nonempty parity list `a`, `α > 0`,
`σ > 1 / 2 + 2 * α`, and `H ≥ 0`, for all sufficiently large `T` and every `(c, L, D)` satisfying
`HasThetaFold k a c L D` with `D ≤ T ^ 2`: if `L s = 0` for some `s` with `σ ≤ s.re ≤ 1` and
`|s.im| ≤ H`, then `T ^ α < idealThetaTailIntegral k a c T`. -/
theorem eventually_rpow_lt_idealThetaTailIntegral (k : Type) [Field k] [NumberField k]
    {a : List (Fin 2)} (ha : a ≠ []) {α σ : ℝ} (hα : 0 < α) (hσ : 1 / 2 + 2 * α < σ) (H : ℝ) :
    ∀ᶠ T : ℝ in atTop, ∀ {c : Ideal (𝓞 k) → ℂ} {L : ℂ → ℂ} {D : ℝ} {s : ℂ},
      HasThetaFold k a c L D → D ≤ T ^ 2 →
      σ ≤ s.re → s.re ≤ 1 → |s.im| ≤ H → L s = 0 →
      T ^ α < idealThetaTailIntegral k a c T := by
  obtain ⟨C, hC_pos, hC⟩ := three_lines_bound_of_idealL_eq_zero k ha hα hσ
  obtain ⟨c_low, hc_pos, hc_low⟩ :
      ∃ c_low > (0 : ℝ), ∀ s ∈ Set.Icc (2⁻¹ : ℝ) 1 ×ℂ Set.Icc (-H) H, c_low ≤ ‖heckeGamma a s‖ :=
    exists_pos_le_norm_heckeGamma a (isCompact_Icc.reProdIm isCompact_Icc)
      fun s hs ↦ lt_of_lt_of_le (by norm_num) (mem_reProdIm.1 hs).1.1
  have h_gap_pos : 0 < (σ - 1 / 2 - 2 * α) / 2 := by linarith
  have h_lim : Tendsto (fun T : ℝ ↦ C * T ^ (-((σ - 1 / 2 - 2 * α) / 2))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop h_gap_pos).const_mul C
  filter_upwards [h_lim.eventually_lt_const (pow_pos hc_pos 2), eventually_gt_atTop (0 : ℝ)]
    with T h_small hT c L D s h hD h_re h_re_le h_im h_zero
  by_contra! hJ
  refine h_small.not_ge ?_
  calc c_low ^ 2
    _ ≤ ‖heckeGamma a s‖ ^ 2 := by grw [hc_low s ⟨⟨by linarith, h_re_le⟩, abs_le.1 h_im⟩]
    _ ≤ C * T ^ (-((σ - 1 / 2 - 2 * α) / 2)) := hC hT h hD hJ h_zero h_re h_re_le

end PropositionZ

/-! ### Section 4: Smooth `W_0`-fold Pólya–Vinogradov, ideal square-pair majorant, Proposition M,
and Corollary M' -/

section PropositionM

variable (k : Type) [Field k] [NumberField k]

/-- **Smooth `W_0`-fold Pólya–Vinogradov over `k`** (without convexity `(F2)` or ideal counting
`(F3)`): for any nonempty trivial-type weight `W_0 = heckeWeight (List.replicate n 0)` (`n ≥ 1`)
and any `ε > 0`, there is `C > 0` depending ONLY on `(k, n, ε)` such that for every `(c, L, D)`
satisfying `HasThetaFold k (List.replicate n 0) c L D` and EVERY `v > 0`,
`‖∑' I, c I * W_0 (Nm I * v)‖ ≤ C * D ^ ((1 + ε) / 2)`. -/
theorem norm_idealThetaSeries_zero_le_of_fold {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ {c : Ideal (𝓞 k) → ℂ} {L : ℂ → ℂ} {D : ℝ},
      HasThetaFold k (List.replicate n 0) c L D →
      ∀ v : ℝ, 0 < v →
        ‖idealThetaSeries k (List.replicate n 0) c v‖ ≤ C * D ^ ((1 + ε) / 2) := by
  have ha : List.replicate n (0 : Fin 2) ≠ [] := by simp [hn.ne']
  obtain ⟨C, hC_pos, hC⟩ := exists_norm_idealThetaSeries_le_rpow k ha (B := 1 + ε) (by linarith)
  refine ⟨C, hC_pos, fun {c L D} h v hv ↦ ?_⟩
  have hD_pos : 0 < D := zero_lt_one.trans_le h.D_ge_one
  rcases le_or_gt (D ^ (-(1 / 2 : ℝ))) v with hv_ge | hv_lt
  · -- Large `v ≥ D ^ (-1/2)`: trivial bound from `B = 1 + ε`.
    calc ‖idealThetaSeries k (List.replicate n 0) c v‖
      _ ≤ C * v ^ (-(1 + ε)) := (hC h.c_bot h.c_norm v hv).2
      _ ≤ C * (D ^ (-(1 / 2 : ℝ))) ^ (-(1 + ε)) :=
            mul_le_mul_of_nonneg_left
              (rpow_le_rpow_of_nonpos (rpow_pos_of_pos hD_pos _) hv_ge (by linarith)) hC_pos.le
      _ = C * D ^ ((1 + ε) / 2) := by
            rw [← rpow_mul hD_pos.le]; ring_nf
  · -- Small `v < D ^ (-1/2)`: fold via `h.theta_inv` to `(D * v)⁻¹ > D ^ (-1/2)`.
    have hDv_pos : 0 < (D * v)⁻¹ := inv_pos.2 (mul_pos hD_pos hv)
    have h_fold : √v * ‖idealThetaSeries k (List.replicate n 0) c v‖ =
        √((D * v)⁻¹) * ‖idealThetaSeries k (List.replicate n 0) c (D * v)⁻¹‖ := by
      rw [← norm_idealTheta, ← norm_idealTheta, h.theta_inv v hv]
    have h_bd : ‖idealThetaSeries k (List.replicate n 0) c (D * v)⁻¹‖ ≤ C * (D * v) ^ (1 + ε) := by
      have h1 := (hC h.c_bot h.c_norm (D * v)⁻¹ hDv_pos).2
      rwa [inv_rpow (mul_pos hD_pos hv).le, rpow_neg (mul_pos hD_pos hv).le, inv_inv] at h1
    have hv_pow : v ^ ε ≤ D ^ (-(ε / 2)) := by
      calc v ^ ε ≤ (D ^ (-(1 / 2 : ℝ))) ^ ε := rpow_le_rpow hv.le hv_lt.le hε.le
        _ = D ^ (-(ε / 2)) := by rw [← rpow_mul hD_pos.le]; ring_nf
    have h_step : √v * ‖idealThetaSeries k (List.replicate n 0) c v‖ ≤ √v * (C * D ^ ((1 + ε) / 2)) := by
      calc √v * ‖idealThetaSeries k (List.replicate n 0) c v‖
        _ = (D * v) ^ (-(1 / 2 : ℝ)) * ‖idealThetaSeries k (List.replicate n 0) c (D * v)⁻¹‖ := by
              rw [h_fold, sqrt_eq_rpow, inv_rpow (mul_pos hD_pos hv).le,
                ← rpow_neg (mul_pos hD_pos hv).le]
        _ ≤ (D * v) ^ (-(1 / 2 : ℝ)) * (C * (D * v) ^ (1 + ε)) :=
              mul_le_mul_of_nonneg_left h_bd (rpow_nonneg (mul_pos hD_pos hv).le _)
        _ = C * (D * v) ^ (1 / 2 + ε) := by
              rw [mul_left_comm, ← rpow_add (mul_pos hD_pos hv)]; ring_nf
        _ = √v * (C * D ^ (1 / 2 + ε) * v ^ ε) := by
              rw [mul_rpow hD_pos.le hv.le, sqrt_eq_rpow]
              have hv_split : v ^ (1 / 2 : ℝ) * v ^ ε = v ^ (1 / 2 + ε) := (rpow_add hv _ _).symm
              calc C * (D ^ (1 / 2 + ε) * v ^ (1 / 2 + ε))
                _ = C * (D ^ (1 / 2 + ε) * (v ^ (1 / 2 : ℝ) * v ^ ε)) := by rw [hv_split]
                _ = v ^ (1 / 2 : ℝ) * (C * D ^ (1 / 2 + ε) * v ^ ε) := by ring
        _ ≤ √v * (C * D ^ (1 / 2 + ε) * D ^ (-(ε / 2))) := by
              gcongr
        _ = √v * (C * D ^ ((1 + ε) / 2)) := by
              rw [mul_assoc C, ← rpow_add hD_pos]; ring_nf
    exact le_of_mul_le_mul_left h_step (sqrt_pos.2 hv)

/-- An integral ideal `N ≠ ⊥` is a square outside a finite set `S` of ideals if every prime factor
of `N` outside `S` appears with even multiplicity. -/
def IsSquareOff (S : Finset (Ideal (𝓞 k))) (N : Ideal (𝓞 k)) : Prop :=
  N ≠ ⊥ ∧ ∀ P : Ideal (𝓞 k), Prime P → P ∉ S →
    Even (Multiset.count P (UniqueFactorizationMonoid.normalizedFactors N))

/-- An integral ideal `I ≠ ⊥` is supported on `S` if every normalized prime factor of `I` lies in `S`. -/
def IsSupportedOn (S : Finset (Ideal (𝓞 k))) (I : Ideal (𝓞 k)) : Prop :=
  I ≠ ⊥ ∧ ∀ P ∈ UniqueFactorizationMonoid.normalizedFactors I, P ∈ S

omit [NumberField k] in
private lemma prime_dvd_multiset_prod_ideal {P : Ideal (𝓞 k)} (hP : Prime P)
    {M : Multiset (Ideal (𝓞 k))} (h : P ∣ M.prod) : ∃ Q ∈ M, P ∣ Q := by
  induction M using Multiset.induction_on with
  | empty => exact absurd h hP.not_dvd_one
  | cons Q M ih =>
    rw [Multiset.prod_cons] at h
    rcases hP.dvd_or_dvd h with hPQ | hPM
    · exact ⟨Q, Multiset.mem_cons_self Q M, hPQ⟩
    · obtain ⟨R, hRM, hPR⟩ := ih hPM
      exact ⟨R, Multiset.mem_cons_of_mem hRM, hPR⟩

private lemma summable_prod_mul_of_nonneg {α β : Type*} {f : α → ℝ} {g : β → ℝ}
    (hf : Summable f) (hg : Summable g) (hf0 : ∀ a, 0 ≤ f a) (hg0 : ∀ b, 0 ≤ g b) :
    Summable fun p : α × β ↦ f p.1 * g p.2 :=
  summable_mul_of_summable_norm (f := f) (g := g)
    (hf.congr fun a ↦ (Real.norm_of_nonneg (hf0 a)).symm)
    (hg.congr fun b ↦ (Real.norm_of_nonneg (hg0 b)).symm)

private lemma summable_absNorm_rpow_supportedOn (S : Finset (Ideal (𝓞 k)))
    (hS : ∀ P ∈ S, Prime P) {σ : ℝ} (hσ : 0 < σ) :
    Summable fun I : {I : Ideal (𝓞 k) // IsSupportedOn k S I} ↦ (I.1.absNorm : ℝ) ^ (-σ) := by
  induction S using Finset.induction with
  | empty =>
    have : Subsingleton {I : Ideal (𝓞 k) // IsSupportedOn k ∅ I} := by
      refine ⟨fun ⟨I₁, hI₁⟩ ⟨I₂, hI₂⟩ ↦ Subtype.ext ?_⟩
      have h_top (I : Ideal (𝓞 k)) (hI : IsSupportedOn k ∅ I) : I = ⊤ := by
        have h0 : UniqueFactorizationMonoid.normalizedFactors I = 0 := by
          by_contra hne
          obtain ⟨P, hP⟩ := Multiset.exists_mem_of_ne_zero hne
          exact absurd (hI.2 P hP) (Finset.notMem_empty P)
        have hprod := associated_iff_eq.1 (UniqueFactorizationMonoid.prod_normalizedFactors hI.1)
        rw [h0, Multiset.prod_zero, Ideal.one_eq_top] at hprod
        exact hprod.symm
      exact (h_top I₁ hI₁).trans (h_top I₂ hI₂).symm
    exact Summable.of_finite
  | insert P U hPU ih =>
    have hP : Prime P := hS P (Finset.mem_insert_self P U)
    have hU : ∀ Q ∈ U, Prime Q := fun Q hQ ↦ hS Q (Finset.mem_insert_of_mem hQ)
    have h_ih := ih hU
    have hP_norm_gt : (1 : ℝ) < P.absNorm := by
      have hP_ne : P ≠ ⊥ := hP.ne_zero
      have hP_ne_top : P ≠ ⊤ := (Ideal.isPrime_of_prime hP).ne_top
      have h1 : P.absNorm ≠ 0 := Ideal.absNorm_eq_zero_iff.not.2 hP_ne
      have h2 : P.absNorm ≠ 1 := Ideal.absNorm_eq_one_iff.not.2 hP_ne_top
      exact_mod_cast (show 1 < P.absNorm by omega)
    have hr_lt : (P.absNorm : ℝ) ^ (-σ) < 1 := by
      rw [rpow_neg (zero_lt_one.trans hP_norm_gt).le]
      exact inv_lt_one_of_one_lt₀ (one_lt_rpow hP_norm_gt hσ)
    have h_geom : Summable fun e : ℕ ↦ ((P.absNorm : ℝ) ^ (-σ)) ^ e :=
      summable_geometric_of_lt_one (rpow_nonneg (zero_lt_one.trans hP_norm_gt).le _) hr_lt
    -- Every `I` supported on `insert P U` factors uniquely as `P ^ e * J` with `J` supported on `U`.
    let prodMap : ℕ × {J : Ideal (𝓞 k) // IsSupportedOn k U J} → Ideal (𝓞 k) :=
      fun p ↦ P ^ p.1 * p.2.1
    have h_summ_pair :=
      summable_prod_mul_of_nonneg h_geom h_ih (fun _ ↦ by positivity) (fun _ ↦ by positivity)
    have h_eq_term (p : ℕ × {J : Ideal (𝓞 k) // IsSupportedOn k U J}) :
        ((prodMap p).absNorm : ℝ) ^ (-σ) =
          ((P.absNorm : ℝ) ^ (-σ)) ^ p.1 * (p.2.1.absNorm : ℝ) ^ (-σ) := by
      have hP_pos : (0 : ℝ) < P.absNorm := zero_lt_one.trans hP_norm_gt
      have hJ_pos : (0 : ℝ) < p.2.1.absNorm :=
        Nat.cast_pos.2 (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 p.2.2.1))
      simp only [prodMap, map_mul, map_pow, Nat.cast_mul, Nat.cast_pow]
      rw [mul_rpow (pow_nonneg hP_pos.le _) hJ_pos.le, ← rpow_natCast (P.absNorm : ℝ) p.1,
        ← rpow_mul hP_pos.le, mul_comm (p.1 : ℝ) (-σ), rpow_mul hP_pos.le, rpow_natCast]
    have h_summ_prodMap : Summable fun p : ℕ × {J : Ideal (𝓞 k) // IsSupportedOn k U J} ↦
        ((prodMap p).absNorm : ℝ) ^ (-σ) := h_summ_pair.congr fun p ↦ (h_eq_term p).symm
    -- Every `I` supported on `insert P U` lies in the range of `prodMap` via `split_P`.
    have h_split (I : {I : Ideal (𝓞 k) // IsSupportedOn k (insert P U) I}) :
        ∃ p : ℕ × {J : Ideal (𝓞 k) // IsSupportedOn k U J}, prodMap p = I.1 := by
      let nf := UniqueFactorizationMonoid.normalizedFactors I.1
      let e : ℕ := Multiset.count P nf
      let nf' : Multiset (Ideal (𝓞 k)) := nf.filter fun Q ↦ Q ≠ P
      let J : Ideal (𝓞 k) := nf'.prod
      have hJ_ne : J ≠ ⊥ := by
        intro hbot
        have h0_mem : (⊥ : Ideal (𝓞 k)) ∈ nf' := Multiset.prod_eq_zero_iff.1 hbot
        exact (UniqueFactorizationMonoid.prime_of_normalized_factor ⊥
          (Multiset.mem_filter.1 h0_mem).1).ne_zero rfl
      have hnf_eq : nf = Multiset.replicate e P + nf' := by
        ext Q
        rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_filter]
        by_cases hQP : Q = P
        · subst hQP; simp [e]
        · simp [hQP, Ne.symm hQP]
      have h_mul : P ^ e * J = I.1 := by
        have hprod := associated_iff_eq.1 (UniqueFactorizationMonoid.prod_normalizedFactors I.2.1)
        calc P ^ e * J = (Multiset.replicate e P).prod * nf'.prod := by simp [J]
          _ = (Multiset.replicate e P + nf').prod := (Multiset.prod_add _ _).symm
          _ = nf.prod := by rw [← hnf_eq]
          _ = I.1 := hprod
      have hJ_supp : IsSupportedOn k U J := by
        refine ⟨hJ_ne, fun Q hQ ↦ ?_⟩
        have hQ_pr : Prime Q := UniqueFactorizationMonoid.prime_of_normalized_factor Q hQ
        have hQ_dvd : Q ∣ nf'.prod := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hQ
        obtain ⟨R, hR_mem, hQR⟩ := prime_dvd_multiset_prod_ideal k hQ_pr hQ_dvd
        have hR_nf : R ∈ nf := (Multiset.mem_filter.1 hR_mem).1
        have hR_neP : R ≠ P := (Multiset.mem_filter.1 hR_mem).2
        have hR_pr : Prime R := UniqueFactorizationMonoid.prime_of_normalized_factor R hR_nf
        have hQR_eq : Q = R := associated_iff_eq.1 (hQ_pr.associated_of_dvd hR_pr hQR)
        subst hQR_eq
        exact (Finset.mem_insert.1 (I.2.2 Q hR_nf)).resolve_left hR_neP
      exact ⟨(e, ⟨J, hJ_supp⟩), h_mul⟩
    choose f hf using h_split
    have hf_inj : Function.Injective f := fun I₁ I₂ hEq ↦ Subtype.ext (by rw [← hf I₁, ← hf I₂, hEq])
    refine (h_summ_prodMap.comp_injective hf_inj).congr fun I ↦ ?_
    simp [Function.comp_apply, hf I]

/-- **Ideal square-pair majorant** (generalisation of `exists_summable_ge_of_isSquare_ordCompl`
to arbitrary number fields `k` and arbitrary finite sets `S` of prime ideals): for every `σ > 1/2`,
there is a nonnegative summable majorant `W : Ideal (𝓞 k) × Ideal (𝓞 k) → ℝ` such that
`(Nm I * Nm J) ^ (-σ) ≤ W (I, J)` whenever `I ≠ ⊥`, `J ≠ ⊥`, and `IsSquareOff k S (I * J)`. -/
lemma exists_summable_ideal_pair_of_isSquare_off (S : Finset (Ideal (𝓞 k)))
    (hS : ∀ P ∈ S, Prime P) {σ : ℝ} (hσ : 1 / 2 < σ) :
    ∃ W : Ideal (𝓞 k) × Ideal (𝓞 k) → ℝ, Summable W ∧ (∀ p, 0 ≤ W p) ∧
      ∀ I J : Ideal (𝓞 k), I ≠ ⊥ → J ≠ ⊥ → IsSquareOff k S (I * J) →
        ((I.absNorm : ℝ) * J.absNorm) ^ (-σ) ≤ W (I, J) := by
  have hσ_pos : 0 < σ := by linarith
  have h2σ : 1 < 2 * σ := by linarith
  have h_S := summable_absNorm_rpow_supportedOn k S hS hσ_pos
  have h_zeta : Summable fun A : Ideal (𝓞 k) ↦ (A.absNorm : ℝ) ^ (-(2 * σ)) :=
    New.summable_absNorm_rpow (K := k) h2σ
  let ι := ({I : Ideal (𝓞 k) // IsSupportedOn k S I} × {J : Ideal (𝓞 k) // IsSupportedOn k S J}) ×
    (Ideal (𝓞 k) × Ideal (𝓞 k) × Ideal (𝓞 k))
  let f (x : ι) : ℝ :=
    ((x.1.1.1.absNorm : ℝ) ^ (-σ) * (x.1.2.1.absNorm : ℝ) ^ (-σ)) *
      ((x.2.1.absNorm : ℝ) ^ (-(2 * σ)) *
        ((x.2.2.1.absNorm : ℝ) ^ (-(2 * σ)) * (x.2.2.2.absNorm : ℝ) ^ (-(2 * σ))))
  have hf_summ1 :=
    summable_prod_mul_of_nonneg h_S h_S (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  have hf_summ2a :=
    summable_prod_mul_of_nonneg h_zeta h_zeta (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  have hf_summ2 :=
    summable_prod_mul_of_nonneg h_zeta hf_summ2a (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  have hf_summ_raw :=
    summable_prod_mul_of_nonneg hf_summ1 hf_summ2 (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  have hf_summ : Summable f := hf_summ_raw
  have hf_nonneg (x : ι) : 0 ≤ f x := by positivity
  let pair (x : ι) : Ideal (𝓞 k) × Ideal (𝓞 k) :=
    (x.1.1.1 * x.2.1 * x.2.2.1 ^ 2, x.1.2.1 * x.2.1 * x.2.2.2 ^ 2)
  refine ⟨fun p ↦ ∑' x : pair ⁻¹' {p}, f x, (hf_summ.hasSum.tsum_fiberwise pair).summable,
    fun p ↦ tsum_nonneg fun _ ↦ hf_nonneg _, fun I J hI hJ hsq ↦ ?_⟩
  -- Decompose `I = I_S * G * X ^ 2` and `J = J_S * G * Y ^ 2` using prime multiplicities.
  let nfI := UniqueFactorizationMonoid.normalizedFactors I
  let nfJ := UniqueFactorizationMonoid.normalizedFactors J
  let I_S : Ideal (𝓞 k) := (nfI.filter fun P ↦ P ∈ S).prod
  let J_S : Ideal (𝓞 k) := (nfJ.filter fun P ↦ P ∈ S).prod
  let nfI' := nfI.filter fun P ↦ P ∉ S
  let nfJ' := nfJ.filter fun P ↦ P ∉ S
  let supp : Finset (Ideal (𝓞 k)) := (nfI' + nfJ').toFinset
  let G : Ideal (𝓞 k) := ∏ P ∈ supp.filter (fun P ↦ Odd (Multiset.count P nfI')), P
  let X : Ideal (𝓞 k) := ∏ P ∈ supp, P ^ (Multiset.count P nfI' / 2)
  let Y : Ideal (𝓞 k) := ∏ P ∈ supp, P ^ (Multiset.count P nfJ' / 2)
  have h_mult_eq (M : Multiset (Ideal (𝓞 k))) (hM_sub : ∀ P ∈ M, P ∈ supp)
      (hM_pr : ∀ P ∈ M, Prime P) :
      M.prod = (∏ P ∈ supp.filter (fun P ↦ Odd (Multiset.count P M)), P) *
        (∏ P ∈ supp, P ^ (Multiset.count P M / 2)) ^ 2 := by
    have h_fin_prod : M.prod = ∏ P ∈ supp, P ^ Multiset.count P M := by
      have h_eq_sum : M = ∑ P ∈ supp, Multiset.replicate (Multiset.count P M) P := by
        ext Q
        rw [Multiset.count_sum']
        simp only [Multiset.count_replicate]
        by_cases hQ : Q ∈ supp
        · rw [Finset.sum_eq_single Q (fun R _ hRQ ↦ ite_eq_right hRQ) (fun h ↦ absurd hQ h),
            ite_eq_left rfl]
        · rw [Finset.sum_eq_zero (fun R hR ↦ ite_eq_right (show R ≠ Q from fun hEq ↦ hQ (hEq ▸ hR))),
            Multiset.count_eq_zero.2 fun hQM ↦ hQ (hM_sub Q hQM)]
      conv_lhs => rw [h_eq_sum]
      rw [Multiset.prod_sum]
      exact Finset.prod_congr rfl fun P _ ↦ Multiset.prod_replicate _ _
    rw [h_fin_prod, ← Finset.prod_pow, Finset.prod_filter, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun P _ ↦ ?_
    by_cases hodd : Odd (Multiset.count P M)
    · rw [ite_eq_left hodd, ← pow_mul, ← pow_succ']
      congr 1
      obtain ⟨m, hm⟩ := hodd
      omega
    · rw [ite_eq_right hodd, one_mul, ← pow_mul]
      congr 1
      have hev : Even (Multiset.count P M) := Nat.not_odd_iff_even.1 hodd
      obtain ⟨m, hm⟩ := hev
      omega
  have h_odd_iff (P : Ideal (𝓞 k)) (hP : P ∈ supp) :
      Odd (Multiset.count P nfI') ↔ Odd (Multiset.count P nfJ') := by
    have hP_mem : P ∈ nfI' + nfJ' := Multiset.mem_toFinset.1 hP
    have hP_notS : P ∉ S := by
      rcases Multiset.mem_add.1 hP_mem with h1 | h2
      · exact (Multiset.mem_filter.1 h1).2
      · exact (Multiset.mem_filter.1 h2).2
    have hP_pr : Prime P := by
      rcases Multiset.mem_add.1 hP_mem with h1 | h2
      · exact UniqueFactorizationMonoid.prime_of_normalized_factor P (Multiset.mem_filter.1 h1).1
      · exact UniqueFactorizationMonoid.prime_of_normalized_factor P (Multiset.mem_filter.1 h2).1
    have h_even := hsq.2 P hP_pr hP_notS
    rw [UniqueFactorizationMonoid.normalizedFactors_mul hI hJ, Multiset.count_add] at h_even
    have hcI : Multiset.count P nfI' = Multiset.count P nfI := by
      simp [nfI', hP_notS]
    have hcJ : Multiset.count P nfJ' = Multiset.count P nfJ := by
      simp [nfJ', hP_notS]
    rw [hcI, hcJ]
    exact Nat.even_add.1 h_even |> fun hiff ↦ by
      rw [← Nat.not_even_iff_odd, ← Nat.not_even_iff_odd]; exact not_congr hiff
  have hI_eq : I_S * G * X ^ 2 = I := by
    have h_part : nfI = nfI.filter (fun P ↦ P ∈ S) + nfI' := by
      ext P; rw [Multiset.count_add, Multiset.count_filter, Multiset.count_filter]
      by_cases hPS : P ∈ S <;> simp [hPS]
    have hI'_eq : nfI'.prod = G * X ^ 2 :=
      h_mult_eq nfI' (fun P hP ↦ Multiset.mem_toFinset.2 (Multiset.mem_add.2 (Or.inl hP)))
        (fun P hP ↦ UniqueFactorizationMonoid.prime_of_normalized_factor P (Multiset.mem_filter.1 hP).1)
    have hprod := associated_iff_eq.1 (UniqueFactorizationMonoid.prod_normalizedFactors hI)
    calc I_S * G * X ^ 2 = I_S * (G * X ^ 2) := mul_assoc _ _ _
      _ = (nfI.filter fun P ↦ P ∈ S).prod * nfI'.prod := by rw [← hI'_eq]
      _ = (nfI.filter (fun P ↦ P ∈ S) + nfI').prod := (Multiset.prod_add _ _).symm
      _ = nfI.prod := by rw [← h_part]
      _ = I := hprod
  have hJ_eq : J_S * G * Y ^ 2 = J := by
    have h_part : nfJ = nfJ.filter (fun P ↦ P ∈ S) + nfJ' := by
      ext P; rw [Multiset.count_add, Multiset.count_filter, Multiset.count_filter]
      by_cases hPS : P ∈ S <;> simp [hPS]
    have hG_eq : G = ∏ P ∈ supp.filter (fun P ↦ Odd (Multiset.count P nfJ')), P := by
      refine Finset.prod_congr ?_ fun _ _ ↦ rfl
      ext P; simp only [Finset.mem_filter]
      exact and_congr_right fun hP ↦ h_odd_iff P hP
    have hJ'_eq : nfJ'.prod = G * Y ^ 2 := by
      rw [hG_eq]
      exact h_mult_eq nfJ' (fun P hP ↦ Multiset.mem_toFinset.2 (Multiset.mem_add.2 (Or.inr hP)))
        (fun P hP ↦ UniqueFactorizationMonoid.prime_of_normalized_factor P (Multiset.mem_filter.1 hP).1)
    have hprod := associated_iff_eq.1 (UniqueFactorizationMonoid.prod_normalizedFactors hJ)
    calc J_S * G * Y ^ 2 = J_S * (G * Y ^ 2) := mul_assoc _ _ _
      _ = (nfJ.filter fun P ↦ P ∈ S).prod * nfJ'.prod := by rw [← hJ'_eq]
      _ = (nfJ.filter (fun P ↦ P ∈ S) + nfJ').prod := (Multiset.prod_add _ _).symm
      _ = nfJ.prod := by rw [← h_part]
      _ = J := hprod
  have hIS_supp : IsSupportedOn k S I_S := by
    have hne : I_S ≠ ⊥ := fun h0 ↦ hI (by rw [← hI_eq, h0, Ideal.bot_mul, Ideal.bot_mul])
    refine ⟨hne, fun P hP ↦ ?_⟩
    have hP_pr : Prime P := UniqueFactorizationMonoid.prime_of_normalized_factor P hP
    obtain ⟨Q, hQ, hPQ⟩ := prime_dvd_multiset_prod_ideal k hP_pr
      (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP)
    have hQ_pr : Prime Q :=
      UniqueFactorizationMonoid.prime_of_normalized_factor Q (Multiset.mem_filter.1 hQ).1
    exact (associated_iff_eq.1 (hP_pr.associated_of_dvd hQ_pr hPQ)) ▸ (Multiset.mem_filter.1 hQ).2
  have hJS_supp : IsSupportedOn k S J_S := by
    have hne : J_S ≠ ⊥ := fun h0 ↦ hJ (by rw [← hJ_eq, h0, Ideal.bot_mul, Ideal.bot_mul])
    refine ⟨hne, fun P hP ↦ ?_⟩
    have hP_pr : Prime P := UniqueFactorizationMonoid.prime_of_normalized_factor P hP
    obtain ⟨Q, hQ, hPQ⟩ := prime_dvd_multiset_prod_ideal k hP_pr
      (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP)
    have hQ_pr : Prime Q :=
      UniqueFactorizationMonoid.prime_of_normalized_factor Q (Multiset.mem_filter.1 hQ).1
    exact (associated_iff_eq.1 (hP_pr.associated_of_dvd hQ_pr hPQ)) ▸ (Multiset.mem_filter.1 hQ).2
  let x₀ : ι := ((⟨I_S, hIS_supp⟩, ⟨J_S, hJS_supp⟩), (G, X, Y))
  have hx₀_mem : x₀ ∈ pair ⁻¹' {(I, J)} := Prod.ext hI_eq hJ_eq
  have h_val_eq : ((I.absNorm : ℝ) * J.absNorm) ^ (-σ) = f x₀ := by
    have hI_norm : (I.absNorm : ℝ) = I_S.absNorm * G.absNorm * (X.absNorm : ℝ) ^ 2 := by
      rw [← hI_eq]; simp only [map_mul, map_pow, Nat.cast_mul, Nat.cast_pow]
    have hJ_norm : (J.absNorm : ℝ) = J_S.absNorm * G.absNorm * (Y.absNorm : ℝ) ^ 2 := by
      rw [← hJ_eq]; simp only [map_mul, map_pow, Nat.cast_mul, Nat.cast_pow]
    rw [hI_norm, hJ_norm]
    have h_pos_IS : (0 : ℝ) < I_S.absNorm :=
      Nat.cast_pos.2 (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 hIS_supp.1))
    have h_pos_JS : (0 : ℝ) < J_S.absNorm :=
      Nat.cast_pos.2 (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 hJS_supp.1))
    have hG_ne : G ≠ ⊥ := fun h0 ↦ hI (by rw [← hI_eq, h0, Ideal.mul_bot, Ideal.bot_mul])
    have hX_ne : X ≠ ⊥ := fun h0 ↦ hI (by rw [← hI_eq, h0, sq, Ideal.bot_mul, Ideal.mul_bot])
    have hY_ne : Y ≠ ⊥ := fun h0 ↦ hJ (by rw [← hJ_eq, h0, sq, Ideal.bot_mul, Ideal.mul_bot])
    have h_pos_G : (0 : ℝ) < G.absNorm :=
      Nat.cast_pos.2 (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 hG_ne))
    have h_pos_X : (0 : ℝ) < X.absNorm :=
      Nat.cast_pos.2 (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 hX_ne))
    have h_pos_Y : (0 : ℝ) < Y.absNorm :=
      Nat.cast_pos.2 (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 hY_ne))
    have h_rearrange :
        (I_S.absNorm : ℝ) * G.absNorm * (X.absNorm : ℝ) ^ 2 *
          ((J_S.absNorm : ℝ) * G.absNorm * (Y.absNorm : ℝ) ^ 2) =
        ((I_S.absNorm : ℝ) * J_S.absNorm) *
          ((G.absNorm : ℝ) ^ 2 * ((X.absNorm : ℝ) ^ 2 * (Y.absNorm : ℝ) ^ 2)) := by ring
    rw [h_rearrange]
    rw [mul_rpow (by positivity) (by positivity), mul_rpow h_pos_IS.le h_pos_JS.le,
      mul_rpow (by positivity) (by positivity), mul_rpow (by positivity) (by positivity),
      ← rpow_natCast (G.absNorm : ℝ) 2, ← rpow_mul h_pos_G.le,
      ← rpow_natCast (X.absNorm : ℝ) 2, ← rpow_mul h_pos_X.le,
      ← rpow_natCast (Y.absNorm : ℝ) 2, ← rpow_mul h_pos_Y.le]
    simp only [f, x₀, Nat.cast_ofNat]
    have h2 : (2 : ℝ) * -σ = -(2 * σ) := by ring
    rw [h2]
  exact h_val_eq.trans_le ((hf_summ.subtype _).le_tsum ⟨x₀, hx₀_mem⟩ fun x _ ↦ hf_nonneg x)

/-- **Proposition M (Elliott's mean-value estimate over `k`, `W_0`-smoothed)**:
Let `a ≠ []`, `n ≥ 1`, `W_0 = heckeWeight (List.replicate n 0)`, `S` a finite set of prime ideals
of `𝓞 k`, `0 < δ ≤ 1`, and `X : Ideal (𝓞 k) → Ideal (𝓞 k) → ℂ` a bounded kernel (`‖X 𝔫 𝔞‖ ≤ 1`,
`X 𝔫 ⊥ = 0`) satisfying the smooth non-square character-sum bound:
whenever `¬ IsSquareOff k S (𝔫 * 𝔪)` (`𝔫, 𝔪 ≠ ⊥`) and `A ≥ 1`,
`‖∑' 𝔞, W_0 (Nm 𝔞 / A) * (X 𝔫 𝔞 * star (X 𝔪 𝔞))‖ ≤ C_pv * (Nm 𝔫 * Nm 𝔪) ^ (1 / 2 + δ / 2)`.
Then there exists `C > 0` such that for ALL `A ≥ 1`, ALL `u ≥ A ^ (-(1 / 2))`, and ALL
`α : Ideal (𝓞 k) → ℂ` with `α ⊥ = 0` and `∀ 𝔫, ‖α 𝔫‖ ≤ 1`:
`∑' 𝔞, W_0 (Nm 𝔞 / A) * ‖idealTheta k a (fun 𝔫 ↦ α 𝔫 * X 𝔫 𝔞) u‖ ^ 2 ≤ C * A ^ (1 + δ / 4) * u ^ (-2 * δ)`. -/
theorem sum_heckeWeight_zero_sq_idealTheta_le
    {a : List (Fin 2)} (ha : a ≠ []) {n : ℕ} (hn : 0 < n)
    (S : Finset (Ideal (𝓞 k))) (hS : ∀ P ∈ S, Prime P)
    {δ : ℝ} (hδ : 0 < δ) {C_pv : ℝ} (hC_pv_nonneg : 0 ≤ C_pv)
    {X : Ideal (𝓞 k) → Ideal (𝓞 k) → ℂ}
    (hX_bot : ∀ 𝔫, X 𝔫 ⊥ = 0) (hX_norm : ∀ 𝔫 𝔞, ‖X 𝔫 𝔞‖ ≤ 1)
    (hX_nonSq : ∀ (A : ℝ), 1 ≤ A → ∀ 𝔫 𝔪 : Ideal (𝓞 k), 𝔫 ≠ ⊥ → 𝔪 ≠ ⊥ →
      ¬IsSquareOff k S (𝔫 * 𝔪) →
      ‖∑' 𝔞 : Ideal (𝓞 k), (heckeWeight (List.replicate n 0) (𝔞.absNorm / A) : ℂ) *
          (X 𝔫 𝔞 * star (X 𝔪 𝔞))‖ ≤
        C_pv * ((𝔫.absNorm : ℝ) * 𝔪.absNorm) ^ (1 / 2 + δ / 2)) :
    ∃ C > (0 : ℝ), ∀ (A : ℝ), 1 ≤ A → ∀ u : ℝ, A ^ (-(1 / 2 : ℝ)) ≤ u →
      ∀ α : Ideal (𝓞 k) → ℂ, α ⊥ = 0 → (∀ 𝔫, ‖α 𝔫‖ ≤ 1) →
        Summable (fun 𝔞 : Ideal (𝓞 k) ↦
          heckeWeight (List.replicate n 0) (𝔞.absNorm / A) *
            ‖idealTheta k a (fun 𝔫 ↦ α 𝔫 * X 𝔫 𝔞) u‖ ^ 2) ∧
        (∑' 𝔞 : Ideal (𝓞 k),
          heckeWeight (List.replicate n 0) (𝔞.absNorm / A) *
            ‖idealTheta k a (fun 𝔫 ↦ α 𝔫 * X 𝔫 𝔞) u‖ ^ 2) ≤
          C * A ^ (1 + δ / 4) * u ^ (-2 * δ) := by
  let W0 := heckeWeight (List.replicate n 0)
  have ha0 : List.replicate n (0 : Fin 2) ≠ [] := by simp [hn.ne']
  -- Majorants for `W_a(Nm 𝔫 * u) * W_a(Nm 𝔪 * u)` at exponents `1/2 + δ` and `3/2 + δ`.
  obtain ⟨Cw₁, hCw₁_pos, hCw₁⟩ := exists_heckeWeight_le_rpow ha (B := 1 / 2 + δ) (by positivity)
  obtain ⟨Cw₂, hCw₂_pos, hCw₂⟩ := exists_heckeWeight_le_rpow ha (B := 3 / 2 + δ) (by positivity)
  -- Majorant for `∑' 𝔞 ≠ ⊥, W_0 (Nm 𝔞 / A) ≤ C_triv * A ^ (1 + δ / 4)`.
  obtain ⟨C0, hC0_pos, hC0⟩ := exists_heckeWeight_le_rpow ha0 (B := 1 + δ / 4) (by positivity)
  have h_zeta0 : Summable fun 𝔞 : Ideal (𝓞 k) ↦ (𝔞.absNorm : ℝ) ^ (-(1 + δ / 4)) :=
    New.summable_absNorm_rpow (K := k) (by linarith)
  let Z0 : ℝ := ∑' 𝔞 : Ideal (𝓞 k), (𝔞.absNorm : ℝ) ^ (-(1 + δ / 4))
  have hZ0_pos : 0 < Z0 :=
    (show (0 : ℝ) < ((⊤ : Ideal (𝓞 k)).absNorm : ℝ) ^ (-(1 + δ / 4)) by simp).trans_le
      (h_zeta0.le_tsum ⊤ fun _ _ ↦ by positivity)
  let C_triv : ℝ := C0 * Z0
  -- Ideal square-pair majorant `W` at `σ = 1 / 2 + δ`, and non-square majorant `(Nm 𝔫 * Nm 𝔪)^(-1 - δ/2)`.
  obtain ⟨W, hW_summ, hW_nonneg, hW_ge⟩ :=
    exists_summable_ideal_pair_of_isSquare_off k S hS (σ := 1 / 2 + δ) (by linarith)
  have h_zeta_ns : Summable fun 𝔫 : Ideal (𝓞 k) ↦ (𝔫.absNorm : ℝ) ^ (-(1 + δ / 2)) :=
    New.summable_absNorm_rpow (K := k) (by linarith)
  let M (p : Ideal (𝓞 k) × Ideal (𝓞 k)) : ℝ :=
    (Cw₁ ^ 2 * C_triv) * W p +
      (Cw₂ ^ 2 * C_pv) * ((p.1.absNorm : ℝ) ^ (-(1 + δ / 2)) * (p.2.absNorm : ℝ) ^ (-(1 + δ / 2)))
  have h_zeta_ns2 :=
    summable_prod_mul_of_nonneg h_zeta_ns h_zeta_ns (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  have hM_summ : Summable M :=
    (hW_summ.mul_left _).add (h_zeta_ns2.mul_left _)
  have hM_nonneg (p : Ideal (𝓞 k) × Ideal (𝓞 k)) : 0 ≤ M p :=
    add_nonneg (mul_nonneg (by positivity) (hW_nonneg p)) (by positivity)
  let C_tot : ℝ := ∑' p, M p
  have hC_tot_pos : 0 < C_tot := by
    have h_top : 0 < M (⊤, ⊤) := by
      have h1 : (0 : ℝ) < ((⊤ : Ideal (𝓞 k)).absNorm * (⊤ : Ideal (𝓞 k)).absNorm : ℝ) ^ (-(1 / 2 + δ)) := by
        simp
      have hsq_top : IsSquareOff k S (⊤ * ⊤) := ⟨by simp, fun P _ _ ↦ by
        rw [Ideal.top_mul, ← Ideal.one_eq_top, UniqueFactorizationMonoid.normalizedFactors_one]
        simp⟩
      have hW_top : 0 < W (⊤, ⊤) := h1.trans_le (hW_ge ⊤ ⊤ top_ne_bot top_ne_bot hsq_top)
      exact add_pos_of_pos_of_nonneg (mul_pos (by positivity) hW_top) (by positivity)
    exact h_top.trans_le (hM_summ.le_tsum (⊤, ⊤) fun p _ ↦ hM_nonneg p)
  refine ⟨C_tot, hC_tot_pos, fun A hA u hu α hα_bot hα_norm ↦ ?_⟩
  have hA_pos : 0 < A := zero_lt_one.trans_le hA
  have hu_pos : 0 < u := (rpow_pos_of_pos hA_pos _).trans_le hu
  -- Step 1: Bound `∑' 𝔞, W0 (Nm 𝔞 / A)` and show `W0 (Nm 𝔞 / A) ≥ 0` (for `𝔞 ≠ ⊥`).
  have hW0_term (𝔞 : Ideal (𝓞 k)) (h𝔞 : 𝔞 ≠ ⊥) :
      0 ≤ W0 (𝔞.absNorm / A) ∧ W0 (𝔞.absNorm / A) ≤ C0 * A ^ (1 + δ / 4) * (𝔞.absNorm : ℝ) ^ (-(1 + δ / 4)) := by
    have hNa : (0 : ℝ) < 𝔞.absNorm :=
      Nat.cast_pos.2 (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 h𝔞))
    refine ⟨heckeWeight_nonneg _ (div_pos hNa hA_pos), ?_⟩
    calc W0 (𝔞.absNorm / A)
      _ ≤ C0 * ((𝔞.absNorm : ℝ) / A) ^ (-(1 + δ / 4)) := hC0 _ (div_pos hNa hA_pos)
      _ = C0 * A ^ (1 + δ / 4) * (𝔞.absNorm : ℝ) ^ (-(1 + δ / 4)) := by
            rw [div_rpow hNa.le hA_pos.le, div_eq_mul_inv, ← rpow_neg hA_pos.le, neg_neg]; ring
  have hW0_summ : Summable fun 𝔞 : Ideal (𝓞 k) ↦ if 𝔞 = ⊥ then (0 : ℝ) else W0 (𝔞.absNorm / A) := by
    refine (h_zeta0.mul_left (C0 * A ^ (1 + δ / 4))).of_nonneg_of_le (fun 𝔞 ↦ ?_) fun 𝔞 ↦ ?_
    · split_ifs with h𝔞
      · exact le_rfl
      · exact (hW0_term 𝔞 h𝔞).1
    · split_ifs with h𝔞
      · positivity
      · exact (hW0_term 𝔞 h𝔞).2
  -- Notice that at `𝔞 = ⊥`, `idealTheta k a (fun 𝔫 ↦ α 𝔫 * X 𝔫 ⊥) u = 0` because `X 𝔫 ⊥ = 0`.
  have hθ_bot : idealTheta k a (fun 𝔫 ↦ α 𝔫 * X 𝔫 ⊥) u = 0 := by
    simp [idealTheta, idealThetaSeries, hX_bot]
  have hαX_norm (𝔞 𝔫 : Ideal (𝓞 k)) : ‖α 𝔫 * X 𝔫 𝔞‖ ≤ 1 := by
    grw [norm_mul, hα_norm 𝔫, hX_norm 𝔫 𝔞, mul_one]
  -- Uniform bound on `‖idealTheta k a (fun 𝔫 ↦ α 𝔫 * X 𝔫 𝔞) u‖` for fixed `u`, giving summability.
  obtain ⟨Cu, _, hCu⟩ := exists_norm_idealTheta_le_rpow k ha (B := 2) (by norm_num)
  have h_summ_lhs : Summable fun 𝔞 : Ideal (𝓞 k) ↦
      W0 (𝔞.absNorm / A) * ‖idealTheta k a (fun 𝔫 ↦ α 𝔫 * X 𝔫 𝔞) u‖ ^ 2 := by
    refine (hW0_summ.mul_right ((Cu * u ^ (2⁻¹ - 2 : ℝ)) ^ 2)).of_nonneg_of_le (fun 𝔞 ↦ ?_) fun 𝔞 ↦ ?_
    · by_cases h𝔞 : 𝔞 = ⊥
      · rw [h𝔞, hθ_bot]; simp
      · exact mul_nonneg (hW0_term 𝔞 h𝔞).1 (sq_nonneg _)
    · by_cases h𝔞 : 𝔞 = ⊥
      · rw [h𝔞, hθ_bot]; simp
      · rw [ite_eq_right h𝔞]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (hCu (by simp [hα_bot]) (hαX_norm 𝔞) u hu_pos) 2)
          (hW0_term 𝔞 h𝔞).1
  refine ⟨h_summ_lhs, ?_⟩
  -- Expand via triple Fubini over `(𝔞, (𝔫, 𝔪))`!
  obtain ⟨_, _, hC2_s⟩ := exists_norm_idealThetaSeries_le_rpow k ha (B := 2) (by norm_num)
  let term (𝔞 𝔫 : Ideal (𝓞 k)) : ℂ :=
    (√u : ℂ) * ((α 𝔫 * X 𝔫 𝔞) * (heckeWeight a (𝔫.absNorm * u) : ℂ))
  have h_term_sum (𝔞 : Ideal (𝓞 k)) : HasSum (term 𝔞) (idealTheta k a (fun 𝔫 ↦ α 𝔫 * X 𝔫 𝔞) u) :=
    (hC2_s (by simp [hα_bot]) (hαX_norm 𝔞) u hu_pos).1.hasSum.mul_left (√u : ℂ)
  let F : Ideal (𝓞 k) × (Ideal (𝓞 k) × Ideal (𝓞 k)) → ℂ := fun q ↦
    (if q.1 = ⊥ then (0 : ℂ) else (W0 (q.1.absNorm / A) : ℂ)) *
      (term q.1 q.2.1 * star (term q.1 q.2.2))
  -- Prove absolute summability of `F` on `Ideal (𝓞 k) × (Ideal (𝓞 k) × Ideal (𝓞 k))`.
  have h_zeta2 : Summable fun 𝔫 : Ideal (𝓞 k) ↦ (𝔫.absNorm : ℝ) ^ (-2 : ℝ) :=
    New.summable_absNorm_rpow (K := k) (by norm_num)
  obtain ⟨C2w, hC2w_pos, hC2w⟩ := exists_heckeWeight_le_rpow ha (B := 2) (by norm_num)
  have h_term_bd (𝔞 𝔫 : Ideal (𝓞 k)) :
      ‖term 𝔞 𝔫‖ ≤ √u * C2w * u ^ (-2 : ℝ) * (𝔫.absNorm : ℝ) ^ (-2 : ℝ) := by
    by_cases h𝔫 : 𝔫 = ⊥
    · rw [h𝔫]; simp only [term, hα_bot, zero_mul, mul_zero, norm_zero]; positivity
    · have hNn : (0 : ℝ) < 𝔫.absNorm :=
        Nat.cast_pos.2 (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 h𝔫))
      simp only [term, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sqrt_nonneg u),
        Real.norm_of_nonneg (heckeWeight_nonneg a (mul_pos hNn hu_pos))]
      calc √u * (‖α 𝔫‖ * ‖X 𝔫 𝔞‖ * heckeWeight a (𝔫.absNorm * u))
        _ = √u * (‖α 𝔫 * X 𝔫 𝔞‖ * heckeWeight a (𝔫.absNorm * u)) := by rw [norm_mul]
        _ ≤ √u * (1 * (C2w * ((𝔫.absNorm : ℝ) * u) ^ (-2 : ℝ))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul (hαX_norm 𝔞 𝔫)
                (hC2w _ (mul_pos hNn hu_pos)) (heckeWeight_nonneg a (mul_pos hNn hu_pos)) zero_le_one)
                (sqrt_nonneg u)
        _ = √u * C2w * u ^ (-2 : ℝ) * (𝔫.absNorm : ℝ) ^ (-2 : ℝ) := by
              rw [one_mul, mul_rpow hNn.le hu_pos.le]; ring
  have hF_summ : Summable F := by
    let g2 (𝔫 : Ideal (𝓞 k)) : ℝ := √u * C2w * u ^ (-2 : ℝ) * (𝔫.absNorm : ℝ) ^ (-2 : ℝ)
    have hg2 : Summable g2 := h_zeta2.mul_left _
    have hg2_2 :=
      summable_prod_mul_of_nonneg hg2 hg2 (fun _ ↦ by positivity) (fun _ ↦ by positivity)
    have h_maj :=
      summable_prod_mul_of_nonneg hW0_summ hg2_2
        (fun 𝔞 ↦ by
          by_cases h𝔞 : 𝔞 = ⊥
          · simp [h𝔞]
          · simp only [h𝔞, ↓reduceIte]; exact (hW0_term 𝔞 h𝔞).1)
        (fun _ ↦ by positivity)
    refine h_maj.of_norm_bounded fun q ↦ ?_
    by_cases h𝔞 : q.1 = ⊥
    · simp only [F, h𝔞, ↓reduceIte, zero_mul, norm_zero, le_rfl]
    · simp only [F, h𝔞, ↓reduceIte, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (hW0_term q.1 h𝔞).1, norm_star]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (h_term_bd q.1 q.2.1) (h_term_bd q.1 q.2.2) (norm_nonneg _) (by positivity))
        (hW0_term q.1 h𝔞).1
  -- Evaluate the sum over `𝔞` first, then swap to `(𝔫, 𝔪)` first.
  have h_lhs_eq :
      ((∑' 𝔞 : Ideal (𝓞 k), W0 (𝔞.absNorm / A) *
          ‖idealTheta k a (fun 𝔫 ↦ α 𝔫 * X 𝔫 𝔞) u‖ ^ 2 : ℝ) : ℂ) =
        ∑' 𝔞 : Ideal (𝓞 k), ∑' p : Ideal (𝓞 k) × Ideal (𝓞 k), F (𝔞, p) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun 𝔞 ↦ ?_
    by_cases h𝔞 : 𝔞 = ⊥
    · rw [h𝔞, hθ_bot, norm_zero, zero_pow two_ne_zero, mul_zero, Complex.ofReal_zero]
      exact ((tsum_congr fun p ↦ by simp only [F, ↓reduceIte, zero_mul]).trans tsum_zero).symm
    · have h_conj :
          ((W0 (𝔞.absNorm / A) * ‖idealTheta k a (fun 𝔫 ↦ α 𝔫 * X 𝔫 𝔞) u‖ ^ 2 : ℝ) : ℂ) =
            (W0 (𝔞.absNorm / A) : ℂ) *
              (idealTheta k a (fun 𝔫 ↦ α 𝔫 * X 𝔫 𝔞) u * star (idealTheta k a (fun 𝔫 ↦ α 𝔫 * X 𝔫 𝔞) u)) := by
        rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.star_def, Complex.mul_conj']
      have h_prod := (h_term_sum 𝔞).mul (g := star (term 𝔞)) (h_term_sum 𝔞).star
        (summable_mul_of_summable_norm (f := term 𝔞) (g := star (term 𝔞))
          (h_term_sum 𝔞).summable.norm (h_term_sum 𝔞).summable.star.norm)
      have h_mul := h_prod.mul_left (W0 (𝔞.absNorm / A) : ℂ)
      rw [h_conj, ← h_mul.tsum_eq]
      exact tsum_congr fun p ↦ by simp only [F, h𝔞, ↓reduceIte, Pi.star_apply]
  have h_swap :
      (∑' 𝔞 : Ideal (𝓞 k), ∑' p : Ideal (𝓞 k) × Ideal (𝓞 k), F (𝔞, p)) =
        ∑' p : Ideal (𝓞 k) × Ideal (𝓞 k), ∑' 𝔞 : Ideal (𝓞 k), F (𝔞, p) := by
    have h1 : (∑' q : Ideal (𝓞 k) × (Ideal (𝓞 k) × Ideal (𝓞 k)), F q) =
        ∑' 𝔞 : Ideal (𝓞 k), ∑' p : Ideal (𝓞 k) × Ideal (𝓞 k), F (𝔞, p) :=
      hF_summ.tsum_prod' fun 𝔞 ↦ hF_summ.comp_injective fun p₁ p₂ h ↦ by cases h; rfl
    have hF_swap : Summable fun q : (Ideal (𝓞 k) × Ideal (𝓞 k)) × Ideal (𝓞 k) ↦ F (q.2, q.1) :=
      hF_summ.comp_injective (Equiv.prodComm _ _).injective
    have h2 : (∑' q : (Ideal (𝓞 k) × Ideal (𝓞 k)) × Ideal (𝓞 k), F (q.2, q.1)) =
        ∑' p : Ideal (𝓞 k) × Ideal (𝓞 k), ∑' 𝔞 : Ideal (𝓞 k), F (𝔞, p) :=
      hF_swap.tsum_prod' fun p ↦ hF_summ.comp_injective fun 𝔞₁ 𝔞₂ h ↦ by cases h; rfl
    have h3 : (∑' q : Ideal (𝓞 k) × (Ideal (𝓞 k) × Ideal (𝓞 k)), F q) =
        ∑' q : (Ideal (𝓞 k) × Ideal (𝓞 k)) × Ideal (𝓞 k), F (q.2, q.1) :=
      ((Equiv.prodComm _ _).tsum_eq F).symm
    rw [← h1, h3, h2]
  -- Bound each `(𝔫, 𝔪)` term by `M (𝔫, 𝔪) * (A ^ (1 + δ / 4) * u ^ (-2 * δ))`.
  have h_pair_bound (p : Ideal (𝓞 k) × Ideal (𝓞 k)) :
      ‖∑' 𝔞 : Ideal (𝓞 k), F (𝔞, p)‖ ≤ M p * (A ^ (1 + δ / 4) * u ^ (-2 * δ)) := by
    rcases p with ⟨𝔫, 𝔪⟩
    by_cases h𝔫 : 𝔫 = ⊥
    · have hz : ∀ 𝔞, F (𝔞, (𝔫, 𝔪)) = 0 := fun 𝔞 ↦ by simp [F, term, h𝔫, hα_bot]
      rw [tsum_congr hz, tsum_zero, norm_zero]
      exact mul_nonneg (hM_nonneg _) (by positivity)
    by_cases h𝔪 : 𝔪 = ⊥
    · have hz : ∀ 𝔞, F (𝔞, (𝔫, 𝔪)) = 0 := fun 𝔞 ↦ by simp [F, term, h𝔪, hα_bot]
      rw [tsum_congr hz, tsum_zero, norm_zero]
      exact mul_nonneg (hM_nonneg _) (by positivity)
    have hNn : (0 : ℝ) < 𝔫.absNorm :=
      Nat.cast_pos.2 (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 h𝔫))
    have hNm : (0 : ℝ) < 𝔪.absNorm :=
      Nat.cast_pos.2 (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 h𝔪))
    have h_factor (𝔞 : Ideal (𝓞 k)) :
        F (𝔞, (𝔫, 𝔪)) =
          (α 𝔫 * star (α 𝔪) * ((u * heckeWeight a (𝔫.absNorm * u) * heckeWeight a (𝔪.absNorm * u) : ℝ) : ℂ)) *
            ((W0 (𝔞.absNorm / A) : ℂ) * (X 𝔫 𝔞 * star (X 𝔪 𝔞))) := by
      have h_sqrt : (√u : ℂ) * star (√u : ℂ) = (u : ℂ) := by
        simp [star_def, ← Complex.ofReal_mul, Real.mul_self_sqrt hu_pos.le]
      by_cases h𝔞 : 𝔞 = ⊥
      · simp [F, h𝔞, hX_bot]
      · simp only [F, term, h𝔞, ↓reduceIte, star_mul', Complex.star_def, Complex.conj_ofReal,
          Complex.ofReal_mul]
        calc (W0 (𝔞.absNorm / A) : ℂ) *
              ((√u : ℂ) * (α 𝔫 * X 𝔫 𝔞 * (heckeWeight a (𝔫.absNorm * u) : ℂ)) *
                ((starRingEnd ℂ) (√u : ℂ) * ((starRingEnd ℂ) (α 𝔪) * (starRingEnd ℂ) (X 𝔪 𝔞) *
                  (heckeWeight a (𝔪.absNorm * u) : ℂ))))
          _ = ((√u : ℂ) * star (√u : ℂ)) * (α 𝔫 * (starRingEnd ℂ) (α 𝔪)) *
                (heckeWeight a (𝔫.absNorm * u) : ℂ) * (heckeWeight a (𝔪.absNorm * u) : ℂ) *
                ((W0 (𝔞.absNorm / A) : ℂ) * (X 𝔫 𝔞 * (starRingEnd ℂ) (X 𝔪 𝔞))) := by
                simp only [Complex.star_def]; ring
          _ = _ := by rw [h_sqrt]; ring
    rw [tsum_congr h_factor, tsum_mul_left, norm_mul, norm_mul, norm_mul, norm_star,
      Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (mul_nonneg hu_pos.le
        (heckeWeight_nonneg a (mul_pos hNn hu_pos))) (heckeWeight_nonneg a (mul_pos hNm hu_pos)))]
    have h_α_le : ‖α 𝔫‖ * ‖α 𝔪‖ ≤ 1 := by grw [hα_norm 𝔫, hα_norm 𝔪, mul_one]
    have h_weight_bd (B : ℝ) (Cw : ℝ) (hCw_p : 0 < Cw)
        (hCw : ∀ y : ℝ, 0 < y → heckeWeight a y ≤ Cw * y ^ (-B)) :
        u * heckeWeight a (𝔫.absNorm * u) * heckeWeight a (𝔪.absNorm * u) ≤
          Cw ^ 2 * u ^ (1 - 2 * B) * ((𝔫.absNorm : ℝ) * 𝔪.absNorm) ^ (-B) := by
      calc u * heckeWeight a (𝔫.absNorm * u) * heckeWeight a (𝔪.absNorm * u)
        _ ≤ u * (Cw * ((𝔫.absNorm : ℝ) * u) ^ (-B)) * (Cw * ((𝔪.absNorm : ℝ) * u) ^ (-B)) := by
              gcongr
              · exact heckeWeight_nonneg a (mul_pos hNm hu_pos)
              · exact hCw _ (mul_pos hNn hu_pos)
              · exact hCw _ (mul_pos hNm hu_pos)
        _ = Cw ^ 2 * u ^ (1 - 2 * B) * ((𝔫.absNorm : ℝ) * 𝔪.absNorm) ^ (-B) := by
              rw [mul_rpow hNn.le hu_pos.le, mul_rpow hNm.le hu_pos.le, mul_rpow hNn.le hNm.le]
              have hu_eq : u * u ^ (-B) * u ^ (-B) = u ^ (1 - 2 * B) := by
                rw [mul_assoc, ← rpow_add hu_pos, mul_comm u, ← rpow_add_one hu_pos.ne']
                ring_nf
              calc u * (Cw * ((𝔫.absNorm : ℝ) ^ (-B) * u ^ (-B))) *
                    (Cw * ((𝔪.absNorm : ℝ) ^ (-B) * u ^ (-B)))
                _ = Cw ^ 2 * (u * u ^ (-B) * u ^ (-B)) *
                      ((𝔫.absNorm : ℝ) ^ (-B) * (𝔪.absNorm : ℝ) ^ (-B)) := by ring
                _ = Cw ^ 2 * u ^ (1 - 2 * B) *
                      ((𝔫.absNorm : ℝ) ^ (-B) * (𝔪.absNorm : ℝ) ^ (-B)) := by rw [hu_eq]
    by_cases hsq : IsSquareOff k S (𝔫 * 𝔪)
    · -- Square-off pair: bound inner sum trivially by `C_triv * A ^ (1 + δ / 4)`.
      have h_triv :
          ‖∑' 𝔞 : Ideal (𝓞 k), (W0 (𝔞.absNorm / A) : ℂ) * (X 𝔫 𝔞 * star (X 𝔪 𝔞))‖ ≤
            C_triv * A ^ (1 + δ / 4) := by
        have h_maj : HasSum (fun 𝔞 : Ideal (𝓞 k) ↦ C0 * A ^ (1 + δ / 4) * (𝔞.absNorm : ℝ) ^ (-(1 + δ / 4)))
            (C0 * A ^ (1 + δ / 4) * Z0) := h_zeta0.hasSum.mul_left _
        have h_le (𝔞 : Ideal (𝓞 k)) :
            ‖(W0 (𝔞.absNorm / A) : ℂ) * (X 𝔫 𝔞 * star (X 𝔪 𝔞))‖ ≤
              C0 * A ^ (1 + δ / 4) * (𝔞.absNorm : ℝ) ^ (-(1 + δ / 4)) := by
          by_cases h𝔞 : 𝔞 = ⊥
          · simp only [h𝔞, hX_bot, zero_mul, mul_zero, norm_zero]; positivity
          · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hW0_term 𝔞 h𝔞).1, norm_star]
            calc W0 (𝔞.absNorm / A) * (‖X 𝔫 𝔞‖ * ‖X 𝔪 𝔞‖)
              _ ≤ W0 (𝔞.absNorm / A) * 1 :=
                    mul_le_mul_of_nonneg_left (by grw [hX_norm 𝔫 𝔞, hX_norm 𝔪 𝔞, mul_one])
                      (hW0_term 𝔞 h𝔞).1
              _ ≤ C0 * A ^ (1 + δ / 4) * (𝔞.absNorm : ℝ) ^ (-(1 + δ / 4)) := by
                    rw [mul_one]; exact (hW0_term 𝔞 h𝔞).2
        exact (tsum_of_norm_bounded h_maj h_le).trans_eq (by dsimp [C_triv]; ring)
      have hw_nn : 0 ≤ u * heckeWeight a (𝔫.absNorm * u) * heckeWeight a (𝔪.absNorm * u) :=
        mul_nonneg (mul_nonneg hu_pos.le (heckeWeight_nonneg a (mul_pos hNn hu_pos)))
          (heckeWeight_nonneg a (mul_pos hNm hu_pos))
      calc ‖α 𝔫‖ * ‖α 𝔪‖ * (u * heckeWeight a (𝔫.absNorm * u) * heckeWeight a (𝔪.absNorm * u)) *
              ‖∑' 𝔞 : Ideal (𝓞 k), (W0 (𝔞.absNorm / A) : ℂ) * (X 𝔫 𝔞 * star (X 𝔪 𝔞))‖
        _ ≤ (1 * (Cw₁ ^ 2 * u ^ (1 - 2 * (1 / 2 + δ)) * ((𝔫.absNorm : ℝ) * 𝔪.absNorm) ^ (-(1 / 2 + δ)))) *
              (C_triv * A ^ (1 + δ / 4)) :=
              mul_le_mul (mul_le_mul h_α_le (h_weight_bd (1 / 2 + δ) Cw₁ hCw₁_pos hCw₁) hw_nn zero_le_one)
                h_triv (norm_nonneg _) (by positivity)
        _ ≤ (Cw₁ ^ 2 * C_triv * W (𝔫, 𝔪)) * (A ^ (1 + δ / 4) * u ^ (-2 * δ)) := by
              rw [one_mul, show (1 : ℝ) - 2 * (1 / 2 + δ) = -2 * δ by ring]
              have hW_bd := hW_ge 𝔫 𝔪 h𝔫 h𝔪 hsq
              calc Cw₁ ^ 2 * u ^ (-2 * δ) * ((𝔫.absNorm : ℝ) * 𝔪.absNorm) ^ (-(1 / 2 + δ)) *
                    (C_triv * A ^ (1 + δ / 4))
                _ = (Cw₁ ^ 2 * C_triv * ((𝔫.absNorm : ℝ) * 𝔪.absNorm) ^ (-(1 / 2 + δ))) *
                      (A ^ (1 + δ / 4) * u ^ (-2 * δ)) := by ring
                _ ≤ (Cw₁ ^ 2 * C_triv * W (𝔫, 𝔪)) * (A ^ (1 + δ / 4) * u ^ (-2 * δ)) :=
                      mul_le_mul_of_nonneg_right
                        (mul_le_mul_of_nonneg_left hW_bd (by positivity)) (by positivity)
        _ ≤ M (𝔫, 𝔪) * (A ^ (1 + δ / 4) * u ^ (-2 * δ)) :=
              mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
    · -- Non-square-off pair: apply `hX_nonSq` and `u ^ (-2) ≤ A ≤ A ^ (1 + δ / 4)`.
      have hu_sq : u ^ (-2 : ℝ) ≤ A := by
        calc u ^ (-2 : ℝ) ≤ (A ^ (-(1 / 2 : ℝ))) ^ (-2 : ℝ) :=
              rpow_le_rpow_of_nonpos (rpow_pos_of_pos hA_pos _) hu (by norm_num)
          _ = A := by rw [← rpow_mul hA_pos.le]; norm_num
      have hA_le : A ≤ A ^ (1 + δ / 4) := by
        conv_lhs => rw [← rpow_one A]
        exact rpow_le_rpow_of_exponent_le hA (by linarith)
      have hw_nn : 0 ≤ u * heckeWeight a (𝔫.absNorm * u) * heckeWeight a (𝔪.absNorm * u) :=
        mul_nonneg (mul_nonneg hu_pos.le (heckeWeight_nonneg a (mul_pos hNn hu_pos)))
          (heckeWeight_nonneg a (mul_pos hNm hu_pos))
      calc ‖α 𝔫‖ * ‖α 𝔪‖ * (u * heckeWeight a (𝔫.absNorm * u) * heckeWeight a (𝔪.absNorm * u)) *
              ‖∑' 𝔞 : Ideal (𝓞 k), (W0 (𝔞.absNorm / A) : ℂ) * (X 𝔫 𝔞 * star (X 𝔪 𝔞))‖
        _ ≤ (1 * (Cw₂ ^ 2 * u ^ (1 - 2 * (3 / 2 + δ)) * ((𝔫.absNorm : ℝ) * 𝔪.absNorm) ^ (-(3 / 2 + δ)))) *
              (C_pv * ((𝔫.absNorm : ℝ) * 𝔪.absNorm) ^ (1 / 2 + δ / 2)) :=
              mul_le_mul (mul_le_mul h_α_le (h_weight_bd (3 / 2 + δ) Cw₂ hCw₂_pos hCw₂) hw_nn zero_le_one)
                (hX_nonSq A hA 𝔫 𝔪 h𝔫 h𝔪 hsq) (norm_nonneg _) (by positivity)
        _ = Cw₂ ^ 2 * C_pv * (((𝔫.absNorm : ℝ) * 𝔪.absNorm) ^ (-(1 + δ / 2))) *
              (u ^ (-2 : ℝ) * u ^ (-2 * δ)) := by
              rw [one_mul, show (1 : ℝ) - 2 * (3 / 2 + δ) = -2 + -2 * δ by ring, rpow_add hu_pos]
              have h_comb :
                  ((𝔫.absNorm : ℝ) * 𝔪.absNorm) ^ (-(3 / 2 + δ)) *
                    ((𝔫.absNorm : ℝ) * 𝔪.absNorm) ^ (1 / 2 + δ / 2) =
                  ((𝔫.absNorm : ℝ) * 𝔪.absNorm) ^ (-(1 + δ / 2)) := by
                rw [← rpow_add (mul_pos hNn hNm)]; ring_nf
              calc Cw₂ ^ 2 * (u ^ (-2 : ℝ) * u ^ (-2 * δ)) *
                    ((𝔫.absNorm : ℝ) * 𝔪.absNorm) ^ (-(3 / 2 + δ)) *
                    (C_pv * ((𝔫.absNorm : ℝ) * 𝔪.absNorm) ^ (1 / 2 + δ / 2))
                _ = Cw₂ ^ 2 * C_pv *
                      (((𝔫.absNorm : ℝ) * 𝔪.absNorm) ^ (-(3 / 2 + δ)) *
                        ((𝔫.absNorm : ℝ) * 𝔪.absNorm) ^ (1 / 2 + δ / 2)) *
                      (u ^ (-2 : ℝ) * u ^ (-2 * δ)) := by ring
                _ = _ := by rw [h_comb]
        _ ≤ Cw₂ ^ 2 * C_pv * ((𝔫.absNorm : ℝ) ^ (-(1 + δ / 2)) * (𝔪.absNorm : ℝ) ^ (-(1 + δ / 2))) *
              (A ^ (1 + δ / 4) * u ^ (-2 * δ)) := by
              rw [mul_rpow hNn.le hNm.le]
              gcongr
              exact hu_sq.trans hA_le
        _ ≤ M (𝔫, 𝔪) * (A ^ (1 + δ / 4) * u ^ (-2 * δ)) :=
              mul_le_mul_of_nonneg_right
                (le_add_of_nonneg_left (mul_nonneg (by positivity) (hW_nonneg (𝔫, 𝔪)))) (by positivity)
  have h_sum_norm :
      ‖∑' p : Ideal (𝓞 k) × Ideal (𝓞 k), ∑' 𝔞 : Ideal (𝓞 k), F (𝔞, p)‖ ≤
        C_tot * (A ^ (1 + δ / 4) * u ^ (-2 * δ)) :=
    tsum_of_norm_bounded (hM_summ.hasSum.mul_right (A ^ (1 + δ / 4) * u ^ (-2 * δ))) h_pair_bound
  have h_lhs_nonneg :
      0 ≤ ∑' 𝔞 : Ideal (𝓞 k), W0 (𝔞.absNorm / A) * ‖idealTheta k a (fun 𝔫 ↦ α 𝔫 * X 𝔫 𝔞) u‖ ^ 2 :=
    tsum_nonneg fun 𝔞 ↦ by
      by_cases h𝔞 : 𝔞 = ⊥
      · rw [h𝔞, hθ_bot]; simp
      · exact mul_nonneg (hW0_term 𝔞 h𝔞).1 (sq_nonneg _)
  calc ∑' 𝔞 : Ideal (𝓞 k), W0 (𝔞.absNorm / A) * ‖idealTheta k a (fun 𝔫 ↦ α 𝔫 * X 𝔫 𝔞) u‖ ^ 2
    _ = ‖((∑' 𝔞 : Ideal (𝓞 k), W0 (𝔞.absNorm / A) *
            ‖idealTheta k a (fun 𝔫 ↦ α 𝔫 * X 𝔫 𝔞) u‖ ^ 2 : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_of_nonneg h_lhs_nonneg]
    _ = ‖∑' p : Ideal (𝓞 k) × Ideal (𝓞 k), ∑' 𝔞 : Ideal (𝓞 k), F (𝔞, p)‖ := by
          rw [h_lhs_eq, h_swap]
    _ ≤ C_tot * (A ^ (1 + δ / 4) * u ^ (-2 * δ)) := h_sum_norm
    _ = C_tot * A ^ (1 + δ / 4) * u ^ (-2 * δ) := by ring

/-- **Corollary M' (`W_0`-smoothed second moment of tail integral over `k`)**: under the hypotheses
of Proposition M, for every finite set `F` of nonzero ideals of `𝓞 k`, every `T ≥ 1`, and every
`α` with `α ⊥ = 0`, `‖α 𝔫‖ ≤ 1`:
`∑ 𝔞 ∈ F, W_0 (Nm 𝔞 / T²) * idealThetaTailIntegral k a (fun 𝔫 ↦ α 𝔫 * X 𝔫 𝔞) T ^ 2 ≤ C * T ^ (2 + 5 * δ / 2)`
(applying weighted Cauchy–Schwarz inside the `u`-integral preserves the second moment over `F` and
doubles the zero-density saving exponent; strictly supersedes the former first-moment
`sum_heckeWeight_zero_idealThetaTailIntegral_le`). -/
theorem sum_heckeWeight_zero_sq_idealThetaTailIntegral_le
    {a : List (Fin 2)} (ha : a ≠ []) {n : ℕ} (hn : 0 < n)
    (S : Finset (Ideal (𝓞 k))) (hS : ∀ P ∈ S, Prime P)
    {δ : ℝ} (hδ : 0 < δ) {C_pv : ℝ} (hC_pv_nonneg : 0 ≤ C_pv)
    {X : Ideal (𝓞 k) → Ideal (𝓞 k) → ℂ}
    (hX_bot : ∀ 𝔫, X 𝔫 ⊥ = 0) (hX_norm : ∀ 𝔫 𝔞, ‖X 𝔫 𝔞‖ ≤ 1)
    (hX_nonSq : ∀ (A : ℝ), 1 ≤ A → ∀ 𝔫 𝔪 : Ideal (𝓞 k), 𝔫 ≠ ⊥ → 𝔪 ≠ ⊥ →
      ¬IsSquareOff k S (𝔫 * 𝔪) →
      ‖∑' 𝔞 : Ideal (𝓞 k), (heckeWeight (List.replicate n 0) (𝔞.absNorm / A) : ℂ) *
          (X 𝔫 𝔞 * star (X 𝔪 𝔞))‖ ≤
        C_pv * ((𝔫.absNorm : ℝ) * 𝔪.absNorm) ^ (1 / 2 + δ / 2)) :
    ∃ C > (0 : ℝ), ∀ (T : ℝ), 1 ≤ T → ∀ (F : Finset (Ideal (𝓞 k))), (∀ 𝔞 ∈ F, 𝔞 ≠ ⊥) →
      ∀ α : Ideal (𝓞 k) → ℂ, α ⊥ = 0 → (∀ 𝔫, ‖α 𝔫‖ ≤ 1) →
        ∑ 𝔞 ∈ F, heckeWeight (List.replicate n 0) (𝔞.absNorm / T ^ 2) *
            idealThetaTailIntegral k a (fun 𝔫 ↦ α 𝔫 * X 𝔫 𝔞) T ^ 2 ≤
          C * T ^ (2 + 5 * δ / 2) := by
  let W0 := heckeWeight (List.replicate n 0)
  obtain ⟨C_sq, hC_sq_pos, hC_sq⟩ :=
    sum_heckeWeight_zero_sq_idealTheta_le k ha hn S hS hδ hC_pv_nonneg hX_bot hX_norm hX_nonSq
  obtain ⟨C_int, hC_int_pos, hC_int⟩ :=
    exists_norm_idealTheta_le_rpow k ha (B := δ / 2 + 3 / 2) (by linarith)
  -- First prove the single-theta squared-integral bound `∑ W0 * (∫ ‖θ_𝔞‖/u)² ≤ (C_sq / δ²) T^(2 + 5δ/2)`.
  have h_one (T : ℝ) (hT1 : 1 ≤ T) (F : Finset (Ideal (𝓞 k))) (hF : ∀ 𝔞 ∈ F, 𝔞 ≠ ⊥)
      (α : Ideal (𝓞 k) → ℂ) (hα_bot : α ⊥ = 0) (hα_norm : ∀ 𝔫, ‖α 𝔫‖ ≤ 1) :
      ∑ 𝔞 ∈ F, W0 (𝔞.absNorm / T ^ 2) *
          (∫ u : ℝ in Ioi T⁻¹, ‖idealTheta k a (fun 𝔫 ↦ α 𝔫 * X 𝔫 𝔞) u‖ / u) ^ 2 ≤
        (C_sq / δ ^ 2) * T ^ (2 + 5 * δ / 2) := by
    have hT : 0 < T := zero_lt_one.trans_le hT1
    have hT2_ge : 1 ≤ T ^ 2 := one_le_pow₀ hT1
    have hT2_pos : 0 < T ^ 2 := sq_pos_of_pos hT
    have h_W0_nn (𝔞 : Ideal (𝓞 k)) (h𝔞 : 𝔞 ≠ ⊥) : 0 ≤ W0 (𝔞.absNorm / T ^ 2) :=
      heckeWeight_nonneg _ (div_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero
        (Ideal.absNorm_eq_zero_iff.not.2 h𝔞))) hT2_pos)
    have h_int_div (𝔞 : Ideal (𝓞 k)) :
        IntegrableOn (fun u : ℝ ↦ ‖idealTheta k a (fun 𝔫 ↦ α 𝔫 * X 𝔫 𝔞) u‖ / u) (Ioi T⁻¹) :=
      integrableOn_norm_idealTheta_div ha (by simp [hα_bot])
        (fun 𝔫 ↦ by grw [norm_mul, hα_norm 𝔫, hX_norm 𝔫 𝔞, mul_one]) (inv_pos.2 hT)
    have h_int_sq (𝔞 : Ideal (𝓞 k)) :
        IntegrableOn (fun u : ℝ ↦ ‖idealTheta k a (fun 𝔫 ↦ α 𝔫 * X 𝔫 𝔞) u‖ ^ 2 * u ^ (δ - 1))
          (Ioi T⁻¹) := by
      have h_maj : IntegrableOn (fun u : ℝ ↦ C_int ^ 2 * u ^ (-3 : ℝ)) (Ioi T⁻¹) :=
        (integrableOn_Ioi_rpow_of_lt (by norm_num) (inv_pos.2 hT)).const_mul (C_int ^ 2)
      have h_meas : Measurable fun u : ℝ ↦
          ‖idealTheta k a (fun 𝔫 ↦ α 𝔫 * X 𝔫 𝔞) u‖ ^ 2 * u ^ (δ - 1) :=
        ((measurable_idealTheta k a _).norm.pow_const 2).mul (measurable_id.pow_const _)
      refine h_maj.mono' h_meas.aestronglyMeasurable
        (ae_restrict_of_forall_mem measurableSet_Ioi fun u (hu : T⁻¹ < u) ↦ ?_)
      have hu_pos : 0 < u := (inv_pos.2 hT).trans hu
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (rpow_nonneg hu_pos.le _))]
      have hθ := hC_int (c := fun 𝔫 ↦ α 𝔫 * X 𝔫 𝔞) (by simp [hα_bot])
        (fun 𝔫 ↦ by grw [norm_mul, hα_norm 𝔫, hX_norm 𝔫 𝔞, mul_one]) u hu_pos
      have hθ2 : ‖idealTheta k a (fun 𝔫 ↦ α 𝔫 * X 𝔫 𝔞) u‖ ^ 2 ≤
          C_int ^ 2 * u ^ (-(δ + 2)) := by
        calc ‖idealTheta k a (fun 𝔫 ↦ α 𝔫 * X 𝔫 𝔞) u‖ ^ 2
            ≤ (C_int * u ^ (2⁻¹ - (δ / 2 + 3 / 2))) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hθ 2
          _ = C_int ^ 2 * (u ^ (2⁻¹ - (δ / 2 + 3 / 2))) ^ 2 := mul_pow _ _ 2
          _ = C_int ^ 2 * u ^ (-(δ + 2)) := by
              rw [← rpow_natCast (u ^ (2⁻¹ - (δ / 2 + 3 / 2))) 2, ← rpow_mul hu_pos.le]
              congr 2; norm_num; ring
      calc ‖idealTheta k a (fun 𝔫 ↦ α 𝔫 * X 𝔫 𝔞) u‖ ^ 2 * u ^ (δ - 1)
          ≤ (C_int ^ 2 * u ^ (-(δ + 2))) * u ^ (δ - 1) :=
            mul_le_mul_of_nonneg_right hθ2 (rpow_nonneg hu_pos.le _)
        _ = C_int ^ 2 * u ^ (-3 : ℝ) := by
            rw [mul_assoc, ← rpow_add hu_pos]; congr 2; ring
    have h_int_each (𝔞 : Ideal (𝓞 k)) :
        IntegrableOn (fun u : ℝ ↦ W0 (𝔞.absNorm / T ^ 2) *
            (‖idealTheta k a (fun 𝔫 ↦ α 𝔫 * X 𝔫 𝔞) u‖ ^ 2 * u ^ (δ - 1))) (Ioi T⁻¹) :=
      (h_int_sq 𝔞).const_mul _
    have h_pow_T : (T ^ 2) ^ (1 + δ / 4) = T ^ (2 + δ / 2) := by
      rw [← rpow_natCast T 2, ← rpow_mul hT.le]; ring_nf
    calc ∑ 𝔞 ∈ F, W0 (𝔞.absNorm / T ^ 2) *
            (∫ u : ℝ in Ioi T⁻¹, ‖idealTheta k a (fun 𝔫 ↦ α 𝔫 * X 𝔫 𝔞) u‖ / u) ^ 2
      _ ≤ ∑ 𝔞 ∈ F, W0 (𝔞.absNorm / T ^ 2) *
            ((T ^ δ / δ) * ∫ u : ℝ in Ioi T⁻¹,
              ‖idealTheta k a (fun 𝔫 ↦ α 𝔫 * X 𝔫 𝔞) u‖ ^ 2 * u ^ (δ - 1)) :=
          Finset.sum_le_sum fun 𝔞 h𝔞 ↦
            mul_le_mul_of_nonneg_left
              (sq_integral_div_le_mul_integral_sq hT hδ (h_int_div 𝔞) (h_int_sq 𝔞))
              (h_W0_nn 𝔞 (hF 𝔞 h𝔞))
      _ = (T ^ δ / δ) * ∫ u : ℝ in Ioi T⁻¹,
            ∑ 𝔞 ∈ F, W0 (𝔞.absNorm / T ^ 2) *
              (‖idealTheta k a (fun 𝔫 ↦ α 𝔫 * X 𝔫 𝔞) u‖ ^ 2 * u ^ (δ - 1)) := by
          have h_pull :
              (∑ 𝔞 ∈ F, W0 (𝔞.absNorm / T ^ 2) *
                  ((T ^ δ / δ) * ∫ u : ℝ in Ioi T⁻¹,
                    ‖idealTheta k a (fun 𝔫 ↦ α 𝔫 * X 𝔫 𝔞) u‖ ^ 2 * u ^ (δ - 1))) =
                (T ^ δ / δ) * ∑ 𝔞 ∈ F, ∫ u : ℝ in Ioi T⁻¹,
                  W0 (𝔞.absNorm / T ^ 2) *
                    (‖idealTheta k a (fun 𝔫 ↦ α 𝔫 * X 𝔫 𝔞) u‖ ^ 2 * u ^ (δ - 1)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun 𝔞 _ ↦ ?_
            rw [integral_const_mul]; ring
          rw [h_pull, integral_finsetSum F fun 𝔞 _ ↦ h_int_each 𝔞]
      _ ≤ (T ^ δ / δ) * ∫ u : ℝ in Ioi T⁻¹, C_sq * T ^ (2 + δ / 2) * u ^ (-δ - 1) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine setIntegral_mono_on (integrable_finsetSum F fun 𝔞 _ ↦ h_int_each 𝔞)
            ((integrableOn_Ioi_rpow_of_lt (by linarith) (inv_pos.2 hT)).const_mul _)
            measurableSet_Ioi fun u (hu : T⁻¹ < u) ↦ ?_
          have hu_pos : 0 < u := (inv_pos.2 hT).trans hu
          have hu_ge : (T ^ 2) ^ (-(1 / 2 : ℝ)) ≤ u := by
            have h_eq : (T ^ 2) ^ (-(1 / 2 : ℝ)) = T⁻¹ := by
              rw [← rpow_natCast T 2, ← rpow_mul hT.le]; norm_num [rpow_neg_one]
            exact h_eq.le.trans hu.le
          obtain ⟨h_summ_sq, h_tsum_sq⟩ := hC_sq (T ^ 2) hT2_ge u hu_ge α hα_bot hα_norm
          have h_fin_sq :
              ∑ 𝔞 ∈ F, W0 (𝔞.absNorm / T ^ 2) * ‖idealTheta k a (fun 𝔫 ↦ α 𝔫 * X 𝔫 𝔞) u‖ ^ 2 ≤
                C_sq * (T ^ 2) ^ (1 + δ / 4) * u ^ (-2 * δ) :=
            (h_summ_sq.sum_le_tsum F fun 𝔞 _ ↦ by
              by_cases h𝔞 : 𝔞 = ⊥
              · simp [h𝔞, idealTheta, idealThetaSeries, hX_bot]
              · exact mul_nonneg (h_W0_nn 𝔞 h𝔞) (sq_nonneg _)).trans h_tsum_sq
          have h_fac :
              (∑ 𝔞 ∈ F, W0 (𝔞.absNorm / T ^ 2) *
                  (‖idealTheta k a (fun 𝔫 ↦ α 𝔫 * X 𝔫 𝔞) u‖ ^ 2 * u ^ (δ - 1))) =
                (∑ 𝔞 ∈ F, W0 (𝔞.absNorm / T ^ 2) *
                  ‖idealTheta k a (fun 𝔫 ↦ α 𝔫 * X 𝔫 𝔞) u‖ ^ 2) * u ^ (δ - 1) := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          rw [h_fac]
          calc (∑ 𝔞 ∈ F, W0 (𝔞.absNorm / T ^ 2) * ‖idealTheta k a (fun 𝔫 ↦ α 𝔫 * X 𝔫 𝔞) u‖ ^ 2) *
                  u ^ (δ - 1)
              ≤ (C_sq * (T ^ 2) ^ (1 + δ / 4) * u ^ (-2 * δ)) * u ^ (δ - 1) :=
                mul_le_mul_of_nonneg_right h_fin_sq (rpow_nonneg hu_pos.le _)
            _ = C_sq * T ^ (2 + δ / 2) * u ^ (-δ - 1) := by
                rw [h_pow_T, mul_assoc, ← rpow_add hu_pos]; congr 2; ring
      _ = (C_sq / δ ^ 2) * T ^ (2 + 5 * δ / 2) := by
          rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) (inv_pos.2 hT),
            show -δ - 1 + 1 = -δ by ring, inv_rpow hT.le, rpow_neg hT.le, inv_inv, neg_div_neg_eq]
          have hT_comb : T ^ δ * (T ^ (2 + δ / 2) * T ^ δ) = T ^ (2 + 5 * δ / 2) := by
            rw [← rpow_add hT, ← rpow_add hT]; congr 1; ring
          calc (T ^ δ / δ) * (C_sq * T ^ (2 + δ / 2) * (T ^ δ / δ))
              = (C_sq / δ ^ 2) * (T ^ δ * (T ^ (2 + δ / 2) * T ^ δ)) := by ring
            _ = (C_sq / δ ^ 2) * T ^ (2 + 5 * δ / 2) := by rw [hT_comb]
  refine ⟨4 * (C_sq / δ ^ 2), by positivity, fun T hT1 F hF α hα_bot hα_norm ↦ ?_⟩
  have hT : 0 < T := zero_lt_one.trans_le hT1
  have hT2_pos : 0 < T ^ 2 := sq_pos_of_pos hT
  have h_W0_nn (𝔞 : Ideal (𝓞 k)) (h𝔞 : 𝔞 ≠ ⊥) : 0 ≤ W0 (𝔞.absNorm / T ^ 2) :=
    heckeWeight_nonneg _ (div_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero
      (Ideal.absNorm_eq_zero_iff.not.2 h𝔞))) hT2_pos)
  have h_pt (𝔞 : Ideal (𝓞 k)) (h𝔞 : 𝔞 ∈ F) :
      W0 (𝔞.absNorm / T ^ 2) * idealThetaTailIntegral k a (fun 𝔫 ↦ α 𝔫 * X 𝔫 𝔞) T ^ 2 ≤
        2 * (W0 (𝔞.absNorm / T ^ 2) *
            (∫ u : ℝ in Ioi T⁻¹, ‖idealTheta k a (fun 𝔫 ↦ α 𝔫 * X 𝔫 𝔞) u‖ / u) ^ 2) +
        2 * (W0 (𝔞.absNorm / T ^ 2) *
            (∫ u : ℝ in Ioi T⁻¹, ‖idealTheta k a (fun 𝔫 ↦ (α 𝔫 * idealMoebius k 𝔫) * X 𝔫 𝔞) u‖ / u) ^ 2) := by
    rw [idealThetaTailIntegral_eq_add ha (by simp [hα_bot])
      (fun 𝔫 ↦ by grw [norm_mul, hα_norm 𝔫, hX_norm 𝔫 𝔞, mul_one]) hT]
    have hfun : (fun 𝔫 ↦ α 𝔫 * X 𝔫 𝔞 * idealMoebius k 𝔫) =
        (fun 𝔫 ↦ (α 𝔫 * idealMoebius k 𝔫) * X 𝔫 𝔞) := funext fun 𝔫 ↦ by ring
    rw [hfun]
    have hW := h_W0_nn 𝔞 (hF 𝔞 h𝔞)
    nlinarith [hW, sq_nonneg ((∫ u : ℝ in Ioi T⁻¹, ‖idealTheta k a (fun 𝔫 ↦ α 𝔫 * X 𝔫 𝔞) u‖ / u) -
      (∫ u : ℝ in Ioi T⁻¹, ‖idealTheta k a (fun 𝔫 ↦ (α 𝔫 * idealMoebius k 𝔫) * X 𝔫 𝔞) u‖ / u))]
  have h_a1 := h_one T hT1 F hF α hα_bot hα_norm
  have h_a2 := h_one T hT1 F hF (fun 𝔫 ↦ α 𝔫 * idealMoebius k 𝔫) (by simp [hα_bot])
    (fun 𝔫 ↦ by grw [norm_mul, hα_norm 𝔫, norm_idealMoebius_le_one k 𝔫, mul_one])
  calc ∑ 𝔞 ∈ F, W0 (𝔞.absNorm / T ^ 2) *
          idealThetaTailIntegral k a (fun 𝔫 ↦ α 𝔫 * X 𝔫 𝔞) T ^ 2
      ≤ ∑ 𝔞 ∈ F,
          (2 * (W0 (𝔞.absNorm / T ^ 2) *
              (∫ u : ℝ in Ioi T⁻¹, ‖idealTheta k a (fun 𝔫 ↦ α 𝔫 * X 𝔫 𝔞) u‖ / u) ^ 2) +
            2 * (W0 (𝔞.absNorm / T ^ 2) *
              (∫ u : ℝ in Ioi T⁻¹, ‖idealTheta k a (fun 𝔫 ↦ (α 𝔫 * idealMoebius k 𝔫) * X 𝔫 𝔞) u‖ / u) ^ 2)) :=
        Finset.sum_le_sum h_pt
    _ = 2 * (∑ 𝔞 ∈ F, W0 (𝔞.absNorm / T ^ 2) *
              (∫ u : ℝ in Ioi T⁻¹, ‖idealTheta k a (fun 𝔫 ↦ α 𝔫 * X 𝔫 𝔞) u‖ / u) ^ 2) +
        2 * (∑ 𝔞 ∈ F, W0 (𝔞.absNorm / T ^ 2) *
              (∫ u : ℝ in Ioi T⁻¹, ‖idealTheta k a (fun 𝔫 ↦ (α 𝔫 * idealMoebius k 𝔫) * X 𝔫 𝔞) u‖ / u) ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ 4 * (C_sq / δ ^ 2) * T ^ (2 + 5 * δ / 2) := by linarith

/-- **Sieved `W_0`-fold Pólya–Vinogradov bound**: if `χ` is completely multiplicative with
`HasThetaFold k (List.replicate n 0) χ L D`, and `M ≠ ⊥` is an integral ideal, then sieving
`idealThetaSeries k (List.replicate n 0) χ v` to ideals coprime to `M` multiplies the smooth
Pólya–Vinogradov bound `C * D ^ ((1 + ε) / 2)` by at most `2 ^ ω(M)`. -/
theorem norm_sieved_idealThetaSeries_zero_le {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ {χ : Ideal (𝓞 k) → ℂ} {L : ℂ → ℂ} {D : ℝ},
      HasThetaFold k (List.replicate n 0) χ L D →
      ∀ (M : Ideal (𝓞 k)), M ≠ ⊥ →
      ∀ v : ℝ, 0 < v →
        ‖∑' 𝔞 : Ideal (𝓞 k), (if 𝔞 ⊔ M = ⊤ then χ 𝔞 else 0) *
            (heckeWeight (List.replicate n 0) (𝔞.absNorm * v) : ℂ)‖ ≤
          C * (2 : ℝ) ^ (UniqueFactorizationMonoid.normalizedFactors M).toFinset.card *
            D ^ ((1 + ε) / 2) := by
  have ha0 : List.replicate n (0 : Fin 2) ≠ [] := by simp [hn.ne']
  obtain ⟨C, hC_pos, hC⟩ := norm_idealThetaSeries_zero_le_of_fold k hn hε
  obtain ⟨_, _, hC2⟩ := exists_norm_idealThetaSeries_le_rpow k ha0 (B := 2) (by norm_num)
  refine ⟨C, hC_pos, fun {χ L D} h M hM v hv ↦ ?_⟩
  let W0 := heckeWeight (List.replicate n 0)
  set S : Finset (Ideal (𝓞 k)) := (UniqueFactorizationMonoid.normalizedFactors M).toFinset
  have hS_pr : ∀ P ∈ S, Prime P := fun P hP ↦
    UniqueFactorizationMonoid.prime_of_normalized_factor P (Multiset.mem_toFinset.1 hP)
  -- Sieve one prime at a time by induction on `T : Finset (Ideal (𝓞 k))`.
  have h_sieve_finset : ∀ T : Finset (Ideal (𝓞 k)), (∀ P ∈ T, Prime P) →
      ∀ w : ℝ, 0 < w →
        ‖∑' 𝔞 : Ideal (𝓞 k), (if ∀ P ∈ T, ¬P ∣ 𝔞 then χ 𝔞 else 0) * (W0 (𝔞.absNorm * w) : ℂ)‖ ≤
          C * (2 : ℝ) ^ T.card * D ^ ((1 + ε) / 2) := by
    intro T
    induction T using Finset.induction with
    | empty =>
      intro _ w hw
      simpa [idealThetaSeries, W0] using hC h w hw
    | insert P U hPU ih =>
      intro hT w hw
      have hP : Prime P := hT P (Finset.mem_insert_self P U)
      have hU : ∀ Q ∈ U, Prime Q := fun Q hQ ↦ hT Q (Finset.mem_insert_of_mem hQ)
      have hP_pos : (0 : ℝ) < P.absNorm :=
        Nat.cast_pos.2 (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 hP.ne_zero))
      let gU (𝔞 : Ideal (𝓞 k)) : ℂ :=
        (if ∀ Q ∈ U, ¬Q ∣ 𝔞 then χ 𝔞 else 0) * (W0 (𝔞.absNorm * w) : ℂ)
      let gPU (𝔞 : Ideal (𝓞 k)) : ℂ :=
        (if P ∣ 𝔞 ∧ ∀ Q ∈ U, ¬Q ∣ 𝔞 then χ 𝔞 else 0) * (W0 (𝔞.absNorm * w) : ℂ)
      have hgU_summ : Summable gU := by
        refine (hC2 h.c_bot h.c_norm w hw).1.norm.of_norm_bounded fun 𝔞 ↦ ?_
        dsimp only [gU, W0]
        split_ifs
        · exact le_rfl
        · simp only [zero_mul, norm_zero]; positivity
      have hgPU_summ : Summable gPU := by
        refine (hC2 h.c_bot h.c_norm w hw).1.norm.of_norm_bounded fun 𝔞 ↦ ?_
        dsimp only [gPU, W0]
        split_ifs
        · exact le_rfl
        · simp only [zero_mul, norm_zero]; positivity
      have h_split (𝔞 : Ideal (𝓞 k)) :
          (if ∀ Q ∈ insert P U, ¬Q ∣ 𝔞 then χ 𝔞 else 0) * (W0 (𝔞.absNorm * w) : ℂ) =
            gU 𝔞 - gPU 𝔞 := by
        simp only [gU, gPU, Finset.mem_insert, forall_eq_or_imp]
        by_cases h1 : P ∣ 𝔞 <;> by_cases h2 : ∀ Q ∈ U, ¬Q ∣ 𝔞 <;> simp [h1, h2]
      -- Reindex `∑' 𝔞, gPU 𝔞` by `𝔞 = P * 𝔟`!
      have h_reindex :
          (∑' 𝔞 : Ideal (𝓞 k), gPU 𝔞) =
            χ P * ∑' 𝔟 : Ideal (𝓞 k), (if ∀ Q ∈ U, ¬Q ∣ 𝔟 then χ 𝔟 else 0) *
              (W0 (𝔟.absNorm * (P.absNorm * w)) : ℂ) := by
        have h_inj : Function.Injective (fun 𝔟 : Ideal (𝓞 k) ↦ P * 𝔟) :=
          mul_right_injective₀ hP.ne_zero
        have h_supp : Function.support gPU ⊆ Set.range (fun 𝔟 : Ideal (𝓞 k) ↦ P * 𝔟) := by
          intro 𝔞 h𝔞
          simp only [Function.mem_support, ne_eq, gPU] at h𝔞
          by_contra hnot
          have hnd : ¬P ∣ 𝔞 := fun ⟨𝔟, h𝔟⟩ ↦ hnot ⟨𝔟, h𝔟.symm⟩
          exact h𝔞 (by simp [hnd])
        rw [← h_inj.tsum_eq h_supp, ← tsum_mul_left]
        refine tsum_congr fun 𝔟 ↦ ?_
        have h_iff : (∀ Q ∈ U, ¬Q ∣ P * 𝔟) ↔ ∀ Q ∈ U, ¬Q ∣ 𝔟 := by
          refine forall₂_congr fun Q hQU ↦ not_congr ?_
          have hQ : Prime Q := hU Q hQU
          have hQP : ¬Q ∣ P := fun hdiv ↦
            hPU ((associated_iff_eq.1 (hQ.associated_of_dvd hP hdiv)) ▸ hQU)
          exact ⟨fun hdiv ↦ (hQ.dvd_or_dvd hdiv).resolve_left hQP, fun hdiv ↦ dvd_mul_of_dvd_right hdiv P⟩
        simp only [gPU, dvd_mul_right, true_and, h_iff, h.c_mul, map_mul, Nat.cast_mul]
        have harg : (P.absNorm : ℝ) * (𝔟.absNorm : ℝ) * w = (𝔟.absNorm : ℝ) * (P.absNorm * w) := by ring
        rw [harg]
        by_cases hU𝔟 : ∀ Q ∈ U, ¬Q ∣ 𝔟 <;> simp [hU𝔟, mul_assoc]
      rw [tsum_congr h_split, hgU_summ.tsum_sub hgPU_summ, h_reindex, Finset.card_insert_of_notMem hPU,
        pow_succ]
      calc ‖(∑' 𝔞, gU 𝔞) - χ P * ∑' 𝔟, (if ∀ Q ∈ U, ¬Q ∣ 𝔟 then χ 𝔟 else 0) *
              (W0 (𝔟.absNorm * (P.absNorm * w)) : ℂ)‖
        _ ≤ ‖∑' 𝔞, gU 𝔞‖ + ‖χ P‖ * ‖∑' 𝔟, (if ∀ Q ∈ U, ¬Q ∣ 𝔟 then χ 𝔟 else 0) *
              (W0 (𝔟.absNorm * (P.absNorm * w)) : ℂ)‖ := by
              grw [norm_sub_le, norm_mul]
        _ ≤ C * (2 : ℝ) ^ U.card * D ^ ((1 + ε) / 2) +
              1 * (C * (2 : ℝ) ^ U.card * D ^ ((1 + ε) / 2)) :=
              add_le_add (ih hU w hw) (mul_le_mul (h.c_norm P) (ih hU (P.absNorm * w) (mul_pos hP_pos hw))
                (norm_nonneg _) zero_le_one)
        _ = C * ((2 : ℝ) ^ U.card * 2) * D ^ ((1 + ε) / 2) := by ring
  have h_cop_iff (𝔞 : Ideal (𝓞 k)) : 𝔞 ⊔ M = ⊤ ↔ ∀ P ∈ S, ¬P ∣ 𝔞 := by
    constructor
    · intro hsup P hPS hP𝔞
      have hPM : P ∣ M :=
        UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors (Multiset.mem_toFinset.1 hPS)
      have hle : 𝔞 ⊔ M ≤ P := sup_le (Ideal.le_of_dvd hP𝔞) (Ideal.le_of_dvd hPM)
      rw [hsup] at hle
      exact (Ideal.isPrime_of_prime (hS_pr P hPS)).ne_top (top_unique hle)
    · intro hnot
      by_contra hne
      obtain ⟨P, hPmax, hle⟩ := Ideal.exists_le_maximal (𝔞 ⊔ M) hne
      have hPne : P ≠ ⊥ := fun h0 ↦ hM (le_bot_iff.1 (h0 ▸ le_sup_right.trans hle))
      have hP_pr : Prime P := Ideal.prime_of_isPrime hPne hPmax.isPrime
      have hPM : P ∣ M := Ideal.dvd_iff_le.2 (le_sup_right.trans hle)
      have hPS : P ∈ S := Multiset.mem_toFinset.2
        ((UniqueFactorizationMonoid.mem_normalizedFactors_iff hM).2 ⟨hP_pr, hPM⟩)
      exact hnot P hPS (Ideal.dvd_iff_le.2 (le_sup_left.trans hle))
  simpa only [h_cop_iff] using h_sieve_finset S hS_pr v hv

/-- Elementary divisor-count bound over `k`: for every `ε > 0`, there is `C > 0` depending only on
`(k, ε)` such that `2 ^ ω(M) ≤ C * (Nm M) ^ ε` for every nonzero ideal `M` of `𝓞 k`. -/
lemma exists_two_pow_card_factors_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ M : Ideal (𝓞 k), M ≠ ⊥ →
      (2 : ℝ) ^ (UniqueFactorizationMonoid.normalizedFactors M).toFinset.card ≤
        C * (M.absNorm : ℝ) ^ ε := by
  -- Only finitely many primes `P` of `𝓞 k` have `(P.absNorm : ℝ) ^ ε < 2` (i.e. `P.absNorm ≤ ⌈2^(1/ε)⌉`).
  let B : ℕ := Nat.ceil ((2 : ℝ) ^ (1 / ε))
  have h_fin_small : {P : Ideal (𝓞 k) | Prime P ∧ P.absNorm ≤ B}.Finite := by
    have h_sub : {P : Ideal (𝓞 k) | Prime P ∧ P.absNorm ≤ B} ⊆
        ⋃ n ∈ (Finset.Icc 1 B : Set ℕ), {I : Ideal (𝓞 k) | I.absNorm = n} := by
      intro P ⟨hP, hPB⟩
      have hP_pos : 1 ≤ P.absNorm :=
        Nat.one_le_iff_ne_zero.2 (Ideal.absNorm_eq_zero_iff.not.2 hP.ne_zero)
      exact Set.mem_biUnion (Finset.mem_Icc.2 ⟨hP_pos, hPB⟩) rfl
    refine Set.Finite.subset ((Finset.finite_toSet (Finset.Icc 1 B)).biUnion fun n hn ↦ ?_) h_sub
    have hn_pos : 0 < n := (Finset.mem_Icc.1 hn).1
    have h_summ := New.summable_absNorm_rpow (K := k) (s := 2) (by norm_num)
    have h_fin_eq : {I : Ideal (𝓞 k) | I.absNorm = n}.Finite := by
      have h_lt : (0 : ℝ) < (n : ℝ) ^ (-2 : ℝ) := by positivity
      have h_sub2 : {I : Ideal (𝓞 k) | I.absNorm = n} ⊆
          {I : Ideal (𝓞 k) | (n : ℝ) ^ (-2 : ℝ) / 2 ≤ ‖(I.absNorm : ℝ) ^ (-2 : ℝ)‖} := by
        intro I hI
        simp only [Set.mem_ofPred_eq] at hI ⊢
        rw [hI, Real.norm_of_nonneg (by positivity)]
        linarith
      exact Set.Finite.subset (h_summ.tendsto_cofinite_zero.eventually
        (Metric.ball_mem_nhds (0 : ℝ) (half_pos h_lt)) |> fun h ↦ by
          simpa [Filter.eventually_cofinite, Metric.mem_ball, dist_zero_right] using h) h_sub2
    exact h_fin_eq
  let C : ℝ := (2 : ℝ) ^ h_fin_small.toFinset.card
  refine ⟨C, by positivity, fun M hM ↦ ?_⟩
  set S : Finset (Ideal (𝓞 k)) := (UniqueFactorizationMonoid.normalizedFactors M).toFinset
  have hS_prod_dvd : (∏ P ∈ S, P) ∣ M := by
    have hle : S.val ≤ UniqueFactorizationMonoid.normalizedFactors M := by
      rw [Multiset.le_iff_count]
      intro P
      by_cases hPS : P ∈ S
      · rw [Multiset.count_eq_one_of_mem S.nodup hPS]
        exact Nat.one_le_iff_ne_zero.2 (Multiset.count_ne_zero.2 (Multiset.mem_toFinset.1 hPS))
      · simp [Multiset.count_eq_zero.2 hPS]
    have hprod := associated_iff_eq.1 (UniqueFactorizationMonoid.prod_normalizedFactors hM)
    rw [← hprod, Finset.prod_eq_multiset_prod]
    simpa only [Multiset.map_id'] using Multiset.prod_dvd_prod_of_le hle
  have h_norm_ge : (∏ P ∈ S, (P.absNorm : ℝ)) ≤ (M.absNorm : ℝ) := by
    have hM_pos : 0 < M.absNorm := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 hM)
    have h_dvd : (∏ P ∈ S, P).absNorm ∣ M.absNorm :=
      Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd hS_prod_dvd)
    have h_le : (∏ P ∈ S, P).absNorm ≤ M.absNorm := Nat.le_of_dvd hM_pos h_dvd
    have h_eq : ((∏ P ∈ S, P).absNorm : ℝ) = ∏ P ∈ S, (P.absNorm : ℝ) := by
      rw [map_prod, Nat.cast_prod]
    exact h_eq ▸ Nat.cast_le.2 h_le
  have h_prod_rpow : ∏ P ∈ S, (P.absNorm : ℝ) ^ ε ≤ (M.absNorm : ℝ) ^ ε := by
    have h_rpow_prod : ∀ T : Finset (Ideal (𝓞 k)),
        (∏ P ∈ T, (P.absNorm : ℝ)) ^ ε = ∏ P ∈ T, (P.absNorm : ℝ) ^ ε := by
      intro T
      induction T using Finset.induction with
      | empty => simp
      | insert P U hPU ih =>
        rw [Finset.prod_insert hPU, Finset.prod_insert hPU,
          mul_rpow (Nat.cast_nonneg _) (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _), ih]
    rw [← h_rpow_prod S]
    exact rpow_le_rpow (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _) h_norm_ge hε.le
  -- Split `S` into `S_small = S ∩ h_fin_small.toFinset` and `S_big = S \ h_fin_small.toFinset`.
  let S_small := S.filter fun P ↦ P.absNorm ≤ B
  let S_big := S.filter fun P ↦ ¬P.absNorm ≤ B
  have h_union_eq : S_small ∪ S_big = S := by
    ext P; simp only [S_small, S_big, Finset.mem_union, Finset.mem_filter]; tauto
  have h_disj : Disjoint S_small S_big :=
    Finset.disjoint_left.2 fun _ h1 h2 ↦ (Finset.mem_filter.1 h2).2 (Finset.mem_filter.1 h1).2
  have h_card_split : S.card = S_small.card + S_big.card := by
    rw [← h_union_eq, Finset.card_union_of_disjoint h_disj]
  have h_small_le : S_small.card ≤ h_fin_small.toFinset.card := by
    refine Finset.card_le_card fun P hP ↦ ?_
    rw [Set.Finite.mem_toFinset]
    exact ⟨UniqueFactorizationMonoid.prime_of_normalized_factor P
        (Multiset.mem_toFinset.1 (Finset.mem_filter.1 hP).1),
      (Finset.mem_filter.1 hP).2⟩
  have h_big_le : (2 : ℝ) ^ S_big.card ≤ ∏ P ∈ S, (P.absNorm : ℝ) ^ ε := by
    have h_each_big (P : Ideal (𝓞 k)) (hP : P ∈ S_big) : (2 : ℝ) ≤ (P.absNorm : ℝ) ^ ε := by
      have hgt : B < P.absNorm := Nat.lt_of_not_le (Finset.mem_filter.1 hP).2
      have hge : (2 : ℝ) ^ (1 / ε) ≤ (P.absNorm : ℝ) :=
        (Nat.le_ceil ((2 : ℝ) ^ (1 / ε))).trans (Nat.cast_le.2 hgt.le)
      calc (2 : ℝ) = ((2 : ℝ) ^ (1 / ε)) ^ ε := by
            rw [← rpow_mul zero_le_two, one_div_mul_cancel hε.ne', rpow_one]
        _ ≤ (P.absNorm : ℝ) ^ ε := rpow_le_rpow (by positivity) hge hε.le
    have h_each_ge_one (P : Ideal (𝓞 k)) (hP : P ∈ S_small) : (1 : ℝ) ≤ (P.absNorm : ℝ) ^ ε := by
      have hP_pr : Prime P :=
        UniqueFactorizationMonoid.prime_of_normalized_factor P
          (Multiset.mem_toFinset.1 (Finset.mem_filter.1 hP).1)
      have hP_pos : (1 : ℝ) ≤ P.absNorm := by
        exact_mod_cast Nat.one_le_iff_ne_zero.2 (Ideal.absNorm_eq_zero_iff.not.2 hP_pr.ne_zero)
      exact one_le_rpow hP_pos hε.le
    have h_prod_small : (1 : ℝ) ≤ ∏ P ∈ S_small, (P.absNorm : ℝ) ^ ε := by
      calc (1 : ℝ) = ∏ _P ∈ S_small, (1 : ℝ) := by simp
        _ ≤ ∏ P ∈ S_small, (P.absNorm : ℝ) ^ ε :=
              Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one) h_each_ge_one
    have h_prod_big : (2 : ℝ) ^ S_big.card ≤ ∏ P ∈ S_big, (P.absNorm : ℝ) ^ ε := by
      calc (2 : ℝ) ^ S_big.card = ∏ _P ∈ S_big, (2 : ℝ) := by simp
        _ ≤ ∏ P ∈ S_big, (P.absNorm : ℝ) ^ ε :=
              Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_two) h_each_big
    rw [← h_union_eq, Finset.prod_union h_disj]
    exact h_prod_big.trans (le_mul_of_one_le_left (Finset.prod_nonneg fun _ _ ↦ by positivity) h_prod_small)
  calc (2 : ℝ) ^ S.card
    _ = (2 : ℝ) ^ S_small.card * (2 : ℝ) ^ S_big.card := by rw [h_card_split, pow_add]
    _ ≤ C * (∏ P ∈ S, (P.absNorm : ℝ) ^ ε) :=
          mul_le_mul (pow_le_pow_right₀ one_le_two h_small_le) h_big_le (by positivity) (by positivity)
    _ ≤ C * (M.absNorm : ℝ) ^ ε := mul_le_mul_of_nonneg_left h_prod_rpow (by positivity)

end PropositionM

end New

/-! ### Section 5: Theorem E (`ERH.zero_density_intrinsicQuadTwist`) and `ERH.Target1_choice_of_d k` -/

namespace ERH

section TheoremE

variable (k : Type) [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-- **Minimal named arithmetic inputs for Theorem E (`erh-9`, `target1-count-without-large-sieve-erh-9.md`)
over a totally real number field `k`** (valid for ALL totally real `k`, abelian OR non-abelian!):

Bundles ONLY the two classical arithmetic inputs not yet in `grh/src/` for totally real `k`:
1. **Quadratic Hecke reciprocity (`Lemma R` / Theorem 3 of `quadratic-hecke-family-existence-erh-9.md`):**
   a finite set `S` of prime ideals and bounded reciprocity kernel `X : Ideal (𝓞 k) → Ideal (𝓞 k) → ℂ`
   factoring every intrinsic twist `ξ ∘ Nm · η_δ` (into finitely many pieces `i : ι`) and matching
   primitive quadratic characters `χ*` away from `S · 𝔫 · 𝔪` on non-square pairs `(𝔫, 𝔪)`;
2. **Hecke functional equation / theta fold `(F1)` (`New.HasThetaFold`)** for primitive non-principal
   narrow ray-class characters of totally real `k` (extending
   `DedekindZetaZeroFree.Hecke.heckeFunctionalEquation` from totally complex `F` to totally real `k`).

Neither Goldmakher–Louvel's quadratic large sieve nor Phragmén–Lindelöf convexity `(F2)` nor ideal
counting `(F3)` is needed: everything analytic (Archimedean weights `W_a`/`γ_a`, Lemma T,
Proposition Z, smooth `W_0`-fold Pólya–Vinogradov, ideal square-pair majorant, Proposition M,
Corollary M', Theorem E, and narrow ray-class prime density) is proved unconditionally above. -/
def IntrinsicQuadraticTwistData : Prop :=
  ∀ (q : ℕ) [NeZero q], 8 * New.discrRad k * New.abelianConductor k ∣ q →
  ∀ {δ₀ : 𝓞 k},
    (∀ ψ : k →+* ℂ, 0 < (ψ (δ₀ : k)).re) →
    (8 : 𝓞 k) ∣ δ₀ + 1 →
    IsCoprime δ₀ (q : 𝓞 k) →
    ∃ (S : Finset (Ideal (𝓞 k)))
      (X : Ideal (𝓞 k) → Ideal (𝓞 k) → ℂ)
      (ι : Type) (_ : Fintype ι)
      (a : ι → List (Fin 2))
      (α : ι → Ideal (𝓞 k) → ℂ)
      (C₀ C₁ : ℝ),
      (∀ P ∈ S, Prime P) ∧
      (∀ 𝔫, X 𝔫 ⊥ = 0) ∧
      (∀ 𝔫 𝔞, ‖X 𝔫 𝔞‖ ≤ 1) ∧
      (∀ i, a i ≠ []) ∧
      (∀ i, α i ⊥ = 0) ∧
      (∀ i 𝔫, ‖α i 𝔫‖ ≤ 1) ∧
      1 ≤ C₀ ∧ 1 ≤ C₁ ∧
      -- (1) Non-square pairs `(𝔫, 𝔪)`: `X 𝔫 𝔞 * star (X 𝔪 𝔞)` equals a primitive character `χ*`
      -- of trivial infinite type (`List.replicate [k:ℚ] 0`) and conductor `D* ≤ C₁ * Nm(𝔫) * Nm(𝔪)`
      -- sieved to ideals coprime to `M = (∏ P ∈ S, P) * 𝔫 * 𝔪`, with `New.HasThetaFold`.
      (∀ 𝔫 𝔪 : Ideal (𝓞 k), 𝔫 ≠ ⊥ → 𝔪 ≠ ⊥ → ¬New.IsSquareOff k S (𝔫 * 𝔪) →
        ∃ (χ : Ideal (𝓞 k) → ℂ) (L : ℂ → ℂ) (D : ℝ),
          New.HasThetaFold k (List.replicate (Module.finrank ℚ k) 0) χ L D ∧
          D ≤ C₁ * (𝔫.absNorm : ℝ) * (𝔪.absNorm : ℝ) ∧
          ∀ 𝔞 : Ideal (𝓞 k),
            X 𝔫 𝔞 * star (X 𝔪 𝔞) = if 𝔞 ⊔ ((∏ P ∈ S, P) * (𝔫 * 𝔪)) = ⊤ then χ 𝔞 else 0) ∧
      -- (2) Piece decomposition & theta fold for every admissible degree-one prime generator `δ`:
      (∀ (δ : 𝓞 k)
        (hδ_pos : ∀ ψ : k →+* ℂ, 0 < (ψ (δ : k)).re)
        (hδ_4 : (4 : 𝓞 k) ∣ 1 + δ),
        (Ideal.span {δ}).absNorm.Prime →
        (q : 𝓞 k) ∣ δ - δ₀ →
        Ideal.span {δ} ∉ S →
        ∀ ξ : DirichletCharacter ℂ q,
          ∃ (i : ι) (c : Ideal (𝓞 k) → ℂ) (L : ℂ → ℂ) (D : ℝ),
            New.HasThetaFold k (a i) c L D ∧
            D ≤ C₀ * ((Ideal.span {δ}).absNorm : ℝ) ∧
            (∀ 𝔫 : Ideal (𝓞 k), c 𝔫 = α i 𝔫 * X 𝔫 (Ideal.span {δ})) ∧
            (∀ s : ℂ, 1 / 2 < s.re →
              New.entireRayHeckeL k
                (DedekindZetaZeroFree.LargeSieve.RayOperations.mul
                  (New.normRayClassChar k ξ) (New.quadRayClassChar k hδ_pos hδ_4)) s = 0 →
                L s = 0))

/-- **Theorem E (Intrinsic quadratic-twist zero-density count over every totally real `k`)**:
under `ERH.IntrinsicQuadraticTwistData k`, for every `q` divisible by
`8 * discrRad k * abelianConductor k`, every totally positive `δ₀` with `8 ∣ δ₀ + 1` and
`IsCoprime δ₀ q`, every `σ > 1 / 2`, every `θ < (σ - 1 / 2) / 2`, and every `H ≥ 0`, the number of
bad degree-one primes `v : New.FinPlace k` with `v.q ≤ X` (`ERH.IsBadIntrinsicPrime k q δ₀ σ H v`)
is `O(X ^ (1 - θ))`. -/
theorem zero_density_intrinsicQuadTwist
    (hData : ERH.IntrinsicQuadraticTwistData k)
    {q : ℕ} [NeZero q] (hq : 8 * New.discrRad k * New.abelianConductor k ∣ q)
    {δ₀ : 𝓞 k} (hδ₀_pos : ∀ ψ : k →+* ℂ, 0 < (ψ (δ₀ : k)).re)
    (hδ₀_8 : (8 : 𝓞 k) ∣ δ₀ + 1) (hδ₀_cop : IsCoprime δ₀ (q : 𝓞 k))
    {σ θ : ℝ} (hσ : 1 / 2 < σ) (hθ : θ < (σ - 1 / 2) / 2) (H : ℝ) :
    (fun X : ℕ ↦ (({v : New.FinPlace k | v.q ≤ X ∧
      ERH.IsBadIntrinsicPrime k q δ₀ σ H v}.ncard) : ℝ)) =O[atTop]
      fun X : ℕ ↦ (X : ℝ) ^ (1 - θ) := by
  obtain ⟨S, X_ker, ι, hι_fin, a, α_w, C₀, C₁, hS_pr, hX_bot, hX_norm, ha_ne, hα_bot, hα_norm,
    hC₀_ge, hC₁_ge, h_nonSq, h_pieces⟩ := hData q hq hδ₀_pos hδ₀_8 hδ₀_cop
  let _ : Fintype ι := hι_fin
  let n : ℕ := Module.finrank ℚ k
  have hn_pos : 0 < n := Module.finrank_pos
  have h4_q : (4 : 𝓞 k) ∣ (q : 𝓞 k) := by
    have h4_nat : 4 ∣ q :=
      (((by decide : 4 ∣ 8).trans (dvd_mul_right 8 (New.discrRad k))).trans
        (dvd_mul_right (8 * New.discrRad k) (New.abelianConductor k))).trans hq
    obtain ⟨r, hr⟩ := h4_nat
    exact ⟨(r : 𝓞 k), by exact_mod_cast hr⟩
  have h4_δ₀ : (4 : 𝓞 k) ∣ δ₀ + 1 := dvd_trans ⟨(2 : 𝓞 k), by norm_num⟩ hδ₀_8
  have h_re_le_one {δ_el : 𝓞 k} (hδ_pos : ∀ ψ : k →+* ℂ, 0 < (ψ (δ_el : k)).re)
      (hδ_4 : (4 : 𝓞 k) ∣ 1 + δ_el) {ξ : DirichletCharacter ℂ q} {s : ℂ}
      (hs_zero : New.entireRayHeckeL k
        (DedekindZetaZeroFree.LargeSieve.RayOperations.mul
          (New.normRayClassChar k ξ) (New.quadRayClassChar k hδ_pos hδ_4)) s = 0) :
      s.re ≤ 1 := by
    have hm_ne : Ideal.span {(q : 𝓞 k)} * Ideal.span {δ_el} ≠ ⊥ := by
      have hδ_ne : δ_el ≠ 0 := by
        intro h0
        have hpos := hδ_pos (NumberField.InfinitePlace.embedding (Classical.choice inferInstance))
        simp [h0] at hpos
      exact mul_ne_zero
        (mt Ideal.span_singleton_eq_bot.1 (Nat.cast_ne_zero.2 (NeZero.ne q)))
        (mt Ideal.span_singleton_eq_bot.1 hδ_ne)
    have h_not_gt : ¬(31 / 32 < s.re) := fun hgt ↦
      New.entireRayHeckeL_ne_zero_of_re_gt k hm_ne
        (DedekindZetaZeroFree.LargeSieve.RayOperations.mul
          (New.normRayClassChar k ξ) (New.quadRayClassChar k hδ_pos hδ_4)) hgt hs_zero
    linarith
  by_cases hσ_gt1 : 1 < σ
  · refine Asymptotics.IsBigO.of_bound 0 ?_
    filter_upwards [eventually_ge_atTop 1] with X _
    have h_emp : {v : New.FinPlace k | v.q ≤ X ∧ ERH.IsBadIntrinsicPrime k q δ₀ σ H v} = ∅ := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      rintro _ ⟨_, δ_el, hδ_el_pos, hδ_el_4, _, _, _, s, hs_re, _, hs_zero⟩
      have hs_le1 : s.re ≤ 1 := h_re_le_one hδ_el_pos hδ_el_4 hs_zero
      linarith
    simp [h_emp]
  have hσ_le1 : σ ≤ 1 := not_lt.1 hσ_gt1
  set θ' : ℝ := max θ ((σ - 1 / 2) / 4)
  have hθ'_pos : 0 < θ' := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hθ'_lt : θ' < (σ - 1 / 2) / 2 := max_lt hθ (by linarith)
  have hθ_le : θ ≤ θ' := le_max_left _ _
  have hθ'_le1 : θ' ≤ 1 := by linarith
  set gap : ℝ := (σ - 1 / 2) - 2 * θ'
  have hgap_pos : 0 < gap := by dsimp only [gap]; linarith
  set δ : ℝ := gap / 5
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  set α_thr : ℝ := θ' + gap / 4
  have hα_thr_pos : 0 < α_thr := by dsimp only [α_thr]; linarith
  have hσ_gt_thr : 1 / 2 + 2 * α_thr < σ := by dsimp only [α_thr, gap]; linarith
  -- Step 1: Derive the smooth non-square character-sum bound (`hX_pv`) from
  -- `New.norm_sieved_idealThetaSeries_zero_le` + `New.exists_two_pow_card_factors_le_rpow`.
  obtain ⟨C_sieve, hC_sieve_pos, hC_sieve⟩ :=
    New.norm_sieved_idealThetaSeries_zero_le k hn_pos (ε := δ / 2) (by positivity)
  obtain ⟨C_div, hC_div_pos, hC_div⟩ :=
    New.exists_two_pow_card_factors_le_rpow k (ε := δ / 4) (by positivity)
  let prodS : Ideal (𝓞 k) := ∏ P ∈ S, P
  have hprodS_ne : prodS ≠ ⊥ :=
    Finset.prod_ne_zero_iff.2 fun P hP ↦ (hS_pr P hP).ne_zero
  let C_pv : ℝ := C_sieve * C_div * (prodS.absNorm : ℝ) ^ (δ / 4) * C₁ ^ ((1 + δ / 2) / 2)
  have hC_pv_nonneg : 0 ≤ C_pv := by positivity
  have hX_pv (A : ℝ) (hA : 1 ≤ A) (𝔫 𝔪 : Ideal (𝓞 k)) (h𝔫 : 𝔫 ≠ ⊥) (h𝔪 : 𝔪 ≠ ⊥)
      (hnsq : ¬New.IsSquareOff k S (𝔫 * 𝔪)) :
      ‖∑' 𝔞 : Ideal (𝓞 k), (New.heckeWeight (List.replicate n 0) (𝔞.absNorm / A) : ℂ) *
          (X_ker 𝔫 𝔞 * star (X_ker 𝔪 𝔞))‖ ≤
        C_pv * ((𝔫.absNorm : ℝ) * 𝔪.absNorm) ^ (1 / 2 + δ / 2) := by
    obtain ⟨χ, L, D, hFold, hD_le, hX_eq⟩ := h_nonSq 𝔫 𝔪 h𝔫 h𝔪 hnsq
    have hM_ne : prodS * (𝔫 * 𝔪) ≠ ⊥ := mul_ne_zero hprodS_ne (mul_ne_zero h𝔫 h𝔪)
    have hA_pos : 0 < A := zero_lt_one.trans_le hA
    have h_rew :
        (∑' 𝔞 : Ideal (𝓞 k), (New.heckeWeight (List.replicate n 0) (𝔞.absNorm / A) : ℂ) *
            (X_ker 𝔫 𝔞 * star (X_ker 𝔪 𝔞))) =
          ∑' 𝔞 : Ideal (𝓞 k), (if 𝔞 ⊔ (prodS * (𝔫 * 𝔪)) = ⊤ then χ 𝔞 else 0) *
            (New.heckeWeight (List.replicate n 0) (𝔞.absNorm * A⁻¹) : ℂ) := by
      refine tsum_congr fun 𝔞 ↦ ?_
      rw [hX_eq 𝔞, div_eq_mul_inv, mul_comm]
    rw [h_rew]
    have h1 := hC_sieve hFold (prodS * (𝔫 * 𝔪)) hM_ne A⁻¹ (inv_pos.2 hA_pos)
    have h2 := hC_div (prodS * (𝔫 * 𝔪)) hM_ne
    have hD_pow : D ^ ((1 + δ / 2) / 2) ≤ (C₁ * (𝔫.absNorm : ℝ) * 𝔪.absNorm) ^ ((1 + δ / 2) / 2) :=
      rpow_le_rpow (zero_le_one.trans hFold.D_ge_one) hD_le (by positivity)
    have hNn_nn : (0 : ℝ) ≤ 𝔫.absNorm := Nat.cast_nonneg _
    have hNm_nn : (0 : ℝ) ≤ 𝔪.absNorm := Nat.cast_nonneg _
    have hNs_nn : (0 : ℝ) ≤ prodS.absNorm := Nat.cast_nonneg _
    calc ‖∑' 𝔞 : Ideal (𝓞 k), (if 𝔞 ⊔ (prodS * (𝔫 * 𝔪)) = ⊤ then χ 𝔞 else 0) *
            (New.heckeWeight (List.replicate n 0) (𝔞.absNorm * A⁻¹) : ℂ)‖
      _ ≤ C_sieve * (2 : ℝ) ^ (UniqueFactorizationMonoid.normalizedFactors (prodS * (𝔫 * 𝔪))).toFinset.card *
            D ^ ((1 + δ / 2) / 2) := h1
      _ ≤ C_sieve * (C_div * ((prodS * (𝔫 * 𝔪)).absNorm : ℝ) ^ (δ / 4)) *
            (C₁ * (𝔫.absNorm : ℝ) * 𝔪.absNorm) ^ ((1 + δ / 2) / 2) := by
            gcongr
            exact rpow_nonneg (zero_le_one.trans hFold.D_ge_one) _
      _ = C_pv * ((𝔫.absNorm : ℝ) * 𝔪.absNorm) ^ (1 / 2 + δ / 2) := by
            have hM_norm : ((prodS * (𝔫 * 𝔪)).absNorm : ℝ) =
                (prodS.absNorm : ℝ) * ((𝔫.absNorm : ℝ) * 𝔪.absNorm) := by
              simp only [map_mul, Nat.cast_mul]
            rw [hM_norm, mul_rpow hNs_nn (mul_nonneg hNn_nn hNm_nn),
              mul_assoc C₁, mul_rpow (zero_le_one.trans hC₁_ge) (mul_nonneg hNn_nn hNm_nn)]
            have h_exp :
                ((𝔫.absNorm : ℝ) * 𝔪.absNorm) ^ (δ / 4) *
                  ((𝔫.absNorm : ℝ) * 𝔪.absNorm) ^ ((1 + δ / 2) / 2) =
                ((𝔫.absNorm : ℝ) * 𝔪.absNorm) ^ (1 / 2 + δ / 2) := by
              have hpos : (0 : ℝ) < (𝔫.absNorm : ℝ) * 𝔪.absNorm :=
                mul_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 h𝔫)))
                  (Nat.cast_pos.2 (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 h𝔪)))
              rw [← rpow_add hpos]; ring_nf
            calc C_sieve * (C_div * ((prodS.absNorm : ℝ) ^ (δ / 4) * ((𝔫.absNorm : ℝ) * 𝔪.absNorm) ^ (δ / 4))) *
                  (C₁ ^ ((1 + δ / 2) / 2) * ((𝔫.absNorm : ℝ) * 𝔪.absNorm) ^ ((1 + δ / 2) / 2))
              _ = (C_sieve * C_div * (prodS.absNorm : ℝ) ^ (δ / 4) * C₁ ^ ((1 + δ / 2) / 2)) *
                    (((𝔫.absNorm : ℝ) * 𝔪.absNorm) ^ (δ / 4) *
                      ((𝔫.absNorm : ℝ) * 𝔪.absNorm) ^ ((1 + δ / 2) / 2)) := by ring
              _ = C_pv * ((𝔫.absNorm : ℝ) * 𝔪.absNorm) ^ (1 / 2 + δ / 2) := by rw [h_exp]
  -- Step 2: For each piece `i : ι`, get Proposition Z threshold and Corollary M' constant.
  have h_piece_M (i : ι) :=
    New.sum_heckeWeight_zero_sq_idealThetaTailIntegral_le k (ha_ne i) hn_pos S hS_pr hδ hC_pv_nonneg
      hX_bot hX_norm hX_pv
  choose C_M hC_M_pos hC_M using h_piece_M
  have h_piece_Z (i : ι) := New.eventually_rpow_lt_idealThetaTailIntegral k (ha_ne i) hα_thr_pos hσ_gt_thr H
  obtain ⟨c₀, hc₀_pos, hc₀⟩ := New.exists_pos_le_heckeWeight_zero hn_pos
  have h_all_Z : ∀ᶠ T : ℝ in atTop, ∀ i : ι,
      ∀ {c : Ideal (𝓞 k) → ℂ} {L : ℂ → ℂ} {D : ℝ} {s : ℂ},
        New.HasThetaFold k (a i) c L D → D ≤ T ^ 2 →
        σ ≤ s.re → s.re ≤ 1 → |s.im| ≤ H → L s = 0 →
        T ^ α_thr < New.idealThetaTailIntegral k (a i) c T :=
    eventually_all.2 h_piece_Z
  have h_tendsto_T : Tendsto (fun X : ℕ ↦ √(C₀ * (X : ℝ))) atTop atTop :=
    tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (zero_lt_one.trans_le hC₀_ge))
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.1 (h_tendsto_T.eventually h_all_Z)
  let G_large : ℝ := (S.card : ℝ) + (∑ i : ι, C_M i / c₀) * C₀ ^ (1 - θ')
  have h_fin_bad (X : ℕ) : {v : New.FinPlace k | v.q ≤ X ∧
      ERH.IsBadIntrinsicPrime k q δ₀ σ H v}.Finite := by
    have h_summ := New.summable_absNorm_rpow (K := k) (s := 2) (by norm_num)
    rcases eq_or_ne X 0 with rfl | hX0
    · refine Set.Finite.subset Set.finite_empty fun v hv ↦ ?_
      exact absurd (hv.1.trans' v.q_pos) (by omega)
    · have hX_pos : (0 : ℝ) < X := Nat.cast_pos.2 (Nat.pos_of_ne_zero hX0)
      have h_sub2 : {v : New.FinPlace k | v.q ≤ X ∧
            ERH.IsBadIntrinsicPrime k q δ₀ σ H v} ⊆
          (fun v : New.FinPlace k ↦ v.asIdeal) ⁻¹'
            {I : Ideal (𝓞 k) | (X : ℝ) ^ (-2 : ℝ) / 2 ≤ ‖(I.absNorm : ℝ) ^ (-2 : ℝ)‖} := by
        intro v hv
        simp only [Set.mem_preimage, Set.mem_ofPred_eq]
        change (X : ℝ) ^ (-2 : ℝ) / 2 ≤ ‖(v.q : ℝ) ^ (-2 : ℝ)‖
        rw [Real.norm_of_nonneg (by positivity)]
        have h_ge : (X : ℝ) ^ (-2 : ℝ) ≤ (v.q : ℝ) ^ (-2 : ℝ) :=
          rpow_le_rpow_of_nonpos (Nat.cast_pos.2 v.q_pos) (Nat.cast_le.2 hv.1) (by norm_num)
        linarith [rpow_pos_of_pos hX_pos (-2 : ℝ)]
      have h_fin_I : {I : Ideal (𝓞 k) | (X : ℝ) ^ (-2 : ℝ) / 2 ≤ ‖(I.absNorm : ℝ) ^ (-2 : ℝ)‖}.Finite := by
        have h_ev := h_summ.tendsto_cofinite_zero.eventually
          (Metric.ball_mem_nhds (0 : ℝ) (half_pos (rpow_pos_of_pos hX_pos (-2 : ℝ))))
        simpa [Filter.eventually_cofinite, Metric.mem_ball, dist_zero_right] using h_ev
      exact (h_fin_I.preimage IsDedekindDomain.HeightOneSpectrum.asIdeal_injective.injOn).subset h_sub2
  refine Asymptotics.IsBigO.of_bound G_large ?_
  filter_upwards [eventually_ge_atTop (max 1 X₀)] with X hX_max
  have hX : 1 ≤ X := (le_max_left 1 X₀).trans hX_max
  have hX_ge : X₀ ≤ X := (le_max_right 1 X₀).trans hX_max
  have hX_pos : (0 : ℝ) < X := Nat.cast_pos.2 hX
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (rpow_nonneg hX_pos.le _)]
  set T : ℝ := √(C₀ * (X : ℝ))
  have hT_sq : T ^ 2 = C₀ * (X : ℝ) := Real.sq_sqrt (by positivity)
  have hT_ge1 : 1 ≤ T := by
    have h1 : (1 : ℝ) ≤ C₀ * (X : ℝ) := by nlinarith [hC₀_ge, (Nat.one_le_cast.2 hX : (1 : ℝ) ≤ X)]
    exact (one_le_sq_iff₀ (Real.sqrt_nonneg _)).1 (hT_sq.symm ▸ h1)
  have hT_pos : 0 < T := zero_lt_one.trans_le hT_ge1
  let BadFin : Finset (New.FinPlace k) := (h_fin_bad X).toFinset
  let BadIdeals : Finset (Ideal (𝓞 k)) := BadFin.image fun v ↦ v.asIdeal
  have h_card_eq : Set.ncard {v : New.FinPlace k | v.q ≤ X ∧
      ERH.IsBadIntrinsicPrime k q δ₀ σ H v} = BadIdeals.card := by
    rw [Set.ncard_eq_toFinset_card _ (h_fin_bad X)]
    exact (Finset.card_image_of_injective BadFin
      IsDedekindDomain.HeightOneSpectrum.asIdeal_injective).symm
  let BadOff : Finset (Ideal (𝓞 k)) := BadIdeals.filter fun 𝔡 ↦ 𝔡 ∉ S
  let BadPiece (i : ι) : Finset (Ideal (𝓞 k)) :=
    BadOff.filter fun 𝔡 ↦ T ^ α_thr < New.idealThetaTailIntegral k (a i) (fun 𝔫 ↦ α_w i 𝔫 * X_ker 𝔫 𝔡) T
  have h_cover : BadIdeals ⊆ S ∪ Finset.univ.biUnion BadPiece := by
    intro 𝔡 h𝔡
    by_cases h𝔡S : 𝔡 ∈ S
    · exact Finset.mem_union_left _ h𝔡S
    · refine Finset.mem_union_right _ ?_
      obtain ⟨v, hv_mem, rfl⟩ := Finset.mem_image.1 h𝔡
      have hv_spec := (Set.Finite.mem_toFinset (h_fin_bad X)).1 hv_mem
      obtain ⟨hv_prime, δ_el, hδ_el_pos, hδ_el_4, hδ_el_span, hδ_el_cong, ξ, s, hs_re, hs_im, hs_zero⟩ :=
        hv_spec.2
      have hs_le1 : s.re ≤ 1 := h_re_le_one hδ_el_pos hδ_el_4 hs_zero
      have hδ_prime : (Ideal.span {δ_el}).absNorm.Prime := hδ_el_span ▸ hv_prime
      obtain ⟨i, c, L, D, hFold, hD_le, hc_eq, hL_zero⟩ :=
        h_pieces δ_el hδ_el_pos hδ_el_4 hδ_prime hδ_el_cong (hδ_el_span.symm ▸ h𝔡S) ξ
      have hD_T2 : D ≤ T ^ 2 := by
        rw [hT_sq]
        exact hD_le.trans (mul_le_mul_of_nonneg_left (by
          rw [hδ_el_span]; exact Nat.cast_le.2 hv_spec.1) (zero_le_one.trans hC₀_ge))
      have h_large := hX₀ X hX_ge i hFold hD_T2 hs_re hs_le1 hs_im
        (hL_zero s (by linarith) hs_zero)
      refine Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, Finset.mem_filter.2
        ⟨Finset.mem_filter.2 ⟨h𝔡, h𝔡S⟩, ?_⟩⟩
      have hc_fun : c = fun 𝔫 ↦ α_w i 𝔫 * X_ker 𝔫 v.asIdeal := funext fun 𝔫 ↦ by
        rw [hc_eq 𝔫, hδ_el_span]
      rwa [hc_fun] at h_large
  have h_piece_card (i : ι) : ((BadPiece i).card : ℝ) ≤ (C_M i / c₀) * T ^ (2 - 2 * θ') := by
    have h_ne_bot : ∀ 𝔡 ∈ BadPiece i, 𝔡 ≠ ⊥ := fun 𝔡 h𝔡 ↦ by
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 (Finset.mem_filter.1 h𝔡).1).1
      exact v.ne_bot
    have hT_sq_thr : T ^ (2 * α_thr) = (T ^ α_thr) ^ 2 := by
      rw [← rpow_natCast (T ^ α_thr) 2, ← rpow_mul hT_pos.le]; congr 1; norm_num; ring
    have h_each_ge (𝔡 : Ideal (𝓞 k)) (h𝔡 : 𝔡 ∈ BadPiece i) :
        c₀ * T ^ (2 * α_thr) ≤ New.heckeWeight (List.replicate n 0) (𝔡.absNorm / T ^ 2) *
          New.idealThetaTailIntegral k (a i) (fun 𝔫 ↦ α_w i 𝔫 * X_ker 𝔫 𝔡) T ^ 2 := by
      have h𝔡_bad : 𝔡 ∈ BadIdeals := (Finset.mem_filter.1 (Finset.mem_filter.1 h𝔡).1).1
      obtain ⟨v, hv_mem, rfl⟩ := Finset.mem_image.1 h𝔡_bad
      have hv_le : v.q ≤ X := ((Set.Finite.mem_toFinset (h_fin_bad X)).1 hv_mem).1
      have h_y_pos : 0 < (v.asIdeal.absNorm : ℝ) / T ^ 2 :=
        div_pos (Nat.cast_pos.2 v.q_pos) (sq_pos_of_pos hT_pos)
      have h_y_le : (v.asIdeal.absNorm : ℝ) / T ^ 2 ≤ 2 := by
        rw [div_le_iff₀ (sq_pos_of_pos hT_pos), hT_sq]
        have h1 : (v.q : ℝ) ≤ (X : ℝ) := Nat.cast_le.2 hv_le
        nlinarith [hC₀_ge, hX_pos]
      have hW_ge : c₀ ≤ New.heckeWeight (List.replicate n 0) (v.asIdeal.absNorm / T ^ 2) :=
        hc₀ _ ⟨h_y_pos, h_y_le⟩
      have hJ_gt : T ^ α_thr < New.idealThetaTailIntegral k (a i) (fun 𝔫 ↦ α_w i 𝔫 * X_ker 𝔫 v.asIdeal) T :=
        (Finset.mem_filter.1 h𝔡).2
      have hJ_sq : T ^ (2 * α_thr) ≤
          New.idealThetaTailIntegral k (a i) (fun 𝔫 ↦ α_w i 𝔫 * X_ker 𝔫 v.asIdeal) T ^ 2 := by
        rw [hT_sq_thr]
        exact pow_le_pow_left₀ (rpow_nonneg hT_pos.le _) hJ_gt.le 2
      exact mul_le_mul hW_ge hJ_sq (rpow_nonneg hT_pos.le _)
        (New.heckeWeight_nonneg _ h_y_pos)
    have h_sum_le := hC_M i T hT_ge1 (BadPiece i) h_ne_bot (α_w i) (hα_bot i) (hα_norm i)
    have h_card_mul : ((BadPiece i).card : ℝ) * (c₀ * T ^ (2 * α_thr)) ≤ C_M i * T ^ (2 + 5 * δ / 2) :=
      calc ((BadPiece i).card : ℝ) * (c₀ * T ^ (2 * α_thr))
        _ = ∑ _𝔡 ∈ BadPiece i, (c₀ * T ^ (2 * α_thr)) := by simp
        _ ≤ ∑ 𝔡 ∈ BadPiece i, New.heckeWeight (List.replicate n 0) (𝔡.absNorm / T ^ 2) *
              New.idealThetaTailIntegral k (a i) (fun 𝔫 ↦ α_w i 𝔫 * X_ker 𝔫 𝔡) T ^ 2 :=
              Finset.sum_le_sum h_each_ge
        _ ≤ C_M i * T ^ (2 + 5 * δ / 2) := h_sum_le
    refine le_of_mul_le_mul_right ?_ (mul_pos hc₀_pos (rpow_pos_of_pos hT_pos (2 * α_thr)))
    calc ((BadPiece i).card : ℝ) * (c₀ * T ^ (2 * α_thr))
      _ ≤ C_M i * T ^ (2 + 5 * δ / 2) := h_card_mul
      _ = (C_M i / c₀) * T ^ (2 - 2 * θ') * (c₀ * T ^ (2 * α_thr)) := by
            have h_exp : T ^ (2 - 2 * θ') * T ^ (2 * α_thr) = T ^ (2 + 5 * δ / 2) := by
              rw [← rpow_add hT_pos]
              congr 1
              dsimp only [α_thr, δ]
              ring
            have hc₀_ne : c₀ ≠ 0 := hc₀_pos.ne'
            calc C_M i * T ^ (2 + 5 * δ / 2)
              _ = C_M i * (T ^ (2 - 2 * θ') * T ^ (2 * α_thr)) := by rw [h_exp]
              _ = (C_M i / c₀) * T ^ (2 - 2 * θ') * (c₀ * T ^ (2 * α_thr)) := by field_simp [hc₀_ne]
  have hT_pow : T ^ (2 - 2 * θ') = C₀ ^ (1 - θ') * (X : ℝ) ^ (1 - θ') := by
    have h1 : T ^ (2 - 2 * θ') = (T ^ 2) ^ (1 - θ') := by
      rw [← rpow_natCast T 2, ← rpow_mul hT_pos.le]; ring_nf
    rw [h1, hT_sq, mul_rpow (zero_le_one.trans hC₀_ge) hX_pos.le]
  have h_card_tot : (BadIdeals.card : ℝ) ≤ (S.card : ℝ) + ∑ i : ι, ((BadPiece i).card : ℝ) := by
    have h_nat : BadIdeals.card ≤ S.card + ∑ i : ι, (BadPiece i).card :=
      (Finset.card_le_card h_cover).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le S.card))
    exact_mod_cast h_nat
  have h_exp_nn : 0 ≤ 1 - θ' := by linarith
  have hX_rpow_ge1 : (1 : ℝ) ≤ (X : ℝ) ^ (1 - θ') :=
    one_le_rpow (Nat.one_le_cast.2 hX) h_exp_nn
  have hX_mono : (X : ℝ) ^ (1 - θ') ≤ (X : ℝ) ^ (1 - θ) :=
    rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 hX) (by linarith)
  have hG_nn : 0 ≤ G_large := by
    refine add_nonneg (Nat.cast_nonneg _) (mul_nonneg (Finset.sum_nonneg fun i _ ↦ ?_) (by positivity))
    exact div_nonneg (hC_M_pos i).le hc₀_pos.le
  rw [h_card_eq]
  calc (BadIdeals.card : ℝ)
    _ ≤ (S.card : ℝ) + ∑ i : ι, ((BadPiece i).card : ℝ) := h_card_tot
    _ ≤ (S.card : ℝ) + ∑ i : ι, (C_M i / c₀) * T ^ (2 - 2 * θ') :=
          add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦ h_piece_card i)
    _ = (S.card : ℝ) + ((∑ i : ι, C_M i / c₀) * C₀ ^ (1 - θ')) * (X : ℝ) ^ (1 - θ') := by
          rw [← Finset.sum_mul, hT_pow]; ring
    _ ≤ (S.card : ℝ) * (X : ℝ) ^ (1 - θ') +
          ((∑ i : ι, C_M i / c₀) * C₀ ^ (1 - θ')) * (X : ℝ) ^ (1 - θ') :=
          add_le_add (le_mul_of_one_le_right (Nat.cast_nonneg _) hX_rpow_ge1) le_rfl
    _ = G_large * (X : ℝ) ^ (1 - θ') := by dsimp [G_large]; ring
    _ ≤ G_large * (X : ℝ) ^ (1 - θ) := mul_le_mul_of_nonneg_left hX_mono hG_nn

/-- **Main M1 Theorem (`ERH.target1_choice_of_d_of_intrinsicData`)**: for EVERY totally real number
field `k` (abelian OR non-abelian!), `ERH.IntrinsicQuadraticTwistData k` implies
`ERH.Target1_choice_of_d k` unconditionally via `ERH.zero_density_intrinsicQuadTwist` and
`ERH.target1_choice_of_d_of_box_count`. -/
theorem target1_choice_of_d_of_intrinsicData
    (hData : ERH.IntrinsicQuadraticTwistData k) :
    ERH.Target1_choice_of_d k :=
  ERH.target1_choice_of_d_of_box_count k fun q _ hq δ₀ hδ₀_pos hδ₀_8 hδ₀_cop β H hβ_gt _ ↦
    ⟨(β - 1 / 2) / 3, by linarith,
      zero_density_intrinsicQuadTwist k hData hq hδ₀_pos hδ₀_8 hδ₀_cop hβ_gt (by linarith) H⟩

end TheoremE

/-! ### Wiring `New.exists_quadraticHeckeFamily` (Lemma R) into `ERH.IntrinsicQuadraticTwistData k` -/

section IntrinsicDataFromHasThetaFold

private lemma absNorm_mem_ideal {k : Type} [Field k] [NumberField k]
    {I : Ideal (𝓞 k)} (hI : I ≠ ⊥) : (I.absNorm : 𝓞 k) ∈ I := by
  have _ : Finite (𝓞 k ⧸ I) := Ideal.finiteQuotientOfFreeOfNeBot I hI
  let _ : Fintype (𝓞 k ⧸ I) := Fintype.ofFinite (𝓞 k ⧸ I)
  have hcard : I.absNorm = Fintype.card (𝓞 k ⧸ I) := by
    rw [Ideal.absNorm_apply]
    change Nat.card (𝓞 k ⧸ I) = Fintype.card (𝓞 k ⧸ I)
    exact Nat.card_eq_fintype_card
  have h0 : ((I.absNorm : ℕ) : 𝓞 k ⧸ I) = 0 := by
    have hpow : (Multiplicative.ofAdd (1 : 𝓞 k ⧸ I)) ^ Fintype.card (Multiplicative (𝓞 k ⧸ I)) = 1 :=
      pow_card_eq_one (x := Multiplicative.ofAdd (1 : 𝓞 k ⧸ I))
    rw [Fintype.card_multiplicative] at hpow
    have hns : Fintype.card (𝓞 k ⧸ I) • (1 : 𝓞 k ⧸ I) = 0 := by
      have h1 := congrArg Multiplicative.toAdd hpow
      simp only [toAdd_pow, toAdd_ofAdd, toAdd_one] at h1
      exact h1
    rw [hcard, ← nsmul_one]; exact hns
  rwa [← map_natCast (Ideal.Quotient.mk I), Ideal.Quotient.eq_zero_iff_mem] at h0

private lemma sup_eq_top_of_maximal_not_le {k : Type} [Field k] [NumberField k]
    {I M : Ideal (𝓞 k)} (hM : M.IsMaximal) (h : ¬I ≤ M) : I ⊔ M = ⊤ := by
  by_contra hnt
  exact h (le_sup_left.trans (hM.eq_of_le hnt le_sup_right).symm.le)

/-- Every pair of coprime nonzero ideals `I, J` of `𝓞 k` admits a totally positive CRT solution
`x ≡ a (mod I)`, `x ≡ b (mod J)`. -/
private lemma exists_totPos_crt {k : Type} [Field k] [NumberField k]
    {I J : Ideal (𝓞 k)} (hI : I ≠ ⊥) (hJ : J ≠ ⊥) (hcop : I ⊔ J = ⊤) (a b : 𝓞 k) :
    ∃ x : 𝓞 k, (∀ φ : k →+* ℝ, 0 < φ (x : k)) ∧ x - a ∈ I ∧ x - b ∈ J := by
  have h1 : (1 : 𝓞 k) ∈ I ⊔ J := hcop.symm ▸ Submodule.mem_top
  rw [Submodule.mem_sup] at h1
  obtain ⟨u, huI, v, hvJ, huv⟩ := h1
  let x₀ : 𝓞 k := a * v + b * u
  have hx₀I : x₀ - a ∈ I := by
    have hsplit : x₀ - a = (b - a) * u := by
      calc x₀ - a = a * v + b * u - a * (u + v) := by rw [huv, mul_one]
        _ = (b - a) * u := by ring
    rw [hsplit]
    exact I.mul_mem_left _ huI
  have hx₀J : x₀ - b ∈ J := by
    have hsplit : x₀ - b = (a - b) * v := by
      calc x₀ - b = a * v + b * u - b * (u + v) := by rw [huv, mul_one]
        _ = (a - b) * v := by ring
    rw [hsplit]
    exact J.mul_mem_left _ hvJ
  let M : ℕ := (I * J).absNorm
  have hM_pos : 0 < M := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 (mul_ne_zero hI hJ))
  have hM_mem : (M : 𝓞 k) ∈ I * J := absNorm_mem_ideal (mul_ne_zero hI hJ)
  have hfin_emb : Finite (k →+* ℝ) :=
    Finite.of_injective (fun σ : k →+* ℝ ↦ Complex.ofRealHom.comp σ) fun σ₁ σ₂ h ↦ by
      ext y; exact Complex.ofReal_injective (RingHom.congr_fun h y)
  let _ : Fintype (k →+* ℝ) := Fintype.ofFinite (k →+* ℝ)
  let B : ℝ := Finset.univ.sum fun φ : k →+* ℝ ↦ |φ (x₀ : k)|
  obtain ⟨N, hN⟩ := exists_nat_gt B
  let x : 𝓞 k := x₀ + ((N + 1 : ℕ) : 𝓞 k) * (M : 𝓞 k)
  refine ⟨x, fun φ ↦ ?_, ?_, ?_⟩
  · have hxφ : φ (x : k) = φ (x₀ : k) + ((N + 1 : ℕ) : ℝ) * (M : ℝ) := by
      dsimp only [x]
      push_cast
      rw [map_add, map_mul, map_add, map_one, map_natCast, map_natCast]
    rw [hxφ]
    have hleB : |φ (x₀ : k)| ≤ B :=
      Finset.single_le_sum (f := fun ψ : k →+* ℝ ↦ |ψ (x₀ : k)|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ φ)
    have h1M : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.2 hM_pos
    have hneg : -(B : ℝ) ≤ φ (x₀ : k) := by linarith [neg_abs_le (φ (x₀ : k))]
    have hN1 : B < ((N + 1 : ℕ) : ℝ) := by push_cast; linarith
    nlinarith
  · have hsplit : x - a = (x₀ - a) + ((N + 1 : ℕ) : 𝓞 k) * (M : 𝓞 k) := by dsimp only [x]; ring
    rw [hsplit]
    exact I.add_mem hx₀I (I.mul_mem_left _ (Ideal.mul_le_right hM_mem |> fun _ ↦ Ideal.mul_le_left hM_mem))
  · have hsplit : x - b = (x₀ - b) + ((N + 1 : ℕ) : 𝓞 k) * (M : 𝓞 k) := by dsimp only [x]; ring
    rw [hsplit]
    exact J.add_mem hx₀J (J.mul_mem_left _ (Ideal.mul_le_right hM_mem))

/-- Every ideal `𝔪` dividing `Ideal.span {(4 * q : 𝓞 k)} * ∏ v ∈ A.S, v.asIdeal` forces any
`α - 1 ∈ 𝔪` to be a local square at every `v ∈ A.S`. -/
private lemma isSquare_loc_of_sub_one_mem_SMod {k : Type} [Field k] [NumberField k]
    {S : Finset (New.FinPlace k)} {q : ℕ} [NeZero q]
    {α : 𝓞 k} (hα : α - 1 ∈ Ideal.span {(4 * q : 𝓞 k)} * ∏ v ∈ S, v.asIdeal)
    {v : New.FinPlace k} (hv : v ∈ S) :
    IsSquare (algebraMap k (New.LocField v) (α : k)) := by
  refine New.isSquare_of_v_sub_one_le ?_
  have hsub : algebraMap k (New.LocField v) (α : k) - 1 =
      algebraMap k (New.LocField v) (algebraMap (𝓞 k) k (α - 1)) := by
    rw [map_sub, map_one, map_sub, map_one]
  rw [hsub, New.v_algebraMap_eq_valuation, v.valuation_of_algebraMap]
  have h4_mem : Ideal.span {(4 * q : 𝓞 k)} * ∏ w ∈ S, w.asIdeal ≤
      Ideal.span {(4 : 𝓞 k)} * v.asIdeal := by
    refine Ideal.mul_mono ?_ ?_
    · rw [Ideal.span_singleton_le_span_singleton]
      exact ⟨(q : 𝓞 k), by ring⟩
    · rw [← Ideal.dvd_iff_le]
      exact Finset.dvd_prod_of_mem (fun w : New.FinPlace k ↦ w.asIdeal) hv
  have hmem : α - 1 ∈ Ideal.span {(4 : 𝓞 k)} * v.asIdeal := h4_mem hα
  have hval4 : Valued.v (4 : New.LocField v) = v.intValuation (4 : 𝓞 k) := by
    rw [show (4 : New.LocField v) = algebraMap k (New.LocField v) (algebraMap (𝓞 k) k (4 : 𝓞 k)) by
        rw [map_ofNat, map_ofNat],
      New.v_algebraMap_eq_valuation, v.valuation_of_algebraMap]
  rw [hval4]
  -- `α - 1 ∈ Ideal.span {4} * v.asIdeal` means `v.asIdeal ^ (v_v(4) + 1) ∣ span {α - 1}`,
  -- i.e. `v.intValuation (α - 1) ≤ v.intValuation 4 * exp (-1)`.
  by_cases h0 : α - 1 = 0
  · rw [h0, map_zero]; exact _root_.zero_le
  · have h4_ne : (4 : 𝓞 k) ≠ 0 := by norm_num
    have hv4_ne : v.intValuation (4 : 𝓞 k) ≠ 0 := v.intValuation_ne_zero 4 h4_ne
    have hα_ne : v.intValuation (α - 1) ≠ 0 := v.intValuation_ne_zero (α - 1) h0
    set e : ℕ := (-(v.intValuation (4 : 𝓞 k)).log).toNat
    have he_le : (v.intValuation (4 : 𝓞 k)).log ≤ 0 := by
      rw [← WithZero.exp_le_exp, WithZero.exp_log hv4_ne, WithZero.exp_zero]
      exact v.intValuation_le_one 4
    have he_eq : (e : ℤ) = -(v.intValuation (4 : 𝓞 k)).log := Int.toNat_of_nonneg (by omega)
    have h4_le_pow : Ideal.span {(4 : 𝓞 k)} ≤ v.asIdeal ^ e := by
      rw [Ideal.span_singleton_le_iff_mem, ← v.intValuation_le_pow_iff_mem,
        ← WithZero.exp_log hv4_ne, WithZero.exp_le_exp]
      omega
    have hmem_pow : α - 1 ∈ v.asIdeal ^ (e + 1) := by
      rw [pow_succ]
      exact Ideal.mul_mono_left h4_le_pow hmem
    have hle_pow := (v.intValuation_le_pow_iff_mem (α - 1) (e + 1)).2 hmem_pow
    refine hle_pow.trans_eq ?_
    rw [← WithZero.exp_log hv4_ne, ← WithZero.exp_add]
    congr 1; omega

/-- Helper: negative valuation log of an algebraic integer equals normalized-factor multiplicity. -/
private lemma neg_log_valuation_eq_count {k : Type} [Field k] [NumberField k]
    (v : New.FinPlace k) {α : 𝓞 k} (hα : α ≠ 0) :
    -(v.valuation k (α : k)).log =
      ((UniqueFactorizationMonoid.normalizedFactors (Ideal.span {α})).count v.asIdeal : ℤ) := by
  have hspan_ne : Ideal.span {α} ≠ ⊥ := Ideal.span_singleton_eq_bot.not.2 hα
  have hval_ne : v.valuation k (α : k) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 (show (α : k) ≠ 0 from fun h ↦ hα (Subtype.ext h))
  have h_le_iff (n : ℕ) : -(n : ℤ) ≥ (v.valuation k (α : k)).log ↔ v.asIdeal ^ n ∣ Ideal.span {α} := by
    rw [ge_iff_le, ← WithZero.exp_le_exp, WithZero.exp_log hval_ne]
    change v.valuation k (algebraMap (𝓞 k) k α) ≤ WithZero.exp (-(n : ℤ)) ↔ _
    rw [v.valuation_of_algebraMap, v.intValuation_le_pow_iff_mem α n,
      ← Ideal.span_singleton_le_iff_mem, ← Ideal.dvd_iff_le]
  have h_count_iff (n : ℕ) :
      v.asIdeal ^ n ∣ Ideal.span {α} ↔
        n ≤ (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {α})).count v.asIdeal := by
    have hv_prime : Prime v.asIdeal := Ideal.prime_of_isPrime v.ne_bot v.isPrime
    rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
      (pow_ne_zero n v.ne_bot) hspan_ne,
      UniqueFactorizationMonoid.normalizedFactors_pow,
      UniqueFactorizationMonoid.normalizedFactors_irreducible hv_prime.irreducible,
      Multiset.nsmul_singleton, Multiset.le_iff_count]
    constructor
    · intro h; simpa using h v.asIdeal
    · intro h P
      by_cases hP : P = v.asIdeal
      · subst hP; simpa using h
      · simp [Multiset.count_replicate, Ne.symm hP]
  have h_nonpos : (v.valuation k (α : k)).log ≤ 0 := by
    rw [← WithZero.exp_le_exp, WithZero.exp_log hval_ne, WithZero.exp_zero]
    change v.valuation k (algebraMap (𝓞 k) k α) ≤ 1
    rw [v.valuation_of_algebraMap]; exact v.intValuation_le_one α
  set m : ℕ := (-(v.valuation k (α : k)).log).toNat
  have hm_eq : (m : ℤ) = -(v.valuation k (α : k)).log := Int.toNat_of_nonneg (by omega)
  have h1 : m ≤ (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {α})).count v.asIdeal :=
    (h_count_iff m).1 ((h_le_iff m).1 (by omega))
  have h2 : (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {α})).count v.asIdeal ≤ m := by
    have hle := (h_le_iff _).2 ((h_count_iff _).2 le_rfl)
    omega
  have : m = (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {α})).count v.asIdeal :=
    le_antisymm h1 h2
  omega

/-- Build a narrow `DedekindZetaZeroFree.RayClassCharacter k 𝔪` from any `a : kˣ` (of arbitrary signs!)
for any modulus `𝔪 ≠ ⊥` divisible by `𝔪_S := Ideal.span {4 * q} * ∏ v ∈ A.S, v.asIdeal` and by
every `v ∉ A.S` where `v(a)` is odd. Its value at every prime `v ∤ 𝔪` is
`(hilbertSymbol v a (uniformizer v) : ℂ)`. Moreover, if `IsTotallyPositive a.val`, then the
character has **trivial infinite type** (`∀ α ≠ 0, α - 1 ∈ 𝔪 → χ (Ideal.span {α}) = 1`). -/
private lemma exists_rayClassChar_of_hilbertSymbol {k : Type} [Field k] [NumberField k]
    [Algebra k New.Ω] {T : Finset (New.FinPlace k)} (A : New.AdmissibleS k T)
    {q : ℕ} [NeZero q] {𝔪 : Ideal (𝓞 k)} (_h𝔪_ne : 𝔪 ≠ ⊥)
    (h𝔪_S : Ideal.span {(4 * q : 𝓞 k)} * ∏ v ∈ A.S, v.asIdeal ∣ 𝔪)
    {a : kˣ} (ha_odd : ∀ v : New.FinPlace k, v ∉ A.S → Odd (v.valuation k a.val).log → v.asIdeal ∣ 𝔪) :
    ∃ χ : DedekindZetaZeroFree.RayClassCharacter k 𝔪,
      (∀ v : New.FinPlace k, χ v.asIdeal =
        if v.asIdeal ∣ 𝔪 then 0 else ((New.hilbertSymbol v a (New.uniformizer v) : ℤ) : ℂ)) ∧
      (New.IsTotallyPositive a.val →
        ∀ α : 𝓞 k, α ≠ 0 → α - 1 ∈ 𝔪 → χ (Ideal.span {α}) = 1) := by
  let χ_p (v : New.FinPlace k) : ℂ :=
    if v.asIdeal ∣ 𝔪 then 0 else ((New.hilbertSymbol v a (New.uniformizer v) : ℤ) : ℂ)
  let χ_fun (I : Ideal (𝓞 k)) : ℂ :=
    if I = ⊥ then 0
    else ((UniqueFactorizationMonoid.normalizedFactors I).map
      (IsDedekindDomain.HeightOneSpectrum.asIdeal.extend χ_p 0)).prod
  have hχ_p_ne (v : New.FinPlace k) (hv : ¬v.asIdeal ∣ 𝔪) : χ_p v ≠ 0 := by
    simp only [χ_p, hv, ↓reduceIte]
    rcases Int.units_eq_one_or (New.hilbertSymbol v a (New.uniformizer v)) with h | h <;>
      rw [h] <;> norm_num
  have hχ_top : χ_fun ⊤ = 1 := by
    dsimp only [χ_fun]
    rw [ite_eq_right top_ne_bot, ← Ideal.one_eq_top, UniqueFactorizationMonoid.normalizedFactors_one]
    simp
  have hχ_mul (I J : Ideal (𝓞 k)) : χ_fun (I * J) = χ_fun I * χ_fun J := by
    by_cases hI : I = ⊥
    · subst hI; simp [χ_fun]
    · by_cases hJ : J = ⊥
      · subst hJ; simp [χ_fun]
      · have hIJ : I * J ≠ ⊥ := mul_ne_zero hI hJ
        simp only [χ_fun, hI, hJ, hIJ, ite_false,
          UniqueFactorizationMonoid.normalizedFactors_mul hI hJ, Multiset.map_add, Multiset.prod_add]
  have hχ_prime (v : New.FinPlace k) : χ_fun v.asIdeal = χ_p v := by
    have hv_prim : Prime v.asIdeal := Ideal.prime_of_isPrime v.ne_bot v.isPrime
    simp only [χ_fun, v.ne_bot, ite_false,
      UniqueFactorizationMonoid.normalizedFactors_irreducible hv_prim.irreducible,
      associated_iff_eq.1 (normalize_associated v.asIdeal), Multiset.map_singleton,
      Multiset.prod_singleton]
    exact IsDedekindDomain.HeightOneSpectrum.asIdeal_injective.extend_apply χ_p 0 v
  have hχ_zero (I : Ideal (𝓞 k)) : χ_fun I = 0 ↔ I = ⊥ ∨ I ⊔ 𝔪 ≠ ⊤ := by
    by_cases hI : I = ⊥
    · subst hI; simp [χ_fun]
    · simp only [χ_fun, hI, ite_false, false_or, Multiset.prod_eq_zero_iff, Multiset.mem_map]
      constructor
      · rintro ⟨P, hP_mem, hP_zero⟩
        have hPp := UniqueFactorizationMonoid.prime_of_normalized_factor P hP_mem
        let v : New.FinPlace k := ⟨P, Ideal.isPrime_of_prime hPp, hPp.ne_zero⟩
        rw [IsDedekindDomain.HeightOneSpectrum.asIdeal_injective.extend_apply χ_p 0 v] at hP_zero
        have hdvd : v.asIdeal ∣ 𝔪 := by by_contra hnd; exact hχ_p_ne v hnd hP_zero
        have hI_le : I ≤ P := Ideal.dvd_iff_le.1 (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP_mem)
        intro htop
        exact v.isPrime.ne_top (top_unique (htop ▸ sup_le hI_le (Ideal.dvd_iff_le.1 hdvd)))
      · intro hne
        obtain ⟨P, hP_max, hle⟩ := Ideal.exists_le_maximal (I ⊔ 𝔪) hne
        have hI_le : I ≤ P := le_sup_left.trans hle
        have h𝔪_le : 𝔪 ≤ P := le_sup_right.trans hle
        have hP_ne : P ≠ ⊥ := fun h0 ↦ hI (le_bot_iff.1 (h0 ▸ hI_le))
        have hP_prim : Prime P := Ideal.prime_of_isPrime hP_ne hP_max.isPrime
        obtain ⟨Q, hQ_mem, hQ_ass⟩ :=
          UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hI hP_prim.irreducible
            (Ideal.dvd_iff_le.2 hI_le)
        have hQP : Q = P := associated_iff_eq.1 hQ_ass.symm
        refine ⟨Q, hQ_mem, ?_⟩
        subst hQP
        let v : New.FinPlace k := ⟨Q, hP_max.isPrime, hP_ne⟩
        rw [IsDedekindDomain.HeightOneSpectrum.asIdeal_injective.extend_apply χ_p 0 v]
        simp [χ_p, v, Ideal.dvd_iff_le.2 h𝔪_le]
  -- Core product-formula evaluation of `χ_fun (Ideal.span {α})` whenever `α - 1 ∈ 𝔪` and either
  -- `IsTotallyPositive α` OR `IsTotallyPositive a`.
  have h_span_core {α : 𝓞 k} (hα : α ≠ 0) (hmod : α - 1 ∈ 𝔪)
      (hpos : New.IsTotallyPositive (α : k) ∨ New.IsTotallyPositive a.val) :
      χ_fun (Ideal.span {α}) = 1 := by
    let αU : kˣ := Units.mk0 (α : k) (fun h0 ↦ hα (Subtype.ext h0))
    have hprod : ∏ᶠ v : New.FinPlace k,
        New.hilbertSymbol v a (New.ideleAt v (New.principalIdele αU)) = 1 := by
      rcases hpos with hα_pos | ha_pos
      · have h1 := New.finprod_hilbertSymbol_eq_one (a := αU) hα_pos a
        have hsymm : (fun v : New.FinPlace k ↦ New.hilbertSymbol v αU (New.ideleAt v (New.principalIdele a))) =
            fun v : New.FinPlace k ↦ New.hilbertSymbol v a (New.ideleAt v (New.principalIdele αU)) := by
          funext v; exact New.hilbertSymbol_symm v αU a
        rwa [hsymm] at h1
      · exact New.finprod_hilbertSymbol_eq_one ha_pos αU
    have hspan_ne : Ideal.span {α} ≠ ⊥ := Ideal.span_singleton_eq_bot.not.2 hα
    let J := (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {α})).toFinset
    let toPlace (P : J) : New.FinPlace k :=
      ⟨P.1, Ideal.isPrime_of_prime (UniqueFactorizationMonoid.prime_of_normalized_factor P.1 (Multiset.mem_toFinset.1 P.2)),
        (UniqueFactorizationMonoid.prime_of_normalized_factor P.1 (Multiset.mem_toFinset.1 P.2)).ne_zero⟩
    let suppJ : Finset (New.FinPlace k) :=
      J.preimage IsDedekindDomain.HeightOneSpectrum.asIdeal
        (IsDedekindDomain.HeightOneSpectrum.asIdeal_injective.injOn)
    -- Every `v ∉ suppJ` satisfies `(a, α)_v = 1`!
    have h_off_supp (v : New.FinPlace k) (hv : v ∉ suppJ) :
        New.hilbertSymbol v a (New.ideleAt v (New.principalIdele αU)) = 1 := by
      by_cases hvS : v ∈ A.S
      · exact New.hilbertSymbol_eq_one_of_isSquare_right
          (isSquare_loc_of_sub_one_mem_SMod (q := q) (Ideal.dvd_iff_le.1 h𝔪_S hmod) hvS)
      · have h2 : (2 : 𝓞 k) ∉ v.asIdeal := fun h2 ↦ hvS (A.two_mem v h2)
        by_cases hvm : v.asIdeal ∣ 𝔪
        · have hlt : Valued.v (algebraMap k (New.LocField v) (α : k) - 1) < 1 := by
            have hsub : algebraMap k (New.LocField v) (α : k) - 1 =
                algebraMap k (New.LocField v) (algebraMap (𝓞 k) k (α - 1)) := by
              rw [map_sub, map_one, map_sub, map_one]
            rw [hsub, New.v_algebraMap_eq_valuation, v.valuation_of_algebraMap]
            exact (v.intValuation_lt_one_iff_mem (α - 1)).2 ((Ideal.dvd_iff_le.1 hvm) hmod)
          exact New.hilbertSymbol_eq_one_of_isSquare_right (New.isSquare_of_v_sub_one_lt_one h2 hlt)
        · have ha_even : Even (v.valuation k a.val).log := by
            by_contra hnot
            exact hvm (ha_odd v hvS (Int.not_even_iff_odd.1 hnot))
          have hcnt0 : (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {α})).count v.asIdeal = 0 :=
            Multiset.count_eq_zero.2 fun hmem ↦ hv (Finset.mem_preimage.2 (Multiset.mem_toFinset.2 hmem))
          have hα_v1 : Valued.v ((New.ideleAt v (New.principalIdele αU)).val) = 1 := by
            change Valued.v (algebraMap k (New.LocField v) (α : k)) = 1
            rw [New.v_algebraMap_eq_valuation]
            have hne : v.valuation k (α : k) ≠ 0 :=
              (Valuation.ne_zero_iff _).2 (show (α : k) ≠ 0 from fun h ↦ hα (Subtype.ext h))
            have hlog := neg_log_valuation_eq_count v hα
            rw [hcnt0] at hlog
            rw [← WithZero.exp_log hne, show (v.valuation k (α : k)).log = 0 by omega, WithZero.exp_zero]
          exact New.hilbertSymbol_eq_one_of_even_valuation h2 ha_even (by rw [hα_v1]; simp)
    -- Every `v ∈ suppJ` is outside `A.S` and does not divide `𝔪` (since `α - 1 ∈ 𝔪`), so
    -- `(a, α)_v = (a, ϖ_v)_v ^ count(v, span {α})`.
    have h_on_supp (v : New.FinPlace k) (hv : v ∈ suppJ) :
        ¬v.asIdeal ∣ 𝔪 ∧
        New.hilbertSymbol v a (New.ideleAt v (New.principalIdele αU)) =
          New.hilbertSymbol v a (New.uniformizer v) ^
            ((UniqueFactorizationMonoid.normalizedFactors (Ideal.span {α})).count v.asIdeal) := by
      have hα_mem : α ∈ v.asIdeal := by
        have hmem_nf : v.asIdeal ∈ UniqueFactorizationMonoid.normalizedFactors (Ideal.span {α}) :=
          Multiset.mem_toFinset.1 (Finset.mem_preimage.1 hv)
        exact (Ideal.dvd_iff_le.1 (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hmem_nf))
          (Ideal.subset_span rfl)
      have hndvd : ¬v.asIdeal ∣ 𝔪 := fun hdvd ↦ by
        have hsub : α - 1 ∈ v.asIdeal := (Ideal.dvd_iff_le.1 hdvd) hmod
        have h1 : (1 : 𝓞 k) ∈ v.asIdeal := by
          have : (1 : 𝓞 k) = α - (α - 1) := by ring
          rw [this]; exact v.asIdeal.sub_mem hα_mem hsub
        exact v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
      refine ⟨hndvd, ?_⟩
      have hv_notS : v ∉ A.S := fun hvS ↦ hndvd ((Finset.dvd_prod_of_mem (fun w : New.FinPlace k ↦ w.asIdeal) hvS).trans
        ((dvd_mul_left _ _).trans h𝔪_S))
      have h2 : (2 : 𝓞 k) ∉ v.asIdeal := fun h2 ↦ hv_notS (A.two_mem v h2)
      have ha_even : Even (v.valuation k a.val).log := by
        by_contra hnot
        exact hndvd (ha_odd v hv_notS (Int.not_even_iff_odd.1 hnot))
      set m : ℕ := (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {α})).count v.asIdeal
      let u : (New.LocField v)ˣ := New.ideleAt v (New.principalIdele αU) * (New.uniformizer v ^ m)⁻¹
      have hu_val : Valued.v u.val = 1 := by
        dsimp only [u]
        have hne : v.valuation k (α : k) ≠ 0 :=
          (Valuation.ne_zero_iff _).2 (show (α : k) ≠ 0 from fun h ↦ hα (Subtype.ext h))
        rw [Units.val_mul, map_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, map_inv₀,
          map_pow, New.v_uniformizer]
        change Valued.v (algebraMap k (New.LocField v) (α : k)) * (WithZero.exp (-1 : ℤ) ^ m)⁻¹ = 1
        rw [New.v_algebraMap_eq_valuation, ← WithZero.exp_log hne, ← WithZero.exp_nsmul,
          ← WithZero.exp_neg, ← WithZero.exp_add]
        have hlog := neg_log_valuation_eq_count v hα
        simp only [nsmul_eq_mul, mul_neg_one, neg_neg]
        have hexp : (v.valuation k (α : k)).log + (m : ℤ) = 0 := by omega
        rw [hexp, WithZero.exp_zero]
      have hsplit : New.ideleAt v (New.principalIdele αU) = New.uniformizer v ^ m * u := by
        dsimp only [u]; rw [mul_comm (New.uniformizer v ^ m), mul_assoc, inv_mul_cancel, mul_one]
      have hpow : New.hilbertSymbol v a (New.uniformizer v ^ m) =
          New.hilbertSymbol v a (New.uniformizer v) ^ m := by
        let φ : (New.LocField v)ˣ →* ℤˣ :=
          { toFun := fun x ↦ New.hilbertSymbol v a x
            map_one' := New.hilbertSymbol_one_right v a
            map_mul' := fun x₁ x₂ ↦ New.hilbertSymbol_mul_right v a x₁ x₂ }
        exact φ.map_pow (New.uniformizer v) m
      have hu_sym : New.hilbertSymbol v a u = 1 :=
        New.hilbertSymbol_eq_one_of_even_valuation h2 ha_even (by rw [hu_val]; simp)
      rw [hsplit, New.hilbertSymbol_mul_right, hpow, hu_sym, mul_one]
    have hprod_fin : ∏ v ∈ suppJ, New.hilbertSymbol v a (New.uniformizer v) ^
        ((UniqueFactorizationMonoid.normalizedFactors (Ideal.span {α})).count v.asIdeal) = 1 := by
      have hsub : Function.mulSupport (fun v : New.FinPlace k ↦
          New.hilbertSymbol v a (New.ideleAt v (New.principalIdele αU))) ⊆ (suppJ : Set (New.FinPlace k)) := by
        intro v hv
        by_contra hnot
        exact hv (h_off_supp v hnot)
      rw [finprod_eq_prod_of_mulSupport_subset _ hsub] at hprod
      rw [← hprod]
      exact Finset.prod_congr rfl fun v hv ↦ (h_on_supp v hv).2.symm
    -- Now match `χ_fun (Ideal.span {α})` with `((∏ v ∈ suppJ, ...) : ℂ) = 1`!
    have hχ_eq : χ_fun (Ideal.span {α}) =
        ((∏ v ∈ suppJ, New.hilbertSymbol v a (New.uniformizer v) ^
          ((UniqueFactorizationMonoid.normalizedFactors (Ideal.span {α})).count v.asIdeal) : ℤˣ) : ℂ) := by
      simp only [χ_fun, hspan_ne, ite_false]
      rw [Finset.prod_multiset_map_count]
      have h_map_eq : suppJ.image IsDedekindDomain.HeightOneSpectrum.asIdeal = J := by
        ext P
        simp only [Finset.mem_image, suppJ, Finset.mem_preimage]
        constructor
        · rintro ⟨v, hv, rfl⟩; exact hv
        · intro hP
          have hPp := UniqueFactorizationMonoid.prime_of_normalized_factor P (Multiset.mem_toFinset.1 hP)
          exact ⟨⟨P, Ideal.isPrime_of_prime hPp, hPp.ne_zero⟩, hP, rfl⟩
      change ∏ m ∈ J, _ = _
      rw [← h_map_eq, Finset.prod_image (fun v₁ _ v₂ _ h ↦ IsDedekindDomain.HeightOneSpectrum.asIdeal_injective h)]
      rw [show ((∏ v ∈ suppJ, New.hilbertSymbol v a (New.uniformizer v) ^
          ((UniqueFactorizationMonoid.normalizedFactors (Ideal.span {α})).count v.asIdeal) : ℤˣ) : ℂ) =
          ∏ v ∈ suppJ, ((New.hilbertSymbol v a (New.uniformizer v) : ℤ) : ℂ) ^
            ((UniqueFactorizationMonoid.normalizedFactors (Ideal.span {α})).count v.asIdeal) by
        rw [show ((∏ v ∈ suppJ, _ : ℤˣ) : ℂ) =
            (Int.castRingHom ℂ) ((Units.coeHom ℤ) (∏ v ∈ suppJ, _)) from rfl,
          map_prod, map_prod]
        refine Finset.prod_congr rfl fun v _ ↦ ?_
        rw [map_pow, map_pow]; rfl]
      refine Finset.prod_congr rfl fun v hv ↦ ?_
      rw [IsDedekindDomain.HeightOneSpectrum.asIdeal_injective.extend_apply χ_p 0 v,
        show χ_p v = ((New.hilbertSymbol v a (New.uniformizer v) : ℤ) : ℂ) by
          simp [χ_p, (h_on_supp v hv).1]]
    rw [hχ_eq, hprod_fin]
    simp
  refine ⟨⟨χ_fun, hχ_mul, hχ_top, hχ_zero, fun α hα hmod hpos ↦ h_span_core hα hmod (Or.inl hpos)⟩,
    hχ_prime, fun ha_pos α hα hmod ↦ h_span_core hα hmod (Or.inr ha_pos)⟩

/-- At every odd prime `v` (`2 ∉ v.asIdeal`) not dividing `δ`, `New.quadCharPrime k δ v` agrees
with `(hilbertSymbol v (-δU) (uniformizer v) : ℂ)`. -/
lemma quadCharPrime_eq_hilbertSymbol {k : Type} [Field k] [NumberField k] [Algebra k New.Ω]
    {δ : 𝓞 k} (hδ_ne : δ ≠ 0) (hδ_4 : (4 : 𝓞 k) ∣ 1 + δ)
    {v : New.FinPlace k} (h2 : (2 : 𝓞 k) ∉ v.asIdeal) (hvδ : δ ∉ v.asIdeal) :
    New.quadCharPrime k δ v =
      ((New.hilbertSymbol v (-Units.mk0 (δ : k) (fun h0 ↦ hδ_ne (Subtype.ext h0)))
        (New.uniformizer v) : ℤ) : ℂ) := by
  let δU : kˣ := Units.mk0 (δ : k) (fun h0 ↦ hδ_ne (Subtype.ext h0))
  have hval_even : Even (v.valuation k (-δU : kˣ).val).log := by
    have hval1 : v.valuation k (-δU : kˣ).val = 1 := by
      change v.valuation k (-(δ : k)) = 1
      rw [Valuation.map_neg]
      change v.valuation k (algebraMap (𝓞 k) k δ) = 1
      rw [v.valuation_of_algebraMap]
      exact le_antisymm (v.intValuation_le_one δ)
        (not_lt.1 fun hlt ↦ hvδ ((v.intValuation_lt_one_iff_mem δ).1 hlt))
    rw [hval1]; simp
  have hiff : (∃ x : 𝓞 k, x ^ 2 - x + hδ_4.choose ∈ v.asIdeal) ↔
      IsSquare (algebraMap k (New.LocField v) (-δU : kˣ).val) := by
    have h4c : 4 * hδ_4.choose = 1 + δ := hδ_4.choose_spec.symm
    constructor
    · rintro ⟨x, hx⟩
      have hsq_mem : (2 * x - 1) ^ 2 + δ ∈ v.asIdeal := by
        have hident : (2 * x - 1) ^ 2 + δ = 4 * (x ^ 2 - x + hδ_4.choose) := by
          linear_combination -h4c
        rw [hident]
        exact v.asIdeal.mul_mem_left 4 hx
      have hneg_lt : Valued.v (algebraMap k (New.LocField v) (algebraMap (𝓞 k) k ((2 * x - 1) ^ 2 + δ))) < 1 := by
        rw [New.v_algebraMap_eq_valuation, v.valuation_of_algebraMap]
        exact (v.intValuation_lt_one_iff_mem _).2 hsq_mem
      have hnegδ_v1 : Valued.v (algebraMap k (New.LocField v) (-δU : kˣ).val) = 1 := by
        rw [New.v_algebraMap_eq_valuation]
        change v.valuation k (-(δ : k)) = 1
        rw [Valuation.map_neg]
        change v.valuation k (algebraMap (𝓞 k) k δ) = 1
        rw [v.valuation_of_algebraMap]
        exact le_antisymm (v.intValuation_le_one δ)
          (not_lt.1 fun hlt ↦ hvδ ((v.intValuation_lt_one_iff_mem δ).1 hlt))
      have hnegδ_ne : algebraMap k (New.LocField v) (-δU : kˣ).val ≠ 0 :=
        fun h0 ↦ by rw [h0, map_zero] at hnegδ_v1; exact zero_ne_one hnegδ_v1
      let y : New.LocField v := algebraMap k (New.LocField v) (algebraMap (𝓞 k) k (2 * x - 1))
      have hclose : Valued.v (y ^ 2 / algebraMap k (New.LocField v) (-δU : kˣ).val - 1) < 1 := by
        have hnum : y ^ 2 / algebraMap k (New.LocField v) (-δU : kˣ).val - 1 =
            algebraMap k (New.LocField v) (algebraMap (𝓞 k) k ((2 * x - 1) ^ 2 + δ)) /
              algebraMap k (New.LocField v) (-δU : kˣ).val := by
          dsimp only [y]
          have h1 : algebraMap k (New.LocField v) (algebraMap (𝓞 k) k ((2 * x - 1) ^ 2 + δ)) =
              (algebraMap k (New.LocField v) (algebraMap (𝓞 k) k (2 * x - 1))) ^ 2 -
                algebraMap k (New.LocField v) (-δU : kˣ).val := by
            change algebraMap k (New.LocField v) (algebraMap (𝓞 k) k ((2 * x - 1) ^ 2 + δ)) =
              _ - algebraMap k (New.LocField v) (-(δ : k))
            simp [map_add, map_pow, map_neg, sub_neg_eq_add]
          rw [h1, sub_div, div_self hnegδ_ne]
        rw [hnum, map_div₀, hnegδ_v1, div_one]
        exact hneg_lt
      obtain ⟨w, hw⟩ := New.isSquare_of_v_sub_one_lt_one h2 hclose
      have hw_ne : w ≠ 0 := fun h0 ↦ by
        rw [h0, mul_zero] at hw
        have hy0 : y ^ 2 = 0 := (div_eq_zero_iff.1 hw).resolve_right hnegδ_ne
        rw [hy0, zero_div, zero_sub, Valuation.map_neg, map_one] at hclose
        exact lt_irrefl 1 hclose
      refine ⟨y / w, ?_⟩
      have hmul : algebraMap k (New.LocField v) (-δU : kˣ).val * (w * w) = y ^ 2 := by
        rw [← hw, mul_div_cancel₀ _ hnegδ_ne]
      rw [← sq, div_pow, sq w]
      exact eq_div_of_mul_eq (mul_ne_zero hw_ne hw_ne) hmul
    · rintro ⟨w, hw⟩
      have hw_v1 : Valued.v w = 1 := by
        have hsq : Valued.v (w * w) = 1 := by
          rw [← hw, New.v_algebraMap_eq_valuation]
          change v.valuation k (-(δ : k)) = 1
          rw [Valuation.map_neg]
          change v.valuation k (algebraMap (𝓞 k) k δ) = 1
          rw [v.valuation_of_algebraMap]
          exact le_antisymm (v.intValuation_le_one δ)
            (not_lt.1 fun hlt ↦ hvδ ((v.intValuation_lt_one_iff_mem δ).1 hlt))
        rw [map_mul] at hsq
        rcases lt_trichotomy (Valued.v w) 1 with hlt | heq | hgt
        · exfalso
          exact ((mul_le_mul_of_nonneg_right hlt.le _root_.zero_le).trans_lt (by simpa using hlt)).ne hsq
        · exact heq
        · exfalso
          exact (hgt.trans_le (by simpa using mul_le_mul_of_nonneg_right hgt.le _root_.zero_le)).ne' hsq
      -- By `New.algebraMap_ResField_surjective v`, pick `y : 𝓞 k` congruent to `w` modulo `maximalIdeal (LocInt v)`.
      obtain ⟨y, hy_res⟩ := New.algebraMap_ResField_surjective v (IsLocalRing.residue (New.LocInt v) ⟨w, hw_v1.le⟩)
      have h_yw_lt : Valued.v (algebraMap k (New.LocField v) (algebraMap (𝓞 k) k y) - w) < 1 := by
        have hy_mem : algebraMap k (New.LocField v) (algebraMap (𝓞 k) k y) ∈ New.LocInt v := by
          change Valued.v (algebraMap k (New.LocField v) (algebraMap (𝓞 k) k y)) ≤ 1
          rw [New.v_algebraMap_eq_valuation, v.valuation_of_algebraMap]; exact v.intValuation_le_one y
        have hmem_max : (⟨algebraMap k (New.LocField v) (algebraMap (𝓞 k) k y), hy_mem⟩ : New.LocInt v) -
            ⟨w, hw_v1.le⟩ ∈ IsLocalRing.maximalIdeal (New.LocInt v) := by
          rw [← IsLocalRing.residue_eq_zero_iff, map_sub, sub_eq_zero]
          exact hy_res
        have h_nonu := (IsLocalRing.mem_maximalIdeal _).1 hmem_max
        have hle : Valued.v (algebraMap k (New.LocField v) (algebraMap (𝓞 k) k y) - w) ≤ 1 := by
          refine (Valued.v.map_sub _ _).trans (max_le ?_ hw_v1.le)
          rw [New.v_algebraMap_eq_valuation, v.valuation_of_algebraMap]; exact v.intValuation_le_one y
        refine hle.lt_of_ne fun heq ↦ h_nonu ?_
        have hne : algebraMap k (New.LocField v) (algebraMap (𝓞 k) k y) - w ≠ 0 :=
          fun h0 ↦ by rw [h0, map_zero] at heq; exact zero_ne_one heq
        have hinv_le : Valued.v (algebraMap k (New.LocField v) (algebraMap (𝓞 k) k y) - w)⁻¹ ≤ 1 := by
          rw [map_inv₀, heq, inv_one]
        exact isUnit_iff_exists_inv.2 ⟨⟨(algebraMap k (New.LocField v) (algebraMap (𝓞 k) k y) - w)⁻¹, hinv_le⟩,
          Subtype.ext (mul_inv_cancel₀ hne)⟩
      have hy_sq_mem : y ^ 2 + δ ∈ v.asIdeal := by
        rw [← v.intValuation_lt_one_iff_mem, ← v.valuation_of_algebraMap (K := k),
          ← New.v_algebraMap_eq_valuation]
        have h1 : algebraMap k (New.LocField v) (algebraMap (𝓞 k) k (y ^ 2 + δ)) =
            (algebraMap k (New.LocField v) (algebraMap (𝓞 k) k y) - w) *
              (algebraMap k (New.LocField v) (algebraMap (𝓞 k) k y) + w) := by
          have hw' : w ^ 2 = -algebraMap k (New.LocField v) (algebraMap (𝓞 k) k δ) := by
            rw [sq]; simpa [δU] using hw.symm
          rw [map_add, map_pow, map_add, map_pow]
          linear_combination hw'
        rw [h1, map_mul]
        have h_yw_le : Valued.v (algebraMap k (New.LocField v) (algebraMap (𝓞 k) k y) + w) ≤ 1 := by
          refine (Valued.v.map_add _ _).trans (max_le ?_ hw_v1.le)
          rw [New.v_algebraMap_eq_valuation, v.valuation_of_algebraMap]; exact v.intValuation_le_one y
        exact (mul_le_mul_of_nonneg_left h_yw_le _root_.zero_le).trans_lt (by simpa using h_yw_lt)
      have h2_cop : Ideal.span {(2 : 𝓞 k)} ⊔ v.asIdeal = ⊤ :=
        sup_eq_top_of_maximal_not_le v.isMaximal fun hle ↦ h2 (hle (Ideal.subset_span rfl))
      have h1_mem : (1 : 𝓞 k) ∈ Ideal.span {(2 : 𝓞 k)} ⊔ v.asIdeal := h2_cop.symm ▸ Submodule.mem_top
      rw [Submodule.mem_sup] at h1_mem
      obtain ⟨u2, hu2, uv, huv, hsum⟩ := h1_mem
      obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton.1 hu2
      have h2t_sub : 2 * t - 1 ∈ v.asIdeal := by
        have h : 2 * t - 1 = -uv := by linear_combination hsum
        rw [h]; exact v.asIdeal.neg_mem huv
      let x : 𝓞 k := t * (y + 1)
      have h2x_sub : (2 * x - 1) - y ∈ v.asIdeal := by
        have h : (2 * x - 1) - y = (2 * t - 1) * (y + 1) := by dsimp only [x]; ring
        rw [h]; exact v.asIdeal.mul_mem_right _ h2t_sub
      have h4_prod : 4 * (x ^ 2 - x + hδ_4.choose) ∈ v.asIdeal := by
        have hident : 4 * (x ^ 2 - x + hδ_4.choose) =
            ((2 * x - 1) - y) * ((2 * x - 1) + y) + (y ^ 2 + δ) := by
          linear_combination h4c
        rw [hident]
        exact v.asIdeal.add_mem (v.asIdeal.mul_mem_right _ h2x_sub) hy_sq_mem
      have h4_not : (4 : 𝓞 k) ∉ v.asIdeal := fun h4_in ↦ by
        have h22 : (2 : 𝓞 k) * 2 ∈ v.asIdeal := by simpa [show (2 : 𝓞 k) * 2 = 4 by norm_num] using h4_in
        rcases v.isPrime.mem_or_mem h22 with h | h <;> exact h2 h
      exact ⟨x, (v.isPrime.mem_or_mem h4_prod).resolve_left h4_not⟩
  dsimp only [New.quadCharPrime]
  rw [ite_eq_right hvδ, dite_eq_left hδ_4]
  have hsym_iff := New.hilbertSymbol_uniformizer_eq_one_iff h2 hval_even
  rcases Int.units_eq_one_or (New.hilbertSymbol v (-δU) (New.uniformizer v)) with h | h
  · have hpos : ∃ x : 𝓞 k, x ^ 2 - x + hδ_4.choose ∈ v.asIdeal := hiff.2 (hsym_iff.1 h)
    rw [ite_eq_left hpos, h]; simp
  · have hneg : ¬∃ x : 𝓞 k, x ^ 2 - x + hδ_4.choose ∈ v.asIdeal := fun hex ↦ by
      have := hsym_iff.2 (hiff.1 hex)
      rw [h] at this; exact absurd this (by decide)
    rw [ite_eq_right hneg, h]; simp

/-- Convert an integral ideal `I : Ideal (𝓞 k)` to its off-`S` divisor in `New.IdealOffS S`. -/
private def idealOffSOfIdeal {k : Type} [Field k] [NumberField k] (S : Finset (New.FinPlace k))
    (I : Ideal (𝓞 k)) : New.IdealOffS S :=
  if hI : I = ⊥ then 0
  else
    Finsupp.onFinset
      (((UniqueFactorizationMonoid.normalizedFactors I).toFinset.preimage
        IsDedekindDomain.HeightOneSpectrum.asIdeal
        (IsDedekindDomain.HeightOneSpectrum.asIdeal_injective.injOn)).subtype (· ∉ S))
      (fun v ↦ ((UniqueFactorizationMonoid.normalizedFactors I).count v.1.asIdeal : ℤ))
      fun v hv ↦ by
        rw [Finset.mem_subtype, Finset.mem_preimage, Multiset.mem_toFinset]
        exact Multiset.count_ne_zero.1 (by exact_mod_cast hv)

private lemma idealOffSOfIdeal_apply {k : Type} [Field k] [NumberField k]
    (S : Finset (New.FinPlace k)) {I : Ideal (𝓞 k)} (hI : I ≠ ⊥)
    (v : {v : New.FinPlace k // v ∉ S}) :
    idealOffSOfIdeal S I v = ((UniqueFactorizationMonoid.normalizedFactors I).count v.1.asIdeal : ℤ) := by
  simp [idealOffSOfIdeal, hI]

private lemma idealOffSOfIdeal_mul {k : Type} [Field k] [NumberField k]
    (S : Finset (New.FinPlace k)) {I J : Ideal (𝓞 k)} (hI : I ≠ ⊥) (hJ : J ≠ ⊥) :
    idealOffSOfIdeal S (I * J) = idealOffSOfIdeal S I + idealOffSOfIdeal S J := by
  ext v
  rw [Finsupp.add_apply, idealOffSOfIdeal_apply S (mul_ne_zero hI hJ),
    idealOffSOfIdeal_apply S hI, idealOffSOfIdeal_apply S hJ,
    UniqueFactorizationMonoid.normalizedFactors_mul hI hJ, Multiset.count_add, Nat.cast_add]

private lemma idealOffSOfIdeal_prime {k : Type} [Field k] [NumberField k]
    (S : Finset (New.FinPlace k)) {v : New.FinPlace k} (hv : v ∉ S) :
    idealOffSOfIdeal S v.asIdeal = New.singlePlace v hv := by
  ext w
  rw [idealOffSOfIdeal_apply S v.ne_bot,
    UniqueFactorizationMonoid.normalizedFactors_irreducible
      (Ideal.prime_of_isPrime v.ne_bot v.isPrime).irreducible,
    associated_iff_eq.1 (normalize_associated v.asIdeal), Multiset.count_singleton, New.singlePlace]
  by_cases h : w = ⟨v, hv⟩
  · subst h; simp
  · have hne : w.1.asIdeal ≠ v.asIdeal := fun heq ↦
      h (Subtype.ext (IsDedekindDomain.HeightOneSpectrum.ext heq))
    rw [Finsupp.single_eq_of_ne h, ite_eq_right hne, Nat.cast_zero]

/-- Multiplicative splitting of any `RayClassCharacter` into its `A.S`-part and its off-`A.S` part. -/
private lemma rayClassChar_eq_prod_S_and_offS {k : Type} [Field k] [NumberField k]
    (S : Finset (New.FinPlace k)) {m : Ideal (𝓞 k)}
    (χ : DedekindZetaZeroFree.RayClassCharacter k m) {I : Ideal (𝓞 k)} (hI : I ≠ ⊥) :
    χ I =
      (∏ v : S, χ v.1.asIdeal ^ ((UniqueFactorizationMonoid.normalizedFactors I).count v.1.asIdeal)) *
      (∏ w ∈ (idealOffSOfIdeal S I).support,
        χ w.1.asIdeal ^ (idealOffSOfIdeal S I w).toNat) := by
  have hprod_I : (UniqueFactorizationMonoid.normalizedFactors I).prod = I :=
    associated_iff_eq.1 (UniqueFactorizationMonoid.prod_normalizedFactors hI)
  let χHom : Ideal (𝓞 k) →* ℂ :=
    { toFun := χ
      map_one' := by rw [Ideal.one_eq_top]; exact χ.map_top'
      map_mul' := χ.map_mul' }
  have hχ_multiset : χ I =
      ∏ P ∈ (UniqueFactorizationMonoid.normalizedFactors I).toFinset,
        χ P ^ (UniqueFactorizationMonoid.normalizedFactors I).count P := by
    conv_lhs => rw [← hprod_I]
    change χHom (UniqueFactorizationMonoid.normalizedFactors I).prod = _
    rw [map_multiset_prod, Finset.prod_multiset_map_count]
    rfl
  rw [hχ_multiset]
  let J := (UniqueFactorizationMonoid.normalizedFactors I).toFinset
  let S_id : Finset (Ideal (𝓞 k)) := S.image IsDedekindDomain.HeightOneSpectrum.asIdeal
  rw [← Finset.prod_filter_mul_prod_filter_not J (· ∈ S_id)]
  congr 1
  · -- Factors in `S_id`: extend from `J.filter (· ∈ S_id)` to all of `S` (outside `J`, `count = 0`).
    have hsub : J.filter (· ∈ S_id) ⊆ S_id := fun P hP ↦ (Finset.mem_filter.1 hP).2
    rw [Finset.prod_subset hsub (fun P hPS hnot ↦ by
      have hnotJ : P ∉ J := fun hJ ↦ hnot (Finset.mem_filter.2 ⟨hJ, hPS⟩)
      have hc0 : (UniqueFactorizationMonoid.normalizedFactors I).count P = 0 :=
        Multiset.count_eq_zero.2 (fun hm ↦ hnotJ (Multiset.mem_toFinset.2 hm))
      rw [hc0, pow_zero])]
    dsimp only [S_id]
    rw [Finset.prod_image (fun v₁ _ v₂ _ h ↦ IsDedekindDomain.HeightOneSpectrum.asIdeal_injective h),
      ← Finset.prod_coe_sort S]
  · -- Factors outside `S_id`: biject with `(idealOffSOfIdeal S I).support`.
    let emb : {w : New.FinPlace k // w ∉ S} ↪ Ideal (𝓞 k) :=
      ⟨fun w ↦ w.1.asIdeal, fun w₁ w₂ h ↦ Subtype.ext (IsDedekindDomain.HeightOneSpectrum.asIdeal_injective h)⟩
    have h_img : (idealOffSOfIdeal S I).support.map emb = J.filter (· ∉ S_id) := by
      ext P
      simp only [Finset.mem_map, Finsupp.mem_support_iff, Finset.mem_filter, J, S_id,
        Finset.mem_image, Multiset.mem_toFinset, emb]
      constructor
      · rintro ⟨⟨w, hw⟩, hcnt, rfl⟩
        rw [idealOffSOfIdeal_apply S hI] at hcnt
        refine ⟨Multiset.count_ne_zero.1 (by exact_mod_cast hcnt), fun ⟨v, hvS, heq⟩ ↦ ?_⟩
        have hvw : v = w := IsDedekindDomain.HeightOneSpectrum.asIdeal_injective heq
        exact hw (hvw ▸ hvS)
      · rintro ⟨hP_mem, hP_notS⟩
        have hPp := UniqueFactorizationMonoid.prime_of_normalized_factor P hP_mem
        let w : New.FinPlace k := ⟨P, Ideal.isPrime_of_prime hPp, hPp.ne_zero⟩
        have hw_notS : w ∉ S := fun hwS ↦ hP_notS ⟨w, hwS, rfl⟩
        refine ⟨⟨w, hw_notS⟩, ?_, rfl⟩
        rw [idealOffSOfIdeal_apply S hI]
        exact Nat.cast_ne_zero.2 (Multiset.count_ne_zero.2 hP_mem)
    rw [← h_img, Finset.prod_map]
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [idealOffSOfIdeal_apply S hI, Int.toNat_natCast]
    rfl

/-- An ideal of `𝓞 k` whose `absNorm` is a rational prime is maximal (hence prime and nonzero). -/
private lemma isMaximal_of_absNorm_prime {k : Type} [Field k] [NumberField k]
    {I : Ideal (𝓞 k)} (hP : I.absNorm.Prime) : I.IsMaximal ∧ I ≠ ⊥ := by
  have hne : I ≠ ⊥ := fun h0 ↦ by rw [h0, Ideal.absNorm_bot] at hP; exact hP.ne_zero rfl
  refine ⟨?_, hne⟩
  have hnt : I ≠ ⊤ := fun htop ↦ by rw [htop, Ideal.absNorm_top] at hP; exact hP.ne_one rfl
  obtain ⟨M, hM_max, hIM⟩ := Ideal.exists_le_maximal I hnt
  have hM_ne : M ≠ ⊥ := fun h0 ↦ hne (le_bot_iff.1 (h0 ▸ hIM))
  have hdvd : M.absNorm ∣ I.absNorm := Ideal.absNorm_dvd_absNorm_of_le hIM
  have hM_ne1 : M.absNorm ≠ 1 := fun h1 ↦ hM_max.ne_top (Ideal.absNorm_eq_one_iff.1 h1)
  have hM_eq : M.absNorm = I.absNorm := (hP.eq_one_or_self_of_dvd _ hdvd).resolve_left hM_ne1
  have hEq : I = M := by
    have hdiv : M ∣ I := Ideal.dvd_iff_le.2 hIM
    obtain ⟨J, hJ⟩ := hdiv
    have hJ_norm : J.absNorm = 1 := by
      have hmul := congrArg Ideal.absNorm hJ
      rw [map_mul, hM_eq] at hmul
      have hpos : 0 < I.absNorm := hP.pos
      nlinarith
    have hJ_top : J = ⊤ := Ideal.absNorm_eq_one_iff.1 hJ_norm
    rw [hJ, hJ_top, Ideal.mul_top]
  exact hEq ▸ hM_max

/-- **Main M1 Wiring Theorem (`ERH.intrinsicQuadraticTwistData_of_hasThetaFold`):**
Using `New.exists_quadraticHeckeFamily` (`Lib/ClassField/Global/QuadraticHeckeFamily.lean`, Lemma R),
this discharges the entire arithmetic/reciprocity/piece-decomposition half of
`ERH.IntrinsicQuadraticTwistData k` for **every** totally real number field `k`, reducing
`ERH.IntrinsicQuadraticTwistData k` (and hence `ERH.Target1_choice_of_d k`) strictly to the
single classical Hecke functional-equation / theta-fold hypothesis `New.HasThetaFold` for
primitive non-principal narrow ray-class characters of `k`. -/
theorem intrinsicQuadraticTwistData_of_hasThetaFold
    (k : Type) [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (hFold : ∀ (m : Ideal (𝓞 k)), m ≠ ⊥ →
      ∀ (η : DedekindZetaZeroFree.RayClassCharacter k m),
      η.IsPrimitive → ¬η.IsPrincipal →
      ∃ (a : List (Fin 2)) (L : ℂ → ℂ),
        a.length = Module.finrank ℚ k ∧
        ((∀ α : 𝓞 k, α ≠ 0 → α - 1 ∈ m → η (Ideal.span {α}) = 1) →
          a = List.replicate (Module.finrank ℚ k) 0) ∧
        New.HasThetaFold k a η L ((|NumberField.discr k| : ℝ) * (m.absNorm : ℝ))) :
    ERH.IntrinsicQuadraticTwistData k := by
  -- Equip `k` with an embedding into `New.Ω` so `New.exists_quadraticHeckeFamily` applies.
  let _ : Algebra k New.Ω := (IsAlgClosed.lift (R := ℚ) (S := k) (M := New.Ω)).toRingHom.toAlgebra
  intro q _ hq δ₀ hδ₀_pos hδ₀_8 hδ₀_cop
  have hq_ne : (q : 𝓞 k) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne q)
  have hspan_q_ne : Ideal.span {(q : 𝓞 k)} ≠ ⊥ := Ideal.span_singleton_eq_bot.not.2 hq_ne
  -- Step 1: Choose an admissible `S` containing all primes dividing `q` (and hence `2`).
  let Tq : Finset (New.FinPlace k) :=
    (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(q : 𝓞 k)})).toFinset.preimage
      IsDedekindDomain.HeightOneSpectrum.asIdeal
      (IsDedekindDomain.HeightOneSpectrum.asIdeal_injective.injOn)
  obtain ⟨A⟩ := New.exists_admissibleS (K := k) Tq
  obtain ⟨F⟩ := New.exists_quadraticHeckeFamily (K := k) A
  have hq_mem_S (v : New.FinPlace k) (hvq : (q : 𝓞 k) ∈ v.asIdeal) : v ∈ A.S := by
    refine A.subset_S ?_
    rw [Finset.mem_preimage, Multiset.mem_toFinset]
    have hdvd : v.asIdeal ∣ Ideal.span {(q : 𝓞 k)} := Ideal.dvd_span_singleton.2 hvq
    obtain ⟨P, hP_mem, hP_ass⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd
      hspan_q_ne (Ideal.prime_of_isPrime v.ne_bot v.isPrime).irreducible hdvd
    rwa [associated_iff_eq.1 hP_ass]
  let S : Finset (Ideal (𝓞 k)) := A.S.image IsDedekindDomain.HeightOneSpectrum.asIdeal
  have hS_prime : ∀ P ∈ S, Prime P := by
    intro P hP
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.1 hP
    exact Ideal.prime_of_isPrime v.ne_bot v.isPrime
  let prodS : Ideal (𝓞 k) := ∏ P ∈ S, P
  have hprodS_eq : prodS = ∏ v ∈ A.S, v.asIdeal := by
    dsimp only [prodS, S]
    exact Finset.prod_image fun v₁ _ v₂ _ h ↦ IsDedekindDomain.HeightOneSpectrum.asIdeal_injective h
  have hprodS_ne : prodS ≠ ⊥ := by
    rw [← Ideal.zero_eq_bot]
    exact Finset.prod_ne_zero_iff.2 fun P hP ↦ (hS_prime P hP).ne_zero
  let 𝔪_S : Ideal (𝓞 k) := Ideal.span {(4 * q : 𝓞 k)} * prodS
  have h4q_ne : (4 * q : 𝓞 k) ≠ 0 := mul_ne_zero (by norm_num) hq_ne
  have h𝔪_S_ne : 𝔪_S ≠ ⊥ := mul_ne_zero (Ideal.span_singleton_eq_bot.not.2 h4q_ne) hprodS_ne
  have hprodS_ne_top : prodS ≠ ⊤ := by
    have h2_nt : Ideal.span {(2 : 𝓞 k)} ≠ ⊤ := by
      intro htop
      have hnorm := congrArg Ideal.absNorm htop
      rw [show (2 : 𝓞 k) = ((2 : ℕ) : 𝓞 k) by norm_num, Ideal.absNorm_span_singleton,
        Algebra.norm_natCast, NumberField.RingOfIntegers.rank k, Ideal.absNorm_top] at hnorm
      have hpow : 2 ^ Module.finrank ℚ k ≥ 2 ^ 1 := Nat.pow_le_pow_right two_pos Module.finrank_pos
      rw [Int.natAbs_pow, Int.natAbs_natCast] at hnorm
      omega
    obtain ⟨P, hP_max, h2P⟩ := Ideal.exists_le_maximal _ h2_nt
    have hP_ne : P ≠ ⊥ := fun h0 ↦ (by norm_num : (2 : 𝓞 k) ≠ 0)
      (Ideal.span_singleton_eq_bot.1 (le_bot_iff.1 (h0 ▸ h2P)))
    let v2 : New.FinPlace k := ⟨P, hP_max.isPrime, hP_ne⟩
    have hv2_S : v2 ∈ A.S := A.two_mem v2 ((Ideal.span_singleton_le_iff_mem P).1 h2P)
    intro htop
    have hle : prodS ≤ P := by
      rw [hprodS_eq, ← Ideal.dvd_iff_le]
      exact Finset.dvd_prod_of_mem (fun w : New.FinPlace k ↦ w.asIdeal) hv2_S
    exact hP_max.ne_top (top_unique (htop ▸ hle))
  -- Note: `I ⊔ 𝔪_S = ⊤ ↔ I ⊔ prodS = ⊤` because every prime dividing `4 * q` lies in `A.S`.
  have hcop_𝔪_S_iff {I : Ideal (𝓞 k)} (hI : I ≠ ⊥) : I ⊔ 𝔪_S = ⊤ ↔ I ⊔ prodS = ⊤ := by
    constructor
    · intro h
      exact top_unique (h ▸ sup_le_sup_left Ideal.mul_le_right I)
    · intro h
      by_contra hne
      obtain ⟨P, hP_max, hle⟩ := Ideal.exists_le_maximal (I ⊔ 𝔪_S) hne
      have hI_P : I ≤ P := le_sup_left.trans hle
      have h𝔪_P : 𝔪_S ≤ P := le_sup_right.trans hle
      have hP_ne : P ≠ ⊥ := fun h0 ↦ hI (le_bot_iff.1 (h0 ▸ hI_P))
      let v : New.FinPlace k := ⟨P, hP_max.isPrime, hP_ne⟩
      have hv_S : v ∈ A.S := by
        rcases hP_max.isPrime.mul_le.1 h𝔪_P with h4q_P | hprod_P
        · have hmem : (4 : 𝓞 k) * (q : 𝓞 k) ∈ P := (Ideal.span_singleton_le_iff_mem P).1 h4q_P
          rcases hP_max.isPrime.mem_or_mem hmem with h4_P | hq_P
          · have h22 : (2 : 𝓞 k) * 2 ∈ P := by simpa [show (2 : 𝓞 k) * 2 = 4 by norm_num] using h4_P
            rcases hP_max.isPrime.mem_or_mem h22 with h2 | h2
            · exact A.two_mem v h2
            · exact A.two_mem v h2
          · exact hq_mem_S v hq_P
        · rw [hprodS_eq] at hprod_P
          obtain ⟨w, hwS, hwP⟩ := (Ideal.IsPrime.prod_le hP_max.isPrime).1 hprod_P
          have hweq : w = v := IsDedekindDomain.HeightOneSpectrum.ext
            (w.isMaximal.eq_of_le hP_max.ne_top hwP)
          exact hweq ▸ hwS
      have hprod_le : prodS ≤ P := by
        rw [hprodS_eq, ← Ideal.dvd_iff_le]
        exact Finset.dvd_prod_of_mem (fun w : New.FinPlace k ↦ w.asIdeal) hv_S
      exact hP_max.ne_top (top_unique (h ▸ sup_le hI_P hprod_le))
  -- Step 2: Define the quadratic kernel `X : Ideal (𝓞 k) → Ideal (𝓞 k) → ℂ` via `F.muRep`.
  let X (𝔫 𝔞 : Ideal (𝓞 k)) : ℂ :=
    if 𝔞 = ⊥ ∨ 𝔞 ⊔ (prodS * 𝔫) ≠ ⊤ then 0
    else ∏ w ∈ (idealOffSOfIdeal A.S 𝔞).support,
      ((New.hilbertSymbol w.1 (F.muRep (idealOffSOfIdeal A.S 𝔫)) (New.uniformizer w.1) : ℤ) : ℂ) ^
        (idealOffSOfIdeal A.S 𝔞 w).toNat
  have hX_bot (𝔫 : Ideal (𝓞 k)) : X 𝔫 ⊥ = 0 := by simp [X]
  have hX_norm (𝔫 𝔞 : Ideal (𝓞 k)) : ‖X 𝔫 𝔞‖ ≤ 1 := by
    dsimp only [X]
    split_ifs
    · simp
    · rw [norm_prod]
      refine (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun w _ ↦ ?_).trans_eq Finset.prod_const_one
      rw [norm_pow]
      rcases Int.units_eq_one_or (New.hilbertSymbol w.1 (F.muRep (idealOffSOfIdeal A.S 𝔫)) (New.uniformizer w.1)) with h | h <;>
        rw [h] <;> simp
  have hX_real (𝔫 𝔞 : Ideal (𝓞 k)) : star (X 𝔫 𝔞) = X 𝔫 𝔞 := by
    dsimp only [X]
    split_ifs
    · simp
    · change (starRingEnd ℂ) (∏ w ∈ (idealOffSOfIdeal A.S 𝔞).support, _) = _
      rw [map_prod]
      refine Finset.prod_congr rfl fun w _ ↦ ?_
      rw [map_pow]; simp
  -- Step 3: Primitive descent `ξ₀` of `normRayClassChar k ξ` for every `ξ : DirichletCharacter ℂ q`.
  choose f_q hf_q_ne hf_q_dvd ξ₀ hξ₀_prim hξ₀_ind hξ₀_prin using fun ξ : DirichletCharacter ℂ q ↦
    New.exists_primitive_rayClassChar k hspan_q_ne (New.normRayClassChar k ξ)
  -- Step 4: Piece index `ι`, parities `a`, and piece coefficients `α`.
  have _ : Finite (DedekindZetaZeroFree.RayClassCharacter k 𝔪_S) :=
    New.finite_rayClassCharacter k h𝔪_S_ne
  have _ : Finite (New.RayTwoGroup A.S) := New.finite_rayTwoGroup A.S
  let ι : Type :=
    DirichletCharacter ℂ q ×
    DedekindZetaZeroFree.RayClassCharacter k 𝔪_S ×
    New.RayTwoGroup A.S ×
    (A.S → ℤˣ) ×
    (Fin (Module.finrank ℚ k) → Fin 2)
  let _ : Fintype ι := Fintype.ofFinite ι
  let a_list (i : ι) : List (Fin 2) := List.ofFn i.2.2.2.2
  have ha_ne (i : ι) : a_list i ≠ [] := by
    intro h0
    have hlen := congrArg List.length h0
    rw [List.length_ofFn, List.length_nil] at hlen
    exact (Module.finrank_pos (R := ℚ) (M := k)).ne' hlen
  let α_coeff (i : ι) (𝔫 : Ideal (𝓞 k)) : ℂ :=
    if 𝔫 = ⊥ then 0
    else
      (∏ v : A.S, (ξ₀ i.1 v.1.asIdeal * ((i.2.2.2.1 v : ℤ) : ℂ)) ^
          ((UniqueFactorizationMonoid.normalizedFactors 𝔫).count v.1.asIdeal)) *
      (∏ w ∈ (idealOffSOfIdeal A.S 𝔫).support,
          (i.1 w.1.q * i.2.1 w.1.asIdeal) ^ (idealOffSOfIdeal A.S 𝔫 w).toNat) *
      ((F.reciprocitySign i.2.2.1 (F.classProj (idealOffSOfIdeal A.S 𝔫)) : ℤ) : ℂ)
  have hα_bot (i : ι) : α_coeff i ⊥ = 0 := by simp [α_coeff]
  have hα_norm (i : ι) (𝔫 : Ideal (𝓞 k)) : ‖α_coeff i 𝔫‖ ≤ 1 := by
    dsimp only [α_coeff]
    split_ifs with h𝔫
    · simp
    · rw [norm_mul, norm_mul]
      have h1 : ‖∏ v : A.S, (ξ₀ i.1 v.1.asIdeal * ((i.2.2.2.1 v : ℤ) : ℂ)) ^
          ((UniqueFactorizationMonoid.normalizedFactors 𝔫).count v.1.asIdeal)‖ ≤ 1 := by
        rw [norm_prod]
        refine (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun v _ ↦ ?_).trans_eq Finset.prod_const_one
        rw [norm_pow, norm_mul]
        have hξv : ‖ξ₀ i.1 v.1.asIdeal‖ ≤ 1 :=
          New.norm_rayClassChar_le_one k (hf_q_ne i.1) (ξ₀ i.1) v.1.asIdeal
        have hsv : ‖((i.2.2.2.1 v : ℤ) : ℂ)‖ = 1 := by
          rcases Int.units_eq_one_or (i.2.2.2.1 v) with h | h <;> rw [h] <;> simp
        rw [hsv, mul_one]
        exact pow_le_one₀ (norm_nonneg _) hξv
      have h2 : ‖∏ w ∈ (idealOffSOfIdeal A.S 𝔫).support,
          (i.1 w.1.q * i.2.1 w.1.asIdeal) ^ (idealOffSOfIdeal A.S 𝔫 w).toNat‖ ≤ 1 := by
        rw [norm_prod]
        refine (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun w _ ↦ ?_).trans_eq Finset.prod_const_one
        rw [norm_pow, norm_mul]
        have hξw : ‖i.1 w.1.q‖ ≤ 1 := DirichletCharacter.norm_le_one _ _
        have hϑw : ‖i.2.1 w.1.asIdeal‖ ≤ 1 :=
          New.norm_rayClassChar_le_one k h𝔪_S_ne i.2.1 w.1.asIdeal
        exact pow_le_one₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          ((mul_le_mul hξw hϑw (norm_nonneg _) zero_le_one).trans_eq (mul_one _))
      have h3 : ‖((F.reciprocitySign i.2.2.1 (F.classProj (idealOffSOfIdeal A.S 𝔫)) : ℤ) : ℂ)‖ = 1 := by
        rcases Int.units_eq_one_or (F.reciprocitySign i.2.2.1 (F.classProj (idealOffSOfIdeal A.S 𝔫))) with h | h <;>
          rw [h] <;> simp
      rw [h3, mul_one]
      exact (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one).trans_eq (mul_one _)
  let C₀ : ℝ := max 1 ((|NumberField.discr k| : ℝ) * (q : ℝ) ^ Module.finrank ℚ k)
  let C₁ : ℝ := max 1 ((|NumberField.discr k| : ℝ) * (𝔪_S.absNorm : ℝ))
  refine ⟨S, X, ι, inferInstance, a_list, α_coeff, C₀, C₁, hS_prime, hX_bot, hX_norm, ha_ne,
    hα_bot, hα_norm, le_max_left _ _, le_max_left _ _, ?_, ?_⟩
  · -- **Clause (1):** non-square pairs `(𝔫, 𝔪)` with `¬New.IsSquareOff k S (𝔫 * 𝔪)`.
    intro 𝔫 𝔪 h𝔫 h𝔪 hnotSq
    let a_nm : kˣ := F.muRep (idealOffSOfIdeal A.S 𝔫 + idealOffSOfIdeal A.S 𝔪)
    let M_nm : Ideal (𝓞 k) := 𝔪_S * (𝔫 * 𝔪)
    have hM_nm_ne : M_nm ≠ ⊥ := mul_ne_zero h𝔪_S_ne (mul_ne_zero h𝔫 h𝔪)
    have ha_odd (v : New.FinPlace k) (hv : v ∉ A.S) (hodd : Odd (v.valuation k a_nm.val).log) :
        v.asIdeal ∣ M_nm := by
      have hpar := F.muRep_val_parity (idealOffSOfIdeal A.S 𝔫 + idealOffSOfIdeal A.S 𝔪) v hv
      have hne0 : (idealOffSOfIdeal A.S 𝔫 + idealOffSOfIdeal A.S 𝔪) ⟨v, hv⟩ ≠ 0 := by
        intro h0
        rw [h0, sub_zero] at hpar
        obtain ⟨r, hr⟩ := hodd
        obtain ⟨t, ht⟩ := hpar
        dsimp only [a_nm] at hr
        omega
      rw [← idealOffSOfIdeal_mul A.S h𝔫 h𝔪, idealOffSOfIdeal_apply A.S (mul_ne_zero h𝔫 h𝔪)] at hne0
      have hmem : v.asIdeal ∈ UniqueFactorizationMonoid.normalizedFactors (𝔫 * 𝔪) :=
        Multiset.count_ne_zero.1 (by exact_mod_cast hne0)
      exact (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hmem).trans (dvd_mul_left _ _)
    obtain ⟨χ_nm, hχ_nm_prime, hχ_nm_triv⟩ :=
      exists_rayClassChar_of_hilbertSymbol A hM_nm_ne (by
        rw [← hprodS_eq]; exact dvd_mul_right 𝔪_S (𝔫 * 𝔪)) ha_odd
    have hχ_nm_triv_all : ∀ α : 𝓞 k, α ≠ 0 → α - 1 ∈ M_nm → χ_nm (Ideal.span {α}) = 1 :=
      hχ_nm_triv (F.muRep_totPos _)
    -- Show `χ_nm` is non-principal because `a_nm` has odd valuation at some `v₀ ∉ A.S`, hence `¬IsSquare a_nm`.
    have hχ_nm_np : ¬χ_nm.IsPrincipal := by
      have hnot_sq_a : ¬IsSquare a_nm := by
        rintro ⟨c, hc⟩
        apply hnotSq
        refine ⟨mul_ne_zero h𝔫 h𝔪, fun P hP_prim hP_notS ↦ ?_⟩
        let v : New.FinPlace k := ⟨P, Ideal.isPrime_of_prime hP_prim, hP_prim.ne_zero⟩
        have hv_notS : v ∉ A.S := fun hvS ↦ hP_notS (Finset.mem_image.2 ⟨v, hvS, rfl⟩)
        have hpar := F.muRep_val_parity (idealOffSOfIdeal A.S 𝔫 + idealOffSOfIdeal A.S 𝔪) v hv_notS
        rw [← idealOffSOfIdeal_mul A.S h𝔫 h𝔪, idealOffSOfIdeal_apply A.S (mul_ne_zero h𝔫 h𝔪)] at hpar
        dsimp only [v] at hpar
        have ha_even : Even (v.valuation k a_nm.val).log := by
          have hc_ne : v.valuation k c.val ≠ 0 := (Valuation.ne_zero_iff _).2 c.ne_zero
          rw [hc, Units.val_mul, map_mul, WithZero.log_mul hc_ne hc_ne]
          exact ⟨(v.valuation k c.val).log, rfl⟩
        obtain ⟨r, hr⟩ := ha_even
        obtain ⟨t, ht⟩ := hpar
        dsimp only [a_nm, v] at hr
        rw [← idealOffSOfIdeal_mul A.S h𝔫 h𝔪] at hr
        have h_even_int : Even (((UniqueFactorizationMonoid.normalizedFactors (𝔫 * 𝔪)).count P : ℕ) : ℤ) :=
          ⟨-(r + t), by omega⟩
        exact (Int.even_natCast (n := (UniqueFactorizationMonoid.normalizedFactors (𝔫 * 𝔪)).count P)).1 h_even_int
      intro hprin
      have hχ_ne : New.quadQZChar a_nm ≠ 0 := mt (New.quadQZChar_eq_zero_iff_isSquare a_nm).1 hnot_sq_a
      obtain ⟨g₀, hg₀⟩ : ∃ g₀ : Gal(New.Ω/k), g₀ ∉ New.QZChar.ker (New.quadQZChar a_nm) := by
        by_contra! hall
        apply hχ_ne; ext g; exact (New.QZChar.mem_ker_iff _).1 (hall g)
      let badFin : Finset (New.FinPlace k) :=
        A.S ∪ ((UniqueFactorizationMonoid.normalizedFactors M_nm).toFinset.preimage
          IsDedekindDomain.HeightOneSpectrum.asIdeal
          (IsDedekindDomain.HeightOneSpectrum.asIdeal_injective.injOn))
      obtain ⟨w, hw_not_bad, -, P_w, hP_over, σ, hσ_not, hσ_frob, -⟩ :=
        New.chebotarev (New.QZChar.isClosed_ker (New.quadQZChar a_nm)).isOpen_compl ⟨g₀, hg₀⟩ badFin.finite_toSet
      have hw_notS : w ∉ A.S := fun h ↦ hw_not_bad (Finset.mem_union_left _ h)
      have hw_ndvd : ¬w.asIdeal ∣ M_nm := fun hdvd ↦ by
        apply hw_not_bad
        refine Finset.mem_union_right _ (Finset.mem_preimage.2 (Multiset.mem_toFinset.2 ?_))
        obtain ⟨Q, hQ_mem, hQ_ass⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd
          hM_nm_ne (Ideal.prime_of_isPrime w.ne_bot w.isPrime).irreducible hdvd
        rwa [associated_iff_eq.1 hQ_ass]
      have hw_cop : w.asIdeal ⊔ M_nm = ⊤ :=
        (sup_comm _ _).trans (sup_eq_top_of_maximal_not_le w.isMaximal fun hle ↦ hw_ndvd (Ideal.dvd_iff_le.2 hle))
      have h1 : χ_nm w.asIdeal = 1 := hprin w.asIdeal w.ne_bot hw_cop
      rw [hχ_nm_prime w, ite_eq_right hw_ndvd] at h1
      have hsym1 : New.hilbertSymbol w a_nm (New.uniformizer w) = 1 := by
        rcases Int.units_eq_one_or (New.hilbertSymbol w a_nm (New.uniformizer w)) with h | h
        · exact h
        · rw [h] at h1; norm_num at h1
      have h2w : (2 : 𝓞 k) ∉ w.asIdeal := fun h2 ↦ hw_notS (A.two_mem w h2)
      have ha_even_w : Even (w.valuation k a_nm.val).log := by
        by_contra hnot
        exact hw_ndvd (ha_odd w hw_notS (Int.not_even_iff_odd.1 hnot))
      have ha_sq_w : IsSquare (algebraMap k (New.LocField w) a_nm.val) :=
        (New.hilbertSymbol_uniformizer_eq_one_iff h2w ha_even_w).1 hsym1
      have h_decomp_le : New.decompGroup Gal(New.Ω/k) P_w ≤ New.QZChar.ker (New.quadQZChar a_nm) :=
        (hP_over.artinAt_trivial_iff_decompGroup_le (New.quadQZChar a_nm)).1 fun x ↦
          (New.hilbertSymbol_eq_one_iff w a_nm x).1 (New.hilbertSymbol_eq_one_of_isSquare_loc ha_sq_w)
      exact hσ_not (h_decomp_le hσ_frob.1)
    -- Pass to the primitive character `χ₀` inducing `χ_nm`, preserving trivial infinite type!
    obtain ⟨f, hf_ne, hf_dvd, χ₀, hχ₀_prim, hχ₀_ind, hχ₀_prin⟩ :=
      New.exists_primitive_rayClassChar k hM_nm_ne χ_nm
    have hχ₀_np : ¬χ₀.IsPrincipal := mt hχ₀_prin.2 hχ_nm_np
    have hχ₀_triv : ∀ α : 𝓞 k, α ≠ 0 → α - 1 ∈ f → χ₀ (Ideal.span {α}) = 1 := by
      intro α hα hmod
      -- Pick `u : 𝓞 k` with `u - 1 ∈ M_nm` and `∀ φ : k →+* ℝ, 0 < φ u * φ α`.
      obtain ⟨w, hw_sign⟩ := New.exists_sign_eq_real (K := k) (fun φ ↦ if 0 < φ (α : k) then 1 else -1)
      obtain ⟨w_int, d_int, hd_ne, hw_eq⟩ := IsFractionRing.div_surjective (A := 𝓞 k) w.val
      -- Make `w₀ := w_int * d_int : 𝓞 k` (same signs as `w` since `d_int^2 > 0`!).
      let w₀ : 𝓞 k := w_int * d_int
      have hw₀_pos (φ : k →+* ℝ) : 0 < φ (w₀ : k) * φ (α : k) := by
        have h1 := hw_sign φ
        have hα_ne : φ (α : k) ≠ 0 := (map_ne_zero_iff φ φ.injective).2 (fun h0 ↦ hα (Subtype.ext h0))
        have hd_k : (d_int : k) ≠ 0 := fun h0 ↦
          nonZeroDivisors.ne_zero hd_ne (Subtype.ext h0)
        have hd_φ : 0 < φ (d_int : k) ^ 2 := sq_pos_of_ne_zero ((map_ne_zero_iff φ φ.injective).2 hd_k)
        have hw₀_eq : φ (w₀ : k) = φ w.val * φ (d_int : k) ^ 2 := by
          have : (w₀ : k) = w.val * (d_int : k) ^ 2 := by
            dsimp only [w₀]
            rw [show (w.val : k) = (w_int : k) / (d_int : k) from hw_eq.symm]
            push_cast
            field_simp [hd_k]
          rw [this, map_mul, map_pow]
        rw [hw₀_eq]
        have hwa : 0 < φ w.val * φ (α : k) := by
          split_ifs at h1 with hp
          · simp only [Units.val_one, Int.cast_one, one_mul] at h1; exact mul_pos h1 hp
          · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul] at h1
            have hneg : φ (α : k) < 0 := lt_of_le_of_ne (not_lt.1 hp) hα_ne
            nlinarith
        nlinarith
      let m₀ : ℕ := M_nm.absNorm
      have hm₀_pos : 0 < m₀ := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 hM_nm_ne)
      have hm₀_mem : (m₀ : 𝓞 k) ∈ M_nm := absNorm_mem_ideal hM_nm_ne
      have hfin_emb : Finite (k →+* ℝ) :=
        Finite.of_injective (fun σ : k →+* ℝ ↦ Complex.ofRealHom.comp σ) fun σ₁ σ₂ h ↦ by
          ext y; exact Complex.ofReal_injective (RingHom.congr_fun h y)
      let _ : Fintype (k →+* ℝ) := Fintype.ofFinite (k →+* ℝ)
      let B : ℝ := Finset.univ.sum fun φ : k →+* ℝ ↦ |φ (α : k)| / (φ (w₀ : k) * φ (α : k))
      obtain ⟨N, hN⟩ := exists_nat_gt B
      let u : 𝓞 k := 1 + ((N + 1 : ℕ) : 𝓞 k) * (m₀ : 𝓞 k) * w₀
      have hu_mod : u - 1 ∈ M_nm := by
        have hsp : u - 1 = ((N + 1 : ℕ) : 𝓞 k) * w₀ * (m₀ : 𝓞 k) := by dsimp only [u]; ring
        rw [hsp]; exact M_nm.mul_mem_left _ hm₀_mem
      have huα_pos : ∀ φ : k →+* ℝ, 0 < φ ((u * α : 𝓞 k) : k) := by
        intro φ
        have h_eq : φ ((u * α : 𝓞 k) : k) =
            φ (α : k) + ((N + 1 : ℕ) : ℝ) * (m₀ : ℝ) * (φ (w₀ : k) * φ (α : k)) := by
          dsimp only [u]; push_cast; simp only [map_mul, map_add, map_one, map_natCast]; ring
        rw [h_eq]
        have hpos_wa := hw₀_pos φ
        have hleB : |φ (α : k)| / (φ (w₀ : k) * φ (α : k)) ≤ B :=
          Finset.single_le_sum (fun ψ _ ↦ div_nonneg (abs_nonneg _) (hw₀_pos ψ).le) (Finset.mem_univ φ)
        have h1m : (1 : ℝ) ≤ (m₀ : ℝ) := Nat.one_le_cast.2 hm₀_pos
        have hN1 : B < ((N + 1 : ℕ) : ℝ) := by push_cast; linarith
        have hmul : |φ (α : k)| < ((N + 1 : ℕ) : ℝ) * (m₀ : ℝ) * (φ (w₀ : k) * φ (α : k)) := by
          have h1 : |φ (α : k)| / (φ (w₀ : k) * φ (α : k)) < ((N + 1 : ℕ) : ℝ) * (m₀ : ℝ) := by nlinarith
          exact (div_lt_iff₀ hpos_wa).1 h1
        linarith [neg_abs_le (φ (α : k))]
      have hu_ne : u ≠ 0 := by
        intro h0
        have h1 : (-1 : 𝓞 k) ∈ M_nm := by simpa [h0] using hu_mod
        have htop : M_nm = ⊤ := Ideal.eq_top_of_isUnit_mem M_nm h1 isUnit_one.neg
        exact hprodS_ne_top (top_unique (htop ▸ (Ideal.mul_le_left.trans Ideal.mul_le_right)))
      have hu_cop : Ideal.span {u} ⊔ M_nm = ⊤ := by
        rw [eq_top_iff]; intro x _; rw [← mul_one x]
        have h1 : (1 : 𝓞 k) = u - (u - 1) := by ring
        rw [h1]
        exact Ideal.mul_mem_left _ x (Submodule.sub_mem _ (Ideal.mem_sup_left (Ideal.subset_span rfl))
          (Ideal.mem_sup_right hu_mod))
      have hχ₀_u : χ₀ (Ideal.span {u}) = 1 := by
        have h1 := hχ₀_ind (Ideal.span {u})
        rw [ite_eq_right (not_or.2 ⟨Ideal.span_singleton_eq_bot.not.2 hu_ne, not_not.2 hu_cop⟩)] at h1
        rw [← h1]
        exact hχ_nm_triv_all u hu_ne hu_mod
      have huα_mod : u * α - 1 ∈ f := by
        have hsp : u * α - 1 = u * (α - 1) + (u - 1) := by ring
        rw [hsp]
        exact f.add_mem (f.mul_mem_left u hmod) ((Ideal.dvd_iff_le.1 hf_dvd) hu_mod)
      have h1 := χ₀.map_span' (u * α) (mul_ne_zero hu_ne hα) huα_mod huα_pos
      rw [← Ideal.span_singleton_mul_span_singleton, χ₀.map_mul', hχ₀_u, one_mul] at h1
      exact h1
    obtain ⟨a_triv, L, -, ha_triv, hFold_χ₀⟩ := hFold f hf_ne χ₀ hχ₀_prim hχ₀_np
    rw [ha_triv hχ₀_triv] at hFold_χ₀
    refine ⟨χ₀, L, (|NumberField.discr k| : ℝ) * (f.absNorm : ℝ), hFold_χ₀, ?_, ?_⟩
    · have hf_le : f.absNorm ≤ M_nm.absNorm := Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.1 hf_dvd) |>
        Nat.le_of_dvd (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 hM_nm_ne))
      have hM_norm : (M_nm.absNorm : ℝ) = (𝔪_S.absNorm : ℝ) * (𝔫.absNorm : ℝ) * (𝔪.absNorm : ℝ) := by
        have h1 : M_nm.absNorm = 𝔪_S.absNorm * (𝔫.absNorm * 𝔪.absNorm) := by
          change (𝔪_S * (𝔫 * 𝔪)).absNorm = _; rw [map_mul, map_mul, map_mul]
        rw [h1]; push_cast; ring
      calc (|NumberField.discr k| : ℝ) * (f.absNorm : ℝ)
          ≤ (|NumberField.discr k| : ℝ) * (M_nm.absNorm : ℝ) :=
            mul_le_mul_of_nonneg_left (Nat.cast_le.2 hf_le) (by positivity)
        _ = ((|NumberField.discr k| : ℝ) * (𝔪_S.absNorm : ℝ)) * (𝔫.absNorm : ℝ) * (𝔪.absNorm : ℝ) := by
            rw [hM_norm]; ring
        _ ≤ C₁ * (𝔫.absNorm : ℝ) * (𝔪.absNorm : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _))
              (Nat.cast_nonneg _)
    · intro 𝔞
      rw [hX_real 𝔪 𝔞]
      by_cases h𝔞 : 𝔞 = ⊥
      · subst h𝔞
        have hbot_ncop : (⊥ : Ideal (𝓞 k)) ⊔ (prodS * (𝔫 * 𝔪)) ≠ ⊤ := by
          rw [bot_sup_eq]
          intro htop
          exact hprodS_ne_top (top_unique (htop ▸ Ideal.mul_le_left))
        simp [X]
      · by_cases hcop : 𝔞 ⊔ (prodS * (𝔫 * 𝔪)) = ⊤
        · rw [ite_eq_left hcop]
          have hcop_n : 𝔞 ⊔ (prodS * 𝔫) = ⊤ :=
            top_unique (hcop ▸ sup_le_sup_left (Ideal.mul_mono_right Ideal.mul_le_left) 𝔞)
          have hcop_m : 𝔞 ⊔ (prodS * 𝔪) = ⊤ :=
            top_unique (hcop ▸ sup_le_sup_left (Ideal.mul_mono_right Ideal.mul_le_right) 𝔞)
          have hcop_M : 𝔞 ⊔ M_nm = ⊤ := by
            dsimp only [M_nm]
            have hcop_S : 𝔞 ⊔ 𝔪_S = ⊤ := (hcop_𝔪_S_iff h𝔞).2
              (top_unique (hcop ▸ sup_le_sup_left Ideal.mul_le_left 𝔞))
            have hcop_nm : 𝔞 ⊔ (𝔫 * 𝔪) = ⊤ :=
              top_unique (hcop ▸ sup_le_sup_left Ideal.mul_le_right 𝔞)
            exact Ideal.isCoprime_iff_sup_eq.1 ((Ideal.isCoprime_iff_sup_eq.2 hcop_S).mul_right
              (Ideal.isCoprime_iff_sup_eq.2 hcop_nm))
          have hχ₀_eq_nm : χ₀ 𝔞 = χ_nm 𝔞 := by
            rw [hχ₀_ind 𝔞, ite_eq_right (not_or.2 ⟨h𝔞, not_not.2 hcop_M⟩)]
          rw [hχ₀_eq_nm]
          dsimp only [X]
          rw [ite_eq_right (not_or.2 ⟨h𝔞, not_not.2 hcop_n⟩),
            ite_eq_right (not_or.2 ⟨h𝔞, not_not.2 hcop_m⟩), ← Finset.prod_mul_distrib]
          have h_prod_eval : χ_nm 𝔞 = ∏ w ∈ (idealOffSOfIdeal A.S 𝔞).support,
              ((New.hilbertSymbol w.1 a_nm (New.uniformizer w.1) : ℤ) : ℂ) ^
                (idealOffSOfIdeal A.S 𝔞 w).toNat := by
            rw [rayClassChar_eq_prod_S_and_offS A.S χ_nm h𝔞]
            have hS_one : (∏ v : A.S, χ_nm v.1.asIdeal ^
                ((UniqueFactorizationMonoid.normalizedFactors 𝔞).count v.1.asIdeal)) = 1 := by
              refine Finset.prod_eq_one fun v _ ↦ ?_
              have hc0 : (UniqueFactorizationMonoid.normalizedFactors 𝔞).count v.1.asIdeal = 0 := by
                rw [Multiset.count_eq_zero]
                intro hmem
                have h𝔞_le : 𝔞 ≤ v.1.asIdeal := Ideal.dvd_iff_le.1 (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hmem)
                have hprod_le : prodS ≤ v.1.asIdeal := by
                  rw [hprodS_eq, ← Ideal.dvd_iff_le]
                  exact Finset.dvd_prod_of_mem (fun w : New.FinPlace k ↦ w.asIdeal) v.2
                have hS_cop : 𝔞 ⊔ prodS = ⊤ := top_unique (hcop ▸ sup_le_sup_left Ideal.mul_le_left 𝔞)
                exact v.1.isPrime.ne_top (top_unique (hS_cop ▸ sup_le h𝔞_le hprod_le))
              rw [hc0, pow_zero]
            rw [hS_one, one_mul]
            refine Finset.prod_congr rfl fun w hw ↦ ?_
            rw [hχ_nm_prime w.1]
            have hndvd : ¬w.1.asIdeal ∣ M_nm := fun hdvd ↦ by
              have hcnt_ne : idealOffSOfIdeal A.S 𝔞 w ≠ 0 := Finsupp.mem_support_iff.1 hw
              rw [idealOffSOfIdeal_apply A.S h𝔞] at hcnt_ne
              have hmem : w.1.asIdeal ∈ UniqueFactorizationMonoid.normalizedFactors 𝔞 :=
                Multiset.count_ne_zero.1 (by exact_mod_cast hcnt_ne)
              have h𝔞_le : 𝔞 ≤ w.1.asIdeal := Ideal.dvd_iff_le.1 (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hmem)
              exact w.1.isPrime.ne_top (top_unique (hcop_M ▸ sup_le h𝔞_le (Ideal.dvd_iff_le.1 hdvd)))
            rw [ite_eq_right hndvd]
          rw [h_prod_eval]
          refine Finset.prod_congr rfl fun w _ ↦ ?_
          rw [← mul_pow]
          congr 1
          obtain ⟨c, hc⟩ := F.muRep_add (idealOffSOfIdeal A.S 𝔫) (idealOffSOfIdeal A.S 𝔪)
          have ha_eq : a_nm = c ^ 2 * (F.muRep (idealOffSOfIdeal A.S 𝔫) * F.muRep (idealOffSOfIdeal A.S 𝔪)) := by
            dsimp only [a_nm]; rw [sq, ← hc]; group
          rw [ha_eq, New.hilbertSymbol_mul_left, New.hilbertSymbol_sq_left, one_mul,
            New.hilbertSymbol_mul_left, Units.val_mul, Int.cast_mul]
        · rw [ite_eq_right hcop]
          have hor : 𝔞 ⊔ (prodS * 𝔫) ≠ ⊤ ∨ 𝔞 ⊔ (prodS * 𝔪) ≠ ⊤ := by
            by_contra hboth
            push Not at hboth
            obtain ⟨h1, h2⟩ := hboth
            have hS : 𝔞 ⊔ prodS = ⊤ := top_unique (h1 ▸ sup_le_sup_left Ideal.mul_le_left 𝔞)
            have hn : 𝔞 ⊔ 𝔫 = ⊤ := top_unique (h1 ▸ sup_le_sup_left Ideal.mul_le_right 𝔞)
            have hm : 𝔞 ⊔ 𝔪 = ⊤ := top_unique (h2 ▸ sup_le_sup_left Ideal.mul_le_right 𝔞)
            exact hcop (Ideal.isCoprime_iff_sup_eq.1 ((Ideal.isCoprime_iff_sup_eq.2 hS).mul_right
              ((Ideal.isCoprime_iff_sup_eq.2 hn).mul_right (Ideal.isCoprime_iff_sup_eq.2 hm))))
          rcases hor with h1 | h2
          · simp [X, h1]
          · simp [X, h2]
  · -- **Clause (2):** piece decomposition & theta fold for every admissible degree-one prime `δ`.
    intro δ hδ_pos hδ_4 hδ_prime hδ_cong hδ_notS ξ
    obtain ⟨hδ_max, hδ_span_ne⟩ := isMaximal_of_absNorm_prime hδ_prime
    have hδ_ne : δ ≠ 0 := Ideal.span_singleton_eq_bot.not.1 hδ_span_ne
    let δU : kˣ := Units.mk0 (δ : k) (fun h0 ↦ hδ_ne (Subtype.ext h0))
    let v_δ : New.FinPlace k := ⟨Ideal.span {δ}, hδ_max.isPrime, hδ_span_ne⟩
    have hv_δ_notS : v_δ ∉ A.S := fun hmem ↦ hδ_notS (Finset.mem_image.2 ⟨v_δ, hmem, rfl⟩)
    have h2_not_vδ : (2 : 𝓞 k) ∉ v_δ.asIdeal := fun h2 ↦ hv_δ_notS (A.two_mem v_δ h2)
    have hq_not_vδ : (q : 𝓞 k) ∉ v_δ.asIdeal := fun hq_in ↦ hv_δ_notS (hq_mem_S v_δ hq_in)
    have hcop_q_δ : Ideal.span {(q : 𝓞 k)} ⊔ v_δ.asIdeal = ⊤ :=
      sup_eq_top_of_maximal_not_le v_δ.isMaximal fun hle ↦ hq_not_vδ (hle (Ideal.subset_span rfl))
    have hcop_fq_δ : f_q ξ ⊔ v_δ.asIdeal = ⊤ :=
      top_unique (hcop_q_δ ▸ sup_le_sup_right (Ideal.dvd_iff_le.1 (hf_q_dvd ξ)) v_δ.asIdeal)
    have hcop_prodS_δ : prodS ⊔ v_δ.asIdeal = ⊤ := by
      refine sup_eq_top_of_maximal_not_le v_δ.isMaximal fun hle ↦ ?_
      rw [hprodS_eq] at hle
      obtain ⟨w, hwS, hw_dvd⟩ := (Ideal.IsPrime.prod_le v_δ.isPrime).1 hle
      have hweq : w = v_δ := IsDedekindDomain.HeightOneSpectrum.ext (w.isMaximal.eq_of_le v_δ.isPrime.ne_top hw_dvd)
      exact hv_δ_notS (hweq ▸ hwS)
    let η_quad := New.quadRayClassChar k hδ_pos hδ_4
    let η_full := DedekindZetaZeroFree.LargeSieve.RayOperations.mul (New.normRayClassChar k ξ) η_quad
    let η_prod := DedekindZetaZeroFree.LargeSieve.RayOperations.mul (ξ₀ ξ) η_quad
    have hmod_prod_ne : f_q ξ * Ideal.span {δ} ≠ ⊥ := mul_ne_zero (hf_q_ne ξ) hδ_span_ne
    have hmod_full_ne : Ideal.span {(q : 𝓞 k)} * Ideal.span {δ} ≠ ⊥ := mul_ne_zero hspan_q_ne hδ_span_ne
    have h_ind_full (I : Ideal (𝓞 k)) :
        η_full I = if I = ⊥ ∨ I ⊔ (Ideal.span {(q : 𝓞 k)} * Ideal.span {δ}) ≠ ⊤ then 0 else η_prod I := by
      by_cases hbad : I = ⊥ ∨ I ⊔ (Ideal.span {(q : 𝓞 k)} * Ideal.span {δ}) ≠ ⊤
      · rw [ite_eq_left hbad]
        exact (η_full.eq_zero_iff' I).2 hbad
      · rw [ite_eq_right hbad]
        push Not at hbad
        obtain ⟨hI, hcop_I⟩ := hbad
        have hcop_q : I ⊔ Ideal.span {(q : 𝓞 k)} = ⊤ :=
          top_unique (hcop_I ▸ sup_le_sup_left Ideal.mul_le_left I)
        change New.normRayClassChar k ξ I * η_quad I = ξ₀ ξ I * η_quad I
        rw [hξ₀_ind ξ I, ite_eq_right (not_or.2 ⟨hI, not_not.2 hcop_q⟩)]
    have h_exists_ns : ∃ α : 𝓞 k, α ≠ 0 ∧ (∀ φ : k →+* ℝ, 0 < φ (α : k)) ∧
        α - 1 ∈ Ideal.span {(q : 𝓞 k)} ∧ Ideal.span {α} ⊔ (Ideal.span {(q : 𝓞 k)} * v_δ.asIdeal) = ⊤ ∧
        η_quad (Ideal.span {α}) = -1 := by
      have _ : Field (𝓞 k ⧸ v_δ.asIdeal) := Ideal.Quotient.field v_δ.asIdeal
      have _ : Finite (𝓞 k ⧸ v_δ.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot v_δ.asIdeal hδ_span_ne
      let _ : Fintype (𝓞 k ⧸ v_δ.asIdeal) := Fintype.ofFinite _
      have hnot_inj : ¬Function.Injective (fun u : (𝓞 k ⧸ v_δ.asIdeal)ˣ ↦ u ^ 2) := fun hinj ↦ by
        have hneg1 : (-1 : (𝓞 k ⧸ v_δ.asIdeal)ˣ) = 1 := hinj (by simp)
        have h2zero : Ideal.Quotient.mk v_δ.asIdeal (2 : 𝓞 k) = 0 := by
          have h := congrArg Units.val hneg1
          simp only [Units.val_neg, Units.val_one] at h
          rw [map_ofNat]
          linear_combination -h
        exact h2_not_vδ (Ideal.Quotient.eq_zero_iff_mem.1 h2zero)
      have hnot_surj : ¬Function.Surjective (fun u : (𝓞 k ⧸ v_δ.asIdeal)ˣ ↦ u ^ 2) :=
        fun hsurj ↦ hnot_inj ((Finite.injective_iff_surjective).2 hsurj)
      rw [Function.Surjective] at hnot_surj
      push Not at hnot_surj
      obtain ⟨b_u, hb_ns⟩ := hnot_surj
      obtain ⟨b_int, hb_int⟩ := Ideal.Quotient.mk_surjective b_u.val
      have hcop_𝔪S_δ : 𝔪_S ⊔ v_δ.asIdeal = ⊤ :=
        (sup_comm _ _).trans ((hcop_𝔪_S_iff hδ_span_ne).2 ((sup_comm _ _).trans hcop_prodS_δ))
      obtain ⟨α, hα_pos, hα_S, hα_δ⟩ := exists_totPos_crt h𝔪_S_ne hδ_span_ne hcop_𝔪S_δ 1 b_int
      have hα_ne : α ≠ 0 := by
        obtain ⟨φ⟩ : Nonempty (k →+* ℝ) := ⟨NumberField.InfinitePlace.embedding_of_isReal
          (NumberField.IsTotallyReal.isReal (Classical.choice inferInstance))⟩
        intro h0; have := hα_pos φ; simp [h0] at this
      have hα_q : α - 1 ∈ Ideal.span {(q : 𝓞 k)} := by
        have hle : 𝔪_S ≤ Ideal.span {(q : 𝓞 k)} :=
          Ideal.mul_le_left.trans (Ideal.span_singleton_le_span_singleton.2 ⟨4, by ring⟩)
        exact hle hα_S
      have hα_not_vδ : α ∉ v_δ.asIdeal := fun hmem ↦ by
        have hb_mem : b_int ∈ v_δ.asIdeal := by
          have : b_int = α - (α - b_int) := by ring
          rw [this]; exact v_δ.asIdeal.sub_mem hmem hα_δ
        have hb0 : b_u.val = 0 := by rw [← hb_int]; exact Ideal.Quotient.eq_zero_iff_mem.2 hb_mem
        exact b_u.ne_zero hb0
      have hα_cop : Ideal.span {α} ⊔ (Ideal.span {(q : 𝓞 k)} * v_δ.asIdeal) = ⊤ := by
        have h1 : Ideal.span {α} ⊔ Ideal.span {(q : 𝓞 k)} = ⊤ := by
          rw [eq_top_iff]; intro x _; rw [← mul_one x, show (1 : 𝓞 k) = α - (α - 1) by ring]
          exact Ideal.mul_mem_left _ x (Submodule.sub_mem _ (Ideal.mem_sup_left (Ideal.subset_span rfl))
            (Ideal.mem_sup_right hα_q))
        have h2 : Ideal.span {α} ⊔ v_δ.asIdeal = ⊤ :=
          sup_eq_top_of_maximal_not_le v_δ.isMaximal fun hle ↦ hα_not_vδ (hle (Ideal.subset_span rfl))
        exact Ideal.isCoprime_iff_sup_eq.1 ((Ideal.isCoprime_iff_sup_eq.2 h1).mul_right
          (Ideal.isCoprime_iff_sup_eq.2 h2))
      let αU : kˣ := Units.mk0 (α : k) (fun h0 ↦ hα_ne (Subtype.ext h0))
      have hα_ns_loc : ¬IsSquare (algebraMap k (New.LocField v_δ) αU.val) := by
        rintro ⟨w, hw⟩
        have hw_v1 : Valued.v w = 1 := by
          have hsq : Valued.v (w * w) = 1 := by
            rw [← hw, New.v_algebraMap_eq_valuation]
            change v_δ.valuation k (algebraMap (𝓞 k) k α) = 1
            rw [v_δ.valuation_of_algebraMap]
            exact le_antisymm (v_δ.intValuation_le_one α)
              (not_lt.1 fun hlt ↦ hα_not_vδ ((v_δ.intValuation_lt_one_iff_mem α).1 hlt))
          rw [map_mul] at hsq
          rcases lt_trichotomy (Valued.v w) 1 with hlt | heq | hgt
          · exact ((mul_le_mul_of_nonneg_right hlt.le _root_.zero_le).trans_lt (by simpa using hlt)).ne hsq |>.elim
          · exact heq
          · exact (hgt.trans_le (by simpa using mul_le_mul_of_nonneg_right hgt.le _root_.zero_le)).ne' hsq |>.elim
        obtain ⟨y, hy_res⟩ := New.algebraMap_ResField_surjective v_δ (IsLocalRing.residue (New.LocInt v_δ) ⟨w, hw_v1.le⟩)
        have h_yw_lt : Valued.v (algebraMap k (New.LocField v_δ) (algebraMap (𝓞 k) k y) - w) < 1 := by
          have hy_mem : algebraMap k (New.LocField v_δ) (algebraMap (𝓞 k) k y) ∈ New.LocInt v_δ := by
            change Valued.v (algebraMap k (New.LocField v_δ) (algebraMap (𝓞 k) k y)) ≤ 1
            rw [New.v_algebraMap_eq_valuation, v_δ.valuation_of_algebraMap]; exact v_δ.intValuation_le_one y
          have hmem_max : (⟨algebraMap k (New.LocField v_δ) (algebraMap (𝓞 k) k y), hy_mem⟩ : New.LocInt v_δ) -
              ⟨w, hw_v1.le⟩ ∈ IsLocalRing.maximalIdeal (New.LocInt v_δ) := by
            rw [← IsLocalRing.residue_eq_zero_iff, map_sub, sub_eq_zero]; exact hy_res
          have h_nonu := (IsLocalRing.mem_maximalIdeal _).1 hmem_max
          have hle : Valued.v (algebraMap k (New.LocField v_δ) (algebraMap (𝓞 k) k y) - w) ≤ 1 := by
            refine (Valued.v.map_sub _ _).trans (max_le ?_ hw_v1.le)
            rw [New.v_algebraMap_eq_valuation, v_δ.valuation_of_algebraMap]; exact v_δ.intValuation_le_one y
          refine hle.lt_of_ne fun heq ↦ h_nonu ?_
          have hne : algebraMap k (New.LocField v_δ) (algebraMap (𝓞 k) k y) - w ≠ 0 :=
            fun h0 ↦ by rw [h0, map_zero] at heq; exact zero_ne_one heq
          have hinv_mem : (algebraMap k (New.LocField v_δ) (algebraMap (𝓞 k) k y) - w)⁻¹ ∈ New.LocInt v_δ :=
            (show Valued.v ((algebraMap k (New.LocField v_δ) (algebraMap (𝓞 k) k y) - w)⁻¹) ≤ 1 by
              rw [map_inv₀, heq, inv_one])
          exact isUnit_iff_exists_inv.2 ⟨⟨(algebraMap k (New.LocField v_δ) (algebraMap (𝓞 k) k y) - w)⁻¹,
            hinv_mem⟩, Subtype.ext (mul_inv_cancel₀ hne)⟩
        have hy_sq : y ^ 2 - α ∈ v_δ.asIdeal := by
          rw [← v_δ.intValuation_lt_one_iff_mem, ← v_δ.valuation_of_algebraMap (K := k),
            ← New.v_algebraMap_eq_valuation]
          have h1 : algebraMap k (New.LocField v_δ) (algebraMap (𝓞 k) k (y ^ 2 - α)) =
              (algebraMap k (New.LocField v_δ) (algebraMap (𝓞 k) k y) - w) *
                (algebraMap k (New.LocField v_δ) (algebraMap (𝓞 k) k y) + w) := by
            have hw' : w ^ 2 = algebraMap k (New.LocField v_δ) (algebraMap (𝓞 k) k α) := by
              rw [sq]; exact hw.symm
            rw [map_sub, map_pow, map_sub, map_pow]
            linear_combination hw'
          rw [h1, map_mul]
          have hle : Valued.v (algebraMap k (New.LocField v_δ) (algebraMap (𝓞 k) k y) + w) ≤ 1 := by
            refine (Valued.v.map_add _ _).trans (max_le ?_ hw_v1.le)
            rw [New.v_algebraMap_eq_valuation, v_δ.valuation_of_algebraMap]; exact v_δ.intValuation_le_one y
          exact (mul_le_mul_of_nonneg_left hle _root_.zero_le).trans_lt (by simpa using h_yw_lt)
        have hy_eq_b : (Ideal.Quotient.mk v_δ.asIdeal y) ^ 2 = b_u.val := by
          rw [← map_pow, ← hb_int, eq_comm, ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
          have h : b_int - y ^ 2 = -(α - b_int) - (y ^ 2 - α) := by ring
          rw [h]; exact v_δ.asIdeal.sub_mem (v_δ.asIdeal.neg_mem hα_δ) hy_sq
        have hy_not_v : y ∉ v_δ.asIdeal := fun hmem ↦ by
          have hb0 : b_u.val = 0 := by
            rw [← hy_eq_b, Ideal.Quotient.eq_zero_iff_mem.2 hmem, zero_pow two_ne_zero]
          exact b_u.ne_zero hb0
        have hy_cop : Ideal.span {y} ⊔ v_δ.asIdeal = ⊤ :=
          sup_eq_top_of_maximal_not_le v_δ.isMaximal fun hle ↦ hy_not_v (hle (Ideal.subset_span rfl))
        have h1_mem : (1 : 𝓞 k) ∈ Ideal.span {y} ⊔ v_δ.asIdeal := hy_cop.symm ▸ Submodule.mem_top
        rw [Submodule.mem_sup] at h1_mem
        obtain ⟨uy, huy, uv, huv, hy_sum⟩ := h1_mem
        obtain ⟨z_inv, rfl⟩ := Ideal.mem_span_singleton.1 huy
        have hy_unit : IsUnit (Ideal.Quotient.mk v_δ.asIdeal y) :=
          isUnit_iff_exists_inv.2 ⟨Ideal.Quotient.mk v_δ.asIdeal z_inv, by
            rw [← map_mul, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk v_δ.asIdeal), ← map_sub,
              Ideal.Quotient.eq_zero_iff_mem]
            have h : y * z_inv - 1 = -uv := by linear_combination hy_sum
            rw [h]; exact v_δ.asIdeal.neg_mem huv⟩
        exact hb_ns hy_unit.unit (Units.ext (by
          rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec]
          exact hy_eq_b))
      have hα_val_even : Even (v_δ.valuation k αU.val).log := by
        have h1 : v_δ.valuation k αU.val = 1 := by
          change v_δ.valuation k (algebraMap (𝓞 k) k α) = 1
          rw [v_δ.valuation_of_algebraMap]
          exact le_antisymm (v_δ.intValuation_le_one α)
            (not_lt.1 fun hlt ↦ hα_not_vδ ((v_δ.intValuation_lt_one_iff_mem α).1 hlt))
        rw [h1]; simp
      have hsym_vδ : New.hilbertSymbol v_δ αU (New.ideleAt v_δ (New.principalIdele (-δU))) = -1 := by
        have hδ_val : v_δ.valuation k (-δU : kˣ).val = WithZero.exp (-1 : ℤ) := by
          change v_δ.valuation k (-(δ : k)) = _
          rw [Valuation.map_neg]
          have hne : v_δ.valuation k (δ : k) ≠ 0 :=
            (Valuation.ne_zero_iff _).2 (fun h0 ↦ hδ_ne (Subtype.ext h0))
          have hlog := neg_log_valuation_eq_count v_δ hδ_ne
          have hcnt : (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {δ})).count v_δ.asIdeal = 1 := by
            change (UniqueFactorizationMonoid.normalizedFactors v_δ.asIdeal).count v_δ.asIdeal = 1
            rw [UniqueFactorizationMonoid.normalizedFactors_irreducible
              (Ideal.prime_of_isPrime v_δ.ne_bot v_δ.isPrime).irreducible,
              associated_iff_eq.1 (normalize_associated v_δ.asIdeal), Multiset.count_singleton]
            simp
          rw [hcnt] at hlog
          rw [← WithZero.exp_log hne, show (v_δ.valuation k (δ : k)).log = -1 by omega]
        let u : (New.LocField v_δ)ˣ := New.ideleAt v_δ (New.principalIdele (-δU)) * (New.uniformizer v_δ)⁻¹
        have hu_val : Valued.v u.val = 1 := by
          dsimp only [u]
          rw [Units.val_mul, map_mul, Units.val_inv_eq_inv_val, map_inv₀, New.v_uniformizer]
          change Valued.v (algebraMap k (New.LocField v_δ) (-δU : kˣ).val) * (WithZero.exp (-1 : ℤ))⁻¹ = 1
          rw [New.v_algebraMap_eq_valuation, hδ_val, mul_inv_cancel₀ WithZero.exp_ne_zero]
        have hsplit : New.ideleAt v_δ (New.principalIdele (-δU)) = New.uniformizer v_δ * u := by simp [u]
        have hu_sym : New.hilbertSymbol v_δ αU u = 1 :=
          New.hilbertSymbol_eq_one_of_even_valuation h2_not_vδ hα_val_even (by rw [hu_val]; simp)
        rw [hsplit, New.hilbertSymbol_mul_right, hu_sym, mul_one]
        rcases Int.units_eq_one_or (New.hilbertSymbol v_δ αU (New.uniformizer v_δ)) with h | h
        · exact absurd ((New.hilbertSymbol_uniformizer_eq_one_iff h2_not_vδ hα_val_even).1 h) hα_ns_loc
        · exact h
      have hprod := New.finprod_hilbertSymbol_eq_one (a := αU) hα_pos (-δU)
      have h_span_ne : Ideal.span {α} ≠ ⊥ := Ideal.span_singleton_eq_bot.not.2 hα_ne
      let suppα : Finset (New.FinPlace k) :=
        ((UniqueFactorizationMonoid.normalizedFactors (Ideal.span {α})).toFinset.preimage
          IsDedekindDomain.HeightOneSpectrum.asIdeal
          (IsDedekindDomain.HeightOneSpectrum.asIdeal_injective.injOn))
      have hvδ_not_supp : v_δ ∉ suppα := fun hmem ↦ by
        have hmem_nf : v_δ.asIdeal ∈ UniqueFactorizationMonoid.normalizedFactors (Ideal.span {α}) :=
          Multiset.mem_toFinset.1 (Finset.mem_preimage.1 hmem)
        exact hα_not_vδ ((Ideal.dvd_iff_le.1 (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hmem_nf))
          (Ideal.subset_span rfl))
      have h_off (v : New.FinPlace k) (hv : v ∉ insert v_δ suppα) :
          New.hilbertSymbol v αU (New.ideleAt v (New.principalIdele (-δU))) = 1 := by
        rw [Finset.mem_insert] at hv; push Not at hv
        obtain ⟨hvvδ, hv_not_supp⟩ := hv
        by_cases hvS : v ∈ A.S
        · exact New.hilbertSymbol_eq_one_of_isSquare_loc
            (isSquare_loc_of_sub_one_mem_SMod (q := q) (hprodS_eq ▸ hα_S) hvS)
        · have h2v : (2 : 𝓞 k) ∉ v.asIdeal := fun h2 ↦ hvS (A.two_mem v h2)
          have hcnt0 : (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {α})).count v.asIdeal = 0 :=
            Multiset.count_eq_zero.2 fun hm ↦ hv_not_supp (Finset.mem_preimage.2 (Multiset.mem_toFinset.2 hm))
          have hα_v1 : v.valuation k αU.val = 1 := by
            have hne : v.valuation k (α : k) ≠ 0 := (Valuation.ne_zero_iff _).2 (fun h0 ↦ hα_ne (Subtype.ext h0))
            have hlog := neg_log_valuation_eq_count v hα_ne
            rw [hcnt0] at hlog
            change v.valuation k (α : k) = 1
            rw [← WithZero.exp_log hne, show (v.valuation k (α : k)).log = 0 by omega, WithZero.exp_zero]
          have hδ_not_v : δ ∉ v.asIdeal := fun hmem ↦ by
            have hle : v_δ.asIdeal ≤ v.asIdeal := (Ideal.span_singleton_le_iff_mem _).2 hmem
            exact hvvδ (IsDedekindDomain.HeightOneSpectrum.ext ((v_δ.isMaximal.eq_of_le v.isPrime.ne_top hle).symm))
          have hδ_v1 : Valued.v ((New.ideleAt v (New.principalIdele (-δU))).val) = 1 := by
            change Valued.v (algebraMap k (New.LocField v) (-(δ : k))) = 1
            rw [New.v_algebraMap_eq_valuation, Valuation.map_neg]
            change v.valuation k (algebraMap (𝓞 k) k δ) = 1
            rw [v.valuation_of_algebraMap]
            exact le_antisymm (v.intValuation_le_one δ)
              (not_lt.1 fun hlt ↦ hδ_not_v ((v.intValuation_lt_one_iff_mem δ).1 hlt))
          exact New.hilbertSymbol_eq_one_of_even_valuation h2v (by rw [hα_v1]; simp) (by rw [hδ_v1]; simp)
      have hsub_ins : Function.mulSupport (fun v : New.FinPlace k ↦
          New.hilbertSymbol v αU (New.ideleAt v (New.principalIdele (-δU)))) ⊆
          ((insert v_δ suppα : Finset (New.FinPlace k)) : Set (New.FinPlace k)) := by
        intro v hv; by_contra hnot; exact hv (h_off v hnot)
      rw [finprod_eq_prod_of_mulSupport_subset _ hsub_ins, Finset.prod_insert hvδ_not_supp, hsym_vδ] at hprod
      have hprod_neg : ∏ v ∈ suppα, New.hilbertSymbol v αU (New.ideleAt v (New.principalIdele (-δU))) = -1 := by
        have h := congrArg (-1 * ·) hprod
        simpa [← mul_assoc] using h
      have hη_eq : η_quad (Ideal.span {α}) =
          ((∏ v ∈ suppα, New.hilbertSymbol v αU (New.ideleAt v (New.principalIdele (-δU))) : ℤˣ) : ℂ) := by
        have h_prod_α : (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {α})).prod = Ideal.span {α} :=
          associated_iff_eq.1 (UniqueFactorizationMonoid.prod_normalizedFactors h_span_ne)
        let ηHom : Ideal (𝓞 k) →* ℂ :=
          { toFun := η_quad
            map_one' := by rw [Ideal.one_eq_top]; exact η_quad.map_top'
            map_mul' := η_quad.map_mul' }
        have h1 : η_quad (Ideal.span {α}) =
            ∏ v ∈ suppα, (η_quad v.asIdeal) ^ ((UniqueFactorizationMonoid.normalizedFactors (Ideal.span {α})).count v.asIdeal) := by
          conv_lhs => rw [← h_prod_α]
          change ηHom (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {α})).prod = _
          rw [map_multiset_prod, Finset.prod_multiset_map_count]
          have h_img : suppα.image IsDedekindDomain.HeightOneSpectrum.asIdeal =
              (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {α})).toFinset := by
            ext P; simp only [Finset.mem_image, suppα, Finset.mem_preimage]
            constructor
            · rintro ⟨v, hv, rfl⟩; exact hv
            · intro hP
              have hPp := UniqueFactorizationMonoid.prime_of_normalized_factor P (Multiset.mem_toFinset.1 hP)
              exact ⟨⟨P, Ideal.isPrime_of_prime hPp, hPp.ne_zero⟩, hP, rfl⟩
          rw [← h_img, Finset.prod_image (fun v₁ _ v₂ _ h ↦ IsDedekindDomain.HeightOneSpectrum.asIdeal_injective h)]
          rfl
        rw [h1]
        rw [show ((∏ v ∈ suppα, _ : ℤˣ) : ℂ) =
            ∏ v ∈ suppα, ((New.hilbertSymbol v αU (New.ideleAt v (New.principalIdele (-δU))) : ℤ) : ℂ) by
          rw [show ((∏ v ∈ suppα, _ : ℤˣ) : ℂ) =
              (Int.castRingHom ℂ) ((Units.coeHom ℤ) (∏ v ∈ suppα, _)) from rfl, map_prod, map_prod]; rfl]
        refine Finset.prod_congr rfl fun v hv ↦ ?_
        have hvvδ : v ≠ v_δ := fun heq ↦ hvδ_not_supp (heq ▸ hv)
        have hδ_not_v : δ ∉ v.asIdeal := fun hmem ↦
          hvvδ (IsDedekindDomain.HeightOneSpectrum.ext
            ((v_δ.isMaximal.eq_of_le v.isPrime.ne_top ((Ideal.span_singleton_le_iff_mem _).2 hmem)).symm))
        have hα_in_v : α ∈ v.asIdeal :=
          (Ideal.dvd_iff_le.1 (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors
            (Multiset.mem_toFinset.1 (Finset.mem_preimage.1 hv)))) (Ideal.subset_span rfl)
        have hv_notS : v ∉ A.S := fun hvS ↦ by
          have hsub : α - 1 ∈ v.asIdeal := by
            have hle : 𝔪_S ≤ v.asIdeal := Ideal.mul_le_right.trans
              (by rw [hprodS_eq, ← Ideal.dvd_iff_le]; exact Finset.dvd_prod_of_mem (fun w : New.FinPlace k ↦ w.asIdeal) hvS)
            exact hle hα_S
          have h1v : (1 : 𝓞 k) ∈ v.asIdeal := by
            rw [show (1 : 𝓞 k) = α - (α - 1) by ring]; exact v.asIdeal.sub_mem hα_in_v hsub
          exact v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1v isUnit_one)
        have h2v : (2 : 𝓞 k) ∉ v.asIdeal := fun h2 ↦ hv_notS (A.two_mem v h2)
        rw [New.quadRayClassChar_apply_prime k hδ_pos hδ_4 v, quadCharPrime_eq_hilbertSymbol hδ_ne hδ_4 h2v hδ_not_v,
          New.hilbertSymbol_symm]
        set m : ℕ := (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {α})).count v.asIdeal
        have hδ_even : Even (v.valuation k (-δU : kˣ).val).log := by
          have h1 : v.valuation k (-δU : kˣ).val = 1 := by
            change v.valuation k (-(δ : k)) = 1
            rw [Valuation.map_neg]
            change v.valuation k (algebraMap (𝓞 k) k δ) = 1
            rw [v.valuation_of_algebraMap]
            exact le_antisymm (v.intValuation_le_one δ)
              (not_lt.1 fun hlt ↦ hδ_not_v ((v.intValuation_lt_one_iff_mem δ).1 hlt))
          rw [h1]; simp
        let u : (New.LocField v)ˣ := New.ideleAt v (New.principalIdele αU) * (New.uniformizer v ^ m)⁻¹
        have hu_val : Valued.v u.val = 1 := by
          dsimp only [u]
          have hne : v.valuation k (α : k) ≠ 0 := (Valuation.ne_zero_iff _).2 (fun h0 ↦ hα_ne (Subtype.ext h0))
          rw [Units.val_mul, map_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, map_inv₀,
            map_pow, New.v_uniformizer]
          change Valued.v (algebraMap k (New.LocField v) (α : k)) * (WithZero.exp (-1 : ℤ) ^ m)⁻¹ = 1
          rw [New.v_algebraMap_eq_valuation, ← WithZero.exp_log hne, ← WithZero.exp_nsmul,
            ← WithZero.exp_neg, ← WithZero.exp_add]
          have hlog := neg_log_valuation_eq_count v hα_ne
          simp only [nsmul_eq_mul, mul_neg_one, neg_neg]
          rw [show (v.valuation k (α : k)).log + (m : ℤ) = 0 by omega, WithZero.exp_zero]
        have hsplit : New.ideleAt v (New.principalIdele αU) = New.uniformizer v ^ m * u := by
          dsimp only [u]; rw [mul_comm (New.uniformizer v ^ m), mul_assoc, inv_mul_cancel, mul_one]
        have hpow : New.hilbertSymbol v (-δU) (New.uniformizer v ^ m) =
            New.hilbertSymbol v (-δU) (New.uniformizer v) ^ m := by
          let φ : (New.LocField v)ˣ →* ℤˣ :=
            { toFun := fun x ↦ New.hilbertSymbol v (-δU) x
              map_one' := New.hilbertSymbol_one_right v (-δU)
              map_mul' := fun x₁ x₂ ↦ New.hilbertSymbol_mul_right v (-δU) x₁ x₂ }
          exact φ.map_pow (New.uniformizer v) m
        have hu_sym : New.hilbertSymbol v (-δU) u = 1 :=
          New.hilbertSymbol_eq_one_of_even_valuation h2v hδ_even (by rw [hu_val]; simp)
        rw [hsplit, New.hilbertSymbol_mul_right, hpow, hu_sym, mul_one,
          Units.val_pow_eq_pow_val, Int.cast_pow]
      refine ⟨α, hα_ne, hα_pos, hα_q, hα_cop, ?_⟩
      rw [hη_eq, hprod_neg]; simp
    -- From `h_exists_ns`, deduce `¬η_full.IsPrincipal`, `¬η_prod.IsPrincipal`, and `η_prod.IsPrimitive`!
    obtain ⟨α_ns, hα_ns_ne, hα_ns_pos, hα_ns_q, hα_ns_cop, hα_ns_val⟩ := h_exists_ns
    have hη_full_ns : η_full (Ideal.span {α_ns}) = -1 := by
      change New.normRayClassChar k ξ (Ideal.span {α_ns}) * η_quad (Ideal.span {α_ns}) = -1
      rw [(New.normRayClassChar k ξ).map_span' α_ns hα_ns_ne hα_ns_q hα_ns_pos, one_mul, hα_ns_val]
    have hη_full_np : ¬η_full.IsPrincipal := fun hprin ↦ by
      have h1 := hprin (Ideal.span {α_ns}) (Ideal.span_singleton_eq_bot.not.2 hα_ns_ne) hα_ns_cop
      rw [hη_full_ns] at h1; norm_num at h1
    have hη_prod_np : ¬η_prod.IsPrincipal := fun hprin ↦ by
      have hcop_prod : Ideal.span {α_ns} ⊔ (f_q ξ * v_δ.asIdeal) = ⊤ :=
        top_unique (hα_ns_cop ▸ sup_le_sup_left (Ideal.mul_mono_left (Ideal.dvd_iff_le.1 (hf_q_dvd ξ))) _)
      have h1 := hprin (Ideal.span {α_ns}) (Ideal.span_singleton_eq_bot.not.2 hα_ns_ne) hcop_prod
      have h2 := h_ind_full (Ideal.span {α_ns})
      rw [ite_eq_right (not_or.2 ⟨Ideal.span_singleton_eq_bot.not.2 hα_ns_ne, not_not.2 hα_ns_cop⟩)] at h2
      rw [hη_full_ns, h1] at h2; norm_num at h2
    have hη_prod_prim : η_prod.IsPrimitive := by
      intro g hg_gt
      have hg_dvd : g ∣ f_q ξ * v_δ.asIdeal := Ideal.dvd_iff_le.2 hg_gt.le
      by_cases hv_dvd : v_δ.asIdeal ∣ g
      · -- `v_δ ∣ g`, so `g = g_q * v_δ` with `f_q ξ < g_q`. Use `hξ₀_prim ξ g_q` + CRT!
        obtain ⟨g_q, hg_eq⟩ := hv_dvd
        have hgq_dvd : g_q ∣ f_q ξ := by
          have h1 : v_δ.asIdeal * g_q ∣ v_δ.asIdeal * f_q ξ := by
            rw [← hg_eq, mul_comm v_δ.asIdeal]; exact hg_dvd
          obtain ⟨c, hc⟩ := h1
          exact ⟨c, mul_left_cancel₀ (by rwa [Ideal.zero_eq_bot] : v_δ.asIdeal ≠ 0) (by rw [hc, mul_assoc])⟩
        have hfq_lt : f_q ξ < g_q := lt_of_le_of_ne (Ideal.dvd_iff_le.1 hgq_dvd) fun heq ↦
          hg_gt.ne (by rw [hg_eq, ← heq, mul_comm])
        obtain ⟨α₀, hα₀_ne, hα₀_gq, hα₀_pos, hα₀_cop, hα₀_ne1⟩ := hξ₀_prim ξ g_q hfq_lt
        obtain ⟨α, hα_pos, hα_fq, hα_δ⟩ := exists_totPos_crt (hf_q_ne ξ) hδ_span_ne hcop_fq_δ α₀ 1
        have hα_ne : α ≠ 0 := by
          obtain ⟨φ⟩ : Nonempty (k →+* ℝ) := ⟨NumberField.InfinitePlace.embedding_of_isReal
            (NumberField.IsTotallyReal.isReal (Classical.choice inferInstance))⟩
          intro h0; have := hα_pos φ; simp [h0] at this
        have hα_cop_fq : Ideal.span {α} ⊔ f_q ξ = ⊤ := by
          rw [eq_top_iff]; intro x _
          have hx : x ∈ Ideal.span {α₀} ⊔ f_q ξ := hα₀_cop.symm ▸ Submodule.mem_top
          rw [Submodule.mem_sup] at hx
          obtain ⟨a1, ha1, a2, ha2, rfl⟩ := hx
          obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.1 ha1
          have hsp : α₀ * r + a2 = α * r + (a2 - (α - α₀) * r) := by ring
          rw [hsp]
          exact Submodule.add_mem _ (Ideal.mem_sup_left (Ideal.mem_span_singleton.2 ⟨r, rfl⟩))
            (Ideal.mem_sup_right ((f_q ξ).sub_mem ha2 ((f_q ξ).mul_mem_right r hα_fq)))
        have hα_cop_δ : Ideal.span {α} ⊔ v_δ.asIdeal = ⊤ := by
          rw [eq_top_iff]; intro x _; rw [← mul_one x, show (1 : 𝓞 k) = α - (α - 1) by ring]
          exact Ideal.mul_mem_left _ x (Submodule.sub_mem _ (Ideal.mem_sup_left (Ideal.subset_span rfl))
            (Ideal.mem_sup_right hα_δ))
        have hα_cop_prod : Ideal.span {α} ⊔ (f_q ξ * v_δ.asIdeal) = ⊤ :=
          Ideal.isCoprime_iff_sup_eq.1 ((Ideal.isCoprime_iff_sup_eq.2 hα_cop_fq).mul_right
            (Ideal.isCoprime_iff_sup_eq.2 hα_cop_δ))
        have hα_mem_g : α - 1 ∈ g := by
          have h1 : α - 1 ∈ g_q := by
            have hsp : α - 1 = (α - α₀) + (α₀ - 1) := by ring
            rw [hsp]; exact g_q.add_mem (hfq_lt.le hα_fq) hα₀_gq
          have hcop_gq_δ : g_q ⊔ v_δ.asIdeal = ⊤ := top_unique (hcop_fq_δ ▸ sup_le_sup_right hfq_lt.le _)
          have h1_mem : (1 : 𝓞 k) ∈ g_q ⊔ v_δ.asIdeal := hcop_gq_δ.symm ▸ Submodule.mem_top
          rw [Submodule.mem_sup] at h1_mem
          obtain ⟨r1, hr1, r2, hr2, hr12⟩ := h1_mem
          rw [hg_eq]
          have hsp : α - 1 = (α - 1) * r1 + r2 * (α - 1) := by
            calc α - 1 = (α - 1) * (r1 + r2) := by rw [hr12, mul_one]
              _ = _ := by ring
          rw [hsp]
          exact (v_δ.asIdeal * g_q).add_mem (Ideal.mul_mem_mul hα_δ hr1) (Ideal.mul_mem_mul hr2 h1)
        -- Show `ξ₀ ξ (Ideal.span {α}) = ξ₀ ξ (Ideal.span {α₀})` via an inverse `β ≡ α₀⁻¹ (mod f_q ξ)`!
        have hξ₀_eq : ξ₀ ξ (Ideal.span {α}) = ξ₀ ξ (Ideal.span {α₀}) := by
          have h1 : (1 : 𝓞 k) ∈ Ideal.span {α₀} ⊔ f_q ξ := hα₀_cop.symm ▸ Submodule.mem_top
          rw [Submodule.mem_sup] at h1
          obtain ⟨u1, hu1, u2, hu2, hu_sum⟩ := h1
          obtain ⟨β₀, rfl⟩ := Ideal.mem_span_singleton.1 hu1
          obtain ⟨β, hβ_pos, hβ_fq, -⟩ := exists_totPos_crt (hf_q_ne ξ) hδ_span_ne hcop_fq_δ β₀ 1
          have hβ_ne : β ≠ 0 := by
            obtain ⟨φ⟩ : Nonempty (k →+* ℝ) := ⟨NumberField.InfinitePlace.embedding_of_isReal
              (NumberField.IsTotallyReal.isReal (Classical.choice inferInstance))⟩
            intro h0; have := hβ_pos φ; simp [h0] at this
          have hβα₀ : β * α₀ - 1 ∈ f_q ξ := by
            have hsp : β * α₀ - 1 = (β - β₀) * α₀ + (-u2) := by linear_combination hu_sum
            rw [hsp]; exact (f_q ξ).add_mem ((f_q ξ).mul_mem_right _ hβ_fq) ((f_q ξ).neg_mem hu2)
          have hβα : β * α - 1 ∈ f_q ξ := by
            have hsp : β * α - 1 = β * (α - α₀) + (β * α₀ - 1) := by ring
            rw [hsp]; exact (f_q ξ).add_mem ((f_q ξ).mul_mem_left _ hα_fq) hβα₀
          have h1a : ξ₀ ξ (Ideal.span {β * α}) = 1 :=
            (ξ₀ ξ).map_span' _ (mul_ne_zero hβ_ne hα_ne) hβα
              (fun φ ↦ by rw [show ((β * α : 𝓞 k) : k) = (β : k) * (α : k) from rfl, map_mul]; exact mul_pos (hβ_pos φ) (hα_pos φ))
          have h1b : ξ₀ ξ (Ideal.span {β * α₀}) = 1 :=
            (ξ₀ ξ).map_span' _ (mul_ne_zero hβ_ne hα₀_ne) hβα₀
              (fun φ ↦ by rw [show ((β * α₀ : 𝓞 k) : k) = (β : k) * (α₀ : k) from rfl, map_mul]; exact mul_pos (hβ_pos φ) (hα₀_pos φ))
          rw [← Ideal.span_singleton_mul_span_singleton, (ξ₀ ξ).map_mul'] at h1a h1b
          have hβ_char_ne : ξ₀ ξ (Ideal.span {β}) ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at h1a; exact zero_ne_one h1a
          exact mul_left_cancel₀ hβ_char_ne (h1a.trans h1b.symm)
        refine ⟨α, hα_ne, hα_mem_g, hα_pos, hα_cop_prod, ?_⟩
        change ξ₀ ξ (Ideal.span {α}) * η_quad (Ideal.span {α}) ≠ 1
        rw [hξ₀_eq, η_quad.map_span' α hα_ne hα_δ hα_pos, mul_one]
        exact hα₀_ne1
      · -- `¬v_δ ∣ g`, so `g ∣ f_q ξ` (hence `Ideal.span {q} ≤ g`), and `α_ns` witnesses `η_prod (span {α_ns}) = -1 ≠ 1`!
        have hg_dvd_fq : g ∣ f_q ξ := by
          have hcop_g_δ : IsCoprime g v_δ.asIdeal := by
            rw [Ideal.isCoprime_iff_sup_eq]
            exact sup_eq_top_of_maximal_not_le v_δ.isMaximal fun hle ↦ hv_dvd (Ideal.dvd_iff_le.2 hle)
          exact hcop_g_δ.dvd_of_dvd_mul_right hg_dvd
        have hq_le_g : Ideal.span {(q : 𝓞 k)} ≤ g :=
          (Ideal.dvd_iff_le.1 (hf_q_dvd ξ)).trans (Ideal.dvd_iff_le.1 hg_dvd_fq)
        have hcop_prod : Ideal.span {α_ns} ⊔ (f_q ξ * v_δ.asIdeal) = ⊤ :=
          top_unique (hα_ns_cop ▸ sup_le_sup_left (Ideal.mul_mono_left (Ideal.dvd_iff_le.1 (hf_q_dvd ξ))) _)
        refine ⟨α_ns, hα_ns_ne, hq_le_g hα_ns_q, hα_ns_pos, hcop_prod, ?_⟩
        have h2 := h_ind_full (Ideal.span {α_ns})
        rw [ite_eq_right (not_or.2 ⟨Ideal.span_singleton_eq_bot.not.2 hα_ns_ne, not_not.2 hα_ns_cop⟩),
          hη_full_ns] at h2
        rw [← h2]; norm_num
    -- Step 2b: Apply `hFold` to `η_prod` and build the piece `i = (ξ, ϑ_δ, [v_δ], sign_S, a_vec)`.
    obtain ⟨a_η, L_η, ha_η_len, -, hFold_η⟩ := hFold (f_q ξ * Ideal.span {δ}) hmod_prod_ne η_prod hη_prod_prim hη_prod_np
    let u_δ : kˣ := (-δU) * (F.muRep (New.singlePlace v_δ hv_δ_notS))⁻¹
    have hu_δ_even (w : New.FinPlace k) (hw : w ∉ A.S) : Even (w.valuation k u_δ.val).log := by
      have hne1 : w.valuation k (-δU : kˣ).val ≠ 0 := (Valuation.ne_zero_iff _).2 (-δU).ne_zero
      have hne2 : w.valuation k (F.muRep (New.singlePlace v_δ hv_δ_notS)).val ≠ 0 :=
        (Valuation.ne_zero_iff _).2 (F.muRep _).ne_zero
      have hu_val : u_δ.val = (-δU : kˣ).val * ((F.muRep (New.singlePlace v_δ hv_δ_notS)).val)⁻¹ := by
        dsimp only [u_δ]; rw [Units.val_mul, Units.val_inv_eq_inv_val]
      rw [hu_val, map_mul, map_inv₀, WithZero.log_mul hne1 (inv_ne_zero hne2), WithZero.log_inv]
      have hpar := F.muRep_val_parity (New.singlePlace v_δ hv_δ_notS) w hw
      by_cases hwv : w = v_δ
      · subst hwv
        have hδ_log : (v_δ.valuation k (-δU : kˣ).val).log = -1 := by
          change (v_δ.valuation k (-(δ : k))).log = -1
          rw [Valuation.map_neg]
          have hlog := neg_log_valuation_eq_count v_δ hδ_ne
          have hcnt : (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {δ})).count v_δ.asIdeal = 1 := by
            change (UniqueFactorizationMonoid.normalizedFactors v_δ.asIdeal).count v_δ.asIdeal = 1
            rw [UniqueFactorizationMonoid.normalizedFactors_irreducible
              (Ideal.prime_of_isPrime v_δ.ne_bot v_δ.isPrime).irreducible,
              associated_iff_eq.1 (normalize_associated v_δ.asIdeal), Multiset.count_singleton]; simp
          omega
        have hs1 : New.singlePlace v_δ hv_δ_notS ⟨v_δ, hv_δ_notS⟩ = 1 := Finsupp.single_eq_same
        rw [hs1] at hpar
        obtain ⟨t, ht⟩ := hpar
        rw [hδ_log]
        exact ⟨t, by omega⟩
      · have hδ_not_w : δ ∉ w.asIdeal := fun hmem ↦
          hwv (IsDedekindDomain.HeightOneSpectrum.ext
            ((v_δ.isMaximal.eq_of_le w.isPrime.ne_top ((Ideal.span_singleton_le_iff_mem _).2 hmem)).symm))
        have hδ_log : (w.valuation k (-δU : kˣ).val).log = 0 := by
          have h1 : w.valuation k (-δU : kˣ).val = 1 := by
            change w.valuation k (-(δ : k)) = 1
            rw [Valuation.map_neg]
            change w.valuation k (algebraMap (𝓞 k) k δ) = 1
            rw [w.valuation_of_algebraMap]
            exact le_antisymm (w.intValuation_le_one δ)
              (not_lt.1 fun hlt ↦ hδ_not_w ((w.intValuation_lt_one_iff_mem δ).1 hlt))
          rw [h1]; simp
        have hne_sub : (⟨w, hw⟩ : {v : New.FinPlace k // v ∉ A.S}) ≠ ⟨v_δ, hv_δ_notS⟩ :=
          fun h ↦ hwv (congrArg Subtype.val h)
        have hs0 : New.singlePlace v_δ hv_δ_notS ⟨w, hw⟩ = 0 := Finsupp.single_eq_of_ne hne_sub
        rw [hs0, sub_zero] at hpar
        obtain ⟨t, ht⟩ := hpar
        rw [hδ_log]
        exact ⟨t, by omega⟩
    obtain ⟨ϑ_δ, hϑ_prime, -⟩ := exists_rayClassChar_of_hilbertSymbol A h𝔪_S_ne
      (by rw [← hprodS_eq]) (a := u_δ) (fun w hw hodd ↦ absurd (hu_δ_even w hw) (Int.not_even_iff_odd.2 hodd))
    let sign_S : A.S → ℤˣ := fun v ↦ if New.quadCharPrime k δ v.1 = 1 then 1 else -1
    have hsign_S_eq (v : A.S) : η_quad v.1.asIdeal = ((sign_S v : ℤ) : ℂ) := by
      rw [New.quadRayClassChar_apply_prime k hδ_pos hδ_4 v.1]
      have hδ_not_v : δ ∉ v.1.asIdeal := fun hmem ↦
        hv_δ_notS ((IsDedekindDomain.HeightOneSpectrum.ext
          (v_δ.isMaximal.eq_of_le v.1.isPrime.ne_top ((Ideal.span_singleton_le_iff_mem _).2 hmem))) ▸ v.2)
      have h1 : New.quadCharPrime k δ v.1 = 1 ∨ New.quadCharPrime k δ v.1 = -1 := by
        dsimp only [New.quadCharPrime]
        rw [ite_eq_right hδ_not_v, dite_eq_left hδ_4]
        split_ifs
        · exact Or.inl rfl
        · exact Or.inr rfl
      dsimp only [sign_S]
      rcases h1 with h | h <;> rw [h]
      · simp
      · simp [show (-1 : ℂ) ≠ 1 by norm_num]
    let a_vec : Fin (Module.finrank ℚ k) → Fin 2 := fun j ↦ a_η[j.1]'(by omega)
    have ha_vec_eq : a_list (ξ, ϑ_δ, F.classProj (New.singlePlace v_δ hv_δ_notS), sign_S, a_vec) = a_η := by
      dsimp only [a_list, a_vec]
      refine List.ext_getElem (by simp [ha_η_len]) fun j hj₁ hj₂ ↦ by simp
    let i_piece : ι := (ξ, ϑ_δ, F.classProj (New.singlePlace v_δ hv_δ_notS), sign_S, a_vec)
    refine ⟨i_piece, η_prod, L_η, (|NumberField.discr k| : ℝ) * ((f_q ξ * Ideal.span {δ}).absNorm : ℝ),
      ha_vec_eq ▸ hFold_η, ?_, ?_, ?_⟩
    · -- Conductor bound `D ≤ C₀ * (Ideal.span {δ}).absNorm`.
      have hfq_le : (f_q ξ).absNorm ≤ q ^ Module.finrank ℚ k := by
        have h1 : (f_q ξ).absNorm ≤ (Ideal.span {(q : 𝓞 k)}).absNorm :=
          Nat.le_of_dvd (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 hspan_q_ne))
            (Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.1 (hf_q_dvd ξ)))
        rw [Ideal.absNorm_span_singleton, Algebra.norm_natCast, NumberField.RingOfIntegers.rank k] at h1
        simpa using h1
      rw [map_mul, Nat.cast_mul, ← mul_assoc]
      calc ((|NumberField.discr k| : ℝ) * ((f_q ξ).absNorm : ℝ)) * ((Ideal.span {δ}).absNorm : ℝ)
          ≤ ((|NumberField.discr k| : ℝ) * (q : ℝ) ^ Module.finrank ℚ k) * ((Ideal.span {δ}).absNorm : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (by exact_mod_cast hfq_le) (by positivity))
              (Nat.cast_nonneg _)
        _ ≤ C₀ * ((Ideal.span {δ}).absNorm : ℝ) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)
    · -- Piece identity `∀ 𝔫, η_prod 𝔫 = α_coeff i_piece 𝔫 * X 𝔫 (Ideal.span {δ})`.
      intro 𝔫
      by_cases h𝔫 : 𝔫 = ⊥
      · subst h𝔫
        simp [α_coeff, (η_prod.eq_zero_iff' ⊥).2 (Or.inl rfl)]
      · by_cases hδ_dvd_n : v_δ.asIdeal ∣ 𝔫
        · -- Both sides are `0` when `v_δ ∣ 𝔫`!
          have h1 : η_prod 𝔫 = 0 := (η_prod.eq_zero_iff' 𝔫).2 (Or.inr fun htop ↦
            v_δ.isPrime.ne_top (top_unique (htop ▸ sup_le (Ideal.dvd_iff_le.1 hδ_dvd_n) Ideal.mul_le_right)))
          have h2 : X 𝔫 (Ideal.span {δ}) = 0 := by
            dsimp only [X]
            rw [ite_eq_left (Or.inr fun (htop : Ideal.span {δ} ⊔ (prodS * 𝔫) = ⊤) ↦
              v_δ.isPrime.ne_top (top_unique (htop ▸ sup_le le_rfl (Ideal.mul_le_right.trans (Ideal.dvd_iff_le.1 hδ_dvd_n)))))]
          rw [h1, h2, mul_zero]
        · -- `v_δ ∤ 𝔫`, so `v_δ ⊔ (prodS * 𝔫) = ⊤` and Lemma R (`F.reciprocity_prime`) gives exact equality!
          have hcop_δ_n : Ideal.span {δ} ⊔ 𝔫 = ⊤ :=
            (sup_comm _ _).trans (sup_eq_top_of_maximal_not_le v_δ.isMaximal fun hle ↦ hδ_dvd_n (Ideal.dvd_iff_le.2 hle))
          have hcop_δ_prodn : Ideal.span {δ} ⊔ (prodS * 𝔫) = ⊤ :=
            Ideal.isCoprime_iff_sup_eq.1 ((Ideal.isCoprime_iff_sup_eq.2 ((sup_comm _ _).trans hcop_prodS_δ)).mul_right
              (Ideal.isCoprime_iff_sup_eq.2 hcop_δ_n))
          have hX_val : X 𝔫 (Ideal.span {δ}) =
              ((New.hilbertSymbol v_δ (F.muRep (idealOffSOfIdeal A.S 𝔫)) (New.uniformizer v_δ) : ℤ) : ℂ) := by
            dsimp only [X]
            rw [ite_eq_right (not_or.2 ⟨hδ_span_ne, not_not.2 hcop_δ_prodn⟩)]
            have h_sp : idealOffSOfIdeal A.S (Ideal.span {δ}) = New.singlePlace v_δ hv_δ_notS :=
              idealOffSOfIdeal_prime A.S hv_δ_notS
            rw [h_sp, New.singlePlace, Finsupp.support_single (a := (⟨v_δ, hv_δ_notS⟩ : {w : New.FinPlace k // w ∉ A.S})) one_ne_zero,
              Finset.prod_singleton, Finsupp.single_eq_same]
            simp
          have h_n_vδ_zero : idealOffSOfIdeal A.S 𝔫 ⟨v_δ, hv_δ_notS⟩ = 0 := by
            rw [idealOffSOfIdeal_apply A.S h𝔫, Nat.cast_eq_zero, Multiset.count_eq_zero]
            intro hmem
            exact hδ_dvd_n (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hmem)
          have hRec := F.reciprocity_prime hv_δ_notS h_n_vδ_zero
          have hRec_C : (∏ w ∈ (idealOffSOfIdeal A.S 𝔫).support,
              ((New.hilbertSymbol w.1 (F.muRep (New.singlePlace v_δ hv_δ_notS)) (New.uniformizer w.1) : ℤ) : ℂ) ^
                (idealOffSOfIdeal A.S 𝔫 w).toNat) =
              ((F.reciprocitySign (F.classProj (New.singlePlace v_δ hv_δ_notS))
                (F.classProj (idealOffSOfIdeal A.S 𝔫)) : ℤ) : ℂ) * X 𝔫 (Ideal.span {δ}) := by
            rw [hX_val, ← Int.cast_mul, ← Units.val_mul, ← hRec]
            rw [show ((∏ w ∈ (idealOffSOfIdeal A.S 𝔫).support,
                New.hilbertSymbol w.1 (F.muRep (New.singlePlace v_δ hv_δ_notS)) (New.uniformizer w.1) ^
                  idealOffSOfIdeal A.S 𝔫 w : ℤˣ) : ℂ) =
                (Int.castRingHom ℂ) ((Units.coeHom ℤ) (∏ w ∈ (idealOffSOfIdeal A.S 𝔫).support, _)) from rfl,
              map_prod, map_prod]
            refine Finset.prod_congr rfl fun w _ ↦ ?_
            have hnn : 0 ≤ idealOffSOfIdeal A.S 𝔫 w := by
              rw [idealOffSOfIdeal_apply A.S h𝔫]; exact Nat.cast_nonneg _
            have hzeq : idealOffSOfIdeal A.S 𝔫 w = ((idealOffSOfIdeal A.S 𝔫 w).toNat : ℤ) :=
              (Int.toNat_of_nonneg hnn).symm
            rw [hzeq, zpow_natCast, map_pow, map_pow]; rfl
          rw [rayClassChar_eq_prod_S_and_offS A.S η_prod h𝔫]
          dsimp only [α_coeff, i_piece]
          rw [ite_eq_right h𝔫, mul_assoc, ← hRec_C, mul_assoc, ← Finset.prod_mul_distrib]
          congr 1
          · refine Finset.prod_congr rfl fun v _ ↦ ?_
            change (ξ₀ ξ v.1.asIdeal * η_quad v.1.asIdeal) ^ _ = _
            rw [hsign_S_eq v]
          · refine Finset.prod_congr rfl fun w hw ↦ ?_
            rw [← mul_pow]
            congr 1
            have hw_ne_vδ : w.1 ≠ v_δ := fun heq ↦ by
              have hweq : w = ⟨v_δ, hv_δ_notS⟩ := Subtype.ext heq
              exact (Finsupp.mem_support_iff.1 hw) (hweq ▸ h_n_vδ_zero)
            have hδ_not_w : δ ∉ w.1.asIdeal := fun hmem ↦
              hw_ne_vδ (IsDedekindDomain.HeightOneSpectrum.ext
                ((v_δ.isMaximal.eq_of_le w.1.isPrime.ne_top ((Ideal.span_singleton_le_iff_mem _).2 hmem)).symm))
            have h2w : (2 : 𝓞 k) ∉ w.1.asIdeal := fun h2 ↦ w.2 (A.two_mem w.1 h2)
            have hqw : (q : 𝓞 k) ∉ w.1.asIdeal := fun hq_in ↦ w.2 (hq_mem_S w.1 hq_in)
            have hcop_wq : w.1.asIdeal ⊔ Ideal.span {(q : 𝓞 k)} = ⊤ :=
              (sup_comm _ _).trans (sup_eq_top_of_maximal_not_le w.1.isMaximal fun hle ↦ hqw (hle (Ideal.subset_span rfl)))
            have hξ_w : ξ₀ ξ w.1.asIdeal = ξ w.1.q := by
              have h1 := hξ₀_ind ξ w.1.asIdeal
              rw [ite_eq_right (not_or.2 ⟨w.1.ne_bot, not_not.2 hcop_wq⟩)] at h1
              rw [← h1, New.normRayClassChar_apply, ite_eq_right w.1.ne_bot]
            have hndvd_𝔪S : ¬w.1.asIdeal ∣ 𝔪_S := fun hdvd ↦ by
              have hcop_wS : w.1.asIdeal ⊔ prodS = ⊤ :=
                (sup_comm _ _).trans (sup_eq_top_of_maximal_not_le w.1.isMaximal fun hle ↦ by
                  rw [hprodS_eq] at hle
                  obtain ⟨v, hvS, hvle⟩ := (Ideal.IsPrime.prod_le w.1.isPrime).1 hle
                  exact w.2 (IsDedekindDomain.HeightOneSpectrum.ext
                    (v.isMaximal.eq_of_le w.1.isPrime.ne_top hvle) ▸ hvS))
              have hcop_wm : w.1.asIdeal ⊔ 𝔪_S = ⊤ := (hcop_𝔪_S_iff w.1.ne_bot).2 hcop_wS
              exact w.1.isPrime.ne_top (top_unique (hcop_wm ▸ sup_le le_rfl (Ideal.dvd_iff_le.1 hdvd)))
            change ξ₀ ξ w.1.asIdeal * η_quad w.1.asIdeal =
              ξ w.1.q * ϑ_δ w.1.asIdeal *
                ((New.hilbertSymbol w.1 (F.muRep (New.singlePlace v_δ hv_δ_notS)) (New.uniformizer w.1) : ℤ) : ℂ)
            rw [hξ_w, New.quadRayClassChar_apply_prime k hδ_pos hδ_4 w.1,
              quadCharPrime_eq_hilbertSymbol hδ_ne hδ_4 h2w hδ_not_w,
              hϑ_prime w.1, ite_eq_right hndvd_𝔪S, mul_assoc, ← Int.cast_mul, ← Units.val_mul,
              ← New.hilbertSymbol_mul_left]
            congr 3
            dsimp only [u_δ]
            rw [mul_assoc, inv_mul_cancel, mul_one]
    · -- Zero transfer `entireRayHeckeL k η_full s = 0 → L_η s = 0` for `1 / 2 < s.re`.
      intro s hs hzero
      exact New.entireRayHeckeL_eq_zero_imp_of_induced k hmod_full_ne hmod_prod_ne η_full η_prod
        hη_full_np h_ind_full hFold_η.L_diff hFold_η.L_eq (by linarith) hzero

/-- **Direct Target 1 Reduction (`ERH.target1_choice_of_d_of_hasThetaFold`):**
for EVERY totally real number field `k`, `ERH.Target1_choice_of_d k` follows unconditionally from
`New.HasThetaFold` for primitive non-principal narrow ray-class characters of `k`. -/
theorem target1_choice_of_d_of_hasThetaFold
    (k : Type) [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (hFold : ∀ (m : Ideal (𝓞 k)), m ≠ ⊥ →
      ∀ (η : DedekindZetaZeroFree.RayClassCharacter k m),
      η.IsPrimitive → ¬η.IsPrincipal →
      ∃ (a : List (Fin 2)) (L : ℂ → ℂ),
        a.length = Module.finrank ℚ k ∧
        ((∀ α : 𝓞 k, α ≠ 0 → α - 1 ∈ m → η (Ideal.span {α}) = 1) →
          a = List.replicate (Module.finrank ℚ k) 0) ∧
        New.HasThetaFold k a η L ((|NumberField.discr k| : ℝ) * (m.absNorm : ℝ))) :
    ERH.Target1_choice_of_d k :=
  target1_choice_of_d_of_intrinsicData k (intrinsicQuadraticTwistData_of_hasThetaFold k hFold)

end IntrinsicDataFromHasThetaFold

end ERH
