import Conjectures.EdgePublic.GeoDesignCodeProduct.Laplacian

namespace GeoDCP

open MeasureTheory Complex Filter Topology Set
open scoped FourierTransform RealInnerProductSpace ContDiff

/-! ### Part 3a: Legendre elementary bounds, Bessel J₁ lower bounds, and radial Schwartz bump -/

lemma leg_one_sub_le {P : ℕ → ℝ → ℝ} (h0 : ∀ t, P 0 t = 1) (h1 : ∀ t, P 1 t = t)
    (hrec : ∀ (l : ℕ) (t : ℝ), ((l : ℝ) + 2) * P (l + 2) t = (2 * (l : ℝ) + 3) * t * P (l + 1) t - ((l : ℝ) + 1) * P l t)
    (l : ℕ) {u : ℝ} (hu : u ∈ Set.Icc (-1) 1) :
    1 - P l u ≤ ((l : ℝ) * ((l : ℝ) + 1) / 2) * (1 - u) := by
  have h1u : 0 ≤ 1 - u := by linarith [hu.2]
  have hstep : ∀ n : ℕ, ((n : ℝ) + 1) * |P n u - P (n + 1) u| ≤ ((n : ℝ) + 1) ^ 2 * (1 - u) := by
    intro n; induction n with
    | zero =>
      simp only [Nat.cast_zero, zero_add, one_mul, one_pow, h0 u, h1 u, abs_of_nonneg h1u, le_refl]
    | succ m ih =>
      have hPm : |P (m + 1) u| ≤ 1 := leg_abs_le_one h0 h1 hrec (m + 1) hu
      have hrec' := hrec m u
      have hrel : ((m : ℝ) + 2) * (P (m + 1) u - P (m + 2) u) =
          ((m : ℝ) + 1) * (P m u - P (m + 1) u) + (2 * (m : ℝ) + 3) * (1 - u) * P (m + 1) u := by
        linarith
      have htri := congrArg abs hrel
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (m : ℝ) + 2)] at htri
      have hab : |(m + 1 : ℝ) * (P m u - P (m + 1) u) + (2 * (m : ℝ) + 3) * (1 - u) * P (m + 1) u| ≤
          ((m : ℝ) + 1) * |P m u - P (m + 1) u| + (2 * (m : ℝ) + 3) * (1 - u) := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (m : ℝ) + 1)]
        · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2 * (m : ℝ) + 3) * (1 - u))]
          exact (mul_le_mul_of_nonneg_left hPm (by positivity)).trans_eq (mul_one _)
      push_cast; nlinarith
  have hdiff : ∀ n : ℕ, P n u - P (n + 1) u ≤ ((n : ℝ) + 1) * (1 - u) := fun n => by
    have h1 := (mul_le_mul_of_nonneg_left (le_abs_self (P n u - P (n + 1) u)) (by positivity : 0 ≤ (n : ℝ) + 1)).trans (hstep n)
    have hpos : 0 < (n : ℝ) + 1 := by positivity
    nlinarith
  induction l with
  | zero => simp [h0 u]
  | succ m ih =>
    have := hdiff m
    push_cast; nlinarith

lemma leg_coeff_eq_int {P : ℕ → ℝ → ℝ} (h0 : ∀ t, P 0 t = 1) (h1 : ∀ t, P 1 t = t)
    (hrec : ∀ (l : ℕ) (t : ℝ), ((l : ℝ) + 2) * P (l + 2) t = (2 * (l : ℝ) + 3) * t * P (l + 1) t - ((l : ℝ) + 1) * P l t)
    {a : ℕ → ℝ} (hs : Summable (fun l => |a l|)) (n : ℕ) :
    ((2 * (n : ℝ) + 1) / 2) * ∫ u in (-1 : ℝ)..1, (∑' l, a l * P l u) * P n u = a n := by
  have hbd : ∀ l : ℕ, ∀ u ∈ Set.Icc (-1 : ℝ) 1, ‖a l * P l u * P n u‖ ≤ |a l| := fun l u hu => by
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have h1l := leg_abs_le_one h0 h1 hrec l hu
    have h2n := leg_abs_le_one h0 h1 hrec n hu
    calc |a l| * |P l u| * |P n u| ≤ |a l| * 1 * 1 := by gcongr
      _ = |a l| := by ring
  have hswap : ∫ u in (-1 : ℝ)..1, (∑' l, a l * P l u) * P n u =
      ∑' l, ∫ u in (-1 : ℝ)..1, a l * P l u * P n u := by
    have hrw : (fun u : ℝ => (∑' l, a l * P l u) * P n u) = fun u => ∑' l, a l * P l u * P n u := by
      ext u; exact (tsum_mul_right).symm
    rw [hrw]
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    have h1 := hasSum_integral_of_dominated_convergence (μ := volume.restrict (Set.Ioc (-1 : ℝ) 1))
      (F := fun l u => a l * P l u * P n u)
      (bound := fun l _ => |a l|)
      (fun l => (by have := leg_cont h0 h1 hrec l; have := leg_cont h0 h1 hrec n; fun_prop : Continuous _).aestronglyMeasurable)
      (fun l => ae_restrict_of_forall_mem measurableSet_Ioc fun u hu => hbd l u ⟨hu.1.le, hu.2⟩)
      (ae_of_all _ fun _ => hs)
      (integrable_const _)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu =>
        (hs.of_norm_bounded (fun l => hbd l u ⟨hu.1.le, hu.2⟩)).hasSum)
    simpa [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)] using h1.tsum_eq.symm
  rw [hswap]
  have heval : ∀ l : ℕ, ∫ u in (-1 : ℝ)..1, a l * P l u * P n u =
      if l = n then a n * (2 / (2 * (n : ℝ) + 1)) else 0 := by
    intro l
    rw [show (fun u : ℝ => a l * P l u * P n u) = fun u => a l * (P l u * P n u) by ext u; ring,
      intervalIntegral.integral_const_mul, leg_orthog h0 h1 hrec l n]
    split_ifs with h
    · subst h; ring
    · simp
  simp_rw [heval, tsum_ite_eq]
  have hne : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp

lemma leg_tsum_continuous {P : ℕ → ℝ → ℝ} (h0 : ∀ t, P 0 t = 1) (h1 : ∀ t, P 1 t = t)
    (hrec : ∀ (l : ℕ) (t : ℝ), ((l : ℝ) + 2) * P (l + 2) t = (2 * (l : ℝ) + 3) * t * P (l + 1) t - ((l : ℝ) + 1) * P l t)
    {a : ℕ → ℝ} (hs : Summable (fun l => |a l|)) :
    ContinuousOn (fun u => ∑' l, a l * P l u) (Set.Icc (-1) 1) :=
  continuousOn_tsum (fun l => (continuous_const.mul (leg_cont h0 h1 hrec l)).continuousOn) hs
    (fun l u hu => by
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul_of_nonneg_left (leg_abs_le_one h0 h1 hrec l hu) (abs_nonneg _)).trans_eq (mul_one _))

lemma leg_coeff_abs_le {P : ℕ → ℝ → ℝ} (h0 : ∀ t, P 0 t = 1) (h1 : ∀ t, P 1 t = t)
    (hrec : ∀ (l : ℕ) (t : ℝ), ((l : ℝ) + 2) * P (l + 2) t = (2 * (l : ℝ) + 3) * t * P (l + 1) t - ((l : ℝ) + 1) * P l t)
    {a : ℕ → ℝ} (hs : Summable (fun l => |a l|))
    (hnn : ∀ u ∈ Set.Icc (-1) 1, 0 ≤ ∑' l, a l * P l u) (n : ℕ) :
    |a n| ≤ (2 * (n : ℝ) + 1) * a 0 := by
  have hc := leg_tsum_continuous h0 h1 hrec hs
  have h1c : ContinuousOn (fun u => (∑' l, a l * P l u) * P n u) (Set.Icc (-1) 1) :=
    hc.mul (leg_cont h0 h1 hrec n).continuousOn
  have h0eq := leg_coeff_eq_int h0 h1 hrec hs 0
  simp only [Nat.cast_zero, mul_zero, zero_add, h0, mul_one] at h0eq
  have hneq := leg_coeff_eq_int h0 h1 hrec hs n
  rw [← hneq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2 * (n : ℝ) + 1) / 2)]
  have hbd : |∫ u in (-1 : ℝ)..1, (∑' l, a l * P l u) * P n u| ≤
      ∫ u in (-1 : ℝ)..1, ∑' l, a l * P l u := by
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    refine (norm_integral_le_integral_norm (μ := volume.restrict (Set.Ioc (-1 : ℝ) 1))
      (fun u => (∑' l, a l * P l u) * P n u)).trans ?_
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
      (hc.integrableOn_compact isCompact_Icc |>.mono_set Set.Ioc_subset_Icc_self) ?_
    exact ae_restrict_of_forall_mem measurableSet_Ioc fun u hu => by
      dsimp only
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hnn u ⟨hu.1.le, hu.2⟩)]
      exact (mul_le_mul_of_nonneg_left (leg_abs_le_one h0 h1 hrec n ⟨hu.1.le, hu.2⟩)
        (hnn u ⟨hu.1.le, hu.2⟩)).trans_eq (mul_one _)
  nlinarith

lemma leg_tsum_one {P : ℕ → ℝ → ℝ} (h0 : ∀ t, P 0 t = 1) (h1 : ∀ t, P 1 t = t)
    (hrec : ∀ (l : ℕ) (t : ℝ), ((l : ℝ) + 2) * P (l + 2) t = (2 * (l : ℝ) + 3) * t * P (l + 1) t - ((l : ℝ) + 1) * P l t)
    (a : ℕ → ℝ) : ∑' l, a l * P l 1 = ∑' l, a l := by
  exact tsum_congr fun l => by rw [leg_one h0 h1 hrec, mul_one]

/-- Exact kernel convolution preserves Legendre expansion: `F_{h_N(l) a_l}(cos θ)` equals the spherical average against `K_N`. -/
lemma leg_kernel_conv {P : ℕ → ℝ → ℝ} (h0 : ∀ t, P 0 t = 1) (h1 : ∀ t, P 1 t = t)
    (hrec : ∀ (l : ℕ) (t : ℝ), ((l : ℝ) + 2) * P (l + 2) t = (2 * (l : ℝ) + 3) * t * P (l + 1) t - ((l : ℝ) + 1) * P l t)
    {a : ℕ → ℝ} (hs : Summable (fun l => |a l|)) (N : ℕ) (θ : ℝ) :
    ∑ l ∈ Finset.range (N + 1), legKernelH N l * a l * P l (Real.cos θ) =
    (1 / (4 * Real.pi)) * ∫ β in (0 : ℝ)..Real.pi,
      (∫ φ in (0 : ℝ)..(2 * Real.pi),
        (∑' l, a l * P l (Real.cos θ * Real.cos β + Real.sin θ * Real.sin β * Real.cos φ))) *
      (((N : ℝ) + 1) * ((1 + Real.cos β) / 2) ^ N * Real.sin β) := by
  have hcF := leg_tsum_continuous h0 h1 hrec hs
  have harg_mem : ∀ β φ : ℝ,
      Real.cos θ * Real.cos β + Real.sin θ * Real.sin β * Real.cos φ ∈ Set.Icc (-1 : ℝ) 1 := fun β φ => by
    have h1s := Real.sin_sq_add_cos_sq θ
    have h2s := Real.sin_sq_add_cos_sq β
    have h3s := Real.sin_sq_add_cos_sq φ
    have hcp : (Real.cos φ) ^ 2 ≤ 1 := by nlinarith
    have hsq : (Real.cos θ * Real.cos β + Real.sin θ * Real.sin β * Real.cos φ) ^ 2 ≤ 1 := by
      have hsub : 1 - (Real.cos θ * Real.cos β + Real.sin θ * Real.sin β * Real.cos φ) ^ 2 =
          (Real.sin θ * Real.cos β - Real.cos θ * Real.sin β * Real.cos φ) ^ 2 +
          (Real.sin β * Real.sin φ) ^ 2 := calc
        1 - (Real.cos θ * Real.cos β + Real.sin θ * Real.sin β * Real.cos φ) ^ 2
            = (Real.sin θ ^ 2 + Real.cos θ ^ 2) * (Real.sin β ^ 2 + Real.cos β ^ 2) -
              (Real.cos θ * Real.cos β + Real.sin θ * Real.sin β * Real.cos φ) ^ 2 := by
              rw [h1s, h2s]; ring
        _ = (Real.sin θ * Real.cos β - Real.cos θ * Real.sin β * Real.cos φ) ^ 2 +
            Real.sin β ^ 2 * (1 - Real.cos φ ^ 2) := by
              have hstep : (Real.sin θ ^ 2 + Real.cos θ ^ 2) * (Real.sin β ^ 2 + Real.cos β ^ 2) -
                (Real.cos θ * Real.cos β + Real.sin θ * Real.sin β * Real.cos φ) ^ 2 =
                (Real.sin θ * Real.cos β - Real.cos θ * Real.sin β * Real.cos φ) ^ 2 +
                (Real.sin θ ^ 2 + Real.cos θ ^ 2) * Real.sin β ^ 2 * (1 - Real.cos φ ^ 2) := by ring
              rw [hstep, h1s, one_mul]
        _ = (Real.sin θ * Real.cos β - Real.cos θ * Real.sin β * Real.cos φ) ^ 2 +
            (Real.sin β * Real.sin φ) ^ 2 := by rw [show 1 - Real.cos φ ^ 2 = Real.sin φ ^ 2 by linarith]; ring
      nlinarith [sq_nonneg (Real.sin θ * Real.cos β - Real.cos θ * Real.sin β * Real.cos φ),
        sq_nonneg (Real.sin β * Real.sin φ)]
    exact abs_le.1 (by nlinarith [sq_abs (Real.cos θ * Real.cos β + Real.sin θ * Real.sin β * Real.cos φ)])
  -- Evaluate the inner φ-integral by swapping with tsum
  have hinner : ∀ β : ℝ,
      (1 / (2 * Real.pi)) * ∫ φ in (0 : ℝ)..(2 * Real.pi),
        (∑' l, a l * P l (Real.cos θ * Real.cos β + Real.sin θ * Real.sin β * Real.cos φ)) =
      ∑' l, a l * P l (Real.cos θ) * P l (Real.cos β) := by
    intro β
    rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    have hsw := hasSum_integral_of_dominated_convergence (μ := volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi)))
      (F := fun l φ => a l * P l (Real.cos θ * Real.cos β + Real.sin θ * Real.sin β * Real.cos φ))
      (bound := fun l _ => |a l|)
      (fun l => (by have := leg_cont h0 h1 hrec l; fun_prop : Continuous _).aestronglyMeasurable)
      (fun l => ae_of_all _ fun φ => by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul_of_nonneg_left (leg_abs_le_one h0 h1 hrec l (harg_mem β φ)) (abs_nonneg _)).trans_eq (mul_one _))
      (ae_of_all _ fun _ => hs)
      (integrable_const _)
      (ae_of_all _ fun φ => (hs.of_norm_bounded (fun l => by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul_of_nonneg_left (leg_abs_le_one h0 h1 hrec l (harg_mem β φ)) (abs_nonneg _)).trans_eq (mul_one _))).hasSum)
    have hts : ∫ φ in (0 : ℝ)..(2 * Real.pi),
        (∑' l, a l * P l (Real.cos θ * Real.cos β + Real.sin θ * Real.sin β * Real.cos φ)) =
        ∑' l, ∫ φ in (0 : ℝ)..(2 * Real.pi),
          a l * P l (Real.cos θ * Real.cos β + Real.sin θ * Real.sin β * Real.cos φ) := by
      simpa [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] using hsw.tsum_eq.symm
    rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi), hts, ← tsum_mul_left]
    refine tsum_congr fun l => ?_
    rw [intervalIntegral.integral_const_mul, ← mul_assoc, mul_comm (1 / (2 * Real.pi)), mul_assoc,
      leg_addition h0 h1 hrec l θ β, mul_assoc]
  have hrw : (1 / (4 * Real.pi)) * ∫ β in (0 : ℝ)..Real.pi,
      (∫ φ in (0 : ℝ)..(2 * Real.pi),
        (∑' l, a l * P l (Real.cos θ * Real.cos β + Real.sin θ * Real.sin β * Real.cos φ))) *
      (((N : ℝ) + 1) * ((1 + Real.cos β) / 2) ^ N * Real.sin β) =
      (1 / 2) * ∫ β in (0 : ℝ)..Real.pi,
        (∑' l, a l * P l (Real.cos θ) * P l (Real.cos β)) *
        (((N : ℝ) + 1) * ((1 + Real.cos β) / 2) ^ N * Real.sin β) := by
    have hfn : ∀ β : ℝ,
        (∫ φ in (0 : ℝ)..(2 * Real.pi),
          (∑' l, a l * P l (Real.cos θ * Real.cos β + Real.sin θ * Real.sin β * Real.cos φ))) =
        (2 * Real.pi) * (∑' l, a l * P l (Real.cos θ) * P l (Real.cos β)) := fun β => by
      have := hinner β
      have hpi : 2 * Real.pi ≠ 0 := by positivity
      field_simp at this ⊢; linarith
    simp_rw [hfn]
    rw [show (fun β : ℝ => 2 * Real.pi * (∑' l, a l * P l (Real.cos θ) * P l (Real.cos β)) *
        (((N : ℝ) + 1) * ((1 + Real.cos β) / 2) ^ N * Real.sin β)) =
        fun β => (2 * Real.pi) * ((∑' l, a l * P l (Real.cos θ) * P l (Real.cos β)) *
          (((N : ℝ) + 1) * ((1 + Real.cos β) / 2) ^ N * Real.sin β)) by ext β; ring,
      intervalIntegral.integral_const_mul]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    rw [← mul_assoc, show (1 / (4 * Real.pi)) * (2 * Real.pi) = 1 / 2 by field_simp; norm_num]
  rw [hrw]
  -- Swap outer β-integral with tsum and substitute u = cos β
  let K : ℝ → ℝ := fun β => ((N : ℝ) + 1) * ((1 + Real.cos β) / 2) ^ N * Real.sin β
  have hKbd : ∀ β ∈ Set.Icc (0 : ℝ) Real.pi, |K β| ≤ (N : ℝ) + 1 := fun β hβ => by
    dsimp [K]
    have h1 : 0 ≤ (1 + Real.cos β) / 2 := by linarith [Real.neg_one_le_cos β]
    have h2 : (1 + Real.cos β) / 2 ≤ 1 := by linarith [Real.cos_le_one β]
    have h3 : 0 ≤ Real.sin β := Real.sin_nonneg_of_nonneg_of_le_pi hβ.1 hβ.2
    rw [abs_of_nonneg (by positivity)]
    have hp := pow_le_one₀ h1 h2 (n := N)
    have hsn := Real.sin_le_one β
    have hprod : ((1 + Real.cos β) / 2) ^ N * Real.sin β ≤ 1 := by
      calc ((1 + Real.cos β) / 2) ^ N * Real.sin β ≤ 1 * 1 := mul_le_mul hp hsn h3 zero_le_one
        _ = 1 := one_mul 1
    calc ((N : ℝ) + 1) * ((1 + Real.cos β) / 2) ^ N * Real.sin β
        = ((N : ℝ) + 1) * (((1 + Real.cos β) / 2) ^ N * Real.sin β) := by ring
      _ ≤ ((N : ℝ) + 1) * 1 := mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = (N : ℝ) + 1 := mul_one _
  have hsw2 := hasSum_integral_of_dominated_convergence (μ := volume.restrict (Set.Ioc (0 : ℝ) Real.pi))
    (F := fun l β => a l * P l (Real.cos θ) * P l (Real.cos β) * K β)
    (bound := fun l _ => |a l| * ((N : ℝ) + 1))
    (fun l => (by have := leg_cont h0 h1 hrec l; dsimp [K]; fun_prop : Continuous _).aestronglyMeasurable)
    (fun l => ae_restrict_of_forall_mem measurableSet_Ioc fun β hβ => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
      have h1l := leg_abs_le_one h0 h1 hrec l ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
      have h2l := leg_abs_le_one h0 h1 hrec l ⟨Real.neg_one_le_cos β, Real.cos_le_one β⟩
      have hkl := hKbd β ⟨hβ.1.le, hβ.2⟩
      have hnn : 0 ≤ (N : ℝ) + 1 := by positivity
      calc |a l| * |P l (Real.cos θ)| * |P l (Real.cos β)| * |K β|
          ≤ |a l| * 1 * 1 * ((N : ℝ) + 1) := by gcongr
        _ = |a l| * ((N : ℝ) + 1) := by ring)
    (ae_of_all _ fun _ => hs.mul_right _)
    (integrable_const _)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun β hβ =>
      ((hs.mul_right ((N : ℝ) + 1)).of_norm_bounded (fun l => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
        have h1l := leg_abs_le_one h0 h1 hrec l ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
        have h2l := leg_abs_le_one h0 h1 hrec l ⟨Real.neg_one_le_cos β, Real.cos_le_one β⟩
        have hkl := hKbd β ⟨hβ.1.le, hβ.2⟩
        have hnn : 0 ≤ (N : ℝ) + 1 := by positivity
        calc |a l| * |P l (Real.cos θ)| * |P l (Real.cos β)| * |K β|
            ≤ |a l| * 1 * 1 * ((N : ℝ) + 1) := by gcongr
          _ = |a l| * ((N : ℝ) + 1) := by ring)).hasSum)
  have hts2 : ∫ β in (0 : ℝ)..Real.pi, (∑' l, a l * P l (Real.cos θ) * P l (Real.cos β)) * K β =
      ∑' l, ∫ β in (0 : ℝ)..Real.pi, a l * P l (Real.cos θ) * P l (Real.cos β) * K β := by
    have h1r : (fun β => (∑' l, a l * P l (Real.cos θ) * P l (Real.cos β)) * K β) =
        fun β => ∑' l, a l * P l (Real.cos θ) * P l (Real.cos β) * K β := by ext β; exact tsum_mul_right.symm
    rw [h1r]
    simpa [intervalIntegral.integral_of_le Real.pi_pos.le] using hsw2.tsum_eq.symm
  symm; change (1 / 2) * ∫ β in (0 : ℝ)..Real.pi, (∑' l, a l * P l (Real.cos θ) * P l (Real.cos β)) * K β = _
  rw [hts2, ← tsum_mul_left]
  have hev : ∀ l : ℕ, (1 / 2) * ∫ β in (0 : ℝ)..Real.pi, a l * P l (Real.cos θ) * P l (Real.cos β) * K β =
      legKernelH N l * a l * P l (Real.cos θ) := by
    intro l
    have hsub := intervalIntegral.integral_comp_mul_deriv
      (a := (0 : ℝ)) (b := Real.pi) (f := Real.cos) (f' := fun β => -Real.sin β)
      (g := fun u => P l u * (((N : ℝ) + 1) * ((1 + u) / 2) ^ N))
      (fun β _ => Real.hasDerivAt_cos β)
      (Real.continuous_sin.neg.continuousOn)
      (by have := leg_cont h0 h1 hrec l; fun_prop)
    simp only [Real.cos_zero, Real.cos_pi] at hsub
    have hsub2 : ∫ β in (0 : ℝ)..Real.pi, P l (Real.cos β) * K β =
        ∫ u in (-1 : ℝ)..1, P l u * (((N : ℝ) + 1) * ((1 + u) / 2) ^ N) := by
      have hr : (fun β : ℝ => P l (Real.cos β) * K β) =
          fun β => -(P l (Real.cos β) * (((N : ℝ) + 1) * ((1 + Real.cos β) / 2) ^ N) * (-Real.sin β)) := by
        ext β; dsimp [K]; ring
      rw [hr, intervalIntegral.integral_neg]
      change -(∫ x in (0 : ℝ)..Real.pi, ((fun u => P l u * (((N : ℝ) + 1) * ((1 + u) / 2) ^ N)) ∘ Real.cos) x * (-Real.sin x)) = _
      rw [hsub, intervalIntegral.integral_symm, neg_neg]
    rw [show (fun β : ℝ => a l * P l (Real.cos θ) * P l (Real.cos β) * K β) =
        fun β => (a l * P l (Real.cos θ)) * (P l (Real.cos β) * K β) by ext β; ring,
      intervalIntegral.integral_const_mul, hsub2]
    have hkh := legKernelH_eq_int h0 h1 hrec N l
    rw [show (fun u : ℝ => P l u * (((N : ℝ) + 1) * ((1 + u) / 2) ^ N)) =
        fun u => ((N : ℝ) + 1) * ((1 + u) / 2) ^ N * P l u by ext u; ring, hkh]
    ring
  simp_rw [hev]
  rw [tsum_eq_sum (s := Finset.range (N + 1))]
  intro l hl
  have hgt : N < l := by simp only [Finset.mem_range, not_lt] at hl; omega
  have : legKernelH N l = 0 := by simp [legKernelH, Nat.not_le.2 hgt]
  simp [this]

/-- Bessel `J₁(x) = (1/π) ∫_0^π cos φ * sin(x cos φ) dφ`. -/
noncomputable def besselJ1 (x : ℝ) : ℝ :=
  (1 / Real.pi) * ∫ φ in (0 : ℝ)..Real.pi, Real.cos φ * Real.sin (x * Real.cos φ)

lemma besselJ0_abs_le_one (x : ℝ) : |besselJ0 x| ≤ 1 := by
  dsimp [besselJ0]
  rw [abs_mul, abs_of_nonneg (one_div_nonneg.2 Real.pi_pos.le)]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := Real.pi) (C := 1)
    (f := fun φ => Real.cos (x * Real.cos φ))
    (fun φ _ => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos Real.pi_pos] at hb
  calc (1 / Real.pi) * |∫ φ in (0 : ℝ)..Real.pi, Real.cos (x * Real.cos φ)|
      ≤ (1 / Real.pi) * (1 * Real.pi) := mul_le_mul_of_nonneg_left hb (one_div_nonneg.2 Real.pi_pos.le)
    _ = 1 := by field_simp

lemma besselJ1_abs_le_one (x : ℝ) : |besselJ1 x| ≤ 1 := by
  dsimp [besselJ1]
  rw [abs_mul, abs_of_nonneg (one_div_nonneg.2 Real.pi_pos.le)]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := Real.pi) (C := 1)
    (f := fun φ => Real.cos φ * Real.sin (x * Real.cos φ))
    (fun φ _ => by
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul (Real.abs_cos_le_one _) (Real.abs_sin_le_one _) (abs_nonneg _) zero_le_one).trans_eq (mul_one _))
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos Real.pi_pos] at hb
  calc (1 / Real.pi) * |∫ φ in (0 : ℝ)..Real.pi, Real.cos φ * Real.sin (x * Real.cos φ)|
      ≤ (1 / Real.pi) * (1 * Real.pi) := mul_le_mul_of_nonneg_left hb (one_div_nonneg.2 Real.pi_pos.le)
    _ = 1 := by field_simp

lemma besselJ0_hasDerivAt_all (r : ℕ) (x : ℝ) :
    HasDerivAt (fun t => (1 / Real.pi) * ∫ φ in (0 : ℝ)..Real.pi,
        (Real.cos φ) ^ r * Real.cos (t * Real.cos φ + (r : ℝ) * (Real.pi / 2)))
      ((1 / Real.pi) * ∫ φ in (0 : ℝ)..Real.pi,
        (Real.cos φ) ^ (r + 1) * Real.cos (x * Real.cos φ + ((r + 1 : ℕ) : ℝ) * (Real.pi / 2))) x := by
  have hpi : (0 : ℝ) ≤ Real.pi := Real.pi_pos.le
  have hF_m : ∀ t, AEStronglyMeasurable
      (fun φ => (Real.cos φ) ^ r * Real.cos (t * Real.cos φ + (r : ℝ) * (Real.pi / 2)))
      (volume.restrict (Set.Ioc (0 : ℝ) Real.pi)) :=
    fun t => (by fun_prop : Continuous _).aestronglyMeasurable
  have hF_i : Integrable
      (fun φ => (Real.cos φ) ^ r * Real.cos (x * Real.cos φ + (r : ℝ) * (Real.pi / 2)))
      (volume.restrict (Set.Ioc (0 : ℝ) Real.pi)) :=
    ((by fun_prop : Continuous _).continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
  have hF'_m : AEStronglyMeasurable
      (fun φ => (Real.cos φ) ^ (r + 1) * Real.cos (x * Real.cos φ + ((r + 1 : ℕ) : ℝ) * (Real.pi / 2)))
      (volume.restrict (Set.Ioc (0 : ℝ) Real.pi)) :=
    (by fun_prop : Continuous _).aestronglyMeasurable
  have hbd_ae : ∀ᵐ φ ∂(volume.restrict (Set.Ioc (0 : ℝ) Real.pi)), ∀ t ∈ Metric.ball x 1,
      ‖(Real.cos φ) ^ (r + 1) * Real.cos (t * Real.cos φ + ((r + 1 : ℕ) : ℝ) * (Real.pi / 2))‖ ≤ (1 : ℝ) :=
    ae_of_all _ fun φ t _ => by
      change |(Real.cos φ) ^ (r + 1) * Real.cos (t * Real.cos φ + ((r + 1 : ℕ) : ℝ) * (Real.pi / 2))| ≤ 1
      rw [abs_mul, abs_pow]
      exact (mul_le_mul (pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one _))
        (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one).trans_eq (mul_one _)
  have hb_i : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Set.Ioc (0 : ℝ) Real.pi)) :=
    integrableOn_const (by simp [Real.volume_Ioc])
  have hdiff_ae : ∀ᵐ φ ∂(volume.restrict (Set.Ioc (0 : ℝ) Real.pi)), ∀ t ∈ Metric.ball x 1,
      HasDerivAt (fun s => (Real.cos φ) ^ r * Real.cos (s * Real.cos φ + (r : ℝ) * (Real.pi / 2)))
        ((Real.cos φ) ^ (r + 1) * Real.cos (t * Real.cos φ + ((r + 1 : ℕ) : ℝ) * (Real.pi / 2))) t :=
    ae_of_all _ fun φ t _ => by
      have ha : HasDerivAt (fun s => s * Real.cos φ + (r : ℝ) * (Real.pi / 2)) (Real.cos φ) t :=
        (((hasDerivAt_id t).mul_const (Real.cos φ)).add_const ((r : ℝ) * (Real.pi / 2))).congr_deriv (one_mul _)
      have hc := ha.cos
      have hshift : Real.cos (t * Real.cos φ + ((r + 1 : ℕ) : ℝ) * (Real.pi / 2)) =
          -Real.sin (t * Real.cos φ + (r : ℝ) * (Real.pi / 2)) := by
        rw [show t * Real.cos φ + ((r + 1 : ℕ) : ℝ) * (Real.pi / 2) =
            (t * Real.cos φ + (r : ℝ) * (Real.pi / 2)) + Real.pi / 2 by push_cast; ring,
          Real.cos_add_pi_div_two]
      exact (hc.const_mul ((Real.cos φ) ^ r)).congr_deriv (by rw [hshift, pow_succ]; ring)
  have hd : HasDerivAt
      (fun t => ∫ φ in Set.Ioc (0 : ℝ) Real.pi, (Real.cos φ) ^ r * Real.cos (t * Real.cos φ + (r : ℝ) * (Real.pi / 2)))
      (∫ φ in Set.Ioc (0 : ℝ) Real.pi, (Real.cos φ) ^ (r + 1) * Real.cos (x * Real.cos φ + ((r + 1 : ℕ) : ℝ) * (Real.pi / 2))) x :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds x one_pos) (Filter.Eventually.of_forall hF_m) hF_i hF'_m hbd_ae hb_i hdiff_ae).2
  have heq1 : (fun t => (1 / Real.pi) * ∫ φ in (0 : ℝ)..Real.pi,
        (Real.cos φ) ^ r * Real.cos (t * Real.cos φ + (r : ℝ) * (Real.pi / 2))) =
      fun t => (1 / Real.pi) * ∫ φ in Set.Ioc (0 : ℝ) Real.pi,
        (Real.cos φ) ^ r * Real.cos (t * Real.cos φ + (r : ℝ) * (Real.pi / 2)) := by
    ext t; rw [intervalIntegral.integral_of_le hpi]
  rw [heq1, intervalIntegral.integral_of_le hpi]
  exact hd.const_mul (1 / Real.pi)

lemma besselJ0_contDiff_nat (n : ℕ) : ∀ r : ℕ,
    ContDiff ℝ n (fun t => (1 / Real.pi) * ∫ φ in (0 : ℝ)..Real.pi,
      (Real.cos φ) ^ r * Real.cos (t * Real.cos φ + (r : ℝ) * (Real.pi / 2))) := by
  induction n with
  | zero =>
    intro r
    exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun x => (besselJ0_hasDerivAt_all r x).differentiableAt.continuousAt)
  | succ m ih =>
    intro r
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    refine ⟨fun x => (besselJ0_hasDerivAt_all r x).differentiableAt, by simp, ?_⟩
    rw [show deriv _ = _ from funext fun x => (besselJ0_hasDerivAt_all r x).deriv]
    exact ih (r + 1)

lemma besselJ0_contDiff : ContDiff ℝ (⊤ : ℕ∞) besselJ0 :=
  contDiff_infty.2 fun n => by
    have := besselJ0_contDiff_nat n 0
    convert this using 1; ext t; simp [besselJ0]

lemma besselJ0_iteratedDeriv (r : ℕ) (x : ℝ) :
    iteratedDeriv r besselJ0 x = (1 / Real.pi) * ∫ φ in (0 : ℝ)..Real.pi,
      (Real.cos φ) ^ r * Real.cos (x * Real.cos φ + (r : ℝ) * (Real.pi / 2)) := by
  have hgen : ∀ k s : ℕ,
      iteratedDeriv k (fun t => (1 / Real.pi) * ∫ φ in (0 : ℝ)..Real.pi,
        (Real.cos φ) ^ s * Real.cos (t * Real.cos φ + (s : ℝ) * (Real.pi / 2))) =
      fun t => (1 / Real.pi) * ∫ φ in (0 : ℝ)..Real.pi,
        (Real.cos φ) ^ (s + k) * Real.cos (t * Real.cos φ + ((s + k : ℕ) : ℝ) * (Real.pi / 2)) := by
    intro k; induction k with
    | zero => intro s; simp
    | succ m ih =>
      intro s
      rw [iteratedDeriv_succ', show deriv _ = _ from funext fun t => (besselJ0_hasDerivAt_all s t).deriv,
        ih (s + 1)]
      ext t; rw [show s + 1 + m = s + (m + 1) by omega]
  have := congrFun (hgen r 0) x
  have heq : (fun t => (1 / Real.pi) * ∫ φ in (0 : ℝ)..Real.pi,
      (Real.cos φ) ^ 0 * Real.cos (t * Real.cos φ + ((0 : ℕ) : ℝ) * (Real.pi / 2))) = besselJ0 := by
    ext t; simp [besselJ0]
  rw [heq, zero_add] at this; exact this

lemma besselJ0_iteratedDeriv_abs_le_one (r : ℕ) (x : ℝ) : |iteratedDeriv r besselJ0 x| ≤ 1 := by
  rw [besselJ0_iteratedDeriv, abs_mul, abs_of_nonneg (one_div_nonneg.2 Real.pi_pos.le)]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := Real.pi) (C := 1)
    (f := fun φ => (Real.cos φ) ^ r * Real.cos (x * Real.cos φ + (r : ℝ) * (Real.pi / 2)))
    (fun φ _ => by
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      exact (mul_le_mul (pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one _))
        (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one).trans_eq (mul_one _))
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos Real.pi_pos] at hb
  calc (1 / Real.pi) * |∫ φ in (0 : ℝ)..Real.pi, _|
      ≤ (1 / Real.pi) * (1 * Real.pi) := mul_le_mul_of_nonneg_left hb (one_div_nonneg.2 Real.pi_pos.le)
    _ = 1 := by field_simp

lemma hasDerivAt_besselJ0 (x : ℝ) : HasDerivAt besselJ0 (-besselJ1 x) x := by
  have h := besselJ0_hasDerivAt_all 0 x
  have h1 : (fun t => (1 / Real.pi) * ∫ φ in (0 : ℝ)..Real.pi,
      (Real.cos φ) ^ 0 * Real.cos (t * Real.cos φ + ((0 : ℕ) : ℝ) * (Real.pi / 2))) = besselJ0 := by
    ext t; simp [besselJ0]
  rw [h1] at h
  refine h.congr_deriv ?_
  dsimp [besselJ1]
  simp only [pow_one, Nat.cast_one, one_mul, Real.cos_add_pi_div_two]
  rw [intervalIntegral.integral_congr (fun φ _ => by ring : Set.EqOn _ (fun φ => -(Real.cos φ * Real.sin (x * Real.cos φ))) _),
    intervalIntegral.integral_neg]; ring

lemma besselJ0_abs_sub_le (x y : ℝ) : |besselJ0 x - besselJ0 y| ≤ |x - y| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.univ) (f := besselJ0)
    (f' := fun t => -besselJ1 t) (C := 1) (fun t _ => (hasDerivAt_besselJ0 t).hasDerivWithinAt)
    (fun t _ => by rw [Real.norm_eq_abs, abs_neg]; exact besselJ1_abs_le_one t)
    convex_univ (Set.mem_univ y) (Set.mem_univ x)
  simpa [Real.norm_eq_abs] using h

lemma hasDerivAt_besselJ1 (x : ℝ) :
    HasDerivAt besselJ1 ((1 / Real.pi) * ∫ φ in (0 : ℝ)..Real.pi,
      (Real.cos φ) ^ 2 * Real.cos (x * Real.cos φ)) x := by
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t φ => Real.cos φ * Real.sin (t * Real.cos φ))
    (F' := fun t φ => (Real.cos φ) ^ 2 * Real.cos (t * Real.cos φ))
    (bound := fun _ => 1)
    (s := Metric.ball x 1) (Metric.ball_mem_nhds x one_pos)
    (Eventually.of_forall fun t => (by fun_prop : Continuous _).aestronglyMeasurable)
    ((by fun_prop : Continuous _).intervalIntegrable (μ := volume) 0 Real.pi)
    (by fun_prop : Continuous _).aestronglyMeasurable
    (ae_of_all _ fun φ _ t _ => by
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      exact (mul_le_mul (pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one _))
        (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one).trans_eq (mul_one _))
    intervalIntegrable_const
    (ae_of_all _ fun φ _ t _ => by
      have ha : HasDerivAt (fun s => s * Real.cos φ) (Real.cos φ) t :=
        ((hasDerivAt_id t).mul_const (Real.cos φ)).congr_deriv (one_mul _)
      have hcomp := (Real.hasDerivAt_sin (t * Real.cos φ)).comp t ha
      exact (hcomp.const_mul (Real.cos φ)).congr_deriv (by ring))).2.const_mul (1 / Real.pi)

lemma hasDerivAt_mul_besselJ1 (x : ℝ) : HasDerivAt (fun t => t * besselJ1 t) (x * besselJ0 x) x := by
  have hd := (hasDerivAt_id x).mul (hasDerivAt_besselJ1 x)
  refine hd.congr_deriv ?_
  have hibp : ∫ φ in (0 : ℝ)..Real.pi,
      (Real.cos φ * Real.sin (x * Real.cos φ) - x * (Real.sin φ) ^ 2 * Real.cos (x * Real.cos φ)) = 0 := by
    have hdφ : ∀ φ ∈ Set.uIcc (0 : ℝ) Real.pi,
        HasDerivAt (fun ψ => Real.sin ψ * Real.sin (x * Real.cos ψ))
          (Real.cos φ * Real.sin (x * Real.cos φ) - x * (Real.sin φ) ^ 2 * Real.cos (x * Real.cos φ)) φ := by
      intro φ _
      have h1d := Real.hasDerivAt_sin φ
      have h2d := (Real.hasDerivAt_sin (x * Real.cos φ)).comp φ ((Real.hasDerivAt_cos φ).const_mul x)
      exact (h1d.mul h2d).congr_deriv (by dsimp [Function.comp_apply]; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hdφ ((by fun_prop : Continuous _).intervalIntegrable 0 Real.pi)]
    simp
  have h1c : Continuous (fun φ : ℝ => Real.cos φ * Real.sin (x * Real.cos φ)) := by fun_prop
  have h2c : Continuous (fun φ : ℝ => x * (Real.sin φ) ^ 2 * Real.cos (x * Real.cos φ)) := by fun_prop
  have h3c : Continuous (fun φ : ℝ => x * (Real.cos φ) ^ 2 * Real.cos (x * Real.cos φ)) := by fun_prop
  rw [intervalIntegral.integral_sub (h1c.intervalIntegrable 0 Real.pi) (h2c.intervalIntegrable 0 Real.pi)] at hibp
  have heq : ∫ φ in (0 : ℝ)..Real.pi, Real.cos φ * Real.sin (x * Real.cos φ) =
      ∫ φ in (0 : ℝ)..Real.pi, x * (Real.sin φ) ^ 2 * Real.cos (x * Real.cos φ) := sub_eq_zero.1 hibp
  have hsum : (∫ φ in (0 : ℝ)..Real.pi, Real.cos φ * Real.sin (x * Real.cos φ)) +
      x * (∫ φ in (0 : ℝ)..Real.pi, (Real.cos φ) ^ 2 * Real.cos (x * Real.cos φ)) =
      x * ∫ φ in (0 : ℝ)..Real.pi, Real.cos (x * Real.cos φ) := by
    rw [heq, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (h2c.intervalIntegrable 0 Real.pi)
        ((by fun_prop : Continuous _).intervalIntegrable 0 Real.pi),
      ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun φ _ => by
      calc x * (Real.sin φ) ^ 2 * Real.cos (x * Real.cos φ) +
            x * ((Real.cos φ) ^ 2 * Real.cos (x * Real.cos φ))
          = x * ((Real.sin φ) ^ 2 + (Real.cos φ) ^ 2) * Real.cos (x * Real.cos φ) := by ring
        _ = x * Real.cos (x * Real.cos φ) := by rw [Real.sin_sq_add_cos_sq φ, mul_one]
  dsimp [besselJ1, besselJ0]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  linarith [congrArg (fun z => (1 / Real.pi) * z) hsum]

lemma besselJ1_lower_small {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : x / 4 ≤ besselJ1 x := by
  dsimp [besselJ1]
  have hpt : ∀ φ ∈ Set.Icc (0 : ℝ) Real.pi, (x / 2) * (Real.cos φ) ^ 2 ≤ Real.cos φ * Real.sin (x * Real.cos φ) := by
    intro φ _
    by_cases hc : 0 ≤ Real.cos φ
    · have harg0 : 0 ≤ x * Real.cos φ := by positivity
      have harg1 : x * Real.cos φ ≤ 1 := by nlinarith [Real.cos_le_one φ]
      have hs : x * Real.cos φ / 2 ≤ Real.sin (x * Real.cos φ) := by
        by_cases h0 : x * Real.cos φ = 0
        · simp [h0]
        · have hp : 0 < x * Real.cos φ := lt_of_le_of_ne harg0 (Ne.symm h0)
          linarith [Real.sin_gt_sub_cube hp, show (x * Real.cos φ) ^ 3 ≤ x * Real.cos φ by
            have hsq : (x * Real.cos φ) ^ 2 ≤ 1 := by nlinarith
            nlinarith]
      nlinarith
    · push Not at hc
      have harg0 : 0 ≤ x * (-Real.cos φ) := by nlinarith
      have harg1 : x * (-Real.cos φ) ≤ 1 := by nlinarith [Real.neg_one_le_cos φ]
      have hs : x * (-Real.cos φ) / 2 ≤ Real.sin (x * (-Real.cos φ)) := by
        by_cases h0 : x * (-Real.cos φ) = 0
        · simp [h0]
        · have hp : 0 < x * (-Real.cos φ) := lt_of_le_of_ne harg0 (Ne.symm h0)
          linarith [Real.sin_gt_sub_cube hp, show (x * (-Real.cos φ)) ^ 3 ≤ x * (-Real.cos φ) by
            have hsq : (x * (-Real.cos φ)) ^ 2 ≤ 1 := by nlinarith
            nlinarith]
      have hsn : Real.sin (x * (-Real.cos φ)) = -Real.sin (x * Real.cos φ) := by
        rw [mul_neg, Real.sin_neg]
      nlinarith
  have hint := intervalIntegral.integral_mono_on (μ := volume) (a := (0 : ℝ)) (b := Real.pi) Real.pi_pos.le
    ((continuous_const.mul (Real.continuous_cos.pow 2)).intervalIntegrable 0 Real.pi)
    ((Real.continuous_cos.mul (Real.continuous_sin.comp (continuous_const.mul Real.continuous_cos))).intervalIntegrable 0 Real.pi) hpt
  have hcos2 : ∫ φ in (0 : ℝ)..Real.pi, (Real.cos φ) ^ 2 = Real.pi / 2 := by
    have hd : ∀ φ ∈ Set.uIcc (0 : ℝ) Real.pi,
        HasDerivAt (fun t => t / 2 + Real.sin (2 * t) / 4) ((Real.cos φ) ^ 2) φ := fun φ _ => by
      have h1 := (hasDerivAt_id φ).div_const 2
      have h2 := ((Real.hasDerivAt_sin (2 * φ)).comp φ ((hasDerivAt_id φ).const_mul 2)).div_const 4
      exact (h1.add h2).congr_deriv (by rw [Real.cos_two_mul]; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous _).intervalIntegrable 0 Real.pi)]
    simp [Real.sin_two_pi]
  have hint' : ∫ φ in (0 : ℝ)..Real.pi, (x / 2) * (Real.cos φ) ^ 2 ≤
      ∫ φ in (0 : ℝ)..Real.pi, Real.cos φ * Real.sin (x * Real.cos φ) := hint
  rw [intervalIntegral.integral_const_mul, hcos2] at hint'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  calc x / 4 = (1 / Real.pi) * (x / 2 * (Real.pi / 2)) := by field_simp; ring
    _ ≤ (1 / Real.pi) * ∫ φ in (0 : ℝ)..Real.pi, Real.cos φ * Real.sin (x * Real.cos φ) :=
      mul_le_mul_of_nonneg_left hint' (one_div_nonneg.2 Real.pi_pos.le)

/-- Uniform energy bounds for `J₀`, `J₁` via the Sturm-Liouville form `f(x) = √x J₀(x)`,
    and the resulting `∫_a^{2a} x J₁(x)^2 dx ≥ c * a` lower bound! -/
lemma besselJ1_sq_int_lower {a : ℝ} (ha : 512 ≤ a) :
    a / 512 ≤ ∫ x in a..(2 * a), x * (besselJ1 x) ^ 2 := by
  let f : ℝ → ℝ := fun x => Real.sqrt x * besselJ0 x
  let f' : ℝ → ℝ := fun x => (1 / (2 * Real.sqrt x)) * besselJ0 x - Real.sqrt x * besselJ1 x
  let wq : ℝ → ℝ := fun x => 1 + 1 / (4 * x ^ 2)
  have hf_d : ∀ x > 0, HasDerivAt f (f' x) x := fun x hx => by
    have := (Real.hasDerivAt_sqrt hx.ne').mul (hasDerivAt_besselJ0 x)
    exact this.congr_deriv (by dsimp [f']; ring)
  have hJ1_d : ∀ x > 0, HasDerivAt besselJ1 (besselJ0 x - besselJ1 x / x) x := fun x hx => by
    have h1 := hasDerivAt_mul_besselJ1 x
    have h2 : HasDerivAt (fun t => (t * besselJ1 t) / t) ((x * besselJ0 x * x - x * besselJ1 x * 1) / x ^ 2) x :=
      h1.div (hasDerivAt_id x) hx.ne'
    have heq : besselJ1 =ᶠ[𝓝 x] fun t => (t * besselJ1 t) / t :=
      Filter.eventually_of_mem (Ioi_mem_nhds hx) fun t ht => (mul_div_cancel_left₀ _ (ne_of_gt ht)).symm
    exact (h2.congr_of_eventuallyEq heq).congr_deriv (by field_simp)
  have hf'_d : ∀ x > 0, HasDerivAt f' (-(wq x * f x)) x := fun x hx => by
    have hsq : Real.sqrt x ≠ 0 := (Real.sqrt_pos.2 hx).ne'
    have h1 : HasDerivAt (fun t => 1 / (2 * Real.sqrt t)) (-1 / (4 * x * Real.sqrt x)) x := by
      have htmp := ((Real.hasDerivAt_sqrt hx.ne').const_mul 2).inv (by positivity)
      simp_rw [← one_div] at htmp
      refine htmp.congr_deriv ?_
      have hsq2 : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
      field_simp; rw [hsq2]; ring
    have h2 := h1.mul (hasDerivAt_besselJ0 x)
    have h3 := (Real.hasDerivAt_sqrt hx.ne').mul (hJ1_d x hx)
    refine (h2.sub h3).congr_deriv ?_
    dsimp [wq, f]
    have hsq2 : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
    field_simp; rw [hsq2]; ring
  -- Monotone decreasing E(x) = f'(x)^2 + wq(x) f(x)^2 ⇒ upper bound on x (J₀^2 + J₁^2)
  let E : ℝ → ℝ := fun x => (f' x) ^ 2 + wq x * (f x) ^ 2
  have hE_d : ∀ x > 0, HasDerivAt E (-(1 / (2 * x ^ 3)) * (f x) ^ 2) x := fun x hx => by
    have hwq : HasDerivAt wq (-1 / (2 * x ^ 3)) x := by
      have htmp := (hasDerivAt_const x (1 : ℝ)).add (((hasDerivAt_pow 2 x).const_mul 4).inv (by positivity))
      simp_rw [← one_div] at htmp
      refine htmp.congr_deriv ?_
      field_simp; ring
    have h1 := (hf'_d x hx).pow 2
    have h2 := hwq.mul ((hf_d x hx).pow 2)
    refine (h1.add h2).congr_deriv ?_
    change (2 : ℝ) * f' x ^ 1 * -(wq x * f x) +
      (-1 / (2 * x ^ 3) * f x ^ 2 + wq x * ((2 : ℝ) * f x ^ 1 * f' x)) = -(1 / (2 * x ^ 3)) * f x ^ 2
    ring
  have hE_anti : ∀ x ≥ (1 / 2 : ℝ), E x ≤ E (1 / 2) := fun x hx => by
    refine antitoneOn_of_deriv_nonpos (convex_Ici (1 / 2))
      (fun y hy => (hE_d y (by linarith [Set.mem_Ici.1 hy])).differentiableAt.continuousAt.continuousWithinAt)
      (fun y hy => by rw [interior_Ici] at hy; exact (hE_d y (by linarith [hy.out])).differentiableAt.differentiableWithinAt)
      (fun y hy => by
        rw [interior_Ici] at hy
        have hypos : 0 < y := by linarith [hy.out]
        rw [(hE_d y hypos).deriv]
        have : 0 ≤ (1 / (2 * y ^ 3)) * (f y) ^ 2 := by positivity
        linarith) (by simp : (1 / 2 : ℝ) ∈ Set.Ici (1 / 2)) hx hx
  have hE_half_le : E (1 / 2) ≤ 3 := by
    dsimp [E, f', f, wq]
    have h0 := besselJ0_abs_le_one (1 / 2)
    have h1 := besselJ1_abs_le_one (1 / 2)
    have hs2 : Real.sqrt (1 / 2 : ℝ) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
    have hspos : 0 < Real.sqrt (1 / 2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
    have hf0_sq : (Real.sqrt (1 / 2) * besselJ0 (1 / 2)) ^ 2 ≤ 1 / 2 := by
      rw [mul_pow, hs2]
      have : besselJ0 (1 / 2) ^ 2 ≤ 1 := by
        rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) h0 2).trans_eq (one_pow 2)
      linarith
    have hfp : |(1 / (2 * Real.sqrt (1 / 2))) * besselJ0 (1 / 2) - Real.sqrt (1 / 2) * besselJ1 (1 / 2)| ≤
        1 / (2 * Real.sqrt (1 / 2)) + Real.sqrt (1 / 2) := by
      have ht1 : |(1 / (2 * Real.sqrt (1 / 2))) * besselJ0 (1 / 2)| ≤ 1 / (2 * Real.sqrt (1 / 2)) := by
        rw [abs_mul, abs_of_pos (by positivity)]
        exact (mul_le_mul_of_nonneg_left h0 (by positivity)).trans_eq (mul_one _)
      have ht2 : |Real.sqrt (1 / 2) * besselJ1 (1 / 2)| ≤ Real.sqrt (1 / 2) := by
        rw [abs_mul, abs_of_pos hspos]
        exact (mul_le_mul_of_nonneg_left h1 hspos.le).trans_eq (mul_one _)
      linarith [abs_sub ((1 / (2 * Real.sqrt (1 / 2))) * besselJ0 (1 / 2)) (Real.sqrt (1 / 2) * besselJ1 (1 / 2))]
    have h1sq : (1 / (2 * Real.sqrt (1 / 2)) + Real.sqrt (1 / 2)) ^ 2 = 2 := by
      field_simp; rw [hs2]; norm_num
    have hfp_sq : ((1 / (2 * Real.sqrt (1 / 2))) * besselJ0 (1 / 2) - Real.sqrt (1 / 2) * besselJ1 (1 / 2)) ^ 2 ≤ 2 := by
      rw [← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) hfp 2).trans_eq h1sq
    have hwq2 : (1 : ℝ) + 1 / (4 * (1 / 2 : ℝ) ^ 2) = 2 := by norm_num
    rw [hwq2]; linarith
  have hprod_ub : ∀ x ≥ (1 / 2 : ℝ), x * |besselJ0 x * besselJ1 x| ≤ 8 := fun x hx => by
    have hxpos : 0 < x := by linarith
    have hEx : E x ≤ 3 := (hE_anti x hx).trans hE_half_le
    have hwq1 : 1 ≤ wq x := by dsimp [wq]; linarith [show 0 ≤ 1 / (4 * x ^ 2) by positivity]
    have hfx2 : (f x) ^ 2 ≤ 3 := by
      dsimp [E] at hEx; nlinarith [sq_nonneg (f' x), sq_nonneg (f x)]
    have hfpx2 : (f' x) ^ 2 ≤ 3 := by
      dsimp [E] at hEx; nlinarith [sq_nonneg (f x)]
    have hsq2 : Real.sqrt x ^ 2 = x := Real.sq_sqrt hxpos.le
    have hJ02 : x * (besselJ0 x) ^ 2 ≤ 3 := by
      have : (f x) ^ 2 = x * (besselJ0 x) ^ 2 := by dsimp [f]; rw [mul_pow, hsq2]
      linarith
    have hJ1_eq : Real.sqrt x * besselJ1 x = (1 / (2 * Real.sqrt x)) * besselJ0 x - f' x := by
      dsimp [f']; ring
    have hJ12 : x * (besselJ1 x) ^ 2 ≤ 12 := by
      have h1 : (Real.sqrt x * besselJ1 x) ^ 2 ≤ 2 * ((1 / (2 * Real.sqrt x)) * besselJ0 x) ^ 2 + 2 * (f' x) ^ 2 := by
        rw [hJ1_eq]; nlinarith [sq_nonneg ((1 / (2 * Real.sqrt x)) * besselJ0 x + f' x)]
      have h2 : ((1 / (2 * Real.sqrt x)) * besselJ0 x) ^ 2 = (besselJ0 x) ^ 2 / (4 * x) := by
        field_simp; rw [hsq2]; ring
      have h3 : (besselJ0 x) ^ 2 / (4 * x) ≤ 1 / (4 * x ^ 2) * (x * (besselJ0 x) ^ 2) := by
        field_simp; rfl
      have h4 : 1 / (4 * x ^ 2) ≤ 1 := by
        rw [div_le_one (by positivity)]; nlinarith
      have h5 : (besselJ0 x) ^ 2 / (4 * x) ≤ 3 :=
        h3.trans ((mul_le_mul h4 hJ02 (by positivity) zero_le_one).trans_eq (one_mul 3))
      have h6 : (Real.sqrt x * besselJ1 x) ^ 2 = x * (besselJ1 x) ^ 2 := by rw [mul_pow, hsq2]
      linarith
    have ham : 2 * |besselJ0 x * besselJ1 x| ≤ (besselJ0 x) ^ 2 + (besselJ1 x) ^ 2 := by
      rw [abs_mul]; nlinarith [sq_nonneg (|besselJ0 x| - |besselJ1 x|), sq_abs (besselJ0 x), sq_abs (besselJ1 x)]
    nlinarith
  -- Monotone increasing E2(x) = f'(x)^2 / wq(x) + f(x)^2 ⇒ lower bound on x (J₀^2 + J₁^2)
  let E2 : ℝ → ℝ := fun x => (f' x) ^ 2 / wq x + (f x) ^ 2
  have hE2_d : ∀ x > 0, HasDerivAt E2 ((1 / (2 * x ^ 3 * (wq x) ^ 2)) * (f' x) ^ 2) x := fun x hx => by
    have hwq_pos : 0 < wq x := by dsimp [wq]; positivity
    have hwq : HasDerivAt wq (-1 / (2 * x ^ 3)) x := by
      have htmp := (hasDerivAt_const x (1 : ℝ)).add (((hasDerivAt_pow 2 x).const_mul 4).inv (by positivity))
      simp_rw [← one_div] at htmp
      refine htmp.congr_deriv ?_
      field_simp; ring
    have h1 := ((hf'_d x hx).pow 2).div hwq hwq_pos.ne'
    have h2 := (hf_d x hx).pow 2
    refine (h1.add h2).congr_deriv ?_
    change ((2 : ℝ) * f' x ^ 1 * -(wq x * f x) * wq x - f' x ^ 2 * (-1 / (2 * x ^ 3))) / wq x ^ 2 +
      (2 : ℝ) * f x ^ 1 * f' x = 1 / (2 * x ^ 3 * wq x ^ 2) * f' x ^ 2
    field_simp; ring
  have hE2_mono : ∀ x ≥ (1 / 2 : ℝ), E2 (1 / 2) ≤ E2 x := fun x hx => by
    refine monotoneOn_of_deriv_nonneg (convex_Ici (1 / 2))
      (fun y hy => (hE2_d y (by linarith [Set.mem_Ici.1 hy])).differentiableAt.continuousAt.continuousWithinAt)
      (fun y hy => by rw [interior_Ici] at hy; exact (hE2_d y (by linarith [hy.out])).differentiableAt.differentiableWithinAt)
      (fun y hy => by
        rw [interior_Ici] at hy
        have hypos : 0 < y := by linarith [hy.out]
        have hwqp : 0 < wq y := by dsimp [wq]; positivity
        rw [(hE2_d y hypos).deriv]; positivity)
      (by simp : (1 / 2 : ℝ) ∈ Set.Ici (1 / 2)) hx hx
  have hE2_half : (1 / 8 : ℝ) ≤ E2 (1 / 2) := by
    have hJ0h : (1 / 2 : ℝ) ≤ besselJ0 (1 / 2) := by
      have := besselJ0_abs_sub_le (1 / 2) 0
      have h00 : besselJ0 0 = 1 := by simp [besselJ0]
      rw [h00, sub_zero, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at this
      linarith [(abs_le.1 this).1]
    dsimp [E2, f, wq]
    have hs2 : Real.sqrt (1 / 2 : ℝ) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
    have hf_sq : (Real.sqrt (1 / 2) * besselJ0 (1 / 2)) ^ 2 = (1 / 2) * besselJ0 (1 / 2) ^ 2 := by
      rw [mul_pow, hs2]
    have hnn : 0 ≤ (f' (1 / 2)) ^ 2 / (1 + 1 / (4 * (1 / 2 : ℝ) ^ 2)) := by positivity
    rw [hf_sq]; nlinarith
  have hsum_lb : ∀ x ≥ (1 : ℝ), (1 / 16 : ℝ) ≤ x * ((besselJ0 x) ^ 2 + (besselJ1 x) ^ 2) := fun x hx => by
    have hxpos : 0 < x := by linarith
    have hwq1 : 1 ≤ wq x := by dsimp [wq]; linarith [show 0 ≤ 1 / (4 * x ^ 2) by positivity]
    have hE2x : (1 / 8 : ℝ) ≤ (f' x) ^ 2 + (f x) ^ 2 := by
      have := hE2_half.trans (hE2_mono x (by linarith))
      dsimp [E2] at this
      have hdiv : (f' x) ^ 2 / wq x ≤ (f' x) ^ 2 := div_le_self (sq_nonneg _) hwq1
      linarith
    have hsq2 : Real.sqrt x ^ 2 = x := Real.sq_sqrt hxpos.le
    have hfp_le : (f' x) ^ 2 ≤ (1 / (2 * x)) * (besselJ0 x) ^ 2 + 2 * x * (besselJ1 x) ^ 2 := by
      have h1 : (f' x) ^ 2 ≤ 2 * (1 / (2 * Real.sqrt x) * besselJ0 x) ^ 2 + 2 * (Real.sqrt x * besselJ1 x) ^ 2 := by
        dsimp [f']; nlinarith [sq_nonneg (1 / (2 * Real.sqrt x) * besselJ0 x + Real.sqrt x * besselJ1 x)]
      have h2 : 2 * (1 / (2 * Real.sqrt x) * besselJ0 x) ^ 2 = (1 / (2 * x)) * (besselJ0 x) ^ 2 := by
        field_simp; rw [hsq2]; ring
      have h3 : (Real.sqrt x * besselJ1 x) ^ 2 = x * (besselJ1 x) ^ 2 := by rw [mul_pow, hsq2]
      linarith
    have hfx_eq : (f x) ^ 2 = x * (besselJ0 x) ^ 2 := by dsimp [f]; rw [mul_pow, hsq2]
    have hcoeff : 1 / (2 * x) ≤ x := by rw [div_le_iff₀ (by positivity)]; nlinarith
    have hstep : (1 / (2 * x)) * (besselJ0 x) ^ 2 ≤ x * (besselJ0 x) ^ 2 :=
      mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
    linarith
  -- Integrate x*(J₀^2 + J₁^2) and x*(J₀^2 - J₁^2) over [a, 2a]!
  have hsum_int : a / 16 ≤ ∫ x in a..(2 * a), x * ((besselJ0 x) ^ 2 + (besselJ1 x) ^ 2) := by
    have hc1 : Continuous (fun _ : ℝ => (1 / 16 : ℝ)) := continuous_const
    have hc2 : Continuous (fun x : ℝ => x * ((besselJ0 x) ^ 2 + (besselJ1 x) ^ 2)) := by
      have := besselJ0_contDiff.continuous
      have h1c : Continuous besselJ1 := continuous_iff_continuousAt.2 fun t => (hasDerivAt_besselJ1 t).differentiableAt.continuousAt
      fun_prop
    have hm := intervalIntegral.integral_mono_on (μ := volume) (a := a) (b := 2 * a)
      (f := fun _ : ℝ => (1 / 16 : ℝ))
      (g := fun x : ℝ => x * ((besselJ0 x) ^ 2 + (besselJ1 x) ^ 2)) (by linarith)
      (hc1.intervalIntegrable a (2 * a)) (hc2.intervalIntegrable a (2 * a))
      (fun x hx => hsum_lb x (by linarith [hx.1]))
    rw [intervalIntegral.integral_const, smul_eq_mul] at hm
    linarith
  have hdiff_int : ∫ x in a..(2 * a), x * ((besselJ0 x) ^ 2 - (besselJ1 x) ^ 2) =
      (2 * a) * besselJ0 (2 * a) * besselJ1 (2 * a) - a * besselJ0 a * besselJ1 a := by
    have hd : ∀ x ∈ Set.uIcc a (2 * a),
        HasDerivAt (fun t => t * besselJ0 t * besselJ1 t) (x * ((besselJ0 x) ^ 2 - (besselJ1 x) ^ 2)) x := fun x _ => by
      have h2 := (hasDerivAt_mul_besselJ1 x).mul (hasDerivAt_besselJ0 x)
      have heq : (fun t => t * besselJ0 t * besselJ1 t) = fun t => (t * besselJ1 t) * besselJ0 t := by ext t; ring
      rw [heq]; exact h2.congr_deriv (by ring)
    have h1c : Continuous besselJ1 := continuous_iff_continuousAt.2 fun t => (hasDerivAt_besselJ1 t).differentiableAt.continuousAt
    have h0c : Continuous besselJ0 := besselJ0_contDiff.continuous
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous _).intervalIntegrable a (2 * a))
  have hbd1 := hprod_ub a (by linarith)
  have hbd2 := hprod_ub (2 * a) (by linarith)
  have hsub_le : ∫ x in a..(2 * a), x * ((besselJ0 x) ^ 2 - (besselJ1 x) ^ 2) ≤ 16 := by
    rw [hdiff_int]
    have ht1 : (2 * a) * besselJ0 (2 * a) * besselJ1 (2 * a) ≤ 8 := by
      have h1 := mul_le_mul_of_nonneg_left (le_abs_self (besselJ0 (2 * a) * besselJ1 (2 * a))) (by linarith : 0 ≤ 2 * a)
      linarith
    have ht2 : -(a * besselJ0 a * besselJ1 a) ≤ 8 := by
      have h1 := mul_le_mul_of_nonneg_left (neg_le_abs (besselJ0 a * besselJ1 a)) (by linarith : 0 ≤ a)
      linarith
    linarith
  have h1c : Continuous besselJ1 := continuous_iff_continuousAt.2 fun t => (hasDerivAt_besselJ1 t).differentiableAt.continuousAt
  have h0c : Continuous besselJ0 := besselJ0_contDiff.continuous
  have hcomb : (∫ x in a..(2 * a), x * ((besselJ0 x) ^ 2 + (besselJ1 x) ^ 2)) -
      (∫ x in a..(2 * a), x * ((besselJ0 x) ^ 2 - (besselJ1 x) ^ 2)) =
      2 * ∫ x in a..(2 * a), x * (besselJ1 x) ^ 2 := by
    rw [← intervalIntegral.integral_sub (μ := volume)
      (f := fun x => x * ((besselJ0 x) ^ 2 + (besselJ1 x) ^ 2))
      (g := fun x => x * ((besselJ0 x) ^ 2 - (besselJ1 x) ^ 2))
      ((by fun_prop : Continuous _).intervalIntegrable a (2 * a))
      ((by fun_prop : Continuous _).intervalIntegrable a (2 * a)),
      ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ => by ring
  have h2I : a / 16 - 16 ≤ 2 * ∫ x in a..(2 * a), x * (besselJ1 x) ^ 2 := by
    rw [← hcomb]; linarith
  linarith

end GeoDCP