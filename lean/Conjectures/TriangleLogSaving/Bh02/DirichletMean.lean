import Mathlib

noncomputable section
namespace Bh02Proof
open Filter Topology MeasureTheory Set Finset

private lemma log_div_ge_sub_div {m n M : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hmM : m ≤ M) (hnM : n ≤ M) (hne : m ≠ n) :
    ((max m n - min m n : ℕ) : ℝ) / (M : ℝ) ≤ |Real.log ((m : ℝ) / (n : ℝ))| := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hM0 : (0 : ℝ) < M := by exact_mod_cast (hm.trans hmM)
  have hkey : ∀ a b : ℕ, 1 ≤ a → a < b → b ≤ M →
      ((b - a : ℕ) : ℝ) / (M : ℝ) ≤ Real.log ((b : ℝ) / (a : ℝ)) := by
    intro a b ha hab hbM
    have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
    have hb0 : (0 : ℝ) < b := by exact_mod_cast (ha.trans hab.le)
    have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hb0 ha0)
    have hrew : 1 - ((b : ℝ) / (a : ℝ))⁻¹ = ((b - a : ℕ) : ℝ) / (b : ℝ) := by
      rw [Nat.cast_sub hab.le]
      field_simp
    rw [hrew] at hlog
    refine (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hb0 (by exact_mod_cast hbM)).trans hlog
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [min_eq_left hlt.le, max_eq_right hlt.le]
    have hpos : 0 ≤ Real.log ((n : ℝ) / (m : ℝ)) :=
      Real.log_nonneg ((one_le_div hm0).mpr (by exact_mod_cast hlt.le))
    have hneg : Real.log ((m : ℝ) / (n : ℝ)) = -Real.log ((n : ℝ) / (m : ℝ)) := by
      rw [← Real.log_inv, inv_div]
    rw [hneg, abs_neg, abs_of_nonneg hpos]
    exact hkey m n hm hlt hnM
  · rw [min_eq_right hgt.le, max_eq_left hgt.le]
    have hpos : 0 ≤ Real.log ((m : ℝ) / (n : ℝ)) :=
      Real.log_nonneg ((one_le_div hn0).mpr (by exact_mod_cast hgt.le))
    rw [abs_of_nonneg hpos]
    exact hkey n m hn hgt hmM

private lemma tri_fourier_le_div {ξ : ℝ} (hξ : ξ ≠ 0) :
    ‖∫ v in (-1 : ℝ)..1, ((1 - |v| : ℝ) : ℂ) * Complex.exp ((ξ * v : ℝ) * Complex.I)‖ ≤
      4 / ξ ^ 2 := by
  have hcos : (∫ v in (-1 : ℝ)..1, ((1 - |v| : ℝ) : ℂ) * Complex.exp ((ξ * v : ℝ) * Complex.I)) =
      ((2 * ∫ v in (0 : ℝ)..1, (1 - v) * Real.cos (ξ * v) : ℝ) : ℂ) := by
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (μ := volume) (a := (-1 : ℝ)) (b := (0 : ℝ)) (c := (1 : ℝ))
      (f := fun v => ((1 - |v| : ℝ) : ℂ) * Complex.exp ((ξ * v : ℝ) * Complex.I))
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _)).symm
    rw [hsplit]
    have hflip : (∫ v in (-1 : ℝ)..0, ((1 - |v| : ℝ) : ℂ) *
        Complex.exp ((ξ * v : ℝ) * Complex.I)) =
        ∫ v in (0 : ℝ)..1, ((1 - v : ℝ) : ℂ) *
          Complex.exp ((-(ξ * v) : ℝ) * Complex.I) := by
      have := intervalIntegral.integral_comp_neg
        (f := fun v => ((1 - |v| : ℝ) : ℂ) * Complex.exp ((ξ * v : ℝ) * Complex.I))
        (a := (0 : ℝ)) (b := (1 : ℝ))
      rw [neg_zero] at this
      rw [← this]
      refine intervalIntegral.integral_congr fun v hv => ?_
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hv
      simp [abs_of_nonneg hv.1]
    have hpos : (∫ v in (0 : ℝ)..1, ((1 - |v| : ℝ) : ℂ) *
        Complex.exp ((ξ * v : ℝ) * Complex.I)) =
        ∫ v in (0 : ℝ)..1, ((1 - v : ℝ) : ℂ) * Complex.exp ((ξ * v : ℝ) * Complex.I) := by
      refine intervalIntegral.integral_congr fun v hv => ?_
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hv
      rw [abs_of_nonneg hv.1]
    rw [hflip, hpos, ← intervalIntegral.integral_add
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    calc (∫ x in (0 : ℝ)..1,
            ((1 - x : ℝ) : ℂ) * Complex.exp ((-(ξ * x) : ℝ) * Complex.I) +
              ((1 - x : ℝ) : ℂ) * Complex.exp ((ξ * x : ℝ) * Complex.I))
        = ∫ x in (0 : ℝ)..1, ((2 * ((1 - x) * Real.cos (ξ * x)) : ℝ) : ℂ) := by
          refine intervalIntegral.integral_congr fun v _ => ?_
          have he : Complex.exp ((ξ * v : ℝ) * Complex.I) +
              Complex.exp ((-(ξ * v) : ℝ) * Complex.I) = ((2 * Real.cos (ξ * v) : ℝ) : ℂ) := by
            rw [Complex.exp_mul_I, Complex.exp_mul_I]
            push_cast
            rw [Complex.cos_neg, Complex.sin_neg]
            ring
          calc ((1 - v : ℝ) : ℂ) * Complex.exp ((-(ξ * v) : ℝ) * Complex.I) +
                ((1 - v : ℝ) : ℂ) * Complex.exp ((ξ * v : ℝ) * Complex.I)
              = ((1 - v : ℝ) : ℂ) * (Complex.exp ((ξ * v : ℝ) * Complex.I) +
                  Complex.exp ((-(ξ * v) : ℝ) * Complex.I)) := by ring
            _ = ((1 - v : ℝ) : ℂ) * ((2 * Real.cos (ξ * v) : ℝ) : ℂ) := by rw [he]
            _ = ((2 * ((1 - v) * Real.cos (ξ * v)) : ℝ) : ℂ) := by push_cast; ring
      _ = 2 * ∫ v in (0 : ℝ)..1, (((1 - v) * Real.cos (ξ * v) : ℝ) : ℂ) := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun v _ => by push_cast; ring
      _ = 2 * ↑(∫ v in (0 : ℝ)..1, (1 - v) * Real.cos (ξ * v)) := by
          rw [intervalIntegral.integral_ofReal]
      _ = ((2 * ∫ v in (0 : ℝ)..1, (1 - v) * Real.cos (ξ * v) : ℝ) : ℂ) := by push_cast; ring
  have hval : (∫ v in (0 : ℝ)..1, (1 - v) * Real.cos (ξ * v)) =
      (1 - Real.cos ξ) / ξ ^ 2 := by
    have hF : ∀ v ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun x => (1 - x) * Real.sin (ξ * x) / ξ - Real.cos (ξ * x) / ξ ^ 2)
          ((1 - v) * Real.cos (ξ * v)) v := by
      intro v _
      have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) v := by
        simpa using (hasDerivAt_id v).const_sub (1 : ℝ)
      have h2 : HasDerivAt (fun x : ℝ => Real.sin (ξ * x)) (Real.cos (ξ * v) * ξ) v :=
        (Real.hasDerivAt_sin (ξ * v)).comp v (by simpa using (hasDerivAt_id v).const_mul ξ)
      have h3 : HasDerivAt (fun x : ℝ => Real.cos (ξ * x)) (-Real.sin (ξ * v) * ξ) v :=
        (Real.hasDerivAt_cos (ξ * v)).comp v (by simpa using (hasDerivAt_id v).const_mul ξ)
      exact (((h1.mul h2).div_const ξ).sub (h3.div_const (ξ ^ 2))).congr_deriv (by field_simp; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    simp only [sub_self, zero_mul, zero_div, zero_sub, mul_one, mul_zero, Real.sin_zero,
      Real.cos_zero]
    ring
  rw [hcos, hval, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by
    have := Real.cos_le_one ξ
    positivity)]
  have h1 : 1 - Real.cos ξ ≤ 2 := by linarith [Real.neg_one_le_cos ξ]
  rw [mul_div_assoc']
  gcongr
  linarith

private lemma tri_fourier_le_one (ξ : ℝ) :
    ‖∫ v in (-1 : ℝ)..1, ((1 - |v| : ℝ) : ℂ) * Complex.exp ((ξ * v : ℝ) * Complex.I)‖ ≤ 1 := by
  have h : (∫ v in (-1 : ℝ)..1, ‖((1 - |v| : ℝ) : ℂ) * Complex.exp ((ξ * v : ℝ) * Complex.I)‖) =
      ∫ v in (-1 : ℝ)..1, (1 - |v|) := by
    apply intervalIntegral.integral_congr
    intro v hv
    dsimp only
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hv
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (by linarith [abs_le.mpr hv])]
  have hval : (∫ v in (-1 : ℝ)..1, (1 - |v|)) = 1 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (b := (0 : ℝ)) ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    have hl : (∫ v in (-1 : ℝ)..0, (1 - |v|)) = ∫ v in (-1 : ℝ)..0, (1 + v) := by
      refine intervalIntegral.integral_congr fun v hv => ?_
      rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hv
      rw [abs_of_nonpos hv.2]; ring
    have hr : (∫ v in (0 : ℝ)..1, (1 - |v|)) = ∫ v in (0 : ℝ)..1, (1 - v) := by
      refine intervalIntegral.integral_congr fun v hv => ?_
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hv
      rw [abs_of_nonneg hv.1]
    rw [hl, hr]
    have h1 : (∫ v in (-1 : ℝ)..0, (1 + v)) = 1 / 2 := by
      have hF : ∀ v ∈ uIcc (-1 : ℝ) 0, HasDerivAt (fun x : ℝ => x + x ^ 2 / 2) (1 + v) v := by
        intro v _
        exact ((hasDerivAt_id v).add ((hasDerivAt_pow 2 v).div_const 2)).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
        ((by fun_prop : Continuous _).intervalIntegrable _ _)]
      norm_num
    have h2 : (∫ v in (0 : ℝ)..1, (1 - v)) = 1 / 2 := by
      have hF : ∀ v ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun x : ℝ => x - x ^ 2 / 2) (1 - v) v := by
        intro v _
        exact ((hasDerivAt_id v).sub ((hasDerivAt_pow 2 v).div_const 2)).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
        ((by fun_prop : Continuous _).intervalIntegrable _ _)]
      norm_num
    linarith
  exact (intervalIntegral.norm_integral_le_integral_norm (by norm_num : (-1 : ℝ) ≤ 1)).trans
    (by rw [h, hval])

private lemma sum_inv_sq_le_two (M : ℕ) :
    (∑ k ∈ Finset.Icc 1 M, ((k : ℝ) ^ 2)⁻¹) ≤ 2 := by
  by_cases hM : M = 0
  · subst hM; norm_num
  have h1 : ∀ n : ℕ, 1 ≤ n → (∑ k ∈ Finset.Icc 1 n, ((k : ℝ) ^ 2)⁻¹) ≤ 2 - (n : ℝ)⁻¹ := by
    intro n hn
    induction n with
    | zero => omega
    | succ m ih =>
      by_cases hm : m = 0
      · subst hm; norm_num
      · have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp)]
        have ihm := ih (by omega)
        have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
        have hstep : (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ (m : ℝ)⁻¹ - ((m + 1 : ℕ) : ℝ)⁻¹ := by
          push_cast
          have ha : 0 < (m : ℝ) := by linarith
          have hb : 0 < (m : ℝ) + 1 := by linarith
          have : (m : ℝ)⁻¹ - ((m : ℝ) + 1)⁻¹ = ((m : ℝ) * ((m : ℝ) + 1))⁻¹ := by field_simp; ring
          rw [this]
          exact inv_anti₀ (by positivity) (by nlinarith)
        linarith
  have := h1 M (by omega)
  have hpos : (0 : ℝ) ≤ (M : ℝ)⁻¹ := by positivity
  linarith

theorem dirichlet_mean_square (a : ℕ → ℂ) (M : ℕ) (hM : 1 ≤ M) (U : ℝ)
    (hU : (M : ℝ) ≤ U) :
    (∫ t in U..(2 * U), ‖∑ m ∈ Finset.Icc 1 M, a m * (m : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2) ≤
      34 * U * ∑ m ∈ Finset.Icc 1 M, ‖a m‖ ^ 2 := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hU0 : 0 < U := hM0.trans_le hU
  let S := Finset.Icc 1 M
  let P : ℝ → ℂ := fun t => ∑ m ∈ S, a m * (m : ℂ) ^ (-(t : ℂ) * Complex.I)
  have hPcont : Continuous P := by
    refine continuous_finsetSum _ fun m hm => ?_
    have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hm).1; omega)
    exact continuous_const.mul
      ((Complex.continuous_ofReal.neg.mul continuous_const).const_cpow (Or.inl hm0))
  have hle1 : (∫ t in U..(2 * U), ‖P t‖ ^ 2) ≤
      2 * U * ∫ v in (-1 : ℝ)..1, (1 - |v|) * ‖P (3 * U / 2 + U * v)‖ ^ 2 := by
    have hsub : (∫ t in U..(2 * U), ‖P t‖ ^ 2) =
        U * ∫ v in (-(1 / 2) : ℝ)..(1 / 2), ‖P (3 * U / 2 + U * v)‖ ^ 2 := by
      have hc := intervalIntegral.integral_comp_mul_add
        (f := fun t => ‖P t‖ ^ 2) hU0.ne' (3 * U / 2) (a := -(1 / 2 : ℝ)) (b := 1 / 2)
      rw [show U * -(1 / 2) + 3 * U / 2 = U by ring,
        show U * (1 / 2) + 3 * U / 2 = 2 * U by ring, smul_eq_mul] at hc
      have hc' : (∫ x in U..(2 * U), ‖P x‖ ^ 2) =
          U * ∫ x in (-(1 / 2) : ℝ)..(1 / 2), ‖P (U * x + 3 * U / 2)‖ ^ 2 := by
        rw [hc, mul_inv_cancel_left₀ hU0.ne']
      calc (∫ t in U..(2 * U), ‖P t‖ ^ 2)
          = U * ∫ x in (-(1 / 2) : ℝ)..(1 / 2), ‖P (U * x + 3 * U / 2)‖ ^ 2 := hc'
        _ = U * ∫ v in (-(1 / 2) : ℝ)..(1 / 2), ‖P (3 * U / 2 + U * v)‖ ^ 2 :=
            congrArg (U * ·) (intervalIntegral.integral_congr fun v _ =>
              congrArg (fun r => ‖P r‖ ^ 2) (add_comm (U * v) (3 * U / 2)))
    rw [hsub]
    have hc_base : Continuous (fun v : ℝ => (1 - |v|) * ‖P (3 * U / 2 + U * v)‖ ^ 2) :=
      (continuous_const.sub continuous_abs).mul
        ((hPcont.comp (continuous_const.add (continuous_const.mul continuous_id))).norm.pow 2)
    have hstep1 : (∫ v in (-(1 / 2) : ℝ)..(1 / 2), ‖P (3 * U / 2 + U * v)‖ ^ 2) ≤
        2 * ∫ v in (-(1 / 2) : ℝ)..(1 / 2), (1 - |v|) * ‖P (3 * U / 2 + U * v)‖ ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      have hc0 : Continuous (fun v : ℝ => ‖P (3 * U / 2 + U * v)‖ ^ 2) :=
        (hPcont.comp (continuous_const.add (continuous_const.mul continuous_id))).norm.pow 2
      refine intervalIntegral.integral_mono_on (by norm_num)
        (hc0.intervalIntegrable _ _)
        ((continuous_const.mul hc_base).intervalIntegrable _ _) fun v hv => ?_
      have habs : |v| ≤ 1 / 2 := abs_le.mpr hv
      nlinarith [sq_nonneg ‖P (3 * U / 2 + U * v)‖]
    have hstep2 : (∫ v in (-(1 / 2) : ℝ)..(1 / 2), (1 - |v|) * ‖P (3 * U / 2 + U * v)‖ ^ 2) ≤
        ∫ v in (-1 : ℝ)..1, (1 - |v|) * ‖P (3 * U / 2 + U * v)‖ ^ 2 := by
      have hnn : ∀ v ∈ Icc (-1 : ℝ) 1, 0 ≤ (1 - |v|) * ‖P (3 * U / 2 + U * v)‖ ^ 2 := by
        intro v hv; exact mul_nonneg (by linarith [abs_le.mpr hv]) (sq_nonneg _)
      have ha : 0 ≤ ∫ v in (-1 : ℝ)..(-(1 / 2)), (1 - |v|) * ‖P (3 * U / 2 + U * v)‖ ^ 2 :=
        intervalIntegral.integral_nonneg (by norm_num) fun v hv => hnn v ⟨hv.1, by linarith [hv.2]⟩
      have hb : 0 ≤ ∫ v in (1 / 2 : ℝ)..1, (1 - |v|) * ‖P (3 * U / 2 + U * v)‖ ^ 2 :=
        intervalIntegral.integral_nonneg (by norm_num) fun v hv => hnn v ⟨by linarith [hv.1], hv.2⟩
      have hsp1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (f := fun v => (1 - |v|) * ‖P (3 * U / 2 + U * v)‖ ^ 2)
        (a := (-1 : ℝ)) (b := -(1 / 2)) (c := (1 / 2))
        (hc_base.intervalIntegrable _ _)
        (hc_base.intervalIntegrable _ _)
      have hsp2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (f := fun v => (1 - |v|) * ‖P (3 * U / 2 + U * v)‖ ^ 2)
        (a := (-1 : ℝ)) (b := (1 / 2)) (c := (1 : ℝ))
        (hc_base.intervalIntegrable _ _)
        (hc_base.intervalIntegrable _ _)
      linarith
    nlinarith
  have hexp : ((∫ v in (-1 : ℝ)..1, (1 - |v|) * ‖P (3 * U / 2 + U * v)‖ ^ 2 : ℝ) : ℂ) =
      ∑ m ∈ S, ∑ n ∈ S,
        a m * star (a n) *
          Complex.exp (((3 * U / 2 * Real.log ((n : ℝ) / (m : ℝ)) : ℝ) : ℂ) * Complex.I) *
          ∫ v in (-1 : ℝ)..1,
            ((1 - |v| : ℝ) : ℂ) *
              Complex.exp (((U * Real.log ((n : ℝ) / (m : ℝ)) * v : ℝ) : ℂ) * Complex.I) := by
    rw [← intervalIntegral.integral_ofReal]
    have hpoint : ∀ v : ℝ, (((1 - |v|) * ‖P (3 * U / 2 + U * v)‖ ^ 2 : ℝ) : ℂ) =
        ∑ m ∈ S, ∑ n ∈ S,
          a m * star (a n) *
            Complex.exp (((3 * U / 2 * Real.log ((n : ℝ) / (m : ℝ)) : ℝ) : ℂ) * Complex.I) *
            (((1 - |v| : ℝ) : ℂ) *
              Complex.exp (((U * Real.log ((n : ℝ) / (m : ℝ)) * v : ℝ) : ℂ) * Complex.I)) := by
      intro v
      set t := 3 * U / 2 + U * v
      have hsq : ((‖P t‖ ^ 2 : ℝ) : ℂ) = P t * star (P t) := by
        rw [Complex.sq_norm, ← Complex.mul_conj, Complex.star_def]
      rw [Complex.ofReal_mul, hsq]
      change ((1 - |v| : ℝ) : ℂ) * ((∑ m ∈ S, a m * (m : ℂ) ^ (-(t : ℂ) * Complex.I)) *
        star (∑ n ∈ S, a n * (n : ℂ) ^ (-(t : ℂ) * Complex.I))) = _
      rw [star_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hm0 : (0 : ℝ) < m := by exact_mod_cast (Finset.mem_Icc.mp hm).1
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
      have hcpow_m : (m : ℂ) ^ (-(t : ℂ) * Complex.I) =
          Complex.exp (((-t * Real.log m : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.ofReal_natCast, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hm0.ne'),
          ← Complex.ofReal_log hm0.le]
        congr 1; push_cast; ring
      have hcpow_n : star ((n : ℂ) ^ (-(t : ℂ) * Complex.I)) =
          Complex.exp (((t * Real.log n : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.ofReal_natCast, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hn0.ne'),
          Complex.star_def, ← Complex.exp_conj, ← Complex.ofReal_log hn0.le]
        congr 1
        rw [map_mul, map_mul, Complex.conj_ofReal, map_neg, Complex.conj_ofReal, Complex.conj_I,
          Complex.ofReal_mul]
        ring
      rw [star_mul', hcpow_m, hcpow_n]
      have hexp_eq : Complex.exp (((-t * Real.log m : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((t * Real.log n : ℝ) : ℂ) * Complex.I) =
          Complex.exp (((3 * U / 2 * Real.log ((n : ℝ) / (m : ℝ)) : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((U * Real.log ((n : ℝ) / (m : ℝ)) * v : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_add, ← Complex.exp_add, Real.log_div hn0.ne' hm0.ne']
        congr 1; dsimp only [t]; push_cast; ring
      calc ((1 - |v| : ℝ) : ℂ) * (a m * Complex.exp (((-t * Real.log m : ℝ) : ℂ) * Complex.I) *
            (star (a n) * Complex.exp (((t * Real.log n : ℝ) : ℂ) * Complex.I)))
          = a m * star (a n) * (Complex.exp (((-t * Real.log m : ℝ) : ℂ) * Complex.I) *
              Complex.exp (((t * Real.log n : ℝ) : ℂ) * Complex.I)) * ((1 - |v| : ℝ) : ℂ) := by ring
        _ = _ := by rw [hexp_eq]; ring
    simp_rw [hpoint]
    rw [intervalIntegral.integral_finsetSum (fun m _ =>
      (by fun_prop : Continuous _).intervalIntegrable _ _)]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [intervalIntegral.integral_finsetSum (fun n _ =>
      (by fun_prop : Continuous _).intervalIntegrable _ _)]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [intervalIntegral.integral_const_mul]
  let K : ℕ → ℕ → ℝ := fun m n =>
    if m = n then 1 else 4 / (((max m n - min m n : ℕ) : ℝ) ^ 2)
  have hK_symm : ∀ m n, K m n = K n m := by
    intro m n
    dsimp only [K]
    by_cases h : m = n
    · simp [h]
    · simp [h, Ne.symm h, max_comm, min_comm]
  have hK_nn : ∀ m n, 0 ≤ K m n := fun m n => by dsimp only [K]; split_ifs <;> positivity
  have hbound : (∫ v in (-1 : ℝ)..1, (1 - |v|) * ‖P (3 * U / 2 + U * v)‖ ^ 2) ≤
      ∑ m ∈ S, ∑ n ∈ S, ‖a m‖ * ‖a n‖ * K m n := by
    have hnorm_eq : (∫ v in (-1 : ℝ)..1, (1 - |v|) * ‖P (3 * U / 2 + U * v)‖ ^ 2) ≤
        ‖((∫ v in (-1 : ℝ)..1, (1 - |v|) * ‖P (3 * U / 2 + U * v)‖ ^ 2 : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact le_abs_self _
    refine hnorm_eq.trans ?_
    rw [hexp]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
    rw [norm_mul, norm_mul, norm_mul, norm_star, Complex.norm_exp_ofReal_mul_I, mul_one]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    dsimp only [K]
    by_cases hmn : m = n
    · simp only [hmn, ↓reduceIte]
      exact tri_fourier_le_one _
    · simp only [hmn, ↓reduceIte]
      have hlog := log_div_ge_sub_div (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hm).1
        (Finset.mem_Icc.mp hn).2 (Finset.mem_Icc.mp hm).2 (Ne.symm hmn)
      have hdiff_pos : 0 < ((max n m - min n m : ℕ) : ℝ) := by
        exact_mod_cast (by
          have : min n m < max n m := lt_of_le_of_ne (min_le_max) (by
            intro heq
            have h1 : n ≤ m := le_trans (le_max_left n m) (heq.symm.le.trans (min_le_right n m))
            have h2 : m ≤ n := le_trans (le_max_right n m) (heq.symm.le.trans (min_le_left n m))
            exact hmn (le_antisymm h2 h1))
          omega : 0 < max n m - min n m)
      have hξ_ge : ((max m n - min m n : ℕ) : ℝ) ≤ |U * Real.log ((n : ℝ) / (m : ℝ))| := by
        rw [abs_mul, abs_of_pos hU0, max_comm m n, min_comm m n]
        calc ((max n m - min n m : ℕ) : ℝ)
            = M * (((max n m - min n m : ℕ) : ℝ) / M) := by field_simp
          _ ≤ U * |Real.log ((n : ℝ) / (m : ℝ))| := mul_le_mul hU hlog (by positivity) hU0.le
      have hξ_ne : U * Real.log ((n : ℝ) / (m : ℝ)) ≠ 0 := by
        intro h0; rw [h0, abs_zero] at hξ_ge
        rw [max_comm m n, min_comm m n] at hξ_ge
        linarith
      refine (tri_fourier_le_div hξ_ne).trans ?_
      rw [← sq_abs (U * Real.log ((n : ℝ) / (m : ℝ)))]
      gcongr
      rw [max_comm m n, min_comm m n] at hξ_ge ⊢
      exact sq_pos_of_pos hdiff_pos
  have hrow : ∀ m ∈ S, ∑ n ∈ S, K m n ≤ 17 := by
    intro m hm
    have hsplit : ∑ n ∈ S, K m n = 1 +
        ∑ n ∈ S.filter (fun n => n < m), 4 / (((m - n : ℕ) : ℝ) ^ 2) +
        ∑ n ∈ S.filter (fun n => m < n), 4 / (((n - m : ℕ) : ℝ) ^ 2) := by
      have hpart : ∑ n ∈ S, K m n = K m m + ∑ n ∈ S.erase m, K m n :=
        (Finset.add_sum_erase S (K m) hm).symm
      rw [hpart, show K m m = 1 by simp [K]]
      have hsplit2 : S.erase m = S.filter (fun n => n < m) ∪ S.filter (fun n => m < n) := by
        ext n
        simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro ⟨hne, hn⟩
          exact (lt_or_gt_of_ne hne).imp (fun h => ⟨hn, h⟩) (fun h => ⟨hn, h⟩)
        · rintro (⟨hn, h⟩ | ⟨hn, h⟩) <;> exact ⟨by omega, hn⟩
      rw [hsplit2, Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega)]
      rw [add_assoc]
      congr 1
      congr 1
      · refine Finset.sum_congr rfl fun n hn => ?_
        have hlt : n < m := (Finset.mem_filter.mp hn).2
        simp only [K, ne_of_gt hlt, ↓reduceIte, max_eq_left hlt.le, min_eq_right hlt.le]
      · refine Finset.sum_congr rfl fun n hn => ?_
        have hgt : m < n := (Finset.mem_filter.mp hn).2
        simp only [K, ne_of_lt hgt, ↓reduceIte, max_eq_right hgt.le, min_eq_left hgt.le]
    have hleft : (∑ n ∈ S.filter (fun n => n < m), 4 / (((m - n : ℕ) : ℝ) ^ 2)) ≤ 8 := by
      have hsub : (S.filter (fun n => n < m)).image (fun n => m - n) ⊆ Finset.Icc 1 M := by
        intro k hk
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk
        have hn1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
        have hlt := (Finset.mem_filter.mp hn).2
        have hmM := (Finset.mem_Icc.mp hm).2
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hinj : Set.InjOn (fun n => m - n) (S.filter (fun n => n < m)) := by
        intro n1 h1 n2 h2 heq
        have l1 := (Finset.mem_filter.mp h1).2
        have l2 := (Finset.mem_filter.mp h2).2
        dsimp only at heq
        omega
      calc (∑ n ∈ S.filter (fun n => n < m), 4 / (((m - n : ℕ) : ℝ) ^ 2))
          = ∑ k ∈ (S.filter (fun n => n < m)).image (fun n => m - n), 4 * ((k : ℝ) ^ 2)⁻¹ := by
            rw [Finset.sum_image hinj]
            refine Finset.sum_congr rfl fun n _ => by rw [div_eq_mul_inv]
        _ ≤ ∑ k ∈ Finset.Icc 1 M, 4 * ((k : ℝ) ^ 2)⁻¹ :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ = 4 * ∑ k ∈ Finset.Icc 1 M, ((k : ℝ) ^ 2)⁻¹ := (Finset.mul_sum ..).symm
        _ ≤ 4 * 2 := mul_le_mul_of_nonneg_left (sum_inv_sq_le_two M) (by norm_num)
        _ = 8 := by norm_num
    have hright : (∑ n ∈ S.filter (fun n => m < n), 4 / (((n - m : ℕ) : ℝ) ^ 2)) ≤ 8 := by
      have hsub : (S.filter (fun n => m < n)).image (fun n => n - m) ⊆ Finset.Icc 1 M := by
        intro k hk
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk
        have hnM := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2
        have hgt := (Finset.mem_filter.mp hn).2
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hinj : Set.InjOn (fun n => n - m) (S.filter (fun n => m < n)) := by
        intro n1 h1 n2 h2 heq
        have l1 := (Finset.mem_filter.mp h1).2
        have l2 := (Finset.mem_filter.mp h2).2
        dsimp only at heq
        omega
      calc (∑ n ∈ S.filter (fun n => m < n), 4 / (((n - m : ℕ) : ℝ) ^ 2))
          = ∑ k ∈ (S.filter (fun n => m < n)).image (fun n => n - m), 4 * ((k : ℝ) ^ 2)⁻¹ := by
            rw [Finset.sum_image hinj]
            refine Finset.sum_congr rfl fun n _ => by rw [div_eq_mul_inv]
        _ ≤ ∑ k ∈ Finset.Icc 1 M, 4 * ((k : ℝ) ^ 2)⁻¹ :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ = 4 * ∑ k ∈ Finset.Icc 1 M, ((k : ℝ) ^ 2)⁻¹ := (Finset.mul_sum ..).symm
        _ ≤ 4 * 2 := mul_le_mul_of_nonneg_left (sum_inv_sq_le_two M) (by norm_num)
        _ = 8 := by norm_num
    linarith
  have hamgm : (∑ m ∈ S, ∑ n ∈ S, ‖a m‖ * ‖a n‖ * K m n) ≤ 17 * ∑ m ∈ S, ‖a m‖ ^ 2 := by
    have h1 : (∑ m ∈ S, ∑ n ∈ S, ‖a m‖ * ‖a n‖ * K m n) ≤
        ∑ m ∈ S, ∑ n ∈ S, ((‖a m‖ ^ 2 + ‖a n‖ ^ 2) / 2) * K m n :=
      Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun n _ =>
        mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (‖a m‖ - ‖a n‖)]) (hK_nn m n)
    have h2 : (∑ m ∈ S, ∑ n ∈ S, ((‖a m‖ ^ 2 + ‖a n‖ ^ 2) / 2) * K m n) =
        ∑ m ∈ S, ‖a m‖ ^ 2 * ∑ n ∈ S, K m n := by
      simp_rw [add_div, add_mul, Finset.sum_add_distrib]
      have hswap : (∑ m ∈ S, ∑ n ∈ S, ‖a n‖ ^ 2 / 2 * K m n) =
          ∑ m ∈ S, ∑ n ∈ S, ‖a m‖ ^ 2 / 2 * K m n := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
        rw [hK_symm]
      rw [hswap]
      simp_rw [← Finset.sum_add_distrib, ← add_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => by ring
    refine h1.trans (h2.le.trans ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm => ?_
    calc ‖a m‖ ^ 2 * ∑ n ∈ S, K m n ≤ ‖a m‖ ^ 2 * 17 :=
          mul_le_mul_of_nonneg_left (hrow m hm) (sq_nonneg _)
      _ = 17 * ‖a m‖ ^ 2 := by ring
  calc (∫ t in U..(2 * U), ‖P t‖ ^ 2)
      ≤ 2 * U * ∫ v in (-1 : ℝ)..1, (1 - |v|) * ‖P (3 * U / 2 + U * v)‖ ^ 2 := hle1
    _ ≤ 2 * U * (17 * ∑ m ∈ S, ‖a m‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (hbound.trans hamgm) (by positivity)
    _ = 34 * U * ∑ m ∈ S, ‖a m‖ ^ 2 := by ring

end Bh02Proof
