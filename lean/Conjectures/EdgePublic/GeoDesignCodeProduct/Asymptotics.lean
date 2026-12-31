import Conjectures.EdgePublic.GeoDesignCodeProduct.Hankel

namespace GeoDCP

open MeasureTheory Complex Filter Topology Set
open scoped FourierTransform RealInnerProductSpace ContDiff

/-! ### Part 4b: Square-kernel guard for `C → D`, both directions `D_to_C` and `C_to_D`, and final limit -/

/-- For `k' ≥ 10^6`, there exists a degree-`≤ k'` nonnegative Legendre polynomial `Q(u) = ∑ q_l P_l(u)`
    with `q_0 ≤ 2`, `Q(1) ≤ 2 k'^2`, `Q(cos θ) ≥ c k'^2` on `[0, 2048/k']`, and `Q(cos θ) ≥ c / (k' θ^3)`
    on `[2048/k', k'^{-85/100}]`! -/
private lemma iter2_lin2_mul {q : ℝ → ℝ} (hq : ContDiff ℝ (⊤ : ℕ∞) q) (t : ℝ) :
    iteratedDeriv 2 (fun x => 2 * x * q x) t = 2 * t * iteratedDeriv 2 q t + 4 * iteratedDeriv 1 q t := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => 2 * x) := contDiff_const.mul contDiff_id
  have he := iteratedDeriv_mul (f := fun x : ℝ => 2 * x) (g := q) (n := 2) (x := t)
    (h1.contDiffAt.of_le (by simp)) (hq.contDiffAt.of_le (by simp))
  have hd1 : iteratedDeriv 1 (fun x : ℝ => 2 * x) t = 2 := by
    rw [iteratedDeriv_one]; exact (((hasDerivAt_id t).const_mul 2).congr_deriv (by ring)).deriv
  have hd2 : iteratedDeriv 2 (fun x : ℝ => 2 * x) t = 0 := by
    rw [iteratedDeriv_succ', show deriv (fun x : ℝ => 2 * x) = fun _ => 2 from
      funext fun x => (((hasDerivAt_id x).const_mul 2).congr_deriv (by ring)).deriv]
    simp
  rw [show (fun x => 2 * x * q x) = (fun x : ℝ => 2 * x) * q from rfl, he,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_zero, Nat.sub_self, iteratedDeriv_zero,
    show Nat.choose 2 1 = 2 by decide, show 2 - 1 = 1 by decide, Nat.cast_ofNat, hd1, hd2]; ring

private lemma sq_guard_herr_dom {k' : ℕ} (hk_big : (10 ^ 12 : ℝ) ≤ (k' : ℝ)) {θ : ℝ}
    (hθ0 : 0 < θ) (hθ_bd : θ ≤ 2 * (k' : ℝ) ^ (-(85 : ℝ) / 100)) :
    4 * (k' : ℝ) / θ + 4 * (k' : ℝ) ^ 5 * θ ^ 4 + 4 * (k' : ℝ) ^ 3 * θ ^ 2 ≤
      1 / (1024 * θ ^ 3) := by
  have hkpos : (0 : ℝ) < (k' : ℝ) := by linarith only [hk_big]
  have hA : (k' : ℝ) * θ ^ 2 ≤ 1 / 16384 := by
    have h1 : (k' : ℝ) * θ ^ 2 ≤ 4 * (k' : ℝ) ^ (-(7 : ℝ) / 10) := by
      calc (k' : ℝ) * θ ^ 2 ≤ (k' : ℝ) ^ (1 : ℝ) * (2 * (k' : ℝ) ^ (-(85 : ℝ) / 100)) ^ 2 := by
            rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hθ0.le hθ_bd 2) hkpos.le
        _ = 4 * ((k' : ℝ) ^ (1 : ℝ) * ((k' : ℝ) ^ (-(85 : ℝ) / 100)) ^ 2) := by ring
        _ = 4 * (k' : ℝ) ^ (-(7 : ℝ) / 10) := by
            congr 1; rw [← Real.rpow_natCast, ← Real.rpow_mul hkpos.le, ← Real.rpow_add hkpos]; norm_num
    have h2 : (4 * 16384 : ℝ) ≤ (k' : ℝ) ^ ((7 : ℝ) / 10) := by
      have h10 : (10 ^ 8 : ℝ) ≤ (k' : ℝ) ^ ((7 : ℝ) / 10) := by
        have := Real.rpow_le_rpow (by positivity) hk_big (by norm_num : (0 : ℝ) ≤ 7 / 10)
        have hval : (10 ^ 8 : ℝ) ≤ ((10 ^ 12 : ℝ) : ℝ) ^ ((7 : ℝ) / 10) := by
          rw [show (10 ^ 12 : ℝ) = (10 : ℝ) ^ (12 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
            show (10 ^ 8 : ℝ) = (10 : ℝ) ^ (8 : ℝ) by norm_num]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        linarith only [this, hval]
      linarith only [h10]
    exact h1.trans <| by
      rw [show (-(7 : ℝ) / 10) = -((7 : ℝ) / 10) by ring, Real.rpow_neg hkpos.le,
        show 4 * ((k' : ℝ) ^ ((7 : ℝ) / 10))⁻¹ = 4 / (k' : ℝ) ^ ((7 : ℝ) / 10) by ring,
        div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [h2]
  have hB : (k' : ℝ) ^ 5 * θ ^ 7 ≤ 1 / 16384 := by
    have h1 : (k' : ℝ) ^ 5 * θ ^ 7 ≤ 128 * (k' : ℝ) ^ (-(95 : ℝ) / 100) := by
      calc (k' : ℝ) ^ 5 * θ ^ 7 ≤ (k' : ℝ) ^ (5 : ℝ) * (2 * (k' : ℝ) ^ (-(85 : ℝ) / 100)) ^ 7 := by
            rw [show (k' : ℝ) ^ 5 = (k' : ℝ) ^ (5 : ℝ) by norm_cast]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hθ0.le hθ_bd 7) (by positivity)
        _ = 128 * ((k' : ℝ) ^ (5 : ℝ) * ((k' : ℝ) ^ (-(85 : ℝ) / 100)) ^ 7) := by ring
        _ = 128 * (k' : ℝ) ^ (-(95 : ℝ) / 100) := by
            congr 1; rw [← Real.rpow_natCast, ← Real.rpow_mul hkpos.le, ← Real.rpow_add hkpos]; norm_num
    have h2 : (128 * 16384 : ℝ) ≤ (k' : ℝ) ^ ((95 : ℝ) / 100) := by
      have := Real.rpow_le_rpow (by positivity) hk_big (by norm_num : (0 : ℝ) ≤ 95 / 100)
      have hval : (10 ^ 10 : ℝ) ≤ (10 ^ 12 : ℝ) ^ ((95 : ℝ) / 100) := by
        rw [show (10 ^ 12 : ℝ) = (10 : ℝ) ^ (12 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
          show (10 ^ 10 : ℝ) = (10 : ℝ) ^ (10 : ℝ) by norm_num]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      linarith only [this, hval]
    exact h1.trans <| by
      rw [show (-(95 : ℝ) / 100) = -((95 : ℝ) / 100) by ring, Real.rpow_neg hkpos.le,
        show 128 * ((k' : ℝ) ^ ((95 : ℝ) / 100))⁻¹ = 128 / (k' : ℝ) ^ ((95 : ℝ) / 100) by ring,
        div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [h2]
  have hC : (k' : ℝ) ^ 3 * θ ^ 5 ≤ 1 / 16384 := by
    have h1 : (k' : ℝ) ^ 3 * θ ^ 5 ≤ 32 * (k' : ℝ) ^ (-(5 : ℝ) / 4) := by
      calc (k' : ℝ) ^ 3 * θ ^ 5 ≤ (k' : ℝ) ^ (3 : ℝ) * (2 * (k' : ℝ) ^ (-(85 : ℝ) / 100)) ^ 5 := by
            rw [show (k' : ℝ) ^ 3 = (k' : ℝ) ^ (3 : ℝ) by norm_cast]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hθ0.le hθ_bd 5) (by positivity)
        _ = 32 * ((k' : ℝ) ^ (3 : ℝ) * ((k' : ℝ) ^ (-(85 : ℝ) / 100)) ^ 5) := by ring
        _ = 32 * (k' : ℝ) ^ (-(5 : ℝ) / 4) := by
            congr 1; rw [← Real.rpow_natCast, ← Real.rpow_mul hkpos.le, ← Real.rpow_add hkpos]; norm_num
    have h2 : (32 * 16384 : ℝ) ≤ (k' : ℝ) ^ ((5 : ℝ) / 4) := by
      have : (k' : ℝ) ≤ (k' : ℝ) ^ ((5 : ℝ) / 4) := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by linarith only [hk_big] : (1 : ℝ) ≤ k') (by norm_num : (1 : ℝ) ≤ 5 / 4)
      linarith only [hk_big, this]
    exact h1.trans <| by
      rw [show (-(5 : ℝ) / 4) = -((5 : ℝ) / 4) by ring, Real.rpow_neg hkpos.le,
        show 32 * ((k' : ℝ) ^ ((5 : ℝ) / 4))⁻¹ = 32 / (k' : ℝ) ^ ((5 : ℝ) / 4) by ring,
        div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [h2]
  have hmul : (4 * (k' : ℝ) / θ + 4 * (k' : ℝ) ^ 5 * θ ^ 4 + 4 * (k' : ℝ) ^ 3 * θ ^ 2) * θ ^ 3 ≤ 1 / 1024 := by
    have : (4 * (k' : ℝ) / θ + 4 * (k' : ℝ) ^ 5 * θ ^ 4 + 4 * (k' : ℝ) ^ 3 * θ ^ 2) * θ ^ 3 =
        4 * ((k' : ℝ) * θ ^ 2) + 4 * ((k' : ℝ) ^ 5 * θ ^ 7) + 4 * ((k' : ℝ) ^ 3 * θ ^ 5) := by field_simp
    rw [this]; linarith only [hA, hB, hC]
  rw [le_div_iff₀ (by positivity)]
  have h1024 := mul_le_mul_of_nonneg_right hmul (by norm_num : (0 : ℝ) ≤ 1024)
  linarith only [h1024]

private lemma sq_guard_Sr_lb {P : ℕ → ℝ → ℝ} (h0 : ∀ t, P 0 t = 1) (h1 : ∀ t, P 1 t = t)
    (hrec : ∀ (l : ℕ) (t : ℝ), ((l : ℝ) + 2) * P (l + 2) t = (2 * (l : ℝ) + 3) * t * P (l + 1) t - ((l : ℝ) + 1) * P l t)
    (hodd : ∀ n : ℕ, ∑ m ∈ Finset.range (n + 1), (2 * (m : ℝ) + 1) = ((n : ℝ) + 1) ^ 2)
    {k' r : ℕ} (hr_le : r + 1 ≤ k') {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    (2 / θ ^ 2) * (besselJ1 (((r + 1 : ℕ) : ℝ) * θ)) ^ 2 - 8 * (k' : ℝ) ^ 4 * θ ^ 4 - 8 * (k' : ℝ) ^ 2 * θ ^ 2 ≤
    (∑ m ∈ Finset.range (r + 1), (2 * (m : ℝ) + 1) * P m (Real.cos θ)) ^ 2 / ((r : ℝ) + 1) ^ 2 := by
  have hrr : ((r + 1 : ℕ) : ℝ) ≤ (k' : ℝ) := by exact_mod_cast hr_le
  have hrr_eq : ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 := by push_cast; rfl
  have hrp : 0 < (r : ℝ) + 1 := by positivity
  have hint_eq : 2 * ∫ t in (0 : ℝ)..((r + 1 : ℕ) : ℝ), t * besselJ0 (t * θ) =
      (2 * ((r : ℝ) + 1) / θ) * besselJ1 (((r : ℝ) + 1) * θ) := by
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) ((r + 1 : ℕ) : ℝ),
        HasDerivAt (fun x => (2 / θ ^ 2) * (x * θ * besselJ1 (x * θ))) (2 * t * besselJ0 (t * θ)) t := by
      intro t _
      have h1d := (hasDerivAt_mul_besselJ1 (t * θ)).comp t ((hasDerivAt_id t).mul_const θ)
      exact (h1d.const_mul (2 / θ ^ 2)).congr_deriv (by field_simp)
    rw [← intervalIntegral.integral_const_mul,
      show (fun t : ℝ => 2 * (t * besselJ0 (t * θ))) = fun t => 2 * t * besselJ0 (t * θ) by ext t; ring,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by have := besselJ0_contDiff.continuous; fun_prop : Continuous _).intervalIntegrable _ _)]
    simp only [zero_mul, hrr_eq]; field_simp; ring
  let ψ : ℝ → ℝ := fun t => 2 * t * besselJ0 (t * θ)
  have hψ_s : ContDiff ℝ (⊤ : ℕ∞) ψ := (contDiff_const.mul contDiff_id).mul (besselJ0_contDiff.comp (contDiff_id.mul contDiff_const))
  have hψ_d2 : ∀ t ∈ Set.Icc (0 : ℝ) ((r : ℝ) + 1), |iteratedDeriv 2 ψ t| ≤ 4 * θ + 2 * ((r : ℝ) + 1) * θ ^ 2 := by
    intro t ht
    have hjbθ : ∀ s : ℕ, |iteratedDeriv s (fun y => besselJ0 (y * θ)) t| ≤ θ ^ s := fun s => by
      rw [show (fun y => besselJ0 (y * θ)) = fun y => besselJ0 (θ * y) by ext y; rw [mul_comm],
        iteratedDeriv_comp_const_mul (n := s) (besselJ0_contDiff.of_le (by simp)) θ,
        abs_mul, abs_pow, abs_of_pos hθ0]
      exact (mul_le_mul_of_nonneg_left (besselJ0_iteratedDeriv_abs_le_one s _) (by positivity)).trans_eq (mul_one _)
    have hbj : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => besselJ0 (x * θ)) :=
      besselJ0_contDiff.comp (contDiff_id.mul contDiff_const)
    rw [show ψ = fun x => 2 * x * besselJ0 (x * θ) from rfl, iter2_lin2_mul hbj t]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg ht.1,
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have hj1 := hjbθ 1; rw [pow_one] at hj1
    have hj2 := hjbθ 2
    nlinarith only [ht.1, ht.2, hθ0, hj1, hj2]
  have hmid : |(∑ m ∈ Finset.range (r + 1), (2 * (m : ℝ) + 1) * besselJ0 (((m : ℝ) + 1 / 2) * θ)) -
      (2 * ((r : ℝ) + 1) / θ) * besselJ1 (((r : ℝ) + 1) * θ)| ≤
      ((r : ℝ) + 1) * θ + ((r : ℝ) + 1) ^ 2 * θ ^ 2 := by
    rw [← hint_eq]
    have hadj : 2 * ∫ t in (0 : ℝ)..((r + 1 : ℕ) : ℝ), t * besselJ0 (t * θ) =
        ∑ m ∈ Finset.range (r + 1), ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), ψ t := by
      rw [← intervalIntegral.integral_const_mul,
        show (fun t => 2 * (t * besselJ0 (t * θ))) = ψ from funext fun t => by dsimp [ψ]; ring]
      simpa using (intervalIntegral.sum_integral_adjacent_intervals (a := fun m : ℕ => (m : ℝ))
        (f := ψ) (n := r + 1) fun m _ => hψ_s.continuous.intervalIntegrable _ _).symm
    rw [hadj, show (∑ m ∈ Finset.range (r + 1), (2 * (m : ℝ) + 1) * besselJ0 (((m : ℝ) + 1 / 2) * θ)) =
        ∑ m ∈ Finset.range (r + 1), ψ ((m : ℝ) + 1 / 2) from
      Finset.sum_congr rfl fun m _ => by dsimp [ψ]; ring, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ => (4 * θ + 2 * ((r : ℝ) + 1) * θ ^ 2) / 8) fun m hm => ?_).trans ?_
    · rw [Nat.cast_add, Nat.cast_one]
      refine midpoint_error_le (hψ_s.of_le (by simp)) (by positivity) fun t ht => ?_
      have hmr : (m : ℝ) + 1 ≤ (r : ℝ) + 1 := by exact_mod_cast (Nat.lt_succ_iff.1 (Finset.mem_range.1 hm) |> Nat.succ_le_succ)
      exact hψ_d2 t ⟨by linarith [ht.1, Nat.cast_nonneg (α := ℝ) m], ht.2.trans hmr⟩
    · simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hrr_eq]
      nlinarith [hθ0, hrp]
  have hPJ : |(∑ m ∈ Finset.range (r + 1), (2 * (m : ℝ) + 1) * P m (Real.cos θ)) -
      (∑ m ∈ Finset.range (r + 1), (2 * (m : ℝ) + 1) * besselJ0 (((m : ℝ) + 1 / 2) * θ))| ≤
      ((r : ℝ) + 1) ^ 3 * θ ^ 2 + ((r : ℝ) + 1) ^ 2 * θ := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ m ∈ Finset.range (r + 1), |(2 * (m : ℝ) + 1) * P m (Real.cos θ) - (2 * (m : ℝ) + 1) * besselJ0 (((m : ℝ) + 1 / 2) * θ)|
        ≤ ∑ m ∈ Finset.range (r + 1), (2 * (m : ℝ) + 1) * (((r : ℝ) + 1) * θ ^ 2 + θ) := by
          refine Finset.sum_le_sum fun m hm => ?_
          rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (m : ℝ) + 1)]
          have hm_le : (m : ℝ) ≤ (r : ℝ) + 1 := by
            have := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm); exact_mod_cast (by omega : m ≤ r + 1)
          have h1' := leg_bessel_diff h0 h1 hrec m hθ0.le hθ1
          have h2' := besselJ0_abs_sub_le ((m : ℝ) * θ) (((m : ℝ) + 1 / 2) * θ)
          have hθ2 : |θ / 2| = θ / 2 := abs_of_pos (by positivity)
          rw [show (m : ℝ) * θ - ((m : ℝ) + 1 / 2) * θ = -(θ / 2) by ring, abs_neg, hθ2] at h2'
          have h3' := (abs_sub_le _ (besselJ0 ((m : ℝ) * θ)) _).trans (add_le_add h1' h2')
          exact mul_le_mul_of_nonneg_left (h3'.trans (by nlinarith [sq_nonneg θ, hθ0])) (by positivity)
      _ = ((r : ℝ) + 1) ^ 2 * (((r : ℝ) + 1) * θ ^ 2 + θ) := by rw [← Finset.sum_mul, hodd]
      _ = ((r : ℝ) + 1) ^ 3 * θ ^ 2 + ((r : ℝ) + 1) ^ 2 * θ := by ring
  have htot := (abs_sub_le _ (∑ m ∈ Finset.range (r + 1), (2 * (m : ℝ) + 1) * besselJ0 (((m : ℝ) + 1 / 2) * θ)) _).trans
    (add_le_add hPJ hmid)
  have herr_r : |((∑ m ∈ Finset.range (r + 1), (2 * (m : ℝ) + 1) * P m (Real.cos θ)) / ((r : ℝ) + 1)) -
      (2 / θ) * besselJ1 (((r : ℝ) + 1) * θ)| ≤ 2 * (k' : ℝ) ^ 2 * θ ^ 2 + 2 * (k' : ℝ) * θ := by
    have hrw : ((∑ m ∈ Finset.range (r + 1), (2 * (m : ℝ) + 1) * P m (Real.cos θ)) / ((r : ℝ) + 1)) -
        (2 / θ) * besselJ1 (((r : ℝ) + 1) * θ) =
        ((∑ m ∈ Finset.range (r + 1), (2 * (m : ℝ) + 1) * P m (Real.cos θ)) -
          (2 * ((r : ℝ) + 1) / θ) * besselJ1 (((r : ℝ) + 1) * θ)) / ((r : ℝ) + 1) := by field_simp
    rw [hrw, abs_div, abs_of_pos hrp, div_le_iff₀ hrp]
    have hr_k : (r : ℝ) + 1 ≤ (k' : ℝ) := by linarith only [hrr, hrr_eq]
    have hr2 : ((r : ℝ) + 1) ^ 2 ≤ (k' : ℝ) ^ 2 := by nlinarith only [hrp, hr_k]
    have hr3 : ((r : ℝ) + 1) ^ 3 ≤ (k' : ℝ) ^ 2 * ((r : ℝ) + 1) := by nlinarith only [hrp, hr2]
    have h1a : ((r : ℝ) + 1) ^ 3 * θ ^ 2 ≤ (k' : ℝ) ^ 2 * θ ^ 2 * ((r : ℝ) + 1) := by
      have := mul_le_mul_of_nonneg_right hr3 (sq_nonneg θ); linarith only [this]
    have h1b : ((r : ℝ) + 1) ^ 2 * θ ^ 2 ≤ (k' : ℝ) ^ 2 * θ ^ 2 * ((r : ℝ) + 1) := by
      have hle : ((r : ℝ) + 1) ^ 2 ≤ (k' : ℝ) ^ 2 * ((r : ℝ) + 1) := by
        have hr1 : (1 : ℝ) ≤ (r : ℝ) + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) r]
        have := mul_le_mul hr2 hr1 (by linarith only [hrp]) (by positivity)
        linarith only [this]
      have := mul_le_mul_of_nonneg_right hle (sq_nonneg θ); linarith only [this]
    have h1c : ((r : ℝ) + 1) ^ 2 * θ ≤ (k' : ℝ) * θ * ((r : ℝ) + 1) := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr_k hrp.le) hθ0.le
      linarith only [this]
    have h1d : ((r : ℝ) + 1) * θ ≤ (k' : ℝ) * θ * ((r : ℝ) + 1) := by
      have hk1 : (1 : ℝ) ≤ (k' : ℝ) := by linarith only [hrp, hr_k]
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk1 hrp.le) hθ0.le
      linarith only [this]
    linarith only [htot, h1a, h1b, h1c, h1d]
  rw [← div_pow, ← hrr_eq]
  set X := (∑ m ∈ Finset.range (r + 1), (2 * (m : ℝ) + 1) * P m (Real.cos θ)) / ((r : ℝ) + 1)
  set Y := (2 / θ) * besselJ1 (((r : ℝ) + 1) * θ)
  set E := 2 * (k' : ℝ) ^ 2 * θ ^ 2 + 2 * (k' : ℝ) * θ
  have hsq_ineq : Y ^ 2 / 2 - E ^ 2 ≤ X ^ 2 := by
    have : Y ^ 2 ≤ 2 * X ^ 2 + 2 * (Y - X) ^ 2 := by nlinarith [sq_nonneg (X - (Y - X))]
    have hYX : (Y - X) ^ 2 ≤ E ^ 2 := by
      rw [← sq_abs (Y - X), abs_sub_comm]; exact pow_le_pow_left₀ (abs_nonneg _) herr_r 2
    linarith
  have hE2 : E ^ 2 ≤ 8 * (k' : ℝ) ^ 4 * θ ^ 4 + 8 * (k' : ℝ) ^ 2 * θ ^ 2 := by
    dsimp [E]; nlinarith [sq_nonneg (2 * (k' : ℝ) ^ 2 * θ ^ 2 - 2 * (k' : ℝ) * θ)]
  have hY2 : Y ^ 2 / 2 = (2 / θ ^ 2) * (besselJ1 (((r : ℝ) + 1) * θ)) ^ 2 := by dsimp [Y]; field_simp
  rw [hrr_eq]; linarith

lemma sq_guard_exists {P : ℕ → ℝ → ℝ} (h0 : ∀ t, P 0 t = 1) (h1 : ∀ t, P 1 t = t)
    (hrec : ∀ (l : ℕ) (t : ℝ), ((l : ℝ) + 2) * P (l + 2) t = (2 * (l : ℝ) + 3) * t * P (l + 1) t - ((l : ℝ) + 1) * P l t) :
    ∀ᶠ (k' : ℕ) in Filter.atTop,
      ∃ q : ℕ → ℝ,
        (∀ l > k', q l = 0) ∧
        Summable (fun l => |q l|) ∧
        q 0 ≤ 2 ∧
        (∑' l, q l * P l 1) ≤ 2 * (k' : ℝ) ^ 2 ∧
        (∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, 0 ≤ ∑' l, q l * P l (Real.cos θ)) ∧
        (∀ θ ∈ Set.Icc (0 : ℝ) (4096 / (k' : ℝ)), (1 : ℝ) / (10 ^ 9) * (k' : ℝ) ^ 2 ≤ ∑' l, q l * P l (Real.cos θ)) ∧
        (∀ θ ∈ Set.Icc (4096 / (k' : ℝ)) (2 * (k' : ℝ) ^ (-(85 : ℝ) / 100)),
          (1 : ℝ) / (4096 * (k' : ℝ) * θ ^ 3) ≤ ∑' l, q l * P l (Real.cos θ)) := by
  filter_upwards [Filter.eventually_ge_atTop (10 ^ 12 : ℕ)] with k' hk'
  have hkpos : (0 : ℝ) < (k' : ℝ) := by positivity
  have hk_big : (10 ^ 12 : ℝ) ≤ (k' : ℝ) := by exact_mod_cast hk'
  let qs : ℕ := k' / 4096
  let qlo : ℕ := k' / 5
  let qhi : ℕ := 2 * (k' / 5) + 4
  have h2qs : 2 * qs ≤ k' := by dsimp [qs]; omega
  have h2qhi : 2 * qhi ≤ k' := by dsimp [qhi]; omega
  have hqlo_lt : qlo < qhi := by dsimp [qlo, qhi]; omega
  have hqs_pos : 1 ≤ qs := by dsimp [qs]; omega
  obtain ⟨cs, hcs_s, hcs_v, hcs_0, hcs_1, _⟩ := leg_sq_kernel_props h0 h1 hrec qs
  have hq_ex : ∀ r : ℕ, ∃ c : ℕ → ℝ, (∀ l > 2 * r, c l = 0) ∧
      (∀ u : ℝ, ∑' l, c l * P l u = (∑ m ∈ Finset.range (r + 1), (2 * (m : ℝ) + 1) * P m u) ^ 2) ∧
      c 0 = ((r : ℝ) + 1) ^ 2 ∧
      (∑' l, c l * P l 1) = ((r : ℝ) + 1) ^ 4 ∧
      Summable (fun l => |c l|) :=
    leg_sq_kernel_props h0 h1 hrec
  let cq : ℕ → ℕ → ℝ := fun r => (hq_ex r).choose
  have hcq_s : ∀ r l, l > 2 * r → cq r l = 0 := fun r => (hq_ex r).choose_spec.1
  have hcq_v : ∀ r u, ∑' l, cq r l * P l u = (∑ m ∈ Finset.range (r + 1), (2 * (m : ℝ) + 1) * P m u) ^ 2 :=
    fun r => (hq_ex r).choose_spec.2.1
  have hcq_0 : ∀ r, cq r 0 = ((r : ℝ) + 1) ^ 2 := fun r => (hq_ex r).choose_spec.2.2.1
  have hcq_1 : ∀ r, ∑' l, cq r l * P l 1 = ((r : ℝ) + 1) ^ 4 := fun r => (hq_ex r).choose_spec.2.2.2.1
  let q : ℕ → ℝ := fun l =>
    cs l / ((qs : ℝ) + 1) ^ 2 +
    (1 / (k' : ℝ)) * ∑ r ∈ Finset.Ico qlo qhi, cq r l / ((r : ℝ) + 1) ^ 2
  have hq_supp : ∀ l > k', q l = 0 := fun l hl => by
    dsimp [q]
    rw [hcs_s l (by omega), zero_div, zero_add]
    rw [Finset.sum_eq_zero fun r hr => by
      have hr_le : r < qhi := (Finset.mem_Ico.1 hr).2
      rw [hcq_s r l (by omega), zero_div], mul_zero]
  have hq_sum_abs : Summable (fun l => |q l|) :=
    summable_of_ne_finset_zero (s := Finset.range (k' + 1)) fun l hl => by
      simp [hq_supp l (by simp only [Finset.mem_range, not_lt] at hl; omega)]
  have hq_eval : ∀ u : ℝ, ∑' l, q l * P l u =
      (∑ m ∈ Finset.range (qs + 1), (2 * (m : ℝ) + 1) * P m u) ^ 2 / ((qs : ℝ) + 1) ^ 2 +
      (1 / (k' : ℝ)) * ∑ r ∈ Finset.Ico qlo qhi,
        (∑ m ∈ Finset.range (r + 1), (2 * (m : ℝ) + 1) * P m u) ^ 2 / ((r : ℝ) + 1) ^ 2 := by
    intro u
    rw [tsum_eq_sum (s := Finset.range (k' + 1)) fun l hl => by
      simp [hq_supp l (by simp only [Finset.mem_range, not_lt] at hl; omega)]]
    have hsp : ∑ l ∈ Finset.range (k' + 1), q l * P l u =
        (∑ l ∈ Finset.range (k' + 1), cs l * P l u) / ((qs : ℝ) + 1) ^ 2 +
        (1 / (k' : ℝ)) * ∑ r ∈ Finset.Ico qlo qhi,
          (∑ l ∈ Finset.range (k' + 1), cq r l * P l u) / ((r : ℝ) + 1) ^ 2 := by
      dsimp [q]
      have hA : ∑ l ∈ Finset.range (k' + 1), (cs l / ((qs : ℝ) + 1) ^ 2 +
            (1 / (k' : ℝ)) * ∑ r ∈ Finset.Ico qlo qhi, cq r l / ((r : ℝ) + 1) ^ 2) * P l u =
          ∑ l ∈ Finset.range (k' + 1), cs l * P l u / ((qs : ℝ) + 1) ^ 2 +
          ∑ l ∈ Finset.range (k' + 1), (1 / (k' : ℝ)) * ((∑ r ∈ Finset.Ico qlo qhi, cq r l / ((r : ℝ) + 1) ^ 2) * P l u) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun l _ => by ring
      rw [hA, ← Finset.sum_div, ← Finset.mul_sum]
      congr 2
      have hB : ∑ l ∈ Finset.range (k' + 1), (∑ r ∈ Finset.Ico qlo qhi, cq r l / ((r : ℝ) + 1) ^ 2) * P l u =
          ∑ l ∈ Finset.range (k' + 1), ∑ r ∈ Finset.Ico qlo qhi, cq r l * P l u / ((r : ℝ) + 1) ^ 2 :=
        Finset.sum_congr rfl fun l _ => by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun r _ => by ring
      rw [hB, Finset.sum_comm]
      exact Finset.sum_congr rfl fun r _ => by rw [← Finset.sum_div]
    rw [hsp]
    have h1eq : ∑ l ∈ Finset.range (k' + 1), cs l * P l u = ∑' l, cs l * P l u :=
      (tsum_eq_sum (s := Finset.range (k' + 1)) fun l hl => by
        simp [hcs_s l (by simp only [Finset.mem_range, not_lt] at hl; omega)]).symm
    have h2eq : ∀ r ∈ Finset.Ico qlo qhi, ∑ l ∈ Finset.range (k' + 1), cq r l * P l u = ∑' l, cq r l * P l u :=
      fun r hr => (tsum_eq_sum (s := Finset.range (k' + 1)) fun l hl => by
        have := (Finset.mem_Ico.1 hr).2
        simp [hcq_s r l (by simp only [Finset.mem_range, not_lt] at hl; omega)]).symm
    rw [h1eq, hcs_v u]
    congr 2; exact Finset.sum_congr rfl fun r hr => by rw [h2eq r hr, hcq_v r u]
  have hodd : ∀ n : ℕ, ∑ m ∈ Finset.range (n + 1), (2 * (m : ℝ) + 1) = ((n : ℝ) + 1) ^ 2 := fun n => by
    induction n with
    | zero => simp
    | succ r ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  have hcard_le : (Finset.Ico qlo qhi).card ≤ k' / 4 + 4 := by
    rw [Nat.card_Ico]; dsimp [qlo, qhi]; omega
  refine ⟨q, hq_supp, hq_sum_abs, ?_, ?_, ?_, ?_, ?_⟩
  · -- q 0 ≤ 2
    dsimp [q]; rw [hcs_0, div_self (by positivity)]
    have hs : ∑ r ∈ Finset.Ico qlo qhi, cq r 0 / ((r : ℝ) + 1) ^ 2 = ((Finset.Ico qlo qhi).card : ℝ) := by
      have : ∀ r ∈ Finset.Ico qlo qhi, cq r 0 / ((r : ℝ) + 1) ^ 2 = 1 := fun r _ => by
        rw [hcq_0, div_self (by positivity)]
      rw [Finset.sum_congr rfl this]; simp
    rw [hs]
    have hcl : ((Finset.Ico qlo qhi).card : ℝ) ≤ (k' : ℝ) := by
      have : (Finset.Ico qlo qhi).card ≤ k' := by omega
      exact_mod_cast this
    have : (1 / (k' : ℝ)) * ((Finset.Ico qlo qhi).card : ℝ) ≤ 1 := by
      rw [one_div_mul_eq_div, div_le_one hkpos]; exact hcl
    linarith
  · -- F_q(1) ≤ 2 k'^2
    rw [hq_eval 1]; simp_rw [leg_one h0 h1 hrec, mul_one, hodd]
    have h1b : (((qs : ℝ) + 1) ^ 2) ^ 2 / ((qs : ℝ) + 1) ^ 2 = ((qs : ℝ) + 1) ^ 2 := by
      field_simp
    have h2b : ∀ r ∈ Finset.Ico qlo qhi, (((r : ℝ) + 1) ^ 2) ^ 2 / ((r : ℝ) + 1) ^ 2 ≤ (k' : ℝ) ^ 2 := fun r hr => by
      rw [show (((r : ℝ) + 1) ^ 2) ^ 2 / ((r : ℝ) + 1) ^ 2 = ((r : ℝ) + 1) ^ 2 by field_simp]
      have : (r : ℝ) + 1 ≤ (k' : ℝ) := by
        exact_mod_cast (show r + 1 ≤ k' by have := (Finset.mem_Ico.1 hr).2; omega)
      nlinarith
    rw [h1b]
    have hqs_le : ((qs : ℝ) + 1) ^ 2 ≤ (k' : ℝ) ^ 2 := by
      have : (qs : ℝ) + 1 ≤ (k' : ℝ) := by exact_mod_cast (by omega : qs + 1 ≤ k')
      nlinarith
    have hs_le : ∑ r ∈ Finset.Ico qlo qhi, (((r : ℝ) + 1) ^ 2) ^ 2 / ((r : ℝ) + 1) ^ 2 ≤ (k' : ℝ) * (k' : ℝ) ^ 2 := by
      refine (Finset.sum_le_sum h2b).trans ?_
      simp only [Finset.sum_const, nsmul_eq_mul]
      have : ((Finset.Ico qlo qhi).card : ℝ) ≤ (k' : ℝ) := by exact_mod_cast (show (Finset.Ico qlo qhi).card ≤ k' by omega)
      nlinarith
    have h2f : (1 / (k' : ℝ)) * ∑ r ∈ Finset.Ico qlo qhi, (((r : ℝ) + 1) ^ 2) ^ 2 / ((r : ℝ) + 1) ^ 2 ≤ (k' : ℝ) ^ 2 := by
      rw [one_div_mul_eq_div, div_le_iff₀ hkpos]; linarith
    linarith
  · -- Nonnegative everywhere
    intro θ _
    rw [hq_eval (Real.cos θ)]
    refine add_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (sq_nonneg _)))
  · -- Lower bound on [0, 4096 / k'] via Q_short!
    intro θ hθ
    rw [hq_eval (Real.cos θ)]
    have h2nn : 0 ≤ (1 / (k' : ℝ)) * ∑ r ∈ Finset.Ico qlo qhi,
        (∑ m ∈ Finset.range (r + 1), (2 * (m : ℝ) + 1) * P m (Real.cos θ)) ^ 2 / ((r : ℝ) + 1) ^ 2 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (sq_nonneg _))
    have hPm_lb : ∀ m ∈ Finset.range (qs + 1), (1 / 4 : ℝ) ≤ P m (Real.cos θ) := fun m hm => by
      have hm_le : m ≤ qs := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
      have hθ1 : θ ≤ 1 := hθ.2.trans (by rw [div_le_one hkpos]; linarith)
      have hdiff := leg_bessel_diff h0 h1 hrec m hθ.1 hθ1
      have hmθ : (m : ℝ) * θ ≤ 1 := by
        have hqsr : (qs : ℝ) ≤ (k' : ℝ) / 4096 := by
          rw [le_div_iff₀ (by norm_num)]; exact_mod_cast Nat.div_mul_le_self k' 4096
        calc (m : ℝ) * θ ≤ (qs : ℝ) * (4096 / (k' : ℝ)) :=
              mul_le_mul (by exact_mod_cast hm_le) hθ.2 hθ.1 (by positivity)
          _ ≤ ((k' : ℝ) / 4096) * (4096 / (k' : ℝ)) :=
              mul_le_mul_of_nonneg_right hqsr (by positivity)
          _ = 1 := by field_simp
      have hJ0_lb : (1 / 2 : ℝ) ≤ besselJ0 ((m : ℝ) * θ) := by
        dsimp [besselJ0]
        have hpt : ∀ φ ∈ Set.Icc (0 : ℝ) Real.pi, (1 / 2 : ℝ) ≤ Real.cos (((m : ℝ) * θ) * Real.cos φ) := fun φ _ => by
          have hab : |((m : ℝ) * θ) * Real.cos φ| ≤ 1 := by
            rw [abs_mul, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg m) hθ.1)]
            exact (mul_le_mul hmθ (Real.abs_cos_le_one φ) (abs_nonneg _) zero_le_one).trans_eq (mul_one _)
          have hx2 : (((m : ℝ) * θ) * Real.cos φ) ^ 2 ≤ 1 := by
            rw [← sq_abs]; nlinarith only [hab, abs_nonneg (((m : ℝ) * θ) * Real.cos φ)]
          have hcos := Real.one_sub_sq_div_two_le_cos (x := ((m : ℝ) * θ) * Real.cos φ)
          linarith only [hx2, hcos]
        have hi := intervalIntegral.integral_mono_on (μ := volume) (a := (0 : ℝ)) (b := Real.pi) Real.pi_pos.le
          (intervalIntegrable_const (μ := volume))
          ((Real.continuous_cos.comp (continuous_const.mul Real.continuous_cos)).intervalIntegrable 0 Real.pi) hpt
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hi
        calc (1 / 2 : ℝ) = (1 / Real.pi) * (Real.pi * (1 / 2)) := by field_simp
          _ ≤ (1 / Real.pi) * ∫ φ in (0 : ℝ)..Real.pi, Real.cos ((m : ℝ) * θ * Real.cos φ) :=
            mul_le_mul_of_nonneg_left hi (by positivity)
      have herr_le : (m : ℝ) * θ ^ 2 ≤ 1 / 4 := by
        calc (m : ℝ) * θ ^ 2 = ((m : ℝ) * θ) * θ := by ring
          _ ≤ 1 * (4096 / (k' : ℝ)) := mul_le_mul hmθ hθ.2 hθ.1 zero_le_one
          _ ≤ 1 / 4 := by rw [one_mul, div_le_div_iff₀ hkpos (by norm_num)]; linarith
      linarith [(abs_le.1 hdiff).1]
    have hsum_lb : ((qs : ℝ) + 1) ^ 2 / 4 ≤ ∑ m ∈ Finset.range (qs + 1), (2 * (m : ℝ) + 1) * P m (Real.cos θ) := by
      calc ((qs : ℝ) + 1) ^ 2 / 4 = ∑ m ∈ Finset.range (qs + 1), (2 * (m : ℝ) + 1) * (1 / 4) := by
            rw [← Finset.sum_mul, hodd]; ring
        _ ≤ _ := Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_left (hPm_lb m hm) (by positivity)
    have hsq_lb : ((qs : ℝ) + 1) ^ 2 / 16 ≤
        (∑ m ∈ Finset.range (qs + 1), (2 * (m : ℝ) + 1) * P m (Real.cos θ)) ^ 2 / ((qs : ℝ) + 1) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [pow_pos (by positivity : 0 < (qs : ℝ) + 1) 2]
    have hqs_lb : (k' : ℝ) / 4096 ≤ (qs : ℝ) + 1 := by
      have : k' ≤ (qs + 1) * 4096 := by dsimp [qs]; omega
      rw [div_le_iff₀ (by norm_num)]; exact_mod_cast this
    have hk2_lb : (1 : ℝ) / (10 ^ 9) * (k' : ℝ) ^ 2 ≤ ((qs : ℝ) + 1) ^ 2 / 16 := by
      have : ((k' : ℝ) / 4096) ^ 2 ≤ ((qs : ℝ) + 1) ^ 2 := pow_le_pow_left₀ (by positivity) hqs_lb 2
      nlinarith
    linarith
  · -- Lower bound on [4096 / k', k'^{-85/100}] via Q_2 + besselJ1_sq_int_lower!
    intro θ hθ
    rw [hq_eval (Real.cos θ)]
    have h1nn : 0 ≤ (∑ m ∈ Finset.range (qs + 1), (2 * (m : ℝ) + 1) * P m (Real.cos θ)) ^ 2 / ((qs : ℝ) + 1) ^ 2 :=
      div_nonneg (sq_nonneg _) (sq_nonneg _)
    have hθ0 : 0 < θ := lt_of_lt_of_le (by positivity) hθ.1
    have hθ1 : θ ≤ 1 := hθ.2.trans <| by
      have h10 : (k' : ℝ) ^ (-(85 : ℝ) / 100) ≤ (1 : ℝ) / 2 := by
        have h1 : (2 : ℝ) ≤ (k' : ℝ) ^ ((85 : ℝ) / 100) := by
          have := Real.rpow_le_rpow (by positivity) hk_big (by norm_num : (0 : ℝ) ≤ 85 / 100)
          have hval : (2 : ℝ) ≤ (10 ^ 12 : ℝ) ^ ((85 : ℝ) / 100) := by
            rw [show (10 ^ 12 : ℝ) = (10 : ℝ) ^ (12 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
            have : (10 : ℝ) ^ (1 : ℝ) ≤ (10 : ℝ) ^ ((12 : ℝ) * (85 / 100)) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            norm_num at this ⊢; linarith
          linarith
        rw [show (-(85 : ℝ) / 100) = -((85 : ℝ) / 100) by ring, Real.rpow_neg hkpos.le,
          one_div, inv_le_inv₀ (by positivity) (by norm_num)]
        exact h1
      linarith
    -- For each r ∈ [qlo, qhi), compare ∑_{m=0}^r (2m+1) P_m(cos θ) to (2(r+1)/θ) J₁((r+1)θ)!
    have hSr_lb : ∀ r ∈ Finset.Ico qlo qhi,
        (2 / θ ^ 2) * (besselJ1 (((r + 1 : ℕ) : ℝ) * θ)) ^ 2 - 8 * (k' : ℝ) ^ 4 * θ ^ 4 - 8 * (k' : ℝ) ^ 2 * θ ^ 2 ≤
        (∑ m ∈ Finset.range (r + 1), (2 * (m : ℝ) + 1) * P m (Real.cos θ)) ^ 2 / ((r : ℝ) + 1) ^ 2 :=
      fun r hr => sq_guard_Sr_lb h0 h1 hrec hodd (by have := (Finset.mem_Ico.1 hr).2; omega) hθ0 hθ1
    -- Sum over r ∈ [qlo, qhi) and compare to ∫_a^{2a} J₁(x)^2 dx ≥ 1/1024!
    have hsum_lb := Finset.sum_le_sum hSr_lb
    have hcard_r : ((Finset.Ico qlo qhi).card : ℝ) ≤ (k' : ℝ) / 2 := by
      rw [le_div_iff₀ (by norm_num)]
      have hnat : (Finset.Ico qlo qhi).card * 2 ≤ k' := by rw [Nat.card_Ico]; dsimp [qlo, qhi]; omega
      exact_mod_cast hnat
    -- Riemann sum lower bound for ∑_{r ∈ [qlo, qhi)} J₁((r+1)θ)^2
    have hJ1_sum_lb : 1 / (1024 * θ) - 2 * (k' : ℝ) * θ ≤
        ∑ r ∈ Finset.Ico qlo qhi, (besselJ1 (((r + 1 : ℕ) : ℝ) * θ)) ^ 2 := by
      set a : ℝ := ((qlo + 1 : ℕ) : ℝ) * θ
      have ha512 : 512 ≤ a := by
        have hqlo_lb : (k' : ℝ) / 8 ≤ ((qlo + 1 : ℕ) : ℝ) := by
          have : k' ≤ (qlo + 1) * 8 := by dsimp [qlo]; omega
          rw [div_le_iff₀ (by norm_num)]; exact_mod_cast this
        calc (512 : ℝ) = ((k' : ℝ) / 8) * (4096 / (k' : ℝ)) := by field_simp; norm_num
          _ ≤ ((qlo + 1 : ℕ) : ℝ) * θ := mul_le_mul hqlo_lb hθ.1 (by positivity) (by positivity)
      have h2a_le : 2 * a ≤ ((qhi + 1 : ℕ) : ℝ) * θ := by
        have hnat : 2 * (qlo + 1) ≤ qhi + 1 := by dsimp [qlo, qhi]; omega
        dsimp [a]; rw [show 2 * (((qlo + 1 : ℕ) : ℝ) * θ) = ((2 * (qlo + 1) : ℕ) : ℝ) * θ by push_cast; ring]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hnat) hθ0.le
      have hint_j1 : 1 / 1024 ≤ ∫ x in a..(2 * a), (besselJ1 x) ^ 2 := by
        have hlow := besselJ1_sq_int_lower ha512
        have h1c : Continuous besselJ1 := continuous_iff_continuousAt.2 fun t => (hasDerivAt_besselJ1 t).differentiableAt.continuousAt
        have hmono := intervalIntegral.integral_mono_on (μ := volume) (a := a) (b := 2 * a) (by linarith)
          (f := fun x : ℝ => x * (besselJ1 x) ^ 2)
          (g := fun x : ℝ => (2 * a) * (besselJ1 x) ^ 2)
          ((continuous_id.mul (h1c.pow 2)).intervalIntegrable a (2 * a))
          ((continuous_const.mul (h1c.pow 2)).intervalIntegrable a (2 * a))
          (fun x hx => mul_le_mul_of_nonneg_right hx.2 (sq_nonneg (besselJ1 x)))
        rw [intervalIntegral.integral_const_mul] at hmono
        have hap : 0 < a := by linarith
        have h2a := (div_le_iff₀' (by positivity : 0 < 2 * a)).2 (hlow.trans hmono)
        rw [show a / 512 / (2 * a) = 1 / 1024 by field_simp; ring] at h2a
        exact h2a
      have hint_ext : ∫ x in a..(2 * a), (besselJ1 x) ^ 2 ≤
          ∫ x in a..(((qhi + 1 : ℕ) : ℝ) * θ), (besselJ1 x) ^ 2 := by
        have h1c : Continuous besselJ1 := continuous_iff_continuousAt.2 fun t => (hasDerivAt_besselJ1 t).differentiableAt.continuousAt
        have hsp := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (f := fun x : ℝ => (besselJ1 x) ^ 2)
          ((h1c.pow 2).intervalIntegrable a (2 * a))
          ((h1c.pow 2).intervalIntegrable (2 * a) (((qhi + 1 : ℕ) : ℝ) * θ))
        have hnn : 0 ≤ ∫ x in (2 * a)..(((qhi + 1 : ℕ) : ℝ) * θ), (besselJ1 x) ^ 2 :=
          intervalIntegral.integral_nonneg h2a_le fun x _ => sq_nonneg _
        linarith
      have hlip_j1 : ∀ x y : ℝ, |(besselJ1 x) ^ 2 - (besselJ1 y) ^ 2| ≤ 2 * |x - y| := fun x y => by
        have hJ1d_bd : ∀ t : ℝ, ‖deriv besselJ1 t‖ ≤ 1 := fun t => by
          rw [(hasDerivAt_besselJ1 t).deriv, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
          have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := Real.pi) (C := 1)
            (f := fun φ : ℝ => (Real.cos φ) ^ 2 * Real.cos (t * Real.cos φ))
            (fun φ _ => by
              rw [Real.norm_eq_abs, abs_mul, abs_pow]
              exact (mul_le_mul (pow_le_one₀ (abs_nonneg (Real.cos φ)) (Real.abs_cos_le_one φ))
                (Real.abs_cos_le_one (t * Real.cos φ)) (abs_nonneg _) zero_le_one).trans_eq (mul_one _))
          rw [Real.norm_eq_abs, sub_zero, abs_of_pos Real.pi_pos] at hb
          calc (1 / Real.pi) * |∫ φ in (0 : ℝ)..Real.pi, _| ≤ (1 / Real.pi) * (1 * Real.pi) :=
                mul_le_mul_of_nonneg_left hb (by positivity)
            _ = 1 := by field_simp
        have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.univ) (f := besselJ1)
          (f' := deriv besselJ1) (C := 1)
          (fun t _ => (hasDerivAt_besselJ1 t).hasDerivWithinAt.congr_deriv (hasDerivAt_besselJ1 t).deriv.symm)
          (fun t _ => hJ1d_bd t) convex_univ (Set.mem_univ y) (Set.mem_univ x)
        rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmv
        have hfact : (besselJ1 x) ^ 2 - (besselJ1 y) ^ 2 = (besselJ1 x + besselJ1 y) * (besselJ1 x - besselJ1 y) := by ring
        rw [hfact, abs_mul]
        have hsum_bd : |besselJ1 x + besselJ1 y| ≤ 2 :=
          (abs_add_le _ _).trans (by linarith [besselJ1_abs_le_one x, besselJ1_abs_le_one y])
        nlinarith [abs_nonneg (besselJ1 x - besselJ1 y)]
      have hriem : |(∑ r ∈ Finset.Ico qlo qhi, θ * (besselJ1 (((r + 1 : ℕ) : ℝ) * θ)) ^ 2) -
          ∫ x in a..(((qhi + 1 : ℕ) : ℝ) * θ), (besselJ1 x) ^ 2| ≤ 2 * (k' : ℝ) * θ ^ 2 := by
        have h1c : Continuous besselJ1 := continuous_iff_continuousAt.2 fun t => (hasDerivAt_besselJ1 t).differentiableAt.continuousAt
        have hadj : ∫ x in a..(((qhi + 1 : ℕ) : ℝ) * θ), (besselJ1 x) ^ 2 =
            ∑ r ∈ Finset.Ico qlo qhi, ∫ x in (((r + 1 : ℕ) : ℝ) * θ)..(((r + 2 : ℕ) : ℝ) * θ), (besselJ1 x) ^ 2 := by
          have ht : ∀ n : ℕ, qlo ≤ n →
              ∫ x in (((qlo + 1 : ℕ) : ℝ) * θ)..(((n + 1 : ℕ) : ℝ) * θ), (besselJ1 x) ^ 2 =
              ∑ r ∈ Finset.Ico qlo n, ∫ x in (((r + 1 : ℕ) : ℝ) * θ)..(((r + 2 : ℕ) : ℝ) * θ), (besselJ1 x) ^ 2 := by
            intro n hn
            have hqlo_pos : 0 < qlo := by dsimp [qlo]; omega
            induction n with
            | zero => omega
            | succ m ih =>
              by_cases heq : m + 1 = qlo
              · rw [heq]; simp
              · rw [Finset.sum_Ico_succ_top (by omega), ← ih (by omega),
                  show m + 1 + 1 = m + 2 by omega]
                exact (intervalIntegral.integral_add_adjacent_intervals
                  (f := fun x => besselJ1 x ^ 2)
                  ((h1c.pow 2).intervalIntegrable _ _)
                  ((h1c.pow 2).intervalIntegrable _ _)).symm
          exact ht qhi hqlo_lt.le
        rw [hadj, ← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ r ∈ Finset.Ico qlo qhi, |θ * (besselJ1 (((r + 1 : ℕ) : ℝ) * θ)) ^ 2 -
                ∫ x in (((r + 1 : ℕ) : ℝ) * θ)..(((r + 2 : ℕ) : ℝ) * θ), (besselJ1 x) ^ 2|
            ≤ ∑ r ∈ Finset.Ico qlo qhi, 2 * θ ^ 2 := by
              refine Finset.sum_le_sum fun r _ => ?_
              have hlen : ((r + 2 : ℕ) : ℝ) * θ - ((r + 1 : ℕ) : ℝ) * θ = θ := by push_cast; ring
              have hc : θ * (besselJ1 (((r + 1 : ℕ) : ℝ) * θ)) ^ 2 =
                  ∫ _ in (((r + 1 : ℕ) : ℝ) * θ)..(((r + 2 : ℕ) : ℝ) * θ), (besselJ1 (((r + 1 : ℕ) : ℝ) * θ)) ^ 2 := by
                rw [intervalIntegral.integral_const, smul_eq_mul, hlen]
              rw [hc, ← intervalIntegral.integral_sub intervalIntegrable_const
                ((by fun_prop : Continuous _).intervalIntegrable _ _)]
              have hb := intervalIntegral.norm_integral_le_of_norm_le_const
                (a := ((r + 1 : ℕ) : ℝ) * θ) (b := ((r + 2 : ℕ) : ℝ) * θ) (C := 2 * θ) fun x hx => by
                  rw [Set.uIoc_of_le (by linarith [hlen] : ((r + 1 : ℕ) : ℝ) * θ ≤ ((r + 2 : ℕ) : ℝ) * θ)] at hx
                  rw [Real.norm_eq_abs]
                  have hd : |((r + 1 : ℕ) : ℝ) * θ - x| ≤ θ := abs_le.2 ⟨by linarith [hx.2, hlen], by linarith [hx.1]⟩
                  exact (hlip_j1 _ _).trans (by nlinarith)
              rw [Real.norm_eq_abs, hlen, abs_of_pos hθ0] at hb
              linarith
          _ = ((Finset.Ico qlo qhi).card : ℝ) * (2 * θ ^ 2) := by simp
          _ ≤ (k' : ℝ) * (2 * θ ^ 2) := by nlinarith [hcard_r, sq_nonneg θ]
          _ = 2 * (k' : ℝ) * θ ^ 2 := by ring
      rw [← Finset.mul_sum] at hriem
      have h1 := (abs_le.1 hriem).1
      have h2 := div_le_iff₀' hθ0 |>.2 (by linarith [hint_j1, hint_ext] : 1 / 1024 - 2 * (k' : ℝ) * θ ^ 2 ≤ θ * ∑ r ∈ Finset.Ico qlo qhi, (besselJ1 (((r + 1 : ℕ) : ℝ) * θ)) ^ 2)
      linarith [show (1 / 1024 - 2 * (k' : ℝ) * θ ^ 2) / θ = 1 / (1024 * θ) - 2 * (k' : ℝ) * θ by field_simp]
    -- Combine: (1/k') * ((2/θ^2) * (1/(1024 θ) - 2 k' θ) - (k'/2)*(8 k'^4 θ^4 + 8 k'^2 θ^2)) ≥ 1/(4096 k' θ^3)!
    have hsimp : (2 / θ ^ 2) * (1 / (1024 * θ) - 2 * (k' : ℝ) * θ) -
        ((Finset.Ico qlo qhi).card : ℝ) * (8 * (k' : ℝ) ^ 4 * θ ^ 4 + 8 * (k' : ℝ) ^ 2 * θ ^ 2) ≤
        ∑ r ∈ Finset.Ico qlo qhi, (∑ m ∈ Finset.range (r + 1), (2 * (m : ℝ) + 1) * P m (Real.cos θ)) ^ 2 / ((r : ℝ) + 1) ^ 2 := by
      have h1 : (2 / θ ^ 2) * (∑ r ∈ Finset.Ico qlo qhi, (besselJ1 (((r + 1 : ℕ) : ℝ) * θ)) ^ 2) -
          ((Finset.Ico qlo qhi).card : ℝ) * (8 * (k' : ℝ) ^ 4 * θ ^ 4 + 8 * (k' : ℝ) ^ 2 * θ ^ 2) =
          ∑ r ∈ Finset.Ico qlo qhi, ((2 / θ ^ 2) * (besselJ1 (((r + 1 : ℕ) : ℝ) * θ)) ^ 2 -
            8 * (k' : ℝ) ^ 4 * θ ^ 4 - 8 * (k' : ℝ) ^ 2 * θ ^ 2) := by
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]; simp; ring
      rw [← h1] at hsum_lb
      exact (sub_le_sub_right (mul_le_mul_of_nonneg_left hJ1_sum_lb (by positivity)) _).trans hsum_lb
    have herr_dom : 4 * (k' : ℝ) / θ + 4 * (k' : ℝ) ^ 5 * θ ^ 4 + 4 * (k' : ℝ) ^ 3 * θ ^ 2 ≤
        1 / (1024 * θ ^ 3) := sq_guard_herr_dom hk_big hθ0 hθ.2
    have hfin_num : 1 / (4096 * θ ^ 3) ≤
        ∑ r ∈ Finset.Ico qlo qhi, (∑ m ∈ Finset.range (r + 1), (2 * (m : ℝ) + 1) * P m (Real.cos θ)) ^ 2 / ((r : ℝ) + 1) ^ 2 := by
      have h1 : (2 / θ ^ 2) * (1 / (1024 * θ) - 2 * (k' : ℝ) * θ) = 1 / (512 * θ ^ 3) - 4 * (k' : ℝ) / θ := by
        field_simp; ring
      have h2 : ((Finset.Ico qlo qhi).card : ℝ) * (8 * (k' : ℝ) ^ 4 * θ ^ 4 + 8 * (k' : ℝ) ^ 2 * θ ^ 2) ≤
          4 * (k' : ℝ) ^ 5 * θ ^ 4 + 4 * (k' : ℝ) ^ 3 * θ ^ 2 := by
        have hm := mul_le_mul_of_nonneg_right hcard_r (show 0 ≤ 8 * (k' : ℝ) ^ 4 * θ ^ 4 + 8 * (k' : ℝ) ^ 2 * θ ^ 2 by positivity)
        linarith only [hm]
      have h3 : 1 / (512 * θ ^ 3) - 1 / (1024 * θ ^ 3) = 1 / (1024 * θ ^ 3) := by field_simp; ring
      have h4 : 1 / (4096 * θ ^ 3) ≤ 1 / (1024 * θ ^ 3) := by gcongr; norm_num
      linarith only [hsimp, herr_dom, h1, h2, h3, h4]
    have hdiv := mul_le_mul_of_nonneg_left hfin_num (by positivity : 0 ≤ 1 / (k' : ℝ))
    rw [show (1 / (k' : ℝ)) * (1 / (4096 * θ ^ 3)) = 1 / (4096 * (k' : ℝ) * θ ^ 3) by field_simp] at hdiv
    linarith only [h1nn, hdiv]

/-- Helper: `log k ^ n / k^δ → 0` as `k → (⊤ : ℕ∞)`. -/
lemma eventually_log_pow_le_rpow (n : ℕ) {δ : ℝ} (hδ : 0 < δ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ (k : ℕ) in Filter.atTop, (Real.log (k : ℝ)) ^ n ≤ c * (k : ℝ) ^ δ := by
  by_cases hn : n = 0
  · subst hn
    filter_upwards [Filter.eventually_ge_atTop (Nat.ceil ((1 / c) ^ (1 / δ)) + 1)] with k hk
    simp only [pow_zero]
    have h1 : (1 / c) ^ (1 / δ) ≤ (k : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil _ ≤ k))
    have h2 : 1 / c ≤ (k : ℝ) ^ δ := by
      have := Real.rpow_le_rpow (by positivity) h1 hδ.le
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hδ.ne', Real.rpow_one] at this
    exact (div_le_iff₀' hc).1 h2
  · have hpos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlo := (isLittleO_log_rpow_atTop (show 0 < δ / (n : ℝ) by positivity)).bound
      (show 0 < c ^ (1 / (n : ℝ)) by positivity)
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually hlo, Filter.eventually_ge_atTop 2] with k hk hk2
    have hln : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k))
    rw [Real.norm_of_nonneg hln, Real.norm_of_nonneg (by positivity)] at hk
    have hp := pow_le_pow_left₀ hln hk n
    rw [mul_pow, ← Real.rpow_natCast (c ^ _), ← Real.rpow_mul (by positivity),
      one_div_mul_cancel hpos.ne', Real.rpow_one,
      ← Real.rpow_natCast ((k : ℝ) ^ _), ← Real.rpow_mul (by positivity),
      div_mul_cancel₀ _ hpos.ne'] at hp
    exact hp

/-- Shared elementary properties of `D(k)` and `C(k)`. -/
lemma dcp_basic_props {P : ℕ → ℝ → ℝ} (h0 : ∀ t, P 0 t = 1) (h1 : ∀ t, P 1 t = t)
    (hrec : ∀ (l : ℕ) (t : ℝ), ((l : ℝ) + 2) * P (l + 2) t = (2 * (l : ℝ) + 3) * t * P (l + 1) t - ((l : ℝ) + 1) * P l t) :
    let F := fun (a : ℕ → ℝ) (u : ℝ) => ∑' l, a l * P l u
    let ok := fun a : ℕ → ℝ => Summable (fun l => |a l|) ∧ 0 < a 0
    let D := fun k : ℕ => sSup {r : ℝ | ∃ a, ok a ∧ r = F a 1 / a 0 ∧
      (∀ u ∈ Set.Icc (-1) 1, 0 ≤ F a u) ∧ (∀ l > k, a l ≤ 0)}
    let C := fun k : ℕ => sInf {r : ℝ | ∃ a, ok a ∧ r = F a 1 / a 0 ∧
      (∀ u ∈ Set.Icc (-1) 1, 1 / (k : ℝ) ^ 2 ≤ 2 - 2 * u → F a u ≤ 0) ∧ (∀ l, 0 ≤ a l)}
    (∀ (a : ℕ → ℝ) (u : ℝ), u ∈ Set.Icc (-1 : ℝ) 1 → Summable (fun l => |a l|) → Summable (fun l => a l * P l u)) ∧
    (∀ k : ℕ, BddAbove {r : ℝ | ∃ a, ok a ∧ r = F a 1 / a 0 ∧
      (∀ u ∈ Set.Icc (-1) 1, 0 ≤ F a u) ∧ (∀ l > k, a l ≤ 0)}) ∧
    (∀ k : ℕ, ((k / 2 : ℕ) + 1 : ℝ) ^ 2 ≤ D k) ∧
    (∀ {j k : ℕ}, j ≤ k → D j ≤ D k) ∧
    (∀ k : ℕ, BddBelow {r : ℝ | ∃ a, ok a ∧ r = F a 1 / a 0 ∧
      (∀ u ∈ Set.Icc (-1) 1, 1 / (k : ℝ) ^ 2 ≤ 2 - 2 * u → F a u ≤ 0) ∧ (∀ l, 0 ≤ a l)}) ∧
    (∀ k' : ℕ, 10 ≤ k' → {r : ℝ | ∃ a, ok a ∧ r = F a 1 / a 0 ∧
      (∀ u ∈ Set.Icc (-1) 1, 1 / (k' : ℝ) ^ 2 ≤ 2 - 2 * u → F a u ≤ 0) ∧ (∀ l, 0 ≤ a l)}.Nonempty) ∧
    (∀ {j k : ℕ}, 10 ≤ j → j ≤ k → C j ≤ C k) := by
  intro F ok D C
  -- Elementary properties: D_mono, D_bdd, D_lb, C_mono, C_nonempty, C_nonneg
  have hF_eval : ∀ (a : ℕ → ℝ) (u : ℝ), u ∈ Set.Icc (-1 : ℝ) 1 → Summable (fun l => |a l|) →
      Summable (fun l => a l * P l u) := fun a u hu hs =>
    hs.of_norm_bounded fun l => by
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul_of_nonneg_left (leg_abs_le_one h0 h1 hrec l hu) (abs_nonneg _)).trans_eq (mul_one _)
  have hD_bdd : ∀ k : ℕ, BddAbove {r : ℝ | ∃ a, ok a ∧ r = F a 1 / a 0 ∧
      (∀ u ∈ Set.Icc (-1) 1, 0 ≤ F a u) ∧ (∀ l > k, a l ≤ 0)} := fun k => by
    refine ⟨((k : ℝ) + 1) ^ 2, ?_⟩
    rintro r ⟨a, ⟨hs, ha0⟩, rfl, hnn, hneg⟩
    rw [div_le_iff₀ ha0]
    have hsplit : F a 1 = ∑ l ∈ Finset.range (k + 1), a l + ∑' l, if l ≤ k then 0 else a l := by
      dsimp [F]; simp_rw [leg_one h0 h1 hrec, mul_one]
      have h1s : Summable (fun l => if l ≤ k then a l else 0) :=
        summable_of_ne_finset_zero (s := Finset.range (k + 1)) fun l hl => by
          simp [show ¬ l ≤ k by simp only [Finset.mem_range, not_lt] at hl; omega]
      have h2s : Summable (fun l => if l ≤ k then 0 else a l) :=
        hs.of_norm_bounded fun l => by split_ifs <;> [simp; exact le_refl _]
      have heq : ∑' l, a l = ∑' l, ((if l ≤ k then a l else 0) + (if l ≤ k then 0 else a l)) :=
        congrArg tsum (funext fun l => by split_ifs <;> ring)
      rw [heq, h1s.tsum_add h2s,
        tsum_eq_sum (s := Finset.range (k + 1)) fun l hl => by
          simp [show ¬ l ≤ k by simp only [Finset.mem_range, not_lt] at hl; omega]]
      congr 1; exact Finset.sum_congr rfl fun l hm => by simp [Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)]
    rw [hsplit]
    have htail : ∑' l, (if l ≤ k then 0 else a l) ≤ 0 :=
      tsum_nonpos fun l => by split_ifs with h; exact le_refl _; exact hneg l (by omega)
    have hodd : ∀ n : ℕ, ∑ l ∈ Finset.range (n + 1), (2 * (l : ℝ) + 1) = ((n : ℝ) + 1) ^ 2 := fun n => by
      induction n with
      | zero => simp
      | succ r ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
    have hhead : ∑ l ∈ Finset.range (k + 1), a l ≤ ((k : ℝ) + 1) ^ 2 * a 0 := by
      calc ∑ l ∈ Finset.range (k + 1), a l
          ≤ ∑ l ∈ Finset.range (k + 1), (2 * (l : ℝ) + 1) * a 0 :=
            Finset.sum_le_sum fun l _ => (le_abs_self _).trans (leg_coeff_abs_le h0 h1 hrec hs hnn l)
        _ = (∑ l ∈ Finset.range (k + 1), (2 * (l : ℝ) + 1)) * a 0 := by rw [Finset.sum_mul]
        _ = ((k : ℝ) + 1) ^ 2 * a 0 := by rw [hodd k]
    linarith
  have hD_lb : ∀ k : ℕ, ((k / 2 : ℕ) + 1 : ℝ) ^ 2 ≤ D k := fun k => by
    obtain ⟨c, hcs, hcv, hc0, hc1, hcsum⟩ := leg_sq_kernel_props h0 h1 hrec (k / 2)
    have hmem : ((k / 2 : ℕ) + 1 : ℝ) ^ 2 ∈ {r : ℝ | ∃ a, ok a ∧ r = F a 1 / a 0 ∧
        (∀ u ∈ Set.Icc (-1) 1, 0 ≤ F a u) ∧ (∀ l > k, a l ≤ 0)} :=
      ⟨c, ⟨hcsum, by rw [hc0]; positivity⟩, by dsimp [F]; rw [hc1, hc0]; field_simp,
        fun u _ => by dsimp [F]; rw [hcv u]; exact sq_nonneg _,
        fun l hl => by rw [hcs l (by omega)]⟩
    exact le_csSup (hD_bdd k) hmem
  have hD_mono : ∀ {j k : ℕ}, j ≤ k → D j ≤ D k := fun {j k} hjk => by
    refine csSup_le_csSup (hD_bdd k) ?_ ?_
    · exact ⟨_, ⟨(leg_sq_kernel_props h0 h1 hrec (j / 2)).choose,
        ⟨(leg_sq_kernel_props h0 h1 hrec (j / 2)).choose_spec.2.2.2.2,
          by rw [(leg_sq_kernel_props h0 h1 hrec (j / 2)).choose_spec.2.2.1]; positivity⟩,
        rfl,
        fun u _ => by dsimp [F]; rw [(leg_sq_kernel_props h0 h1 hrec (j / 2)).choose_spec.2.1 u]; exact sq_nonneg _,
        fun l hl => by rw [(leg_sq_kernel_props h0 h1 hrec (j / 2)).choose_spec.1 l (by omega)]⟩⟩
    · rintro r ⟨a, hok, hr, hnn, hneg⟩; exact ⟨a, hok, hr, hnn, fun l hl => hneg l (by omega)⟩
  have hC_bdd : ∀ k : ℕ, BddBelow {r : ℝ | ∃ a, ok a ∧ r = F a 1 / a 0 ∧
      (∀ u ∈ Set.Icc (-1) 1, 1 / (k : ℝ) ^ 2 ≤ 2 - 2 * u → F a u ≤ 0) ∧ (∀ l, 0 ≤ a l)} := fun k => by
    refine ⟨0, ?_⟩
    rintro r ⟨a, ⟨hs, ha0⟩, rfl, _, hann⟩
    exact div_nonneg (tsum_nonneg fun l => by rw [leg_one h0 h1 hrec, mul_one]; exact hann l) ha0.le
  have hC_ne : ∀ k' : ℕ, 10 ≤ k' → {r : ℝ | ∃ a, ok a ∧ r = F a 1 / a 0 ∧
      (∀ u ∈ Set.Icc (-1) 1, 1 / (k' : ℝ) ^ 2 ≤ 2 - 2 * u → F a u ≤ 0) ∧ (∀ l, 0 ≤ a l)}.Nonempty := fun k' hk' => by
    obtain ⟨hs, hnn, hg0, _, hle⟩ := poisson_guard_bounds h0 h1 hrec hk'
    refine ⟨_, ⟨_, ⟨hs, by norm_num⟩, rfl, fun u hu hgap => ?_, hnn⟩⟩
    refine (hle u hu hgap).trans ?_
    have hs_pos : 0 < 1 - u := by linarith [hgap, show 0 < 1 / (k' : ℝ) ^ 2 by positivity]
    have : 0 ≤ 1 / (100 * (k' : ℝ) * (1 - u) * Real.sqrt (1 - u)) := by positivity
    linarith
  have hC_mono : ∀ {j k : ℕ}, 10 ≤ j → j ≤ k → C j ≤ C k := fun {j k} hj hjk => by
    refine csInf_le_csInf (hC_bdd j) (hC_ne k (by omega)) ?_
    rintro r ⟨a, hok, hr, hle, hann⟩
    refine ⟨a, hok, hr, fun u hu hgap => hle u hu ?_, hann⟩
    have hjpos : (0 : ℝ) < (j : ℝ) := by positivity
    have hkr : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hjk
    exact (by gcongr : 1 / (k : ℝ) ^ 2 ≤ 1 / (j : ℝ) ^ 2).trans hgap
  exact ⟨hF_eval, hD_bdd, hD_lb, hD_mono, hC_bdd, hC_ne, hC_mono⟩

end GeoDCP
