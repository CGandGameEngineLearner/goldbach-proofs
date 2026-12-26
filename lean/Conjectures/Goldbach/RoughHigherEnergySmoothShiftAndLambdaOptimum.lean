import Mathlib

private lemma part1_scale_bound (s lam : ℝ) (_hs1 : 1 ≤ s) (_hs2 : s ≤ 2) (hlam : 0 < lam) :
    Real.log ((4 : ℝ) ^ s * (Real.exp 1) ^ 2 * lam) / (2 * Real.sqrt lam) ≤ (2 : ℝ) ^ s := by
  have h2s_pos : 0 < (2 : ℝ) ^ s := Real.rpow_pos_of_pos (by norm_num) s
  have hsqrt_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  set t : ℝ := (2 : ℝ) ^ s * Real.sqrt lam with ht_def
  have ht_pos : 0 < t := mul_pos h2s_pos hsqrt_pos
  have ht_sq : t ^ 2 = (4 : ℝ) ^ s * lam := by
    rw [ht_def, mul_pow, Real.sq_sqrt hlam.le]
    congr 1
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        mul_comm (2 : ℝ) s, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_cast
  have harg : (4 : ℝ) ^ s * (Real.exp 1) ^ 2 * lam = (Real.exp 1 * t) ^ 2 := by
    rw [mul_pow, ht_sq]
    ring
  rw [harg, Real.log_pow, Real.log_mul (Real.exp_pos 1).ne' ht_pos.ne', Real.log_exp]
  have hlog_t : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos ht_pos
  have hnum : (2 : ℝ) * (1 + Real.log t) ≤ 2 * t := by linarith
  have hden_pos : 0 < 2 * Real.sqrt lam := by linarith
  calc ((2 : ℕ) : ℝ) * (1 + Real.log t) / (2 * Real.sqrt lam)
      = (2 : ℝ) * (1 + Real.log t) / (2 * Real.sqrt lam) := by norm_num
    _ ≤ (2 * t) / (2 * Real.sqrt lam) := div_le_div_of_nonneg_right hnum hden_pos.le
    _ = (2 : ℝ) ^ s := by
        rw [ht_def]
        field_simp [hsqrt_pos.ne']

private lemma part2_scale_eq (s : ℝ) (_hs1 : 1 ≤ s) (_hs2 : s ≤ 2) :
    Real.log ((4 : ℝ) ^ s * (Real.exp 1) ^ 2 * (4 : ℝ) ^ (-s)) /
        (2 * Real.sqrt ((4 : ℝ) ^ (-s))) =
      (2 : ℝ) ^ s := by
  have h4s : (4 : ℝ) ^ s * (4 : ℝ) ^ (-s) = 1 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 4), add_neg_cancel, Real.rpow_zero]
  have hnum : (4 : ℝ) ^ s * (Real.exp 1) ^ 2 * (4 : ℝ) ^ (-s) = (Real.exp 1) ^ 2 := by
    calc (4 : ℝ) ^ s * (Real.exp 1) ^ 2 * (4 : ℝ) ^ (-s)
        = ((4 : ℝ) ^ s * (4 : ℝ) ^ (-s)) * (Real.exp 1) ^ 2 := by ring
      _ = (Real.exp 1) ^ 2 := by rw [h4s, one_mul]
  have hsqrt : Real.sqrt ((4 : ℝ) ^ (-s)) = (2 : ℝ) ^ (-s) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [h4, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  rw [hnum, Real.log_pow, Real.log_exp, hsqrt]
  have h2s_pos : 0 < (2 : ℝ) ^ s := Real.rpow_pos_of_pos (by norm_num) s
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  field_simp [h2s_pos.ne']
  norm_num

private lemma part3_monotone_bounds (s : ℝ) (hs1 : 1 ≤ s) (hs2 : s ≤ 2) :
    (25 : ℝ) / 4 ≤ ((2 * s + 1) / (2 : ℝ) ^ (s - 1)) ^ 2 ∧
    ((2 * s + 1) / (2 : ℝ) ^ (s - 1)) ^ 2 ≤ 9 := by
  let f : ℝ → ℝ := fun x => (2 * x + 1) / (2 : ℝ) ^ (x - 1)
  have hf_eq : ∀ x : ℝ, f x = (2 * x + 1) * Real.exp (-(Real.log 2) * (x - 1)) := by
    intro x
    dsimp only [f]
    rw [div_eq_mul_inv, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1
    congr 1
    ring
  have hf_hasDeriv : ∀ x : ℝ,
      HasDerivAt f ((2 - (2 * x + 1) * Real.log 2) * Real.exp (-(Real.log 2) * (x - 1))) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => 2 * y + 1) 2 x := by
      simpa using ((hasDerivAt_id x).const_mul 2).add_const 1
    have h2 : HasDerivAt (fun y : ℝ => -(Real.log 2) * (y - 1)) (-(Real.log 2)) x := by
      simpa using ((hasDerivAt_id x).sub_const 1).const_mul (-(Real.log 2))
    have h3 : HasDerivAt (fun y : ℝ => Real.exp (-(Real.log 2) * (y - 1)))
        (Real.exp (-(Real.log 2) * (x - 1)) * (-(Real.log 2))) x :=
      h2.exp
    have hmul := h1.mul h3
    have hfun : ((fun y : ℝ => 2 * y + 1) * fun y : ℝ => Real.exp (-(Real.log 2) * (y - 1))) = f :=
      funext (fun y => (hf_eq y).symm)
    rw [hfun] at hmul
    convert hmul using 1
    ring
  have hf_anti : AntitoneOn f (Set.Icc 1 2) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 1 2)
    · exact fun x _ => (hf_hasDeriv x).continuousAt.continuousWithinAt
    · exact fun x _ => (hf_hasDeriv x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hf_hasDeriv x).deriv]
      apply mul_nonpos_of_nonpos_of_nonneg _ (Real.exp_pos _).le
      have hlog2 : (2 : ℝ) < 3 * Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hx3 : (3 : ℝ) ≤ 2 * x + 1 := by linarith [hx.1]
      have hlog2_pos : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have : 3 * Real.log 2 ≤ (2 * x + 1) * Real.log 2 :=
        mul_le_mul_of_nonneg_right hx3 hlog2_pos.le
      linarith
  have hlo : f 2 ≤ f s := hf_anti ⟨hs1, hs2⟩ ⟨by norm_num, le_rfl⟩ hs2
  have hhi : f s ≤ f 1 := hf_anti ⟨le_rfl, by norm_num⟩ ⟨hs1, hs2⟩ hs1
  have hf1 : f 1 = 3 := by dsimp only [f]; norm_num
  have hf2 : f 2 = 5 / 2 := by dsimp only [f]; norm_num
  rw [hf2] at hlo
  rw [hf1] at hhi
  constructor
  · calc (25 : ℝ) / 4 = (5 / 2) ^ 2 := by norm_num
      _ ≤ (f s) ^ 2 := pow_le_pow_left₀ (by norm_num) hlo 2
  · calc (f s) ^ 2 ≤ (3 : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) hhi 2
      _ = 9 := by norm_num

private lemma eq_zero_of_integral_nonneg_eq_zero {g : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_nn : ∀ x, 0 ≤ g x)
    (hint : ∫ x in (0 : ℝ)..1, g x = 0) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, g x = 0 := by
  intro x hx
  by_contra hne
  have hpos : 0 < g x := lt_of_le_of_ne (hg_nn x) (Ne.symm hne)
  have hcont_at : ContinuousAt g x := hg_cont.continuousAt
  rcases Metric.continuousAt_iff.mp hcont_at (g x / 2) (by linarith) with ⟨δ, hδ_pos, hδ⟩
  set a : ℝ := max 0 (x - δ / 2) with ha_def
  set b : ℝ := min 1 (x + δ / 2) with hb_def
  have hab : a < b := by
    dsimp only [a, b]
    have hx0 : 0 ≤ x := hx.1
    have hx1 : x ≤ 1 := hx.2
    rw [max_lt_iff, lt_min_iff, lt_min_iff]
    exact ⟨⟨by norm_num, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hge_half : ∀ y ∈ Set.Icc a b, g x / 2 ≤ g y := by
    intro y hy
    have hdist : dist y x < δ := by
      rw [Real.dist_eq, abs_lt]
      have ha_le : x - δ / 2 ≤ y := (le_max_right 0 (x - δ / 2)).trans hy.1
      have hb_ge : y ≤ x + δ / 2 := hy.2.trans (min_le_right 1 (x + δ / 2))
      constructor <;> linarith
    have h := hδ hdist
    rw [Real.dist_eq, abs_lt] at h
    linarith
  have hi_0a : IntervalIntegrable g MeasureTheory.volume 0 a := hg_cont.intervalIntegrable 0 a
  have hi_ab : IntervalIntegrable g MeasureTheory.volume a b := hg_cont.intervalIntegrable a b
  have hi_b1 : IntervalIntegrable g MeasureTheory.volume b 1 := hg_cont.intervalIntegrable b 1
  have h0a_nn : 0 ≤ ∫ y in (0 : ℝ)..a, g y :=
    intervalIntegral.integral_nonneg (le_max_left 0 _) (fun y _ => hg_nn y)
  have hb1_nn : 0 ≤ ∫ y in b..1, g y :=
    intervalIntegral.integral_nonneg (min_le_left 1 _) (fun y _ => hg_nn y)
  have hab_pos : 0 < ∫ y in a..b, g y := by
    have hconst_le : ∫ _y in a..b, (g x / 2) ≤ ∫ y in a..b, g y :=
      intervalIntegral.integral_mono_on hab.le intervalIntegrable_const hi_ab hge_half
    have hconst_eq : ∫ _y in a..b, (g x / 2) = (b - a) * (g x / 2) := by
      simp [intervalIntegral.integral_const]; ring
    rw [hconst_eq] at hconst_le
    have : 0 < (b - a) * (g x / 2) := mul_pos (by linarith) (by linarith)
    linarith
  have hsplit : ∫ y in (0 : ℝ)..1, g y =
      (∫ y in (0 : ℝ)..a, g y) + (∫ y in a..b, g y) + (∫ y in b..1, g y) := by
    rw [intervalIntegral.integral_add_adjacent_intervals hi_0a hi_ab,
        intervalIntegral.integral_add_adjacent_intervals (hi_0a.trans hi_ab) hi_b1]
  linarith

private lemma part4_lp_interpolation (D : Finset ℤ) (s : ℝ) (hs1 : 1 ≤ s) (hs2 : s ≤ 2) :
    let E : ℝ → ℂ := fun α =>
      ∑ k ∈ D, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (α : ℂ))
    ∫ α in (0 : ℝ)..1, ‖E α‖ ^ (2 * s) ≤
      (∫ α in (0 : ℝ)..1, ‖E α‖ ^ 2) ^ (2 - s) *
        (∫ α in (0 : ℝ)..1, ‖E α‖ ^ 4) ^ (s - 1) := by
  intro E
  by_cases h1 : s = 1
  · subst h1
    norm_num
  by_cases h2 : s = 2
  · subst h2
    norm_num
  have hs_gt1 : 1 < s := lt_of_le_of_ne hs1 (Ne.symm h1)
  have hs_lt2 : s < 2 := lt_of_le_of_ne hs2 h2
  set θ1 : ℝ := 2 - s
  set θ2 : ℝ := s - 1
  have hθ1_pos : 0 < θ1 := by dsimp only [θ1]; linarith
  have hθ2_pos : 0 < θ2 := by dsimp only [θ2]; linarith
  have hθ_sum : θ1 + θ2 = 1 := by dsimp only [θ1, θ2]; ring
  have hE_cont : Continuous E := by
    dsimp only [E]
    fun_prop
  have hn_cont : Continuous (fun α => ‖E α‖) := hE_cont.norm
  have h2_cont : Continuous (fun α => ‖E α‖ ^ (2 : ℕ)) := hn_cont.pow 2
  have h4_cont : Continuous (fun α => ‖E α‖ ^ (4 : ℕ)) := hn_cont.pow 4
  have h2s_cont : Continuous (fun α => ‖E α‖ ^ (2 * s)) :=
    hn_cont.rpow_const (fun _ => Or.inr (by linarith))
  set A : ℝ := ∫ α in (0 : ℝ)..1, ‖E α‖ ^ (2 : ℕ)
  set B : ℝ := ∫ α in (0 : ℝ)..1, ‖E α‖ ^ (4 : ℕ)
  have hA_nn : 0 ≤ A :=
    intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => pow_nonneg (norm_nonneg _) 2)
  have hB_nn : 0 ≤ B :=
    intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => pow_nonneg (norm_nonneg _) 4)
  by_cases hA0 : A = 0
  · have hzero : ∀ α ∈ Set.Icc (0 : ℝ) 1, ‖E α‖ ^ (2 : ℕ) = 0 :=
      eq_zero_of_integral_nonneg_eq_zero h2_cont (fun _ => pow_nonneg (norm_nonneg _) 2) hA0
    have hlhs : ∫ α in (0 : ℝ)..1, ‖E α‖ ^ (2 * s) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
      · simp
      · intro α hα
        have hmem : α ∈ Set.Icc (0 : ℝ) 1 := by
          simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hα
        have hn0 : ‖E α‖ = 0 := eq_zero_of_pow_eq_zero (hzero α hmem)
        dsimp only
        rw [hn0, Real.zero_rpow (by linarith)]
    rw [hlhs, hA0, Real.zero_rpow hθ1_pos.ne', zero_mul]
  by_cases hB0 : B = 0
  · have hzero : ∀ α ∈ Set.Icc (0 : ℝ) 1, ‖E α‖ ^ (4 : ℕ) = 0 :=
      eq_zero_of_integral_nonneg_eq_zero h4_cont (fun _ => pow_nonneg (norm_nonneg _) 4) hB0
    have hlhs : ∫ α in (0 : ℝ)..1, ‖E α‖ ^ (2 * s) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
      · simp
      · intro α hα
        have hmem : α ∈ Set.Icc (0 : ℝ) 1 := by
          simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hα
        have hn0 : ‖E α‖ = 0 := eq_zero_of_pow_eq_zero (hzero α hmem)
        dsimp only
        rw [hn0, Real.zero_rpow (by linarith)]
    rw [hlhs, hB0, Real.zero_rpow hθ2_pos.ne', mul_zero]
  have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
  have hB_pos : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm hB0)
  have hden_pos : 0 < A ^ θ1 * B ^ θ2 :=
    mul_pos (Real.rpow_pos_of_pos hA_pos θ1) (Real.rpow_pos_of_pos hB_pos θ2)
  have hpt : ∀ α ∈ Set.Icc (0 : ℝ) 1,
      ‖E α‖ ^ (2 * s) / (A ^ θ1 * B ^ θ2) ≤
      θ1 * (‖E α‖ ^ (2 : ℕ) / A) + θ2 * (‖E α‖ ^ (4 : ℕ) / B) := by
    intro α _
    have hn_nn : 0 ≤ ‖E α‖ := norm_nonneg (E α)
    have hamgm := Real.geom_mean_le_arith_mean2_weighted hθ1_pos.le hθ2_pos.le
      (div_nonneg (pow_nonneg hn_nn 2) hA_pos.le)
      (div_nonneg (pow_nonneg hn_nn 4) hB_pos.le) hθ_sum
    have hlhs_eq :
        (‖E α‖ ^ (2 : ℕ) / A) ^ θ1 * (‖E α‖ ^ (4 : ℕ) / B) ^ θ2 =
        ‖E α‖ ^ (2 * s) / (A ^ θ1 * B ^ θ2) := by
      rw [Real.div_rpow (pow_nonneg hn_nn 2) hA_pos.le,
          Real.div_rpow (pow_nonneg hn_nn 4) hB_pos.le,
          div_mul_div_comm]
      congr 1
      rw [← Real.rpow_natCast ‖E α‖ 2, ← Real.rpow_mul hn_nn,
          ← Real.rpow_natCast ‖E α‖ 4, ← Real.rpow_mul hn_nn,
          ← Real.rpow_add' hn_nn (by dsimp only [θ1, θ2]; push_cast; linarith)]
      congr 1
      dsimp only [θ1, θ2]
      push_cast
      ring
    rwa [hlhs_eq] at hamgm
  have hi_l : IntervalIntegrable (fun α => ‖E α‖ ^ (2 * s) / (A ^ θ1 * B ^ θ2))
      MeasureTheory.volume 0 1 := (h2s_cont.div_const _).intervalIntegrable 0 1
  have hi_r1 : IntervalIntegrable (fun α => θ1 * (‖E α‖ ^ (2 : ℕ) / A))
      MeasureTheory.volume 0 1 := ((h2_cont.div_const A).const_mul θ1).intervalIntegrable 0 1
  have hi_r2 : IntervalIntegrable (fun α => θ2 * (‖E α‖ ^ (4 : ℕ) / B))
      MeasureTheory.volume 0 1 := ((h4_cont.div_const B).const_mul θ2).intervalIntegrable 0 1
  have hint_le := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
    hi_l (hi_r1.add hi_r2) hpt
  rw [intervalIntegral.integral_div,
      intervalIntegral.integral_add hi_r1 hi_r2,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_div,
      intervalIntegral.integral_div] at hint_le
  have hrhs_one : θ1 * (A / A) + θ2 * (B / B) = 1 := by
    rw [div_self hA_pos.ne', div_self hB_pos.ne', mul_one, mul_one, hθ_sum]
  rw [hrhs_one] at hint_le
  have := (div_le_one hden_pos).mp hint_le
  exact this

private lemma part5_coprimality_bridge (k : ℕ) (a b : ℕ → ℕ) (p : ℕ)
    (hk : 2 ≤ k) (_hp : Nat.Prime p)
    (hsum : ∑ i ∈ Finset.range k, a i = ∑ j ∈ Finset.range k, b j)
    (hp_bk1 : p ∣ b (k - 1)) :
    ((∀ i < k, ¬ p ∣ a i) → (∀ j < k - 1, ¬ p ∣ b j) →
      let S0 : ℤ := (∑ i ∈ Finset.range k, (a i : ℤ)) -
        ∑ j ∈ Finset.range (k - 2), (b j : ℤ)
      (p : ℤ) ∣ (b (k - 2) : ℤ) - S0 ∧ ¬ ((p : ℤ) ∣ S0)) ∧
    (∀ i₀ < k, p ∣ a i₀ →
      (∀ i < k, i ≠ i₀ → ¬ p ∣ a i) → (∀ j < k - 1, ¬ p ∣ b j) →
      let S1 : ℤ := (∑ i ∈ (Finset.range k).erase i₀, (a i : ℤ)) -
        ∑ j ∈ Finset.range (k - 2), (b j : ℤ)
      (p : ℤ) ∣ (b (k - 2) : ℤ) - S1 ∧ ¬ ((p : ℤ) ∣ S1)) := by
  have hk_eq : k = (k - 2) + 1 + 1 := by omega
  have hb_split :
      ∑ j ∈ Finset.range k, (b j : ℤ) =
      (∑ j ∈ Finset.range (k - 2), (b j : ℤ)) + (b (k - 2) : ℤ) + (b (k - 1) : ℤ) := by
    conv_lhs => rw [hk_eq]
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have h1 : (k - 2) + 1 = k - 1 := by omega
    rw [h1]
  have hsum_z : ∑ i ∈ Finset.range k, (a i : ℤ) = ∑ j ∈ Finset.range k, (b j : ℤ) := by
    exact_mod_cast hsum
  have hS0_eq :
      (∑ i ∈ Finset.range k, (a i : ℤ)) - ∑ j ∈ Finset.range (k - 2), (b j : ℤ) =
      (b (k - 2) : ℤ) + (b (k - 1) : ℤ) := by
    rw [hsum_z, hb_split]
    ring
  have hp_bk1_z : (p : ℤ) ∣ (b (k - 1) : ℤ) := by exact_mod_cast hp_bk1
  constructor
  · intro _ hbj
    dsimp only
    rw [hS0_eq]
    constructor
    · rw [show (b (k - 2) : ℤ) - ((b (k - 2) : ℤ) + (b (k - 1) : ℤ)) = -(b (k - 1) : ℤ) by ring]
      exact dvd_neg.mpr hp_bk1_z
    · intro hdvd
      have hdvd2 : (p : ℤ) ∣ (b (k - 2) : ℤ) := by
        have := dvd_sub hdvd hp_bk1_z
        simpa using this
      exact hbj (k - 2) (by omega) (Int.natCast_dvd_natCast.mp hdvd2)
  · intro i₀ hi₀ hp_ai0 _ hbj
    dsimp only
    have hmem : i₀ ∈ Finset.range k := Finset.mem_range.mpr hi₀
    have herase :
        ∑ i ∈ (Finset.range k).erase i₀, (a i : ℤ) =
        (∑ i ∈ Finset.range k, (a i : ℤ)) - (a i₀ : ℤ) := by
      have := Finset.add_sum_erase (Finset.range k) (fun i => (a i : ℤ)) hmem
      linarith
    have hS1_eq :
        (∑ i ∈ (Finset.range k).erase i₀, (a i : ℤ)) - ∑ j ∈ Finset.range (k - 2), (b j : ℤ) =
        (b (k - 2) : ℤ) + (b (k - 1) : ℤ) - (a i₀ : ℤ) := by
      rw [herase]
      linarith [hS0_eq]
    have hp_ai0_z : (p : ℤ) ∣ (a i₀ : ℤ) := by exact_mod_cast hp_ai0
    rw [hS1_eq]
    constructor
    · rw [show (b (k - 2) : ℤ) - ((b (k - 2) : ℤ) + (b (k - 1) : ℤ) - (a i₀ : ℤ)) =
          (a i₀ : ℤ) - (b (k - 1) : ℤ) by ring]
      exact dvd_sub hp_ai0_z hp_bk1_z
    · intro hdvd
      have hdvd2 : (p : ℤ) ∣ (b (k - 2) : ℤ) := by
        have := dvd_sub (dvd_add hdvd hp_ai0_z) hp_bk1_z
        convert this using 1
        ring
      exact hbj (k - 2) (by omega) (Int.natCast_dvd_natCast.mp hdvd2)

theorem Conjectures.Goldbach.RoughHigherEnergySmoothShiftAndLambdaOptimum : (by
  classical
  exact
    (∀ (s lam : ℝ), 1 ≤ s → s ≤ 2 → 0 < lam →
      Real.log ((4 : ℝ) ^ s * (Real.exp 1) ^ 2 * lam) / (2 * Real.sqrt lam) ≤ (2 : ℝ) ^ s) ∧
    (∀ s : ℝ, 1 ≤ s → s ≤ 2 →
      Real.log ((4 : ℝ) ^ s * (Real.exp 1) ^ 2 * (4 : ℝ) ^ (-s)) /
          (2 * Real.sqrt ((4 : ℝ) ^ (-s))) =
        (2 : ℝ) ^ s) ∧
    (∀ s : ℝ, 1 ≤ s → s ≤ 2 →
      (25 : ℝ) / 4 ≤ ((2 * s + 1) / (2 : ℝ) ^ (s - 1)) ^ 2 ∧
      ((2 * s + 1) / (2 : ℝ) ^ (s - 1)) ^ 2 ≤ 9) ∧
    (∀ (D : Finset ℤ) (s : ℝ), 1 ≤ s → s ≤ 2 →
      let E : ℝ → ℂ := fun α =>
        ∑ k ∈ D, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (α : ℂ))
      ∫ α in (0 : ℝ)..1, ‖E α‖ ^ (2 * s) ≤
        (∫ α in (0 : ℝ)..1, ‖E α‖ ^ 2) ^ (2 - s) *
          (∫ α in (0 : ℝ)..1, ‖E α‖ ^ 4) ^ (s - 1)) ∧
    (∀ (k : ℕ) (a b : ℕ → ℕ) (p : ℕ),
      2 ≤ k → Nat.Prime p →
      ∑ i ∈ Finset.range k, a i = ∑ j ∈ Finset.range k, b j →
      p ∣ b (k - 1) →
      ((∀ i < k, ¬ p ∣ a i) → (∀ j < k - 1, ¬ p ∣ b j) →
        let S0 : ℤ := (∑ i ∈ Finset.range k, (a i : ℤ)) -
          ∑ j ∈ Finset.range (k - 2), (b j : ℤ)
        (p : ℤ) ∣ (b (k - 2) : ℤ) - S0 ∧ ¬ ((p : ℤ) ∣ S0)) ∧
      (∀ i₀ < k, p ∣ a i₀ →
        (∀ i < k, i ≠ i₀ → ¬ p ∣ a i) → (∀ j < k - 1, ¬ p ∣ b j) →
        let S1 : ℤ := (∑ i ∈ (Finset.range k).erase i₀, (a i : ℤ)) -
          ∑ j ∈ Finset.range (k - 2), (b j : ℤ)
        (p : ℤ) ∣ (b (k - 2) : ℤ) - S1 ∧ ¬ ((p : ℤ) ∣ S1)))) := by
  classical
  exact ⟨part1_scale_bound, part2_scale_eq, part3_monotone_bounds,
    part4_lp_interpolation, part5_coprimality_bridge⟩
