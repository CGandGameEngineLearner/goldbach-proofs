import Mathlib

namespace Conjectures.EdgePublic.FerroThermalPressureLimits

open scoped BigOperators Real

noncomputable def pressTerm (b : ℝ) (j : ℕ) : ℝ :=
  Real.exp (-b * ((j : ℝ) + 1)) / ((j : ℝ) + 1) ^ ((5 : ℝ) / 2)

noncomputable def pressP (b : ℝ) : ℝ :=
  (2 * Real.pi) ^ (-(3 : ℝ) / 2) * ∑' j : ℕ, pressTerm b j

lemma pressTerm_nonneg (b : ℝ) (j : ℕ) : 0 ≤ pressTerm b j := by
  unfold pressTerm; positivity

lemma pressTerm_pos (b : ℝ) (j : ℕ) : 0 < pressTerm b j := by
  unfold pressTerm; positivity

lemma pressTerm_le_zero {b : ℝ} (hb : 0 ≤ b) (j : ℕ) : pressTerm b j ≤ pressTerm 0 j := by
  unfold pressTerm
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [neg_zero, zero_mul, Real.exp_zero]
  exact Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) j])

lemma summable_inv_nat_add_one_rpow {s : ℝ} (hs : 1 < s) :
    Summable (fun j : ℕ => 1 / ((j : ℝ) + 1) ^ s) := by
  have h := Real.summable_nat_rpow_inv.mpr hs
  have hshift : Summable (fun j : ℕ => (((j + 1 : ℕ) : ℝ) ^ s)⁻¹) := h.comp_injective Nat.succ_injective
  refine hshift.congr fun j => ?_
  rw [one_div, Nat.cast_add, Nat.cast_one]

lemma summable_pressTerm {b : ℝ} (hb : 0 ≤ b) : Summable (pressTerm b) := by
  refine (summable_inv_nat_add_one_rpow (by norm_num : (1 : ℝ) < 5 / 2)).of_nonneg_of_le
    (pressTerm_nonneg b) fun j => ?_
  have h := pressTerm_le_zero hb j
  unfold pressTerm at h ⊢
  simpa using h

lemma pressP_nonneg (b : ℝ) : 0 ≤ pressP b := by
  unfold pressP
  exact mul_nonneg (by positivity) (tsum_nonneg (pressTerm_nonneg b))

lemma pressP_pos {b : ℝ} (hb : 0 ≤ b) : 0 < pressP b := by
  unfold pressP
  refine mul_pos (by positivity) ?_
  have h0 : pressTerm b 0 ≤ ∑' j : ℕ, pressTerm b j :=
    (summable_pressTerm hb).le_tsum 0 (fun j _ => pressTerm_nonneg b j)
  exact lt_of_lt_of_le (pressTerm_pos b 0) h0

lemma pressP_anti {b₁ b₂ : ℝ} (h1 : 0 ≤ b₁) (h12 : b₁ ≤ b₂) : pressP b₂ ≤ pressP b₁ := by
  unfold pressP
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (summable_pressTerm (le_trans h1 h12)).tsum_le_tsum (fun j => ?_) (summable_pressTerm h1)
  unfold pressTerm
  refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity)
  nlinarith [Nat.cast_nonneg (α := ℝ) j]

lemma tendsto_pressP_zero :
    Filter.Tendsto pressP (nhdsWithin 0 (Set.Ioi 0)) (nhds (pressP 0)) := by
  have hsum : Filter.Tendsto (fun b : ℝ => ∑' j : ℕ, pressTerm b j)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (∑' j : ℕ, pressTerm 0 j)) := by
    refine tendsto_tsum_of_dominated_convergence (summable_pressTerm le_rfl) ?_ ?_
    · intro j
      have hc : Continuous (fun b : ℝ => pressTerm b j) := by unfold pressTerm; fun_prop
      exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with b hb j
      rw [Real.norm_of_nonneg (pressTerm_nonneg b j)]
      exact pressTerm_le_zero (Set.mem_Ioi.mp hb).le j
  exact hsum.const_mul _

/-- 1D Gaussian tail bound on `ℕ`: for `a > 0`,
`∑_{k=1}^∞ exp(-a k^2) ≤ √(π / a) / 2 ≤ ∑_{k=0}^∞ exp(-a k^2)`. -/
lemma gauss_sum_nat_bounds {a : ℝ} (ha : 0 < a) :
    ∑' k : ℕ, Real.exp (-a * ((k : ℝ) + 1) ^ 2) ≤ Real.sqrt (Real.pi / a) / 2 ∧
    Real.sqrt (Real.pi / a) / 2 ≤ ∑' k : ℕ, Real.exp (-a * (k : ℝ) ^ 2) := by
  have hint_half : ∫ x in Set.Ioi (0 : ℝ), Real.exp (-a * x ^ 2) = Real.sqrt (Real.pi / a) / 2 :=
    integral_gaussian_Ioi a
  have hsum0 : Summable (fun k : ℕ => Real.exp (-a * (k : ℝ) ^ 2)) := by
    have hcomp : Summable (fun k : ℕ => Real.exp (-a * (k : ℝ))) := by
      refine (summable_geometric_of_lt_one (Real.exp_pos (-a)).le
        (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha))).congr fun k => ?_
      rw [← Real.exp_nat_mul]; congr 1; ring
    refine hcomp.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) fun k => Real.exp_le_exp.mpr ?_
    have hk : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
      have : k ≤ k * k := by
        cases k with
        | zero => simp
        | succ m => exact Nat.le_mul_of_pos_right _ (Nat.succ_pos m)
      have hr : (k : ℝ) ≤ (k : ℝ) * (k : ℝ) := by exact_mod_cast this
      linarith [sq (k : ℝ)]
    nlinarith
  have hsum1 : Summable (fun k : ℕ => Real.exp (-a * ((k : ℝ) + 1) ^ 2)) := by
    refine (hsum0.comp_injective Nat.succ_injective).congr fun k => ?_
    change Real.exp (-a * ((k + 1 : ℕ) : ℝ) ^ 2) = Real.exp (-a * ((k : ℝ) + 1) ^ 2)
    push_cast; rfl
  have hstep_le : ∀ k : ℕ, Real.exp (-a * ((k : ℝ) + 1) ^ 2) ≤
      ∫ x in (k : ℝ)..((k : ℝ) + 1), Real.exp (-a * x ^ 2) := by
    intro k
    have hc : Continuous (fun x : ℝ => Real.exp (-a * x ^ 2)) := by fun_prop
    calc Real.exp (-a * ((k : ℝ) + 1) ^ 2)
        = ∫ _x in (k : ℝ)..((k : ℝ) + 1), Real.exp (-a * ((k : ℝ) + 1) ^ 2) := by simp
      _ ≤ ∫ x in (k : ℝ)..((k : ℝ) + 1), Real.exp (-a * x ^ 2) := by
          refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
            (hc.intervalIntegrable _ _) fun x hx => Real.exp_le_exp.mpr ?_
          have hsq : x ^ 2 ≤ ((k : ℝ) + 1) ^ 2 :=
            pow_le_pow_left₀ (le_trans (Nat.cast_nonneg k) hx.1) hx.2 2
          nlinarith
  have hstep_ge : ∀ k : ℕ, ∫ x in (k : ℝ)..((k : ℝ) + 1), Real.exp (-a * x ^ 2) ≤
      Real.exp (-a * (k : ℝ) ^ 2) := by
    intro k
    have hc : Continuous (fun x : ℝ => Real.exp (-a * x ^ 2)) := by fun_prop
    calc ∫ x in (k : ℝ)..((k : ℝ) + 1), Real.exp (-a * x ^ 2)
        ≤ ∫ _x in (k : ℝ)..((k : ℝ) + 1), Real.exp (-a * (k : ℝ) ^ 2) := by
          refine intervalIntegral.integral_mono_on (by linarith)
            (hc.intervalIntegrable _ _) intervalIntegrable_const fun x hx => Real.exp_le_exp.mpr ?_
          have hsq : (k : ℝ) ^ 2 ≤ x ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg k) hx.1 2
          nlinarith
      _ = Real.exp (-a * (k : ℝ) ^ 2) := by simp
  have hpart : ∀ N : ℕ, ∑ k ∈ Finset.range N, ∫ x in (k : ℝ)..((k : ℝ) + 1), Real.exp (-a * x ^ 2) =
      ∫ x in (0 : ℝ)..(N : ℝ), Real.exp (-a * x ^ 2) := by
    intro N; induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      have hc : Continuous (fun x : ℝ => Real.exp (-a * x ^ 2)) := by fun_prop
      simpa [Nat.cast_succ] using intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable (0 : ℝ) (N : ℝ)) (hc.intervalIntegrable (N : ℝ) ((N : ℝ) + 1))
  have htend_int : Filter.Tendsto (fun N : ℕ => ∫ x in (0 : ℝ)..(N : ℝ), Real.exp (-a * x ^ 2))
      Filter.atTop (nhds (Real.sqrt (Real.pi / a) / 2)) := by
    rw [← hint_half]
    have hgi : MeasureTheory.IntegrableOn (fun x : ℝ => Real.exp (-a * x ^ 2)) (Set.Ioi 0) :=
      (integrable_exp_neg_mul_sq ha).integrableOn
    have h1 := MeasureTheory.intervalIntegral_tendsto_integral_Ioi (0 : ℝ) hgi tendsto_natCast_atTop_atTop
    exact h1
  constructor
  · have hle : ∀ N : ℕ, ∑ k ∈ Finset.range N, Real.exp (-a * ((k : ℝ) + 1) ^ 2) ≤
        ∫ x in (0 : ℝ)..(N : ℝ), Real.exp (-a * x ^ 2) := fun N => by
      rw [← hpart N]; exact Finset.sum_le_sum fun k _ => hstep_le k
    exact le_of_tendsto_of_tendsto hsum1.hasSum.tendsto_sum_nat htend_int
      (Filter.Eventually.of_forall hle)
  · have hge : ∀ N : ℕ, ∫ x in (0 : ℝ)..(N : ℝ), Real.exp (-a * x ^ 2) ≤
        ∑ k ∈ Finset.range N, Real.exp (-a * (k : ℝ) ^ 2) := fun N => by
      rw [← hpart N]; exact Finset.sum_le_sum fun k _ => hstep_ge k
    exact le_of_tendsto_of_tendsto htend_int hsum0.hasSum.tendsto_sum_nat
      (Filter.Eventually.of_forall hge)

lemma one_sub_cos_le_half_sq (θ : ℝ) : 1 - Real.cos θ ≤ θ ^ 2 / 2 := by
  have hsin : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
    have := Real.cos_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at this
    linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  rw [hsin]
  have hs : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
  have hsq : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
    rw [← sq_abs (Real.sin (θ / 2)), ← sq_abs (θ / 2)]
    exact pow_le_pow_left₀ (abs_nonneg _) hs 2
  linarith

lemma one_sub_cos_ge_quad {θ : ℝ} (h0 : 0 ≤ θ) (hpi : θ ≤ Real.pi) :
    2 / Real.pi ^ 2 * θ ^ 2 ≤ 1 - Real.cos θ := by
  have hsin : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
    have := Real.cos_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at this
    linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  rw [hsin]
  have hj : 2 / Real.pi * (θ / 2) ≤ Real.sin (θ / 2) :=
    Real.mul_le_sin (by linarith) (by linarith)
  have hsq : (2 / Real.pi * (θ / 2)) ^ 2 ≤ Real.sin (θ / 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hj 2
  have heq : 2 * (2 / Real.pi * (θ / 2)) ^ 2 = 2 / Real.pi ^ 2 * θ ^ 2 := by ring
  linarith

lemma one_sub_cos_ge_sharp {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ θ₀ : ℝ, 0 < θ₀ ∧ θ₀ ≤ Real.pi ∧
      ∀ θ : ℝ, 0 ≤ θ → θ ≤ θ₀ → (1 - δ) * (θ ^ 2 / 2) ≤ 1 - Real.cos θ := by
  have hlim : Filter.Tendsto (fun x : ℝ => Real.sin x / x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have hd : HasDerivAt Real.sin 1 0 := by simpa using Real.hasDerivAt_sin 0
    have h := hd.tendsto_slope_zero_right
    refine h.congr' (Filter.Eventually.of_forall fun x => ?_)
    simp [smul_eq_mul, div_eq_inv_mul]
  have hsqrt : Real.sqrt (1 - δ) < 1 :=
    calc Real.sqrt (1 - δ) < Real.sqrt 1 := Real.sqrt_lt_sqrt (by linarith) (by linarith)
      _ = 1 := Real.sqrt_one
  have hev : ∀ᶠ x in nhdsWithin (0 : ℝ) (Set.Ioi 0), Real.sqrt (1 - δ) < Real.sin x / x :=
    hlim.eventually (Ioi_mem_nhds hsqrt)
  rw [Filter.Eventually, Metric.mem_nhdsWithin_iff] at hev
  obtain ⟨r, hr, hbd⟩ := hev
  set θ₀ : ℝ := min r Real.pi
  refine ⟨θ₀, lt_min hr Real.pi_pos, min_le_right _ _, fun θ h0 hle => ?_⟩
  by_cases hθ0 : θ = 0
  · subst hθ0; simp
  · have hθpos : 0 < θ := lt_of_le_of_ne h0 (Ne.symm hθ0)
    have hdist : dist (θ / 2) 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
      have := min_le_left r Real.pi; linarith
    have hrat : Real.sqrt (1 - δ) < Real.sin (θ / 2) / (θ / 2) :=
      hbd ⟨Metric.mem_ball.mpr hdist, show 0 < θ / 2 by linarith⟩
    have hsin_lb : Real.sqrt (1 - δ) * (θ / 2) ≤ Real.sin (θ / 2) :=
      ((lt_div_iff₀ (by linarith : 0 < θ / 2)).mp hrat).le
    have hsq : (Real.sqrt (1 - δ) * (θ / 2)) ^ 2 ≤ Real.sin (θ / 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hsin_lb 2
    rw [mul_pow, Real.sq_sqrt (by linarith)] at hsq
    have hcos : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
      have := Real.cos_two_mul (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at this
      linarith [Real.sin_sq_add_cos_sq (θ / 2)]
    linarith

lemma neg_log_one_sub_eq_tsum {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    -Real.log (1 - x) = ∑' j : ℕ, x ^ (j + 1) / ((j : ℝ) + 1) := by
  have h := Real.hasSum_pow_div_log_of_abs_lt_one (by rwa [abs_of_nonneg h0])
  exact h.tsum_eq.symm

lemma summable_geom_div_nat {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    Summable (fun j : ℕ => x ^ (j + 1) / ((j : ℝ) + 1)) :=
  (Real.hasSum_pow_div_log_of_abs_lt_one (by rwa [abs_of_nonneg h0])).summable

private lemma dirichlet_term_lb {b η cK Jpos : ℝ} {K r0 j : ℕ}
    (hK_pos : (0 : ℝ) < K) (hK20 : (20 : ℝ) < K) (hη_pos : 0 < η) (hη2 : η ≤ 1 / 2)
    (hcK_def : cK = 12 * Real.sqrt (2 * Real.pi * Jpos)) (hK_c : cK / η < (K : ℝ))
    (hj_le : (j : ℝ) + 1 ≤ Jpos)
    (hsum_amin : Summable (fun k : ℕ => Real.exp (-(Real.pi ^ 2 / (2 * (K : ℝ) ^ 2)) * ((k : ℝ) + 1) ^ 2)))
    (hr0 : (∑' k : ℕ, Real.exp (-(Real.pi ^ 2 / (2 * (K : ℝ) ^ 2)) * ((k : ℝ) + 1) ^ 2)) - 1 / 2 <
      ∑ i ∈ Finset.range r0, Real.exp (-(Real.pi ^ 2 / (2 * (K : ℝ) ^ 2)) * ((i : ℝ) + 1) ^ 2)) :
    (K : ℝ) ^ 3 * (2 * Real.pi) ^ (-(3 : ℝ) / 2) * pressTerm b j * (1 - η) ≤
    Real.exp (-b * ((j : ℝ) + 1)) / ((j : ℝ) + 1) *
      (∑ k ∈ Finset.range r0,
        Real.exp (-(((j : ℝ) + 1) * Real.pi ^ 2 / (2 * ((K : ℝ) - 1) ^ 2)) * ((k : ℝ) + 1) ^ 2)) ^ 3 := by
  set a_min : ℝ := Real.pi ^ 2 / (2 * (K : ℝ) ^ 2)
  set aj : ℝ := ((j : ℝ) + 1) * Real.pi ^ 2 / (2 * ((K : ℝ) - 1) ^ 2)
  have hKm1_pos : (0 : ℝ) < (K : ℝ) - 1 := by linarith only [hK20]
  have haj_pos : 0 < aj := by dsimp [aj]; positivity
  have haj_ge : a_min ≤ aj := by
    dsimp [a_min, aj]
    refine div_le_div₀ (by positivity) ?_ (by positivity) (by nlinarith only [hK20])
    have hjnn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    nlinarith only [sq_pos_of_pos Real.pi_pos, hjnn]
  have htail : (∑' k : ℕ, Real.exp (-aj * ((k : ℝ) + 1) ^ 2)) -
      ∑ k ∈ Finset.range r0, Real.exp (-aj * ((k : ℝ) + 1) ^ 2) ≤ 1 / 2 := by
    have hsj : Summable (fun k : ℕ => Real.exp (-aj * ((k : ℝ) + 1) ^ 2)) :=
      hsum_amin.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) fun k =>
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg haj_ge) (sq_nonneg _))
    have hdiff1 := hsj.sum_add_tsum_nat_add r0
    have hdiff2 := hsum_amin.sum_add_tsum_nat_add r0
    have hle_tail : (∑' k : ℕ, Real.exp (-aj * (((k + r0 : ℕ) : ℝ) + 1) ^ 2)) ≤
        ∑' k : ℕ, Real.exp (-a_min * (((k + r0 : ℕ) : ℝ) + 1) ^ 2) :=
      (hsj.comp_injective (add_left_injective r0)).tsum_le_tsum
        (fun k => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg haj_ge) (sq_nonneg _)))
        (hsum_amin.comp_injective (add_left_injective r0))
    linarith only [hdiff1, hdiff2, hr0, hle_tail]
  have hg1 := (gauss_sum_nat_bounds haj_pos).2
  have hsplit0 : ∑' k : ℕ, Real.exp (-aj * (k : ℝ) ^ 2) =
      1 + ∑' k : ℕ, Real.exp (-aj * ((k : ℝ) + 1) ^ 2) := by
    have hs0 : Summable (fun k : ℕ => Real.exp (-aj * (k : ℝ) ^ 2)) := by
      have hc : Summable (fun k : ℕ => Real.exp (-aj * (k : ℝ))) :=
        (summable_geometric_of_lt_one (Real.exp_pos _).le
          (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr haj_pos))).congr fun k => by
          rw [← Real.exp_nat_mul]; congr 1; ring
      refine hc.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) fun k => Real.exp_le_exp.mpr ?_
      have hk : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
        have : k ≤ k * k := by cases k with | zero => simp | succ m => exact Nat.le_mul_of_pos_right _ (Nat.succ_pos m)
        have hr : (k : ℝ) ≤ (k : ℝ) * (k : ℝ) := by exact_mod_cast this
        linarith only [hr, sq (k : ℝ)]
      exact mul_le_mul_of_nonpos_left hk (neg_nonpos.mpr haj_pos.le)
    rw [hs0.tsum_eq_zero_add]; simp [Nat.cast_add, Nat.cast_one]
  have hS_lb : Real.sqrt (Real.pi / aj) / 2 - 3 / 2 ≤
      ∑ k ∈ Finset.range r0, Real.exp (-aj * ((k : ℝ) + 1) ^ 2) := by linarith only [hg1, hsplit0, htail]
  set D : ℝ := Real.sqrt (2 * Real.pi * ((j : ℝ) + 1))
  have hD_pos : 0 < D := by dsimp [D]; positivity
  have hrat_eq : Real.sqrt (Real.pi / aj) / 2 = ((K : ℝ) - 1) / D := by
    have h1 : Real.pi / aj = 2 * ((K : ℝ) - 1) ^ 2 / (Real.pi * ((j : ℝ) + 1)) := by
      dsimp [aj]; field_simp [Real.pi_ne_zero]
    rw [h1, Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num), Real.sqrt_sq hKm1_pos.le]
    have hsqj : D = Real.sqrt 2 * Real.sqrt (Real.pi * ((j : ℝ) + 1)) := by
      dsimp [D]; rw [show 2 * Real.pi * ((j : ℝ) + 1) = 2 * (Real.pi * ((j : ℝ) + 1)) by ring, Real.sqrt_mul (by norm_num)]
    rw [hsqj]
    have hne2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    have hnej : Real.sqrt (Real.pi * ((j : ℝ) + 1)) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
    field_simp [hne2, hnej]; rw [Real.sq_sqrt (by norm_num)]
  have hsq_ge1 : (1 : ℝ) ≤ D := by
    have h2 : (1 : ℝ) ≤ 2 * Real.pi * ((j : ℝ) + 1) := by
      nlinarith only [Real.pi_gt_three, Nat.cast_nonneg (α := ℝ) j]
    have hsq := Real.sq_sqrt (by linarith only [h2] : 0 ≤ 2 * Real.pi * ((j : ℝ) + 1))
    nlinarith only [h2, hsq, Real.sqrt_nonneg (2 * Real.pi * ((j : ℝ) + 1))]
  set u : ℝ := 4 * D / (K : ℝ)
  have hu_nn : 0 ≤ u := by dsimp [u]; positivity
  have hS_lb2 : (K : ℝ) / D * (1 - u) ≤ ∑ k ∈ Finset.range r0, Real.exp (-aj * ((k : ℝ) + 1) ^ 2) := by
    rw [hrat_eq] at hS_lb
    have hcalc : (K : ℝ) / D * (1 - u) = (K : ℝ) / D - 4 := by dsimp [u]; field_simp [hD_pos.ne', hK_pos.ne']
    have hdiff : ((K : ℝ) - 1) / D = (K : ℝ) / D - 1 / D := by rw [sub_div]
    have hinv1 : 1 / D ≤ 1 := (div_le_one hD_pos).mpr hsq_ge1
    linarith only [hS_lb, hcalc, hdiff, hinv1]
  have hu_le : 3 * u ≤ η := by
    have hsq_le : D ≤ Real.sqrt (2 * Real.pi * Jpos) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hj_le (by positivity))
    have hcK_lt : cK < (K : ℝ) * η := (div_lt_iff₀ hη_pos).mp hK_c
    dsimp [u]; rw [show 3 * (4 * D / (K : ℝ)) = 12 * D / (K : ℝ) by ring, div_le_iff₀ hK_pos]
    rw [hcK_def] at hcK_lt; linarith only [hsq_le, hcK_lt]
  have h1mu_nn : 0 ≤ 1 - u := by linarith only [hu_nn, hu_le, hη2]
  have hcube_lb : 1 - η ≤ (1 - u) ^ 3 := by
    have hu1 : u ≤ 1 := by linarith only [hu_nn, hu_le, hη2]
    have hm : 0 ≤ u * (3 * u - u ^ 2) := mul_nonneg hu_nn (by nlinarith only [hu_nn, hu1])
    have hid : (1 - u) ^ 3 - (1 - 3 * u) = u * (3 * u - u ^ 2) := by ring
    linarith only [hm, hid, hu_le]
  have hpow3 : ((K : ℝ) / D) ^ 3 * (1 - η) ≤
      (∑ k ∈ Finset.range r0, Real.exp (-aj * ((k : ℝ) + 1) ^ 2)) ^ 3 :=
    calc ((K : ℝ) / D) ^ 3 * (1 - η)
        ≤ ((K : ℝ) / D) ^ 3 * (1 - u) ^ 3 := mul_le_mul_of_nonneg_left hcube_lb (by positivity)
      _ = ((K : ℝ) / D * (1 - u)) ^ 3 := by rw [mul_pow]
      _ ≤ _ := pow_le_pow_left₀ (mul_nonneg (by positivity) h1mu_nn) hS_lb2 3
  have hcoef_eq : (K : ℝ) ^ 3 * (2 * Real.pi) ^ (-(3 : ℝ) / 2) * pressTerm b j =
      Real.exp (-b * ((j : ℝ) + 1)) / ((j : ℝ) + 1) * ((K : ℝ) / D) ^ 3 := by
    unfold pressTerm
    have hsq_eq : D ^ 3 = (2 * Real.pi) ^ ((3 : ℝ) / 2) * ((j : ℝ) + 1) ^ ((3 : ℝ) / 2) := by
      dsimp [D]; rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        show ((1 : ℝ) / 2) * (3 : ℕ) = (3 : ℝ) / 2 by norm_num, Real.mul_rpow (by positivity) (by positivity)]
    rw [div_pow, hsq_eq, show -(3 : ℝ) / 2 = -((3 : ℝ) / 2) by ring, Real.rpow_neg (by positivity),
      show ((5 : ℝ) / 2) = 1 + (3 : ℝ) / 2 by norm_num, Real.rpow_add (by positivity), Real.rpow_one]
    field_simp
  rw [mul_assoc, show (K : ℝ) ^ 3 * (2 * Real.pi) ^ (-(3 : ℝ) / 2) * (pressTerm b j * (1 - η)) =
      Real.exp (-b * ((j : ℝ) + 1)) / ((j : ℝ) + 1) * (((K : ℝ) / D) ^ 3 * (1 - η)) by
    rw [← mul_assoc, hcoef_eq, mul_assoc]]
  exact mul_le_mul_of_nonneg_left hpow3 (by positivity)

private lemma dirichlet_log_term_ge {b β K : ℝ} {M J : ℕ} (hb : 0 < b) (hβ : 16 ≤ β)
    (hK20 : 20 < K) (hM1_ge : (K - 1) * Real.sqrt β ≤ (M : ℝ) + 1) {r0 : ℕ} (q : Fin 3 → Fin r0) :
    ∑ j ∈ Finset.range J, Real.exp (-b * ((j : ℝ) + 1)) / ((j : ℝ) + 1) *
      ∏ i : Fin 3, Real.exp (-(((j : ℝ) + 1) * Real.pi ^ 2 / (2 * (K - 1) ^ 2)) * (((q i).val : ℝ) + 1) ^ 2) ≤
    -Real.log (1 - Real.exp (-b - β * ∑ i : Fin 3,
      (1 - Real.cos (Real.pi * (((q i).val : ℝ) + 1) / ((M : ℝ) + 1))))) := by
  have hM1_pos : (0 : ℝ) < (M : ℝ) + 1 := by
    have : 4 ≤ Real.sqrt β := by nlinarith only [Real.sq_sqrt (by linarith only [hβ] : 0 ≤ β), Real.sqrt_nonneg β, hβ]
    nlinarith only [hK20, this, hM1_ge]
  set lamq := ∑ i : Fin 3, (1 - Real.cos (Real.pi * (((q i).val : ℝ) + 1) / ((M : ℝ) + 1)))
  have hlam_nn : 0 ≤ lamq := Finset.sum_nonneg fun _ _ => sub_nonneg.mpr (Real.cos_le_one _)
  set x := Real.exp (-b - β * lamq)
  have hx_nn : 0 ≤ x := (Real.exp_pos _).le
  have hx_lt : x < 1 := Real.exp_lt_one_iff.mpr (by nlinarith only [hb, hβ, hlam_nn])
  rw [neg_log_one_sub_eq_tsum hx_nn hx_lt]
  refine le_trans ?_ ((summable_geom_div_nat hx_nn hx_lt).sum_le_tsum (Finset.range J) fun j _ => by positivity)
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← Real.exp_sum, show x ^ (j + 1) / ((j : ℝ) + 1) =
      Real.exp (-b * ((j : ℝ) + 1)) / ((j : ℝ) + 1) * Real.exp (-(((j : ℝ) + 1) * β) * lamq) by
    dsimp [x]; rw [← Real.exp_nat_mul, Nat.cast_succ, div_mul_eq_mul_div, ← Real.exp_add]; congr 2; ring]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have hlam_ub : lamq ≤ (Real.pi ^ 2 / (2 * ((M : ℝ) + 1) ^ 2)) * ∑ i : Fin 3, (((q i).val : ℝ) + 1) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 := one_sub_cos_le_half_sq (Real.pi * (((q i).val : ℝ) + 1) / ((M : ℝ) + 1))
    have heq : (Real.pi * (((q i).val : ℝ) + 1) / ((M : ℝ) + 1)) ^ 2 / 2 =
        Real.pi ^ 2 / (2 * ((M : ℝ) + 1) ^ 2) * (((q i).val : ℝ) + 1) ^ 2 := by field_simp
    linarith only [h1, heq]
  have hfrac : β / ((M : ℝ) + 1) ^ 2 ≤ 1 / (K - 1) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by nlinarith only [hK20])]
    have hsq : ((K - 1) * Real.sqrt β) ^ 2 ≤ ((M : ℝ) + 1) ^ 2 :=
      pow_le_pow_left₀ (by nlinarith only [hK20, Real.sqrt_nonneg β]) hM1_ge 2
    rw [mul_pow, Real.sq_sqrt (by linarith only [hβ])] at hsq
    linarith only [hsq]
  have hsum_nn : 0 ≤ ∑ i : Fin 3, (((q i).val : ℝ) + 1) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcoef : ((j : ℝ) + 1) * β * (Real.pi ^ 2 / (2 * ((M : ℝ) + 1) ^ 2)) ≤
      ((j : ℝ) + 1) * Real.pi ^ 2 / (2 * (K - 1) ^ 2) := by
    calc ((j : ℝ) + 1) * β * (Real.pi ^ 2 / (2 * ((M : ℝ) + 1) ^ 2))
        = ((j : ℝ) + 1) * Real.pi ^ 2 / 2 * (β / ((M : ℝ) + 1) ^ 2) := by field_simp
      _ ≤ ((j : ℝ) + 1) * Real.pi ^ 2 / 2 * (1 / (K - 1) ^ 2) :=
          mul_le_mul_of_nonneg_left hfrac (by positivity)
      _ = ((j : ℝ) + 1) * Real.pi ^ 2 / (2 * (K - 1) ^ 2) := by field_simp
  rw [← Finset.mul_sum]
  have h1 := mul_le_mul_of_nonneg_left hlam_ub (by positivity : 0 ≤ ((j : ℝ) + 1) * β)
  have h2 := mul_le_mul_of_nonneg_right hcoef hsum_nn
  linarith only [h1, h2]

/-- Single-mode Dirichlet eigenvalue sum lower bound. -/
lemma dirichlet_log_sum_lb {b ε : ℝ} (hb : 0 < b) (hε : 0 < ε) :
    ∃ K0 : ℕ, 1 ≤ K0 ∧ ∀ K : ℕ, K0 ≤ K →
      ∃ r0 : ℕ, 1 ≤ r0 ∧ ∃ B0 : ℝ, 1 ≤ B0 ∧
        ∀ β : ℝ, B0 ≤ β → ∀ M : ℕ, (K : ℝ) * Real.sqrt β - 3 ≤ (M : ℝ) →
          (K : ℝ) ^ 3 * (pressP b - ε) ≤
            ∑ q : Fin 3 → Fin r0,
              -Real.log (1 - Real.exp (-b - β * ∑ i : Fin 3,
                (1 - Real.cos (Real.pi * (((q i).val : ℝ) + 1) / ((M : ℝ) + 1))))) := by
  have hsumP := summable_pressTerm hb.le
  -- Choose truncation J so finite sum matches pressP within ε / 4
  have hlimJ : Filter.Tendsto (fun J : ℕ => (2 * Real.pi) ^ (-(3 : ℝ) / 2) * ∑ j ∈ Finset.range J, pressTerm b j)
      Filter.atTop (nhds (pressP b)) :=
    hsumP.hasSum.tendsto_sum_nat.const_mul _
  obtain ⟨J, hJ_val0⟩ := (hlimJ.eventually (Ioi_mem_nhds (show max (pressP b - ε / 4) 0 < pressP b by
    exact max_lt (by linarith) (pressP_pos hb.le)))).exists
  have hJ_val : pressP b - ε / 4 < (2 * Real.pi) ^ (-(3 : ℝ) / 2) * ∑ j ∈ Finset.range J, pressTerm b j :=
    lt_of_le_of_lt (le_max_left _ _) hJ_val0
  have hJ1 : 1 ≤ J := by
    by_contra h0; push Not at h0
    have : J = 0 := by omega
    subst this
    simp only [Finset.range_zero, Finset.sum_empty, mul_zero] at hJ_val0
    exact (not_lt_of_ge (le_max_right (pressP b - ε / 4) 0)) hJ_val0
  set Jpos : ℝ := (J : ℝ)
  -- Choose K0 large so (1 - 2 * √(2π J) / K0)^3 ≥ 1 - ε / (4 (pressP b + 1)) and K0 ≥ 20 √(2π J)
  set η : ℝ := min (1 / 2) (ε / (4 * (pressP b + 1)))
  have hη_pos : 0 < η := lt_min (by norm_num) (div_pos hε (by linarith [pressP_nonneg b]))
  have hη_le : η ≤ ε / (4 * (pressP b + 1)) := min_le_right _ _
  -- Note: for any j < J, (1 - 2 √(2π(j+1)) / K)^3 ≥ 1 - 6 √(2π J) / K (by Bernoulli!)
  set cK : ℝ := 12 * Real.sqrt (2 * Real.pi * Jpos)
  obtain ⟨K0, hK0⟩ := exists_nat_gt (max 20 (cK / η))
  have h1_le_K0 : 1 ≤ K0 := by
    have : (20 : ℝ) < K0 := lt_of_le_of_lt (le_max_left _ _) hK0
    exact_mod_cast (by linarith only [this] : (1 : ℝ) ≤ K0)
  refine ⟨K0, h1_le_K0, fun K hK => ?_⟩
  have hK_gt : max 20 (cK / η) < (K : ℝ) := lt_of_lt_of_le hK0 (Nat.cast_le.mpr hK)
  have hK20 : (20 : ℝ) < K := lt_of_le_of_lt (le_max_left _ _) hK_gt
  have hK_pos : (0 : ℝ) < K := by linarith only [hK20]
  let a_min : ℝ := Real.pi ^ 2 / (2 * (K : ℝ) ^ 2)
  have ha_min_pos : 0 < a_min := by positivity
  have hsum_amin : Summable (fun k : ℕ => Real.exp (-a_min * ((k : ℝ) + 1) ^ 2)) := by
    have hc : Summable (fun k : ℕ => Real.exp (-a_min * (k : ℝ))) := by
      refine (summable_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha_min_pos))).congr fun k => ?_
      rw [← Real.exp_nat_mul]; congr 1; ring
    refine hc.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) fun k => Real.exp_le_exp.mpr ?_
    have hk : (k : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
    nlinarith
  obtain ⟨r0, hr0⟩ := (hsum_amin.hasSum.tendsto_sum_nat.eventually
    (Ioi_mem_nhds (show (∑' k : ℕ, Real.exp (-a_min * ((k : ℝ) + 1) ^ 2)) - 1 / 2 <
      ∑' k : ℕ, Real.exp (-a_min * ((k : ℝ) + 1) ^ 2) by linarith))).exists
  have hr0_1 : 1 ≤ r0 := by
    by_contra h0; push Not at h0
    have : r0 = 0 := by omega
    subst this; simp at hr0
    have h0_le := hsum_amin.le_tsum 0 (fun _ _ => (Real.exp_pos _).le)
    have h0_lb : 1 / 2 < Real.exp (-a_min) := by
      have ha_lt : a_min < 1 / 2 := by
        dsimp [a_min]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        have hK20 : (20 : ℝ) < K := lt_of_le_of_lt (le_max_left _ _) hK_gt
        have hpi : Real.pi ^ 2 < 16 := by nlinarith [Real.pi_lt_four, Real.pi_pos]
        nlinarith only [hK20, hpi]
      have h1 := Real.add_one_le_exp (-a_min)
      linarith only [ha_lt, h1]
    have h0_le' : Real.exp (-a_min) ≤ ∑' k : ℕ, Real.exp (-a_min * ((k : ℝ) + 1) ^ 2) := by
      simpa only [Nat.cast_zero, zero_add, one_pow, mul_one] using h0_le
    have hr0' : ∑' k : ℕ, Real.exp (-a_min * ((k : ℝ) + 1) ^ 2) < 1 / 2 := by
      simpa only [neg_mul, one_div] using hr0
    exact lt_irrefl (1 / 2 : ℝ) (lt_of_lt_of_le h0_lb (h0_le'.trans hr0'.le))
  refine ⟨r0, hr0_1, 16, by norm_num, fun β hβ M hM => ?_⟩
  have hsqrtβ_ge : 4 ≤ Real.sqrt β := by
    have := Real.sq_sqrt (by linarith only [hβ] : 0 ≤ β); nlinarith only [this, hβ, Real.sqrt_nonneg β]
  have hM1_ge : ((K : ℝ) - 1) * Real.sqrt β ≤ (M : ℝ) + 1 := by nlinarith only [hM, hsqrtβ_ge]
  have hsum_j : ∑ j ∈ Finset.range J,
      (K : ℝ) ^ 3 * (2 * Real.pi) ^ (-(3 : ℝ) / 2) * pressTerm b j * (1 - η) ≤
      ∑ j ∈ Finset.range J, Real.exp (-b * ((j : ℝ) + 1)) / ((j : ℝ) + 1) *
        (∑ k ∈ Finset.range r0,
          Real.exp (-(((j : ℝ) + 1) * Real.pi ^ 2 / (2 * ((K : ℝ) - 1) ^ 2)) * ((k : ℝ) + 1) ^ 2)) ^ 3 :=
    Finset.sum_le_sum fun j hj =>
      dirichlet_term_lb hK_pos hK20 hη_pos (min_le_left _ _) rfl
        (lt_of_le_of_lt (le_max_right _ _) hK_gt)
        (by have : j + 1 ≤ J := Finset.mem_range.mp hj; dsimp [Jpos]; exact_mod_cast this)
        hsum_amin hr0
  have herr : (K : ℝ) ^ 3 * ((2 * Real.pi) ^ (-(3 : ℝ) / 2) * ∑ j ∈ Finset.range J, pressTerm b j) * η ≤
      (K : ℝ) ^ 3 * (ε / 4) := by
    have hleP : (2 * Real.pi) ^ (-(3 : ℝ) / 2) * ∑ j ∈ Finset.range J, pressTerm b j ≤ pressP b := by
      unfold pressP
      exact mul_le_mul_of_nonneg_left (hsumP.sum_le_tsum (Finset.range J) fun _ _ => pressTerm_nonneg b _) (by positivity)
    have hP1 : 0 < pressP b + 1 := by linarith only [pressP_nonneg b]
    calc (K : ℝ) ^ 3 * ((2 * Real.pi) ^ (-(3 : ℝ) / 2) * ∑ j ∈ Finset.range J, pressTerm b j) * η
        ≤ (K : ℝ) ^ 3 * (pressP b + 1) * (ε / (4 * (pressP b + 1))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (by linarith only [hleP]) (by positivity)) hη_le hη_pos.le (by positivity)
      _ = (K : ℝ) ^ 3 * (ε / 4) := by field_simp [hP1.ne']
  have heq : ∑ j ∈ Finset.range J, (K : ℝ) ^ 3 * (2 * Real.pi) ^ (-(3 : ℝ) / 2) * pressTerm b j * (1 - η) =
      (K : ℝ) ^ 3 * ((2 * Real.pi) ^ (-(3 : ℝ) / 2) * ∑ j ∈ Finset.range J, pressTerm b j) -
      (K : ℝ) ^ 3 * ((2 * Real.pi) ^ (-(3 : ℝ) / 2) * ∑ j ∈ Finset.range J, pressTerm b j) * η := by
    rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
  have h1 : (K : ℝ) ^ 3 * (pressP b - ε) ≤
      ∑ j ∈ Finset.range J, Real.exp (-b * ((j : ℝ) + 1)) / ((j : ℝ) + 1) *
        (∑ k ∈ Finset.range r0,
          Real.exp (-(((j : ℝ) + 1) * Real.pi ^ 2 / (2 * ((K : ℝ) - 1) ^ 2)) * ((k : ℝ) + 1) ^ 2)) ^ 3 := by
    have hlt := mul_lt_mul_of_pos_left hJ_val (pow_pos hK_pos 3)
    have hK3ε : 0 ≤ (K : ℝ) ^ 3 * (ε / 4) := by positivity
    linarith only [hlt, hsum_j, herr, heq, hK3ε]
  have h2 : ∑ j ∈ Finset.range J, Real.exp (-b * ((j : ℝ) + 1)) / ((j : ℝ) + 1) *
        (∑ k ∈ Finset.range r0,
          Real.exp (-(((j : ℝ) + 1) * Real.pi ^ 2 / (2 * ((K : ℝ) - 1) ^ 2)) * ((k : ℝ) + 1) ^ 2)) ^ 3 =
      ∑ q : Fin 3 → Fin r0, ∑ j ∈ Finset.range J,
        Real.exp (-b * ((j : ℝ) + 1)) / ((j : ℝ) + 1) *
          ∏ i : Fin 3, Real.exp (-(((j : ℝ) + 1) * Real.pi ^ 2 / (2 * ((K : ℝ) - 1) ^ 2)) * (((q i).val : ℝ) + 1) ^ 2) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum]; congr 1
    let g : Fin r0 → ℝ := fun k =>
      Real.exp (-(((j : ℝ) + 1) * Real.pi ^ 2 / (2 * ((K : ℝ) - 1) ^ 2)) * ((k.val : ℝ) + 1) ^ 2)
    have hfg : ∑ k ∈ Finset.range r0,
        Real.exp (-(((j : ℝ) + 1) * Real.pi ^ 2 / (2 * ((K : ℝ) - 1) ^ 2)) * ((k : ℝ) + 1) ^ 2) =
        ∑ k : Fin r0, g k := (Fin.sum_univ_eq_sum_range (fun k =>
          Real.exp (-(((j : ℝ) + 1) * Real.pi ^ 2 / (2 * ((K : ℝ) - 1) ^ 2)) * ((k : ℝ) + 1) ^ 2)) r0).symm
    rw [hfg]
    have hprod := Fintype.prod_sum (fun (_ : Fin 3) (k : Fin r0) => g k)
    exact (by simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hprod)
  exact h1.trans (h2.le.trans (Finset.sum_le_sum fun q _ => dirichlet_log_term_ge hb hβ hK20 hM1_ge q))

private lemma neumann_lo_term_bd {b β a0 : ℝ} {M : ℕ} (hb : 0 ≤ b) (ha0 : 0 < a0)
    (q : Fin 3 → Fin M) (hi0 : ∃ i₀ : Fin 3, 0 < (q i₀).val)
    (hlam_lb : a0 * ∑ i : Fin 3, ((q i).val : ℝ) ^ 2 ≤
      β * ∑ i : Fin 3, (1 - Real.cos (Real.pi * (q i).val / (M : ℝ)))) :
    -Real.log (1 - Real.exp (-b - β * ∑ i : Fin 3,
      (1 - Real.cos (Real.pi * (q i).val / (M : ℝ))))) ≤
    ∑' j : ℕ, Real.exp (-b * ((j : ℝ) + 1)) / ((j : ℝ) + 1) *
      ∏ i : Fin 3, Real.exp (-(((j : ℝ) + 1) * a0) * ((q i).val : ℝ) ^ 2) := by
  obtain ⟨i₀, hi₀⟩ := hi0
  have hsum_pos : 0 < ∑ i : Fin 3, ((q i).val : ℝ) ^ 2 :=
    lt_of_lt_of_le (sq_pos_of_pos (Nat.cast_pos.mpr hi₀))
      (Finset.single_le_sum (f := fun i : Fin 3 => ((q i).val : ℝ) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i₀))
  have hxy : Real.exp (-b - β * ∑ i : Fin 3, (1 - Real.cos (Real.pi * (q i).val / (M : ℝ)))) ≤
      Real.exp (-b - a0 * ∑ i : Fin 3, ((q i).val : ℝ) ^ 2) :=
    Real.exp_le_exp.mpr (by linarith only [hlam_lb])
  have hy_lt : Real.exp (-b - a0 * ∑ i : Fin 3, ((q i).val : ℝ) ^ 2) < 1 :=
    Real.exp_lt_one_iff.mpr (by linarith only [hb, mul_pos ha0 hsum_pos])
  rw [neg_log_one_sub_eq_tsum (Real.exp_pos _).le (lt_of_le_of_lt hxy hy_lt)]
  have hsy := summable_geom_div_nat (Real.exp_pos _).le hy_lt
  refine le_trans ((summable_geom_div_nat (Real.exp_pos _).le (lt_of_le_of_lt hxy hy_lt)).tsum_le_tsum
    (fun j => div_le_div_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le hxy _) (by positivity)) hsy) ?_
  refine le_of_eq (tsum_congr fun j => ?_)
  rw [← Real.exp_sum, ← Finset.mul_sum, ← Real.exp_nat_mul, Nat.cast_succ, div_mul_eq_mul_div, ← Real.exp_add]
  congr 2; ring

private lemma tsum_inv_add_one_rpow_32_le :
    ∑' j : ℕ, (1 : ℝ) / ((j : ℝ) + 1) ^ ((3 : ℝ) / 2) ≤ 3 := by
  refine (summable_inv_nat_add_one_rpow (by norm_num : (1 : ℝ) < 3 / 2)).tsum_le_of_sum_range_le fun n => ?_
  cases n with
  | zero => norm_num
  | succ m =>
    rw [Finset.sum_range_succ']
    have hstep : ∀ k : ℕ, (1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1) ^ ((3 : ℝ) / 2) ≤
        2 * (1 / Real.sqrt ((k : ℝ) + 1) - 1 / Real.sqrt ((k : ℝ) + 2)) := by
      intro k
      set a : ℝ := (k : ℝ) + 1
      set d : ℝ := (k : ℝ) + 2
      have ha : 0 < a := by positivity
      have hd : 0 < d := by positivity
      have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
      have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd
      have hcast : (((k + 1 : ℕ) : ℝ) + 1) = d := by dsimp [d]; push_cast; ring
      rw [hcast, show d ^ ((3 : ℝ) / 2) = d * Real.sqrt d by
        rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hd, Real.rpow_one, Real.sqrt_eq_rpow]]
      have hdiff : 1 / Real.sqrt a - 1 / Real.sqrt d =
          1 / (Real.sqrt a * Real.sqrt d * (Real.sqrt d + Real.sqrt a)) := by
        have hmul : (Real.sqrt d - Real.sqrt a) * (Real.sqrt d + Real.sqrt a) = 1 := by
          nlinarith only [Real.sq_sqrt ha.le, Real.sq_sqrt hd.le]
        field_simp [hsa.ne', hsd.ne', (show 0 < Real.sqrt d + Real.sqrt a by positivity).ne']
        linarith only [hmul]
      rw [hdiff, show 2 * (1 / (Real.sqrt a * Real.sqrt d * (Real.sqrt d + Real.sqrt a))) =
          2 / (Real.sqrt a * Real.sqrt d * (Real.sqrt d + Real.sqrt a)) by ring]
      have hden : Real.sqrt a * Real.sqrt d * (Real.sqrt d + Real.sqrt a) ≤ 2 * (d * Real.sqrt d) := by
        have hle1 : Real.sqrt a ≤ Real.sqrt d := Real.sqrt_le_sqrt (by dsimp [a, d]; linarith)
        have hle3 : Real.sqrt a * (Real.sqrt d + Real.sqrt a) ≤ 2 * d := by
          nlinarith only [Real.sq_sqrt ha.le, Real.sq_sqrt hd.le, hle1, hsa, hsd]
        nlinarith only [hle3, hsd]
      rw [show 1 / (d * Real.sqrt d) = 2 / (2 * (d * Real.sqrt d)) by ring]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
    have htele : ∑ k ∈ Finset.range m, 2 * (1 / Real.sqrt ((k : ℝ) + 1) - 1 / Real.sqrt ((k : ℝ) + 2)) =
        2 * (1 - 1 / Real.sqrt ((m : ℝ) + 1)) := by
      rw [← Finset.mul_sum]; congr 1
      induction m with
      | zero => simp
      | succ r ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
    have hsum_le : ∑ k ∈ Finset.range m, (1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1) ^ ((3 : ℝ) / 2) ≤ 2 := by
      calc ∑ k ∈ Finset.range m, _
          ≤ ∑ k ∈ Finset.range m, 2 * (1 / Real.sqrt ((k : ℝ) + 1) - 1 / Real.sqrt ((k : ℝ) + 2)) :=
              Finset.sum_le_sum fun k _ => hstep k
        _ = 2 * (1 - 1 / Real.sqrt ((m : ℝ) + 1)) := htele
        _ ≤ 2 := by
              have hnn : (0 : ℝ) ≤ 1 / Real.sqrt ((m : ℝ) + 1) := by positivity
              linarith only [hnn]
    have h0 : (1 : ℝ) / (((0 : ℕ) : ℝ) + 1) ^ ((3 : ℝ) / 2) = 1 := by norm_num
    linarith only [hsum_le, h0]

private lemma neumann_tail_sum_ub {b ε η K : ℝ} {M : ℕ} (hb : 0 ≤ b) (hε : 0 < ε)
    (hη_pos : 0 < η) (hη_le4 : η ≤ 1 / 12) (hη_leε : η ≤ ε / (16 * (pressP b + 1)))
    (hK20 : 20 < K) (hKη : 1 / η < K) (hKerr : 120 * (1 + 1 / (1 - η)) / ε < K)
    (hM_pos : 0 < M) (Q : Finset (Fin 3 → Fin M))
    (hQ_sub : Q ⊆ (Finset.univ : Finset (Fin 3 → Fin M)).filter (fun q => ∃ i, 0 < (q i).val)) :
    let a0 := (1 - η) * Real.pi ^ 2 / (2 * (K + 1) ^ 2)
    ∑ q ∈ Q, ∑' j : ℕ, Real.exp (-b * ((j : ℝ) + 1)) / ((j : ℝ) + 1) *
      ∏ i : Fin 3, Real.exp (-(((j : ℝ) + 1) * a0) * ((q i).val : ℝ) ^ 2) ≤
    K ^ 3 * (pressP b + 3 * ε / 4) := by
  intro a0
  have h1mη_pos : 0 < 1 - η := by linarith only [hη_le4]
  have hK_pos : 0 < K := by linarith only [hK20]
  have ha0_pos : 0 < a0 := by positivity
  let S : ℕ → ℝ := fun j => ∑' k : ℕ, Real.exp (-(((j : ℝ) + 1) * a0) * ((k : ℝ) + 1) ^ 2)
  have hS_sum : ∀ j : ℕ, Summable (fun k : ℕ => Real.exp (-(((j : ℝ) + 1) * a0) * ((k : ℝ) + 1) ^ 2)) := by
    intro j
    have hja : 0 < ((j : ℝ) + 1) * a0 := by positivity
    have hc : Summable (fun k : ℕ => Real.exp (-(((j : ℝ) + 1) * a0) * (k : ℝ))) :=
      (summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hja))).congr
        fun k => by rw [← Real.exp_nat_mul]; congr 1; ring
    refine hc.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) fun k => Real.exp_le_exp.mpr ?_
    have hk : (k : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith only [Nat.cast_nonneg (α := ℝ) k]
    nlinarith only [hja, hk]
  have hS_nn : ∀ j : ℕ, 0 ≤ S j := fun j => tsum_nonneg fun _ => (Real.exp_pos _).le
  have hS_gauss : ∀ j : ℕ, S j ≤ (K + 1) / Real.sqrt (2 * Real.pi * (1 - η) * ((j : ℝ) + 1)) := by
    intro j
    have hja : 0 < ((j : ℝ) + 1) * a0 := by positivity
    have hgb := (gauss_sum_nat_bounds hja).1
    have hpi_eq : Real.pi / (((j : ℝ) + 1) * a0) =
        2 * (K + 1) ^ 2 / (Real.pi * (1 - η) * ((j : ℝ) + 1)) := by
      dsimp [a0]; field_simp [Real.pi_ne_zero, h1mη_pos.ne', (show 0 < K + 1 by linarith only [hK_pos]).ne']
    have hrhs : Real.sqrt (Real.pi / (((j : ℝ) + 1) * a0)) / 2 =
        (K + 1) / Real.sqrt (2 * Real.pi * (1 - η) * ((j : ℝ) + 1)) := by
      rw [hpi_eq, Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.sqrt_sq (by linarith only [hK_pos])]
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have h2ne : Real.sqrt 2 ≠ 0 := by positivity
      have hdne : Real.sqrt (Real.pi * (1 - η) * ((j : ℝ) + 1)) ≠ 0 := by positivity
      rw [show 2 * Real.pi * (1 - η) * ((j : ℝ) + 1) = 2 * (Real.pi * (1 - η) * ((j : ℝ) + 1)) by ring,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      field_simp [h2ne, hdne]; linarith only [hsq2]
    exact hgb.trans_eq hrhs
  have hsumm_term : ∀ q ∈ Q, Summable (fun j : ℕ =>
      Real.exp (-b * ((j : ℝ) + 1)) / ((j : ℝ) + 1) *
        ∏ i : Fin 3, Real.exp (-(((j : ℝ) + 1) * a0) * ((q i).val : ℝ) ^ 2)) := by
    intro q hq
    obtain ⟨i₀, hi₀⟩ := (Finset.mem_filter.mp (hQ_sub hq)).2
    have hsum_pos : 0 < ∑ i : Fin 3, ((q i).val : ℝ) ^ 2 :=
      lt_of_lt_of_le (sq_pos_of_pos (Nat.cast_pos.mpr hi₀))
        (Finset.single_le_sum (f := fun i : Fin 3 => ((q i).val : ℝ) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i₀))
    let y : ℝ := Real.exp (-b - a0 * ∑ i : Fin 3, ((q i).val : ℝ) ^ 2)
    have hy_lt : y < 1 := Real.exp_lt_one_iff.mpr (by linarith only [hb, mul_pos ha0_pos hsum_pos])
    refine (summable_geom_div_nat (Real.exp_pos _).le hy_lt).congr fun j => ?_
    rw [← Real.exp_sum, ← Finset.mul_sum]
    change Real.exp (-b - a0 * ∑ i : Fin 3, ((q i).val : ℝ) ^ 2) ^ (j + 1) / ((j : ℝ) + 1) = _
    rw [← Real.exp_nat_mul, Nat.cast_succ,
      show Real.exp (-b * ((j : ℝ) + 1)) / ((j : ℝ) + 1) *
          Real.exp (-(((j : ℝ) + 1) * a0) * ∑ i : Fin 3, ((q i).val : ℝ) ^ 2) =
        (Real.exp (-b * ((j : ℝ) + 1)) *
          Real.exp (-(((j : ℝ) + 1) * a0) * ∑ i : Fin 3, ((q i).val : ℝ) ^ 2)) / ((j : ℝ) + 1) by ring,
      ← Real.exp_add]
    congr 2; dsimp [a0]; ring
  have hswap : ∑ q ∈ Q, ∑' j : ℕ, Real.exp (-b * ((j : ℝ) + 1)) / ((j : ℝ) + 1) *
      ∏ i : Fin 3, Real.exp (-(((j : ℝ) + 1) * a0) * ((q i).val : ℝ) ^ 2) =
      ∑' j : ℕ, Real.exp (-b * ((j : ℝ) + 1)) / ((j : ℝ) + 1) *
        ∑ q ∈ Q, ∏ i : Fin 3, Real.exp (-(((j : ℝ) + 1) * a0) * ((q i).val : ℝ) ^ 2) := by
    rw [← Summable.tsum_finsetSum hsumm_term]
    exact tsum_congr fun j => (Finset.mul_sum _ _ _).symm
  let q0 : Fin 3 → Fin M := fun _ => ⟨0, hM_pos⟩
  have hinner : ∀ j : ℕ, ∑ q ∈ Q, ∏ i : Fin 3, Real.exp (-(((j : ℝ) + 1) * a0) * ((q i).val : ℝ) ^ 2) ≤
      (1 + S j) ^ 3 - 1 := by
    intro j
    have hsub : Q ⊆ Finset.univ.erase q0 := by
      intro q hq
      obtain ⟨i, hi⟩ := (Finset.mem_filter.mp (hQ_sub hq)).2
      exact Finset.mem_erase.mpr ⟨fun h => by rw [h] at hi; exact lt_irrefl 0 hi, Finset.mem_univ q⟩
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun q : Fin 3 → Fin M => ∏ i : Fin 3, Real.exp (-(((j : ℝ) + 1) * a0) * ((q i).val : ℝ) ^ 2))
      hsub fun _ _ _ => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le
    have h0 : ∏ i : Fin 3, Real.exp (-(((j : ℝ) + 1) * a0) * ((q0 i).val : ℝ) ^ 2) = 1 := by simp [q0]
    have hfull : (∑ q ∈ Finset.univ.erase q0, ∏ i : Fin 3, Real.exp (-(((j : ℝ) + 1) * a0) * ((q i).val : ℝ) ^ 2)) + 1 =
        (∑ k : Fin M, Real.exp (-(((j : ℝ) + 1) * a0) * (k.val : ℝ) ^ 2)) ^ 3 := by
      have her := Finset.sum_erase_add Finset.univ
        (fun q : Fin 3 → Fin M => ∏ i : Fin 3, Real.exp (-(((j : ℝ) + 1) * a0) * ((q i).val : ℝ) ^ 2))
        (Finset.mem_univ q0)
      rw [h0] at her; rw [her]
      have hp := Fintype.prod_sum (fun (_ : Fin 3) (k : Fin M) =>
        Real.exp (-(((j : ℝ) + 1) * a0) * (k.val : ℝ) ^ 2))
      simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hp.symm
    have h1d : ∑ k : Fin M, Real.exp (-(((j : ℝ) + 1) * a0) * (k.val : ℝ) ^ 2) ≤ 1 + S j := by
      rw [Fin.sum_univ_eq_sum_range (fun k => Real.exp (-(((j : ℝ) + 1) * a0) * (k : ℝ) ^ 2)) M]
      have hM1 : M = (M - 1) + 1 := by omega
      have hsp : ∑ k ∈ Finset.range M, Real.exp (-(((j : ℝ) + 1) * a0) * (k : ℝ) ^ 2) =
          1 + ∑ k ∈ Finset.range (M - 1), Real.exp (-(((j : ℝ) + 1) * a0) * ((k : ℝ) + 1) ^ 2) := by
        conv_lhs => rw [hM1, Finset.sum_range_succ']
        simp [Nat.cast_add, Nat.cast_one, add_comm]
      rw [hsp]
      have hts := (hS_sum j).sum_le_tsum (Finset.range (M - 1)) fun _ _ => (Real.exp_pos _).le
      linarith only [hts]
    have hpow3 := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) h1d 3
    linarith only [h1, hfull, hpow3]
  have hbd1 : ∀ j : ℕ, Real.exp (-b * ((j : ℝ) + 1)) / ((j : ℝ) + 1) * S j ^ 3 ≤
      (K + 1) ^ 3 / (1 - η) ^ ((3 : ℝ) / 2) * ((2 * Real.pi) ^ (-(3 : ℝ) / 2) * pressTerm b j) := by
    intro j
    have hpow := pow_le_pow_left₀ (hS_nn j) (hS_gauss j) 3
    have hsq : Real.sqrt (2 * Real.pi * (1 - η) * ((j : ℝ) + 1)) ^ 3 =
        (2 * Real.pi) ^ ((3 : ℝ) / 2) * (1 - η) ^ ((3 : ℝ) / 2) * ((j : ℝ) + 1) ^ ((3 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        show ((1 : ℝ) / 2) * (3 : ℕ) = (3 : ℝ) / 2 by norm_num,
        Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity)]
    calc Real.exp (-b * ((j : ℝ) + 1)) / ((j : ℝ) + 1) * S j ^ 3
        ≤ Real.exp (-b * ((j : ℝ) + 1)) / ((j : ℝ) + 1) *
            ((K + 1) / Real.sqrt (2 * Real.pi * (1 - η) * ((j : ℝ) + 1))) ^ 3 :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = (K + 1) ^ 3 / (1 - η) ^ ((3 : ℝ) / 2) * ((2 * Real.pi) ^ (-(3 : ℝ) / 2) * pressTerm b j) := by
            unfold pressTerm; rw [div_pow, hsq, show -(3 : ℝ) / 2 = -((3 : ℝ) / 2) by ring,
              Real.rpow_neg (by positivity), show ((5 : ℝ) / 2) = 1 + (3 : ℝ) / 2 by norm_num,
              Real.rpow_add (by positivity), Real.rpow_one]; field_simp
  have hs3 : Summable (fun j : ℕ => Real.exp (-b * ((j : ℝ) + 1)) / ((j : ℝ) + 1) * S j ^ 3) :=
    (((summable_pressTerm hb).mul_left _).mul_left _).of_nonneg_of_le (fun _ => by positivity) hbd1
  set C1 := (K + 1) / Real.sqrt (2 * Real.pi * (1 - η))
  have hbd2 : ∀ j : ℕ, Real.exp (-b * ((j : ℝ) + 1)) / ((j : ℝ) + 1) * (3 * S j ^ 2 + 3 * S j) ≤
      (3 * C1 ^ 2 + 3 * C1) * (1 / ((j : ℝ) + 1) ^ ((3 : ℝ) / 2)) := by
    intro j
    have hS_le : S j ≤ C1 / ((j : ℝ) + 1) ^ ((1 : ℝ) / 2) := by
      refine (hS_gauss j).trans (le_of_eq ?_)
      dsimp [C1]; rw [show 2 * Real.pi * (1 - η) * ((j : ℝ) + 1) = (2 * Real.pi * (1 - η)) * ((j : ℝ) + 1) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow ((j : ℝ) + 1)]; ring
    have he_le : Real.exp (-b * ((j : ℝ) + 1)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith only [hb, Nat.cast_nonneg (α := ℝ) j])
    have hS2_le : S j ^ 2 ≤ C1 ^ 2 / ((j : ℝ) + 1) ^ ((1 : ℝ) / 2) := by
      have h1 : S j ^ 2 ≤ C1 ^ 2 / ((j : ℝ) + 1) := by
        have hp2 := pow_le_pow_left₀ (hS_nn j) hS_le 2
        rw [div_pow, show (((j : ℝ) + 1) ^ ((1 : ℝ) / 2)) ^ (2 : ℕ) = (j : ℝ) + 1 by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num] at hp2
        exact hp2
      refine h1.trans (div_le_div_of_nonneg_left (sq_nonneg C1) (by positivity) ?_)
      simpa using Real.rpow_le_rpow_of_exponent_le (by linarith only [Nat.cast_nonneg (α := ℝ) j]) (by norm_num : (1 : ℝ) / 2 ≤ 1)
    have hrp : ((j : ℝ) + 1) * ((j : ℝ) + 1) ^ ((1 : ℝ) / 2) = ((j : ℝ) + 1) ^ ((3 : ℝ) / 2) := by
      rw [← Real.rpow_one_add' (by positivity) (by norm_num : (1 : ℝ) + 1 / 2 ≠ 0)]; norm_num
    calc Real.exp (-b * ((j : ℝ) + 1)) / ((j : ℝ) + 1) * (3 * S j ^ 2 + 3 * S j)
        ≤ 1 / ((j : ℝ) + 1) * (3 * (C1 ^ 2 / ((j : ℝ) + 1) ^ ((1 : ℝ) / 2)) + 3 * (C1 / ((j : ℝ) + 1) ^ ((1 : ℝ) / 2))) :=
            mul_le_mul (div_le_div_of_nonneg_right he_le (by positivity))
              (add_le_add (mul_le_mul_of_nonneg_left hS2_le (by norm_num))
                (mul_le_mul_of_nonneg_left hS_le (by norm_num)))
              (by positivity) (by positivity)
      _ = (3 * C1 ^ 2 + 3 * C1) * (1 / ((j : ℝ) + 1) ^ ((3 : ℝ) / 2)) := by
            rw [← hrp]; field_simp [(show (0 : ℝ) < (j : ℝ) + 1 by positivity).ne', (show (0 : ℝ) < ((j : ℝ) + 1) ^ ((1 : ℝ) / 2) by positivity).ne']
  have hs12 : Summable (fun j : ℕ => Real.exp (-b * ((j : ℝ) + 1)) / ((j : ℝ) + 1) * (3 * S j ^ 2 + 3 * S j)) :=
    ((summable_inv_nat_add_one_rpow (by norm_num : (1 : ℝ) < 3 / 2)).mul_left _).of_nonneg_of_le (fun _ => by positivity) hbd2
  have hterm1 : ∑' j : ℕ, Real.exp (-b * ((j : ℝ) + 1)) / ((j : ℝ) + 1) * S j ^ 3 ≤ K ^ 3 * (pressP b + ε / 2) := by
    have htsum_le := hs3.tsum_le_tsum hbd1 (((summable_pressTerm hb).mul_left _).mul_left _)
    rw [tsum_mul_left, tsum_mul_left] at htsum_le
    have h1K : 1 / K < η := by rw [div_lt_iff₀ hK_pos]; linarith only [(div_lt_iff₀ hη_pos).mp hKη]
    have hc1 : (1 + 1 / K) ^ 3 ≤ 1 + 4 * η := by
      have h1 := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + 1 / K) (by linarith only [h1K] : 1 + 1 / K ≤ 1 + η) 3
      nlinarith only [h1, hη_pos, hη_le4, sq_nonneg η]
    have hc2 : 1 / (1 - η) ^ ((3 : ℝ) / 2) ≤ 1 + 3 * η := by
      rw [div_le_iff₀ (by positivity)]
      have hsq : 1 ≤ ((1 + 3 * η) * (1 - η) ^ ((3 : ℝ) / 2)) ^ 2 := by
        rw [mul_pow, show ((1 - η) ^ ((3 : ℝ) / 2)) ^ (2 : ℕ) = (1 - η) ^ 3 by
          rw [← Real.rpow_natCast, ← Real.rpow_mul h1mη_pos.le]; norm_num]
        have hfac : (1 + 3 * η) ^ 2 * (1 - η) ^ 3 - 1 =
            η * (3 - 6 * η - 10 * η ^ 2 + 21 * η ^ 3 - 9 * η ^ 4) := by ring
        have hpos_poly : 0 ≤ 3 - 6 * η - 10 * η ^ 2 + 21 * η ^ 3 - 9 * η ^ 4 := by
          have h1 : 0 ≤ 3 - 6 * η - 10 * η ^ 2 := by nlinarith only [hη_pos, hη_le4]
          have h2 : 0 ≤ 21 * η ^ 3 - 9 * η ^ 4 := by
            rw [show 21 * η ^ 3 - 9 * η ^ 4 = η ^ 3 * (21 - 9 * η) by ring]
            exact mul_nonneg (pow_nonneg hη_pos.le 3) (by linarith only [hη_le4])
          linarith only [h1, h2]
        linarith only [hfac, mul_nonneg hη_pos.le hpos_poly]
      nlinarith only [hsq, mul_nonneg (show 0 ≤ 1 + 3 * η by linarith only [hη_pos]) (Real.rpow_nonneg h1mη_pos.le ((3 : ℝ) / 2))]
    have hprod : (1 + 1 / K) ^ 3 / (1 - η) ^ ((3 : ℝ) / 2) ≤ 1 + 8 * η := by
      calc (1 + 1 / K) ^ 3 / (1 - η) ^ ((3 : ℝ) / 2)
          = (1 + 1 / K) ^ 3 * (1 / (1 - η) ^ ((3 : ℝ) / 2)) := by ring
        _ ≤ (1 + 4 * η) * (1 + 3 * η) := mul_le_mul hc1 hc2 (by positivity) (by positivity)
        _ ≤ 1 + 8 * η := by nlinarith only [hη_pos, hη_le4, sq_nonneg η]
    have h8η : 8 * η ≤ ε / (2 * (pressP b + 1)) := by
      have h := mul_le_mul_of_nonneg_left hη_leε (by norm_num : (0 : ℝ) ≤ 8)
      refine h.trans_eq ?_
      field_simp [(show 0 < pressP b + 1 by linarith only [pressP_nonneg b]).ne']; ring
    have hcoeff : (K + 1) ^ 3 / (1 - η) ^ ((3 : ℝ) / 2) ≤ K ^ 3 * (1 + ε / (2 * (pressP b + 1))) := by
      calc (K + 1) ^ 3 / (1 - η) ^ ((3 : ℝ) / 2)
          = K ^ 3 * ((1 + 1 / K) ^ 3 / (1 - η) ^ ((3 : ℝ) / 2)) := by field_simp [hK_pos.ne']
        _ ≤ K ^ 3 * (1 + ε / (2 * (pressP b + 1))) :=
            mul_le_mul_of_nonneg_left (hprod.trans (by linarith only [h8η])) (by positivity)
    have hP := pressP_nonneg b
    have hfrac : pressP b / (pressP b + 1) ≤ 1 := (div_le_one (by linarith only [hP])).mpr (by linarith only [hP])
    have hsub : (1 + ε / (2 * (pressP b + 1))) * pressP b ≤ pressP b + ε / 2 := by
      have heq : (1 + ε / (2 * (pressP b + 1))) * pressP b = pressP b + (ε / 2) * (pressP b / (pressP b + 1)) := by
        field_simp [(show 0 < pressP b + 1 by linarith only [hP]).ne']
      rw [heq]; nlinarith only [hε, hfrac]
    calc ∑' j : ℕ, Real.exp (-b * ((j : ℝ) + 1)) / ((j : ℝ) + 1) * S j ^ 3
        ≤ (K + 1) ^ 3 / (1 - η) ^ ((3 : ℝ) / 2) * pressP b := htsum_le
      _ ≤ K ^ 3 * (1 + ε / (2 * (pressP b + 1))) * pressP b := mul_le_mul_of_nonneg_right hcoeff hP
      _ ≤ K ^ 3 * (pressP b + ε / 2) := by nlinarith only [hsub, pow_nonneg hK_pos.le 3]
  have hterm2 : ∑' j : ℕ, Real.exp (-b * ((j : ℝ) + 1)) / ((j : ℝ) + 1) * (3 * S j ^ 2 + 3 * S j) ≤ K ^ 3 * (ε / 4) := by
    have htsum_le := hs12.tsum_le_tsum hbd2 ((summable_inv_nat_add_one_rpow (by norm_num : (1 : ℝ) < 3 / 2)).mul_left _)
    rw [tsum_mul_left] at htsum_le
    have hC1_le_K : C1 ≤ K := by
      dsimp [C1]
      have hsqrt_ge2 : (2 : ℝ) ≤ Real.sqrt (2 * Real.pi * (1 - η)) := by
        have : (4 : ℝ) ≤ 2 * Real.pi * (1 - η) := by nlinarith only [Real.pi_gt_three, hη_le4]
        nlinarith only [this, Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.pi * (1 - η)), Real.sqrt_nonneg (2 * Real.pi * (1 - η))]
      rw [div_le_iff₀ (by positivity)]; nlinarith only [hsqrt_ge2, hK20]
    have h3C1 : 3 * C1 ^ 2 + 3 * C1 ≤ 6 * K ^ 2 := by nlinarith only [hC1_le_K, (show 0 ≤ C1 by positivity), hK20]
    have h72 : 72 < K * ε := by
      have h := mul_lt_mul_of_pos_right hKerr hε
      rw [div_mul_cancel₀ _ hε.ne'] at h
      have : (0 : ℝ) ≤ 1 / (1 - η) := by positivity
      linarith only [h, this]
    calc ∑' j : ℕ, Real.exp (-b * ((j : ℝ) + 1)) / ((j : ℝ) + 1) * (3 * S j ^ 2 + 3 * S j)
        ≤ (3 * C1 ^ 2 + 3 * C1) * (∑' j : ℕ, (1 : ℝ) / ((j : ℝ) + 1) ^ ((3 : ℝ) / 2)) := htsum_le
      _ ≤ (6 * K ^ 2) * 3 := mul_le_mul h3C1 tsum_inv_add_one_rpow_32_le (tsum_nonneg fun _ => by positivity) (by positivity)
      _ ≤ K ^ 3 * (ε / 4) := by nlinarith only [h72, sq_nonneg K]
  have hsplit_s : ∀ j : ℕ, (1 + S j) ^ 3 - 1 = S j ^ 3 + (3 * S j ^ 2 + 3 * S j) := fun _ => by ring
  calc ∑ q ∈ Q, ∑' j : ℕ, Real.exp (-b * ((j : ℝ) + 1)) / ((j : ℝ) + 1) *
          ∏ i : Fin 3, Real.exp (-(((j : ℝ) + 1) * a0) * ((q i).val : ℝ) ^ 2)
      = ∑' j : ℕ, Real.exp (-b * ((j : ℝ) + 1)) / ((j : ℝ) + 1) *
          ∑ q ∈ Q, ∏ i : Fin 3, Real.exp (-(((j : ℝ) + 1) * a0) * ((q i).val : ℝ) ^ 2) := hswap
    _ ≤ ∑' j : ℕ, Real.exp (-b * ((j : ℝ) + 1)) / ((j : ℝ) + 1) * ((1 + S j) ^ 3 - 1) :=
        ((summable_sum hsumm_term).congr fun j => (Finset.mul_sum _ _ _).symm).tsum_le_tsum
          (fun j => mul_le_mul_of_nonneg_left (hinner j) (by positivity))
          ((hs3.add hs12).congr fun j => by rw [hsplit_s j]; ring)
    _ = (∑' j : ℕ, Real.exp (-b * ((j : ℝ) + 1)) / ((j : ℝ) + 1) * S j ^ 3) +
        (∑' j : ℕ, Real.exp (-b * ((j : ℝ) + 1)) / ((j : ℝ) + 1) * (3 * S j ^ 2 + 3 * S j)) := by
          rw [← hs3.tsum_add hs12]; exact tsum_congr fun j => by rw [hsplit_s j]; ring
    _ ≤ K ^ 3 * (pressP b + ε / 2) + K ^ 3 * (ε / 4) := add_le_add hterm1 hterm2
    _ = K ^ 3 * (pressP b + 3 * ε / 4) := by ring

/-- Single-mode Neumann eigenvalue sum upper bound (valid for all `b ≥ 0`, including `b = 0`!). -/
lemma neumann_log_sum_ub {b ε : ℝ} (hb : 0 ≤ b) (hε : 0 < ε) :
    ∃ K0 : ℕ, 1 ≤ K0 ∧ ∀ K : ℕ, K0 ≤ K →
      ∃ B0 : ℝ, 1 ≤ B0 ∧ ∀ β : ℝ, B0 ≤ β → ∀ M : ℕ,
        (K : ℝ) * Real.sqrt β - 2 ≤ (M : ℝ) → (M : ℝ) ≤ (K : ℝ) * Real.sqrt β + 2 →
          ∑ q ∈ (Finset.univ : Finset (Fin 3 → Fin M)).filter (fun q => ∃ i, 0 < (q i).val),
            -Real.log (1 - Real.exp (-b - β * ∑ i : Fin 3,
              (1 - Real.cos (Real.pi * (q i).val / (M : ℝ))))) ≤
            (K : ℝ) ^ 3 * (pressP b + ε) := by
  set η : ℝ := min (1 / 12) (ε / (16 * (pressP b + 1)))
  have hη_pos : 0 < η := lt_min (by norm_num) (div_pos hε (by linarith [pressP_nonneg b]))
  have hη_le4 : η ≤ 1 / 12 := min_le_left _ _
  have hη_leε : η ≤ ε / (16 * (pressP b + 1)) := min_le_right _ _
  obtain ⟨θ₀, hθ₀_pos, hθ₀_pi, hθ₀_bd⟩ := one_sub_cos_ge_sharp hη_pos (by linarith)
  set c₀ : ℝ := 1 - Real.cos θ₀
  have hc₀_pos : 0 < c₀ := by
    dsimp [c₀]
    have hlt : Real.cos θ₀ < Real.cos 0 :=
      Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hθ₀_pos.le, hθ₀_pi⟩ hθ₀_pos
    rw [Real.cos_zero] at hlt; linarith
  -- Choose K0 large so (1 + 1/K)^3 * (1 - η)^(-3/2) ≤ 1 + ε / (2 * (pressP b + 1)) and O(1/K) error ≤ ε/4
  set cErr : ℝ := 120 * (1 + 1 / (1 - η))
  obtain ⟨K0, hK0⟩ := exists_nat_gt (max 20 (max (1 / η) (cErr / ε)))
  have hK0_1 : 1 ≤ K0 := by
    have : (20 : ℝ) < K0 := lt_of_le_of_lt (le_max_left _ _) hK0
    exact_mod_cast (by linarith : (1 : ℝ) ≤ K0)
  refine ⟨K0, hK0_1, fun K hK => ?_⟩
  have hK_gt : max 20 (max (1 / η) (cErr / ε)) < (K : ℝ) := lt_of_lt_of_le hK0 (Nat.cast_le.mpr hK)
  have hK20 : (20 : ℝ) < K := lt_of_le_of_lt (le_max_left _ _) hK_gt
  have hK_pos : (0 : ℝ) < K := by linarith
  have hKη : 1 / η < (K : ℝ) := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hK_gt
  have hKerr : cErr / ε < (K : ℝ) := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hK_gt
  -- Choose B0 large so √β ≥ 4, 2 * (K+1)^3 * β^(3/2) * exp(-c₀ β) ≤ K^3 * (ε / 4), c₀ β ≥ 1
  obtain ⟨B1, hB1⟩ := exists_nat_gt (max 16 (max (1 / c₀) (2 * ((K : ℝ) + 1) ^ 3 * (24 / (ε * c₀ ^ 3)))))
  set B0 : ℝ := max (B1 : ℝ) 16
  refine ⟨B0, le_trans (by norm_num) (le_max_right _ _), fun β hβ M hM_lo hM_hi => ?_⟩
  have hβ16 : 16 ≤ β := le_trans (le_max_right _ _) hβ
  have hβ_pos : 0 < β := by linarith
  have hsqrtβ_ge : 4 ≤ Real.sqrt β := by
    have := Real.sq_sqrt hβ_pos.le; nlinarith [Real.sqrt_nonneg β]
  have hM_le : (M : ℝ) ≤ ((K : ℝ) + 1) * Real.sqrt β := by nlinarith
  have hM_pos : (0 : ℝ) < M := by nlinarith
  set Qall := (Finset.univ : Finset (Fin 3 → Fin M)).filter (fun q => ∃ i, 0 < (q i).val)
  set Qlo := Qall.filter (fun q => ∀ i : Fin 3, Real.pi * (q i).val / (M : ℝ) ≤ θ₀)
  set Qhi := Qall.filter (fun q => ¬ ∀ i : Fin 3, Real.pi * (q i).val / (M : ℝ) ≤ θ₀)
  have hsplit : ∑ q ∈ Qall, -Real.log (1 - Real.exp (-b - β * ∑ i : Fin 3,
      (1 - Real.cos (Real.pi * (q i).val / (M : ℝ))))) =
      (∑ q ∈ Qlo, -Real.log (1 - Real.exp (-b - β * ∑ i : Fin 3,
        (1 - Real.cos (Real.pi * (q i).val / (M : ℝ)))))) +
      (∑ q ∈ Qhi, -Real.log (1 - Real.exp (-b - β * ∑ i : Fin 3,
        (1 - Real.cos (Real.pi * (q i).val / (M : ℝ)))))) :=
    (Finset.sum_filter_add_sum_filter_not Qall _ _).symm
  rw [hsplit]
  -- 1. High-momentum modes Qhi: λ_q ≥ c₀, so -log(1 - e^{-b - β λ_q}) ≤ 2 e^{-c₀ β}
  have hhi_bd : ∑ q ∈ Qhi, -Real.log (1 - Real.exp (-b - β * ∑ i : Fin 3,
      (1 - Real.cos (Real.pi * (q i).val / (M : ℝ))))) ≤ (K : ℝ) ^ 3 * (ε / 4) := by
    have hc₀β_ge1 : 1 ≤ c₀ * β := by
      have h1 : 1 / c₀ < β := lt_of_lt_of_le
        (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hB1)
        (le_trans (le_max_left _ _) hβ)
      linarith [(div_lt_iff₀ hc₀_pos).mp h1]
    have hterm_hi : ∀ q ∈ Qhi, -Real.log (1 - Real.exp (-b - β * ∑ i : Fin 3,
        (1 - Real.cos (Real.pi * (q i).val / (M : ℝ))))) ≤ 2 * Real.exp (-c₀ * β) := by
      intro q hq
      have hnot := (Finset.mem_filter.mp hq).2
      push Not at hnot
      obtain ⟨i₀, hi₀⟩ := hnot
      have hpi_le : Real.pi * (q i₀).val / (M : ℝ) ≤ Real.pi := by
        rw [div_le_iff₀ hM_pos]
        have hqle : ((q i₀).val : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (q i₀).isLt.le
        exact mul_le_mul_of_nonneg_left hqle Real.pi_pos.le
      have hcos_ge : c₀ ≤ 1 - Real.cos (Real.pi * (q i₀).val / (M : ℝ)) := by
        have hlt := Real.strictAntiOn_cos.antitoneOn ⟨hθ₀_pos.le, hθ₀_pi⟩ ⟨by linarith [hθ₀_pos], hpi_le⟩ hi₀.le
        dsimp [c₀]; linarith
      have hlam_ge : c₀ ≤ ∑ i : Fin 3, (1 - Real.cos (Real.pi * (q i).val / (M : ℝ))) :=
        le_trans hcos_ge (Finset.single_le_sum (f := fun i : Fin 3 => 1 - Real.cos (Real.pi * (q i).val / (M : ℝ)))
          (fun i _ => sub_nonneg.mpr (Real.cos_le_one _)) (Finset.mem_univ i₀))
      set x := Real.exp (-b - β * ∑ i : Fin 3, (1 - Real.cos (Real.pi * (q i).val / (M : ℝ))))
      have hx_le : x ≤ Real.exp (-c₀ * β) :=
        Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left hlam_ge hβ_pos.le])
      have hx_lt_half : x ≤ 1 / 2 := by
        have : Real.exp (-c₀ * β) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
        have he1 : Real.exp (-1) ≤ 1 / 2 := by
          rw [Real.exp_neg, inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.exp_one_gt_d9])
        linarith
      have hlog_le : -Real.log (1 - x) ≤ 2 * x := by
        have h1x : 0 < 1 - x := by linarith
        have := Real.log_le_sub_one_of_pos (inv_pos.mpr h1x)
        rw [Real.log_inv] at this
        have hinv : (1 - x)⁻¹ - 1 ≤ 2 * x := by
          rw [show (1 - x)⁻¹ - 1 = x / (1 - x) by field_simp [h1x.ne']; ring, div_le_iff₀ h1x]
          have hx_nn : 0 ≤ x := (Real.exp_pos _).le
          nlinarith
        linarith
      linarith
    have hcard_hi : (Qhi.card : ℝ) ≤ (M : ℝ) ^ 3 := by
      have : Qhi.card ≤ Fintype.card (Fin 3 → Fin M) := Finset.card_le_univ _
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at this
      exact_mod_cast this
    have hexp_decay : Real.exp (-c₀ * β) ≤ 6 / (c₀ * β) ^ 3 := by
      have h1 := Real.pow_div_factorial_le_exp (c₀ * β) (by linarith) 3
      norm_num [Nat.factorial] at h1
      rw [show -c₀ * β = -(c₀ * β) by ring, Real.exp_neg, inv_eq_one_div,
        div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
      linarith
    have hβ_big : 2 * ((K : ℝ) + 1) ^ 3 * (24 / (ε * c₀ ^ 3)) < β :=
      lt_of_lt_of_le
        (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hB1)
        (le_trans (le_max_left _ _) hβ)
    calc ∑ q ∈ Qhi, _
        ≤ (Qhi.card : ℝ) * (2 * Real.exp (-c₀ * β)) := by
            calc _ ≤ ∑ _q ∈ Qhi, (2 * Real.exp (-c₀ * β)) := Finset.sum_le_sum hterm_hi
              _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (((K : ℝ) + 1) * Real.sqrt β) ^ 3 * (2 * (6 / (c₀ * β) ^ 3)) :=
            mul_le_mul (le_trans hcard_hi (pow_le_pow_left₀ hM_pos.le hM_le 3))
              (mul_le_mul_of_nonneg_left hexp_decay (by norm_num)) (by positivity) (by positivity)
      _ = 12 * ((K : ℝ) + 1) ^ 3 / (c₀ ^ 3 * β * Real.sqrt β) := by
            have hsq : Real.sqrt β ^ 3 = β * Real.sqrt β := by
              rw [show Real.sqrt β ^ 3 = Real.sqrt β ^ 2 * Real.sqrt β by ring, Real.sq_sqrt hβ_pos.le]
            rw [mul_pow, hsq]; field_simp [hc₀_pos.ne', hβ_pos.ne', (Real.sqrt_pos.mpr hβ_pos).ne']
            rw [Real.sq_sqrt hβ_pos.le]; ring
      _ ≤ 12 * ((K : ℝ) + 1) ^ 3 / (c₀ ^ 3 * β) := by
            refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
            nlinarith [mul_pos (pow_pos hc₀_pos 3) hβ_pos]
      _ ≤ ε / 4 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            have hmul : 2 * ((K : ℝ) + 1) ^ 3 * 24 < β * (ε * c₀ ^ 3) := by
              have h := mul_lt_mul_of_pos_right hβ_big (mul_pos hε (pow_pos hc₀_pos 3))
              have hsimp : 2 * ((K : ℝ) + 1) ^ 3 * (24 / (ε * c₀ ^ 3)) * (ε * c₀ ^ 3) =
                  2 * ((K : ℝ) + 1) ^ 3 * 24 := by field_simp [hε.ne', hc₀_pos.ne']
              linarith
            linarith
      _ ≤ (K : ℝ) ^ 3 * (ε / 4) := by
            have hK3 : (1 : ℝ) ≤ (K : ℝ) ^ 3 := one_le_pow₀ (by linarith)
            nlinarith
  -- 2. Low-momentum modes Qlo: compare to `∑' j, e^{-b(j+1)}/(j+1) * ((1 + S(j))^3 - 1)`
  set a0 : ℝ := (1 - η) * Real.pi ^ 2 / (2 * ((K : ℝ) + 1) ^ 2)
  have h1mη_pos : 0 < 1 - η := by linarith only [hη_le4]
  have ha0_pos : 0 < a0 := div_pos (mul_pos h1mη_pos (sq_pos_of_pos Real.pi_pos)) (by positivity)
  let S : ℕ → ℝ := fun j => ∑' k : ℕ, Real.exp (-(((j : ℝ) + 1) * a0) * ((k : ℝ) + 1) ^ 2)
  have hS_sum : ∀ j : ℕ, Summable (fun k : ℕ => Real.exp (-(((j : ℝ) + 1) * a0) * ((k : ℝ) + 1) ^ 2)) := by
    intro j
    have haj : 0 < ((j : ℝ) + 1) * a0 := mul_pos (by positivity) ha0_pos
    have hc : Summable (fun k : ℕ => Real.exp (-(((j : ℝ) + 1) * a0) * (k : ℝ))) := by
      refine (summable_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr haj))).congr fun k => ?_
      rw [← Real.exp_nat_mul]; congr 1; ring
    refine hc.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) fun k => Real.exp_le_exp.mpr ?_
    have hk : (k : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by
      have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      nlinarith only [this]
    exact mul_le_mul_of_nonpos_left hk (neg_nonpos.mpr haj.le)
  have hS_nn : ∀ j, 0 ≤ S j := fun j => tsum_nonneg fun _ => (Real.exp_pos _).le
  have hS_gauss : ∀ j, S j ≤ ((K : ℝ) + 1) / Real.sqrt (2 * Real.pi * (1 - η) * ((j : ℝ) + 1)) := by
    intro j
    have haj : 0 < ((j : ℝ) + 1) * a0 := by positivity
    refine le_trans (gauss_sum_nat_bounds haj).1 ?_
    dsimp [a0]
    have h1 : Real.pi / (((j : ℝ) + 1) * ((1 - η) * Real.pi ^ 2 / (2 * ((K : ℝ) + 1) ^ 2))) =
        2 * ((K : ℝ) + 1) ^ 2 / (Real.pi * (1 - η) * ((j : ℝ) + 1)) := by
      field_simp [Real.pi_ne_zero]
    rw [h1, Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by linarith only [hK_pos])]
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsqj : Real.sqrt (2 * Real.pi * (1 - η) * ((j : ℝ) + 1)) =
        Real.sqrt 2 * Real.sqrt (Real.pi * (1 - η) * ((j : ℝ) + 1)) := by
      rw [show 2 * Real.pi * (1 - η) * ((j : ℝ) + 1) = 2 * (Real.pi * (1 - η) * ((j : ℝ) + 1)) by ring,
        Real.sqrt_mul (by norm_num)]
    rw [hsqj]
    have hne2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    have hnej : Real.sqrt (Real.pi * (1 - η) * ((j : ℝ) + 1)) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
    apply le_of_eq; field_simp [hne2, hnej]; rw [hsq2]
  have hS_exp : ∀ j, S j ≤ Real.exp (-(((j : ℝ) + 1) * a0)) / (1 - Real.exp (-(((j : ℝ) + 1) * a0))) := by
    intro j
    have haj : 0 < ((j : ℝ) + 1) * a0 := mul_pos (by positivity) ha0_pos
    have hge : Summable (fun k : ℕ => Real.exp (-(((j : ℝ) + 1) * a0) * ((k : ℝ) + 1))) := by
      have h0 := summable_geometric_of_lt_one (Real.exp_pos (-(((j : ℝ) + 1) * a0))).le
        (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr haj))
      refine (h0.mul_left (Real.exp (-(((j : ℝ) + 1) * a0)))).congr fun k => ?_
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    have hsum_ge : ∑' k : ℕ, Real.exp (-(((j : ℝ) + 1) * a0) * ((k : ℝ) + 1)) =
        Real.exp (-(((j : ℝ) + 1) * a0)) / (1 - Real.exp (-(((j : ℝ) + 1) * a0))) := by
      have h0 := tsum_geometric_of_lt_one (Real.exp_pos (-(((j : ℝ) + 1) * a0))).le
        (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr haj))
      have heq : (fun k : ℕ => Real.exp (-(((j : ℝ) + 1) * a0) * ((k : ℝ) + 1))) =
          fun k : ℕ => Real.exp (-(((j : ℝ) + 1) * a0)) * (Real.exp (-(((j : ℝ) + 1) * a0))) ^ k := by
        funext k; rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
      rw [heq, tsum_mul_left, h0, div_eq_mul_inv]
    rw [← hsum_ge]
    refine (hS_sum j).tsum_le_tsum (fun k => Real.exp_le_exp.mpr ?_) hge
    have hk : (k : ℝ) + 1 ≤ ((k : ℝ) + 1) ^ 2 := by
      have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      nlinarith only [this]
    exact mul_le_mul_of_nonpos_left hk (neg_nonpos.mpr haj.le)
  have hlo_bd : ∑ q ∈ Qlo, -Real.log (1 - Real.exp (-b - β * ∑ i : Fin 3,
      (1 - Real.cos (Real.pi * (q i).val / (M : ℝ))))) ≤
      (K : ℝ) ^ 3 * (pressP b + 3 * ε / 4) := by
    -- Each q ∈ Qlo satisfies `λ_q * β ≥ a0 * ∑ (q i)^2`
    have hlo_term : ∀ q ∈ Qlo,
        -Real.log (1 - Real.exp (-b - β * ∑ i : Fin 3,
          (1 - Real.cos (Real.pi * (q i).val / (M : ℝ))))) ≤
        ∑' j : ℕ, Real.exp (-b * ((j : ℝ) + 1)) / ((j : ℝ) + 1) *
          ∏ i : Fin 3, Real.exp (-(((j : ℝ) + 1) * a0) * ((q i).val : ℝ) ^ 2) := by
      intro q hq
      have hq_all := (Finset.mem_filter.mp hq).1
      have hq_lo := (Finset.mem_filter.mp hq).2
      have hlam_lb : a0 * ∑ i : Fin 3, ((q i).val : ℝ) ^ 2 ≤
          β * ∑ i : Fin 3, (1 - Real.cos (Real.pi * (q i).val / (M : ℝ))) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        have h1 := hθ₀_bd (Real.pi * (q i).val / (M : ℝ)) (by positivity) (hq_lo i)
        have hfrac : 1 / ((K : ℝ) + 1) ^ 2 ≤ β / (M : ℝ) ^ 2 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hsq : (M : ℝ) ^ 2 ≤ (((K : ℝ) + 1) * Real.sqrt β) ^ 2 :=
            pow_le_pow_left₀ hM_pos.le hM_le 2
          rw [mul_pow, Real.sq_sqrt hβ_pos.le] at hsq
          linarith only [hsq]
        calc a0 * ((q i).val : ℝ) ^ 2
            = (1 - η) * Real.pi ^ 2 / 2 * ((q i).val : ℝ) ^ 2 * (1 / ((K : ℝ) + 1) ^ 2) := by dsimp [a0]; field_simp
          _ ≤ (1 - η) * Real.pi ^ 2 / 2 * ((q i).val : ℝ) ^ 2 * (β / (M : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_left hfrac (by positivity)
          _ = β * ((1 - η) * ((Real.pi * (q i).val / (M : ℝ)) ^ 2 / 2)) := by field_simp
          _ ≤ β * (1 - Real.cos (Real.pi * (q i).val / (M : ℝ))) :=
              mul_le_mul_of_nonneg_left h1 hβ_pos.le
      exact neumann_lo_term_bd hb ha0_pos q (Finset.mem_filter.mp hq_all).2 hlam_lb
    have hM_pos' : 0 < M := by exact_mod_cast hM_pos
    calc ∑ q ∈ Qlo, -Real.log (1 - Real.exp (-b - β * ∑ i : Fin 3,
            (1 - Real.cos (Real.pi * (q i).val / (M : ℝ)))))
        ≤ ∑ q ∈ Qlo, ∑' j : ℕ, Real.exp (-b * ((j : ℝ) + 1)) / ((j : ℝ) + 1) *
            ∏ i : Fin 3, Real.exp (-(((j : ℝ) + 1) * a0) * ((q i).val : ℝ) ^ 2) :=
            Finset.sum_le_sum hlo_term
      _ ≤ (K : ℝ) ^ 3 * (pressP b + 3 * ε / 4) :=
            neumann_tail_sum_ub hb hε hη_pos hη_le4 hη_leε hK20 hKη hKerr hM_pos' Qlo (Finset.filter_subset _ _)
  linarith only [hhi_bd, hlo_bd]

end Conjectures.EdgePublic.FerroThermalPressureLimits
