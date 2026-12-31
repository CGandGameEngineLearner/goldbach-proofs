import Conjectures.EdgePublic.GeoDesignCodeProduct.AsymptoticsC1

namespace GeoDCP

open MeasureTheory Complex Filter Topology Set
open scoped FourierTransform RealInnerProductSpace ContDiff

private lemma dcp_C_f_diff_lb {ε Ψ₀ η1 : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 1 / 40000)
    (hΨ₀_pos : 0 < Ψ₀) (hψ_bd : ∀ x : ℂ, (bumpPsi ε hε x).re ≤ Ψ₀)
    {k N M L : ℕ} (hk1000 : 1000 ≤ k) (hM1 : 1 ≤ M) (hL_eq : L = M * k)
    (hN_head : ∀ l ≤ Nat.ceil (2 * ε * (k : ℝ)), 1 - legKernelH N l ≤ ε / 2)
    (hrad_k : ∀ x : ℂ, ‖x‖ ≤ ε →
      |(∑ l ∈ Finset.range (Nat.ceil (2 * ε * (k : ℝ)) + 1),
          (2 * (l : ℝ) + 1) * circleAvgPsi ε hε ((l : ℝ) / (k : ℝ)) x) / ((k : ℝ) ^ 2 / Real.pi) - 1| ≤ ε)
    {a1 c : ℕ → ℝ} (ha1_head : ∀ l ≤ Nat.ceil (2 * ε * (k : ℝ)), (1 - ε / 2) * (2 * (l : ℝ) + 1) ≤ a1 l)
    (hc_def : ∀ l, c l = if l ≤ L then legKernelH N l * a1 l else 0)
    (hc_nn : ∀ l, 0 ≤ c l)
    (hη1_pos : 0 < η1) (hη1_u : η1 ≤ (ε / (16 * Real.pi * Ψ₀)) * (k : ℝ) ^ 2)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) (ε / (k : ℝ))) :
    (1 - 3 * ε) * 4 * (k : ℝ) ^ 4 ≤
      4 * Real.pi * (k : ℝ) ^ 2 * ∑ l ∈ Finset.range (L + 1), c l * circleAvgPsi ε hε ((l : ℝ) / (k : ℝ)) ((θ * (k : ℝ) : ℝ) : ℂ) -
      4 * Real.pi * (k : ℝ) ^ 2 * η1 * (bumpPsi ε hε ((θ * (k : ℝ) : ℝ) : ℂ)).re := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk1000r : (1000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1000
  have hceil_le_L : Nat.ceil (2 * ε * (k : ℝ)) ≤ L := by
    have h1' : (Nat.ceil (2 * ε * (k : ℝ)) : ℝ) ≤ (k : ℝ) := by
      have hclt := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * ε * (k : ℝ))
      nlinarith only [hclt, hε, hε_le, hk1000r]
    exact (by exact_mod_cast h1' : Nat.ceil (2 * ε * (k : ℝ)) ≤ k).trans (by rw [hL_eq]; exact Nat.le_mul_of_pos_left k hM1)
  have hx_le : ‖((θ * (k : ℝ) : ℝ) : ℂ)‖ ≤ ε := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hθ.1 hkpos.le)]
    exact (le_div_iff₀ hkpos).1 hθ.2
  have hfk_lb : (1 - ε) ^ 2 * 4 * (k : ℝ) ^ 4 ≤
      4 * Real.pi * (k : ℝ) ^ 2 * ∑ l ∈ Finset.range (L + 1), c l * circleAvgPsi ε hε ((l : ℝ) / (k : ℝ)) ((θ * (k : ℝ) : ℝ) : ℂ) := by
    have hsub : (1 - ε) * ∑ l ∈ Finset.range (Nat.ceil (2 * ε * (k : ℝ)) + 1),
          (2 * (l : ℝ) + 1) * circleAvgPsi ε hε ((l : ℝ) / (k : ℝ)) ((θ * (k : ℝ) : ℝ) : ℂ) ≤
        ∑ l ∈ Finset.range (L + 1), c l * circleAvgPsi ε hε ((l : ℝ) / (k : ℝ)) ((θ * (k : ℝ) : ℝ) : ℂ) := by
      rw [Finset.mul_sum]
      calc _ ≤ ∑ l ∈ Finset.range (Nat.ceil (2 * ε * (k : ℝ)) + 1),
                c l * circleAvgPsi ε hε ((l : ℝ) / (k : ℝ)) ((θ * (k : ℝ) : ℝ) : ℂ) := by
              refine Finset.sum_le_sum fun l hl => ?_
              have hlc : l ≤ Nat.ceil (2 * ε * (k : ℝ)) := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
              have hlL : l ≤ L := hlc.trans hceil_le_L
              have hcl : (1 - ε) * (2 * (l : ℝ) + 1) ≤ c l := by
                rw [hc_def l, ite_eq_left hlL]
                have h1' : 1 - ε / 2 ≤ legKernelH N l := by linarith only [hN_head l hlc]
                have h2' := ha1_head l hlc
                have h2l : 0 ≤ 2 * (l : ℝ) + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) l]
                have h1e : 0 ≤ 1 - ε / 2 := by linarith only [hε_le]
                calc (1 - ε) * (2 * (l : ℝ) + 1)
                    ≤ (1 - ε / 2) * ((1 - ε / 2) * (2 * (l : ℝ) + 1)) := by nlinarith only [sq_nonneg ε, h2l]
                  _ ≤ legKernelH N l * a1 l := mul_le_mul h1' h2' (mul_nonneg h1e h2l) (legKernelH_bounds N l).1
              rw [← mul_assoc]
              exact mul_le_mul_of_nonneg_right hcl (circleAvgPsi_nonneg _ _ _ _)
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
              fun l _ _ => mul_nonneg (hc_nn l) (circleAvgPsi_nonneg _ _ _ _)
    have hap := (abs_le.1 (hrad_k ((θ * (k : ℝ) : ℝ) : ℂ) hx_le)).1
    have hpos_d : 0 < (k : ℝ) ^ 2 / Real.pi := div_pos (pow_pos hkpos 2) Real.pi_pos
    have hsum_lb : (1 - ε) * ((k : ℝ) ^ 2 / Real.pi) ≤
        ∑ l ∈ Finset.range (Nat.ceil (2 * ε * (k : ℝ)) + 1),
          (2 * (l : ℝ) + 1) * circleAvgPsi ε hε ((l : ℝ) / (k : ℝ)) ((θ * (k : ℝ) : ℝ) : ℂ) :=
      (le_div_iff₀ hpos_d).1 (by linarith only [hap])
    have h1' := (mul_le_mul_of_nonneg_left hsum_lb (by linarith only [hε_le] : 0 ≤ 1 - ε)).trans hsub
    have h2' := mul_le_mul_of_nonneg_left h1' (show 0 ≤ 4 * Real.pi * (k : ℝ) ^ 2 by positivity)
    have hrew : 4 * Real.pi * (k : ℝ) ^ 2 * ((1 - ε) * ((1 - ε) * ((k : ℝ) ^ 2 / Real.pi))) =
        (1 - ε) ^ 2 * 4 * (k : ℝ) ^ 4 := by field_simp [Real.pi_ne_zero]
    linarith only [h2', hrew]
  have hf1_ub : 4 * Real.pi * (k : ℝ) ^ 2 * η1 * (bumpPsi ε hε ((θ * (k : ℝ) : ℝ) : ℂ)).re ≤ (ε / 4) * (k : ℝ) ^ 4 := by
    have hpref : 0 ≤ 4 * Real.pi * (k : ℝ) ^ 2 * η1 := by positivity
    have h1' := mul_le_mul_of_nonneg_left (hψ_bd ((θ * (k : ℝ) : ℝ) : ℂ)) hpref
    calc 4 * Real.pi * (k : ℝ) ^ 2 * η1 * (bumpPsi ε hε ((θ * (k : ℝ) : ℝ) : ℂ)).re
        ≤ 4 * Real.pi * (k : ℝ) ^ 2 * η1 * Ψ₀ := h1'
      _ ≤ 4 * Real.pi * (k : ℝ) ^ 2 * ((ε / (16 * Real.pi * Ψ₀)) * (k : ℝ) ^ 2) * Ψ₀ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη1_u (by positivity)) hΨ₀_pos.le
      _ = (ε / 4) * (k : ℝ) ^ 4 := by field_simp [Real.pi_ne_zero, hΨ₀_pos.ne']; ring
  nlinarith only [hfk_lb, hf1_ub, sq_nonneg ε, hε, hε_le, pow_pos hkpos 4]

private lemma dcp_C_T23 {C_in C_out C_tail η2_c : ℝ}
    (hCin_p : 0 < C_in) (hCout_p : 0 < C_out) (hCtail_p : 0 < C_tail) (hη2_c_pos : 0 < η2_c)
    {k M : ℕ} (hk1000 : 1000 ≤ k)
    (hM2' : ((M : ℝ) + 1) ^ 2 ≤ (η2_c / (10 ^ 12 * (C_in + 1))) * (k : ℝ) ^ ((1 : ℝ) / 5))
    (hM50_bd : ((M : ℝ) + 1) ^ 50 ≤ (η2_c / (10 ^ 12 * (C_out + C_tail + 1))) * (k : ℝ) ^ ((1 : ℝ) / 4)) :
    20001 * (k : ℝ) ^ 2 * (C_in * ((M : ℝ) + 1) ^ 2 * (k : ℝ) ^ ((131 : ℝ) / 100) + 2 * C_tail * (k : ℝ) ^ (-(50 : ℝ))) ≤
      (η2_c / 10 ^ 6) * (k : ℝ) ^ ((355 : ℝ) / 100) := by
  have hk1000r : (1000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1000
  have hkpos : (0 : ℝ) < (k : ℝ) := by linarith only [hk1000r]
  have hT2 : 20001 * C_in * ((M : ℝ) + 1) ^ 2 * ((k : ℝ) ^ 2 * (k : ℝ) ^ ((131 : ℝ) / 100)) ≤ (η2_c / (2 * 10 ^ 6)) * (k : ℝ) ^ ((355 : ℝ) / 100) := by
    calc 20001 * C_in * ((M : ℝ) + 1) ^ 2 * ((k : ℝ) ^ 2 * (k : ℝ) ^ ((131 : ℝ) / 100))
        ≤ 20001 * (C_in + 1) * (η2_c / (10 ^ 12 * (C_in + 1)) * (k : ℝ) ^ ((1 : ℝ) / 5)) * (k : ℝ) ^ ((331 : ℝ) / 100) := by
          rw [show (k : ℝ) ^ 2 * (k : ℝ) ^ ((131 : ℝ) / 100) = (k : ℝ) ^ ((331 : ℝ) / 100) by
            rw [← Real.rpow_natCast (k : ℝ) 2, ← Real.rpow_add hkpos]; norm_num]
          have h1 := mul_le_mul_of_nonneg_left (show C_in ≤ C_in + 1 by linarith only) (by norm_num : (0 : ℝ) ≤ 20001)
          have h2 := mul_le_mul h1 hM2' (sq_nonneg _) (by linarith only [hCin_p])
          exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hkpos.le _)
      _ = (20001 / 10 ^ 12) * η2_c * (k : ℝ) ^ ((351 : ℝ) / 100) := by
          rw [show 20001 * (C_in + 1) * (η2_c / (10 ^ 12 * (C_in + 1)) * (k : ℝ) ^ ((1 : ℝ) / 5)) * (k : ℝ) ^ ((331 : ℝ) / 100) =
            (20001 / 10 ^ 12) * η2_c * ((k : ℝ) ^ ((1 : ℝ) / 5) * (k : ℝ) ^ ((331 : ℝ) / 100)) by
              have hne : C_in + 1 ≠ 0 := by linarith only [hCin_p]
              field_simp [hne],
            ← Real.rpow_add hkpos]; norm_num
      _ ≤ (η2_c / (2 * 10 ^ 6)) * (k : ℝ) ^ ((355 : ℝ) / 100) :=
          mul_le_mul (by linarith only [hη2_c_pos]) (Real.rpow_le_rpow_of_exponent_le (by linarith only [hk1000r]) (by norm_num)) (Real.rpow_nonneg hkpos.le _) (by linarith only [hη2_c_pos])
  have hT3 : 40002 * C_tail * (k : ℝ) ^ 2 * (k : ℝ) ^ (-(50 : ℝ)) ≤ (η2_c / (2 * 10 ^ 6)) * (k : ℝ) ^ ((355 : ℝ) / 100) := by
    have hct1 : 40002 * C_tail ≤ (η2_c / (2 * 10 ^ 6)) * (k : ℝ) ^ ((1 : ℝ) / 4) := by
      have h1' : (1 : ℝ) ≤ (η2_c / (10 ^ 12 * (C_out + C_tail + 1))) * (k : ℝ) ^ ((1 : ℝ) / 4) :=
        (one_le_pow₀ (by linarith only [Nat.cast_nonneg (α := ℝ) M])).trans hM50_bd
      rw [div_mul_eq_mul_div] at h1'
      have h2' : 10 ^ 12 * (C_out + C_tail + 1) ≤ η2_c * (k : ℝ) ^ ((1 : ℝ) / 4) := by
        simpa only [one_mul] using (le_div_iff₀ (by linarith only [hCout_p, hCtail_p] : 0 < 10 ^ 12 * (C_out + C_tail + 1))).1 h1'
      linarith only [h2', hCout_p, hCtail_p]
    have hk_e : (k : ℝ) ^ 2 * (k : ℝ) ^ (-(50 : ℝ)) ≤ 1 := by
      rw [← Real.rpow_natCast (k : ℝ) 2, ← Real.rpow_add hkpos]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hk1000r]) (by norm_num)
    have hke2 : (k : ℝ) ^ ((1 : ℝ) / 4) ≤ (k : ℝ) ^ ((355 : ℝ) / 100) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hk1000r]) (by norm_num)
    calc 40002 * C_tail * (k : ℝ) ^ 2 * (k : ℝ) ^ (-(50 : ℝ))
        = (40002 * C_tail) * ((k : ℝ) ^ 2 * (k : ℝ) ^ (-(50 : ℝ))) := by ring
      _ ≤ (η2_c / (2 * 10 ^ 6)) * (k : ℝ) ^ ((1 : ℝ) / 4) * 1 :=
          mul_le_mul hct1 hk_e (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hkpos.le _))
            (mul_nonneg (by linarith only [hη2_c_pos]) (Real.rpow_nonneg hkpos.le _))
      _ ≤ (η2_c / (2 * 10 ^ 6)) * (k : ℝ) ^ ((355 : ℝ) / 100) := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_left hke2 (by linarith only [hη2_c_pos])
  linarith only [hT2, hT3,
    show 20001 * (k : ℝ) ^ 2 * (C_in * ((M : ℝ) + 1) ^ 2 * (k : ℝ) ^ ((131 : ℝ) / 100) + 2 * C_tail * (k : ℝ) ^ (-(50 : ℝ))) =
      20001 * C_in * ((M : ℝ) + 1) ^ 2 * ((k : ℝ) ^ 2 * (k : ℝ) ^ ((131 : ℝ) / 100)) +
      40002 * C_tail * (k : ℝ) ^ 2 * (k : ℝ) ^ (-(50 : ℝ)) by ring,
    show (η2_c / (2 * 10 ^ 6)) * (k : ℝ) ^ ((355 : ℝ) / 100) + (η2_c / (2 * 10 ^ 6)) * (k : ℝ) ^ ((355 : ℝ) / 100) =
      (η2_c / 10 ^ 6) * (k : ℝ) ^ ((355 : ℝ) / 100) by ring]

private lemma dcp_C_main_a {P : ℕ → ℝ → ℝ} (h0 : ∀ t, P 0 t = 1) (h1 : ∀ t, P 1 t = t)
    (hrec : ∀ (l : ℕ) (t : ℝ), ((l : ℝ) + 2) * P (l + 2) t = (2 * (l : ℝ) + 3) * t * P (l + 1) t - ((l : ℝ) + 1) * P l t)
    {ε C_in C_out C_tail Ψ₀ η1_c η2_c Cf1 : ℝ}
    (hε : 0 < ε) (hε_le : ε ≤ 1 / 40000)
    (hCin_p : 0 < C_in) (hCout_p : 0 < C_out) (hCtail_p : 0 < C_tail)
    (hΨ₀_pos : 0 < Ψ₀) (hψ_bd : ∀ x : ℂ, (bumpPsi ε hε x).re ≤ Ψ₀)
    (hη1_c_eq : η1_c = min (ε / (16 * Real.pi * Ψ₀)) (ε ^ 2 / 4)) (hη1_c_pos : 0 < η1_c)
    (hη2_c_eq : η2_c = ε / 20000) (hη2_c_pos : 0 < η2_c)
    (hCf1_p : 0 < Cf1) (hg0_lip : ∀ r : ℝ, |((𝓕 (bumpPsi ε hε) (r : ℂ)).re) - 1| ≤ Cf1 * |r|)
    {k k' N M L K : ℕ} (hk1000 : 1000 ≤ k) (hk_le_k' : k ≤ k')
    (hk_big : 10 ^ 12 / ε ^ 4 ≤ (k : ℝ)) (hk_cf1 : 100 * Cf1 / ε ≤ (k : ℝ)) (hk_η1 : 1000 / η1_c ≤ (k : ℝ))
    (hk'_ge : (1 + 4 * ε) * (k : ℝ) ≤ (k' : ℝ)) (hk'_le2k : (k' : ℝ) ≤ 2 * (k : ℝ))
    (hL_eq : L = M * k) (hL_le_N : L ≤ N) (hK_eq : K = k * Nat.ceil ((k : ℝ) ^ ((1 : ℝ) / 100)))
    (hM1 : 1 ≤ M) (hMk : M ≤ k)
    (hN_ge : 4000 * (k : ℝ) ^ 2 * Real.log (k : ℝ) / ε ^ 2 ≤ (N : ℝ)) (hN_le : (N : ℝ) + 1 ≤ (k : ℝ) ^ 5)
    (hN_tail : ∀ l, L < l → l ≤ N → legKernelH N l ≤ (k : ℝ) ^ (-(40 : ℝ)))
    (hN_head : ∀ l ≤ Nat.ceil (2 * ε * (k : ℝ)), 1 - legKernelH N l ≤ ε / 2)
    (hK_le_r : (K : ℝ) ≤ 2 * (k : ℝ) ^ ((101 : ℝ) / 100))
    (hM2_bd : ((M : ℝ) + 1) ^ 2 ≤ (min η1_c η2_c / (10 ^ 12 * (C_in + 1))) * (k : ℝ) ^ ((1 : ℝ) / 5))
    (hM50_bd : ((M : ℝ) + 1) ^ 50 ≤ (η2_c / (10 ^ 12 * (C_out + C_tail + 1))) * (k : ℝ) ^ ((1 : ℝ) / 4))
    (hθ0_le_q : (k : ℝ) ^ (-(85 : ℝ) / 100) ≤ 2 * (k' : ℝ) ^ (-(85 : ℝ) / 100))
    (hrad_k : ∀ x : ℂ, ‖x‖ ≤ ε →
      |(∑ l ∈ Finset.range (Nat.ceil (2 * ε * (k : ℝ)) + 1),
          (2 * (l : ℝ) + 1) * circleAvgPsi ε hε ((l : ℝ) / (k : ℝ)) x) / ((k : ℝ) ^ 2 / Real.pi) - 1| ≤ ε)
    {q : ℕ → ℝ} (hq_supp : ∀ l > k', q l = 0) (hq_sum : Summable (fun l => |q l|)) (hq_0 : q 0 ≤ 2)
    (hq_nn : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, 0 ≤ ∑' l, q l * P l (Real.cos θ))
    (hq_lo : ∀ θ ∈ Set.Icc (0 : ℝ) (4096 / (k' : ℝ)), (1 / 10 ^ 9) * (k' : ℝ) ^ 2 ≤ ∑' l, q l * P l (Real.cos θ))
    (hq_mid : ∀ θ ∈ Set.Icc (4096 / (k' : ℝ)) (2 * (k' : ℝ) ^ (-(85 : ℝ) / 100)),
      1 / (4096 * (k' : ℝ) * θ ^ 3) ≤ ∑' l, q l * P l (Real.cos θ))
    (hhank : ∀ (k L M : ℕ), 100 ≤ k → 1 ≤ M → M ≤ k → L ≤ M * k → ∀ (c : ℕ → ℝ),
      let S_c := ∑ l ∈ Finset.range (L + 1), |c l|
      let h := fun t : ℝ => (𝓕 (bumpPsi ε hε) ((t / (2 * Real.pi * (k : ℝ)) : ℝ) : ℂ)).re *
        ∑ l ∈ Finset.range (L + 1), c l * besselJ0 ((l : ℝ) / (k : ℝ) ^ 2 * t)
      let f_val := fun θ : ℝ => 4 * Real.pi * (k : ℝ) ^ 2 *
        ∑ l ∈ Finset.range (L + 1), c l * circleAvgPsi ε hε ((l : ℝ) / (k : ℝ)) ((θ * (k : ℝ) : ℝ) : ℂ)
      let K := k * Nat.ceil ((k : ℝ) ^ ((1 : ℝ) / 100))
      let θ₀ := (k : ℝ) ^ (-(85 : ℝ) / 100)
      Summable (fun m : ℕ => |(2 * (m : ℝ) + 1) * h ((m : ℝ) + 1 / 2)|) ∧
      (∑' m : ℕ, if m ≤ K then 0 else |(2 * (m : ℝ) + 1) * h ((m : ℝ) + 1 / 2)|) ≤
        S_c * C_tail * (k : ℝ) ^ (-(50 : ℝ)) ∧
      (∀ θ ∈ Set.Icc (0 : ℝ) θ₀,
        |(∑' m : ℕ, (2 * (m : ℝ) + 1) * h ((m : ℝ) + 1 / 2) * P m (Real.cos θ)) - f_val θ| ≤
          S_c * (C_in * (k : ℝ) ^ 3 * θ ^ 2 + C_in * (M : ℝ) ^ 2 * (k : ℝ) ^ ((131 : ℝ) / 100) +
            C_tail * (k : ℝ) ^ (-(50 : ℝ)))) ∧
      (∀ θ ∈ Set.Icc θ₀ Real.pi,
        |∑' m : ℕ, (2 * (m : ℝ) + 1) * h ((m : ℝ) + 1 / 2) * P m (Real.cos θ)| ≤
          S_c * (C_out * (M : ℝ) ^ 50 * (k : ℝ) ^ (-(5 : ℝ) / 2) + C_tail * (k : ℝ) ^ (-(10 : ℝ)))))
    (hD_bdd : BddAbove {r : ℝ | ∃ b : ℕ → ℝ, (Summable (fun l => |b l|) ∧ 0 < b 0) ∧
      r = (∑' l, b l * P l 1) / b 0 ∧ (∀ u ∈ Set.Icc (-1) 1, 0 ≤ ∑' l, b l * P l u) ∧ (∀ l > k', b l ≤ 0)})
    {r : ℝ}
    (hr : r ∈ {r : ℝ | ∃ a : ℕ → ℝ, (Summable (fun l => |a l|) ∧ 0 < a 0) ∧ r = (∑' l, a l * P l 1) / a 0 ∧
      (∀ u ∈ Set.Icc (-1) 1, 1 / (k : ℝ) ^ 2 ≤ 2 - 2 * u → ∑' l, a l * P l u ≤ 0) ∧ (∀ l, 0 ≤ a l)})
    (hr_ub : r ≤ 20000 * (k : ℝ) ^ 2) :
    (1 - 16 * ε) * 4 * (k : ℝ) ^ 4 ≤
      sSup {r : ℝ | ∃ b : ℕ → ℝ, (Summable (fun l => |b l|) ∧ 0 < b 0) ∧ r = (∑' l, b l * P l 1) / b 0 ∧
        (∀ u ∈ Set.Icc (-1) 1, 0 ≤ ∑' l, b l * P l u) ∧ (∀ l > k', b l ≤ 0)} * r := by
  let F := fun (a : ℕ → ℝ) (u : ℝ) => ∑' l, a l * P l u
  let ok := fun a : ℕ → ℝ => Summable (fun l => |a l|) ∧ 0 < a 0
  have hF_eval : ∀ (a : ℕ → ℝ) (u : ℝ), u ∈ Set.Icc (-1) 1 → Summable (fun l => |a l|) → Summable (fun l => a l * P l u) :=
    (dcp_basic_props h0 h1 hrec).1
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk1000r : (1000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1000
  let θ₀ : ℝ := (k : ℝ) ^ (-(85 : ℝ) / 100)
  rcases hr with ⟨a, ⟨has, ha0⟩, hr_eq, halep, hann⟩
  let a1 : ℕ → ℝ := fun l => a l / a 0
  have ha1_nn : ∀ l, 0 ≤ a1 l := fun l => div_nonneg (hann l) ha0.le
  have ha1_0 : a1 0 = 1 := div_self ha0.ne'
  have ha1_s : Summable (fun l => |a1 l|) := (has.div_const (a 0)).congr fun l => by
    dsimp [a1]; rw [abs_div, abs_of_pos ha0]
  have ha1_F1 : F a1 1 = r := by
    rw [hr_eq]
    dsimp [F, a1]; simp_rw [div_mul_eq_mul_div, tsum_div_const]
  have ha1_le : ∀ u ∈ Set.Icc (-1 : ℝ) 1, 1 / (k : ℝ) ^ 2 ≤ 2 - 2 * u → F a1 u ≤ 0 := fun u hu hg => by
    dsimp [F, a1]; simp_rw [div_mul_eq_mul_div, tsum_div_const]
    exact div_nonpos_of_nonpos_of_nonneg (halep u hu hg) ha0.le
  have ha1_ub_F1 : ∀ u ∈ Set.Icc (-1 : ℝ) 1, F a1 u ≤ F a1 1 := fun u hu => by
    have h1s := hF_eval a1 u hu ha1_s
    have h2s := hF_eval a1 1 (by norm_num) ha1_s
    refine h1s.tsum_le_tsum (fun l => ?_) h2s
    rw [leg_one h0 h1 hrec, mul_one]
    exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (leg_abs_le_one h0 h1 hrec l hu)) (ha1_nn l)).trans_eq (mul_one _)
  obtain ⟨hFa1_ge, ha1_head⟩ := dcp_C_a1_head h0 h1 hrec hε hε_le hk1000 hk_big ha1_s ha1_0 ha1_le ha1_ub_F1 (ha1_F1.le.trans hr_ub)
  -- Smoothed truncated sequence c_l := h_N(l) * a1_l for l ≤ L, 0 for l > L
  let c : ℕ → ℝ := fun l => if l ≤ L then legKernelH N l * a1 l else 0
  have hc_nn : ∀ l, 0 ≤ c l := fun l => by
    dsimp [c]; split_ifs
    · exact mul_nonneg (legKernelH_bounds N l).1 (ha1_nn l)
    · exact le_refl 0
  have hSc_eq : ∑ l ∈ Finset.range (L + 1), |c l| = ∑ l ∈ Finset.range (L + 1), c l :=
    Finset.sum_congr rfl fun l _ => abs_of_nonneg (hc_nn l)
  have hSc_ub : ∑ l ∈ Finset.range (L + 1), |c l| ≤ 20000 * (k : ℝ) ^ 2 := by
    rw [hSc_eq]
    have h1' : ∑ l ∈ Finset.range (L + 1), c l ≤ ∑ l ∈ Finset.range (L + 1), a1 l :=
      Finset.sum_le_sum fun l hl => by
        have hle : l ≤ L := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
        simp only [c, hle, ↓reduceIte]
        exact (mul_le_mul_of_nonneg_right (legKernelH_bounds N l).2.1 (ha1_nn l)).trans_eq (one_mul _)
    have h2' : ∑ l ∈ Finset.range (L + 1), a1 l ≤ F a1 1 := by
      dsimp [F]; simp_rw [leg_one h0 h1 hrec, mul_one]
      exact (ha1_s.congr fun l => abs_of_nonneg (ha1_nn l)).sum_le_tsum _ fun l _ => ha1_nn l
    linarith only [h1', h2', ha1_F1, hr_ub]
  have hSc_lb : 2 * ε ^ 2 * (k : ℝ) ^ 2 ≤ ∑ l ∈ Finset.range (L + 1), c l := by
    have hceil_le_L : Nat.ceil (2 * ε * (k : ℝ)) ≤ L := by
      have hεk : 10 ≤ ε * (k : ℝ) := by
        have hbig4 : 10 ^ 12 ≤ (k : ℝ) * ε ^ 4 := (div_le_iff₀ (by positivity)).1 hk_big
        have he2 : ε ^ 2 ≤ 1 := by nlinarith only [hε, hε_le]
        have he4 : ε ^ 4 ≤ ε := by nlinarith only [he2, hε, hε_le, sq_nonneg ε]
        have h10 : 10 ^ 12 ≤ (k : ℝ) * ε := hbig4.trans (mul_le_mul_of_nonneg_left he4 hkpos.le)
        linarith only [h10]
      have h1' : (Nat.ceil (2 * ε * (k : ℝ)) : ℝ) ≤ (k : ℝ) := by
        have hclt := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * ε * (k : ℝ))
        nlinarith only [hclt, hε_le, hk1000r, hεk]
      exact (by exact_mod_cast h1' : Nat.ceil (2 * ε * (k : ℝ)) ≤ k).trans (by rw [hL_eq]; exact Nat.le_mul_of_pos_left k hM1)
    calc 2 * ε ^ 2 * (k : ℝ) ^ 2
        ≤ (1 - ε) * ((Nat.ceil (2 * ε * (k : ℝ)) : ℝ) + 1) ^ 2 := by
          have hlc := Nat.le_ceil (2 * ε * (k : ℝ))
          have hsq : (2 * ε * (k : ℝ)) ^ 2 ≤ ((Nat.ceil (2 * ε * (k : ℝ)) : ℝ) + 1) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (by linarith only [hlc]) 2
          nlinarith only [hsq, hε, hε_le, sq_nonneg (ε * (k : ℝ))]
      _ = ∑ l ∈ Finset.range (Nat.ceil (2 * ε * (k : ℝ)) + 1), (1 - ε) * (2 * (l : ℝ) + 1) := by
          rw [← Finset.mul_sum]; congr 1
          exact (dcp_C_odd_eq (Nat.ceil (2 * ε * (k : ℝ)))).symm
      _ ≤ ∑ l ∈ Finset.range (Nat.ceil (2 * ε * (k : ℝ)) + 1), c l := by
          refine Finset.sum_le_sum fun l hl => ?_
          have hlc : l ≤ Nat.ceil (2 * ε * (k : ℝ)) := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
          have hlL : l ≤ L := hlc.trans hceil_le_L
          simp only [c, hlL, ↓reduceIte]
          have h1' : 1 - ε / 2 ≤ legKernelH N l := by linarith only [hN_head l hlc]
          have h2' := ha1_head l hlc
          have h3' : 1 - ε ≤ (1 - ε / 2) * (1 - ε / 2) := by nlinarith only [sq_nonneg ε]
          have h2l : 0 ≤ 2 * (l : ℝ) + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) l]
          have h1e : 0 ≤ 1 - ε / 2 := by linarith only [hε_le]
          calc (1 - ε) * (2 * (l : ℝ) + 1)
              ≤ (1 - ε / 2) * ((1 - ε / 2) * (2 * (l : ℝ) + 1)) := by nlinarith only [h3', h2l]
            _ ≤ legKernelH N l * a1 l := mul_le_mul h1' h2' (mul_nonneg h1e h2l) (legKernelH_bounds N l).1
      _ ≤ ∑ l ∈ Finset.range (L + 1), c l :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun l _ _ => hc_nn l
  -- F_c(cos θ) ≤ k^{-30} for θ ∈ [(1 + 2ε)/k, π]
  have hFc_neg : ∀ θ : ℝ, (1 + 2 * ε) / (k : ℝ) ≤ θ → θ ≤ Real.pi →
      ∑ l ∈ Finset.range (L + 1), c l * P l (Real.cos θ) ≤ (k : ℝ) ^ (-(30 : ℝ)) := fun θ hθlo hθpi =>
    dcp_C_Fc_neg h0 h1 hrec hε hε_le hk1000 hk_big hL_eq hL_le_N hN_ge hN_le hN_tail ha1_s ha1_nn ha1_le ha1_ub_F1 (ha1_F1.le.trans hr_ub) (fun _ => rfl) hθlo hθpi
  -- Construct candidate b' ∈ D(k')!
  let η1 : ℝ := η1_c * (k : ℝ) ^ 2
  let η2 : ℝ := η2_c * (k : ℝ) ^ 2
  let g_b : ℝ → ℝ := fun r => (𝓕 (bumpPsi ε hε) (r : ℂ)).re
  let h_fn : ℝ → ℝ := fun t => g_b (t / (2 * Real.pi * (k : ℝ))) *
    ∑ l ∈ Finset.range (L + 1), c l * besselJ0 ((l : ℝ) / (k : ℝ) ^ 2 * t)
  let b' : ℕ → ℝ := fun m =>
    (if m ≤ K then (2 * (m : ℝ) + 1) * (h_fn ((m : ℝ) + 1 / 2) -
      η1 * g_b (((m : ℝ) + 1 / 2) / (2 * Real.pi * (k : ℝ)))) else 0) +
    η2 * q m + (if m = 0 then η2 else 0)
  have hη1_pos : 0 < η1 := by positivity
  have hη2_pos : 0 < η2 := by positivity
  have hη1_le : η1 ≤ (k : ℝ) ^ 2 := by
    have h1c : η1_c ≤ 1 := by rw [hη1_c_eq]; exact (min_le_right _ _).trans (by nlinarith only [hε, hε_le])
    nlinarith only [h1c, sq_nonneg (k : ℝ)]
  have hSc_add_η1 : (∑ l ∈ Finset.range (L + 1), |c l|) + η1 ≤ 20001 * (k : ℝ) ^ 2 := by linarith only [hSc_ub, hη1_le]
  have hgb_nn : ∀ r : ℝ, 0 ≤ g_b r := fun r => (fourier_bumpPsi_real_nonneg ε hε (r : ℂ)).2
  obtain ⟨hs_h, htail_h, h_in, h_out⟩ := hhank k L M (by omega) hM1 hMk hL_eq.le c
  obtain ⟨hs_h1, htail_h1, h_in1, h_out1⟩ := hhank k L M (by omega) hM1 hMk hL_eq.le
    (fun l => if l = 0 then η1 else 0)
  dsimp only at hs_h htail_h h_in h_out hs_h1 htail_h1 h_in1 h_out1
  rw [← hK_eq] at htail_h htail_h1
  have hSc1 : ∑ l ∈ Finset.range (L + 1), |(if l = 0 then η1 else 0)| = η1 := by
    rw [Finset.sum_eq_single 0]; · simp [abs_of_pos hη1_pos]
    · intro l _ hl; simp [hl]
    · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
  have h1_eq : ∀ t : ℝ, (𝓕 (bumpPsi ε hε) ((t / (2 * Real.pi * (k : ℝ)) : ℝ) : ℂ)).re *
      (∑ l ∈ Finset.range (L + 1), (if l = 0 then η1 else 0) * besselJ0 ((l : ℝ) / (k : ℝ) ^ 2 * t)) =
      η1 * g_b (t / (2 * Real.pi * (k : ℝ))) := fun t => by
    dsimp [g_b]; rw [Finset.sum_eq_single 0]; · simp [show besselJ0 0 = 1 by unfold besselJ0; simp]; ring
    · intro l _ hl; simp [hl]
    · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
  have hf1_eq : ∀ θ : ℝ, 4 * Real.pi * (k : ℝ) ^ 2 *
      (∑ l ∈ Finset.range (L + 1), (if l = 0 then η1 else 0) * circleAvgPsi ε hε ((l : ℝ) / (k : ℝ)) ((θ * (k : ℝ) : ℝ) : ℂ)) =
      4 * Real.pi * (k : ℝ) ^ 2 * η1 * (bumpPsi ε hε ((θ * (k : ℝ) : ℝ) : ℂ)).re := fun θ => by
    rw [Finset.sum_eq_single 0]
    · simp only [↓reduceIte, Nat.cast_zero, zero_div]
      have hc0 : circleAvgPsi ε hε 0 ((θ * (k : ℝ) : ℝ) : ℂ) = (bumpPsi ε hε ((θ * (k : ℝ) : ℝ) : ℂ)).re := by
        unfold circleAvgPsi; simp only [Complex.ofReal_zero, zero_mul, sub_zero, intervalIntegral.integral_const, smul_eq_mul]; field_simp
      rw [hc0]; ring
    · intro l _ hl; simp [hl]
    · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
  -- 1) b' has finite support hence Summable (|b' m|)
  have hb'_supp : ∀ m > max K k', b' m = 0 := fun m hm => by
    dsimp [b']; simp [show ¬ m ≤ K by omega, hq_supp m (by omega), show m ≠ 0 by omega]
  have hb'_sum : Summable (fun m : ℕ => |b' m|) :=
    summable_of_ne_finset_zero (s := Finset.range (max K k' + 1)) fun m hm => by
      simp [hb'_supp m (by simp only [Finset.mem_range, not_lt] at hm; omega)]
  -- 2) b' m ≤ 0 for all m > k'
  have hb'_neg : ∀ m > k', b' m ≤ 0 := fun m hm => by
    have hm0 : m ≠ 0 := by omega
    dsimp [b']; rw [hq_supp m hm, mul_zero, add_zero, ite_eq_right hm0, add_zero]
    split_ifs with hmK
    · exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (dcp_C_b'_neg h0 h1 hrec hε hCin_p hη1_c_pos rfl hk1000 hM1 hL_eq hk'_ge hk_η1 hK_le_r hM2_bd hSc_ub hFc_neg hgb_nn hm hmK)
    · exact le_refl 0
  -- Helper: F b' (cos θ) decomposition and uniform tail bound
  have hFb'_eq : ∀ θ : ℝ,
      F b' (Real.cos θ) =
        (∑' m : ℕ, (2 * (m : ℝ) + 1) * h_fn ((m : ℝ) + 1 / 2) * P m (Real.cos θ)) -
        (∑' m : ℕ, (2 * (m : ℝ) + 1) * (η1 * g_b (((m : ℝ) + 1 / 2) / (2 * Real.pi * (k : ℝ)))) * P m (Real.cos θ)) -
        ((∑' m : ℕ, if m ≤ K then 0 else (2 * (m : ℝ) + 1) * h_fn ((m : ℝ) + 1 / 2) * P m (Real.cos θ)) -
         (∑' m : ℕ, if m ≤ K then 0 else (2 * (m : ℝ) + 1) * (η1 * g_b (((m : ℝ) + 1 / 2) / (2 * Real.pi * (k : ℝ)))) * P m (Real.cos θ))) +
        η2 * (∑' m : ℕ, q m * P m (Real.cos θ)) + η2 := fun θ => by
    have hPm_bd : ∀ m, |P m (Real.cos θ)| ≤ 1 := fun m =>
      leg_abs_le_one h0 h1 hrec m ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
    have hsA : Summable (fun m : ℕ => (2 * (m : ℝ) + 1) * h_fn ((m : ℝ) + 1 / 2) * P m (Real.cos θ)) :=
      hs_h.of_norm_bounded fun m => by rw [Real.norm_eq_abs, abs_mul]; exact (mul_le_mul_of_nonneg_left (hPm_bd m) (abs_nonneg _)).trans_eq (mul_one _)
    have hsB : Summable (fun m : ℕ => (2 * (m : ℝ) + 1) * (η1 * g_b (((m : ℝ) + 1 / 2) / (2 * Real.pi * (k : ℝ)))) * P m (Real.cos θ)) :=
      hs_h1.of_norm_bounded fun m => by
        rw [Real.norm_eq_abs, abs_mul, ← h1_eq]
        exact (mul_le_mul_of_nonneg_left (hPm_bd m) (abs_nonneg _)).trans_eq (mul_one _)
    have hsAt : Summable (fun m : ℕ => if m ≤ K then 0 else (2 * (m : ℝ) + 1) * h_fn ((m : ℝ) + 1 / 2) * P m (Real.cos θ)) :=
      hs_h.of_norm_bounded fun m => by
        by_cases hmK : m ≤ K
        · rw [ite_eq_left hmK, norm_zero]; exact abs_nonneg _
        · rw [ite_eq_right hmK, Real.norm_eq_abs, abs_mul]
          exact (mul_le_mul_of_nonneg_left (hPm_bd m) (abs_nonneg _)).trans_eq (mul_one _)
    have hsBt : Summable (fun m : ℕ => if m ≤ K then 0 else (2 * (m : ℝ) + 1) * (η1 * g_b (((m : ℝ) + 1 / 2) / (2 * Real.pi * (k : ℝ)))) * P m (Real.cos θ)) :=
      hs_h1.of_norm_bounded fun m => by
        by_cases hmK : m ≤ K
        · rw [ite_eq_left hmK, norm_zero]; exact abs_nonneg _
        · rw [ite_eq_right hmK, Real.norm_eq_abs, abs_mul]
          have h := (mul_le_mul_of_nonneg_left (hPm_bd m) (abs_nonneg ((2 * (m : ℝ) + 1) * (η1 * g_b (((m : ℝ) + 1 / 2) / (2 * Real.pi * (k : ℝ))))))).trans_eq (mul_one _)
          exact h.trans_eq (congrArg (fun z => |(2 * (m : ℝ) + 1) * z|) (h1_eq ((m : ℝ) + 1 / 2)).symm)
    have hsQ : Summable (fun m : ℕ => η2 * (q m * P m (Real.cos θ))) :=
      (hF_eval q (Real.cos θ) ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩ hq_sum).mul_left η2
    have hsD : Summable (fun m : ℕ => (if m = 0 then η2 else 0) * P m (Real.cos θ)) :=
      summable_of_ne_finset_zero (s := {0}) fun m hm => by simp [Finset.mem_singleton.not.1 hm]
    dsimp [F, b']
    have hpt : (fun m : ℕ => ((if m ≤ K then (2 * (m : ℝ) + 1) * (h_fn ((m : ℝ) + 1 / 2) -
          η1 * g_b (((m : ℝ) + 1 / 2) / (2 * Real.pi * (k : ℝ)))) else 0) + η2 * q m + (if m = 0 then η2 else 0)) * P m (Real.cos θ)) =
        fun m : ℕ => ((2 * (m : ℝ) + 1) * h_fn ((m : ℝ) + 1 / 2) * P m (Real.cos θ) -
          (2 * (m : ℝ) + 1) * (η1 * g_b (((m : ℝ) + 1 / 2) / (2 * Real.pi * (k : ℝ)))) * P m (Real.cos θ)) -
          ((if m ≤ K then 0 else (2 * (m : ℝ) + 1) * h_fn ((m : ℝ) + 1 / 2) * P m (Real.cos θ)) -
          (if m ≤ K then 0 else (2 * (m : ℝ) + 1) * (η1 * g_b (((m : ℝ) + 1 / 2) / (2 * Real.pi * (k : ℝ)))) * P m (Real.cos θ))) +
          η2 * (q m * P m (Real.cos θ)) + (if m = 0 then η2 else 0) * P m (Real.cos θ) := funext fun (m : ℕ) => by split_ifs <;> ring
    rw [hpt, (((hsA.sub hsB).sub (hsAt.sub hsBt)).add hsQ).tsum_add hsD,
      ((hsA.sub hsB).sub (hsAt.sub hsBt)).tsum_add hsQ,
      (hsA.sub hsB).tsum_sub (hsAt.sub hsBt), hsA.tsum_sub hsB, hsAt.tsum_sub hsBt, tsum_mul_left,
      tsum_eq_single (f := fun m : ℕ => (if m = 0 then η2 else 0) * P m (Real.cos θ)) 0 (fun m hm => by simp [hm])]
    simp [h0]
  have htail_bd : ∀ θ : ℝ,
      |(∑' m : ℕ, if m ≤ K then 0 else (2 * (m : ℝ) + 1) * h_fn ((m : ℝ) + 1 / 2) * P m (Real.cos θ)) -
       (∑' m : ℕ, if m ≤ K then 0 else (2 * (m : ℝ) + 1) * (η1 * g_b (((m : ℝ) + 1 / 2) / (2 * Real.pi * (k : ℝ)))) * P m (Real.cos θ))| ≤
      20001 * (k : ℝ) ^ 2 * C_tail * (k : ℝ) ^ (-(50 : ℝ)) := fun θ => by
    have hPm_bd : ∀ m, |P m (Real.cos θ)| ≤ 1 := fun m =>
      leg_abs_le_one h0 h1 hrec m ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
    have ht1 : |∑' m : ℕ, if m ≤ K then 0 else (2 * (m : ℝ) + 1) * h_fn ((m : ℝ) + 1 / 2) * P m (Real.cos θ)| ≤
        (∑ l ∈ Finset.range (L + 1), |c l|) * C_tail * (k : ℝ) ^ (-(50 : ℝ)) := by
      have hs1 : Summable (fun m : ℕ => if m ≤ K then 0 else |(2 * (m : ℝ) + 1) * h_fn ((m : ℝ) + 1 / 2)|) :=
        hs_h.of_nonneg_of_le (fun m => by split_ifs <;> positivity) (fun m => by split_ifs <;> [exact abs_nonneg _; exact le_refl _])
      have hbd1 : ∀ m : ℕ, ‖if m ≤ K then (0 : ℝ) else (2 * (m : ℝ) + 1) * h_fn ((m : ℝ) + 1 / 2) * P m (Real.cos θ)‖ ≤
          if m ≤ K then 0 else |(2 * (m : ℝ) + 1) * h_fn ((m : ℝ) + 1 / 2)| := fun m => by
        split_ifs
        · simp
        · rw [Real.norm_eq_abs, abs_mul]; exact (mul_le_mul_of_nonneg_left (hPm_bd m) (abs_nonneg _)).trans_eq (mul_one _)
      have hso := hs1.of_norm_bounded hbd1
      rw [← Real.norm_eq_abs]
      exact (norm_tsum_le_tsum_norm hso.norm).trans ((Summable.tsum_le_tsum hbd1 hso.norm hs1).trans htail_h)
    have ht2 : |∑' m : ℕ, if m ≤ K then 0 else (2 * (m : ℝ) + 1) * (η1 * g_b (((m : ℝ) + 1 / 2) / (2 * Real.pi * (k : ℝ)))) * P m (Real.cos θ)| ≤
        η1 * C_tail * (k : ℝ) ^ (-(50 : ℝ)) := by
      have hs2 : Summable (fun m : ℕ => if m ≤ K then 0 else |(2 * (m : ℝ) + 1) * (η1 * g_b (((m : ℝ) + 1 / 2) / (2 * Real.pi * (k : ℝ))))|) :=
        hs_h1.of_nonneg_of_le (fun m => by split_ifs <;> positivity)
          (fun m => by
            by_cases hmK : m ≤ K
            · simp only [hmK, ↓reduceIte]; exact abs_nonneg _
            · simp only [hmK, ↓reduceIte]; dsimp only [g_b]; rw [← h1_eq])
      have hbd2 : ∀ m : ℕ, ‖if m ≤ K then (0 : ℝ) else (2 * (m : ℝ) + 1) * (η1 * g_b (((m : ℝ) + 1 / 2) / (2 * Real.pi * (k : ℝ)))) * P m (Real.cos θ)‖ ≤
          if m ≤ K then 0 else |(2 * (m : ℝ) + 1) * (η1 * g_b (((m : ℝ) + 1 / 2) / (2 * Real.pi * (k : ℝ))))| := fun m => by
        split_ifs
        · simp
        · rw [Real.norm_eq_abs, abs_mul]; exact (mul_le_mul_of_nonneg_left (hPm_bd m) (abs_nonneg _)).trans_eq (mul_one _)
      have hso := hs2.of_norm_bounded hbd2
      have htail_h1' : (∑' m : ℕ, if m ≤ K then 0 else |(2 * (m : ℝ) + 1) * (η1 * g_b (((m : ℝ) + 1 / 2) / (2 * Real.pi * (k : ℝ))))|) ≤
          η1 * C_tail * (k : ℝ) ^ (-(50 : ℝ)) := by
        rw [hSc1] at htail_h1
        exact (tsum_congr fun m => by
          by_cases hmK : m ≤ K
          · simp [hmK]
          · simp only [hmK, ↓reduceIte]; dsimp only [g_b]; rw [← h1_eq]).trans_le htail_h1
      rw [← Real.norm_eq_abs]
      exact (norm_tsum_le_tsum_norm hso.norm).trans ((Summable.tsum_le_tsum hbd2 hso.norm hs2).trans htail_h1')
    have hsub := abs_sub
      (∑' m : ℕ, if m ≤ K then 0 else (2 * (m : ℝ) + 1) * h_fn ((m : ℝ) + 1 / 2) * P m (Real.cos θ))
      (∑' m : ℕ, if m ≤ K then 0 else (2 * (m : ℝ) + 1) * (η1 * g_b (((m : ℝ) + 1 / 2) / (2 * Real.pi * (k : ℝ)))) * P m (Real.cos θ))
    calc _ ≤ ((∑ l ∈ Finset.range (L + 1), |c l|) + η1) * (C_tail * (k : ℝ) ^ (-(50 : ℝ))) := by
          linarith only [hsub, ht1, ht2,
            show ((∑ l ∈ Finset.range (L + 1), |c l|) + η1) * (C_tail * (k : ℝ) ^ (-(50 : ℝ))) =
              (∑ l ∈ Finset.range (L + 1), |c l|) * C_tail * (k : ℝ) ^ (-(50 : ℝ)) +
              η1 * C_tail * (k : ℝ) ^ (-(50 : ℝ)) by ring]
      _ ≤ (20001 * (k : ℝ) ^ 2) * (C_tail * (k : ℝ) ^ (-(50 : ℝ))) :=
          mul_le_mul_of_nonneg_right hSc_add_η1 (mul_nonneg hCtail_p.le (Real.rpow_nonneg hkpos.le _))
      _ = _ := by ring
  -- Key lower bound on f_val(θ) - f_val1(θ) for θ ∈ [0, ε/k]
  have hf_diff_lb : ∀ θ ∈ Set.Icc (0 : ℝ) (ε / (k : ℝ)),
      (1 - 3 * ε) * 4 * (k : ℝ) ^ 4 ≤
        4 * Real.pi * (k : ℝ) ^ 2 * ∑ l ∈ Finset.range (L + 1), c l * circleAvgPsi ε hε ((l : ℝ) / (k : ℝ)) ((θ * (k : ℝ) : ℝ) : ℂ) -
        4 * Real.pi * (k : ℝ) ^ 2 * η1 * (bumpPsi ε hε ((θ * (k : ℝ) : ℝ) : ℂ)).re := fun θ hθ =>
    dcp_C_f_diff_lb hε hε_le hΨ₀_pos hψ_bd hk1000 hM1 hL_eq hN_head hrad_k ha1_head (fun _ => rfl) hc_nn hη1_pos
      (mul_le_mul_of_nonneg_right (by rw [hη1_c_eq]; exact min_le_left _ _) (sq_nonneg _)) hθ
  -- Helper: inner error upper bound in terms of θ
  have hinner_err_bd : ∀ θ ∈ Set.Icc (0 : ℝ) θ₀,
      |(∑' m : ℕ, (2 * (m : ℝ) + 1) * h_fn ((m : ℝ) + 1 / 2) * P m (Real.cos θ)) -
       4 * Real.pi * (k : ℝ) ^ 2 * ∑ l ∈ Finset.range (L + 1), c l * circleAvgPsi ε hε ((l : ℝ) / (k : ℝ)) ((θ * (k : ℝ) : ℝ) : ℂ)| +
      |(∑' m : ℕ, (2 * (m : ℝ) + 1) * (η1 * g_b (((m : ℝ) + 1 / 2) / (2 * Real.pi * (k : ℝ)))) * P m (Real.cos θ)) -
       4 * Real.pi * (k : ℝ) ^ 2 * η1 * (bumpPsi ε hε ((θ * (k : ℝ) : ℝ) : ℂ)).re| +
      |(∑' m : ℕ, if m ≤ K then 0 else (2 * (m : ℝ) + 1) * h_fn ((m : ℝ) + 1 / 2) * P m (Real.cos θ)) -
       (∑' m : ℕ, if m ≤ K then 0 else (2 * (m : ℝ) + 1) * (η1 * g_b (((m : ℝ) + 1 / 2) / (2 * Real.pi * (k : ℝ)))) * P m (Real.cos θ))| ≤
      20001 * (k : ℝ) ^ 2 * (C_in * (k : ℝ) ^ 3 * θ ^ 2 + C_in * ((M : ℝ) + 1) ^ 2 * (k : ℝ) ^ ((131 : ℝ) / 100) +
        2 * C_tail * (k : ℝ) ^ (-(50 : ℝ))) := fun θ hθ => by
    have hin1 : |(∑' m : ℕ, (2 * (m : ℝ) + 1) * h_fn ((m : ℝ) + 1 / 2) * P m (Real.cos θ)) -
        4 * Real.pi * (k : ℝ) ^ 2 * ∑ l ∈ Finset.range (L + 1), c l * circleAvgPsi ε hε ((l : ℝ) / (k : ℝ)) ((θ * (k : ℝ) : ℝ) : ℂ)| ≤
        (∑ l ∈ Finset.range (L + 1), |c l|) * (C_in * (k : ℝ) ^ 3 * θ ^ 2 + C_in * (M : ℝ) ^ 2 * (k : ℝ) ^ ((131 : ℝ) / 100) + C_tail * (k : ℝ) ^ (-(50 : ℝ))) :=
      h_in θ hθ
    have hin2 := h_in1 θ hθ
    rw [hSc1, hf1_eq θ] at hin2
    have hin2' : |(∑' m : ℕ, (2 * (m : ℝ) + 1) * (η1 * g_b (((m : ℝ) + 1 / 2) / (2 * Real.pi * (k : ℝ)))) * P m (Real.cos θ)) -
        4 * Real.pi * (k : ℝ) ^ 2 * η1 * (bumpPsi ε hε ((θ * (k : ℝ) : ℝ) : ℂ)).re| ≤
        η1 * (C_in * (k : ℝ) ^ 3 * θ ^ 2 + C_in * (M : ℝ) ^ 2 * (k : ℝ) ^ ((131 : ℝ) / 100) + C_tail * (k : ℝ) ^ (-(50 : ℝ))) :=
      (le_of_eq (congrArg (fun x => |x - _|) (tsum_congr fun (m : ℕ) =>
        congrArg (fun z => (2 * (m : ℝ) + 1) * z * P m (Real.cos θ)) (h1_eq ((m : ℝ) + 1 / 2)).symm))).trans hin2
    have hM2s : (M : ℝ) ^ 2 ≤ ((M : ℝ) + 1) ^ 2 := by nlinarith only [Nat.cast_nonneg (α := ℝ) M]
    have hcomb := mul_le_mul hSc_add_η1 (by
        have hCin_t := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM2s hCin_p.le) (Real.rpow_nonneg hkpos.le ((131 : ℝ) / 100))
        linarith only [hCin_t] :
        C_in * (k : ℝ) ^ 3 * θ ^ 2 + C_in * (M : ℝ) ^ 2 * (k : ℝ) ^ ((131 : ℝ) / 100) + C_tail * (k : ℝ) ^ (-(50 : ℝ)) ≤
        C_in * (k : ℝ) ^ 3 * θ ^ 2 + C_in * ((M : ℝ) + 1) ^ 2 * (k : ℝ) ^ ((131 : ℝ) / 100) + C_tail * (k : ℝ) ^ (-(50 : ℝ)))
      (by positivity) (by positivity)
    have hht := htail_bd θ
    linarith only [hin1, hin2', hht, hcomb,
      show (∑ l ∈ Finset.range (L + 1), |c l|) * (C_in * (k : ℝ) ^ 3 * θ ^ 2 + C_in * (M : ℝ) ^ 2 * (k : ℝ) ^ ((131 : ℝ) / 100) + C_tail * (k : ℝ) ^ (-(50 : ℝ))) +
        η1 * (C_in * (k : ℝ) ^ 3 * θ ^ 2 + C_in * (M : ℝ) ^ 2 * (k : ℝ) ^ ((131 : ℝ) / 100) + C_tail * (k : ℝ) ^ (-(50 : ℝ))) =
        ((∑ l ∈ Finset.range (L + 1), |c l|) + η1) * (C_in * (k : ℝ) ^ 3 * θ ^ 2 + C_in * (M : ℝ) ^ 2 * (k : ℝ) ^ ((131 : ℝ) / 100) + C_tail * (k : ℝ) ^ (-(50 : ℝ))) by ring,
      show 20001 * (k : ℝ) ^ 2 * (C_in * (k : ℝ) ^ 3 * θ ^ 2 + C_in * ((M : ℝ) + 1) ^ 2 * (k : ℝ) ^ ((131 : ℝ) / 100) + C_tail * (k : ℝ) ^ (-(50 : ℝ))) +
        20001 * (k : ℝ) ^ 2 * C_tail * (k : ℝ) ^ (-(50 : ℝ)) =
        20001 * (k : ℝ) ^ 2 * (C_in * (k : ℝ) ^ 3 * θ ^ 2 + C_in * ((M : ℝ) + 1) ^ 2 * (k : ℝ) ^ ((131 : ℝ) / 100) + 2 * C_tail * (k : ℝ) ^ (-(50 : ℝ))) by ring]
  -- Helper: Term 2 and Term 3 are ≤ (η2_c / 10^6) * k^3.55 everywhere!
  have hM2' : ((M : ℝ) + 1) ^ 2 ≤ (η2_c / (10 ^ 12 * (C_in + 1))) * (k : ℝ) ^ ((1 : ℝ) / 5) :=
    hM2_bd.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (min_le_right _ _) (by positivity : 0 ≤ 10 ^ 12 * (C_in + 1)))
      (Real.rpow_nonneg hkpos.le _))
  have hT23 : 20001 * (k : ℝ) ^ 2 * (C_in * ((M : ℝ) + 1) ^ 2 * (k : ℝ) ^ ((131 : ℝ) / 100) + 2 * C_tail * (k : ℝ) ^ (-(50 : ℝ))) ≤
      (η2_c / 10 ^ 6) * (k : ℝ) ^ ((355 : ℝ) / 100) :=
    dcp_C_T23 hCin_p hCout_p hCtail_p hη2_c_pos hk1000 hM2' hM50_bd
  -- 3) F b' u ≥ 0 for ALL u ∈ [-1, 1]
  have hb'_nn : ∀ u ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ F b' u := fun u hu => by
    let θ : ℝ := Real.arccos u
    have hθ_nn : 0 ≤ θ := Real.arccos_nonneg u
    have hθ_pi : θ ≤ Real.pi := Real.arccos_le_pi u
    have hcos : Real.cos θ = u := Real.cos_arccos hu.1 hu.2
    rw [← hcos, hFb'_eq θ]
    have hM2' : ((M : ℝ) + 1) ^ 2 ≤ (η2_c / (10 ^ 12 * (C_in + 1))) * (k : ℝ) ^ ((1 : ℝ) / 5) := hM2'
    exact dcp_C_b'_nn_regimes hε hε_le hCin_p hCout_p hCtail_p hη1_pos hη2_c_pos hη2_c_eq rfl
      hk1000 hk_le_k' hk_big hk'_le2k hM2' hM50_bd hSc_add_η1 hθ0_le_q hT23 hθ_nn hθ_pi
      (hq_nn θ ⟨hθ_nn, hθ_pi⟩) (fun h => hq_lo θ ⟨hθ_nn, h⟩) (fun h1 h2 => hq_mid θ ⟨h1, h2⟩)
      (fun h => hf_diff_lb θ ⟨hθ_nn, h⟩)
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun l _ => mul_nonneg (hc_nn l) (circleAvgPsi_nonneg _ _ _ _)))
      (fun h => by
        have hz := bumpPsi_zero_of_le ε hε (x := ((θ * (k : ℝ) : ℝ) : ℂ)) (by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact h.le)
        rw [hz]; simp)
      (fun h => hinner_err_bd θ ⟨hθ_nn, h⟩)
      (fun h => h_out θ ⟨h, hθ_pi⟩)
      (fun h => by
        have ho := h_out1 θ ⟨h, hθ_pi⟩; rw [hSc1] at ho
        exact (le_of_eq (congrArg abs (tsum_congr fun (m : ℕ) =>
          congrArg (fun z => (2 * (m : ℝ) + 1) * z * P m (Real.cos θ)) (h1_eq ((m : ℝ) + 1 / 2)).symm))).trans ho)
      (htail_bd θ)
  -- 4) F b' 1 ≥ (1 - 4ε) * 4 k^4
  have hFb'_1 : (1 - 4 * ε) * 4 * (k : ℝ) ^ 4 ≤ F b' 1 := by
    have hFb'_cos0 := hFb'_eq 0
    rw [Real.cos_zero] at hFb'_cos0
    have hf_lb := hf_diff_lb 0 ⟨le_refl 0, div_nonneg hε.le hkpos.le⟩
    have herr := hinner_err_bd 0 ⟨le_refl 0, Real.rpow_nonneg hkpos.le _⟩
    simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_add] at herr
    have h355 : (k : ℝ) ^ ((355 : ℝ) / 100) ≤ (k : ℝ) ^ 4 := by
      rw [← Real.rpow_natCast (k : ℝ) 4]; exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hk1000r]) (by norm_num)
    have hq_ge0 : 0 ≤ η2 * ∑' m : ℕ, q m * P m (Real.cos 0) := mul_nonneg hη2_pos.le (hq_nn 0 ⟨le_refl 0, Real.pi_pos.le⟩)
    have hη_s : (η2_c / 10 ^ 6) * (k : ℝ) ^ 4 ≤ 4 * ε * (k : ℝ) ^ 4 := by
      rw [hη2_c_eq]; nlinarith only [hε, pow_pos hkpos 4]
    have hT23' := hT23.trans (mul_le_mul_of_nonneg_left h355 (by linarith only [hη2_c_pos]))
    have h1l := neg_abs_le ((∑' m : ℕ, (2 * (m : ℝ) + 1) * h_fn ((m : ℝ) + 1 / 2) * P m (Real.cos 0)) -
      4 * Real.pi * (k : ℝ) ^ 2 * ∑ l ∈ Finset.range (L + 1), c l * circleAvgPsi ε hε ((l : ℝ) / (k : ℝ)) ((0 * (k : ℝ) : ℝ) : ℂ))
    have h2l := le_abs_self ((∑' m : ℕ, (2 * (m : ℝ) + 1) * (η1 * g_b (((m : ℝ) + 1 / 2) / (2 * Real.pi * (k : ℝ)))) * P m (Real.cos 0)) -
      4 * Real.pi * (k : ℝ) ^ 2 * η1 * (bumpPsi ε hε ((0 * (k : ℝ) : ℝ) : ℂ)).re)
    have h3l := le_abs_self ((∑' m : ℕ, if m ≤ K then 0 else (2 * (m : ℝ) + 1) * h_fn ((m : ℝ) + 1 / 2) * P m (Real.cos 0)) -
      (∑' m : ℕ, if m ≤ K then 0 else (2 * (m : ℝ) + 1) * (η1 * g_b (((m : ℝ) + 1 / 2) / (2 * Real.pi * (k : ℝ)))) * P m (Real.cos 0)))
    rw [hFb'_cos0]
    rw [Real.cos_zero] at h1l h2l h3l hq_ge0 herr
    linarith only [hf_lb, herr, hT23', hq_ge0, hη2_pos, hη_s, h1l, h2l, h3l]
  -- 5) 0 < b' 0 ≤ (1 + ε) * r
  have hη1_u : η1 ≤ (ε ^ 2 / 4) * (k : ℝ) ^ 2 := by
    dsimp [η1]; rw [hη1_c_eq]; exact mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
  obtain ⟨hb'_0_pos, hb'_0_ub⟩ := dcp_C_b0_bounds h0 h1 hrec hε hε_le hη1_pos hη2_pos hη2_c_eq rfl hη1_u
    hk1000 hMk hL_eq hCf1_p hk_cf1 ha1_s ha1_nn ha1_F1 (hFa1_ge.trans_eq ha1_F1) (fun _ => rfl) hc_nn hSc_eq hSc_lb hq_sum hq_0 hq_nn hgb_nn hg0_lip
  have hb'_0_eq : b' 0 = g_b (1 / 2 / (2 * Real.pi * (k : ℝ))) *
      ∑ l ∈ Finset.range (L + 1), (if l ≤ L then legKernelH N l * a1 l else 0) * besselJ0 ((l : ℝ) / (k : ℝ) ^ 2 * (1 / 2)) -
      η1 * g_b (1 / 2 / (2 * Real.pi * (k : ℝ))) + η2 * q 0 + η2 := by
    dsimp [b', h_fn, c]; simp
  rw [← hb'_0_eq] at hb'_0_pos hb'_0_ub
  -- 6) Conclude (1 - 16ε) * 4 k^4 ≤ D k' * r!
  have hD_ge : F b' 1 / b' 0 ≤ sSup {r : ℝ | ∃ b : ℕ → ℝ, ok b ∧ r = F b 1 / b 0 ∧ (∀ u ∈ Set.Icc (-1) 1, 0 ≤ F b u) ∧ (∀ l > k', b l ≤ 0)} :=
    le_csSup hD_bdd ⟨b', ⟨hb'_sum, hb'_0_pos⟩, rfl, hb'_nn, hb'_neg⟩
  have hr_nn : 0 ≤ r := by linarith only [hFa1_ge, ha1_F1, pow_pos hkpos 2]
  have hq_ge : (1 - 16 * ε) * 4 * (k : ℝ) ^ 4 ≤ F b' 1 / b' 0 * r := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hb'_0_pos]
    have hcoef : (1 - 16 * ε) * (1 + ε) ≤ 1 - 4 * ε := by nlinarith only [hε, hε_le]
    have h16_nn : 0 ≤ (1 - 16 * ε) * 4 * (k : ℝ) ^ 4 :=
      mul_nonneg (mul_nonneg (by linarith only [hε_le]) (by norm_num)) (pow_nonneg hkpos.le 4)
    calc (1 - 16 * ε) * 4 * (k : ℝ) ^ 4 * b' 0
        ≤ (1 - 16 * ε) * 4 * (k : ℝ) ^ 4 * ((1 + ε) * r) := mul_le_mul_of_nonneg_left hb'_0_ub h16_nn
      _ = ((1 - 16 * ε) * (1 + ε)) * 4 * (k : ℝ) ^ 4 * r := by ring
      _ ≤ (1 - 4 * ε) * 4 * (k : ℝ) ^ 4 * r :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef (by norm_num)) (pow_nonneg hkpos.le 4)) hr_nn
      _ ≤ F b' 1 * r := mul_le_mul_of_nonneg_right hFb'_1 hr_nn
  exact hq_ge.trans (mul_le_mul_of_nonneg_right hD_ge hr_nn)

private lemma dcp_C_cancel (a b c d : ℝ) (ha : a ≠ 0) :
    a * (b / (c * a) * d) = b / c * d := by
  rw [← mul_assoc, ← mul_div_assoc, mul_comm a b, mul_div_mul_right _ _ ha]

private lemma dcp_C_Ck_ub {P : ℕ → ℝ → ℝ} (h0 : ∀ t, P 0 t = 1) (h1 : ∀ t, P 1 t = t)
    (hrec : ∀ (l : ℕ) (t : ℝ), ((l : ℝ) + 2) * P (l + 2) t = (2 * (l : ℝ) + 3) * t * P (l + 1) t - ((l : ℝ) + 1) * P l t)
    {k : ℕ} (hk : 10 ≤ k)
    (hC_bdd : BddBelow {r : ℝ | ∃ a : ℕ → ℝ, (Summable (fun l => |a l|) ∧ 0 < a 0) ∧
      r = (∑' l, a l * P l 1) / a 0 ∧ (∀ u ∈ Set.Icc (-1) 1, 1 / (k : ℝ) ^ 2 ≤ 2 - 2 * u → ∑' l, a l * P l u ≤ 0) ∧ ∀ l, 0 ≤ a l}) :
    sInf {r : ℝ | ∃ a : ℕ → ℝ, (Summable (fun l => |a l|) ∧ 0 < a 0) ∧
      r = (∑' l, a l * P l 1) / a 0 ∧ (∀ u ∈ Set.Icc (-1) 1, 1 / (k : ℝ) ^ 2 ≤ 2 - 2 * u → ∑' l, a l * P l u ≤ 0) ∧ ∀ l, 0 ≤ a l} ≤
      10000 * (k : ℝ) ^ 2 := by
  obtain ⟨hs, hnn, hg0, hg1, hgle⟩ := poisson_guard_bounds h0 h1 hrec hk
  have hg0_pos : (0 : ℝ) < (2 * ((0 : ℕ) : ℝ) + 1) * ((1 - 1 / (50 * (k : ℝ))) ^ 0 - 1 / 2 * (1 - 1 / (k : ℝ)) ^ 0) := by
    norm_num
  refine (csInf_le hC_bdd ⟨_, ⟨hs, hg0_pos⟩, rfl, fun u hu hgap => ?_, hnn⟩).trans ?_
  · have hpos1 : 0 < 1 - u := by linarith only [hgap, show (0 : ℝ) < 1 / (k : ℝ) ^ 2 by positivity]
    have hneg : 0 ≤ 1 / (100 * (k : ℝ) * (1 - u) * Real.sqrt (1 - u)) :=
      div_nonneg zero_le_one (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg k)) hpos1.le) (Real.sqrt_nonneg _))
    linarith only [hgle u hu hgap, hneg]
  · have hden : (2 * ((0 : ℕ) : ℝ) + 1) * ((1 - 1 / (50 * (k : ℝ))) ^ 0 - 1 / 2 * (1 - 1 / (k : ℝ)) ^ 0) = 1 / 2 := by
      norm_num
    rw [hden]; linarith only [hg1]

private lemma dcp_C_finish_dir {S : Set ℝ} {k : ℕ} {dk target : ℝ}
    (hkpos : (0 : ℝ) < (k : ℝ)) (hdk_pos : 0 < dk) (hS_ne : S.Nonempty)
    (hCk_ub : sInf S ≤ 10000 * (k : ℝ) ^ 2)
    (hmain : ∀ r ∈ S, r ≤ 20000 * (k : ℝ) ^ 2 → target ≤ dk * r) :
    target ≤ dk * sInf S := by
  by_contra hlt; push Not at hlt
  let α : ℝ := min ((k : ℝ) ^ 2) ((target - dk * sInf S) / (2 * dk))
  have hα_pos : 0 < α := lt_min (pow_pos hkpos 2) (div_pos (by linarith only [hlt]) (mul_pos (by norm_num) hdk_pos))
  obtain ⟨r, hrmem, hrlt⟩ := exists_lt_of_csInf_lt hS_ne (show sInf S < sInf S + α by linarith only [hα_pos])
  have hα_k2 : α ≤ (k : ℝ) ^ 2 := min_le_left _ _
  have hα_d : α ≤ (target - dk * sInf S) / (2 * dk) := min_le_right _ _
  have hma := hmain r hrmem (by linarith only [hCk_ub, hrlt, hα_k2, sq_nonneg (k : ℝ)])
  have hα_le : dk * α ≤ (target - dk * sInf S) / 2 := by
    have hm := mul_le_mul_of_nonneg_left hα_d hdk_pos.le
    rw [show dk * ((target - dk * sInf S) / (2 * dk)) = (target - dk * sInf S) / 2 by field_simp [hdk_pos.ne']] at hm
    exact hm
  have hmul_lt := mul_lt_mul_of_pos_left hrlt hdk_pos
  linarith only [hma, hα_le, hmul_lt, hlt]

private lemma dcp_C_N_bounds {ε : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 1 / 40000)
    {k : ℕ} (hk1000 : 1000 ≤ k) (hk_big : 10 ^ 12 / ε ^ 4 ≤ (k : ℝ))
    (hlg1 : Real.log (k : ℝ) ^ 1 ≤ ε / 10000 * (k : ℝ) ^ ((1 : ℝ) / 100)) :
    let N : ℕ := Nat.ceil (4000 * (k : ℝ) ^ 2 * Real.log (k : ℝ) / ε ^ 2)
    let M : ℕ := Nat.ceil (600 * Real.log (k : ℝ) / ε)
    let L : ℕ := M * k
    let K : ℕ := k * Nat.ceil ((k : ℝ) ^ ((1 : ℝ) / 100))
    1 ≤ M ∧ (M : ℝ) + 1 ≤ 2000 * Real.log (k : ℝ) / ε ∧ M ≤ k ∧
    4000 * (k : ℝ) ^ 2 * Real.log (k : ℝ) / ε ^ 2 ≤ (N : ℝ) ∧
    (N : ℝ) + 1 ≤ (k : ℝ) ^ 5 ∧ L ≤ N ∧
    (∀ l, L < l → l ≤ N → legKernelH N l ≤ (k : ℝ) ^ (-(40 : ℝ))) ∧
    (∀ l ≤ Nat.ceil (2 * ε * (k : ℝ)), 1 - legKernelH N l ≤ ε / 2) ∧
    (K : ℝ) ≤ 2 * (k : ℝ) ^ ((101 : ℝ) / 100) := by
  intro N M L K
  have hk1000r : (1000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1000
  have hkpos : (0 : ℝ) < (k : ℝ) := by linarith only [hk1000r]
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (k : ℝ) := by
    have : Real.exp 1 ≤ (k : ℝ) := by linarith only [Real.exp_one_lt_d9, hk1000r]
    exact (Real.le_log_iff_exp_le hkpos).2 this
  have hM1 : 1 ≤ M := Nat.ceil_pos.2 (by positivity)
  have hM_le : (M : ℝ) ≤ 1000 * Real.log (k : ℝ) / ε := by
    have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ 600 * Real.log (k : ℝ) / ε)
    have h1 : (1 : ℝ) ≤ 400 * Real.log (k : ℝ) / ε := by rw [le_div_iff₀ hε]; nlinarith only [hε_le, hlog_ge1]
    linarith only [hlt, h1, show 600 * Real.log (k : ℝ) / ε + 400 * Real.log (k : ℝ) / ε = 1000 * Real.log (k : ℝ) / ε by ring]
  have hM1_le : (M : ℝ) + 1 ≤ 2000 * Real.log (k : ℝ) / ε := by
    have h1 : (1 : ℝ) ≤ 1000 * Real.log (k : ℝ) / ε := by rw [le_div_iff₀ hε]; nlinarith only [hε_le, hlog_ge1]
    linarith only [hM_le, h1, show 1000 * Real.log (k : ℝ) / ε + 1000 * Real.log (k : ℝ) / ε = 2000 * Real.log (k : ℝ) / ε by ring]
  have hMk : M ≤ k := by
    have h1' : Real.log (k : ℝ) ≤ (ε / 10000) * (k : ℝ) ^ ((1 : ℝ) / 100) := by simpa using hlg1
    have hk01 : (k : ℝ) ^ ((1 : ℝ) / 100) ≤ (k : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by linarith only [hk1000r] : (1 : ℝ) ≤ k) (by norm_num : (1 : ℝ) / 100 ≤ 1)
    exact_mod_cast (hM_le.trans (by rw [div_le_iff₀ hε]; nlinarith only [h1', hk01, hε, hkpos] : 1000 * Real.log (k : ℝ) / ε ≤ (k : ℝ)))
  have hN_ge : 4000 * (k : ℝ) ^ 2 * Real.log (k : ℝ) / ε ^ 2 ≤ (N : ℝ) := Nat.le_ceil _
  have hN_le : (N : ℝ) + 1 ≤ (k : ℝ) ^ 5 := by
    have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ 4000 * (k : ℝ) ^ 2 * Real.log (k : ℝ) / ε ^ 2)
    have hlg : Real.log (k : ℝ) ≤ (k : ℝ) := (Real.log_le_sub_one_of_pos hkpos).trans (by linarith only)
    have heps : 4001 / ε ^ 2 ≤ (k : ℝ) := by
      have h1' : (4001 : ℝ) ^ 2 / ε ^ 4 ≤ (k : ℝ) := (div_le_div_of_nonneg_right (by norm_num) (by positivity)).trans hk_big
      have hsq : (4001 / ε ^ 2) ^ 2 ≤ (k : ℝ) ^ 2 := by
        rw [div_pow, show (ε ^ 2) ^ 2 = ε ^ 4 by ring]
        exact h1'.trans (by nlinarith only [hk1000r])
      nlinarith only [hsq, hkpos, show 0 ≤ 4001 / ε ^ 2 by positivity]
    have hterm : 4000 * (k : ℝ) ^ 2 * Real.log (k : ℝ) / ε ^ 2 ≤ (4000 / 4001) * (k : ℝ) ^ 4 := by
      rw [show 4000 * (k : ℝ) ^ 2 * Real.log (k : ℝ) / ε ^ 2 = (4000 / 4001) * (k : ℝ) ^ 2 * (Real.log (k : ℝ) * (4001 / ε ^ 2)) by ring]
      have h1' : Real.log (k : ℝ) * (4001 / ε ^ 2) ≤ (k : ℝ) * (k : ℝ) :=
        mul_le_mul hlg heps (by positivity) hkpos.le
      have hm := mul_le_mul_of_nonneg_left h1' (show 0 ≤ (4000 / 4001) * (k : ℝ) ^ 2 by positivity)
      linarith only [hm]
    have hk4_le : (k : ℝ) ^ 4 ≤ (k : ℝ) ^ 5 := by
      have hm := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ (k : ℝ) by linarith only [hk1000r]) (show 0 ≤ (k : ℝ) ^ 4 by positivity)
      linarith only [hm]
    have h4001 : (2 : ℝ) ≤ (1 / 4001) * (k : ℝ) ^ 4 := by
      have h4 : (1000 : ℝ) ^ 4 ≤ (k : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hk1000r 4
      linarith only [h4]
    linarith only [hlt, hterm, hk4_le, h4001, show (4000 / 4001) * (k : ℝ) ^ 4 + (1 / 4001) * (k : ℝ) ^ 4 = (k : ℝ) ^ 4 by ring]
  have hL_le_N : L ≤ N := by
    have h1' : (M : ℝ) * (k : ℝ) ≤ 4000 * (k : ℝ) ^ 2 * Real.log (k : ℝ) / ε ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have h2' : 1000 * Real.log (k : ℝ) / ε * (k : ℝ) * ε ^ 2 = 1000 * ε * (k : ℝ) * Real.log (k : ℝ) := by field_simp
      have h1m := mul_le_mul_of_nonneg_right hM_le (show 0 ≤ (k : ℝ) * ε ^ 2 by positivity)
      have h3m := mul_le_mul_of_nonneg_right (show 1000 * ε ≤ 4000 * (k : ℝ) by linarith only [hε_le, hk1000r]) (mul_nonneg hkpos.le (by linarith only [hlog_ge1]))
      linarith only [h1m, h2', h3m]
    exact_mod_cast (show (L : ℝ) = (M : ℝ) * (k : ℝ) by dsimp [L]; push_cast; rfl).le.trans (h1'.trans hN_ge)
  have hN_tail : ∀ l, L < l → l ≤ N → legKernelH N l ≤ (k : ℝ) ^ (-(40 : ℝ)) := fun l hLl hlN => by
    refine ((legKernelH_bounds N l).2.2.2 hlN).2.trans ?_
    rw [Real.rpow_def_of_pos hkpos]; refine Real.exp_le_exp.2 ?_
    have hlr : (M : ℝ) * (k : ℝ) ≤ (l : ℝ) := by exact_mod_cast hLl.le
    have hMge : 600 * Real.log (k : ℝ) / ε ≤ (M : ℝ) := Nat.le_ceil _
    have hNle : (N : ℝ) + 1 ≤ 4500 * (k : ℝ) ^ 2 * Real.log (k : ℝ) / ε ^ 2 := by
      have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ 4000 * (k : ℝ) ^ 2 * Real.log (k : ℝ) / ε ^ 2)
      have h2r : (2 : ℝ) ≤ 500 * (k : ℝ) ^ 2 * Real.log (k : ℝ) / ε ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        have he2 : ε ^ 2 ≤ 1 := by nlinarith only [hε, hε_le]
        have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith only [hk1000r]
        have hkl : (1 : ℝ) ≤ (k : ℝ) ^ 2 * Real.log (k : ℝ) := by nlinarith only [hk2, hlog_ge1]
        nlinarith only [he2, hkl]
      linarith only [hlt, h2r, show 4000 * (k : ℝ) ^ 2 * Real.log (k : ℝ) / ε ^ 2 + 500 * (k : ℝ) ^ 2 * Real.log (k : ℝ) / ε ^ 2 = 4500 * (k : ℝ) ^ 2 * Real.log (k : ℝ) / ε ^ 2 by ring]
    have hdiv : 40 * Real.log (k : ℝ) ≤ (l : ℝ) ^ 2 / (2 * ((N : ℝ) + 1)) := by
      rw [le_div_iff₀ (by positivity)]
      have hl_ge : 600 * Real.log (k : ℝ) / ε * (k : ℝ) ≤ (l : ℝ) :=
        (mul_le_mul_of_nonneg_right hMge hkpos.le).trans hlr
      have hl2 : (600 * Real.log (k : ℝ) / ε * (k : ℝ)) ^ 2 ≤ (l : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hl_ge 2
      have hkey : (600 * Real.log (k : ℝ) / ε * (k : ℝ)) ^ 2 = 360000 * (Real.log (k : ℝ)) ^ 2 * (k : ℝ) ^ 2 / ε ^ 2 := by ring
      rw [hkey] at hl2
      have hbound : 40 * Real.log (k : ℝ) * (2 * (4500 * (k : ℝ) ^ 2 * Real.log (k : ℝ) / ε ^ 2)) =
          360000 * (Real.log (k : ℝ)) ^ 2 * (k : ℝ) ^ 2 / ε ^ 2 := by ring
      have hm := mul_le_mul_of_nonneg_left (show 2 * ((N : ℝ) + 1) ≤ 2 * (4500 * (k : ℝ) ^ 2 * Real.log (k : ℝ) / ε ^ 2) by linarith only [hNle])
        (show 0 ≤ 40 * Real.log (k : ℝ) by linarith only [hlog_ge1])
      linarith only [hl2, hbound, hm]
    linarith only [hdiv, show -((l : ℝ) ^ 2) / (2 * ((N : ℝ) + 1)) = -((l : ℝ) ^ 2 / (2 * ((N : ℝ) + 1))) by ring, show Real.log (k : ℝ) * (-(40 : ℝ)) = -(40 * Real.log (k : ℝ)) by ring]
  have hN_head : ∀ l ≤ Nat.ceil (2 * ε * (k : ℝ)), 1 - legKernelH N l ≤ ε / 2 := fun l hl => by
    have hlN : l ≤ N := hl.trans (by
      have h1c : (Nat.ceil (2 * ε * (k : ℝ)) : ℝ) ≤ (k : ℝ) := by
        have := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * ε * (k : ℝ)); nlinarith only [this, hε_le, hk1000r]
      exact (by exact_mod_cast h1c : Nat.ceil (2 * ε * (k : ℝ)) ≤ k).trans ((Nat.le_mul_of_pos_left k hM1).trans hL_le_N))
    have h1' := ((legKernelH_bounds N l).2.2.2 hlN).1
    have hεk : 10 ≤ ε * (k : ℝ) := by
      have hbig4 : 10 ^ 12 ≤ (k : ℝ) * ε ^ 4 := (div_le_iff₀ (by positivity)).1 hk_big
      have he2 : ε ^ 2 ≤ 1 := by nlinarith only [hε, hε_le]
      have he4 : ε ^ 4 ≤ ε := by nlinarith only [he2, hε, hε_le, sq_nonneg ε]
      have h10 : 10 ^ 12 ≤ (k : ℝ) * ε := hbig4.trans (mul_le_mul_of_nonneg_left he4 hkpos.le)
      linarith only [h10]
    have hlr : (l : ℝ) ≤ 3 * ε * (k : ℝ) := by
      have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * ε * (k : ℝ))
      exact (Nat.cast_le.2 hl).trans (by linarith only [hlt, hεk])
    have hnum : (l : ℝ) * ((l : ℝ) + 1) ≤ 10 * ε ^ 2 * (k : ℝ) ^ 2 := by nlinarith only [hlr, hεk, Nat.cast_nonneg (α := ℝ) l]
    have hden : 4000 * (k : ℝ) ^ 2 / ε ^ 2 ≤ (N : ℝ) + 1 := by
      have hlog : 4000 * (k : ℝ) ^ 2 / ε ^ 2 ≤ 4000 * (k : ℝ) ^ 2 * Real.log (k : ℝ) / ε ^ 2 :=
        div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) hlog_ge1) (sq_nonneg ε)
      linarith only [hlog, hN_ge]
    have hdiv : (l : ℝ) * ((l : ℝ) + 1) / ((N : ℝ) + 1) ≤ ε / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have hmul := mul_le_mul_of_nonneg_left hden (by positivity : 0 ≤ ε / 2)
      have hsimp : (ε / 2) * (4000 * (k : ℝ) ^ 2 / ε ^ 2) = 2000 * (k : ℝ) ^ 2 / ε := by field_simp; norm_num
      rw [hsimp] at hmul
      have h2' : 10 * ε ^ 2 * (k : ℝ) ^ 2 ≤ 2000 * (k : ℝ) ^ 2 / ε := by
        rw [le_div_iff₀ hε]
        have he3 : ε ^ 3 ≤ 1 := by nlinarith only [hε, hε_le, sq_nonneg ε]
        have hm := mul_le_mul_of_nonneg_right (show 10 * ε ^ 3 ≤ 2000 by linarith only [he3]) (sq_nonneg (k : ℝ))
        linarith only [hm]
      linarith only [hnum, h2', hmul]
    linarith only [h1', hdiv]
  have hK_le_r : (K : ℝ) ≤ 2 * (k : ℝ) ^ ((101 : ℝ) / 100) := by
    dsimp [K]; push_cast
    have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ (k : ℝ) ^ ((1 : ℝ) / 100))
    have hge1 : (1 : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / 100) := Real.one_le_rpow (by linarith only [hk1000r]) (by norm_num)
    calc (k : ℝ) * (Nat.ceil ((k : ℝ) ^ ((1 : ℝ) / 100)) : ℝ)
        ≤ (k : ℝ) * (2 * (k : ℝ) ^ ((1 : ℝ) / 100)) := mul_le_mul_of_nonneg_left (by linarith only [hlt, hge1]) hkpos.le
      _ = 2 * ((k : ℝ) ^ (1 : ℝ) * (k : ℝ) ^ ((1 : ℝ) / 100)) := by rw [Real.rpow_one]; ring
      _ = 2 * (k : ℝ) ^ ((101 : ℝ) / 100) := by rw [← Real.rpow_add hkpos]; norm_num
  exact ⟨hM1, hM1_le, hMk, hN_ge, hN_le, hL_le_N, hN_tail, hN_head, hK_le_r⟩

private lemma dcp_C_θ0_le_q {k k' : ℕ} (hkpos : (0 : ℝ) < (k : ℝ)) (hk'_pos : (0 : ℝ) < (k' : ℝ))
    (hk'_le2k : (k' : ℝ) ≤ 2 * (k : ℝ)) :
    (k : ℝ) ^ (-(85 : ℝ) / 100) ≤ 2 * (k' : ℝ) ^ (-(85 : ℝ) / 100) := by
  have h1' : (k' : ℝ) ^ ((85 : ℝ) / 100) ≤ (2 * (k : ℝ)) ^ ((85 : ℝ) / 100) :=
    Real.rpow_le_rpow hk'_pos.le hk'_le2k (by norm_num)
  have h2' : (2 * (k : ℝ)) ^ ((85 : ℝ) / 100) ≤ 2 * (k : ℝ) ^ ((85 : ℝ) / 100) := by
    rw [Real.mul_rpow (by norm_num) hkpos.le]
    have h2p : (2 : ℝ) ^ ((85 : ℝ) / 100) ≤ 2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (85 : ℝ) / 100 ≤ 1)
    exact mul_le_mul_of_nonneg_right h2p (Real.rpow_nonneg hkpos.le _)
  rw [show (-(85 : ℝ) / 100) = -((85 : ℝ) / 100) by ring, Real.rpow_neg hkpos.le, Real.rpow_neg hk'_pos.le,
    show 2 * ((k' : ℝ) ^ ((85 : ℝ) / 100))⁻¹ = 2 / (k' : ℝ) ^ ((85 : ℝ) / 100) by ring,
    inv_eq_one_div, div_le_div_iff₀ (Real.rpow_pos_of_pos hkpos _) (Real.rpow_pos_of_pos hk'_pos _)]
  linarith only [h1', h2']

private lemma dcp_C_M_pow_bd {ε a b x : ℝ} (hε : 0 < ε)
    {M k : ℕ} (hM1_le : (M : ℝ) + 1 ≤ 2000 * Real.log (k : ℝ) / ε) (n : ℕ)
    (hlg : (Real.log (k : ℝ)) ^ n ≤ a / (b * (2000 / ε) ^ n) * x) :
    ((M : ℝ) + 1) ^ n ≤ (a / b) * x := by
  have h2000 : 0 < 2000 / ε := div_pos (by norm_num) hε
  have hM_nn : 0 ≤ (M : ℝ) + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) M]
  have hMn : ((M : ℝ) + 1) ^ n ≤ (2000 / ε) ^ n * (Real.log (k : ℝ)) ^ n := by
    calc ((M : ℝ) + 1) ^ n ≤ (2000 * Real.log (k : ℝ) / ε) ^ n := pow_le_pow_left₀ hM_nn hM1_le n
      _ = (2000 / ε) ^ n * (Real.log (k : ℝ)) ^ n := by rw [show 2000 * Real.log (k : ℝ) / ε = (2000 / ε) * Real.log (k : ℝ) by ring, mul_pow]
  have hmul := mul_le_mul_of_nonneg_left hlg (pow_nonneg h2000.le n)
  exact hMn.trans (hmul.trans_eq (dcp_C_cancel ((2000 / ε) ^ n) a b x (pow_ne_zero n h2000.ne')))

/-- Lower bound direction: `(1 - 16ε) * 4 k^4 ≤ D(⌈(1+4ε)k⌉) * C(k)` eventually. -/
theorem dir_C_to_D {P : ℕ → ℝ → ℝ} (h0 : ∀ t, P 0 t = 1) (h1 : ∀ t, P 1 t = t)
    (hrec : ∀ (l : ℕ) (t : ℝ), ((l : ℝ) + 2) * P (l + 2) t = (2 * (l : ℝ) + 3) * t * P (l + 1) t - ((l : ℝ) + 1) * P l t)
    (ε : ℝ) (hε : 0 < ε) (hε_le : ε ≤ 1 / 40000) :
    let F := fun (a : ℕ → ℝ) (u : ℝ) => ∑' l, a l * P l u
    let ok := fun a : ℕ → ℝ => Summable (fun l => |a l|) ∧ 0 < a 0
    let D := fun k : ℕ => sSup {r : ℝ | ∃ a, ok a ∧ r = F a 1 / a 0 ∧
      (∀ u ∈ Set.Icc (-1) 1, 0 ≤ F a u) ∧ (∀ l > k, a l ≤ 0)}
    let C := fun k : ℕ => sInf {r : ℝ | ∃ a, ok a ∧ r = F a 1 / a 0 ∧
      (∀ u ∈ Set.Icc (-1) 1, 1 / (k : ℝ) ^ 2 ≤ 2 - 2 * u → F a u ≤ 0) ∧ (∀ l, 0 ≤ a l)}
    ∀ᶠ (k : ℕ) in Filter.atTop,
      (1 - 16 * ε) * 4 * (k : ℝ) ^ 4 ≤ D (Nat.ceil ((1 + 4 * ε) * (k : ℝ))) * C k := by
  intro F ok D C
  obtain ⟨hF_eval, hD_bdd, hD_lb, hD_mono, hC_bdd, hC_ne, hC_mono⟩ := dcp_basic_props h0 h1 hrec
  obtain ⟨C_in, C_out, C_tail, hCin_p, hCout_p, hCtail_p, hhank⟩ := hankel_unified_error h0 h1 hrec ε hε
  obtain ⟨Ψ_raw, hΨ_raw_p, hΨ_raw⟩ := (bumpPsi ε hε).decay 0 0
  let Ψ₀ : ℝ := max Ψ_raw 1
  have hΨ₀_ge1 : 1 ≤ Ψ₀ := le_max_right _ _
  have hΨ₀_pos : 0 < Ψ₀ := by positivity
  have hψ_bd : ∀ x : ℂ, (bumpPsi ε hε x).re ≤ Ψ₀ := fun x => by
    have h := hΨ_raw x; simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h
    exact (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (h.trans (le_max_left _ _)))
  let η1_c : ℝ := min (ε / (16 * Real.pi * Ψ₀)) (ε ^ 2 / 4)
  have hη1_c_pos : 0 < η1_c := lt_min (by positivity) (by positivity)
  let η2_c : ℝ := ε / 20000
  have hη2_c_pos : 0 < η2_c := by positivity
  obtain ⟨Cf1, hCf1_p, hCf1⟩ := fourier_bumpPsi_deriv_bound ε hε 1
  have hg0_lip : ∀ r : ℝ, |((𝓕 (bumpPsi ε hε) (r : ℂ)).re) - 1| ≤ Cf1 * |r| := fun r => by
    have hf1 : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => (𝓕 (bumpPsi ε hε) (s : ℂ)).re) :=
      Complex.reCLM.contDiff.comp (((𝓕 (bumpPsi ε hε)).smooth ⊤).comp Complex.ofRealCLM.contDiff)
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.univ)
      (f := fun s : ℝ => (𝓕 (bumpPsi ε hε) (s : ℂ)).re)
      (f' := deriv (fun s : ℝ => (𝓕 (bumpPsi ε hε) (s : ℂ)).re)) (C := Cf1)
      (fun x _ => (hf1.differentiable (by simp) x).hasDerivAt.hasDerivWithinAt)
      (fun x _ => by rw [Real.norm_eq_abs, ← iteratedDeriv_one]; exact hCf1 x)
      convex_univ (Set.mem_univ 0) (Set.mem_univ r)
    have hz : (𝓕 (bumpPsi ε hε) ((0 : ℝ) : ℂ)).re = 1 := by simp [fourier_bumpPsi_zero]
    rw [hz, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmv; exact hmv
  have hlog1 := eventually_log_pow_le_rpow 1 (by norm_num : (0 : ℝ) < 1 / 100) (by positivity : 0 < ε / 10000)
  have hlog2 := eventually_log_pow_le_rpow 2 (by norm_num : (0 : ℝ) < 1 / 5)
    (by positivity : 0 < (min η1_c η2_c / (10 ^ 12 * (C_in + 1) * (2000 / ε) ^ 2)))
  have hlog50 := eventually_log_pow_le_rpow 50 (by norm_num : (0 : ℝ) < 1 / 4)
    (by positivity : 0 < (η2_c / (10 ^ 12 * (C_out + C_tail + 1) * (2000 / ε) ^ 50)))
  have hrad := circleAvgPsi_sum_approx ε hε ε hε
  obtain ⟨Nsq, hNsq⟩ := Filter.eventually_atTop.1 (sq_guard_exists h0 h1 hrec)
  let hK0 : ℕ := max (max 1000 Nsq) (max (Nat.ceil (10 ^ 12 / ε ^ 4) + 1) (max (Nat.ceil (100 * Cf1 / ε) + 1) (Nat.ceil (1000 / η1_c) + 1)))
  filter_upwards [Filter.eventually_ge_atTop hK0, hlog1, hlog2, hlog50, hrad]
    with k hk hlg1 hlg2 hlg50 hrad_k
  have hk1000 : 1000 ≤ k := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hk)
  have hk_nsq : Nsq ≤ k := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hk)
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk1000r : (1000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1000
  have hk_big : 10 ^ 12 / ε ^ 4 ≤ (k : ℝ) := (Nat.le_ceil _).trans
    (by exact_mod_cast le_trans (Nat.le_succ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hk)))
  have hk_cf1 : 100 * Cf1 / ε ≤ (k : ℝ) := (Nat.le_ceil _).trans
    (by exact_mod_cast le_trans (Nat.le_succ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hk))))
  have hk_η1 : 1000 / η1_c ≤ (k : ℝ) := (Nat.le_ceil _).trans
    (by exact_mod_cast le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hk))))
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (k : ℝ) := by
    have : Real.exp 1 ≤ (k : ℝ) := by linarith [Real.exp_one_lt_d9, hk1000r]
    exact (Real.le_log_iff_exp_le hkpos).2 this
  let k' : ℕ := Nat.ceil ((1 + 4 * ε) * (k : ℝ))
  have hk_le_k' : k ≤ k' := by exact_mod_cast ((by nlinarith : (k : ℝ) ≤ (1 + 4 * ε) * (k : ℝ)).trans (Nat.le_ceil _))
  have hk'_ge : (1 + 4 * ε) * (k : ℝ) ≤ (k' : ℝ) := Nat.le_ceil _
  have hk'_le2k : (k' : ℝ) ≤ 2 * (k : ℝ) := by
    have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ (1 + 4 * ε) * (k : ℝ))
    nlinarith [hε_le, hk1000r]
  have hk'_pos : (0 : ℝ) < (k' : ℝ) := by positivity
  obtain ⟨q, hq_supp, hq_sum, hq_0, hq_1, hq_nn, hq_lo, hq_mid⟩ := hNsq k' (hk_nsq.trans hk_le_k')
  let N : ℕ := Nat.ceil (4000 * (k : ℝ) ^ 2 * Real.log (k : ℝ) / ε ^ 2)
  let M : ℕ := Nat.ceil (600 * Real.log (k : ℝ) / ε)
  let L : ℕ := M * k
  let K : ℕ := k * Nat.ceil ((k : ℝ) ^ ((1 : ℝ) / 100))
  let θ₀ : ℝ := (k : ℝ) ^ (-(85 : ℝ) / 100)
  obtain ⟨hM1, hM1_le, hMk, hN_ge, hN_le, hL_le_N, hN_tail, hN_head, hK_le_r⟩ :=
    dcp_C_N_bounds hε hε_le hk1000 hk_big hlg1
  have hM2_bd : ((M : ℝ) + 1) ^ 2 ≤ (min η1_c η2_c / (10 ^ 12 * (C_in + 1))) * (k : ℝ) ^ ((1 : ℝ) / 5) :=
    dcp_C_M_pow_bd hε hM1_le 2 hlg2
  have hM50_bd : ((M : ℝ) + 1) ^ 50 ≤ (η2_c / (10 ^ 12 * (C_out + C_tail + 1))) * (k : ℝ) ^ ((1 : ℝ) / 4) :=
    dcp_C_M_pow_bd hε hM1_le 50 hlg50
  have hθ0_le_q : θ₀ ≤ 2 * (k' : ℝ) ^ (-(85 : ℝ) / 100) := dcp_C_θ0_le_q hkpos hk'_pos hk'_le2k
  -- Main step: for every r in C(k)'s set with r ≤ 20000 * k^2, prove (1 - 16ε) * 4 k^4 ≤ D k' * r!
  have hmain_a : ∀ r ∈ {r : ℝ | ∃ a, ok a ∧ r = F a 1 / a 0 ∧
      (∀ u ∈ Set.Icc (-1) 1, 1 / (k : ℝ) ^ 2 ≤ 2 - 2 * u → F a u ≤ 0) ∧ (∀ l, 0 ≤ a l)},
      r ≤ 20000 * (k : ℝ) ^ 2 → (1 - 16 * ε) * 4 * (k : ℝ) ^ 4 ≤ D k' * r := fun r hrmem hr_ub =>
    dcp_C_main_a h0 h1 hrec hε hε_le hCin_p hCout_p hCtail_p hΨ₀_pos hψ_bd rfl hη1_c_pos rfl hη2_c_pos
      hCf1_p hg0_lip hk1000 hk_le_k' hk_big hk_cf1 hk_η1 hk'_ge hk'_le2k rfl hL_le_N rfl hM1 hMk
      hN_ge hN_le hN_tail hN_head hK_le_r hM2_bd hM50_bd hθ0_le_q hrad_k hq_supp hq_sum hq_0 hq_nn hq_lo hq_mid
      hhank (hD_bdd k') hrmem hr_ub
  -- Finish dir_C_to_D via C k ≤ 10000 * k^2 (from poisson_guard_bounds) and sInf!
  have hCk_ub : C k ≤ 10000 * (k : ℝ) ^ 2 := dcp_C_Ck_ub h0 h1 hrec (by omega : 10 ≤ k) (hC_bdd k)
  have hDk'_pos : 0 < D k' := by
    have hlb := hD_lb k'
    have hsq : (0 : ℝ) < ((↑(k' / 2) : ℝ) + 1) ^ 2 := pow_pos (by linarith only [Nat.cast_nonneg (α := ℝ) (k' / 2)]) 2
    linarith only [hlb, hsq]
  exact dcp_C_finish_dir hkpos hDk'_pos (hC_ne k (by omega)) hCk_ub hmain_a

/-- Main theorem of the entire module: `D(k) * C(k) / k^4 → 4`! -/
theorem main_limit {P : ℕ → ℝ → ℝ} (h0 : ∀ t, P 0 t = 1) (h1 : ∀ t, P 1 t = t)
    (hrec : ∀ (l : ℕ) (t : ℝ), ((l : ℝ) + 2) * P (l + 2) t = (2 * (l : ℝ) + 3) * t * P (l + 1) t - ((l : ℝ) + 1) * P l t) :
    let F := fun (a : ℕ → ℝ) (u : ℝ) => ∑' l, a l * P l u
    let ok := fun a : ℕ → ℝ => Summable (fun l => |a l|) ∧ 0 < a 0
    let D := fun k : ℕ => sSup {r : ℝ | ∃ a, ok a ∧ r = F a 1 / a 0 ∧
      (∀ u ∈ Set.Icc (-1) 1, 0 ≤ F a u) ∧ (∀ l > k, a l ≤ 0)}
    let C := fun k : ℕ => sInf {r : ℝ | ∃ a, ok a ∧ r = F a 1 / a 0 ∧
      (∀ u ∈ Set.Icc (-1) 1, 1 / (k : ℝ) ^ 2 ≤ 2 - 2 * u → F a u ≤ 0) ∧ (∀ l, 0 ≤ a l)}
    Filter.Tendsto (fun k : ℕ => D k * C k / (k : ℝ) ^ 4) Filter.atTop (nhds 4) := by
  intro F ok D C
  obtain ⟨_, _, hD_lb, hD_mono, hC_bdd, hC_ne, hC_mono⟩ := dcp_basic_props h0 h1 hrec
  rw [Metric.tendsto_atTop]
  intro δ hδ
  let ε : ℝ := min (1 / 40000) (δ / 400)
  have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε_le : ε ≤ 1 / 40000 := min_le_left _ _
  have hε_le32 : ε ≤ 1 / 32 := hε_le.trans (by norm_num)
  have hε_δ : 300 * ε < δ := by have := min_le_right (1 / 40000 : ℝ) (δ / 400); linarith only [this, hδ]
  obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.1 (dir_D_to_C h0 h1 hrec ε hε_pos hε_le32)
  obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.1 (dir_C_to_D h0 h1 hrec ε hε_pos hε_le)
  let M0 : ℕ := max (max N1 N2) (max 100 (Nat.ceil (10 / ε) + 1))
  refine ⟨Nat.ceil ((1 + 5 * ε) * (M0 : ℝ)) + 10, fun m hm => ?_⟩
  rw [Real.dist_eq]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hM0_big : 10 / ε ≤ (M0 : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hm_ge_M0 : (M0 : ℝ) ≤ (m : ℝ) := by
    have : (M0 : ℝ) ≤ (1 + 5 * ε) * (M0 : ℝ) := by nlinarith
    exact this.trans ((Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil _ ≤ m)))
  have hm_big : 10 / ε ≤ (m : ℝ) := hM0_big.trans hm_ge_M0
  have hm10 : 10 ≤ m := by
    have : (100 : ℝ) ≤ (M0 : ℝ) := by exact_mod_cast (le_trans (le_max_left _ _) (le_max_right _ _))
    exact_mod_cast (by linarith : (10 : ℝ) ≤ (m : ℝ))
  -- Upper bound
  let k_hi : ℕ := Nat.ceil ((1 + 2 * ε) * ((m : ℝ) + 1))
  have hk_hi_ge : N1 ≤ k_hi := by
    have : (m : ℝ) ≤ (k_hi : ℝ) := (by nlinarith : (m : ℝ) ≤ (1 + 2 * ε) * ((m : ℝ) + 1)).trans (Nat.le_ceil _)
    exact_mod_cast (by linarith [show (N1 : ℝ) ≤ (M0 : ℝ) by exact_mod_cast (le_trans (le_max_left _ _) (le_max_left _ _))] : (N1 : ℝ) ≤ (k_hi : ℝ))
  have hfl_ge : m ≤ Nat.floor ((k_hi : ℝ) / (1 + 2 * ε)) :=
    Nat.le_floor (by rw [le_div_iff₀' (by linarith)]; linarith [Nat.le_ceil ((1 + 2 * ε) * ((m : ℝ) + 1))])
  have hub : D m * C m / (m : ℝ) ^ 4 < 4 + δ := by
    have hstep1 := hN1 k_hi hk_hi_ge
    have hD_le : D m ≤ D k_hi := hD_mono (Nat.cast_le (α := ℝ).1 ((by nlinarith only [hε_pos, hm_pos] : (m : ℝ) ≤ (1 + 2 * ε) * ((m : ℝ) + 1)).trans (Nat.le_ceil _)))
    have hC_le : C m ≤ C (Nat.floor ((k_hi : ℝ) / (1 + 2 * ε))) := hC_mono hm10 hfl_ge
    have hC_nn : 0 ≤ C m := le_csInf (hC_ne m hm10)
      (by rintro r ⟨a, ⟨_, ha0⟩, rfl, _, hann⟩; exact div_nonneg (tsum_nonneg fun l => by rw [leg_one h0 h1 hrec, mul_one]; exact hann l) ha0.le)
    have hD_nn : 0 ≤ D m := le_trans (by positivity) (hD_lb m)
    have hprod_le : C m * D m ≤ (1 + 16 * ε) * 4 * (k_hi : ℝ) ^ 4 :=
      (mul_le_mul hC_le hD_le hD_nn (hC_nn.trans hC_le)).trans hstep1
    have hk_hi_ub : (k_hi : ℝ) ≤ (1 + 3 * ε) * (m : ℝ) := by
      have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ (1 + 2 * ε) * ((m : ℝ) + 1))
      have : 10 ≤ ε * (m : ℝ) := (div_le_iff₀' hε_pos).1 hm_big
      nlinarith
    have hfin : (1 + 16 * ε) * 4 * (1 + 3 * ε) ^ 4 < 4 + δ := by
      have hsq1 : (1 + 3 * ε) ^ 2 ≤ 1 + 7 * ε := by nlinarith only [hε_pos, hε_le]
      have h1' : (1 + 3 * ε) ^ 4 ≤ 1 + 16 * ε := by
        calc (1 + 3 * ε) ^ 4 = ((1 + 3 * ε) ^ 2) ^ 2 := by ring
          _ ≤ (1 + 7 * ε) ^ 2 := pow_le_pow_left₀ (by positivity) hsq1 2
          _ ≤ 1 + 16 * ε := by nlinarith only [hε_pos, hε_le]
      have hm := mul_le_mul_of_nonneg_left h1' (show 0 ≤ (1 + 16 * ε) * 4 by positivity)
      nlinarith only [hm, hε_pos, hε_le, hε_δ]
    rw [div_lt_iff₀ (by positivity)]
    calc D m * C m = C m * D m := mul_comm _ _
      _ ≤ (1 + 16 * ε) * 4 * (k_hi : ℝ) ^ 4 := hprod_le
      _ ≤ (1 + 16 * ε) * 4 * ((1 + 3 * ε) * (m : ℝ)) ^ 4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hk_hi_ub 4) (by positivity)
      _ = ((1 + 16 * ε) * 4 * (1 + 3 * ε) ^ 4) * (m : ℝ) ^ 4 := by ring
      _ < (4 + δ) * (m : ℝ) ^ 4 := mul_lt_mul_of_pos_right hfin (pow_pos hm_pos 4)
  -- Lower bound
  let k_lo : ℕ := Nat.floor ((m : ℝ) / (1 + 5 * ε))
  have hk_lo_ge : N2 ≤ k_lo := by
    have hm_ge : (1 + 5 * ε) * (M0 : ℝ) ≤ (m : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil _ ≤ m))
    exact le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
      (Nat.le_floor (by rw [le_div_iff₀' (by linarith)]; exact hm_ge))
  have hcl_le : Nat.ceil ((1 + 4 * ε) * (k_lo : ℝ)) ≤ m := by
    refine Nat.ceil_le.2 ?_
    have hk_le : (k_lo : ℝ) ≤ (m : ℝ) / (1 + 5 * ε) := Nat.floor_le (by positivity)
    exact (mul_le_mul_of_nonneg_left hk_le (by linarith)).trans
      (by rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith)
  have hlb : 4 - δ < D m * C m / (m : ℝ) ^ 4 := by
    have hstep2 := hN2 k_lo hk_lo_ge
    have hk_lo10 : 10 ≤ k_lo := by
      have : (100 : ℝ) ≤ (M0 : ℝ) := by exact_mod_cast (le_trans (le_max_left _ _) (le_max_right _ _))
      have hm_ge : (1 + 5 * ε) * (M0 : ℝ) ≤ (m : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil _ ≤ m))
      have : (M0 : ℝ) ≤ (k_lo : ℝ) := by exact_mod_cast Nat.le_floor (by rw [le_div_iff₀' (by linarith)]; exact hm_ge)
      exact_mod_cast (by linarith : (10 : ℝ) ≤ (k_lo : ℝ))
    have hD_le : D (Nat.ceil ((1 + 4 * ε) * (k_lo : ℝ))) ≤ D m := hD_mono hcl_le
    have hC_le : C k_lo ≤ C m := hC_mono hk_lo10 (Nat.cast_le (α := ℝ).1 ((Nat.floor_le (by positivity)).trans (div_le_self hm_pos.le (by linarith only [hε_pos]))))
    have hC_nn : 0 ≤ C k_lo := le_csInf (hC_ne k_lo hk_lo10)
      (by rintro r ⟨a, ⟨_, ha0⟩, rfl, _, hann⟩; exact div_nonneg (tsum_nonneg fun l => by rw [leg_one h0 h1 hrec, mul_one]; exact hann l) ha0.le)
    have hD_nn : 0 ≤ D (Nat.ceil ((1 + 4 * ε) * (k_lo : ℝ))) := le_trans (by positivity) (hD_lb _)
    have hprod_ge : (1 - 16 * ε) * 4 * (k_lo : ℝ) ^ 4 ≤ D m * C m :=
      hstep2.trans (mul_le_mul hD_le hC_le hC_nn (hD_nn.trans hD_le))
    have hk_lo_lb : (m : ℝ) / (1 + 6 * ε) ≤ (k_lo : ℝ) := by
      have hlt := Nat.lt_floor_add_one ((m : ℝ) / (1 + 5 * ε))
      have : 10 ≤ ε * (m : ℝ) := (div_le_iff₀' hε_pos).1 hm_big
      have hgap : (m : ℝ) / (1 + 6 * ε) + 1 ≤ (m : ℝ) / (1 + 5 * ε) := by
        rw [div_add_one (by linarith), div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith [hε_pos, hε_le32]
      linarith
    have hfin : 4 - δ < (1 - 16 * ε) * 4 / (1 + 6 * ε) ^ 4 := by
      rw [lt_div_iff₀ (by positivity)]
      have hsq1 : (1 + 6 * ε) ^ 2 ≤ 1 + 13 * ε := by nlinarith only [hε_pos, hε_le]
      have h1' : (1 + 6 * ε) ^ 4 ≤ 1 + 36 * ε := by
        calc (1 + 6 * ε) ^ 4 = ((1 + 6 * ε) ^ 2) ^ 2 := by ring
          _ ≤ (1 + 13 * ε) ^ 2 := pow_le_pow_left₀ (by positivity) hsq1 2
          _ ≤ 1 + 36 * ε := by nlinarith only [hε_pos, hε_le]
      have hlt4 : (4 - δ) * (1 + 6 * ε) ^ 4 < (4 - 300 * ε) * (1 + 6 * ε) ^ 4 :=
        mul_lt_mul_of_pos_right (by linarith only [hε_δ]) (by positivity)
      have hle4 : (4 - 300 * ε) * (1 + 6 * ε) ^ 4 ≤ (4 - 300 * ε) * (1 + 36 * ε) :=
        mul_le_mul_of_nonneg_left h1' (by linarith only [hε_le])
      nlinarith only [hlt4, hle4, hε_pos, hε_le]
    rw [lt_div_iff₀ (by positivity)]
    calc (4 - δ) * (m : ℝ) ^ 4
        < ((1 - 16 * ε) * 4 / (1 + 6 * ε) ^ 4) * (m : ℝ) ^ 4 := mul_lt_mul_of_pos_right hfin (pow_pos hm_pos 4)
      _ = (1 - 16 * ε) * 4 * ((m : ℝ) / (1 + 6 * ε)) ^ 4 := by rw [div_pow]; ring
      _ ≤ (1 - 16 * ε) * 4 * (k_lo : ℝ) ^ 4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hk_lo_lb 4) (by linarith only [hε_le])
      _ ≤ D m * C m := hprod_ge
  exact abs_lt.2 ⟨by linarith only [hlb, hδ], by linarith only [hub, hδ]⟩

end GeoDCP