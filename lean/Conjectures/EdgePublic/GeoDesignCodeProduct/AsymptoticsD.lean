import Conjectures.EdgePublic.GeoDesignCodeProduct.Asymptotics

namespace GeoDCP

open MeasureTheory Complex Filter Topology Set
open scoped FourierTransform RealInnerProductSpace ContDiff

private lemma dcp_D_ha'_nn {P : ℕ → ℝ → ℝ} (h0 : ∀ t, P 0 t = 1) (h1 : ∀ t, P 1 t = t)
    (hrec : ∀ (l : ℕ) (t : ℝ), ((l : ℝ) + 2) * P (l + 2) t = (2 * (l : ℝ) + 3) * t * P (l + 1) t - ((l : ℝ) + 1) * P l t)
    {ε Ψ₀ η1_c : ℝ} (hε : 0 < ε) (hΨ₀_ge1 : 1 ≤ Ψ₀) (hη1c_eq : η1_c = ε / (16 * Real.pi * Ψ₀))
    {k N M L K m : ℕ} (hk1000 : 1000 ≤ k) (hM1 : 1 ≤ M) (hL_eq : L = M * k)
    (hN_eq : N = Nat.ceil (40 * (k : ℝ) ^ 2 * Real.log (k : ℝ) / ε ^ 2))
    (hM_le : (M : ℝ) ≤ 100 * Real.log (k : ℝ) / ε)
    (hN_ge : 40 * (k : ℝ) ^ 2 * Real.log (k : ℝ) / ε ^ 2 ≤ (N : ℝ))
    (hN_tail : ∀ l, L < l → l ≤ N → legKernelH N l ≤ (k : ℝ) ^ (-(40 : ℝ)))
    (hk_big : 10 ^ 8 / ε ^ 4 ≤ (k : ℝ)) (hk_psi : 1000 * Ψ₀ / ε ≤ (k : ℝ))
    (hlog_ge1 : (1 : ℝ) ≤ Real.log (k : ℝ))
    (hlg3 : (Real.log (k : ℝ)) ^ 3 ≤ min η1_c ε / (10 ^ 9 * (200 / ε) ^ 3) * (k : ℝ) ^ ((1 : ℝ) / 2))
    (hM1_le : (M : ℝ) + 1 ≤ 200 * Real.log (k : ℝ) / ε)
    (hK_le_r : (K : ℝ) ≤ 2 * (k : ℝ) ^ ((101 : ℝ) / 100)) (hmK : m ≤ K)
    {b1 c : ℕ → ℝ} (hb1s : Summable (fun l => |b1 l|))
    (hb1_nn : ∀ u ∈ Set.Icc (-1) 1, 0 ≤ ∑' l, b1 l * P l u)
    (hb1_abs : ∀ l, |b1 l| ≤ 2 * (l : ℝ) + 1)
    (hc_eq : ∀ l, c l = if l ≤ L then legKernelH N l * b1 l else 0)
    (hSc_ub : ∑ l ∈ Finset.range (L + 1), |c l| ≤ ((M : ℝ) + 1) ^ 2 * (k : ℝ) ^ 2)
    (hε_le : ε ≤ 1 / 32) :
    0 ≤ (∑ l ∈ Finset.range (L + 1), c l * besselJ0 ((l : ℝ) / (k : ℝ) ^ 2 * ((m : ℝ) + 1 / 2))) + η1_c * (k : ℝ) ^ 2 := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk1000r : (1000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1000
  have hΨ₀_pos : 0 < Ψ₀ := by linarith only [hΨ₀_ge1]
  have hη1c_pos : 0 < η1_c := by rw [hη1c_eq]; positivity
  let η1 : ℝ := η1_c * (k : ℝ) ^ 2
  let θm : ℝ := ((m : ℝ) + 1 / 2) / (k : ℝ) ^ 2
  have hθm_nn : 0 ≤ θm := by positivity
  have hθm_ub : θm ≤ 3 * (k : ℝ) ^ (-(99 : ℝ) / 100) := by
    have hmr : (m : ℝ) + 1 / 2 ≤ 3 * (k : ℝ) ^ ((101 : ℝ) / 100) := by
      have h1' : (m : ℝ) ≤ 2 * (k : ℝ) ^ ((101 : ℝ) / 100) := (Nat.cast_le.2 hmK).trans hK_le_r
      have h2' : (1 : ℝ) ≤ (k : ℝ) ^ ((101 : ℝ) / 100) := Real.one_le_rpow (by linarith only [hk1000r]) (by norm_num)
      linarith only [h1', h2']
    calc θm ≤ 3 * (k : ℝ) ^ ((101 : ℝ) / 100) / (k : ℝ) ^ 2 := div_le_div_of_nonneg_right hmr (by positivity)
      _ = 3 * ((k : ℝ) ^ ((101 : ℝ) / 100) / (k : ℝ) ^ (2 : ℝ)) := by rw [Real.rpow_two]; ring
      _ = 3 * (k : ℝ) ^ (-(99 : ℝ) / 100) := by rw [← Real.rpow_sub hkpos]; norm_num
  have hθm_le1 : θm ≤ 1 := hθm_ub.trans <| by
    have h1' : (3 : ℝ) ≤ (k : ℝ) ^ ((99 : ℝ) / 100) := by
      have h10 : (10 : ℝ) ≤ (1000 : ℝ) ^ ((99 : ℝ) / 100) := by
        have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 1000) (by norm_num : (1 : ℝ) / 2 ≤ 99 / 100)
        have hsq : (10 : ℝ) ≤ (1000 : ℝ) ^ ((1 : ℝ) / 2) := by
          rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
        linarith only [this, hsq]
      linarith only [h10.trans (Real.rpow_le_rpow (by norm_num) hk1000r (by norm_num))]
    rw [show (-(99 : ℝ) / 100) = -((99 : ℝ) / 100) by ring, Real.rpow_neg hkpos.le,
      show 3 * ((k : ℝ) ^ ((99 : ℝ) / 100))⁻¹ = 3 / (k : ℝ) ^ ((99 : ℝ) / 100) by ring,
      div_le_one (by positivity)]; linarith only [h1']
  have hconv_nn : 0 ≤ ∑ l ∈ Finset.range (N + 1), legKernelH N l * b1 l * P l (Real.cos θm) := by
    rw [leg_kernel_conv h0 h1 hrec hb1s N θm]
    refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg Real.pi_pos.le fun β hβ => ?_)
    refine mul_nonneg (intervalIntegral.integral_nonneg (by positivity) fun φ _ => ?_) ?_
    · refine hb1_nn _ ⟨?_, ?_⟩
      · have := Real.sin_sq_add_cos_sq θm; have := Real.sin_sq_add_cos_sq β
        have := Real.abs_cos_le_one φ
        nlinarith [sq_nonneg (Real.cos θm * Real.cos β - Real.sin θm * Real.sin β),
          sq_nonneg (Real.cos θm + Real.cos β), sq_nonneg (Real.sin θm - Real.sin β),
          sq_nonneg (Real.sin θm + Real.sin β), abs_le.1 this, Real.sin_nonneg_of_nonneg_of_le_pi hβ.1 hβ.2]
      · have := Real.sin_sq_add_cos_sq θm; have := Real.sin_sq_add_cos_sq β
        have := Real.abs_cos_le_one φ
        nlinarith [sq_nonneg (Real.cos θm * Real.cos β + Real.sin θm * Real.sin β),
          sq_nonneg (Real.cos θm - Real.cos β), sq_nonneg (Real.sin θm - Real.sin β),
          sq_nonneg (Real.sin θm + Real.sin β), abs_le.1 this]
    · exact mul_nonneg (mul_nonneg (by positivity) (pow_nonneg (by linarith [Real.neg_one_le_cos β]) N))
        (Real.sin_nonneg_of_nonneg_of_le_pi hβ.1 hβ.2)
  have hL_le_N : L ≤ N := by
    have hLr : (L : ℝ) ≤ (M : ℝ) * (k : ℝ) := by rw [hL_eq]; push_cast; exact le_refl _
    have : (M : ℝ) * (k : ℝ) ≤ 40 * (k : ℝ) ^ 2 * Real.log (k : ℝ) / ε ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have h2' : 100 * Real.log (k : ℝ) / ε * (k : ℝ) * ε ^ 2 = 100 * ε * (k : ℝ) * Real.log (k : ℝ) := by field_simp
      have h1' : (M : ℝ) * (k : ℝ) * ε ^ 2 ≤ 100 * ε * (k : ℝ) * Real.log (k : ℝ) := by
        have hm := mul_le_mul_of_nonneg_right hM_le (show 0 ≤ (k : ℝ) * ε ^ 2 by positivity)
        linarith only [hm, h2']
      have h3' : 100 * ε ≤ 40 * (k : ℝ) := by linarith only [hε_le, hk1000r]
      have hm3 := mul_le_mul_of_nonneg_right h3' (show 0 ≤ (k : ℝ) * Real.log (k : ℝ) by positivity)
      linarith only [h1', hm3]
    exact_mod_cast hLr.trans (this.trans hN_ge)
  have htail_LN : |∑ l ∈ Finset.Ico (L + 1) (N + 1), legKernelH N l * b1 l * P l (Real.cos θm)| ≤ 1 := by
    have hN_le : (N : ℝ) + 1 ≤ (k : ℝ) ^ 5 := by
      have hlt : (N : ℝ) < 40 * (k : ℝ) ^ 2 * Real.log (k : ℝ) / ε ^ 2 + 1 := by
        rw [hN_eq]; exact Nat.ceil_lt_add_one (by positivity)
      have hlg : Real.log (k : ℝ) ≤ (k : ℝ) := (Real.log_le_sub_one_of_pos hkpos).trans (by linarith only)
      have heps : 1 / ε ^ 2 ≤ (k : ℝ) := by
        have h1e4 : 1 / ε ^ 4 ≤ (k : ℝ) :=
          (div_le_div_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 10 ^ 8) (by positivity)).trans hk_big
        have hsq : (1 / ε ^ 2) ^ 2 ≤ (k : ℝ) ^ 2 := by
          rw [div_pow, one_pow, show (ε ^ 2) ^ 2 = ε ^ 4 by ring]
          have hm := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ (k : ℝ) by linarith only [hk1000r]) hkpos.le
          linarith only [h1e4, hm]
        have hdiff : 0 ≤ ((k : ℝ) - 1 / ε ^ 2) * ((k : ℝ) + 1 / ε ^ 2) := by linarith only [hsq]
        have hsum_pos : 0 < (k : ℝ) + 1 / ε ^ 2 := by positivity
        nlinarith only [hdiff, hsum_pos]
      have hterm : 40 * (k : ℝ) ^ 2 * Real.log (k : ℝ) / ε ^ 2 ≤ 40 * (k : ℝ) ^ 4 := by
        rw [show 40 * (k : ℝ) ^ 2 * Real.log (k : ℝ) / ε ^ 2 = 40 * (k : ℝ) ^ 2 * (Real.log (k : ℝ) * (1 / ε ^ 2)) by ring]
        have h1' : Real.log (k : ℝ) * (1 / ε ^ 2) ≤ (k : ℝ) * (k : ℝ) :=
          mul_le_mul hlg heps (by positivity) hkpos.le
        nlinarith only [h1', pow_nonneg hkpos.le 2]
      have hk4_le : 41 * (k : ℝ) ^ 4 ≤ (k : ℝ) ^ 5 := by nlinarith only [hk1000r, pow_pos hkpos 4]
      have hk4_ge2 : (2 : ℝ) ≤ (k : ℝ) ^ 4 := by
        have h1 : (1 : ℝ) ≤ (k : ℝ) ^ 3 := one_le_pow₀ (by linarith only [hk1000r])
        nlinarith only [hk1000r, h1]
      linarith only [hlt, hterm, hk4_le, hk4_ge2]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hodd : ∀ n : ℕ, ∑ l ∈ Finset.range (n + 1), (2 * (l : ℝ) + 1) = ((n : ℝ) + 1) ^ 2 := fun n => by
      induction n with
      | zero => simp
      | succ r ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
    calc ∑ l ∈ Finset.Ico (L + 1) (N + 1), |legKernelH N l * b1 l * P l (Real.cos θm)|
        ≤ ∑ l ∈ Finset.Ico (L + 1) (N + 1), (k : ℝ) ^ (-(40 : ℝ)) * (2 * (l : ℝ) + 1) := by
          refine Finset.sum_le_sum fun l hl => ?_
          have hLl : L < l := by have := (Finset.mem_Ico.1 hl).1; omega
          have hlN : l ≤ N := by have := (Finset.mem_Ico.1 hl).2; omega
          rw [abs_mul, abs_mul, abs_of_nonneg (legKernelH_bounds N l).1]
          calc legKernelH N l * |b1 l| * |P l (Real.cos θm)|
              ≤ (k : ℝ) ^ (-(40 : ℝ)) * (2 * (l : ℝ) + 1) * 1 :=
                mul_le_mul (mul_le_mul (hN_tail l hLl hlN) (hb1_abs l) (abs_nonneg _) (by positivity))
                  (leg_abs_le_one h0 h1 hrec l ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩) (abs_nonneg _) (by positivity)
            _ = _ := by ring
      _ ≤ ∑ l ∈ Finset.range (N + 1), (k : ℝ) ^ (-(40 : ℝ)) * (2 * (l : ℝ) + 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun l hl => Finset.mem_range.2 (Finset.mem_Ico.1 hl).2) (fun _ _ _ => by positivity)
      _ = (k : ℝ) ^ (-(40 : ℝ)) * ((N : ℝ) + 1) ^ 2 := by rw [← Finset.mul_sum, hodd N]
      _ ≤ (k : ℝ) ^ (-(40 : ℝ)) * ((k : ℝ) ^ 5) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hN_le 2) (by positivity)
      _ = (k : ℝ) ^ (-(30 : ℝ)) := by
          rw [show ((k : ℝ) ^ 5) ^ 2 = (k : ℝ) ^ (10 : ℝ) by rw [← pow_mul, ← Real.rpow_natCast]; norm_num,
            ← Real.rpow_add hkpos]; norm_num
      _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hk1000r]) (by norm_num)
  have hJP_err : |(∑ l ∈ Finset.range (L + 1), c l * besselJ0 ((l : ℝ) / (k : ℝ) ^ 2 * ((m : ℝ) + 1 / 2))) -
      (∑ l ∈ Finset.range (L + 1), c l * P l (Real.cos θm))| ≤
      11 * ((M : ℝ) + 1) ^ 3 * (k : ℝ) ^ ((102 : ℝ) / 100) := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ l ∈ Finset.range (L + 1), |c l * besselJ0 ((l : ℝ) / (k : ℝ) ^ 2 * ((m : ℝ) + 1 / 2)) - c l * P l (Real.cos θm)|
        ≤ ∑ l ∈ Finset.range (L + 1), |c l| * (11 * (M : ℝ) * (k : ℝ) ^ (-(98 : ℝ) / 100)) := by
          refine Finset.sum_le_sum fun l hl => ?_
          rw [← mul_sub, abs_mul, show (l : ℝ) / (k : ℝ) ^ 2 * ((m : ℝ) + 1 / 2) = (l : ℝ) * θm by dsimp [θm]; ring, abs_sub_comm]
          have hd := leg_bessel_diff h0 h1 hrec l hθm_nn hθm_le1
          have hlr : (l : ℝ) ≤ (M : ℝ) * (k : ℝ) :=
            (by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hl) : (l : ℝ) ≤ L).trans (by rw [hL_eq]; push_cast; exact le_refl _)
          have hθ2 : θm ^ 2 ≤ 9 * (k : ℝ) ^ (-(198 : ℝ) / 100) := by
            calc θm ^ 2 ≤ (3 * (k : ℝ) ^ (-(99 : ℝ) / 100)) ^ 2 := pow_le_pow_left₀ hθm_nn hθm_ub 2
              _ = 9 * ((k : ℝ) ^ (-(99 : ℝ) / 100)) ^ 2 := by ring
              _ = 9 * (k : ℝ) ^ (-(198 : ℝ) / 100) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hkpos.le]; norm_num
          have hlt2 : (l : ℝ) * θm ^ 2 ≤ 9 * (M : ℝ) * (k : ℝ) ^ (-(98 : ℝ) / 100) := by
            calc (l : ℝ) * θm ^ 2 ≤ ((M : ℝ) * (k : ℝ)) * (9 * (k : ℝ) ^ (-(198 : ℝ) / 100)) :=
                  mul_le_mul hlr hθ2 (sq_nonneg _) (by positivity)
              _ = 9 * (M : ℝ) * ((k : ℝ) ^ (1 : ℝ) * (k : ℝ) ^ (-(198 : ℝ) / 100)) := by rw [Real.rpow_one]; ring
              _ = 9 * (M : ℝ) * (k : ℝ) ^ (-(98 : ℝ) / 100) := by rw [← Real.rpow_add hkpos]; norm_num
          have hnn_e : 0 ≤ 2 * (M : ℝ) * (k : ℝ) ^ (-(98 : ℝ) / 100) := by positivity
          exact mul_le_mul_of_nonneg_left (hd.trans (by linarith only [hlt2, hnn_e])) (abs_nonneg _)
      _ = (∑ l ∈ Finset.range (L + 1), |c l|) * (11 * (M : ℝ) * (k : ℝ) ^ (-(98 : ℝ) / 100)) := by
          rw [← Finset.sum_mul]
      _ ≤ (((M : ℝ) + 1) ^ 2 * (k : ℝ) ^ 2) * (11 * ((M : ℝ) + 1) * (k : ℝ) ^ (-(98 : ℝ) / 100)) :=
          mul_le_mul hSc_ub (by gcongr; linarith) (by positivity) (by positivity)
      _ = 11 * ((M : ℝ) + 1) ^ 3 * ((k : ℝ) ^ (2 : ℝ) * (k : ℝ) ^ (-(98 : ℝ) / 100)) := by
          rw [Real.rpow_two]; ring
      _ = 11 * ((M : ℝ) + 1) ^ 3 * (k : ℝ) ^ ((102 : ℝ) / 100) := by rw [← Real.rpow_add hkpos]; norm_num
  have hη1_dom : 11 * ((M : ℝ) + 1) ^ 3 * (k : ℝ) ^ ((102 : ℝ) / 100) + 1 ≤ η1 := by
    have hM3 : ((M : ℝ) + 1) ^ 3 ≤ (200 / ε) ^ 3 * (Real.log (k : ℝ)) ^ 3 := by
      calc ((M : ℝ) + 1) ^ 3 ≤ (200 * Real.log (k : ℝ) / ε) ^ 3 := pow_le_pow_left₀ (by positivity) hM1_le 3
        _ = (200 / ε) ^ 3 * (Real.log (k : ℝ)) ^ 3 := by ring
    have hl3 : (Real.log (k : ℝ)) ^ 3 ≤ η1_c / (10 ^ 9 * (200 / ε) ^ 3) * (k : ℝ) ^ ((1 : ℝ) / 2) :=
      hlg3.trans (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)) (Real.rpow_nonneg hkpos.le _))
    have h1' : 11 * ((M : ℝ) + 1) ^ 3 ≤ (η1_c / 2) * (k : ℝ) ^ ((1 : ℝ) / 2) := by
      calc 11 * ((M : ℝ) + 1) ^ 3 ≤ 11 * (200 / ε) ^ 3 * (Real.log (k : ℝ)) ^ 3 := by linarith only [hM3]
        _ ≤ 11 * (200 / ε) ^ 3 * (η1_c / (10 ^ 9 * (200 / ε) ^ 3) * (k : ℝ) ^ ((1 : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left hl3 (by positivity)
        _ = (11 / 10 ^ 9) * η1_c * (k : ℝ) ^ ((1 : ℝ) / 2) := by field_simp
        _ ≤ (η1_c / 2) * (k : ℝ) ^ ((1 : ℝ) / 2) :=
            mul_le_mul_of_nonneg_right (by linarith only [hη1c_pos]) (Real.rpow_nonneg hkpos.le _)
    have h2' : 11 * ((M : ℝ) + 1) ^ 3 * (k : ℝ) ^ ((102 : ℝ) / 100) ≤ η1 / 2 := by
      calc _ ≤ ((η1_c / 2) * (k : ℝ) ^ ((1 : ℝ) / 2)) * (k : ℝ) ^ ((102 : ℝ) / 100) :=
            mul_le_mul_of_nonneg_right h1' (Real.rpow_nonneg hkpos.le _)
        _ = (η1_c / 2) * (k : ℝ) ^ ((152 : ℝ) / 100) := by
            rw [mul_assoc, ← Real.rpow_add hkpos]; norm_num
        _ ≤ (η1_c / 2) * (k : ℝ) ^ (2 : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith only [hk1000r]) (by norm_num)) (by positivity)
        _ = η1 / 2 := by rw [Real.rpow_two]; dsimp [η1]; ring
    have h1_le : 1 ≤ η1 / 2 := by
      dsimp [η1]; rw [hη1c_eq]
      have h1' : 1000 * Ψ₀ ≤ (k : ℝ) * ε := (div_le_iff₀ hε).1 hk_psi
      have hpi4 : Real.pi ≤ 4 := Real.pi_le_four
      rw [show ε / (16 * Real.pi * Ψ₀) * (k : ℝ) ^ 2 / 2 = (k : ℝ) * ((k : ℝ) * ε) / (32 * Real.pi * Ψ₀) by ring,
        le_div_iff₀ (by positivity)]
      have h32 : 32 * Real.pi * Ψ₀ ≤ 1000 * Ψ₀ := by
        have hm := mul_le_mul_of_nonneg_right (show 32 * Real.pi ≤ 1000 by linarith only [hpi4]) hΨ₀_pos.le
        linarith only [hm]
      have h1000 : 1000 * Ψ₀ ≤ (k : ℝ) * ((k : ℝ) * ε) := by
        have hm := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ (k : ℝ) by linarith only [hk1000r]) (show 0 ≤ (k : ℝ) * ε by positivity)
        linarith only [h1', hm]
      linarith only [h32, h1000]
    linarith only [h2', h1_le]
  have hsp_eq : ∑ l ∈ Finset.range (N + 1), legKernelH N l * b1 l * P l (Real.cos θm) =
      (∑ l ∈ Finset.range (L + 1), c l * P l (Real.cos θm)) +
      (∑ l ∈ Finset.Ico (L + 1) (N + 1), legKernelH N l * b1 l * P l (Real.cos θm)) := by
    have hrw : Finset.range (N + 1) = Finset.range (L + 1) ∪ Finset.Ico (L + 1) (N + 1) := by
      ext l; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdj : Disjoint (Finset.range (L + 1)) (Finset.Ico (L + 1) (N + 1)) :=
      Finset.disjoint_left.2 fun l h1 h2 => by have := Finset.mem_range.1 h1; have := (Finset.mem_Ico.1 h2).1; omega
    rw [hrw, Finset.sum_union hdj]
    congr 1; exact Finset.sum_congr rfl fun l hl => by
      rw [hc_eq l]; simp [Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)]
  linarith only [(abs_le.1 hJP_err).1, (abs_le.1 htail_LN).2, hconv_nn, hsp_eq, hη1_dom]

private lemma dcp_D_in_bound {ε C_in C_out C_tail η1 η2 η2_c Sc θ u : ℝ} {k k' M : ℕ}
    (hε : 0 < ε) (hCin_p : 0 < C_in) (hCout_p : 0 < C_out) (hCtail_p : 0 < C_tail)
    (hη2c_eq : η2_c = ε / 20000) (hη2_eq : η2 = η2_c * (k : ℝ) ^ 2)
    (hk1000 : 1000 ≤ k) (hk'_pos : 0 < (k' : ℝ)) (hk'_le_k : (k' : ℝ) ≤ (k : ℝ))
    (_hlog_ge1 : (1 : ℝ) ≤ Real.log (k : ℝ))
    (hlg1 : (Real.log (k : ℝ)) ^ 1 ≤ ε / 1000 * (k : ℝ) ^ ((1 : ℝ) / 100))
    (hM1_le : (M : ℝ) + 1 ≤ 200 * Real.log (k : ℝ) / ε)
    (hM2_bd : ((M : ℝ) + 1) ^ 2 ≤ (η2_c / (10 ^ 9 * (C_in + 1))) * (k : ℝ) ^ ((1 : ℝ) / 10))
    (hM4_bd : ((M : ℝ) + 1) ^ 4 ≤ (η2_c / (10 ^ 9 * (C_in + 1))) * (k : ℝ) ^ ((1 : ℝ) / 5))
    (hM52_bd : ((M : ℝ) + 1) ^ 52 ≤ (η2_c / (10 ^ 9 * (C_out + C_tail + 1))) * (k : ℝ))
    (hSc_add_η1 : Sc + η1 ≤ 2 * ((M : ℝ) + 1) ^ 2 * (k : ℝ) ^ 2)
    (hgap : 1 / (k' : ℝ) ^ 2 ≤ 2 - 2 * u) (hcos : Real.cos θ = u)
    (hθ_nn : 0 ≤ θ) (hθ_in : θ ≤ (k : ℝ) ^ (-(85 : ℝ) / 100)) (h1sub_ub : 1 - u ≤ θ ^ 2 / 2)
    {A1 A2 T fk gp : ℝ} (hfk0 : fk ≤ 0)
    (hin1 : |A1 - fk| ≤ Sc * (C_in * (k : ℝ) ^ 3 * θ ^ 2 + C_in * (M : ℝ) ^ 2 * (k : ℝ) ^ ((131 : ℝ) / 100) + C_tail * (k : ℝ) ^ (-(50 : ℝ))))
    (hin2 : |A2| ≤ η1 * (C_in * (k : ℝ) ^ 3 * θ ^ 2 + C_in * (M : ℝ) ^ 2 * (k : ℝ) ^ ((131 : ℝ) / 100) + C_tail * (k : ℝ) ^ (-(50 : ℝ))))
    (htbd : |T| ≤ 2 * ((M : ℝ) + 1) ^ 2 * (k : ℝ) ^ 2 * C_tail * (k : ℝ) ^ (-(50 : ℝ)))
    (hgp_le : gp ≤ -(1 / (100 * (k' : ℝ) * (1 - Real.cos θ) * Real.sqrt (1 - Real.cos θ))))
    (_hSc_nn : 0 ≤ Sc) (_hη1_nn : 0 ≤ η1) (hθ_pos : 0 < θ) :
    A1 + A2 - T + η2 * gp ≤ 0 := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk1000r : (1000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1000
  have hη2c_pos : 0 < η2_c := by rw [hη2c_eq]; positivity
  have hη2_pos : 0 < η2 := by rw [hη2_eq]; positivity
  have herr_in : A1 + A2 - T ≤
      2 * ((M : ℝ) + 1) ^ 2 * (k : ℝ) ^ 2 *
        (C_in * (k : ℝ) ^ 3 * θ ^ 2 + C_in * ((M : ℝ) + 1) ^ 2 * (k : ℝ) ^ ((131 : ℝ) / 100) +
          2 * C_tail * (k : ℝ) ^ (-(50 : ℝ))) := by
    have h1' := (abs_le.1 hin1).2
    have h2' := (abs_le.1 hin2).2
    have h3' := (abs_le.1 htbd).1
    have hMle : (M : ℝ) ^ 2 ≤ ((M : ℝ) + 1) ^ 2 := by nlinarith only [Nat.cast_nonneg (α := ℝ) M]
    have hbr : C_in * (k : ℝ) ^ 3 * θ ^ 2 + C_in * (M : ℝ) ^ 2 * (k : ℝ) ^ ((131 : ℝ) / 100) + C_tail * (k : ℝ) ^ (-(50 : ℝ)) ≤
        C_in * (k : ℝ) ^ 3 * θ ^ 2 + C_in * ((M : ℝ) + 1) ^ 2 * (k : ℝ) ^ ((131 : ℝ) / 100) + C_tail * (k : ℝ) ^ (-(50 : ℝ)) := by
      have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMle hCin_p.le) (Real.rpow_nonneg hkpos.le ((131 : ℝ) / 100))
      linarith only [hm]
    have hcomb_e : (Sc + η1) * (C_in * (k : ℝ) ^ 3 * θ ^ 2 + C_in * (M : ℝ) ^ 2 * (k : ℝ) ^ ((131 : ℝ) / 100) + C_tail * (k : ℝ) ^ (-(50 : ℝ))) ≤
        2 * ((M : ℝ) + 1) ^ 2 * (k : ℝ) ^ 2 *
        (C_in * (k : ℝ) ^ 3 * θ ^ 2 + C_in * ((M : ℝ) + 1) ^ 2 * (k : ℝ) ^ ((131 : ℝ) / 100) + C_tail * (k : ℝ) ^ (-(50 : ℝ))) :=
      mul_le_mul hSc_add_η1 hbr (by positivity) (by positivity)
    linarith only [hfk0, h1', h2', h3', hcomb_e]
  have hguard : η2_c * (k : ℝ) / (100 * θ ^ 3) ≤ -(η2 * gp) := by
    have hs_pos : 0 < 1 - Real.cos θ := by rw [hcos]; linarith only [hgap, show 0 < 1 / (k' : ℝ) ^ 2 by positivity]
    have hden_ub : (1 - Real.cos θ) * Real.sqrt (1 - Real.cos θ) ≤ θ ^ 3 := by
      have h1' : 1 - Real.cos θ ≤ θ ^ 2 := by rw [hcos]; linarith only [h1sub_ub, sq_nonneg θ]
      have h2' : Real.sqrt (1 - Real.cos θ) ≤ θ := (Real.sqrt_le_iff).2 ⟨hθ_nn, h1'⟩
      calc (1 - Real.cos θ) * Real.sqrt (1 - Real.cos θ) ≤ θ ^ 2 * θ :=
            mul_le_mul h1' h2' (Real.sqrt_nonneg _) (by positivity)
        _ = θ ^ 3 := by ring
    have h1' : 1 / (100 * (k : ℝ) * θ ^ 3) ≤ 1 / (100 * (k' : ℝ) * (1 - Real.cos θ) * Real.sqrt (1 - Real.cos θ)) := by
      refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
      have hm := mul_le_mul (show 100 * (k' : ℝ) ≤ 100 * (k : ℝ) by linarith only [hk'_le_k]) hden_ub (by positivity) (by positivity)
      linarith only [hm]
    have h2' : η2 * (1 / (100 * (k : ℝ) * θ ^ 3)) = η2_c * (k : ℝ) / (100 * θ ^ 3) := by rw [hη2_eq]; field_simp
    have hm := mul_le_mul_of_nonneg_left (h1'.trans (by linarith only [hgp_le] : 1 / (100 * (k' : ℝ) * (1 - Real.cos θ) * Real.sqrt (1 - Real.cos θ)) ≤ -gp)) hη2_pos.le
    linarith only [hm, h2']
  have hT1 : 2 * ((M : ℝ) + 1) ^ 2 * (k : ℝ) ^ 2 * (C_in * (k : ℝ) ^ 3 * θ ^ 2) ≤ η2_c * (k : ℝ) / (300 * θ ^ 3) := by
    rw [le_div_iff₀ (by positivity)]
    have hθ5 : θ ^ 5 ≤ (k : ℝ) ^ (-(17 : ℝ) / 4) := by
      calc θ ^ 5 ≤ ((k : ℝ) ^ (-(85 : ℝ) / 100)) ^ 5 := pow_le_pow_left₀ hθ_nn hθ_in 5
        _ = (k : ℝ) ^ (-(17 : ℝ) / 4) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hkpos.le]; norm_num
    calc 2 * ((M : ℝ) + 1) ^ 2 * (k : ℝ) ^ 2 * (C_in * (k : ℝ) ^ 3 * θ ^ 2) * (300 * θ ^ 3)
        = 600 * C_in * ((M : ℝ) + 1) ^ 2 * ((k : ℝ) ^ 5 * θ ^ 5) := by ring
      _ ≤ 600 * (C_in + 1) * (η2_c / (10 ^ 9 * (C_in + 1)) * (k : ℝ) ^ ((1 : ℝ) / 10)) *
            ((k : ℝ) ^ (5 : ℝ) * (k : ℝ) ^ (-(17 : ℝ) / 4)) := by
          rw [show (k : ℝ) ^ (5 : ℝ) = (k : ℝ) ^ 5 by norm_cast]
          exact mul_le_mul (mul_le_mul (by linarith only [hCin_p]) hM2_bd (by positivity) (by positivity))
            (mul_le_mul_of_nonneg_left hθ5 (by positivity)) (by positivity) (by positivity)
      _ = (600 / 10 ^ 9) * η2_c * ((k : ℝ) ^ ((1 : ℝ) / 10) * (k : ℝ) ^ ((3 : ℝ) / 4)) := by
          rw [show (k : ℝ) ^ (5 : ℝ) * (k : ℝ) ^ (-(17 : ℝ) / 4) = (k : ℝ) ^ ((3 : ℝ) / 4) by
            rw [← Real.rpow_add hkpos]; norm_num]; field_simp
      _ = (600 / 10 ^ 9) * η2_c * (k : ℝ) ^ ((17 : ℝ) / 20) := by rw [← Real.rpow_add hkpos]; norm_num
      _ ≤ η2_c * (k : ℝ) := by
          have hke : (k : ℝ) ^ ((17 : ℝ) / 20) ≤ (k : ℝ) := by
            have := Real.rpow_le_rpow_of_exponent_le (by linarith only [hk1000r] : (1 : ℝ) ≤ k) (by norm_num : (17 : ℝ) / 20 ≤ 1)
            rwa [Real.rpow_one] at this
          have hm1 := mul_le_mul_of_nonneg_left hke (by positivity : 0 ≤ (600 / 10 ^ 9) * η2_c)
          have hm2 := mul_le_mul_of_nonneg_right (show (600 / 10 ^ 9) * η2_c ≤ η2_c by linarith only [hη2c_pos]) hkpos.le
          linarith only [hm1, hm2]
  have hT2 : 2 * ((M : ℝ) + 1) ^ 2 * (k : ℝ) ^ 2 * (C_in * ((M : ℝ) + 1) ^ 2 * (k : ℝ) ^ ((131 : ℝ) / 100)) ≤
      η2_c * (k : ℝ) / (300 * θ ^ 3) := by
    rw [le_div_iff₀ (by positivity)]
    have hθ3 : θ ^ 3 ≤ (k : ℝ) ^ (-(255 : ℝ) / 100) := by
      calc θ ^ 3 ≤ ((k : ℝ) ^ (-(85 : ℝ) / 100)) ^ 3 := pow_le_pow_left₀ hθ_nn hθ_in 3
        _ = (k : ℝ) ^ (-(255 : ℝ) / 100) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hkpos.le]; norm_num
    calc 2 * ((M : ℝ) + 1) ^ 2 * (k : ℝ) ^ 2 * (C_in * ((M : ℝ) + 1) ^ 2 * (k : ℝ) ^ ((131 : ℝ) / 100)) * (300 * θ ^ 3)
        = 600 * C_in * ((M : ℝ) + 1) ^ 4 * (((k : ℝ) ^ (2 : ℝ) * (k : ℝ) ^ ((131 : ℝ) / 100)) * θ ^ 3) := by
            rw [Real.rpow_two]; ring
      _ ≤ 600 * (C_in + 1) * (η2_c / (10 ^ 9 * (C_in + 1)) * (k : ℝ) ^ ((1 : ℝ) / 5)) *
            (((k : ℝ) ^ (2 : ℝ) * (k : ℝ) ^ ((131 : ℝ) / 100)) * (k : ℝ) ^ (-(255 : ℝ) / 100)) :=
          mul_le_mul (mul_le_mul (by linarith only [hCin_p]) hM4_bd (by positivity) (by positivity))
            (mul_le_mul_of_nonneg_left hθ3 (by positivity)) (by positivity) (by positivity)
      _ = (600 / 10 ^ 9) * η2_c * (k : ℝ) ^ ((24 : ℝ) / 25) := by
          rw [← Real.rpow_add hkpos, ← Real.rpow_add hkpos,
            show (2 : ℝ) + 131 / 100 + -(255 : ℝ) / 100 = 76 / 100 by norm_num,
            show (600 * (C_in + 1) * (η2_c / (10 ^ 9 * (C_in + 1)) * (k : ℝ) ^ ((1 : ℝ) / 5))) *
              (k : ℝ) ^ ((76 : ℝ) / 100) =
              (600 / 10 ^ 9) * η2_c * ((k : ℝ) ^ ((1 : ℝ) / 5) * (k : ℝ) ^ ((76 : ℝ) / 100)) by field_simp,
            ← Real.rpow_add hkpos]; norm_num
      _ ≤ η2_c * (k : ℝ) := by
          have hke : (k : ℝ) ^ ((24 : ℝ) / 25) ≤ (k : ℝ) := by
            have := Real.rpow_le_rpow_of_exponent_le (by linarith only [hk1000r] : (1 : ℝ) ≤ k) (by norm_num : (24 : ℝ) / 25 ≤ 1)
            rwa [Real.rpow_one] at this
          have hm1 := mul_le_mul_of_nonneg_left hke (by positivity : 0 ≤ (600 / 10 ^ 9) * η2_c)
          have hm2 := mul_le_mul_of_nonneg_right (show (600 / 10 ^ 9) * η2_c ≤ η2_c by linarith only [hη2c_pos]) hkpos.le
          linarith only [hm1, hm2]
  have hT3 : 2 * ((M : ℝ) + 1) ^ 2 * (k : ℝ) ^ 2 * (2 * C_tail * (k : ℝ) ^ (-(50 : ℝ))) ≤
      η2_c * (k : ℝ) / (300 * θ ^ 3) := by
    rw [le_div_iff₀ (by positivity)]
    have hθ3 : θ ^ 3 ≤ 1 := pow_le_one₀ hθ_nn (hθ_in.trans (Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hk1000r]) (by norm_num)))
    have hM2_c : ((M : ℝ) + 1) ^ 2 ≤ (k : ℝ) := by
      have h2' : Real.log (k : ℝ) ≤ (ε / 1000) * (k : ℝ) ^ ((1 : ℝ) / 100) := by simpa only [pow_one] using hlg1
      have h3' : (k : ℝ) ^ ((1 : ℝ) / 100) ≤ (k : ℝ) ^ ((1 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith only [hk1000r]) (by norm_num)
      have h4' : (M : ℝ) + 1 ≤ (k : ℝ) ^ ((1 : ℝ) / 2) := by
        have hle : 200 * Real.log (k : ℝ) / ε ≤ (k : ℝ) ^ ((1 : ℝ) / 2) := by
          rw [div_le_iff₀ hε]
          have hm1 := mul_le_mul_of_nonneg_left h3' (show 0 ≤ ε / 1000 by positivity)
          have hm2 := mul_le_mul_of_nonneg_right hε.le (Real.rpow_nonneg hkpos.le ((1 : ℝ) / 2))
          linarith only [h2', hm1, hm2]
        linarith only [hM1_le, hle]
      calc ((M : ℝ) + 1) ^ 2 ≤ ((k : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 := pow_le_pow_left₀ (by positivity) h4' 2
        _ = (k : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hkpos.le]; norm_num
    have hCt : 1200 * C_tail * (k : ℝ) ^ (-(47 : ℝ)) ≤ η2_c := by
      have hM52_ge1 : (1 : ℝ) ≤ ((M : ℝ) + 1) ^ 52 := one_le_pow₀ (by linarith only [Nat.cast_nonneg (α := ℝ) M])
      have hct1 : 1200 * C_tail ≤ η2_c * (k : ℝ) := by
        have h1' : (1 : ℝ) ≤ (η2_c / (10 ^ 9 * (C_out + C_tail + 1))) * (k : ℝ) := hM52_ge1.trans hM52_bd
        have h2' : 10 ^ 9 * (C_out + C_tail + 1) ≤ η2_c * (k : ℝ) := by
          have hm := mul_le_mul_of_nonneg_right h1' (show 0 ≤ 10 ^ 9 * (C_out + C_tail + 1) by positivity)
          have hrw : (η2_c / (10 ^ 9 * (C_out + C_tail + 1))) * (k : ℝ) * (10 ^ 9 * (C_out + C_tail + 1)) = η2_c * (k : ℝ) := by field_simp
          linarith only [hm, hrw]
        linarith only [h2', hCout_p, hCtail_p]
      have hk47 : (k : ℝ) ≤ (k : ℝ) ^ (47 : ℝ) := by
        have := Real.rpow_le_rpow_of_exponent_le (by linarith only [hk1000r] : (1 : ℝ) ≤ k) (by norm_num : (1 : ℝ) ≤ 47)
        rwa [Real.rpow_one] at this
      rw [Real.rpow_neg hkpos.le, mul_inv_le_iff₀ (by positivity)]
      have hm := mul_le_mul_of_nonneg_left hk47 hη2c_pos.le
      linarith only [hct1, hm]
    calc 2 * ((M : ℝ) + 1) ^ 2 * (k : ℝ) ^ 2 * (2 * C_tail * (k : ℝ) ^ (-(50 : ℝ))) * (300 * θ ^ 3)
        ≤ 1200 * C_tail * ((k : ℝ) * (k : ℝ) ^ 2 * (k : ℝ) ^ (-(50 : ℝ))) * 1 := by
          have hrew : 2 * ((M : ℝ) + 1) ^ 2 * (k : ℝ) ^ 2 * (2 * C_tail * (k : ℝ) ^ (-(50 : ℝ))) * (300 * θ ^ 3) =
              1200 * C_tail * (((M : ℝ) + 1) ^ 2 * (k : ℝ) ^ 2 * (k : ℝ) ^ (-(50 : ℝ))) * θ ^ 3 := by ring
          rw [hrew]
          exact mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM2_c (by positivity)) (by positivity)) (by positivity))
            hθ3 (by positivity) (by positivity)
      _ = 1200 * C_tail * (k : ℝ) ^ (-(47 : ℝ)) := by
          rw [mul_one, show (k : ℝ) * (k : ℝ) ^ 2 = (k : ℝ) ^ (3 : ℝ) by rw [show (k : ℝ) ^ 2 = (k : ℝ) ^ (2 : ℝ) by rw [Real.rpow_two], ← Real.rpow_one_add' hkpos.le (by norm_num)]; norm_num,
            ← Real.rpow_add hkpos]; norm_num
      _ ≤ η2_c * (k : ℝ) := hCt.trans (le_mul_of_one_le_right hη2c_pos.le (by linarith only [hk1000r]))
  linarith only [herr_in, hguard, hT1, hT2, hT3,
    show η2_c * (k : ℝ) / (300 * θ ^ 3) + η2_c * (k : ℝ) / (300 * θ ^ 3) + η2_c * (k : ℝ) / (300 * θ ^ 3) =
      η2_c * (k : ℝ) / (100 * θ ^ 3) by ring]

private lemma dcp_D_out_bound {ε C_out C_tail η1 η2 η2_c Sc θ u : ℝ} {k k' M : ℕ}
    (hε : 0 < ε) (hCout_p : 0 < C_out) (hCtail_p : 0 < C_tail)
    (hη2c_eq : η2_c = ε / 20000) (hη2_eq : η2 = η2_c * (k : ℝ) ^ 2)
    (hk1000 : 1000 ≤ k) (hk'_pos : 0 < (k' : ℝ)) (hk'_le_k : (k' : ℝ) ≤ (k : ℝ))
    (hM52_bd : ((M : ℝ) + 1) ^ 52 ≤ (η2_c / (10 ^ 9 * (C_out + C_tail + 1))) * (k : ℝ))
    (hSc_add_η1 : Sc + η1 ≤ 2 * ((M : ℝ) + 1) ^ 2 * (k : ℝ) ^ 2)
    (hgap : 1 / (k' : ℝ) ^ 2 ≤ 2 - 2 * u) (hcos : Real.cos θ = u)
    {A1 A2 T gp : ℝ}
    (hout1 : |A1| ≤ Sc * (C_out * (M : ℝ) ^ 50 * (k : ℝ) ^ (-(5 : ℝ) / 2) + C_tail * (k : ℝ) ^ (-(10 : ℝ))))
    (hout2 : |A2| ≤ η1 * (C_out * (M : ℝ) ^ 50 * (k : ℝ) ^ (-(5 : ℝ) / 2) + C_tail * (k : ℝ) ^ (-(10 : ℝ))))
    (htbd : |T| ≤ 2 * ((M : ℝ) + 1) ^ 2 * (k : ℝ) ^ 2 * C_tail * (k : ℝ) ^ (-(50 : ℝ)))
    (hgp_le : gp ≤ -(1 / (100 * (k' : ℝ) * (1 - Real.cos θ) * Real.sqrt (1 - Real.cos θ)))) :
    A1 + A2 - T + η2 * gp ≤ 0 := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk1000r : (1000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1000
  have hη2c_pos : 0 < η2_c := by rw [hη2c_eq]; positivity
  have hη2_pos : 0 < η2 := by rw [hη2_eq]; positivity
  have hguard_out : η2_c * (k : ℝ) / 300 ≤ -(η2 * gp) := by
    have hs_pos : 0 < 1 - Real.cos θ := by rw [hcos]; linarith only [hgap, show 0 < 1 / (k' : ℝ) ^ 2 by positivity]
    have h1sub_le2 : 1 - Real.cos θ ≤ 2 := by linarith only [Real.neg_one_le_cos θ]
    have hden_ub : (1 - Real.cos θ) * Real.sqrt (1 - Real.cos θ) ≤ 3 := by
      have hsq : Real.sqrt (1 - Real.cos θ) ≤ 3 / 2 := (Real.sqrt_le_iff).2 ⟨by norm_num, by linarith only [h1sub_le2]⟩
      nlinarith only [h1sub_le2, hsq, Real.sqrt_nonneg (1 - Real.cos θ)]
    have h1' : 1 / (300 * (k : ℝ)) ≤ 1 / (100 * (k' : ℝ) * (1 - Real.cos θ) * Real.sqrt (1 - Real.cos θ)) := by
      refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
      have hm := mul_le_mul (show 100 * (k' : ℝ) ≤ 100 * (k : ℝ) by linarith only [hk'_le_k]) hden_ub (by positivity) (by positivity)
      linarith only [hm]
    have h2' : η2 * (1 / (300 * (k : ℝ))) = η2_c * (k : ℝ) / 300 := by rw [hη2_eq]; field_simp
    have hm := mul_le_mul_of_nonneg_left (h1'.trans (by linarith only [hgp_le] : 1 / (100 * (k' : ℝ) * (1 - Real.cos θ) * Real.sqrt (1 - Real.cos θ)) ≤ -gp)) hη2_pos.le
    linarith only [hm, h2']
  have herr_out :
      2 * ((M : ℝ) + 1) ^ 2 * (k : ℝ) ^ 2 *
        (C_out * ((M : ℝ) + 1) ^ 50 * (k : ℝ) ^ (-(5 : ℝ) / 2) + 2 * C_tail * (k : ℝ) ^ (-(10 : ℝ))) ≤
      η2_c * (k : ℝ) / 300 := by
    have hM1ge1 : (1 : ℝ) ≤ ((M : ℝ) + 1) ^ 50 := one_le_pow₀ (by linarith only [Nat.cast_nonneg (α := ℝ) M])
    have hk_e : (k : ℝ) ^ (-(10 : ℝ)) ≤ (k : ℝ) ^ (-(5 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hk1000r]) (by norm_num)
    have hbr : C_out * ((M : ℝ) + 1) ^ 50 * (k : ℝ) ^ (-(5 : ℝ) / 2) + 2 * C_tail * (k : ℝ) ^ (-(10 : ℝ)) ≤
        2 * (C_out + C_tail + 1) * ((M : ℝ) + 1) ^ 50 * (k : ℝ) ^ (-(5 : ℝ) / 2) := by
      have hm1 := mul_le_mul_of_nonneg_left hk_e (show 0 ≤ 2 * C_tail by positivity)
      have hm2 := mul_le_mul_of_nonneg_right hM1ge1 (show 0 ≤ 2 * C_tail * (k : ℝ) ^ (-(5 : ℝ) / 2) by positivity)
      have hm3 := mul_le_mul_of_nonneg_right (show C_out ≤ 2 * (C_out + 1) by linarith only [hCout_p])
        (show 0 ≤ ((M : ℝ) + 1) ^ 50 * (k : ℝ) ^ (-(5 : ℝ) / 2) by positivity)
      linarith only [hm1, hm2, hm3]
    calc 2 * ((M : ℝ) + 1) ^ 2 * (k : ℝ) ^ 2 *
          (C_out * ((M : ℝ) + 1) ^ 50 * (k : ℝ) ^ (-(5 : ℝ) / 2) + 2 * C_tail * (k : ℝ) ^ (-(10 : ℝ)))
        ≤ 4 * (C_out + C_tail + 1) * ((M : ℝ) + 1) ^ 52 * ((k : ℝ) ^ (2 : ℝ) * (k : ℝ) ^ (-(5 : ℝ) / 2)) := by
          rw [Real.rpow_two]
          have hm := mul_le_mul_of_nonneg_left hbr (show 0 ≤ 2 * ((M : ℝ) + 1) ^ 2 * (k : ℝ) ^ 2 by positivity)
          linarith only [hm]
      _ ≤ 4 * (C_out + C_tail + 1) * (η2_c / (10 ^ 9 * (C_out + C_tail + 1)) * (k : ℝ)) *
            (k : ℝ) ^ (-(1 : ℝ) / 2) := by
          rw [← Real.rpow_add hkpos, show (2 : ℝ) + -(5 : ℝ) / 2 = -(1 : ℝ) / 2 by norm_num]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM52_bd (by positivity)) (by positivity)
      _ = (4 / 10 ^ 9) * η2_c * ((k : ℝ) * (k : ℝ) ^ (-(1 : ℝ) / 2)) := by field_simp
      _ ≤ η2_c * (k : ℝ) / 300 := by
          have hkh : (k : ℝ) ^ (-(1 : ℝ) / 2) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hk1000r]) (by norm_num)
          have hm1 := mul_le_mul_of_nonneg_left hkh (show 0 ≤ (4 / 10 ^ 9) * η2_c * (k : ℝ) by positivity)
          have hm2 := mul_le_mul_of_nonneg_right (show (4 / 10 ^ 9) * η2_c ≤ η2_c / 300 by linarith only [hη2c_pos]) hkpos.le
          linarith only [hm1, hm2]
  have hcomb_o :
      Sc * (C_out * (M : ℝ) ^ 50 * (k : ℝ) ^ (-(5 : ℝ) / 2) + C_tail * (k : ℝ) ^ (-(10 : ℝ))) +
      η1 * (C_out * (M : ℝ) ^ 50 * (k : ℝ) ^ (-(5 : ℝ) / 2) + C_tail * (k : ℝ) ^ (-(10 : ℝ))) +
      2 * ((M : ℝ) + 1) ^ 2 * (k : ℝ) ^ 2 * C_tail * (k : ℝ) ^ (-(50 : ℝ)) ≤
      2 * ((M : ℝ) + 1) ^ 2 * (k : ℝ) ^ 2 *
        (C_out * ((M : ℝ) + 1) ^ 50 * (k : ℝ) ^ (-(5 : ℝ) / 2) + 2 * C_tail * (k : ℝ) ^ (-(10 : ℝ))) := by
    have hk50 : (k : ℝ) ^ (-(50 : ℝ)) ≤ (k : ℝ) ^ (-(10 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hk1000r]) (by norm_num)
    have hM50 : (M : ℝ) ^ 50 ≤ ((M : ℝ) + 1) ^ 50 := pow_le_pow_left₀ (Nat.cast_nonneg M) (by linarith only) 50
    have hbr : C_out * (M : ℝ) ^ 50 * (k : ℝ) ^ (-(5 : ℝ) / 2) + C_tail * (k : ℝ) ^ (-(10 : ℝ)) ≤
        C_out * ((M : ℝ) + 1) ^ 50 * (k : ℝ) ^ (-(5 : ℝ) / 2) + C_tail * (k : ℝ) ^ (-(10 : ℝ)) := by
      have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM50 hCout_p.le) (Real.rpow_nonneg hkpos.le (-(5 : ℝ) / 2))
      linarith only [hm]
    have h1' : (Sc + η1) * (C_out * (M : ℝ) ^ 50 * (k : ℝ) ^ (-(5 : ℝ) / 2) + C_tail * (k : ℝ) ^ (-(10 : ℝ))) ≤
        2 * ((M : ℝ) + 1) ^ 2 * (k : ℝ) ^ 2 *
        (C_out * ((M : ℝ) + 1) ^ 50 * (k : ℝ) ^ (-(5 : ℝ) / 2) + C_tail * (k : ℝ) ^ (-(10 : ℝ))) :=
      mul_le_mul hSc_add_η1 hbr (by positivity) (by positivity)
    have h2' := mul_le_mul_of_nonneg_left hk50 (show 0 ≤ 2 * ((M : ℝ) + 1) ^ 2 * (k : ℝ) ^ 2 * C_tail by positivity)
    linarith only [h1', h2']
  linarith only [(abs_le.1 hout1).2, (abs_le.1 hout2).2, (abs_le.1 htbd).1, hcomb_o, herr_out, hguard_out]

private lemma dcp_D_F1_err {ε C_in C_out C_tail η2_c : ℝ} {k M : ℕ}
    (hε : 0 < ε) (hCin_p : 0 < C_in) (hCout_p : 0 < C_out) (hCtail_p : 0 < C_tail)
    (hη2c_eq : η2_c = ε / 20000) (hk1000 : 1000 ≤ k)
    (hlg1 : (Real.log (k : ℝ)) ^ 1 ≤ ε / 1000 * (k : ℝ) ^ ((1 : ℝ) / 100))
    (hM1_le : (M : ℝ) + 1 ≤ 200 * Real.log (k : ℝ) / ε)
    (hM4_eps : ((M : ℝ) + 1) ^ 4 ≤ (ε / (10 ^ 9 * (C_in + 1))) * (k : ℝ) ^ ((1 : ℝ) / 2))
    (hM52_bd : ((M : ℝ) + 1) ^ 52 ≤ (η2_c / (10 ^ 9 * (C_out + C_tail + 1))) * (k : ℝ)) :
    2 * ((M : ℝ) + 1) ^ 2 * (k : ℝ) ^ 2 *
      (C_in * ((M : ℝ) + 1) ^ 2 * (k : ℝ) ^ ((131 : ℝ) / 100) + 2 * C_tail * (k : ℝ) ^ (-(50 : ℝ))) ≤
      2 * ε * (k : ℝ) ^ 4 := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk1000r : (1000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1000
  have hη2c_pos : 0 < η2_c := by rw [hη2c_eq]; positivity
  have hA : 2 * ((M : ℝ) + 1) ^ 4 * C_in * ((k : ℝ) ^ 2 * (k : ℝ) ^ ((131 : ℝ) / 100)) ≤ ε * (k : ℝ) ^ 4 := by
    calc _ ≤ 2 * (ε / (10 ^ 9 * (C_in + 1)) * (k : ℝ) ^ ((1 : ℝ) / 2)) * (C_in + 1) * (k : ℝ) ^ ((331 : ℝ) / 100) := by
          have hk331 : (k : ℝ) ^ 2 * (k : ℝ) ^ ((131 : ℝ) / 100) = (k : ℝ) ^ ((331 : ℝ) / 100) := by
            rw [show (k : ℝ) ^ 2 = (k : ℝ) ^ (2 : ℝ) by rw [Real.rpow_two], ← Real.rpow_add hkpos]; norm_num
          rw [hk331]
          exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hM4_eps (by norm_num)) (by linarith only) (by positivity) (by positivity)) (by positivity)
      _ = (2 / 10 ^ 9) * ε * ((k : ℝ) ^ ((1 : ℝ) / 2) * (k : ℝ) ^ ((331 : ℝ) / 100)) := by field_simp
      _ = (2 / 10 ^ 9) * ε * (k : ℝ) ^ ((381 : ℝ) / 100) := by rw [← Real.rpow_add hkpos]; norm_num
      _ ≤ ε * (k : ℝ) ^ 4 := by
          have hke : (k : ℝ) ^ ((381 : ℝ) / 100) ≤ (k : ℝ) ^ 4 := by
            rw [show (k : ℝ) ^ 4 = (k : ℝ) ^ (4 : ℝ) by norm_cast]
            exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hk1000r]) (by norm_num)
          have hm1 := mul_le_mul_of_nonneg_left hke (show 0 ≤ (2 / 10 ^ 9) * ε by positivity)
          have hm2 := mul_le_mul_of_nonneg_right (show (2 / 10 ^ 9) * ε ≤ ε by linarith only [hε]) (show 0 ≤ (k : ℝ) ^ 4 by positivity)
          linarith only [hm1, hm2]
  have hB : 4 * ((M : ℝ) + 1) ^ 2 * C_tail * (k : ℝ) ^ 2 * (k : ℝ) ^ (-(50 : ℝ)) ≤ ε * (k : ℝ) ^ 4 := by
    have hM2k : ((M : ℝ) + 1) ^ 2 ≤ (k : ℝ) := by
      have h2' : Real.log (k : ℝ) ≤ (ε / 1000) * (k : ℝ) ^ ((1 : ℝ) / 100) := by simpa only [pow_one] using hlg1
      have h3' : (k : ℝ) ^ ((1 : ℝ) / 100) ≤ (k : ℝ) ^ ((1 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith only [hk1000r]) (by norm_num)
      have h4' : (M : ℝ) + 1 ≤ (k : ℝ) ^ ((1 : ℝ) / 2) := by
        have hle : 200 * Real.log (k : ℝ) / ε ≤ (k : ℝ) ^ ((1 : ℝ) / 2) := by
          rw [div_le_iff₀ hε]
          have hm1 := mul_le_mul_of_nonneg_left h3' (show 0 ≤ ε / 1000 by positivity)
          have hm2 := mul_le_mul_of_nonneg_right hε.le (Real.rpow_nonneg hkpos.le ((1 : ℝ) / 2))
          linarith only [h2', hm1, hm2]
        linarith only [hM1_le, hle]
      calc ((M : ℝ) + 1) ^ 2 ≤ ((k : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 := pow_le_pow_left₀ (by positivity) h4' 2
        _ = (k : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hkpos.le]; norm_num
    have hct1 : 4 * C_tail ≤ η2_c * (k : ℝ) := by
      have h1' : (1 : ℝ) ≤ (η2_c / (10 ^ 9 * (C_out + C_tail + 1))) * (k : ℝ) :=
        (one_le_pow₀ (by linarith only [Nat.cast_nonneg (α := ℝ) M])).trans hM52_bd
      have h2' : 10 ^ 9 * (C_out + C_tail + 1) ≤ η2_c * (k : ℝ) := by
        have hm := mul_le_mul_of_nonneg_right h1' (show 0 ≤ 10 ^ 9 * (C_out + C_tail + 1) by positivity)
        have hrw : (η2_c / (10 ^ 9 * (C_out + C_tail + 1))) * (k : ℝ) * (10 ^ 9 * (C_out + C_tail + 1)) = η2_c * (k : ℝ) := by field_simp
        linarith only [hm, hrw]
      linarith only [h2', hCout_p, hCtail_p]
    have hk_le : (k : ℝ) * (k : ℝ) ^ 2 * (k : ℝ) ^ (-(50 : ℝ)) ≤ 1 := by
      rw [show (k : ℝ) * (k : ℝ) ^ 2 = (k : ℝ) ^ (3 : ℝ) by rw [show (k : ℝ) ^ 2 = (k : ℝ) ^ (2 : ℝ) by rw [Real.rpow_two], ← Real.rpow_one_add' hkpos.le (by norm_num)]; norm_num,
        ← Real.rpow_add hkpos]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hk1000r]) (by norm_num)
    have hrew : 4 * ((M : ℝ) + 1) ^ 2 * C_tail * (k : ℝ) ^ 2 * (k : ℝ) ^ (-(50 : ℝ)) =
        4 * C_tail * (((M : ℝ) + 1) ^ 2 * (k : ℝ) ^ 2 * (k : ℝ) ^ (-(50 : ℝ))) := by ring
    rw [hrew]
    calc _ ≤ (η2_c * (k : ℝ)) * 1 := mul_le_mul hct1 (by
            have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM2k (by positivity : 0 ≤ (k : ℝ) ^ 2)) (by positivity : 0 ≤ (k : ℝ) ^ (-(50 : ℝ)))
            exact this.trans hk_le) (by positivity) (by positivity)
      _ ≤ ε * (k : ℝ) ^ 4 := by
          rw [mul_one, hη2c_eq]
          have h1k : (k : ℝ) ≤ (k : ℝ) ^ 4 := by
            have h13 : (1 : ℝ) ≤ (k : ℝ) ^ 3 := one_le_pow₀ (by linarith only [hk1000r])
            have hm := mul_le_mul_of_nonneg_left h13 hkpos.le
            linarith only [hm]
          have hm1 := mul_le_mul_of_nonneg_left h1k (show 0 ≤ ε / 20000 by positivity)
          have hm2 := mul_le_mul_of_nonneg_right (show ε / 20000 ≤ ε by linarith only [hε]) (show 0 ≤ (k : ℝ) ^ 4 by positivity)
          linarith only [hm1, hm2]
  linarith only [hA, hB]

private lemma dcp_sum_odd_eq (n : ℕ) :
    ∑ l ∈ Finset.range (n + 1), (2 * (l : ℝ) + 1) = ((n : ℝ) + 1) ^ 2 := by
  induction n with
  | zero => simp
  | succ r ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma dcp_D_a0_bound {P : ℕ → ℝ → ℝ} (h0 : ∀ t, P 0 t = 1) (h1 : ∀ t, P 1 t = t)
    (hrec : ∀ (l : ℕ) (t : ℝ), ((l : ℝ) + 2) * P (l + 2) t = (2 * (l : ℝ) + 3) * t * P (l + 1) t - ((l : ℝ) + 1) * P l t)
    {ε Cf1 η1 η2 r : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 1 / 32)
    (hη1_pos : 0 < η1) (hη2_pos : 0 < η2)
    {k N M L : ℕ} (hk1000 : 1000 ≤ k) (hM1 : 1 ≤ M) (hL_eq : L = M * k)
    (hk_cf1 : Cf1 / ε ≤ (k : ℝ))
    (hlg3 : (Real.log (k : ℝ)) ^ 3 ≤ ε / (10 ^ 9 * (200 / ε) ^ 3) * (k : ℝ) ^ ((1 : ℝ) / 2))
    (hM1_le : (M : ℝ) + 1 ≤ 200 * Real.log (k : ℝ) / ε)
    (hN_head : ∀ l ≤ k, 1 - legKernelH N l ≤ ε ^ 2 / 20)
    {g_b : ℝ → ℝ} (hgb_lip : ∀ x : ℝ, |g_b x - 1| ≤ Cf1 * |x|)
    {b1 c : ℕ → ℝ} (hb1s : Summable (fun l => |b1 l|))
    (hb1_F1 : (∑' l, b1 l * P l 1) = r)
    (hb1_neg : ∀ l > k, b1 l ≤ 0) (hb1_abs : ∀ l, |b1 l| ≤ 2 * (l : ℝ) + 1)
    (hc_eq : ∀ l, c l = if l ≤ L then legKernelH N l * b1 l else 0)
    (hSc_ub : ∑ l ∈ Finset.range (L + 1), |c l| ≤ ((M : ℝ) + 1) ^ 2 * (k : ℝ) ^ 2)
    (hr_lb : (k : ℝ) ^ 2 / 8 ≤ r) {gp0 : ℝ} (hgp0_nn : 0 ≤ gp0) :
    (1 - 3 * ε) * r ≤
      g_b ((1 / 2) / (2 * Real.pi * (k : ℝ))) *
        (∑ l ∈ Finset.range (L + 1), c l * besselJ0 ((l : ℝ) / (k : ℝ) ^ 2 * (1 / 2))) +
      η1 * g_b ((1 / 2) / (2 * Real.pi * (k : ℝ))) + η2 * gp0 := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk1000r : (1000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1000
  have hgb_lb : 1 - ε ≤ g_b ((1 / 2) / (2 * Real.pi * (k : ℝ))) := by
    have hlip := hgb_lip ((1 / 2) / (2 * Real.pi * (k : ℝ)))
    rw [abs_of_pos (show 0 < (1 / 2) / (2 * Real.pi * (k : ℝ)) by positivity)] at hlip
    have hcf : Cf1 * ((1 / 2) / (2 * Real.pi * (k : ℝ))) ≤ ε := by
      have h1c : Cf1 ≤ ε * (k : ℝ) := (div_le_iff₀' hε).1 hk_cf1
      rw [show Cf1 * ((1 / 2) / (2 * Real.pi * (k : ℝ))) = Cf1 / (4 * Real.pi * (k : ℝ)) by ring,
        div_le_iff₀ (by positivity)]
      have h2c : (1 : ℝ) ≤ 4 * Real.pi := by linarith only [Real.pi_gt_three]
      have h3c := mul_le_mul_of_nonneg_right h2c (show 0 ≤ ε * (k : ℝ) by positivity)
      linarith only [h1c, h3c]
    linarith only [(abs_le.1 hlip).1, hcf]
  have hsum_c_lb : (1 - ε) * r ≤ ∑ l ∈ Finset.range (L + 1), c l := by
    have h1s : Summable (fun l => if l ≤ k then b1 l else 0) :=
      summable_of_ne_finset_zero (s := Finset.range (k + 1)) fun l hl => by
        simp [show ¬ l ≤ k by simp only [Finset.mem_range, not_lt] at hl; omega]
    have h2s : Summable (fun l => if l ≤ k then 0 else b1 l) :=
      hb1s.of_norm_bounded fun l => by split_ifs <;> [simp; exact le_refl _]
    have hb1_split : r = (∑ l ∈ Finset.range (k + 1), b1 l) + (∑' l : ℕ, if l ≤ k then 0 else b1 l) := by
      calc r = ∑' l, b1 l * P l 1 := hb1_F1.symm
        _ = ∑' l, b1 l := tsum_congr fun l => by rw [leg_one h0 h1 hrec, mul_one]
        _ = ∑' l, ((if l ≤ k then b1 l else 0) + (if l ≤ k then 0 else b1 l)) :=
            tsum_congr fun l => by split_ifs <;> ring
        _ = (∑' l, if l ≤ k then b1 l else 0) + (∑' l, if l ≤ k then 0 else b1 l) := h1s.tsum_add h2s
        _ = (∑ l ∈ Finset.range (k + 1), b1 l) + (∑' l, if l ≤ k then 0 else b1 l) := by
            congr 1
            rw [tsum_eq_sum (s := Finset.range (k + 1)) fun l hl => by
              simp [show ¬ l ≤ k by simp only [Finset.mem_range, not_lt] at hl; omega]]
            exact Finset.sum_congr rfl fun l hm => by simp [Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)]
    have hk_le_L : k ≤ L := by rw [hL_eq]; exact Nat.le_mul_of_pos_left k hM1
    have hhead_diff : ∑ l ∈ Finset.range (k + 1), (b1 l - c l) ≤ ε * r := by
      calc ∑ l ∈ Finset.range (k + 1), (b1 l - c l)
          ≤ ∑ l ∈ Finset.range (k + 1), (ε ^ 2 / 20) * (2 * (l : ℝ) + 1) := by
            refine Finset.sum_le_sum fun l hl => ?_
            have hlk : l ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
            have hlL : l ≤ L := hlk.trans hk_le_L
            simp only [hc_eq l, hlL, ↓reduceIte]
            rw [show b1 l - legKernelH N l * b1 l = (1 - legKernelH N l) * b1 l by ring]
            have hnh := hN_head l hlk
            have hnn : 0 ≤ 1 - legKernelH N l := by linarith only [(legKernelH_bounds N l).2.1]
            exact (mul_le_mul_of_nonneg_left (le_abs_self _) hnn).trans
              (mul_le_mul hnh (hb1_abs l) (abs_nonneg _) (by positivity))
        _ = (ε ^ 2 / 20) * ((k : ℝ) + 1) ^ 2 := by rw [← Finset.mul_sum, dcp_sum_odd_eq k]
        _ ≤ (ε / 8) * (k : ℝ) ^ 2 := by
            have hk1sq : ((k : ℝ) + 1) ^ 2 ≤ 2 * (k : ℝ) ^ 2 := by nlinarith only [hk1000r]
            have he2 : ε ^ 2 / 20 * 2 ≤ ε / 8 := by nlinarith only [hε, hε_le]
            have hm1 := mul_le_mul_of_nonneg_left hk1sq (show 0 ≤ ε ^ 2 / 20 by positivity)
            have hm2 := mul_le_mul_of_nonneg_right he2 (sq_nonneg (k : ℝ))
            linarith only [hm1, hm2]
        _ ≤ ε * r := by
            have hm := mul_le_mul_of_nonneg_left hr_lb hε.le
            linarith only [hm]
    have hsplit_c : ∑ l ∈ Finset.range (L + 1), c l =
        (∑ l ∈ Finset.range (k + 1), c l) + ∑ l ∈ Finset.Ico (k + 1) (L + 1), c l := by
      have hrw : Finset.range (L + 1) = Finset.range (k + 1) ∪ Finset.Ico (k + 1) (L + 1) := by
        ext l; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdj : Disjoint (Finset.range (k + 1)) (Finset.Ico (k + 1) (L + 1)) :=
        Finset.disjoint_left.2 fun l h1 h2 => by have := Finset.mem_range.1 h1; have := (Finset.mem_Ico.1 h2).1; omega
      rw [hrw, Finset.sum_union hdj]
    have htail_cmp : ∑' l : ℕ, (if l ≤ k then 0 else b1 l) ≤ ∑ l ∈ Finset.Ico (k + 1) (L + 1), c l := by
      have h3s : Summable (fun l : ℕ => if l ≤ k then 0 else c l) :=
        summable_of_ne_finset_zero (s := Finset.Ico (k + 1) (L + 1)) fun l hl => by
          simp only [Finset.mem_Ico, not_and_or, not_le, not_lt] at hl
          rcases hl with h1' | h2'
          · simp [show l ≤ k by omega]
          · simp [hc_eq l, show ¬ l ≤ L by omega]
      rw [show ∑ l ∈ Finset.Ico (k + 1) (L + 1), c l = ∑' l : ℕ, if l ≤ k then 0 else c l from by
        rw [tsum_eq_sum (s := Finset.Ico (k + 1) (L + 1)) fun l hl => by
          simp only [Finset.mem_Ico, not_and_or, not_le, not_lt] at hl
          rcases hl with h1' | h2'
          · simp [show l ≤ k by omega]
          · simp [hc_eq l, show ¬ l ≤ L by omega]]
        exact Finset.sum_congr rfl fun l hl => by simp [show ¬ l ≤ k by have := (Finset.mem_Ico.1 hl).1; omega]]
      refine h2s.tsum_le_tsum (fun l => ?_) h3s
      split_ifs with hlk
      · exact le_refl 0
      · rw [hc_eq l]; split_ifs with hlL
        · have hbneg := hb1_neg l (by omega)
          have hm := mul_le_mul_of_nonpos_right (legKernelH_bounds N l).2.1 hbneg
          linarith only [hm]
        · exact hb1_neg l (by omega)
    rw [Finset.sum_sub_distrib] at hhead_diff
    linarith only [hb1_split, hsplit_c, hhead_diff, htail_cmp]
  have hj_err : |(∑ l ∈ Finset.range (L + 1), c l * besselJ0 ((l : ℝ) / (k : ℝ) ^ 2 * (1 / 2))) -
      (∑ l ∈ Finset.range (L + 1), c l)| ≤ ε * r := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hrw_c : ∀ l, c l * besselJ0 ((l : ℝ) / (k : ℝ) ^ 2 * (1 / 2)) - c l = c l * (besselJ0 ((l : ℝ) / (k : ℝ) ^ 2 * (1 / 2)) - 1) := fun _ => by ring
    simp_rw [hrw_c]
    calc ∑ l ∈ Finset.range (L + 1), |c l * (besselJ0 ((l : ℝ) / (k : ℝ) ^ 2 * (1 / 2)) - 1)|
        ≤ ∑ l ∈ Finset.range (L + 1), |c l| * ((M : ℝ) / (2 * (k : ℝ))) := by
          refine Finset.sum_le_sum fun l hl => ?_
          rw [abs_mul]
          have hd := besselJ0_abs_sub_le ((l : ℝ) / (k : ℝ) ^ 2 * (1 / 2)) 0
          have hjb0 : besselJ0 0 = 1 := by unfold besselJ0; simp
          rw [hjb0, sub_zero, abs_of_nonneg (show 0 ≤ (l : ℝ) / (k : ℝ) ^ 2 * (1 / 2) by positivity)] at hd
          have hlr : (l : ℝ) ≤ (M : ℝ) * (k : ℝ) := by
            have hlL : l ≤ L := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
            rw [hL_eq] at hlL; exact_mod_cast hlL
          have hbd : (l : ℝ) / (k : ℝ) ^ 2 * (1 / 2) ≤ (M : ℝ) / (2 * (k : ℝ)) := by
            rw [show (l : ℝ) / (k : ℝ) ^ 2 * (1 / 2) = (l : ℝ) / (2 * (k : ℝ) ^ 2) by ring,
              div_le_div_iff₀ (by positivity) (by positivity)]
            have hm := mul_le_mul_of_nonneg_right hlr (show 0 ≤ 2 * (k : ℝ) by positivity)
            linarith only [hm]
          exact mul_le_mul_of_nonneg_left (hd.trans hbd) (abs_nonneg _)
      _ = (∑ l ∈ Finset.range (L + 1), |c l|) * ((M : ℝ) / (2 * (k : ℝ))) := by rw [← Finset.sum_mul]
      _ ≤ (((M : ℝ) + 1) ^ 2 * (k : ℝ) ^ 2) * (((M : ℝ) + 1) / (2 * (k : ℝ))) :=
          mul_le_mul hSc_ub (div_le_div_of_nonneg_right (by linarith only) (by positivity)) (by positivity) (by positivity)
      _ = ((M : ℝ) + 1) ^ 3 * (k : ℝ) / 2 := by field_simp
      _ ≤ ε * (k : ℝ) ^ 2 / 8 := by
          have hM3 : ((M : ℝ) + 1) ^ 3 ≤ (200 / ε) ^ 3 * (Real.log (k : ℝ)) ^ 3 := by
            calc ((M : ℝ) + 1) ^ 3 ≤ (200 * Real.log (k : ℝ) / ε) ^ 3 := pow_le_pow_left₀ (by positivity) hM1_le 3
              _ = (200 / ε) ^ 3 * (Real.log (k : ℝ)) ^ 3 := by ring
          have h1' : ((M : ℝ) + 1) ^ 3 ≤ (ε / 10 ^ 9) * (k : ℝ) ^ ((1 : ℝ) / 2) := by
            calc ((M : ℝ) + 1) ^ 3 ≤ (200 / ε) ^ 3 * (ε / (10 ^ 9 * (200 / ε) ^ 3) * (k : ℝ) ^ ((1 : ℝ) / 2)) :=
                  hM3.trans (mul_le_mul_of_nonneg_left hlg3 (by positivity))
              _ = (ε / 10 ^ 9) * (k : ℝ) ^ ((1 : ℝ) / 2) := by field_simp
          have hkh : (k : ℝ) ^ ((1 : ℝ) / 2) ≤ (k : ℝ) := by
            have := Real.rpow_le_rpow_of_exponent_le (by linarith only [hk1000r] : (1 : ℝ) ≤ k) (by norm_num : (1 : ℝ) / 2 ≤ 1)
            rwa [Real.rpow_one] at this
          have h2' : ((M : ℝ) + 1) ^ 3 ≤ (ε / 4) * (k : ℝ) := by
            have hm1 := mul_le_mul_of_nonneg_left hkh (show 0 ≤ ε / 10 ^ 9 by positivity)
            have hm2 := mul_le_mul_of_nonneg_right (show ε / 10 ^ 9 ≤ ε / 4 by linarith only [hε]) hkpos.le
            linarith only [h1', hm1, hm2]
          have hm := mul_le_mul_of_nonneg_right h2' hkpos.le
          linarith only [hm]
      _ ≤ ε * r := by
          have hm := mul_le_mul_of_nonneg_left hr_lb hε.le
          linarith only [hm]
  have hinner_lb : (1 - 2 * ε) * r ≤
      (∑ l ∈ Finset.range (L + 1), c l * besselJ0 ((l : ℝ) / (k : ℝ) ^ 2 * (1 / 2))) + η1 := by
    linarith only [hsum_c_lb, (abs_le.1 hj_err).1, hη1_pos]
  have hgpos : 0 < g_b ((1 / 2) / (2 * Real.pi * (k : ℝ))) := by linarith only [hgb_lb, hε_le]
  have hr_nn : 0 ≤ r := le_trans (by positivity) hr_lb
  have h1e : (1 - 3 * ε) * r ≤ (1 - ε) * ((1 - 2 * ε) * r) := by
    have hm := mul_le_mul_of_nonneg_right (show 1 - 3 * ε ≤ (1 - ε) * (1 - 2 * ε) by nlinarith only [sq_nonneg ε]) hr_nn
    linarith only [hm]
  have h2e : (1 - ε) * ((1 - 2 * ε) * r) ≤ g_b ((1 / 2) / (2 * Real.pi * (k : ℝ))) * ((1 - 2 * ε) * r) :=
    mul_le_mul_of_nonneg_right hgb_lb (mul_nonneg (by linarith only [hε_le]) hr_nn)
  have h3e := mul_le_mul_of_nonneg_left hinner_lb hgpos.le
  have hgp0 := mul_nonneg hη2_pos.le hgp0_nn
  linarith only [h1e, h2e, h3e, hgp0]

private lemma dcp_D_main_b {P : ℕ → ℝ → ℝ} (h0 : ∀ t, P 0 t = 1) (h1 : ∀ t, P 1 t = t)
    (hrec : ∀ (l : ℕ) (t : ℝ), ((l : ℝ) + 2) * P (l + 2) t = (2 * (l : ℝ) + 3) * t * P (l + 1) t - ((l : ℝ) + 1) * P l t)
    {ε C_in C_out C_tail Ψ₀ η1_c η2_c Cf1 : ℝ}
    (hε : 0 < ε) (hε_le : ε ≤ 1 / 32)
    (hCin_p : 0 < C_in) (hCout_p : 0 < C_out) (hCtail_p : 0 < C_tail)
    (hΨ₀_eq : Ψ₀ = max ((bumpPsi ε hε 0).re) 1) (hΨ₀_ge1 : 1 ≤ Ψ₀) (hΨ₀_pos : 0 < Ψ₀)
    (hη1c_eq : η1_c = ε / (16 * Real.pi * Ψ₀)) (hη2c_eq : η2_c = ε / 20000)
    (hg0_lip : ∀ r : ℝ, |((𝓕 (bumpPsi ε hε) (r : ℂ)).re) - 1| ≤ Cf1 * |r|)
    {k k' N M L : ℕ}
    (hk1000 : 1000 ≤ k) (hkpos : (0 : ℝ) < (k : ℝ))
    (hk_big : 10 ^ 8 / ε ^ 4 ≤ (k : ℝ)) (hk_cf1 : Cf1 / ε ≤ (k : ℝ)) (hk_psi : 1000 * Ψ₀ / ε ≤ (k : ℝ))
    (hlog_ge1 : (1 : ℝ) ≤ Real.log (k : ℝ))
    (hlg1 : (Real.log (k : ℝ)) ^ 1 ≤ ε / 1000 * (k : ℝ) ^ ((1 : ℝ) / 100))
    (hlg2 : (Real.log (k : ℝ)) ^ 2 ≤ η2_c / (10 ^ 9 * (C_in + 1) * (200 / ε) ^ 2) * (k : ℝ) ^ ((1 : ℝ) / 10))
    (hlg3 : (Real.log (k : ℝ)) ^ 3 ≤ min η1_c ε / (10 ^ 9 * (200 / ε) ^ 3) * (k : ℝ) ^ ((1 : ℝ) / 2))
    (hlg4 : (Real.log (k : ℝ)) ^ 4 ≤ ε / (10 ^ 9 * (C_in + 1) * (200 / ε) ^ 4) * (k : ℝ) ^ ((1 : ℝ) / 2))
    (hlg4b : (Real.log (k : ℝ)) ^ 4 ≤ η2_c / (10 ^ 9 * (C_in + 1) * (200 / ε) ^ 4) * (k : ℝ) ^ ((1 : ℝ) / 5))
    (hlg52 : (Real.log (k : ℝ)) ^ 52 ≤ η2_c / (10 ^ 9 * (C_out + C_tail + 1) * (200 / ε) ^ 52) * (k : ℝ) ^ (1 : ℝ))
    (hrad_k : |((∑ l ∈ Finset.range (Nat.ceil (ε * (k : ℝ)) + 1),
      (2 * (l : ℝ) + 1) * (bumpPsi ε hε (((l : ℝ) / (k : ℝ) : ℝ) : ℂ)).re) / ((k : ℝ) ^ 2 / Real.pi)) - 1| ≤ ε)
    (hk'_ge10 : 10 ≤ k') (hk'_pos : (0 : ℝ) < (k' : ℝ)) (hk'_le_k : (k' : ℝ) ≤ (k : ℝ))
    (hk'_ratio : (1 + 2 * ε) * (k' : ℝ) ≤ (k : ℝ))
    (hN_eq : N = Nat.ceil (40 * (k : ℝ) ^ 2 * Real.log (k : ℝ) / ε ^ 2))
    (_hM_eq : M = Nat.ceil (60 * Real.log (k : ℝ) / ε)) (hL_eq : L = M * k)
    (hM1 : 1 ≤ M) (hM_le : (M : ℝ) ≤ 100 * Real.log (k : ℝ) / ε) (hMk : M ≤ k)
    (hN_ge : 40 * (k : ℝ) ^ 2 * Real.log (k : ℝ) / ε ^ 2 ≤ (N : ℝ))
    (hN_tail : ∀ l, L < l → l ≤ N → legKernelH N l ≤ (k : ℝ) ^ (-(40 : ℝ)))
    (hN_head : ∀ l ≤ k, 1 - legKernelH N l ≤ ε ^ 2 / 20)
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
    (hC_bdd : BddBelow {r : ℝ | ∃ a : ℕ → ℝ, (Summable (fun l => |a l|) ∧ 0 < a 0) ∧
      r = (∑' l, a l * P l 1) / a 0 ∧
      (∀ u ∈ Set.Icc (-1) 1, 1 / (k' : ℝ) ^ 2 ≤ 2 - 2 * u → ∑' l, a l * P l u ≤ 0) ∧ (∀ l, 0 ≤ a l)})
    {r : ℝ}
    (hr : r ∈ {r : ℝ | ∃ b : ℕ → ℝ, (Summable (fun l => |b l|) ∧ 0 < b 0) ∧ r = (∑' l, b l * P l 1) / b 0 ∧
      (∀ u ∈ Set.Icc (-1) 1, 0 ≤ ∑' l, b l * P l u) ∧ (∀ l > k, b l ≤ 0)})
    (hr_lb : (k : ℝ) ^ 2 / 8 ≤ r) :
    sInf {r : ℝ | ∃ a : ℕ → ℝ, (Summable (fun l => |a l|) ∧ 0 < a 0) ∧ r = (∑' l, a l * P l 1) / a 0 ∧
      (∀ u ∈ Set.Icc (-1) 1, 1 / (k' : ℝ) ^ 2 ≤ 2 - 2 * u → ∑' l, a l * P l u ≤ 0) ∧ (∀ l, 0 ≤ a l)} * r ≤
      (1 + 16 * ε) * 4 * (k : ℝ) ^ 4 := by
  let F := fun (a : ℕ → ℝ) (u : ℝ) => ∑' l, a l * P l u
  let ok := fun a : ℕ → ℝ => Summable (fun l => |a l|) ∧ 0 < a 0
  have hF_eval : ∀ (a : ℕ → ℝ) (u : ℝ), u ∈ Set.Icc (-1) 1 → Summable (fun l => |a l|) → Summable (fun l => a l * P l u) :=
    (dcp_basic_props h0 h1 hrec).1
  have hr_mem := hr
  rcases hr_mem with ⟨b, ⟨hbs, hb0⟩, hr_eq, hbnn, hbneg⟩
  -- Normalize b₀ = 1!
  let b1 : ℕ → ℝ := fun l => b l / b 0
  have hb1s : Summable (fun l => |b1 l|) := (hbs.div_const (b 0)).congr fun l => by
    dsimp [b1]; rw [abs_div, abs_of_pos hb0]
  have hb1_0 : b1 0 = 1 := div_self hb0.ne'
  have hb1_nn : ∀ u ∈ Set.Icc (-1) 1, 0 ≤ F b1 u := fun u hu => by
    dsimp [F, b1]; simp_rw [div_mul_eq_mul_div, tsum_div_const]
    exact div_nonneg (hbnn u hu) hb0.le
  have hb1_neg : ∀ l > k, b1 l ≤ 0 := fun l hl => div_nonpos_of_nonpos_of_nonneg (hbneg l hl) hb0.le
  have hb1_abs : ∀ l, |b1 l| ≤ 2 * (l : ℝ) + 1 := fun l => by
    have := leg_coeff_abs_le h0 h1 hrec hb1s hb1_nn l; rwa [hb1_0, mul_one] at this
  have hb1_F1 : F b1 1 = r := by
    rw [hr_eq]; dsimp [F, b1]; simp_rw [div_mul_eq_mul_div, tsum_div_const]
  -- Smoothed truncated sequence c_l := h_N(l) * b1_l for l ≤ L, 0 for l > L
  let c : ℕ → ℝ := fun l => if l ≤ L then legKernelH N l * b1 l else 0
  have hKL_neg : ∀ l > k, c l ≤ 0 := fun l hl => by
    dsimp [c]; split_ifs
    · exact mul_nonpos_of_nonneg_of_nonpos (legKernelH_bounds N l).1 (hb1_neg l hl)
    · exact le_refl 0
  have hSc_ub : ∑ l ∈ Finset.range (L + 1), |c l| ≤ ((M : ℝ) + 1) ^ 2 * (k : ℝ) ^ 2 := by
    calc ∑ l ∈ Finset.range (L + 1), |c l|
        ≤ ∑ l ∈ Finset.range (L + 1), (2 * (l : ℝ) + 1) := by
          refine Finset.sum_le_sum fun l hl => ?_
          have hle : l ≤ L := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
          simp only [c, hle, ↓reduceIte, abs_mul, abs_of_nonneg (legKernelH_bounds N l).1]
          exact (mul_le_mul (legKernelH_bounds N l).2.1 (hb1_abs l) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      _ = ((L : ℝ) + 1) ^ 2 := dcp_sum_odd_eq L
      _ ≤ ((M : ℝ) + 1) ^ 2 * (k : ℝ) ^ 2 := by
          have hk1r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
          have hL1 : (L : ℝ) + 1 ≤ ((M : ℝ) + 1) * (k : ℝ) := by rw [hL_eq]; push_cast; linarith only [hk1r]
          have hsq := pow_le_pow_left₀ (by positivity) hL1 2
          linarith only [hsq, show (((M : ℝ) + 1) * (k : ℝ)) ^ 2 = ((M : ℝ) + 1) ^ 2 * (k : ℝ) ^ 2 by ring]
  -- f_k(x) := ∑_{l=0}^L c_l circleAvgPsi ε (l/k) x satisfies:
  -- (1) f_k(x) ≤ 0 for ‖x‖ ≥ 1 + ε,
  -- (2) f_k(0) ≤ (1 + ε) k^2 / π,
  -- (3) ∑_{l=0}^L c_l P_l(cos θ) ≥ -O(k^{-30}) for all θ!
  have hfk_neg : ∀ x : ℂ, 1 + ε ≤ ‖x‖ →
      ∑ l ∈ Finset.range (L + 1), c l * circleAvgPsi ε hε ((l : ℝ) / (k : ℝ)) x ≤ 0 := fun x hx =>
    Finset.sum_nonpos fun l _ => by
      by_cases hlk : l ≤ k
      · have hzero := circleAvgPsi_zero_of_le ε hε (by positivity : 0 ≤ (l : ℝ) / (k : ℝ))
          (by
            have : (l : ℝ) / (k : ℝ) ≤ 1 := by rw [div_le_one hkpos]; exact_mod_cast hlk
            linarith)
        rw [hzero, mul_zero]
      · exact mul_nonpos_of_nonpos_of_nonneg (hKL_neg l (by omega)) (circleAvgPsi_nonneg _ _ _ _)
  have hfk_0 : ∑ l ∈ Finset.range (L + 1), c l * circleAvgPsi ε hε ((l : ℝ) / (k : ℝ)) 0 ≤
      (1 + ε) * ((k : ℝ) ^ 2 / Real.pi) := by
    have h1' : ∑ l ∈ Finset.range (L + 1), c l * circleAvgPsi ε hε ((l : ℝ) / (k : ℝ)) 0 ≤
        ∑ l ∈ Finset.range (Nat.ceil (ε * (k : ℝ)) + 1),
          (2 * (l : ℝ) + 1) * (bumpPsi ε hε (((l : ℝ) / (k : ℝ) : ℝ) : ℂ)).re := by
      have hsupp : ∀ l ∈ Finset.range (L + 1), l > Nat.ceil (ε * (k : ℝ)) →
          c l * circleAvgPsi ε hε ((l : ℝ) / (k : ℝ)) 0 = 0 := fun l _ hgt => by
        rw [circleAvgPsi_zero_at_origin]
        have hge : ε ≤ (l : ℝ) / (k : ℝ) := by
          rw [le_div_iff₀ hkpos]; exact (Nat.le_ceil _).trans (by exact_mod_cast hgt.le)
        have : ε ≤ ‖(((l : ℝ) / (k : ℝ) : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hge
        have hz : bumpPsi ε hε (((l : ℝ) / (k : ℝ) : ℝ) : ℂ) = 0 := bumpPsi_zero_of_le ε hε this
        exact mul_eq_zero_of_right _ (by exact_mod_cast congrArg Complex.re hz)
      calc ∑ l ∈ Finset.range (L + 1), c l * circleAvgPsi ε hε ((l : ℝ) / (k : ℝ)) 0
          ≤ ∑ l ∈ Finset.range (L + 1),
              (if l ≤ Nat.ceil (ε * (k : ℝ)) then (2 * (l : ℝ) + 1) * (bumpPsi ε hε (((l : ℝ) / (k : ℝ) : ℝ) : ℂ)).re else 0) := by
            refine Finset.sum_le_sum fun l hl => ?_
            split_ifs with hle
            · rw [circleAvgPsi_zero_at_origin]
              have hcl : c l ≤ 2 * (l : ℝ) + 1 := by
                dsimp [c]; split_ifs
                · have hb1_le : b1 l ≤ 2 * (l : ℝ) + 1 := (le_abs_self _).trans (hb1_abs l)
                  calc legKernelH N l * b1 l ≤ legKernelH N l * (2 * (l : ℝ) + 1) :=
                        mul_le_mul_of_nonneg_left hb1_le (legKernelH_bounds N l).1
                    _ ≤ 1 * (2 * (l : ℝ) + 1) :=
                        mul_le_mul_of_nonneg_right (legKernelH_bounds N l).2.1 (by positivity)
                    _ = 2 * (l : ℝ) + 1 := one_mul _
                · positivity
              exact mul_le_mul_of_nonneg_right hcl (bumpPsi_real_nonneg ε hε _).2
            · rw [hsupp l hl (by omega)]
        _ ≤ ∑ l ∈ Finset.range (Nat.ceil (ε * (k : ℝ)) + 1),
              (2 * (l : ℝ) + 1) * (bumpPsi ε hε (((l : ℝ) / (k : ℝ) : ℝ) : ℂ)).re := by
            have hsub : ∀ l, l ∈ Finset.range (L + 1) → l ≤ Nat.ceil (ε * (k : ℝ)) →
                l ∈ Finset.range (Nat.ceil (ε * (k : ℝ)) + 1) := fun l _ h => Finset.mem_range.2 (by omega)
            calc _ = ∑ l ∈ (Finset.range (L + 1)).filter (· ≤ Nat.ceil (ε * (k : ℝ))),
                      (2 * (l : ℝ) + 1) * (bumpPsi ε hε (((l : ℝ) / (k : ℝ) : ℝ) : ℂ)).re := by
                    rw [Finset.sum_filter]
              _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
                    (fun l hl => hsub l (Finset.mem_filter.1 hl).1 (Finset.mem_filter.1 hl).2)
                    (fun l _ _ => mul_nonneg (by positivity) (bumpPsi_real_nonneg ε hε _).2)
    have h2' := (abs_le.1 hrad_k).2
    have hpos_d : 0 < (k : ℝ) ^ 2 / Real.pi := by positivity
    have h2'' := (div_le_iff₀ hpos_d).1 (by linarith only [h2'] :
      (∑ l ∈ Finset.range (Nat.ceil (ε * (k : ℝ)) + 1),
        (2 * (l : ℝ) + 1) * (bumpPsi ε hε (((l : ℝ) / (k : ℝ) : ℝ) : ℂ)).re) / ((k : ℝ) ^ 2 / Real.pi) ≤ 1 + ε)
    linarith only [h1', h2'']
  -- Construct candidate a' ∈ C(k')!
  obtain ⟨hgs, hgnn, hg0, hg1, hgle⟩ := poisson_guard_bounds h0 h1 hrec hk'_ge10
  let g_p : ℕ → ℝ := fun m => (2 * (m : ℝ) + 1) * ((1 - 1 / (50 * (k' : ℝ))) ^ m - (1 / 2) * (1 - 1 / (k' : ℝ)) ^ m)
  let η1 : ℝ := η1_c * (k : ℝ) ^ 2
  let η2 : ℝ := η2_c * (k : ℝ) ^ 2
  let K : ℕ := k * Nat.ceil ((k : ℝ) ^ ((1 : ℝ) / 100))
  let θ₀ : ℝ := (k : ℝ) ^ (-(85 : ℝ) / 100)
  let g_b : ℝ → ℝ := fun r => (𝓕 (bumpPsi ε hε) (r : ℂ)).re
  let h_fn : ℝ → ℝ := fun t => g_b (t / (2 * Real.pi * (k : ℝ))) *
    ∑ l ∈ Finset.range (L + 1), c l * besselJ0 ((l : ℝ) / (k : ℝ) ^ 2 * t)
  let a' : ℕ → ℝ := fun m =>
    (if m ≤ K then (2 * (m : ℝ) + 1) * (h_fn ((m : ℝ) + 1 / 2) +
      η1 * g_b (((m : ℝ) + 1 / 2) / (2 * Real.pi * (k : ℝ)))) else 0) +
    η2 * g_p m
  -- Useful auxiliary bounds on K, M, S_c, c, and tail
  have hK_le_r : (K : ℝ) ≤ 2 * (k : ℝ) ^ ((101 : ℝ) / 100) := by
    dsimp [K]; push_cast
    have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ (k : ℝ) ^ ((1 : ℝ) / 100))
    have hk1r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    have hge1 : (1 : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / 100) := Real.one_le_rpow hk1r (by norm_num)
    calc (k : ℝ) * (Nat.ceil ((k : ℝ) ^ ((1 : ℝ) / 100)) : ℝ)
        ≤ (k : ℝ) * (2 * (k : ℝ) ^ ((1 : ℝ) / 100)) := mul_le_mul_of_nonneg_left (by linarith only [hlt, hge1]) hkpos.le
      _ = 2 * ((k : ℝ) ^ (1 : ℝ) * (k : ℝ) ^ ((1 : ℝ) / 100)) := by rw [Real.rpow_one]; ring
      _ = 2 * (k : ℝ) ^ ((101 : ℝ) / 100) := by rw [← Real.rpow_add hkpos]; norm_num
  have hM1_le : (M : ℝ) + 1 ≤ 200 * Real.log (k : ℝ) / ε := by
    have h1' : (1 : ℝ) ≤ 100 * Real.log (k : ℝ) / ε := by
      rw [le_div_iff₀ hε]; nlinarith only [hε_le, hlog_ge1]
    linarith only [hM_le, h1', show 100 * Real.log (k : ℝ) / ε + 100 * Real.log (k : ℝ) / ε = 200 * Real.log (k : ℝ) / ε by ring]
  have hη1c_pos : 0 < η1_c := by rw [hη1c_eq]; positivity
  have hη2c_pos : 0 < η2_c := by rw [hη2c_eq]; positivity
  have hη1_pos : 0 < η1 := by positivity
  have hη2_pos : 0 < η2 := by positivity
  have hη1_le : η1 ≤ (k : ℝ) ^ 2 := by
    have hη1c_le : η1_c ≤ 1 := by
      rw [hη1c_eq]; rw [div_le_one (by positivity)]
      have h16 : 16 * 3 * 1 ≤ 16 * Real.pi * Ψ₀ := by
        have hm1 : 16 * 3 ≤ 16 * Real.pi := by linarith only [Real.pi_gt_three]
        have hm2 := mul_le_mul hm1 hΨ₀_ge1 zero_le_one (by positivity)
        linarith only [hm2]
      linarith only [h16, hε_le]
    have hm := mul_le_mul_of_nonneg_right hη1c_le (sq_nonneg (k : ℝ))
    linarith only [hm]
  have hSc_add_η1 : (∑ l ∈ Finset.range (L + 1), |c l|) + η1 ≤ 2 * ((M : ℝ) + 1) ^ 2 * (k : ℝ) ^ 2 := by
    have hM1ge1 : (1 : ℝ) ≤ ((M : ℝ) + 1) ^ 2 := by
      have : (1 : ℝ) ≤ (M : ℝ) + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) M]
      nlinarith only [this]
    have hm := mul_le_mul_of_nonneg_right hM1ge1 (sq_nonneg (k : ℝ))
    linarith only [hSc_ub, hη1_le, hm]
  -- Invoke hankel_unified_error (4-tuple: hs_h, htail_sum, h_in, h_out)!
  obtain ⟨hs_h, htail_h, h_in, h_out⟩ := hhank k L M (by omega) hM1 hMk hL_eq.le c
  obtain ⟨hs_h1, htail_h1, h_in1, h_out1⟩ := hhank k L M (by omega) hM1 hMk hL_eq.le
    (fun l => if l = 0 then η1 else 0)
  have hSc1 : ∑ l ∈ Finset.range (L + 1), |(if l = 0 then η1 else 0)| = η1 := by
    rw [Finset.sum_eq_single 0]
    · simp [abs_of_pos hη1_pos]
    · intro l _ hl; simp [hl]
    · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
  have h1_eq : ∀ t : ℝ, (𝓕 (bumpPsi ε hε) ((t / (2 * Real.pi * (k : ℝ)) : ℝ) : ℂ)).re *
      (∑ l ∈ Finset.range (L + 1), (if l = 0 then η1 else 0) * besselJ0 ((l : ℝ) / (k : ℝ) ^ 2 * t)) =
      η1 * g_b (t / (2 * Real.pi * (k : ℝ))) := fun t => by
    dsimp [g_b]
    have hjb0 : besselJ0 0 = 1 := by unfold besselJ0; simp
    rw [Finset.sum_eq_single 0]
    · simp [hjb0]; ring
    · intro l _ hl; simp [hl]
    · intro h; exact absurd (Finset.mem_range.2 (Nat.zero_lt_succ L)) h
  have hf1_eq : ∀ θ : ℝ, 4 * Real.pi * (k : ℝ) ^ 2 *
      (∑ l ∈ Finset.range (L + 1), (if l = 0 then η1 else 0) * circleAvgPsi ε hε ((l : ℝ) / (k : ℝ)) ((θ * (k : ℝ) : ℝ) : ℂ)) =
      4 * Real.pi * (k : ℝ) ^ 2 * η1 * (bumpPsi ε hε ((θ * (k : ℝ) : ℝ) : ℂ)).re := fun θ => by
    rw [Finset.sum_eq_single 0]
    · simp only [↓reduceIte, Nat.cast_zero, zero_div]
      have hc0 : circleAvgPsi ε hε 0 ((θ * (k : ℝ) : ℝ) : ℂ) = (bumpPsi ε hε ((θ * (k : ℝ) : ℝ) : ℂ)).re := by
        unfold circleAvgPsi
        simp only [Complex.ofReal_zero, zero_mul, sub_zero, intervalIntegral.integral_const, smul_eq_mul]
        field_simp
      rw [hc0]; ring
    · intro l _ hl; simp [hl]
    · intro h; exact absurd (Finset.mem_range.2 (Nat.zero_lt_succ L)) h
  have hgb_nn : ∀ r : ℝ, 0 ≤ g_b r := fun r => (fourier_bumpPsi_real_nonneg ε hε (r : ℂ)).2
  have hgb_lip : ∀ r : ℝ, |g_b r - 1| ≤ Cf1 * |r| := fun r => hg0_lip r
  -- 1) 0 ≤ a' m for ALL m : ℕ
  have ha'_nn : ∀ m : ℕ, 0 ≤ a' m := fun m => by
    dsimp [a']
    refine add_nonneg ?_ (mul_nonneg hη2_pos.le (hgnn m))
    split_ifs with hmK
    · refine mul_nonneg (by positivity) ?_
      dsimp [h_fn]
      rw [show g_b (((m : ℝ) + 1 / 2) / (2 * Real.pi * (k : ℝ))) *
          (∑ l ∈ Finset.range (L + 1), c l * besselJ0 ((l : ℝ) / (k : ℝ) ^ 2 * ((m : ℝ) + 1 / 2))) +
          η1 * g_b (((m : ℝ) + 1 / 2) / (2 * Real.pi * (k : ℝ))) =
          g_b (((m : ℝ) + 1 / 2) / (2 * Real.pi * (k : ℝ))) *
          ((∑ l ∈ Finset.range (L + 1), c l * besselJ0 ((l : ℝ) / (k : ℝ) ^ 2 * ((m : ℝ) + 1 / 2))) + η1) by ring]
      exact mul_nonneg (hgb_nn _) (dcp_D_ha'_nn h0 h1 hrec hε hΨ₀_ge1 hη1c_eq hk1000 hM1 hL_eq hN_eq hM_le hN_ge hN_tail
        hk_big hk_psi hlog_ge1 hlg3 hM1_le hK_le_r hmK hb1s hb1_nn hb1_abs (fun _ => rfl) hSc_ub hε_le)
    · exact le_refl 0
  -- 2) Summable (fun m => |a' m|)
  have ha'_sum : Summable (fun m : ℕ => |a' m|) := by
    have hfin : Summable (fun m : ℕ => |(if m ≤ K then (2 * (m : ℝ) + 1) * (h_fn ((m : ℝ) + 1 / 2) +
        η1 * g_b (((m : ℝ) + 1 / 2) / (2 * Real.pi * (k : ℝ)))) else 0)|) :=
      summable_of_ne_finset_zero (s := Finset.range (K + 1)) fun m hm => by
        simp [show ¬ m ≤ K by simp only [Finset.mem_range, not_lt] at hm; omega]
    exact (hfin.add (hgs.mul_left η2)).of_nonneg_of_le (fun _ => abs_nonneg _) fun m => by
      dsimp [a']; refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_pos hη2_pos]
  -- Helper: F a' (cos θ) decomposed into full Hankel sums - tail + η2 * F_{g_p}(cos θ)
  have hFa'_eq : ∀ θ : ℝ,
      F a' (Real.cos θ) =
        (∑' m : ℕ, (2 * (m : ℝ) + 1) * h_fn ((m : ℝ) + 1 / 2) * P m (Real.cos θ)) +
        (∑' m : ℕ, (2 * (m : ℝ) + 1) * (η1 * g_b (((m : ℝ) + 1 / 2) / (2 * Real.pi * (k : ℝ)))) * P m (Real.cos θ)) -
        ((∑' m : ℕ, if m ≤ K then 0 else (2 * (m : ℝ) + 1) * h_fn ((m : ℝ) + 1 / 2) * P m (Real.cos θ)) +
         (∑' m : ℕ, if m ≤ K then 0 else (2 * (m : ℝ) + 1) * (η1 * g_b (((m : ℝ) + 1 / 2) / (2 * Real.pi * (k : ℝ)))) * P m (Real.cos θ))) +
        η2 * (∑' m : ℕ, g_p m * P m (Real.cos θ)) := fun θ => by
    have hPm_bd : ∀ m, |P m (Real.cos θ)| ≤ 1 := fun m =>
      leg_abs_le_one h0 h1 hrec m ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
    have hsA : Summable (fun m : ℕ => (2 * (m : ℝ) + 1) * h_fn ((m : ℝ) + 1 / 2) * P m (Real.cos θ)) :=
      hs_h.of_norm_bounded fun m => by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul_of_nonneg_left (hPm_bd m) (abs_nonneg _)).trans_eq (mul_one _)
    have hsB : Summable (fun m : ℕ => (2 * (m : ℝ) + 1) * (η1 * g_b (((m : ℝ) + 1 / 2) / (2 * Real.pi * (k : ℝ)))) * P m (Real.cos θ)) :=
      hs_h1.of_norm_bounded fun m => by
        rw [Real.norm_eq_abs, abs_mul, ← h1_eq ((m : ℝ) + 1 / 2)]
        exact (mul_le_mul_of_nonneg_left (hPm_bd m) (abs_nonneg _)).trans_eq (mul_one _)
    have hsAt : Summable (fun m : ℕ => if m ≤ K then 0 else (2 * (m : ℝ) + 1) * h_fn ((m : ℝ) + 1 / 2) * P m (Real.cos θ)) :=
      hsA.norm.of_norm_bounded fun m => by split_ifs <;> [exact (by simp : ‖(0 : ℝ)‖ ≤ _) |>.trans (norm_nonneg _); exact le_refl _]
    have hsBt : Summable (fun m : ℕ => if m ≤ K then 0 else (2 * (m : ℝ) + 1) * (η1 * g_b (((m : ℝ) + 1 / 2) / (2 * Real.pi * (k : ℝ)))) * P m (Real.cos θ)) :=
      hsB.norm.of_norm_bounded fun m => by split_ifs <;> [exact (by simp : ‖(0 : ℝ)‖ ≤ _) |>.trans (norm_nonneg _); exact le_refl _]
    have hsG : Summable (fun m : ℕ => η2 * (g_p m * P m (Real.cos θ))) :=
      (hF_eval g_p (Real.cos θ) ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩ hgs).mul_left η2
    dsimp [F, a']
    have hpt : (fun m : ℕ => ((if m ≤ K then (2 * (m : ℝ) + 1) * (h_fn ((m : ℝ) + 1 / 2) +
          η1 * g_b (((m : ℝ) + 1 / 2) / (2 * Real.pi * (k : ℝ)))) else 0) + η2 * g_p m) * P m (Real.cos θ)) =
        fun m : ℕ => ((2 * (m : ℝ) + 1) * h_fn ((m : ℝ) + 1 / 2) * P m (Real.cos θ) +
          (2 * (m : ℝ) + 1) * (η1 * g_b (((m : ℝ) + 1 / 2) / (2 * Real.pi * (k : ℝ)))) * P m (Real.cos θ)) -
          ((if m ≤ K then 0 else (2 * (m : ℝ) + 1) * h_fn ((m : ℝ) + 1 / 2) * P m (Real.cos θ)) +
          (if m ≤ K then 0 else (2 * (m : ℝ) + 1) * (η1 * g_b (((m : ℝ) + 1 / 2) / (2 * Real.pi * (k : ℝ)))) * P m (Real.cos θ))) +
          η2 * (g_p m * P m (Real.cos θ)) := funext fun m => by split_ifs <;> ring
    rw [hpt, ((hsA.add hsB).sub (hsAt.add hsBt)).tsum_add hsG, (hsA.add hsB).tsum_sub (hsAt.add hsBt),
      hsA.tsum_add hsB, hsAt.tsum_add hsBt, tsum_mul_left]
  have htail_bd : ∀ θ : ℝ,
      |(∑' m : ℕ, if m ≤ K then 0 else (2 * (m : ℝ) + 1) * h_fn ((m : ℝ) + 1 / 2) * P m (Real.cos θ)) +
       (∑' m : ℕ, if m ≤ K then 0 else (2 * (m : ℝ) + 1) * (η1 * g_b (((m : ℝ) + 1 / 2) / (2 * Real.pi * (k : ℝ)))) * P m (Real.cos θ))| ≤
      2 * ((M : ℝ) + 1) ^ 2 * (k : ℝ) ^ 2 * C_tail * (k : ℝ) ^ (-(50 : ℝ)) := fun θ => by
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
        hs_h1.of_nonneg_of_le (fun m => by split_ifs <;> positivity) (fun m => by
          split_ifs
          · exact abs_nonneg _
          · dsimp only; rw [← h1_eq ((m : ℝ) + 1 / 2)])
      have hbd2 : ∀ m : ℕ, ‖if m ≤ K then (0 : ℝ) else (2 * (m : ℝ) + 1) * (η1 * g_b (((m : ℝ) + 1 / 2) / (2 * Real.pi * (k : ℝ)))) * P m (Real.cos θ)‖ ≤
          if m ≤ K then 0 else |(2 * (m : ℝ) + 1) * (η1 * g_b (((m : ℝ) + 1 / 2) / (2 * Real.pi * (k : ℝ))))| := fun m => by
        split_ifs
        · simp
        · rw [Real.norm_eq_abs, abs_mul]; exact (mul_le_mul_of_nonneg_left (hPm_bd m) (abs_nonneg _)).trans_eq (mul_one _)
      have hso := hs2.of_norm_bounded hbd2
      have htail_h1' : (∑' m : ℕ, if m ≤ K then 0 else |(2 * (m : ℝ) + 1) * (η1 * g_b (((m : ℝ) + 1 / 2) / (2 * Real.pi * (k : ℝ))))|) ≤
          η1 * C_tail * (k : ℝ) ^ (-(50 : ℝ)) := by
        rw [hSc1] at htail_h1
        exact (tsum_congr fun m => by split_ifs <;> [rfl; rw [← h1_eq]]).trans_le htail_h1
      rw [← Real.norm_eq_abs]
      exact (norm_tsum_le_tsum_norm hso.norm).trans ((Summable.tsum_le_tsum hbd2 hso.norm hs2).trans htail_h1')
    calc _ ≤ (∑ l ∈ Finset.range (L + 1), |c l|) * C_tail * (k : ℝ) ^ (-(50 : ℝ)) + η1 * C_tail * (k : ℝ) ^ (-(50 : ℝ)) :=
          (abs_add_le _ _).trans (by linarith [ht1, ht2])
      _ = ((∑ l ∈ Finset.range (L + 1), |c l|) + η1) * (C_tail * (k : ℝ) ^ (-(50 : ℝ))) := by ring
      _ ≤ (2 * ((M : ℝ) + 1) ^ 2 * (k : ℝ) ^ 2) * (C_tail * (k : ℝ) ^ (-(50 : ℝ))) :=
          mul_le_mul_of_nonneg_right hSc_add_η1 (by positivity)
      _ = _ := by ring
  -- Helper bounds on M^2, M^4, M^52 vs powers of k
  have hM2_bd : ((M : ℝ) + 1) ^ 2 ≤ (η2_c / (10 ^ 9 * (C_in + 1))) * (k : ℝ) ^ ((1 : ℝ) / 10) := by
    have hM2 : ((M : ℝ) + 1) ^ 2 ≤ (200 / ε) ^ 2 * (Real.log (k : ℝ)) ^ 2 := by
      calc ((M : ℝ) + 1) ^ 2 ≤ (200 * Real.log (k : ℝ) / ε) ^ 2 := pow_le_pow_left₀ (by positivity) hM1_le 2
        _ = (200 / ε) ^ 2 * (Real.log (k : ℝ)) ^ 2 := by ring
    calc ((M : ℝ) + 1) ^ 2 ≤ (200 / ε) ^ 2 * (η2_c / (10 ^ 9 * (C_in + 1) * (200 / ε) ^ 2) * (k : ℝ) ^ ((1 : ℝ) / 10)) :=
          hM2.trans (mul_le_mul_of_nonneg_left hlg2 (by positivity))
      _ = (η2_c / (10 ^ 9 * (C_in + 1))) * (k : ℝ) ^ ((1 : ℝ) / 10) := by field_simp
  have hM4_bd : ((M : ℝ) + 1) ^ 4 ≤ (η2_c / (10 ^ 9 * (C_in + 1))) * (k : ℝ) ^ ((1 : ℝ) / 5) := by
    have hM4 : ((M : ℝ) + 1) ^ 4 ≤ (200 / ε) ^ 4 * (Real.log (k : ℝ)) ^ 4 := by
      calc ((M : ℝ) + 1) ^ 4 ≤ (200 * Real.log (k : ℝ) / ε) ^ 4 := pow_le_pow_left₀ (by positivity) hM1_le 4
        _ = (200 / ε) ^ 4 * (Real.log (k : ℝ)) ^ 4 := by ring
    calc ((M : ℝ) + 1) ^ 4 ≤ (200 / ε) ^ 4 * (η2_c / (10 ^ 9 * (C_in + 1) * (200 / ε) ^ 4) * (k : ℝ) ^ ((1 : ℝ) / 5)) :=
          hM4.trans (mul_le_mul_of_nonneg_left hlg4b (by positivity))
      _ = (η2_c / (10 ^ 9 * (C_in + 1))) * (k : ℝ) ^ ((1 : ℝ) / 5) := by field_simp
  have hM4_eps : ((M : ℝ) + 1) ^ 4 ≤ (ε / (10 ^ 9 * (C_in + 1))) * (k : ℝ) ^ ((1 : ℝ) / 2) := by
    have hM4 : ((M : ℝ) + 1) ^ 4 ≤ (200 / ε) ^ 4 * (Real.log (k : ℝ)) ^ 4 := by
      calc ((M : ℝ) + 1) ^ 4 ≤ (200 * Real.log (k : ℝ) / ε) ^ 4 := pow_le_pow_left₀ (by positivity) hM1_le 4
        _ = (200 / ε) ^ 4 * (Real.log (k : ℝ)) ^ 4 := by ring
    calc ((M : ℝ) + 1) ^ 4 ≤ (200 / ε) ^ 4 * (ε / (10 ^ 9 * (C_in + 1) * (200 / ε) ^ 4) * (k : ℝ) ^ ((1 : ℝ) / 2)) :=
          hM4.trans (mul_le_mul_of_nonneg_left hlg4 (by positivity))
      _ = (ε / (10 ^ 9 * (C_in + 1))) * (k : ℝ) ^ ((1 : ℝ) / 2) := by field_simp
  have hM52_bd : ((M : ℝ) + 1) ^ 52 ≤ (η2_c / (10 ^ 9 * (C_out + C_tail + 1))) * (k : ℝ) := by
    have hM52 : ((M : ℝ) + 1) ^ 52 ≤ (200 / ε) ^ 52 * (Real.log (k : ℝ)) ^ 52 := by
      calc ((M : ℝ) + 1) ^ 52 ≤ (200 * Real.log (k : ℝ) / ε) ^ 52 := pow_le_pow_left₀ (by positivity) hM1_le 52
        _ = (200 / ε) ^ 52 * (Real.log (k : ℝ)) ^ 52 := by ring
    have h1' : (Real.log (k : ℝ)) ^ 52 ≤ (η2_c / (10 ^ 9 * (C_out + C_tail + 1) * (200 / ε) ^ 52)) * (k : ℝ) := by
      simpa using hlg52
    calc ((M : ℝ) + 1) ^ 52 ≤ (200 / ε) ^ 52 * (η2_c / (10 ^ 9 * (C_out + C_tail + 1) * (200 / ε) ^ 52) * (k : ℝ)) :=
          hM52.trans (mul_le_mul_of_nonneg_left h1' (by positivity))
      _ = (η2_c / (10 ^ 9 * (C_out + C_tail + 1))) * (k : ℝ) := by field_simp
  -- 3) F a' u ≤ 0 for u ∈ [-1, 1], 1 / k'^2 ≤ 2 - 2u
  have ha'_le : ∀ u ∈ Set.Icc (-1 : ℝ) 1, 1 / (k' : ℝ) ^ 2 ≤ 2 - 2 * u → F a' u ≤ 0 := by
    intro u hu hgap
    let θ : ℝ := Real.arccos u
    have hθ_nn : 0 ≤ θ := Real.arccos_nonneg u
    have hθ_pi : θ ≤ Real.pi := Real.arccos_le_pi u
    have hcos : Real.cos θ = u := Real.cos_arccos hu.1 hu.2
    rw [← hcos, hFa'_eq θ]
    have h1sub_ub : 1 - u ≤ θ ^ 2 / 2 := by
      have hc := Real.one_sub_sq_div_two_le_cos (x := θ)
      rw [hcos] at hc; linarith only [hc]
    have hθ_lb : 1 / (k' : ℝ) ≤ θ := by
      have hsq : (1 / (k' : ℝ)) ^ 2 ≤ θ ^ 2 := by
        rw [div_pow, one_pow]; linarith only [hgap, h1sub_ub]
      nlinarith only [hsq, hθ_nn, show 0 ≤ 1 / (k' : ℝ) by positivity]
    have hθk_ge : 1 + 2 * ε ≤ θ * (k : ℝ) := by
      have : 1 + 2 * ε ≤ (k : ℝ) / (k' : ℝ) := by rw [le_div_iff₀ hk'_pos]; exact hk'_ratio
      calc 1 + 2 * ε ≤ (k : ℝ) / (k' : ℝ) := this
        _ = (1 / (k' : ℝ)) * (k : ℝ) := by ring
        _ ≤ θ * (k : ℝ) := mul_le_mul_of_nonneg_right hθ_lb hkpos.le
    have hgp_le := hgle u hu hgap
    rw [← hcos] at hgp_le
    by_cases hθ_in : θ ≤ θ₀
    · have hθpos : 0 < θ := lt_of_lt_of_le (by positivity) hθ_lb
      have hfk0 : 4 * Real.pi * (k : ℝ) ^ 2 *
          ∑ l ∈ Finset.range (L + 1), c l * circleAvgPsi ε hε ((l : ℝ) / (k : ℝ)) ((θ * (k : ℝ) : ℝ) : ℂ) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (hfk_neg _ (by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]; linarith only [hθk_ge, hε]))
      have hf10 : 4 * Real.pi * (k : ℝ) ^ 2 * η1 * (bumpPsi ε hε ((θ * (k : ℝ) : ℝ) : ℂ)).re = 0 := by
        have hz := bumpPsi_zero_of_le ε hε (x := ((θ * (k : ℝ) : ℝ) : ℂ)) (by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]; linarith only [hθk_ge, hε])
        rw [hz]; simp
      have hin1 := h_in θ ⟨hθ_nn, hθ_in⟩
      have hin2 := h_in1 θ ⟨hθ_nn, hθ_in⟩
      dsimp only at hin2
      rw [hSc1, hf1_eq θ, hf10, sub_zero] at hin2
      have hin2' : |∑' m : ℕ, (2 * (m : ℝ) + 1) * (η1 * g_b (((m : ℝ) + 1 / 2) / (2 * Real.pi * (k : ℝ)))) * P m (Real.cos θ)| ≤
          η1 * (C_in * (k : ℝ) ^ 3 * θ ^ 2 + C_in * (M : ℝ) ^ 2 * (k : ℝ) ^ ((131 : ℝ) / 100) + C_tail * (k : ℝ) ^ (-(50 : ℝ))) :=
        (le_of_eq (congrArg abs (tsum_congr fun m => by rw [← h1_eq]))).trans hin2
      exact dcp_D_in_bound hε hCin_p hCout_p hCtail_p hη2c_eq rfl hk1000 hk'_pos hk'_le_k hlog_ge1 hlg1 hM1_le hM2_bd hM4_bd hM52_bd
        hSc_add_η1 hgap hcos hθ_nn hθ_in h1sub_ub hfk0 hin1 hin2' (htail_bd θ) hgp_le
        (Finset.sum_nonneg fun _ _ => abs_nonneg _) hη1_pos.le hθpos
    · have hθ_gt : θ₀ < θ := lt_of_not_ge hθ_in
      have hout1 := h_out θ ⟨hθ_gt.le, hθ_pi⟩
      have hout2 := h_out1 θ ⟨hθ_gt.le, hθ_pi⟩
      dsimp only at hout2
      rw [hSc1] at hout2
      have hout2' : |∑' m : ℕ, (2 * (m : ℝ) + 1) * (η1 * g_b (((m : ℝ) + 1 / 2) / (2 * Real.pi * (k : ℝ)))) * P m (Real.cos θ)| ≤
          η1 * (C_out * (M : ℝ) ^ 50 * (k : ℝ) ^ (-(5 : ℝ) / 2) + C_tail * (k : ℝ) ^ (-(10 : ℝ))) :=
        (le_of_eq (congrArg abs (tsum_congr fun m => by rw [← h1_eq]))).trans hout2
      exact dcp_D_out_bound hε hCout_p hCtail_p hη2c_eq rfl hk1000 hk'_pos hk'_le_k hM52_bd
        hSc_add_η1 hgap hcos hout1 hout2' (htail_bd θ) hgp_le
  -- 4) F a' 1 ≤ (1 + 2 * ε) * 4 * k^4
  have hFa'_1 : F a' 1 ≤ (1 + 2 * ε) * 4 * (k : ℝ) ^ 4 := by
    have hcos0 : Real.cos 0 = 1 := Real.cos_zero
    rw [show F a' 1 = F a' (Real.cos 0) by rw [hcos0], hFa'_eq 0]
    have hin1 := h_in 0 ⟨le_refl 0, by positivity⟩
    have hin2 := h_in1 0 ⟨le_refl 0, by positivity⟩
    dsimp only at hin2
    rw [hSc1, hf1_eq 0] at hin2
    have hin2' : |(∑' m : ℕ, (2 * (m : ℝ) + 1) * (η1 * g_b (((m : ℝ) + 1 / 2) / (2 * Real.pi * (k : ℝ)))) * P m (Real.cos 0)) -
        4 * Real.pi * (k : ℝ) ^ 2 * η1 * (bumpPsi ε hε 0).re| ≤
        η1 * (C_in * (M : ℝ) ^ 2 * (k : ℝ) ^ ((131 : ℝ) / 100) + C_tail * (k : ℝ) ^ (-(50 : ℝ))) := by
      have hrw : ((0 : ℝ) * (k : ℝ) : ℝ) = 0 := by ring
      simp only [hrw, Complex.ofReal_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_add] at hin2
      exact (le_of_eq (congrArg (fun x => |x - _|) (tsum_congr fun m => by rw [← h1_eq]))).trans hin2
    have hf0_ub : 4 * Real.pi * (k : ℝ) ^ 2 *
        ∑ l ∈ Finset.range (L + 1), c l * circleAvgPsi ε hε ((l : ℝ) / (k : ℝ)) ((0 * (k : ℝ) : ℝ) : ℂ) ≤
        (1 + ε) * 4 * (k : ℝ) ^ 4 := by
      simp only [zero_mul, Complex.ofReal_zero]
      have := mul_le_mul_of_nonneg_left hfk_0 (by positivity : 0 ≤ 4 * Real.pi * (k : ℝ) ^ 2)
      calc _ ≤ 4 * Real.pi * (k : ℝ) ^ 2 * ((1 + ε) * ((k : ℝ) ^ 2 / Real.pi)) := this
        _ = (1 + ε) * 4 * (k : ℝ) ^ 4 := by field_simp [Real.pi_ne_zero]
    have hf1_ub : 4 * Real.pi * (k : ℝ) ^ 2 * η1 * (bumpPsi ε hε 0).re ≤ (ε / 4) * (k : ℝ) ^ 4 := by
      have hps : (bumpPsi ε hε 0).re ≤ Ψ₀ := by rw [hΨ₀_eq]; exact le_max_left _ _
      have := mul_le_mul_of_nonneg_left hps (by positivity : 0 ≤ 4 * Real.pi * (k : ℝ) ^ 2 * η1)
      calc _ ≤ 4 * Real.pi * (k : ℝ) ^ 2 * η1 * Ψ₀ := this
        _ = 4 * Real.pi * (k : ℝ) ^ 2 * (ε / (16 * Real.pi * Ψ₀) * (k : ℝ) ^ 2) * Ψ₀ := by dsimp [η1]; rw [hη1c_eq]
        _ = (ε / 4) * (k : ℝ) ^ 4 := by field_simp [Real.pi_ne_zero, hΨ₀_pos.ne']; ring
    have hgp1_ub : η2 * ∑' m : ℕ, g_p m * P m (Real.cos 0) ≤ (ε / 4) * (k : ℝ) ^ 4 := by
      rw [hcos0]
      calc _ ≤ η2 * (5000 * (k' : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hg1 hη2_pos.le
        _ ≤ (ε / 20000 * (k : ℝ) ^ 2) * (5000 * (k : ℝ) ^ 2) := by
            rw [show η2 = ε / 20000 * (k : ℝ) ^ 2 by dsimp [η2]; rw [hη2c_eq]]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hk'_pos.le hk'_le_k 2) (by norm_num)) (by positivity)
        _ = (ε / 4) * (k : ℝ) ^ 4 := by ring
    have herr1 : 2 * ((M : ℝ) + 1) ^ 2 * (k : ℝ) ^ 2 *
        (C_in * ((M : ℝ) + 1) ^ 2 * (k : ℝ) ^ ((131 : ℝ) / 100) + 2 * C_tail * (k : ℝ) ^ (-(50 : ℝ))) ≤
        2 * ε * (k : ℝ) ^ 4 :=
      dcp_D_F1_err hε hCin_p hCout_p hCtail_p hη2c_eq hk1000 hlg1 hM1_le hM4_eps hM52_bd
    have hcomb1 : (∑ l ∈ Finset.range (L + 1), |c l|) * (C_in * (M : ℝ) ^ 2 * (k : ℝ) ^ ((131 : ℝ) / 100) + C_tail * (k : ℝ) ^ (-(50 : ℝ))) +
        η1 * (C_in * (M : ℝ) ^ 2 * (k : ℝ) ^ ((131 : ℝ) / 100) + C_tail * (k : ℝ) ^ (-(50 : ℝ))) +
        2 * ((M : ℝ) + 1) ^ 2 * (k : ℝ) ^ 2 * C_tail * (k : ℝ) ^ (-(50 : ℝ)) ≤
        2 * ((M : ℝ) + 1) ^ 2 * (k : ℝ) ^ 2 *
          (C_in * ((M : ℝ) + 1) ^ 2 * (k : ℝ) ^ ((131 : ℝ) / 100) + 2 * C_tail * (k : ℝ) ^ (-(50 : ℝ))) := by
      have hbr : C_in * (M : ℝ) ^ 2 * (k : ℝ) ^ ((131 : ℝ) / 100) + C_tail * (k : ℝ) ^ (-(50 : ℝ)) ≤
          C_in * ((M : ℝ) + 1) ^ 2 * (k : ℝ) ^ ((131 : ℝ) / 100) + C_tail * (k : ℝ) ^ (-(50 : ℝ)) := by
        have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg M) (show (M : ℝ) ≤ (M : ℝ) + 1 by linarith only) 2) hCin_p.le) (Real.rpow_nonneg hkpos.le ((131 : ℝ) / 100))
        linarith only [hm]
      have hm := mul_le_mul hSc_add_η1 hbr (by positivity) (by positivity)
      linarith only [hm]
    have h1_in := (abs_le.1 hin1).2
    simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_add] at h1_in
    have ht0 := (abs_le.1 (htail_bd 0)).1
    have h2in := (abs_le.1 hin2').2
    dsimp only [h_fn, g_b] at ht0 h2in ⊢
    have hek4 : 0 ≤ ε * (k : ℝ) ^ 4 := mul_nonneg hε.le (by positivity)
    linarith only [h1_in, h2in, ht0, hf0_ub, hf1_ub, hgp1_ub, herr1, hcomb1, hek4]
  -- 5) a' 0 ≥ (1 - 3 * ε) * r
  have ha'_0 : (1 - 3 * ε) * r ≤ a' 0 := by
    dsimp [a', h_fn]
    simp only [Nat.cast_zero, zero_add, mul_zero, one_mul]
    have hl3 : (Real.log (k : ℝ)) ^ 3 ≤ ε / (10 ^ 9 * (200 / ε) ^ 3) * (k : ℝ) ^ ((1 : ℝ) / 2) :=
      hlg3.trans (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)) (Real.rpow_nonneg hkpos.le _))
    exact dcp_D_a0_bound h0 h1 hrec hε hε_le hη1_pos hη2_pos hk1000 hM1 hL_eq hk_cf1 hl3 hM1_le hN_head
      hgb_lip hb1s hb1_F1 hb1_neg hb1_abs (fun _ => rfl) hSc_ub hr_lb (hgnn 0)
  -- 6) Conclude C k' * r ≤ (1 + 16 * ε) * 4 * k^4!
  have hr_pos : 0 < r := by linarith only [hr_lb, show 0 < (k : ℝ) ^ 2 / 8 by positivity]
  have ha'_0_pos : 0 < a' 0 := lt_of_lt_of_le (mul_pos (by linarith only [hε_le]) hr_pos) ha'_0
  have hC_le : sInf {r : ℝ | ∃ a : ℕ → ℝ, ok a ∧ r = F a 1 / a 0 ∧
      (∀ u ∈ Set.Icc (-1) 1, 1 / (k' : ℝ) ^ 2 ≤ 2 - 2 * u → F a u ≤ 0) ∧ (∀ l, 0 ≤ a l)} ≤ F a' 1 / a' 0 :=
    csInf_le hC_bdd ⟨a', ⟨ha'_sum, ha'_0_pos⟩, rfl, ha'_le, ha'_nn⟩
  have hq_le : F a' 1 / a' 0 * r ≤ (1 + 16 * ε) * 4 * (k : ℝ) ^ 4 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ ha'_0_pos]
    have hcoef : (1 + 2 * ε) ≤ (1 + 16 * ε) * (1 - 3 * ε) := by nlinarith only [hε, hε_le]
    calc F a' 1 * r ≤ ((1 + 2 * ε) * 4 * (k : ℝ) ^ 4) * r := mul_le_mul_of_nonneg_right hFa'_1 hr_pos.le
      _ ≤ ((1 + 16 * ε) * (1 - 3 * ε) * 4 * (k : ℝ) ^ 4) * r :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef (by norm_num)) (by positivity)) hr_pos.le
      _ = (1 + 16 * ε) * 4 * (k : ℝ) ^ 4 * ((1 - 3 * ε) * r) := by ring
      _ ≤ (1 + 16 * ε) * 4 * (k : ℝ) ^ 4 * a' 0 :=
          mul_le_mul_of_nonneg_left ha'_0 (by positivity)
  exact (mul_le_mul_of_nonneg_right hC_le hr_pos.le).trans hq_le

/-- Upper bound direction: `C(⌊k/(1+2ε)⌋) * D(k) ≤ (1+16ε) * 4 k^4` eventually. -/
theorem dir_D_to_C {P : ℕ → ℝ → ℝ} (h0 : ∀ t, P 0 t = 1) (h1 : ∀ t, P 1 t = t)
    (hrec : ∀ (l : ℕ) (t : ℝ), ((l : ℝ) + 2) * P (l + 2) t = (2 * (l : ℝ) + 3) * t * P (l + 1) t - ((l : ℝ) + 1) * P l t)
    (ε : ℝ) (hε : 0 < ε) (hε_le : ε ≤ 1 / 32) :
    let F := fun (a : ℕ → ℝ) (u : ℝ) => ∑' l, a l * P l u
    let ok := fun a : ℕ → ℝ => Summable (fun l => |a l|) ∧ 0 < a 0
    let D := fun k : ℕ => sSup {r : ℝ | ∃ a, ok a ∧ r = F a 1 / a 0 ∧
      (∀ u ∈ Set.Icc (-1) 1, 0 ≤ F a u) ∧ (∀ l > k, a l ≤ 0)}
    let C := fun k : ℕ => sInf {r : ℝ | ∃ a, ok a ∧ r = F a 1 / a 0 ∧
      (∀ u ∈ Set.Icc (-1) 1, 1 / (k : ℝ) ^ 2 ≤ 2 - 2 * u → F a u ≤ 0) ∧ (∀ l, 0 ≤ a l)}
    ∀ᶠ (k : ℕ) in Filter.atTop,
      C (Nat.floor ((k : ℝ) / (1 + 2 * ε))) * D k ≤ (1 + 16 * ε) * 4 * (k : ℝ) ^ 4 := by
  intro F ok D C
  obtain ⟨hF_eval, hD_bdd, hD_lb, hD_mono, hC_bdd, hC_ne, hC_mono⟩ := dcp_basic_props h0 h1 hrec
  obtain ⟨C_in, C_out, C_tail, hCin_p, hCout_p, hCtail_p, hhank⟩ := hankel_unified_error h0 h1 hrec ε hε
  let Ψ₀ : ℝ := max ((bumpPsi ε hε 0).re) 1
  have hΨ₀_ge1 : 1 ≤ Ψ₀ := le_max_right _ _
  have hΨ₀_pos : 0 < Ψ₀ := by positivity
  let η1_c : ℝ := ε / (16 * Real.pi * Ψ₀)
  let η2_c : ℝ := ε / 20000
  -- Smoothness / continuity of 𝓕 ψ_ε at 0 for a'_0 lower bound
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
  -- Eventual conditions on k
  have hlog1 := eventually_log_pow_le_rpow 1 (by norm_num : (0 : ℝ) < 1 / 100) (by positivity : 0 < ε / 1000)
  have hlog2 := eventually_log_pow_le_rpow 2 (by norm_num : (0 : ℝ) < 1 / 10)
    (by positivity : 0 < (η2_c / (10 ^ 9 * (C_in + 1) * (200 / ε) ^ 2)))
  have hlog3 := eventually_log_pow_le_rpow 3 (by norm_num : (0 : ℝ) < 1 / 2)
    (by positivity : 0 < (min η1_c ε / (10 ^ 9 * (200 / ε) ^ 3)))
  have hlog4 := eventually_log_pow_le_rpow 4 (by norm_num : (0 : ℝ) < 1 / 2)
    (by positivity : 0 < ε / (10 ^ 9 * (C_in + 1) * (200 / ε) ^ 4))
  have hlog4b := eventually_log_pow_le_rpow 4 (by norm_num : (0 : ℝ) < 1 / 5)
    (by positivity : 0 < (η2_c / (10 ^ 9 * (C_in + 1) * (200 / ε) ^ 4)))
  have hlog52 := eventually_log_pow_le_rpow 52 (by norm_num : (0 : ℝ) < 1)
    (by positivity : 0 < (η2_c / (10 ^ 9 * (C_out + C_tail + 1) * (200 / ε) ^ 52)))
  have hrad := bumpPsi_radial_sum_approx ε hε ε hε
  let hK0 : ℕ := max 1000 (max (Nat.ceil (10 ^ 8 / ε ^ 4) + 1) (max (Nat.ceil (Cf1 / ε) + 1) (Nat.ceil (1000 * Ψ₀ / ε) + 1)))
  filter_upwards [Filter.eventually_ge_atTop hK0, hlog1, hlog2, hlog3, hlog4, hlog4b, hlog52, hrad]
    with k hk hlg1 hlg2 hlg3 hlg4 hlg4b hlg52 hrad_k
  have hk1000 : 1000 ≤ k := le_trans (le_max_left _ _) hk
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk_big : 10 ^ 8 / ε ^ 4 ≤ (k : ℝ) := (Nat.le_ceil _).trans
    (by exact_mod_cast (le_trans (Nat.le_succ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hk))))
  have hk_cf1 : Cf1 / ε ≤ (k : ℝ) := (Nat.le_ceil _).trans
    (by exact_mod_cast (le_trans (Nat.le_succ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hk)))))
  have hk_psi : 1000 * Ψ₀ / ε ≤ (k : ℝ) := (Nat.le_ceil _).trans
    (by exact_mod_cast (le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hk)))))
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (k : ℝ) := by
    have : Real.exp 1 ≤ (k : ℝ) := by linarith [Real.exp_one_lt_d9, show (1000 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk1000]
    exact (Real.le_log_iff_exp_le hkpos).2 this
  let k' : ℕ := Nat.floor ((k : ℝ) / (1 + 2 * ε))
  have hk'_ge10 : 10 ≤ k' := by
    have : (10 : ℝ) ≤ (k : ℝ) / (1 + 2 * ε) := by
      rw [le_div_iff₀ (by linarith)]; nlinarith [show (1000 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk1000]
    exact Nat.le_floor this
  have hk'_pos : (0 : ℝ) < (k' : ℝ) := by positivity
  have hk'_le_k : (k' : ℝ) ≤ (k : ℝ) := by
    have : (k' : ℝ) ≤ (k : ℝ) / (1 + 2 * ε) := Nat.floor_le (by positivity)
    exact this.trans (div_le_self hkpos.le (by linarith))
  have hk'_ratio : (1 + 2 * ε) * (k' : ℝ) ≤ (k : ℝ) := by
    have := Nat.floor_le (by positivity : 0 ≤ (k : ℝ) / (1 + 2 * ε))
    exact (le_div_iff₀' (by linarith : 0 < 1 + 2 * ε)).1 this
  have hk'_lb : (k : ℝ) / 2 ≤ (k' : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((k : ℝ) / (1 + 2 * ε))
    have : (k : ℝ) / 2 + 1 ≤ (k : ℝ) / (1 + 2 * ε) := by
      rw [le_div_iff₀ (by linarith)]
      have : (1000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1000
      nlinarith
    linarith
  let N : ℕ := Nat.ceil (40 * (k : ℝ) ^ 2 * Real.log (k : ℝ) / ε ^ 2)
  let M : ℕ := Nat.ceil (60 * Real.log (k : ℝ) / ε)
  let L : ℕ := M * k
  have hM1 : 1 ≤ M := Nat.ceil_pos.2 (by positivity)
  have hM_le : (M : ℝ) ≤ 100 * Real.log (k : ℝ) / ε := by
    have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ 60 * Real.log (k : ℝ) / ε)
    have : (1 : ℝ) ≤ 40 * Real.log (k : ℝ) / ε := by
      rw [le_div_iff₀ hε]; nlinarith only [hε_le, hlog_ge1]
    have hsp : 60 * Real.log (k : ℝ) / ε + 40 * Real.log (k : ℝ) / ε = 100 * Real.log (k : ℝ) / ε := by ring
    linarith only [hlt, this, hsp]
  have hMk : M ≤ k := by
    have : (M : ℝ) ≤ (k : ℝ) := by
      have h1' : (Real.log (k : ℝ)) ^ 1 ≤ (ε / 1000) * (k : ℝ) ^ ((1 : ℝ) / 100) := hlg1
      simp only [pow_one] at h1'
      have hk01 : (k : ℝ) ^ ((1 : ℝ) / 100) ≤ (k : ℝ) := by
        have h := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ k) : (1 : ℝ) ≤ k) (by norm_num : (1 : ℝ) / 100 ≤ 1)
        rwa [Real.rpow_one] at h
      have hlog_k : 100 * Real.log (k : ℝ) / ε ≤ (k : ℝ) := by
        rw [div_le_iff₀ hε]
        have hm := mul_le_mul_of_nonneg_left hk01 (show 0 ≤ ε / 1000 by positivity)
        have hεk := mul_le_mul_of_nonneg_right hε.le hkpos.le
        linarith only [h1', hm, hεk]
      exact hM_le.trans hlog_k
    exact_mod_cast this
  -- Key kernel bounds
  have hN_ge : 40 * (k : ℝ) ^ 2 * Real.log (k : ℝ) / ε ^ 2 ≤ (N : ℝ) := Nat.le_ceil _
  have hN_tail : ∀ l, L < l → l ≤ N → legKernelH N l ≤ (k : ℝ) ^ (-(40 : ℝ)) := fun l hLl hlN => by
    have h1' := ((legKernelH_bounds N l).2.2.2 hlN).2
    refine h1'.trans ?_
    rw [Real.rpow_def_of_pos hkpos]
    refine Real.exp_le_exp.2 ?_
    have hlr : (M : ℝ) * (k : ℝ) ≤ (l : ℝ) := by exact_mod_cast hLl.le
    have hMge : 60 * Real.log (k : ℝ) / ε ≤ (M : ℝ) := Nat.le_ceil _
    have hNle : (N : ℝ) + 1 ≤ 45 * (k : ℝ) ^ 2 * Real.log (k : ℝ) / ε ^ 2 := by
      have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ 40 * (k : ℝ) ^ 2 * Real.log (k : ℝ) / ε ^ 2)
      have h2 : (2 : ℝ) ≤ 5 * (k : ℝ) ^ 2 * Real.log (k : ℝ) / ε ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        have hk1000r : (1000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1000
        have hε2 : ε ^ 2 ≤ 1 := by nlinarith only [hε, hε_le]
        have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith only [hk1000r]
        have hkl : (1 : ℝ) ≤ (k : ℝ) ^ 2 * Real.log (k : ℝ) := by nlinarith only [hk2, hlog_ge1]
        nlinarith only [hε2, hkl]
      linarith only [hlt, h2, show 40 * (k : ℝ) ^ 2 * Real.log (k : ℝ) / ε ^ 2 + 5 * (k : ℝ) ^ 2 * Real.log (k : ℝ) / ε ^ 2 =
        45 * (k : ℝ) ^ 2 * Real.log (k : ℝ) / ε ^ 2 by ring]
    have hdiv : 40 * Real.log (k : ℝ) ≤ (l : ℝ) ^ 2 / (2 * ((N : ℝ) + 1)) := by
      rw [le_div_iff₀ (by positivity)]
      have hl_ge : 60 * Real.log (k : ℝ) / ε * (k : ℝ) ≤ (l : ℝ) := by
        have hm := mul_le_mul_of_nonneg_right hMge hkpos.le
        linarith only [hm, hlr]
      have hl2 : (60 * Real.log (k : ℝ) / ε * (k : ℝ)) ^ 2 ≤ (l : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hl_ge 2
      have hkey : (60 * Real.log (k : ℝ) / ε * (k : ℝ)) ^ 2 =
          3600 * (Real.log (k : ℝ)) ^ 2 * (k : ℝ) ^ 2 / ε ^ 2 := by ring
      rw [hkey] at hl2
      have hbound : 40 * Real.log (k : ℝ) * (2 * (45 * (k : ℝ) ^ 2 * Real.log (k : ℝ) / ε ^ 2)) =
          3600 * (Real.log (k : ℝ)) ^ 2 * (k : ℝ) ^ 2 / ε ^ 2 := by ring
      have hm := mul_le_mul_of_nonneg_left (show 2 * ((N : ℝ) + 1) ≤ 2 * (45 * (k : ℝ) ^ 2 * Real.log (k : ℝ) / ε ^ 2) by linarith only [hNle])
        (show 0 ≤ 40 * Real.log (k : ℝ) by linarith only [hlog_ge1])
      linarith only [hl2, hbound, hm]
    linarith only [hdiv,
      show -((l : ℝ) ^ 2) / (2 * ((N : ℝ) + 1)) = -((l : ℝ) ^ 2 / (2 * ((N : ℝ) + 1))) by ring,
      show Real.log (k : ℝ) * (-(40 : ℝ)) = -(40 * Real.log (k : ℝ)) by ring]
  have hN_head : ∀ l ≤ k, 1 - legKernelH N l ≤ ε ^ 2 / 20 := fun l hlk => by
    have hk_le_N : k ≤ N := by
      have h1 : (k : ℝ) ≤ 40 * (k : ℝ) ^ 2 * Real.log (k : ℝ) / ε ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        have hε2 : ε ^ 2 ≤ 1 := by nlinarith only [hε, hε_le]
        have hm1 := mul_le_mul_of_nonneg_left hε2 hkpos.le
        have hm2 := mul_le_mul_of_nonneg_left hlog_ge1 (show 0 ≤ 40 * (k : ℝ) ^ 2 by positivity)
        have hk1000r : (1000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1000
        nlinarith only [hm1, hm2, hk1000r]
      exact_mod_cast h1.trans hN_ge
    have h1' := ((legKernelH_bounds N l).2.2.2 (hlk.trans hk_le_N)).1
    have hlr : (l : ℝ) ≤ (k : ℝ) := by exact_mod_cast hlk
    have hnum : (l : ℝ) * ((l : ℝ) + 1) ≤ 2 * (k : ℝ) ^ 2 := by
      have hk1000r : (1000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1000
      nlinarith only [hlr, Nat.cast_nonneg (α := ℝ) l, hk1000r]
    have : (l : ℝ) * ((l : ℝ) + 1) / ((N : ℝ) + 1) ≤ ε ^ 2 / 20 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hN1 : 40 * (k : ℝ) ^ 2 / ε ^ 2 ≤ (N : ℝ) + 1 := by
        have hmul := mul_le_mul_of_nonneg_left hlog_ge1 (show 0 ≤ 40 * (k : ℝ) ^ 2 by positivity)
        have hdiv : 40 * (k : ℝ) ^ 2 / ε ^ 2 ≤ 40 * (k : ℝ) ^ 2 * Real.log (k : ℝ) / ε ^ 2 :=
          div_le_div_of_nonneg_right (by linarith only [hmul]) (sq_nonneg ε)
        linarith only [hdiv, hN_ge]
      have hmul2 := mul_le_mul_of_nonneg_right hN1 (sq_nonneg ε)
      have hsimp : 40 * (k : ℝ) ^ 2 / ε ^ 2 * ε ^ 2 = 40 * (k : ℝ) ^ 2 := by field_simp
      rw [hsimp] at hmul2
      nlinarith only [hnum, hmul2]
    linarith only [h1', this]
  -- Reduce C(k') * D(k) ≤ RHS to proving C(k') * r ≤ RHS for every near-optimal r in D(k)'s set!
  have hDk_lb : (k : ℝ) ^ 2 / 4 ≤ D k := by
    have hlb := hD_lb k
    have h1' : (k : ℝ) / 2 ≤ ((k / 2 : ℕ) : ℝ) + 1 := by
      have : k ≤ (k / 2 + 1) * 2 := by omega
      rw [div_le_iff₀ (by norm_num)]; exact_mod_cast this
    have hsq := pow_le_pow_left₀ (by positivity) h1' 2
    linarith only [hlb, hsq, show ((k : ℝ) / 2) ^ 2 = (k : ℝ) ^ 2 / 4 by ring]
  have hmain_b : ∀ r ∈ {r : ℝ | ∃ b, ok b ∧ r = F b 1 / b 0 ∧
      (∀ u ∈ Set.Icc (-1) 1, 0 ≤ F b u) ∧ (∀ l > k, b l ≤ 0)},
      (k : ℝ) ^ 2 / 8 ≤ r → C k' * r ≤ (1 + 16 * ε) * 4 * (k : ℝ) ^ 4 := fun r hrmem hr_lb =>
    dcp_D_main_b h0 h1 hrec hε hε_le hCin_p hCout_p hCtail_p rfl hΨ₀_ge1 hΨ₀_pos rfl rfl hg0_lip
      hk1000 hkpos hk_big hk_cf1 hk_psi hlog_ge1 hlg1 hlg2 hlg3 hlg4 hlg4b hlg52 hrad_k
      hk'_ge10 hk'_pos hk'_le_k hk'_ratio rfl rfl rfl hM1 hM_le hMk hN_ge hN_tail hN_head
      hhank (hC_bdd k') hrmem hr_lb
  -- Finish D_to_C using hmain_b and sSup!
  have hDk_pos : 0 < D k := lt_of_lt_of_le (by positivity) hDk_lb
  have hC_nn : 0 ≤ C k' := le_csInf (hC_ne k' hk'_ge10)
    (by rintro r ⟨a, ⟨_, ha0⟩, rfl, _, hann⟩; exact div_nonneg (tsum_nonneg fun l => by rw [leg_one h0 h1 hrec, mul_one]; exact hann l) ha0.le)
  by_contra hlt; push Not at hlt
  have hgap_pos : 0 < C k' * D k - (1 + 16 * ε) * 4 * (k : ℝ) ^ 4 := by linarith only [hlt]
  have hC_pos : 0 < C k' := by
    by_contra hc0; have : C k' = 0 := le_antisymm (le_of_not_gt hc0) hC_nn
    rw [this, zero_mul] at hgap_pos; linarith only [hgap_pos, show 0 ≤ (1 + 16 * ε) * 4 * (k : ℝ) ^ 4 by positivity]
  let α : ℝ := min ((k : ℝ) ^ 2 / 8) ((C k' * D k - (1 + 16 * ε) * 4 * (k : ℝ) ^ 4) / (2 * C k'))
  have hα_pos : 0 < α := lt_min (by positivity) (by positivity)
  have hne_D : {r : ℝ | ∃ b : ℕ → ℝ, ok b ∧ r = F b 1 / b 0 ∧
      (∀ u ∈ Set.Icc (-1) 1, 0 ≤ F b u) ∧ (∀ l > k, b l ≤ 0)}.Nonempty := by
    obtain ⟨c, hcs, hcv, hc0, _, hcsum⟩ := leg_sq_kernel_props h0 h1 hrec (k / 2)
    exact ⟨_, c, ⟨hcsum, by rw [hc0]; positivity⟩, rfl,
      fun u _ => by dsimp [F]; rw [hcv u]; exact sq_nonneg _,
      fun l hl => by rw [hcs l (by omega)]⟩
  obtain ⟨r, hrmem, hrg⟩ := exists_lt_of_lt_csSup hne_D (show D k - α < D k by linarith only [hα_pos])
  have hr_lb : (k : ℝ) ^ 2 / 8 ≤ r := by linarith only [hDk_lb, hrg, min_le_left ((k : ℝ) ^ 2 / 8) ((C k' * D k - (1 + 16 * ε) * 4 * (k : ℝ) ^ 4) / (2 * C k'))]
  have hmb := hmain_b r hrmem hr_lb
  have hα_le : C k' * α ≤ (C k' * D k - (1 + 16 * ε) * 4 * (k : ℝ) ^ 4) / 2 := by
    have := min_le_right ((k : ℝ) ^ 2 / 8) ((C k' * D k - (1 + 16 * ε) * 4 * (k : ℝ) ^ 4) / (2 * C k'))
    have := mul_le_mul_of_nonneg_left this hC_pos.le
    rw [show C k' * ((C k' * D k - (1 + 16 * ε) * 4 * (k : ℝ) ^ 4) / (2 * C k')) =
      (C k' * D k - (1 + 16 * ε) * 4 * (k : ℝ) ^ 4) / 2 by field_simp] at this
    exact this
  have hmul_lt := mul_lt_mul_of_pos_left hrg hC_pos
  rw [mul_sub] at hmul_lt
  linarith only [hmul_lt, hmb, hα_le, hgap_pos]
-- Reverse direction: C_to_D!

end GeoDCP
