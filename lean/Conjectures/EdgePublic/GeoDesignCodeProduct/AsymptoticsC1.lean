import Conjectures.EdgePublic.GeoDesignCodeProduct.AsymptoticsD

namespace GeoDCP

open MeasureTheory Complex Filter Topology Set
open scoped FourierTransform RealInnerProductSpace ContDiff

lemma dcp_C_odd_eq (n : ℕ) :
    ∑ l ∈ Finset.range (n + 1), (2 * (l : ℝ) + 1) = ((n : ℝ) + 1) ^ 2 := by
  induction n with
  | zero => simp
  | succ r ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

lemma dcp_C_a1_head {P : ℕ → ℝ → ℝ} (h0 : ∀ t, P 0 t = 1) (h1 : ∀ t, P 1 t = t)
    (hrec : ∀ (l : ℕ) (t : ℝ), ((l : ℝ) + 2) * P (l + 2) t = (2 * (l : ℝ) + 3) * t * P (l + 1) t - ((l : ℝ) + 1) * P l t)
    {ε : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 1 / 40000) {k : ℕ}
    (hk1000 : 1000 ≤ k) (hk_big : 10 ^ 12 / ε ^ 4 ≤ (k : ℝ))
    {a1 : ℕ → ℝ} (ha1_s : Summable (fun l => |a1 l|)) (ha1_0 : a1 0 = 1)
    (ha1_le : ∀ u ∈ Set.Icc (-1 : ℝ) 1, 1 / (k : ℝ) ^ 2 ≤ 2 - 2 * u → ∑' l, a1 l * P l u ≤ 0)
    (ha1_ub_F1 : ∀ u ∈ Set.Icc (-1 : ℝ) 1, ∑' l, a1 l * P l u ≤ ∑' l, a1 l * P l 1)
    (ha1_F1_ub : ∑' l, a1 l * P l 1 ≤ 20000 * (k : ℝ) ^ 2) :
    4 * (k : ℝ) ^ 2 ≤ ∑' l, a1 l * P l 1 ∧
    ∀ l ≤ Nat.ceil (2 * ε * (k : ℝ)), (1 - ε / 2) * (2 * (l : ℝ) + 1) ≤ a1 l := by
  let F := fun (a : ℕ → ℝ) (u : ℝ) => ∑' l, a l * P l u
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk1000r : (1000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1000
  have ha1_F1 : F a1 1 ≤ 20000 * (k : ℝ) ^ 2 := ha1_F1_ub
  have hFa1_ge : 4 * (k : ℝ) ^ 2 ≤ F a1 1 := by
    have h0eq := leg_coeff_eq_int h0 h1 hrec ha1_s 0
    simp only [Nat.cast_zero, mul_zero, zero_add, h0, mul_one, ha1_0] at h0eq
    have hcont := leg_tsum_continuous h0 h1 hrec ha1_s
    let u0 : ℝ := 1 - 1 / (2 * (k : ℝ) ^ 2)
    have hu0_gt : -1 ≤ u0 := by
      dsimp [u0]; have h1u : 1 / (2 * (k : ℝ) ^ 2) ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith only [hk1000r]
      linarith only [h1u]
    have hu0_le : u0 ≤ 1 := by dsimp [u0]; linarith [show 0 ≤ 1 / (2 * (k : ℝ) ^ 2) by positivity]
    have hI_F : ∀ a b : ℝ, -1 ≤ a → b ≤ 1 → a ≤ b → IntervalIntegrable (F a1) volume a b := fun a b ha hb hab =>
      (hcont.mono (by rw [Set.uIcc_of_le hab]; exact Set.Icc_subset_Icc ha hb)).intervalIntegrable
    have hsp := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (hI_F (-1) u0 (le_refl _) (hu0_le) hu0_gt) (hI_F u0 1 hu0_gt (le_refl _) hu0_le)
    have hneg : ∫ u in (-1 : ℝ)..u0, F a1 u ≤ 0 := by
      have h := intervalIntegral.integral_nonneg (μ := volume) (f := fun u => -F a1 u) hu0_gt fun u hu =>
        neg_nonneg.2 (ha1_le u ⟨hu.1, hu.2.trans hu0_le⟩ (by have h2 := hu.2; dsimp [u0] at h2; linarith only [h2, show 2 - 2 * (1 - 1 / (2 * (k : ℝ) ^ 2)) = 1 / (k : ℝ) ^ 2 by ring]))
      rw [intervalIntegral.integral_neg] at h; linarith only [h]
    have hpos_i : ∫ u in u0..1, F a1 u ≤ F a1 1 * (1 / (2 * (k : ℝ) ^ 2)) := by
      have hm := intervalIntegral.integral_mono_on (a := u0) (b := 1) hu0_le
        (hI_F u0 1 hu0_gt (le_refl _) hu0_le) intervalIntegrable_const
        (fun u hu => ha1_ub_F1 u ⟨hu0_gt.trans hu.1, hu.2⟩)
      rw [intervalIntegral.integral_const, smul_eq_mul, show (1 - u0) = 1 / (2 * (k : ℝ) ^ 2) by dsimp [u0]; ring] at hm
      linarith
    have h2eq : ∫ u in (-1 : ℝ)..1, F a1 u = 2 := by linarith
    have : 2 ≤ F a1 1 * (1 / (2 * (k : ℝ) ^ 2)) := by linarith
    rw [mul_one_div, le_div_iff₀ (by positivity)] at this; linarith
  have ha1_head : ∀ l ≤ Nat.ceil (2 * ε * (k : ℝ)), (1 - ε / 2) * (2 * (l : ℝ) + 1) ≤ a1 l := fun l hl => by
    have h0eq := leg_coeff_eq_int h0 h1 hrec ha1_s 0
    simp only [Nat.cast_zero, mul_zero, zero_add, h0, mul_one, ha1_0] at h0eq
    have hleq := leg_coeff_eq_int h0 h1 hrec ha1_s l
    have hcont := leg_tsum_continuous h0 h1 hrec ha1_s
    have hPcont := leg_cont h0 h1 hrec l
    have hdiff_eq : 1 - a1 l / (2 * (l : ℝ) + 1) = (1 / 2) * ∫ u in (-1 : ℝ)..1, F a1 u * (1 - P l u) := by
      have hI1 : IntervalIntegrable (F a1) volume (-1) 1 :=
        (hcont.mono (by rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)])).intervalIntegrable
      have hI2 : IntervalIntegrable (fun u => F a1 u * P l u) volume (-1) 1 :=
        ((hcont.mul hPcont.continuousOn).mono (by rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)])).intervalIntegrable
      have hdiv : a1 l / (2 * (l : ℝ) + 1) = (1 / 2) * ∫ u in (-1 : ℝ)..1, F a1 u * P l u := by
        have hne : 2 * (l : ℝ) + 1 ≠ 0 := by positivity
        dsimp only [F]; rw [← hleq]; field_simp [hne]
      calc 1 - a1 l / (2 * (l : ℝ) + 1)
          = (1 / 2) * (∫ u in (-1 : ℝ)..1, F a1 u) - (1 / 2) * (∫ u in (-1 : ℝ)..1, F a1 u * P l u) := by rw [hdiv]; dsimp only [F]; linarith only [h0eq]
        _ = (1 / 2) * ((∫ u in (-1 : ℝ)..1, F a1 u) - (∫ u in (-1 : ℝ)..1, F a1 u * P l u)) := by ring
        _ = (1 / 2) * ∫ u in (-1 : ℝ)..1, (F a1 u - F a1 u * P l u) := by rw [← intervalIntegral.integral_sub hI1 hI2]
        _ = (1 / 2) * ∫ u in (-1 : ℝ)..1, F a1 u * (1 - P l u) := by congr 1; exact intervalIntegral.integral_congr fun u _ => by ring
    let u0 : ℝ := 1 - 1 / (2 * (k : ℝ) ^ 2)
    have hu0_gt : -1 ≤ u0 := by
      dsimp [u0]; have h1u : 1 / (2 * (k : ℝ) ^ 2) ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith only [hk1000r]
      linarith only [h1u]
    have hu0_le : u0 ≤ 1 := by dsimp [u0]; linarith [show 0 ≤ 1 / (2 * (k : ℝ) ^ 2) by positivity]
    have hI_P : ∀ a b : ℝ, -1 ≤ a → b ≤ 1 → a ≤ b → IntervalIntegrable (fun u => F a1 u * (1 - P l u)) volume a b := fun a b ha hb hab =>
      ((hcont.mul (continuous_const.sub hPcont).continuousOn).mono (by rw [Set.uIcc_of_le hab]; exact Set.Icc_subset_Icc ha hb)).intervalIntegrable
    have hsp := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (hI_P (-1) u0 (le_refl _) hu0_le hu0_gt) (hI_P u0 1 hu0_gt (le_refl _) hu0_le)
    have hneg : ∫ u in (-1 : ℝ)..u0, F a1 u * (1 - P l u) ≤ 0 := by
      have h := intervalIntegral.integral_nonneg (μ := volume) (f := fun u => -(F a1 u * (1 - P l u))) hu0_gt fun u hu =>
        neg_nonneg.2 (mul_nonpos_of_nonpos_of_nonneg (ha1_le u ⟨hu.1, hu.2.trans hu0_le⟩ (by have h2 := hu.2; dsimp [u0] at h2; linarith only [h2, show 2 - 2 * (1 - 1 / (2 * (k : ℝ) ^ 2)) = 1 / (k : ℝ) ^ 2 by ring]))
          (by linarith only [(abs_le.1 (leg_abs_le_one h0 h1 hrec l ⟨hu.1, hu.2.trans hu0_le⟩)).2]))
      rw [intervalIntegral.integral_neg] at h; linarith only [h]
    have hεk : 10 ≤ ε * (k : ℝ) := by
      have : 10 ^ 12 ≤ (k : ℝ) * ε ^ 4 := (div_le_iff₀ (by positivity)).1 hk_big
      have he2 : ε ^ 2 ≤ 1 := by nlinarith only [hε, hε_le]
      have he4 : ε ^ 4 ≤ ε := by nlinarith only [he2, hε, hε_le, sq_nonneg ε]
      have h10 : 10 ^ 12 ≤ (k : ℝ) * ε := ‹10 ^ 12 ≤ (k : ℝ) * ε ^ 4›.trans (mul_le_mul_of_nonneg_left he4 hkpos.le)
      linarith only [h10]
    have hlr : (l : ℝ) ≤ 3 * ε * (k : ℝ) := by
      have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * ε * (k : ℝ))
      exact (Nat.cast_le.2 hl).trans (by linarith)
    have hpos_i : ∫ u in u0..1, F a1 u * (1 - P l u) ≤ ε := by
      have hm := intervalIntegral.integral_mono_on (a := u0) (b := 1) hu0_le
        (hI_P u0 1 hu0_gt (le_refl _) hu0_le) intervalIntegrable_const
        (fun u hu => by
          have h1P := leg_one_sub_le h0 h1 hrec l ⟨hu0_gt.trans hu.1, hu.2⟩
          have h1u : 1 - u ≤ 1 / (2 * (k : ℝ) ^ 2) := by dsimp [u0] at hu; linarith [hu.1]
          have hll : (l : ℝ) * ((l : ℝ) + 1) / 2 * (1 - u) ≤ 3 * ε ^ 2 := by
            have hnum : (l : ℝ) * ((l : ℝ) + 1) ≤ 10 * ε ^ 2 * (k : ℝ) ^ 2 := by nlinarith [hεk]
            calc _ ≤ (10 * ε ^ 2 * (k : ℝ) ^ 2 / 2) * (1 / (2 * (k : ℝ) ^ 2)) :=
                  mul_le_mul (by linarith) h1u (by linarith [hu.2]) (by positivity)
              _ = 5 / 2 * ε ^ 2 := by field_simp; ring
              _ ≤ 3 * ε ^ 2 := by nlinarith [sq_nonneg ε]
          have hFbd : F a1 u ≤ 20000 * (k : ℝ) ^ 2 := (ha1_ub_F1 u ⟨hu0_gt.trans hu.1, hu.2⟩).trans (ha1_F1)
          have hnn_1P : 0 ≤ 1 - P l u := by linarith [(abs_le.1 (leg_abs_le_one h0 h1 hrec l ⟨hu0_gt.trans hu.1, hu.2⟩)).2]
          exact mul_le_mul hFbd (h1P.trans hll) hnn_1P (by positivity))
      rw [intervalIntegral.integral_const, smul_eq_mul, show (1 - u0) = 1 / (2 * (k : ℝ) ^ 2) by dsimp [u0]; ring] at hm
      have hcalc : (1 / (2 * (k : ℝ) ^ 2)) * ((20000 * (k : ℝ) ^ 2) * (3 * ε ^ 2)) = 30000 * ε ^ 2 := by field_simp; ring
      have h1' : 30000 * ε ^ 2 ≤ ε := by nlinarith [hε, hε_le]
      linarith
    have hdiv_lb : 1 - ε / 2 ≤ a1 l / (2 * (l : ℝ) + 1) := by linarith [hdiff_eq, hsp, hneg, hpos_i]
    exact (le_div_iff₀ (by positivity : 0 < 2 * (l : ℝ) + 1)).1 hdiv_lb
  exact ⟨hFa1_ge, ha1_head⟩

lemma dcp_C_Fc_neg {P : ℕ → ℝ → ℝ} (h0 : ∀ t, P 0 t = 1) (h1 : ∀ t, P 1 t = t)
    (hrec : ∀ (l : ℕ) (t : ℝ), ((l : ℝ) + 2) * P (l + 2) t = (2 * (l : ℝ) + 3) * t * P (l + 1) t - ((l : ℝ) + 1) * P l t)
    {ε : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 1 / 40000) {k N M L : ℕ}
    (hk1000 : 1000 ≤ k) (hk_big : 10 ^ 12 / ε ^ 4 ≤ (k : ℝ))
    (_hL_eq : L = M * k) (hL_le_N : L ≤ N) (hN_ge : 4000 * (k : ℝ) ^ 2 * Real.log (k : ℝ) / ε ^ 2 ≤ (N : ℝ))
    (hN_le : (N : ℝ) + 1 ≤ (k : ℝ) ^ 5)
    (hN_tail : ∀ l, L < l → l ≤ N → legKernelH N l ≤ (k : ℝ) ^ (-(40 : ℝ)))
    {a1 c : ℕ → ℝ} (ha1_s : Summable (fun l => |a1 l|)) (ha1_nn : ∀ l, 0 ≤ a1 l)
    (ha1_le : ∀ u ∈ Set.Icc (-1 : ℝ) 1, 1 / (k : ℝ) ^ 2 ≤ 2 - 2 * u → ∑' l, a1 l * P l u ≤ 0)
    (ha1_ub_F1 : ∀ u ∈ Set.Icc (-1 : ℝ) 1, ∑' l, a1 l * P l u ≤ ∑' l, a1 l * P l 1)
    (ha1_F1 : ∑' l, a1 l * P l 1 ≤ 20000 * (k : ℝ) ^ 2)
    (hc_eq : ∀ l, c l = if l ≤ L then legKernelH N l * a1 l else 0)
    {θ : ℝ} (hθlo : (1 + 2 * ε) / (k : ℝ) ≤ θ) (hθpi : θ ≤ Real.pi) :
    ∑ l ∈ Finset.range (L + 1), c l * P l (Real.cos θ) ≤ (k : ℝ) ^ (-(30 : ℝ)) := by
  let F := fun (a : ℕ → ℝ) (u : ℝ) => ∑' l, a l * P l u
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk1000r : (1000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1000
  have hconv := leg_kernel_conv h0 h1 hrec ha1_s N θ
  have hsp_eq : ∑ l ∈ Finset.range (N + 1), legKernelH N l * a1 l * P l (Real.cos θ) =
      (∑ l ∈ Finset.range (L + 1), c l * P l (Real.cos θ)) +
      (∑ l ∈ Finset.Ico (L + 1) (N + 1), legKernelH N l * a1 l * P l (Real.cos θ)) := by
    have hrw : Finset.range (N + 1) = Finset.range (L + 1) ∪ Finset.Ico (L + 1) (N + 1) := by
      ext l; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdj : Disjoint (Finset.range (L + 1)) (Finset.Ico (L + 1) (N + 1)) :=
      Finset.disjoint_left.2 fun l h1' h2' => by have := Finset.mem_range.1 h1'; have := (Finset.mem_Ico.1 h2').1; omega
    rw [hrw, Finset.sum_union hdj]; congr 1
    exact Finset.sum_congr rfl fun l hl => by simp [hc_eq, Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)]
  have htail_LN : |∑ l ∈ Finset.Ico (L + 1) (N + 1), legKernelH N l * a1 l * P l (Real.cos θ)| ≤ (k : ℝ) ^ (-(32 : ℝ)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ l ∈ Finset.Ico (L + 1) (N + 1), (k : ℝ) ^ (-(40 : ℝ)) * a1 l := by
          refine Finset.sum_le_sum fun l hl => ?_
          have hLl : L < l := by have := (Finset.mem_Ico.1 hl).1; omega
          have hlN : l ≤ N := by have := (Finset.mem_Ico.1 hl).2; omega
          rw [abs_mul, abs_mul, abs_of_nonneg (legKernelH_bounds N l).1, abs_of_nonneg (ha1_nn l)]
          calc _ ≤ (k : ℝ) ^ (-(40 : ℝ)) * a1 l * 1 :=
                mul_le_mul (mul_le_mul_of_nonneg_right (hN_tail l hLl hlN) (ha1_nn l))
                  (leg_abs_le_one h0 h1 hrec l ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩) (abs_nonneg _) (mul_nonneg (Real.rpow_nonneg hkpos.le _) (ha1_nn l))
            _ = _ := by ring
      _ ≤ (k : ℝ) ^ (-(40 : ℝ)) * F a1 1 := by
          rw [← Finset.mul_sum]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          dsimp [F]; simp_rw [leg_one h0 h1 hrec, mul_one]
          exact (ha1_s.congr fun l => abs_of_nonneg (ha1_nn l)).sum_le_tsum _ fun l _ => ha1_nn l
      _ ≤ (k : ℝ) ^ (-(40 : ℝ)) * (20000 * (k : ℝ) ^ 2) := mul_le_mul_of_nonneg_left ha1_F1 (by positivity)
      _ ≤ (k : ℝ) ^ (-(32 : ℝ)) := by
          have hk6 : (20000 : ℝ) ≤ (k : ℝ) ^ (6 : ℝ) := by
            rw [show (k : ℝ) ^ (6 : ℝ) = (k : ℝ) ^ 6 by norm_cast]
            have h2 : (20000 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith only [hk1000r]
            have h4 : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ (by linarith only [hk1000r])
            have hm := mul_le_mul_of_nonneg_left h4 (sq_nonneg (k : ℝ))
            linarith only [h2, hm]
          calc _ ≤ (k : ℝ) ^ (-(40 : ℝ)) * ((k : ℝ) ^ (6 : ℝ) * (k : ℝ) ^ (2 : ℝ)) := by
                rw [show (k : ℝ) ^ (2 : ℝ) = (k : ℝ) ^ 2 by rw [Real.rpow_two]]
                exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk6 (by positivity)) (by positivity)
            _ = (k : ℝ) ^ (-(32 : ℝ)) := by rw [← Real.rpow_add hkpos, ← Real.rpow_add hkpos]; norm_num
  have hconv_ub : ∑ l ∈ Finset.range (N + 1), legKernelH N l * a1 l * P l (Real.cos θ) ≤ (k : ℝ) ^ (-(200 : ℝ)) := by
    rw [hconv]
    have hβ0_lt : ε / (k : ℝ) ≤ Real.pi := by
      have : ε / (k : ℝ) ≤ 1 := by rw [div_le_one hkpos]; linarith
      linarith [Real.pi_gt_three]
    have harg_bd : ∀ β ∈ Set.Icc (0 : ℝ) Real.pi, ∀ φ : ℝ,
        Real.cos θ * Real.cos β + Real.sin θ * Real.sin β * Real.cos φ ∈ Set.Icc (-1 : ℝ) 1 := fun β hβ φ => by
      have hθ_nn : 0 ≤ θ := by linarith only [hθlo, show 0 ≤ (1 + 2 * ε) / (k : ℝ) by positivity]
      have hs1 : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ_nn hθpi
      have hs2 : 0 ≤ Real.sin β := Real.sin_nonneg_of_nonneg_of_le_pi hβ.1 hβ.2
      have hs12 : 0 ≤ Real.sin θ * Real.sin β := mul_nonneg hs1 hs2
      have hlo : Real.cos (θ + β) ≤ Real.cos θ * Real.cos β + Real.sin θ * Real.sin β * Real.cos φ := by
        rw [Real.cos_add]; linarith only [mul_le_mul_of_nonneg_left (Real.neg_one_le_cos φ) hs12]
      have hhi : Real.cos θ * Real.cos β + Real.sin θ * Real.sin β * Real.cos φ ≤ Real.cos (θ - β) := by
        rw [Real.cos_sub]; linarith only [mul_le_mul_of_nonneg_left (Real.cos_le_one φ) hs12]
      exact ⟨(Real.neg_one_le_cos _).trans hlo, hhi.trans (Real.cos_le_one _)⟩
    let gcl : ℝ → ℝ := fun u => F a1 (max (-1) (min 1 u))
    have hgcl_eq : ∀ u ∈ Set.Icc (-1 : ℝ) 1, gcl u = F a1 u := fun u hu => by dsimp [gcl]; rw [min_eq_right hu.2, max_eq_right hu.1]
    have hgcl_cont : Continuous gcl :=
      (leg_tsum_continuous h0 h1 hrec ha1_s).comp_continuous
        (continuous_const.max (continuous_const.min continuous_id))
        fun u => ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    have hinner_c : Continuous (fun β : ℝ =>
        (∫ φ in (0 : ℝ)..(2 * Real.pi), gcl (Real.cos θ * Real.cos β + Real.sin θ * Real.sin β * Real.cos φ)) *
        (((N : ℝ) + 1) * ((1 + Real.cos β) / 2) ^ N * Real.sin β)) := by
      refine Continuous.mul ?_ ((continuous_const.mul (((continuous_const.add Real.continuous_cos).div_const 2).pow N)).mul Real.continuous_sin)
      refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ _ _
      exact hgcl_cont.comp (by fun_prop)
    have hI_congr : ∀ a b : ℝ, 0 ≤ a → b ≤ Real.pi → a ≤ b →
        ∫ β in a..b, (∫ φ in (0 : ℝ)..(2 * Real.pi), F a1 (Real.cos θ * Real.cos β + Real.sin θ * Real.sin β * Real.cos φ)) *
          (((N : ℝ) + 1) * ((1 + Real.cos β) / 2) ^ N * Real.sin β) =
        ∫ β in a..b, (∫ φ in (0 : ℝ)..(2 * Real.pi), gcl (Real.cos θ * Real.cos β + Real.sin θ * Real.sin β * Real.cos φ)) *
          (((N : ℝ) + 1) * ((1 + Real.cos β) / 2) ^ N * Real.sin β) := fun a b ha hb hab =>
      intervalIntegral.integral_congr fun β hβ => by
        rw [Set.uIcc_of_le hab] at hβ; congr 1
        exact intervalIntegral.integral_congr fun φ _ => (hgcl_eq _ (harg_bd β ⟨ha.trans hβ.1, hβ.2.trans hb⟩ φ)).symm
    rw [hI_congr 0 Real.pi (le_refl _) (le_refl _) Real.pi_pos.le]
    have hsp_b := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hinner_c.intervalIntegrable 0 (ε / (k : ℝ))) (hinner_c.intervalIntegrable (ε / (k : ℝ)) Real.pi)
    have hsmall : ∫ β in (0 : ℝ)..(ε / (k : ℝ)),
        (∫ φ in (0 : ℝ)..(2 * Real.pi), gcl (Real.cos θ * Real.cos β + Real.sin θ * Real.sin β * Real.cos φ)) *
        (((N : ℝ) + 1) * ((1 + Real.cos β) / 2) ^ N * Real.sin β) ≤ 0 := by
      have hsm := intervalIntegral.integral_nonneg (μ := volume) (a := (0 : ℝ)) (b := ε / (k : ℝ))
        (f := fun β => -((∫ φ in (0 : ℝ)..(2 * Real.pi), gcl (Real.cos θ * Real.cos β + Real.sin θ * Real.sin β * Real.cos φ)) *
          (((N : ℝ) + 1) * ((1 + Real.cos β) / 2) ^ N * Real.sin β)))
        (by positivity) fun β hβ => neg_nonneg.2 <| by
        refine mul_nonpos_of_nonpos_of_nonneg (by
          have hφ := intervalIntegral.integral_nonneg (μ := volume) (a := (0 : ℝ)) (b := 2 * Real.pi)
            (f := fun φ => -gcl (Real.cos θ * Real.cos β + Real.sin θ * Real.sin β * Real.cos φ))
            (by positivity) fun φ _ => neg_nonneg.2 (by
          have hε1 : ε / (k : ℝ) ≤ (1 + 2 * ε) / (k : ℝ) :=
            div_le_div_of_nonneg_right (by linarith only [hε]) hkpos.le
          have hθβ_nn : 0 ≤ θ - β := by linarith only [hθlo, hβ.2, hε1]
          have hθβ_pi : θ - β ≤ Real.pi := by linarith only [hθpi, hβ.1]
          have hcos_le : Real.cos θ * Real.cos β + Real.sin θ * Real.sin β * Real.cos φ ≤ Real.cos (θ - β) := by
            rw [Real.cos_sub]
            have hs1 : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith only [hθlo, show 0 ≤ (1 + 2 * ε) / (k : ℝ) by positivity]) hθpi
            have hs2 : 0 ≤ Real.sin β := Real.sin_nonneg_of_nonneg_of_le_pi hβ.1 (hβ.2.trans hβ0_lt)
            linarith only [mul_le_mul_of_nonneg_left (Real.cos_le_one φ) (mul_nonneg hs1 hs2)]
          have h1_le : (1 + ε) / (k : ℝ) ≤ θ - β := by
            have hsub : (1 + 2 * ε) / (k : ℝ) - ε / (k : ℝ) = (1 + ε) / (k : ℝ) := by ring
            linarith only [hθlo, hβ.2, hsub]
          have hcos_le2 : Real.cos (θ - β) ≤ Real.cos ((1 + ε) / (k : ℝ)) :=
            Real.antitoneOn_cos ⟨by positivity, h1_le.trans hθβ_pi⟩ ⟨hθβ_nn, hθβ_pi⟩ h1_le
          have hgap_c : 1 / (k : ℝ) ^ 2 ≤ 2 - 2 * Real.cos ((1 + ε) / (k : ℝ)) := by
            set x : ℝ := (1 + ε) / (2 * (k : ℝ))
            have hx0 : 0 ≤ x := by positivity
            have hx1 : x ≤ 1 := by
              dsimp [x]; rw [div_le_one (by positivity)]; nlinarith only [hε_le, hk1000r]
            have hsin_lb : x - x ^ 3 / 6 ≤ Real.sin x := by
              have h := (abs_le.1 (abs_sin_sub_id_le (x := x) (by rwa [abs_of_nonneg hx0]))).1
              rw [abs_of_nonneg hx0] at h; linarith only [h]
            have heq : 2 - 2 * Real.cos ((1 + ε) / (k : ℝ)) = 4 * (Real.sin x) ^ 2 := by
              have h := Real.cos_two_mul x
              rw [show 2 * x = (1 + ε) / (k : ℝ) by dsimp [x]; ring] at h
              linarith only [h, Real.sin_sq_add_cos_sq x]
            rw [heq]
            have hsub_nn : 0 ≤ x - x ^ 3 / 6 := by
              have hx2 : x ^ 2 ≤ 1 := by nlinarith only [hx0, hx1]
              have hm := mul_le_mul_of_nonneg_left (show x ^ 2 / 6 ≤ 1 by linarith only [hx2]) hx0
              linarith only [hm]
            have hsq_s : (x - x ^ 3 / 6) ^ 2 ≤ (Real.sin x) ^ 2 := pow_le_pow_left₀ hsub_nn hsin_lb 2
            have hfac : 4 * (x - x ^ 3 / 6) ^ 2 = ((1 + ε) ^ 2 * (1 - x ^ 2 / 6) ^ 2) / (k : ℝ) ^ 2 := by
              dsimp [x]; field_simp; norm_num
            have hnum_ge1 : (1 : ℝ) ≤ (1 + ε) ^ 2 * (1 - x ^ 2 / 6) ^ 2 := by
              have hx2 : x ^ 2 ≤ ε := by
                have hbig4 : 10 ^ 12 ≤ (k : ℝ) * ε ^ 4 := (div_le_iff₀ (by positivity)).1 hk_big
                have he2 : ε ^ 2 ≤ 1 := by nlinarith only [hε, hε_le]
                have he4 : ε ^ 4 ≤ ε := by nlinarith only [he2, hε, hε_le, sq_nonneg ε]
                have h10 : 10 ^ 12 ≤ (k : ℝ) * ε := hbig4.trans (mul_le_mul_of_nonneg_left he4 hkpos.le)
                dsimp [x]; rw [div_pow, div_le_iff₀ (by positivity)]
                have hm := mul_le_mul_of_nonneg_right h10 hkpos.le
                nlinarith only [hε, hε_le, hk1000r, hm]
              have h1' : 1 - x ^ 2 / 3 ≤ (1 - x ^ 2 / 6) ^ 2 := by nlinarith only [sq_nonneg (x ^ 2 / 6)]
              have h2' : 1 + 2 * ε ≤ (1 + ε) ^ 2 := by nlinarith only [sq_nonneg ε]
              have h3' : 1 - ε / 3 ≤ 1 - x ^ 2 / 3 := by linarith only [hx2]
              have hm := mul_le_mul h2' (h3'.trans h1') (by linarith only [hε_le]) (by positivity)
              nlinarith only [hm, hε, hε_le]
            have h1x : 1 / (k : ℝ) ^ 2 ≤ 4 * (x - x ^ 3 / 6) ^ 2 := by
              rw [hfac]; exact div_le_div_of_nonneg_right hnum_ge1 (by positivity)
            linarith only [h1x, hsq_s]
          rw [hgcl_eq _ (harg_bd β ⟨hβ.1, hβ.2.trans hβ0_lt⟩ φ)]
          exact ha1_le _ (harg_bd β ⟨hβ.1, hβ.2.trans hβ0_lt⟩ φ) (by linarith only [hcos_le, hcos_le2, hgap_c]))
          rw [intervalIntegral.integral_neg] at hφ; linarith only [hφ])
          (mul_nonneg (mul_nonneg (by positivity) (pow_nonneg (by linarith [Real.neg_one_le_cos β]) N))
            (Real.sin_nonneg_of_nonneg_of_le_pi hβ.1 (hβ.2.trans hβ0_lt)))
      rw [intervalIntegral.integral_neg] at hsm; linarith only [hsm]
    have hlarge : ∫ β in (ε / (k : ℝ))..Real.pi,
        (∫ φ in (0 : ℝ)..(2 * Real.pi), gcl (Real.cos θ * Real.cos β + Real.sin θ * Real.sin β * Real.cos φ)) *
        (((N : ℝ) + 1) * ((1 + Real.cos β) / 2) ^ N * Real.sin β) ≤
        4 * Real.pi * (k : ℝ) ^ (-(200 : ℝ)) := by
      have hpow_bd : ∀ β ∈ Set.Icc (ε / (k : ℝ)) Real.pi, ((1 + Real.cos β) / 2) ^ N ≤ (k : ℝ) ^ (-(250 : ℝ)) := fun β hβ => by
        have hcos_b : Real.cos β ≤ Real.cos (ε / (k : ℝ)) :=
          Real.antitoneOn_cos ⟨by positivity, hβ0_lt⟩ ⟨by linarith [hβ.1, show 0 ≤ ε / (k : ℝ) by positivity], hβ.2⟩ hβ.1
        have h1c : (1 + Real.cos β) / 2 ≤ 1 - ε ^ 2 / (16 * (k : ℝ) ^ 2) := by
          have hsin_lb : ε / (4 * (k : ℝ)) ≤ Real.sin (ε / (2 * (k : ℝ))) := by
            have := Real.mul_le_sin (show 0 ≤ ε / (2 * (k : ℝ)) by positivity)
              (show ε / (2 * (k : ℝ)) ≤ Real.pi / 2 by
                have h1e : ε / (2 * (k : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith only [hε_le, hk1000r]
                linarith only [h1e, Real.pi_gt_three])
            have h2pi : (1 : ℝ) / 2 ≤ 2 / Real.pi := by rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]; linarith only [Real.pi_le_four]
            have hmul := mul_le_mul_of_nonneg_right h2pi (show 0 ≤ ε / (2 * (k : ℝ)) by positivity)
            have hsimp : (1 : ℝ) / 2 * (ε / (2 * (k : ℝ))) = ε / (4 * (k : ℝ)) := by ring
            linarith only [this, hmul, hsimp]
          have heq : (1 + Real.cos (ε / (k : ℝ))) / 2 = 1 - (Real.sin (ε / (2 * (k : ℝ)))) ^ 2 := by
            have := Real.cos_two_mul (ε / (2 * (k : ℝ)))
            rw [show 2 * (ε / (2 * (k : ℝ))) = ε / (k : ℝ) by ring] at this
            nlinarith [Real.sin_sq_add_cos_sq (ε / (2 * (k : ℝ)))]
          have hsq : (ε / (4 * (k : ℝ))) ^ 2 ≤ (Real.sin (ε / (2 * (k : ℝ)))) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hsin_lb 2
          have hrew : (ε / (4 * (k : ℝ))) ^ 2 = ε ^ 2 / (16 * (k : ℝ) ^ 2) := by ring
          linarith only [hcos_b, heq, hsq, hrew]
        have hnn_c : 0 ≤ (1 + Real.cos β) / 2 := by linarith [Real.neg_one_le_cos β]
        calc ((1 + Real.cos β) / 2) ^ N
            ≤ (1 - ε ^ 2 / (16 * (k : ℝ) ^ 2)) ^ N := pow_le_pow_left₀ hnn_c h1c N
          _ ≤ (Real.exp (-(ε ^ 2 / (16 * (k : ℝ) ^ 2)))) ^ N :=
              pow_le_pow_left₀ (by
                have h1e : ε ^ 2 / (16 * (k : ℝ) ^ 2) ≤ 1 := by
                  rw [div_le_one (by positivity)]
                  have he2 : ε ^ 2 ≤ 1 := by nlinarith only [hε, hε_le]
                  have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith only [hk1000r]
                  linarith only [he2, hk2]
                linarith only [h1e])
                (by linarith only [Real.add_one_le_exp (-(ε ^ 2 / (16 * (k : ℝ) ^ 2)))]) N
          _ = Real.exp (-(N : ℝ) * (ε ^ 2 / (16 * (k : ℝ) ^ 2))) := by rw [← Real.exp_nat_mul]; congr 1; ring
          _ ≤ Real.exp (-(250 * Real.log (k : ℝ))) := Real.exp_le_exp.2 <| by
              have h1' := mul_le_mul_of_nonneg_right hN_ge (by positivity : 0 ≤ ε ^ 2 / (16 * (k : ℝ) ^ 2))
              have h2' : 4000 * (k : ℝ) ^ 2 * Real.log (k : ℝ) / ε ^ 2 * (ε ^ 2 / (16 * (k : ℝ) ^ 2)) = 250 * Real.log (k : ℝ) := by
                calc _ = (4000 / 16) * Real.log (k : ℝ) := by field_simp
                  _ = 250 * Real.log (k : ℝ) := by norm_num
              linarith only [h1', h2']
          _ = (k : ℝ) ^ (-(250 : ℝ)) := by rw [Real.rpow_def_of_pos hkpos]; congr 1; ring
      have hm := intervalIntegral.integral_mono_on (μ := volume) (a := ε / (k : ℝ)) (b := Real.pi) hβ0_lt
        (hinner_c.intervalIntegrable _ _) ((continuous_const.mul Real.continuous_sin).intervalIntegrable _ _)
        (fun β hβ => by
          have hφ_bd : ∫ φ in (0 : ℝ)..(2 * Real.pi), gcl (Real.cos θ * Real.cos β + Real.sin θ * Real.sin β * Real.cos φ) ≤
              (2 * Real.pi) * (20000 * (k : ℝ) ^ 2) := by
            have hcφ : Continuous (fun φ : ℝ => gcl (Real.cos θ * Real.cos β + Real.sin θ * Real.sin β * Real.cos φ)) :=
              hgcl_cont.comp (by fun_prop)
            have hmi := intervalIntegral.integral_mono_on (μ := volume) (a := (0 : ℝ)) (b := 2 * Real.pi) (by positivity)
              (hcφ.intervalIntegrable _ _) (intervalIntegrable_const (μ := volume)) fun φ _ => by
                have hb := harg_bd β ⟨by linarith only [hβ.1, show 0 ≤ ε / (k : ℝ) by positivity], hβ.2⟩ φ
                rw [hgcl_eq _ hb]
                exact (ha1_ub_F1 _ hb).trans ha1_F1
            rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmi; exact hmi
          have hsin_nn : 0 ≤ Real.sin β := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hβ.1, show 0 ≤ ε / (k : ℝ) by positivity]) hβ.2
          have hK_bd : ((N : ℝ) + 1) * ((1 + Real.cos β) / 2) ^ N ≤ (k : ℝ) ^ (-(245 : ℝ)) := by
            calc _ ≤ (k : ℝ) ^ 5 * (k : ℝ) ^ (-(250 : ℝ)) := mul_le_mul hN_le (hpow_bd β hβ) (pow_nonneg (by linarith only [Real.neg_one_le_cos β]) N) (by positivity)
              _ = (k : ℝ) ^ (-(245 : ℝ)) := by rw [← Real.rpow_natCast (k : ℝ) 5, ← Real.rpow_add hkpos]; norm_num
          have hcoef : (2 * Real.pi) * (20000 * (k : ℝ) ^ 2) * (k : ℝ) ^ (-(245 : ℝ)) ≤ 2 * Real.pi * (k : ℝ) ^ (-(200 : ℝ)) := by
            have hk43 : (20000 : ℝ) ≤ (k : ℝ) ^ (43 : ℝ) := by
              have h1' : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ (43 : ℝ) := by
                rw [show (k : ℝ) ^ 2 = (k : ℝ) ^ (2 : ℝ) by rw [Real.rpow_two]]
                exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hk1000r]) (by norm_num)
              have h2' : (20000 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith only [hk1000r]
              exact h2'.trans h1'
            calc _ = 2 * Real.pi * ((20000 : ℝ) * (k : ℝ) ^ (2 : ℝ) * (k : ℝ) ^ (-(245 : ℝ))) := by rw [Real.rpow_two]; ring
              _ ≤ 2 * Real.pi * ((k : ℝ) ^ (43 : ℝ) * (k : ℝ) ^ (2 : ℝ) * (k : ℝ) ^ (-(245 : ℝ))) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk43 (by positivity)) (by positivity)) (by positivity)
              _ = 2 * Real.pi * (k : ℝ) ^ (-(200 : ℝ)) := by rw [← Real.rpow_add hkpos, ← Real.rpow_add hkpos]; norm_num
          calc _ ≤ ((2 * Real.pi) * (20000 * (k : ℝ) ^ 2)) * (((N : ℝ) + 1) * ((1 + Real.cos β) / 2) ^ N * Real.sin β) :=
                mul_le_mul_of_nonneg_right hφ_bd (mul_nonneg (mul_nonneg (by positivity) (pow_nonneg (by linarith [Real.neg_one_le_cos β]) N)) hsin_nn)
            _ ≤ ((2 * Real.pi) * (20000 * (k : ℝ) ^ 2)) * ((k : ℝ) ^ (-(245 : ℝ)) * Real.sin β) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hK_bd hsin_nn) (by positivity)
            _ = ((2 * Real.pi) * (20000 * (k : ℝ) ^ 2) * (k : ℝ) ^ (-(245 : ℝ))) * Real.sin β := by ring
            _ ≤ (2 * Real.pi * (k : ℝ) ^ (-(200 : ℝ))) * Real.sin β := mul_le_mul_of_nonneg_right hcoef hsin_nn)
      have hsin_int : ∫ β in (ε / (k : ℝ))..Real.pi, Real.sin β ≤ 2 := by
        have hd : ∀ β ∈ Set.uIcc (ε / (k : ℝ)) Real.pi, HasDerivAt (fun x => -Real.cos x) (Real.sin β) β := fun β _ =>
          Real.hasDerivAt_cos β |>.neg |>.congr_deriv (by ring)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (Real.continuous_sin.intervalIntegrable _ _)]
        simp only [Real.cos_pi]; linarith only [Real.cos_le_one (ε / (k : ℝ))]
      change _ ≤ ∫ u in (ε / (k : ℝ))..Real.pi, (2 * Real.pi * (k : ℝ) ^ (-(200 : ℝ))) * Real.sin u at hm
      rw [intervalIntegral.integral_const_mul] at hm
      have hmul := mul_le_mul_of_nonneg_left hsin_int (show 0 ≤ 2 * Real.pi * (k : ℝ) ^ (-(200 : ℝ)) by positivity)
      linarith only [hm, hmul]
    have : (1 / (4 * Real.pi)) * (4 * Real.pi * (k : ℝ) ^ (-(200 : ℝ))) = (k : ℝ) ^ (-(200 : ℝ)) := by
      field_simp [Real.pi_ne_zero]
    have htot := add_le_add hsmall hlarge
    rw [hsp_b, zero_add] at htot
    have hm := mul_le_mul_of_nonneg_left htot (show 0 ≤ 1 / (4 * Real.pi) by positivity)
    linarith only [hm, this]
  have hk200 : (k : ℝ) ^ (-(200 : ℝ)) ≤ (k : ℝ) ^ (-(32 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have h2k32 : 2 * (k : ℝ) ^ (-(32 : ℝ)) ≤ (k : ℝ) ^ (-(30 : ℝ)) := by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) ^ (2 : ℝ) := by rw [Real.rpow_two]; nlinarith only [hk1000r]
    calc 2 * (k : ℝ) ^ (-(32 : ℝ)) ≤ (k : ℝ) ^ (2 : ℝ) * (k : ℝ) ^ (-(32 : ℝ)) := mul_le_mul_of_nonneg_right hk2 (by positivity)
      _ = (k : ℝ) ^ (-(30 : ℝ)) := by rw [← Real.rpow_add hkpos]; norm_num
  linarith [hsp_eq, (abs_le.1 htail_LN).1, hconv_ub, hk200, h2k32]

lemma dcp_C_b'_neg {P : ℕ → ℝ → ℝ} (h0 : ∀ t, P 0 t = 1) (h1 : ∀ t, P 1 t = t)
    (hrec : ∀ (l : ℕ) (t : ℝ), ((l : ℝ) + 2) * P (l + 2) t = (2 * (l : ℝ) + 3) * t * P (l + 1) t - ((l : ℝ) + 1) * P l t)
    {ε C_in η1_c η2_c η1 : ℝ} (hε : 0 < ε) (hCin_p : 0 < C_in) (hη1_c_pos : 0 < η1_c)
    {k k' M L K : ℕ} (hη1_eq : η1 = η1_c * (k : ℝ) ^ 2) (hk1000 : 1000 ≤ k) (hM1 : 1 ≤ M) (hL_eq : L = M * k)
    (hk'_ge : (1 + 4 * ε) * (k : ℝ) ≤ (k' : ℝ))
    (hk_η1 : 1000 / η1_c ≤ (k : ℝ))
    (hK_le_r : (K : ℝ) ≤ 2 * (k : ℝ) ^ ((101 : ℝ) / 100))
    (hM2_bd : ((M : ℝ) + 1) ^ 2 ≤ (min η1_c η2_c / (10 ^ 12 * (C_in + 1))) * (k : ℝ) ^ ((1 : ℝ) / 5))
    {c : ℕ → ℝ} (hSc_ub : ∑ l ∈ Finset.range (L + 1), |c l| ≤ 20000 * (k : ℝ) ^ 2)
    (hFc_neg : ∀ θ : ℝ, (1 + 2 * ε) / (k : ℝ) ≤ θ → θ ≤ Real.pi →
      ∑ l ∈ Finset.range (L + 1), c l * P l (Real.cos θ) ≤ (k : ℝ) ^ (-(30 : ℝ)))
    {g_b : ℝ → ℝ} (hgb_nn : ∀ r : ℝ, 0 ≤ g_b r)
    {m : ℕ} (hm : m > k') (hmK : m ≤ K) :
    g_b (((m : ℝ) + 1 / 2) / (2 * Real.pi * (k : ℝ))) *
        (∑ l ∈ Finset.range (L + 1), c l * besselJ0 ((l : ℝ) / (k : ℝ) ^ 2 * ((m : ℝ) + 1 / 2))) -
      η1 * g_b (((m : ℝ) + 1 / 2) / (2 * Real.pi * (k : ℝ))) ≤ 0 := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk1000r : (1000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1000
  rw [show g_b (((m : ℝ) + 1 / 2) / (2 * Real.pi * (k : ℝ))) *
      (∑ l ∈ Finset.range (L + 1), c l * besselJ0 ((l : ℝ) / (k : ℝ) ^ 2 * ((m : ℝ) + 1 / 2))) -
      η1 * g_b (((m : ℝ) + 1 / 2) / (2 * Real.pi * (k : ℝ))) =
      g_b (((m : ℝ) + 1 / 2) / (2 * Real.pi * (k : ℝ))) *
      ((∑ l ∈ Finset.range (L + 1), c l * besselJ0 ((l : ℝ) / (k : ℝ) ^ 2 * ((m : ℝ) + 1 / 2))) - η1) by ring]
  refine mul_nonpos_of_nonneg_of_nonpos (hgb_nn _) ?_
  let θm : ℝ := ((m : ℝ) + 1 / 2) / (k : ℝ) ^ 2
  have hθm_nn : 0 ≤ θm := by positivity
  have hθm_lo : (1 + 2 * ε) / (k : ℝ) ≤ θm := by
    have hmk' : (k' : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm.le
    have h1' : (1 + 4 * ε) * (k : ℝ) ≤ (m : ℝ) + 1 / 2 := by linarith [hk'_ge]
    calc (1 + 2 * ε) / (k : ℝ) ≤ (1 + 4 * ε) / (k : ℝ) := div_le_div_of_nonneg_right (by linarith only [hε]) hkpos.le
      _ = (1 + 4 * ε) * (k : ℝ) / (k : ℝ) ^ 2 := by field_simp
      _ ≤ θm := div_le_div_of_nonneg_right h1' (by positivity)
  have hθm_ub : θm ≤ 3 * (k : ℝ) ^ (-(99 : ℝ) / 100) := by
    have hmr : (m : ℝ) + 1 / 2 ≤ 3 * (k : ℝ) ^ ((101 : ℝ) / 100) := by
      have h1' : (m : ℝ) ≤ 2 * (k : ℝ) ^ ((101 : ℝ) / 100) := (Nat.cast_le.2 hmK).trans hK_le_r
      have h2' : (1 : ℝ) ≤ (k : ℝ) ^ ((101 : ℝ) / 100) := Real.one_le_rpow (by linarith) (by norm_num)
      linarith
    calc θm ≤ 3 * (k : ℝ) ^ ((101 : ℝ) / 100) / (k : ℝ) ^ 2 := div_le_div_of_nonneg_right hmr (by positivity)
      _ = 3 * ((k : ℝ) ^ ((101 : ℝ) / 100) / (k : ℝ) ^ (2 : ℝ)) := by rw [Real.rpow_two]; ring
      _ = 3 * (k : ℝ) ^ (-(99 : ℝ) / 100) := by rw [← Real.rpow_sub hkpos]; norm_num
  have hθm_le1 : θm ≤ 1 := hθm_ub.trans <| by
    have h10 : (10 : ℝ) ≤ (k : ℝ) ^ ((99 : ℝ) / 100) := by
      have hsq : (10 : ℝ) ≤ (1000 : ℝ) ^ ((1 : ℝ) / 2) := by
        rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      have h2' : (1000 : ℝ) ^ ((1 : ℝ) / 2) ≤ (1000 : ℝ) ^ ((99 : ℝ) / 100) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      exact (hsq.trans h2').trans (Real.rpow_le_rpow (by norm_num) hk1000r (by norm_num))
    rw [show (-(99 : ℝ) : ℝ) / 100 = -((99 : ℝ) / 100) by ring, Real.rpow_neg hkpos.le,
      show 3 * ((k : ℝ) ^ ((99 : ℝ) / 100))⁻¹ = 3 / (k : ℝ) ^ ((99 : ℝ) / 100) by ring,
      div_le_one (by positivity)]; linarith
  have hfc := hFc_neg θm hθm_lo (hθm_le1.trans (by linarith [Real.pi_gt_three]))
  have hJP_err : |(∑ l ∈ Finset.range (L + 1), c l * besselJ0 ((l : ℝ) / (k : ℝ) ^ 2 * ((m : ℝ) + 1 / 2))) -
      (∑ l ∈ Finset.range (L + 1), c l * P l (Real.cos θm))| ≤
      220000 * ((M : ℝ) + 1) * (k : ℝ) ^ ((102 : ℝ) / 100) := by
    rw [← Finset.sum_sub_distrib]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ l ∈ Finset.range (L + 1), |c l| * (11 * ((M : ℝ) + 1) * (k : ℝ) ^ (-(98 : ℝ) / 100)) := by
          refine Finset.sum_le_sum fun l hl => ?_
          rw [show c l * besselJ0 ((l : ℝ) / (k : ℝ) ^ 2 * ((m : ℝ) + 1 / 2)) - c l * P l (Real.cos θm) = c l * (besselJ0 ((l : ℝ) * θm) - P l (Real.cos θm)) by dsimp [θm]; ring, abs_mul, abs_sub_comm]
          have hd := leg_bessel_diff h0 h1 hrec l hθm_nn hθm_le1
          have hlr : (l : ℝ) ≤ (M : ℝ) * (k : ℝ) := by have h := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl); rw [hL_eq] at h; exact_mod_cast h
          have hθ2 : θm ^ 2 ≤ 9 * (k : ℝ) ^ (-(198 : ℝ) / 100) := by
            calc θm ^ 2 ≤ (3 * (k : ℝ) ^ (-(99 : ℝ) / 100)) ^ 2 := pow_le_pow_left₀ hθm_nn hθm_ub 2
              _ = 9 * ((k : ℝ) ^ (-(99 : ℝ) / 100)) ^ 2 := by ring
              _ = 9 * (k : ℝ) ^ (-(198 : ℝ) / 100) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hkpos.le]; norm_num
          have hlt2 : (l : ℝ) * θm ^ 2 ≤ 9 * (M : ℝ) * (k : ℝ) ^ (-(98 : ℝ) / 100) := by
            calc _ ≤ ((M : ℝ) * (k : ℝ)) * (9 * (k : ℝ) ^ (-(198 : ℝ) / 100)) := mul_le_mul hlr hθ2 (sq_nonneg _) (by positivity)
              _ = 9 * (M : ℝ) * ((k : ℝ) ^ (1 : ℝ) * (k : ℝ) ^ (-(198 : ℝ) / 100)) := by rw [Real.rpow_one]; ring
              _ = 9 * (M : ℝ) * (k : ℝ) ^ (-(98 : ℝ) / 100) := by rw [← Real.rpow_add hkpos]; norm_num
          have hke : (k : ℝ) ^ (-(99 : ℝ) / 100) ≤ (k : ℝ) ^ (-(98 : ℝ) / 100) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          have hM1r : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
          exact mul_le_mul_of_nonneg_left (hd.trans (by nlinarith [Real.rpow_nonneg hkpos.le (-(98 : ℝ) / 100)])) (abs_nonneg _)
      _ = (∑ l ∈ Finset.range (L + 1), |c l|) * (11 * ((M : ℝ) + 1) * (k : ℝ) ^ (-(98 : ℝ) / 100)) := by rw [← Finset.sum_mul]
      _ ≤ (20000 * (k : ℝ) ^ 2) * (11 * ((M : ℝ) + 1) * (k : ℝ) ^ (-(98 : ℝ) / 100)) :=
          mul_le_mul_of_nonneg_right hSc_ub (by positivity)
      _ = 220000 * ((M : ℝ) + 1) * ((k : ℝ) ^ (2 : ℝ) * (k : ℝ) ^ (-(98 : ℝ) / 100)) := by rw [Real.rpow_two]; ring
      _ = 220000 * ((M : ℝ) + 1) * (k : ℝ) ^ ((102 : ℝ) / 100) := by rw [← Real.rpow_add hkpos]; norm_num
  have hη1_dom : 220000 * ((M : ℝ) + 1) * (k : ℝ) ^ ((102 : ℝ) / 100) + (k : ℝ) ^ (-(30 : ℝ)) ≤ η1 := by
    have hM1_le2 : (M : ℝ) + 1 ≤ (η1_c / 10 ^ 6) * (k : ℝ) ^ ((1 : ℝ) / 5) := by
      have h1' : ((M : ℝ) + 1) ≤ ((M : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) M]
      have h2' := hM2_bd.trans (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (min_le_left η1_c η2_c) (by positivity : 0 ≤ 10 ^ 12 * (C_in + 1))) (by positivity))
      have h3' : η1_c / (10 ^ 12 * (C_in + 1)) ≤ η1_c / 10 ^ 6 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [hCin_p, hη1_c_pos]
      exact h1'.trans (h2'.trans (mul_le_mul_of_nonneg_right h3' (by positivity)))
    have hpart1 : 220000 * ((M : ℝ) + 1) * (k : ℝ) ^ ((102 : ℝ) / 100) ≤ η1 / 2 := by
      calc _ ≤ 220000 * ((η1_c / 10 ^ 6) * (k : ℝ) ^ ((1 : ℝ) / 5)) * (k : ℝ) ^ ((102 : ℝ) / 100) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM1_le2 (by norm_num)) (by positivity)
        _ = (220000 / 10 ^ 6) * η1_c * (k : ℝ) ^ ((122 : ℝ) / 100) := by
            rw [show 220000 * (η1_c / 10 ^ 6 * (k : ℝ) ^ ((1 : ℝ) / 5)) * (k : ℝ) ^ ((102 : ℝ) / 100) =
              (220000 / 10 ^ 6) * η1_c * ((k : ℝ) ^ ((1 : ℝ) / 5) * (k : ℝ) ^ ((102 : ℝ) / 100)) by ring,
              ← Real.rpow_add hkpos]; norm_num
        _ ≤ (η1_c / 2) * (k : ℝ) ^ (2 : ℝ) :=
            mul_le_mul (by linarith [hη1_c_pos]) (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)) (by positivity) (by positivity)
        _ = η1 / 2 := by rw [Real.rpow_two, hη1_eq]; ring
    have hpart2 : (k : ℝ) ^ (-(30 : ℝ)) ≤ η1 / 2 := by
      have hk30 : (k : ℝ) ^ (-(30 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
      have h1' : 1000 ≤ η1_c * (k : ℝ) := (div_le_iff₀' hη1_c_pos).1 hk_η1
      have : 1 ≤ η1 / 2 := by rw [hη1_eq]; nlinarith [hk1000r]
      linarith
    linarith
  linarith [(abs_le.1 hJP_err).2, hfc, hη1_dom]

private lemma dcp_C_b'_nn_mid {C_in C_tail η2 η2_c : ℝ} {k k' M : ℕ}
    (hCin_p : 0 < C_in) (hη2_c_pos : 0 < η2_c)
    (hη2_eq : η2 = η2_c * (k : ℝ) ^ 2) (hk1000 : 1000 ≤ k)
    (hk'_pos : 0 < (k' : ℝ)) (hk'_le2k : (k' : ℝ) ≤ 2 * (k : ℝ))
    (hM2_bd : ((M : ℝ) + 1) ^ 2 ≤ (η2_c / (10 ^ 12 * (C_in + 1))) * (k : ℝ) ^ ((1 : ℝ) / 5))
    (hθ0_le_q : (k : ℝ) ^ (-(85 : ℝ) / 100) ≤ 2 * (k' : ℝ) ^ (-(85 : ℝ) / 100))
    (hT23 : 20001 * (k : ℝ) ^ 2 * (C_in * ((M : ℝ) + 1) ^ 2 * (k : ℝ) ^ ((131 : ℝ) / 100) +
      2 * C_tail * (k : ℝ) ^ (-(50 : ℝ))) ≤ (η2_c / 10 ^ 6) * (k : ℝ) ^ ((355 : ℝ) / 100))
    {θ q_val A1 A2 T fk f1 : ℝ} (hθ_nn : 0 ≤ θ) (hfk_nn : 0 ≤ fk) (hf1_0' : f1 = 0)
    (h2 : 4096 / (k' : ℝ) < θ) (h3 : θ ≤ (k : ℝ) ^ (-(85 : ℝ) / 100))
    (hq_mid : 4096 / (k' : ℝ) ≤ θ → θ ≤ 2 * (k' : ℝ) ^ (-(85 : ℝ) / 100) →
      1 / (4096 * (k' : ℝ) * θ ^ 3) ≤ q_val)
    (herr : |A1 - fk| + |A2 - f1| + |T| ≤
      20001 * (k : ℝ) ^ 2 * (C_in * (k : ℝ) ^ 3 * θ ^ 2 +
        C_in * ((M : ℝ) + 1) ^ 2 * (k : ℝ) ^ ((131 : ℝ) / 100) +
        2 * C_tail * (k : ℝ) ^ (-(50 : ℝ)))) :
    0 ≤ A1 - A2 - T + η2 * q_val + η2 := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk1000r : (1000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1000
  have hη2_pos : 0 < η2 := by rw [hη2_eq]; positivity
  have hθpos : 0 < θ := lt_of_lt_of_le (by positivity : (0 : ℝ) < 4096 / (k' : ℝ)) h2.le
  have hq_lb : η2_c * (k : ℝ) / (8192 * θ ^ 3) ≤ η2 * q_val := by
    have h1' := hq_mid h2.le (h3.trans hθ0_le_q)
    have h2' : 1 / (8192 * (k : ℝ) * θ ^ 3) ≤ 1 / (4096 * (k' : ℝ) * θ ^ 3) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) (by have hm := mul_le_mul_of_nonneg_right hk'_le2k (show 0 ≤ 4096 * θ ^ 3 by positivity); linarith only [hm])
    have h3' : η2 * (1 / (8192 * (k : ℝ) * θ ^ 3)) = η2_c * (k : ℝ) / (8192 * θ ^ 3) := by
      rw [hη2_eq]; field_simp
    linarith only [mul_le_mul_of_nonneg_left (h2'.trans h1') hη2_pos.le, h3']
  have hT1 : 20001 * (k : ℝ) ^ 2 * (C_in * (k : ℝ) ^ 3 * θ ^ 2) ≤ η2_c * (k : ℝ) / (16384 * θ ^ 3) := by
    rw [le_div_iff₀ (by positivity)]
    have hθ5 : θ ^ 5 ≤ (k : ℝ) ^ (-(17 : ℝ) / 4) := by
      calc θ ^ 5 ≤ ((k : ℝ) ^ (-(85 : ℝ) / 100)) ^ 5 := pow_le_pow_left₀ hθ_nn h3 5
        _ = (k : ℝ) ^ (-(17 : ℝ) / 4) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hkpos.le]; norm_num
    have hM2' := hM2_bd
    have hc1' : (1 : ℝ) ≤ (η2_c / (10 ^ 12 * (C_in + 1))) * (k : ℝ) ^ ((1 : ℝ) / 5) :=
      (one_le_pow₀ (by linarith only [Nat.cast_nonneg (α := ℝ) M])).trans hM2'
    have hc1 : 10 ^ 12 * (C_in + 1) ≤ η2_c * (k : ℝ) ^ ((1 : ℝ) / 5) := by
      have hm := mul_le_mul_of_nonneg_right hc1' (show 0 ≤ 10 ^ 12 * (C_in + 1) by positivity)
      have hrw : η2_c / (10 ^ 12 * (C_in + 1)) * (k : ℝ) ^ ((1 : ℝ) / 5) * (10 ^ 12 * (C_in + 1)) = η2_c * (k : ℝ) ^ ((1 : ℝ) / 5) := by field_simp
      linarith only [hm, hrw]
    calc 20001 * (k : ℝ) ^ 2 * (C_in * (k : ℝ) ^ 3 * θ ^ 2) * (16384 * θ ^ 3)
        = (20001 * 16384 * C_in) * ((k : ℝ) ^ (5 : ℝ) * θ ^ 5) := by rw [show (k : ℝ) ^ (5 : ℝ) = (k : ℝ) ^ 5 by norm_cast]; ring
      _ ≤ (10 ^ 12 * (C_in + 1)) * ((k : ℝ) ^ (5 : ℝ) * (k : ℝ) ^ (-(17 : ℝ) / 4)) :=
          mul_le_mul (by linarith only [hCin_p]) (mul_le_mul_of_nonneg_left hθ5 (by positivity)) (by positivity) (by positivity)
      _ ≤ (η2_c * (k : ℝ) ^ ((1 : ℝ) / 5)) * (k : ℝ) ^ ((3 : ℝ) / 4) := by
          rw [← Real.rpow_add hkpos, show (5 : ℝ) + -(17 : ℝ) / 4 = (3 : ℝ) / 4 by norm_num]
          exact mul_le_mul_of_nonneg_right hc1 (by positivity)
      _ = η2_c * (k : ℝ) ^ ((19 : ℝ) / 20) := by rw [mul_assoc, ← Real.rpow_add hkpos]; norm_num
      _ ≤ η2_c * (k : ℝ) := mul_le_mul_of_nonneg_left (by have h := Real.rpow_le_rpow_of_exponent_le (by linarith only [hk1000r] : (1 : ℝ) ≤ k) (by norm_num : (19 : ℝ) / 20 ≤ 1); rwa [Real.rpow_one] at h) hη2_c_pos.le
  have hT23' : (η2_c / 10 ^ 6) * (k : ℝ) ^ ((355 : ℝ) / 100) ≤ η2_c * (k : ℝ) / (16384 * θ ^ 3) := by
    rw [le_div_iff₀ (by positivity)]
    have hθ3 : θ ^ 3 ≤ (k : ℝ) ^ (-(255 : ℝ) / 100) := by
      calc θ ^ 3 ≤ ((k : ℝ) ^ (-(85 : ℝ) / 100)) ^ 3 := pow_le_pow_left₀ hθ_nn h3 3
        _ = (k : ℝ) ^ (-(255 : ℝ) / 100) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hkpos.le]; norm_num
    calc (η2_c / 10 ^ 6) * (k : ℝ) ^ ((355 : ℝ) / 100) * (16384 * θ ^ 3)
        = (16384 / 10 ^ 6) * η2_c * ((k : ℝ) ^ ((355 : ℝ) / 100) * θ ^ 3) := by ring
      _ ≤ η2_c * ((k : ℝ) ^ ((355 : ℝ) / 100) * (k : ℝ) ^ (-(255 : ℝ) / 100)) :=
          mul_le_mul (by linarith only [hη2_c_pos]) (mul_le_mul_of_nonneg_left hθ3 (by positivity)) (by positivity) (by positivity)
      _ = η2_c * (k : ℝ) := by rw [← Real.rpow_add hkpos, show (355 : ℝ) / 100 + -(255 : ℝ) / 100 = 1 by norm_num, Real.rpow_one]
  have h1a := neg_abs_le (A1 - fk)
  have h2a := le_abs_self (A2 - f1)
  have h3a := le_abs_self T
  linarith only [h1a, h2a, h3a, herr, hq_lb, hT1, hT23, hT23', hfk_nn, hf1_0', hη2_pos, show η2_c * (k : ℝ) / (16384 * θ ^ 3) + η2_c * (k : ℝ) / (16384 * θ ^ 3) = η2_c * (k : ℝ) / (8192 * θ ^ 3) by ring]

private lemma dcp_C_b'_nn_outer {C_out C_tail η1 η2 η2_c : ℝ} {k M L : ℕ}
    (hCout_p : 0 < C_out) (hCtail_p : 0 < C_tail) (hη2_c_pos : 0 < η2_c)
    (hη2_eq : η2 = η2_c * (k : ℝ) ^ 2) (hk1000 : 1000 ≤ k)
    (hM50_bd : ((M : ℝ) + 1) ^ 50 ≤ (η2_c / (10 ^ 12 * (C_out + C_tail + 1))) * (k : ℝ) ^ ((1 : ℝ) / 4))
    {c : ℕ → ℝ} (hSc_add_η1 : (∑ l ∈ Finset.range (L + 1), |c l|) + η1 ≤ 20001 * (k : ℝ) ^ 2)
    {q_val A1 A2 T : ℝ} (hq_ge0' : 0 ≤ η2 * q_val)
    (hout1 : |A1| ≤ (∑ l ∈ Finset.range (L + 1), |c l|) *
      (C_out * (M : ℝ) ^ 50 * (k : ℝ) ^ (-(5 : ℝ) / 2) + C_tail * (k : ℝ) ^ (-(10 : ℝ))))
    (hout2' : |A2| ≤ η1 * (C_out * (M : ℝ) ^ 50 * (k : ℝ) ^ (-(5 : ℝ) / 2) + C_tail * (k : ℝ) ^ (-(10 : ℝ))))
    (htbd : |T| ≤ 20001 * (k : ℝ) ^ 2 * C_tail * (k : ℝ) ^ (-(50 : ℝ))) :
    0 ≤ A1 - A2 - T + η2 * q_val + η2 := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk1000r : (1000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1000
  have hk_e : (k : ℝ) ^ (-(10 : ℝ)) ≤ (k : ℝ) ^ (-(5 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith only [hk1000r]) (by norm_num)
  have hk50 : (k : ℝ) ^ (-(50 : ℝ)) ≤ (k : ℝ) ^ (-(10 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith only [hk1000r]) (by norm_num)
  have hM1ge1 : (1 : ℝ) ≤ ((M : ℝ) + 1) ^ 50 := one_le_pow₀ (by linarith only [Nat.cast_nonneg (α := ℝ) M])
  have herr_out : 20001 * (k : ℝ) ^ 2 *
      (C_out * ((M : ℝ) + 1) ^ 50 * (k : ℝ) ^ (-(5 : ℝ) / 2) + 2 * C_tail * (k : ℝ) ^ (-(10 : ℝ))) ≤ η2 := by
    have hbr : C_out * ((M : ℝ) + 1) ^ 50 * (k : ℝ) ^ (-(5 : ℝ) / 2) + 2 * C_tail * (k : ℝ) ^ (-(10 : ℝ)) ≤
        2 * (C_out + C_tail + 1) * ((M : ℝ) + 1) ^ 50 * (k : ℝ) ^ (-(5 : ℝ) / 2) := by
      have h1' : 2 * C_tail * (k : ℝ) ^ (-(10 : ℝ)) ≤ 2 * C_tail * ((M : ℝ) + 1) ^ 50 * (k : ℝ) ^ (-(5 : ℝ) / 2) := by
        have ha := mul_le_mul_of_nonneg_left hk_e (show 0 ≤ 2 * C_tail by positivity)
        have hb := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (show 0 ≤ 2 * C_tail by positivity) hM1ge1)
          (Real.rpow_nonneg hkpos.le (-(5 : ℝ) / 2))
        linarith only [ha, hb]
      have hc := mul_le_mul_of_nonneg_right (show C_out + 2 * C_tail ≤ 2 * (C_out + C_tail + 1) by linarith only [hCout_p, hCtail_p])
        (mul_nonneg (by positivity : 0 ≤ ((M : ℝ) + 1) ^ 50) (Real.rpow_nonneg hkpos.le (-(5 : ℝ) / 2)))
      linarith only [h1', hc]
    calc _ ≤ 20001 * (k : ℝ) ^ 2 * (2 * (C_out + C_tail + 1) * ((M : ℝ) + 1) ^ 50 * (k : ℝ) ^ (-(5 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left hbr (by positivity)
      _ = 40002 * (C_out + C_tail + 1) * ((M : ℝ) + 1) ^ 50 * ((k : ℝ) ^ (2 : ℝ) * (k : ℝ) ^ (-(5 : ℝ) / 2)) := by
          rw [Real.rpow_two]; ring
      _ ≤ 40002 * (C_out + C_tail + 1) * (η2_c / (10 ^ 12 * (C_out + C_tail + 1)) * (k : ℝ) ^ ((1 : ℝ) / 4)) *
            (k : ℝ) ^ (-(1 : ℝ) / 2) := by
          rw [← Real.rpow_add hkpos, show (2 : ℝ) + -(5 : ℝ) / 2 = -(1 : ℝ) / 2 by norm_num]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM50_bd (by positivity)) (by positivity)
      _ = (40002 / 10 ^ 12) * η2_c * (k : ℝ) ^ (-(1 : ℝ) / 4) := by
          rw [show 40002 * (C_out + C_tail + 1) * (η2_c / (10 ^ 12 * (C_out + C_tail + 1)) * (k : ℝ) ^ ((1 : ℝ) / 4)) *
            (k : ℝ) ^ (-(1 : ℝ) / 2) = (40002 / 10 ^ 12) * η2_c * ((k : ℝ) ^ ((1 : ℝ) / 4) * (k : ℝ) ^ (-(1 : ℝ) / 2)) by field_simp,
            ← Real.rpow_add hkpos]; norm_num
      _ ≤ η2 := by
          have hle1 : (k : ℝ) ^ (-(1 : ℝ) / 4) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hk1000r]) (by norm_num)
          rw [hη2_eq]
          have ha := mul_le_mul_of_nonneg_left hle1 (show 0 ≤ (40002 / 10 ^ 12) * η2_c by positivity)
          have hb := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ (k : ℝ) ^ 2 by nlinarith only [hk1000r]) hη2_c_pos.le
          linarith only [ha, hb, hη2_c_pos]
  have hcomb_o : (∑ l ∈ Finset.range (L + 1), |c l|) * (C_out * (M : ℝ) ^ 50 * (k : ℝ) ^ (-(5 : ℝ) / 2) + C_tail * (k : ℝ) ^ (-(10 : ℝ))) +
      η1 * (C_out * (M : ℝ) ^ 50 * (k : ℝ) ^ (-(5 : ℝ) / 2) + C_tail * (k : ℝ) ^ (-(10 : ℝ))) +
      20001 * (k : ℝ) ^ 2 * C_tail * (k : ℝ) ^ (-(50 : ℝ)) ≤
      20001 * (k : ℝ) ^ 2 * (C_out * ((M : ℝ) + 1) ^ 50 * (k : ℝ) ^ (-(5 : ℝ) / 2) + 2 * C_tail * (k : ℝ) ^ (-(10 : ℝ))) := by
    have hM50 : (M : ℝ) ^ 50 ≤ ((M : ℝ) + 1) ^ 50 := pow_le_pow_left₀ (Nat.cast_nonneg M) (show (M : ℝ) ≤ (M : ℝ) + 1 by linarith only) 50
    have hbr : C_out * (M : ℝ) ^ 50 * (k : ℝ) ^ (-(5 : ℝ) / 2) + C_tail * (k : ℝ) ^ (-(10 : ℝ)) ≤
        C_out * ((M : ℝ) + 1) ^ 50 * (k : ℝ) ^ (-(5 : ℝ) / 2) + C_tail * (k : ℝ) ^ (-(10 : ℝ)) := by
      have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM50 hCout_p.le) (Real.rpow_nonneg hkpos.le (-(5 : ℝ) / 2))
      linarith only [hm]
    have h1' := mul_le_mul hSc_add_η1 hbr (by positivity) (by positivity)
    have h2' := mul_le_mul_of_nonneg_left hk50 (show 0 ≤ 20001 * (k : ℝ) ^ 2 * C_tail by positivity)
    linarith only [h1', h2']
  linarith only [(abs_le.1 hout1).1, (abs_le.1 hout2').2, (abs_le.1 htbd).2, hcomb_o, herr_out, hq_ge0']

lemma dcp_C_b'_nn_regimes {ε C_in C_out C_tail η1 η2 η2_c : ℝ} {k k' M L : ℕ}
    (hε : 0 < ε) (hε_le : ε ≤ 1 / 40000)
    (hCin_p : 0 < C_in) (hCout_p : 0 < C_out) (hCtail_p : 0 < C_tail)
    (_hη1_pos : 0 < η1) (hη2_c_pos : 0 < η2_c)
    (hη2c_eq : η2_c = ε / 20000) (hη2_eq : η2 = η2_c * (k : ℝ) ^ 2)
    (hk1000 : 1000 ≤ k) (hk_le_k' : k ≤ k')
    (hk_big : 10 ^ 12 / ε ^ 4 ≤ (k : ℝ))
    (hk'_le2k : (k' : ℝ) ≤ 2 * (k : ℝ))
    (hM2_bd : ((M : ℝ) + 1) ^ 2 ≤ (η2_c / (10 ^ 12 * (C_in + 1))) * (k : ℝ) ^ ((1 : ℝ) / 5))
    (hM50_bd : ((M : ℝ) + 1) ^ 50 ≤ (η2_c / (10 ^ 12 * (C_out + C_tail + 1))) * (k : ℝ) ^ ((1 : ℝ) / 4))
    {c : ℕ → ℝ} (hSc_add_η1 : (∑ l ∈ Finset.range (L + 1), |c l|) + η1 ≤ 20001 * (k : ℝ) ^ 2)
    (hθ0_le_q : (k : ℝ) ^ (-(85 : ℝ) / 100) ≤ 2 * (k' : ℝ) ^ (-(85 : ℝ) / 100))
    (hT23 : 20001 * (k : ℝ) ^ 2 * (C_in * ((M : ℝ) + 1) ^ 2 * (k : ℝ) ^ ((131 : ℝ) / 100) +
      2 * C_tail * (k : ℝ) ^ (-(50 : ℝ))) ≤ (η2_c / 10 ^ 6) * (k : ℝ) ^ ((355 : ℝ) / 100))
    {θ q_val A1 A2 T fk f1 : ℝ}
    (hθ_nn : 0 ≤ θ) (_hθ_pi : θ ≤ Real.pi)
    (hq_ge0 : 0 ≤ q_val)
    (hq_lo : θ ≤ 4096 / (k' : ℝ) → (1 / 10 ^ 9) * (k' : ℝ) ^ 2 ≤ q_val)
    (hq_mid : 4096 / (k' : ℝ) ≤ θ → θ ≤ 2 * (k' : ℝ) ^ (-(85 : ℝ) / 100) →
      1 / (4096 * (k' : ℝ) * θ ^ 3) ≤ q_val)
    (hf_diff_lb : θ ≤ ε / (k : ℝ) → (1 - 3 * ε) * 4 * (k : ℝ) ^ 4 ≤ fk - f1)
    (hfk_nn : 0 ≤ fk) (hf1_0 : ε < θ * (k : ℝ) → f1 = 0)
    (hinner_err : θ ≤ (k : ℝ) ^ (-(85 : ℝ) / 100) →
      |A1 - fk| + |A2 - f1| + |T| ≤
        20001 * (k : ℝ) ^ 2 * (C_in * (k : ℝ) ^ 3 * θ ^ 2 +
          C_in * ((M : ℝ) + 1) ^ 2 * (k : ℝ) ^ ((131 : ℝ) / 100) +
          2 * C_tail * (k : ℝ) ^ (-(50 : ℝ))))
    (hout1 : (k : ℝ) ^ (-(85 : ℝ) / 100) ≤ θ →
      |A1| ≤ (∑ l ∈ Finset.range (L + 1), |c l|) *
        (C_out * (M : ℝ) ^ 50 * (k : ℝ) ^ (-(5 : ℝ) / 2) + C_tail * (k : ℝ) ^ (-(10 : ℝ))))
    (hout2 : (k : ℝ) ^ (-(85 : ℝ) / 100) ≤ θ →
      |A2| ≤ η1 * (C_out * (M : ℝ) ^ 50 * (k : ℝ) ^ (-(5 : ℝ) / 2) + C_tail * (k : ℝ) ^ (-(10 : ℝ))))
    (htbd : |T| ≤ 20001 * (k : ℝ) ^ 2 * C_tail * (k : ℝ) ^ (-(50 : ℝ))) :
    0 ≤ A1 - A2 - T + η2 * q_val + η2 := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk1000r : (1000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1000
  have hk'_pos : (0 : ℝ) < (k' : ℝ) := lt_of_lt_of_le hkpos (by exact_mod_cast hk_le_k')
  have hη2_pos : 0 < η2 := by rw [hη2_eq]; positivity
  let θ₀ : ℝ := (k : ℝ) ^ (-(85 : ℝ) / 100)
  have hq_ge0' : 0 ≤ η2 * q_val := mul_nonneg hη2_pos.le hq_ge0
  have hbig30 : (10 ^ 30 : ℝ) ≤ (k : ℝ) := by
    have hinv : (40000 : ℝ) ^ 4 ≤ 1 / ε ^ 4 := by
      rw [le_div_iff₀ (by positivity)]
      have h4 := pow_le_one₀ (by positivity) (show 40000 * ε ≤ 1 by linarith only [hε_le]) (n := 4)
      linarith only [h4, show (40000 : ℝ) ^ 4 * ε ^ 4 = (40000 * ε) ^ 4 by ring]
    calc (10 ^ 30 : ℝ) ≤ 10 ^ 12 * (40000 : ℝ) ^ 4 := by norm_num
      _ ≤ 10 ^ 12 * (1 / ε ^ 4) := mul_le_mul_of_nonneg_left hinv (by norm_num)
      _ = 10 ^ 12 / ε ^ 4 := by ring
      _ ≤ (k : ℝ) := hk_big
  by_cases h1 : θ ≤ ε / (k : ℝ)
  · -- Regime 1: [0, ε/k]
    have hθ_in : θ ≤ θ₀ := h1.trans <| by
      have : (ε / (k : ℝ)) ≤ 1 / (k : ℝ) := div_le_div_of_nonneg_right (by linarith only [hε_le]) hkpos.le
      exact this.trans <| by
        dsimp [θ₀]; rw [one_div, show (-(85 : ℝ) : ℝ) / 100 = -((85 : ℝ) / 100) by ring, Real.rpow_neg hkpos.le,
          inv_le_inv₀ hkpos (by positivity)]
        simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ k) (by norm_num : (85 : ℝ) / 100 ≤ 1)
    have hf_lb := hf_diff_lb h1
    have herr := hinner_err hθ_in
    have hT1 : 20001 * (k : ℝ) ^ 2 * (C_in * (k : ℝ) ^ 3 * θ ^ 2) ≤ (η2_c / 10 ^ 6) * (k : ℝ) ^ 4 := by
      have hθ2 : θ ^ 2 ≤ ε ^ 2 / (k : ℝ) ^ 2 := by rw [← div_pow]; exact pow_le_pow_left₀ hθ_nn h1 2
      have hk1' : 20001 * C_in ≤ (η2_c / 10 ^ 6) * (k : ℝ) := by
        have hM2' := hM2_bd
        have h1' : (1 : ℝ) ≤ (η2_c / (10 ^ 12 * (C_in + 1))) * (k : ℝ) ^ ((1 : ℝ) / 5) :=
          (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) M])).trans hM2'
        have h2' : 10 ^ 12 * (C_in + 1) ≤ η2_c * (k : ℝ) ^ ((1 : ℝ) / 5) := by
          have hm := mul_le_mul_of_nonneg_right h1' (show 0 ≤ 10 ^ 12 * (C_in + 1) by positivity)
          have hrw : η2_c / (10 ^ 12 * (C_in + 1)) * (k : ℝ) ^ ((1 : ℝ) / 5) * (10 ^ 12 * (C_in + 1)) = η2_c * (k : ℝ) ^ ((1 : ℝ) / 5) := by field_simp
          linarith only [hm, hrw]
        have hke : (k : ℝ) ^ ((1 : ℝ) / 5) ≤ (k : ℝ) := by
          have := Real.rpow_le_rpow_of_exponent_le (by linarith only [hk1000r] : (1 : ℝ) ≤ k) (by norm_num : (1 : ℝ) / 5 ≤ 1)
          rwa [Real.rpow_one] at this
        have h3' : 10 ^ 12 * (C_in + 1) ≤ η2_c * (k : ℝ) := h2'.trans (mul_le_mul_of_nonneg_left hke hη2_c_pos.le)
        linarith only [h3', hCin_p]
      have hε2 : ε ^ 2 ≤ 1 := by nlinarith only [hε, hε_le]
      calc _ ≤ 20001 * (k : ℝ) ^ 2 * (C_in * (k : ℝ) ^ 3 * (ε ^ 2 / (k : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hθ2 (by positivity)) (by positivity)
        _ = (20001 * C_in) * (ε ^ 2 * (k : ℝ) ^ 3) := by field_simp
        _ ≤ ((η2_c / 10 ^ 6) * (k : ℝ)) * (k : ℝ) ^ 3 :=
            mul_le_mul hk1' (by have hm := mul_le_mul_of_nonneg_right hε2 (show 0 ≤ (k : ℝ) ^ 3 by positivity); linarith only [hm]) (by positivity) (by positivity)
        _ = (η2_c / 10 ^ 6) * (k : ℝ) ^ 4 := by ring
    have h355 : (k : ℝ) ^ ((355 : ℝ) / 100) ≤ (k : ℝ) ^ 4 := by
      rw [show (k : ℝ) ^ 4 = (k : ℝ) ^ (4 : ℝ) by norm_cast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hk1000r]) (by norm_num)
    have htot_e : 20001 * (k : ℝ) ^ 2 * (C_in * (k : ℝ) ^ 3 * θ ^ 2 + C_in * ((M : ℝ) + 1) ^ 2 * (k : ℝ) ^ ((131 : ℝ) / 100) +
        2 * C_tail * (k : ℝ) ^ (-(50 : ℝ))) ≤ (k : ℝ) ^ 4 := by
      have hη_le1 : η2_c ≤ 1 := by rw [hη2c_eq]; linarith only [hε_le]
      have hT23' : (η2_c / 10 ^ 6) * (k : ℝ) ^ ((355 : ℝ) / 100) ≤ (1 / 2) * (k : ℝ) ^ 4 :=
        mul_le_mul (by linarith only [hη_le1]) h355 (by positivity) (by norm_num)
      have hT1' : (η2_c / 10 ^ 6) * (k : ℝ) ^ 4 ≤ (1 / 2) * (k : ℝ) ^ 4 :=
        mul_le_mul_of_nonneg_right (by linarith only [hη_le1]) (by positivity)
      linarith only [hT1, hT23, hT23', hT1']
    have hk4p : 0 ≤ (1 - 3 * ε) * 4 * (k : ℝ) ^ 4 - (k : ℝ) ^ 4 :=
      by have := mul_le_mul_of_nonneg_right (show 1 ≤ (1 - 3 * ε) * 4 by linarith only [hε_le]) (show 0 ≤ (k : ℝ) ^ 4 by positivity); linarith only [this]
    have h1a := neg_abs_le (A1 - fk)
    have h2a := le_abs_self (A2 - f1)
    have h3a := le_abs_self T
    linarith only [h1a, h2a, h3a, hf_lb, herr, htot_e, hq_ge0', hη2_pos, hk4p]
  · push Not at h1
    have hf1_0' : f1 = 0 := hf1_0 ((div_lt_iff₀ hkpos).1 h1)
    by_cases h2 : θ ≤ 4096 / (k' : ℝ)
    · -- Regime 2: [ε/k, 4096/k']
      have hθ_in : θ ≤ θ₀ := h2.trans <| by
        have hk_e : (4096 : ℝ) ≤ (k : ℝ) ^ ((15 : ℝ) / 100) := by
          have h4k := Real.rpow_le_rpow (by positivity) hbig30 (by norm_num : (0 : ℝ) ≤ 15 / 100)
          have hval : (4096 : ℝ) ≤ (10 ^ 30 : ℝ) ^ ((15 : ℝ) / 100) := by
            rw [show (10 ^ 30 : ℝ) = (10 : ℝ) ^ (30 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
            have : (10 : ℝ) ^ (4 : ℝ) ≤ (10 : ℝ) ^ ((30 : ℝ) * (15 / 100)) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            norm_num at this ⊢; linarith only [this]
          exact hval.trans h4k
        have h1' : (k : ℝ) ≤ (k' : ℝ) := by exact_mod_cast hk_le_k'
        calc 4096 / (k' : ℝ) ≤ 4096 / (k : ℝ) := div_le_div_of_nonneg_left (by norm_num) hkpos h1'
          _ ≤ (k : ℝ) ^ ((15 : ℝ) / 100) / (k : ℝ) ^ (1 : ℝ) := by
              rw [Real.rpow_one]; exact div_le_div_of_nonneg_right hk_e hkpos.le
          _ = θ₀ := by rw [← Real.rpow_sub hkpos]; dsimp [θ₀]; norm_num
      have herr := hinner_err hθ_in
      have hq_lb : (η2_c / 10 ^ 9) * (k : ℝ) ^ 4 ≤ η2 * q_val := by
        have h1' := hq_lo h2
        have h2' : (k : ℝ) ^ 2 ≤ (k' : ℝ) ^ 2 := by exact_mod_cast Nat.pow_le_pow_left hk_le_k' 2
        calc _ = η2 * ((1 / 10 ^ 9) * (k : ℝ) ^ 2) := by rw [hη2_eq]; ring
          _ ≤ η2 * ((1 / 10 ^ 9) * (k' : ℝ) ^ 2) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2' (by norm_num)) hη2_pos.le
          _ ≤ _ := mul_le_mul_of_nonneg_left h1' hη2_pos.le
      have hT1 : 20001 * (k : ℝ) ^ 2 * (C_in * (k : ℝ) ^ 3 * θ ^ 2) ≤ (η2_c / (2 * 10 ^ 9)) * (k : ℝ) ^ 4 := by
        have hθ2 : θ ^ 2 ≤ 4096 ^ 2 / (k : ℝ) ^ 2 := by
          have h1' : (k : ℝ) ≤ (k' : ℝ) := by exact_mod_cast hk_le_k'
          calc θ ^ 2 ≤ (4096 / (k : ℝ)) ^ 2 := pow_le_pow_left₀ hθ_nn (h2.trans (div_le_div_of_nonneg_left (by norm_num) hkpos h1')) 2
            _ = 4096 ^ 2 / (k : ℝ) ^ 2 := by ring
        have hbig : 20001 * 4096 ^ 2 * C_in ≤ (η2_c / (2 * 10 ^ 9)) * (k : ℝ) := by
          have hM2' := hM2_bd
          have h1'' : (1 : ℝ) ≤ (η2_c / (10 ^ 12 * (C_in + 1))) * (k : ℝ) ^ ((1 : ℝ) / 5) :=
            (one_le_pow₀ (by linarith only [Nat.cast_nonneg (α := ℝ) M])).trans hM2'
          have h1' : 10 ^ 12 * (C_in + 1) ≤ η2_c * (k : ℝ) ^ ((1 : ℝ) / 5) := by
            have hm := mul_le_mul_of_nonneg_right h1'' (show 0 ≤ 10 ^ 12 * (C_in + 1) by positivity)
            have hrw : η2_c / (10 ^ 12 * (C_in + 1)) * (k : ℝ) ^ ((1 : ℝ) / 5) * (10 ^ 12 * (C_in + 1)) = η2_c * (k : ℝ) ^ ((1 : ℝ) / 5) := by field_simp
            linarith only [hm, hrw]
          have h4k : (20001 * 4096 ^ 2 * 2 * 10 ^ 9 : ℝ) ≤ (k : ℝ) ^ ((4 : ℝ) / 5) := by
            have hr := Real.rpow_le_rpow (by positivity) hbig30 (by norm_num : (0 : ℝ) ≤ 4 / 5)
            have hval : (10 ^ 24 : ℝ) ≤ (10 ^ 30 : ℝ) ^ ((4 : ℝ) / 5) := by
              rw [show (10 ^ 30 : ℝ) = (10 : ℝ) ^ (30 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
                show (10 ^ 24 : ℝ) = (10 : ℝ) ^ (24 : ℝ) by norm_num]
              exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            have hc : (20001 * 4096 ^ 2 * 2 * 10 ^ 9 : ℝ) ≤ 10 ^ 24 := by norm_num
            exact hc.trans (hval.trans hr)
          calc 20001 * 4096 ^ 2 * C_in
              ≤ (20001 * 4096 ^ 2 * 2 * 10 ^ 9) * (10 ^ 12 * (C_in + 1)) / (2 * 10 ^ 9 * 10 ^ 12) := by
                have heq : (20001 * 4096 ^ 2 * 2 * 10 ^ 9) * (10 ^ 12 * (C_in + 1)) / (2 * 10 ^ 9 * 10 ^ 12) =
                    20001 * 4096 ^ 2 * (C_in + 1) := by field_simp
                rw [heq]; linarith only [hCin_p]
            _ ≤ (k : ℝ) ^ ((4 : ℝ) / 5) * (η2_c * (k : ℝ) ^ ((1 : ℝ) / 5)) / (2 * 10 ^ 9) := by
                have h1'' : (20001 * 4096 ^ 2 * 2 * 10 ^ 9) * (10 ^ 12 * (C_in + 1)) ≤
                    (k : ℝ) ^ ((4 : ℝ) / 5) * (η2_c * (k : ℝ) ^ ((1 : ℝ) / 5)) :=
                  mul_le_mul h4k h1' (by positivity) (by positivity)
                calc _ ≤ (20001 * 4096 ^ 2 * 2 * 10 ^ 9) * (10 ^ 12 * (C_in + 1)) / (2 * 10 ^ 9) :=
                        div_le_div_of_nonneg_left (by positivity) (by positivity) (by norm_num)
                  _ ≤ _ := div_le_div_of_nonneg_right h1'' (by positivity)
            _ = (η2_c / (2 * 10 ^ 9)) * (k : ℝ) := by
                have hkk : (k : ℝ) ^ ((4 : ℝ) / 5) * (k : ℝ) ^ ((1 : ℝ) / 5) = (k : ℝ) := by
                  rw [← Real.rpow_add hkpos]; norm_num
                rw [show (k : ℝ) ^ ((4 : ℝ) / 5) * (η2_c * (k : ℝ) ^ ((1 : ℝ) / 5)) / (2 * 10 ^ 9) =
                  (η2_c / (2 * 10 ^ 9)) * ((k : ℝ) ^ ((4 : ℝ) / 5) * (k : ℝ) ^ ((1 : ℝ) / 5)) by ring, hkk]
        calc _ ≤ 20001 * (k : ℝ) ^ 2 * (C_in * (k : ℝ) ^ 3 * (4096 ^ 2 / (k : ℝ) ^ 2)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hθ2 (by positivity)) (by positivity)
          _ = (20001 * 4096 ^ 2 * C_in) * (k : ℝ) ^ 3 := by field_simp
          _ ≤ ((η2_c / (2 * 10 ^ 9)) * (k : ℝ)) * (k : ℝ) ^ 3 := mul_le_mul_of_nonneg_right hbig (by positivity)
          _ = (η2_c / (2 * 10 ^ 9)) * (k : ℝ) ^ 4 := by ring
      have hT23' : (η2_c / 10 ^ 6) * (k : ℝ) ^ ((355 : ℝ) / 100) ≤ (η2_c / (2 * 10 ^ 9)) * (k : ℝ) ^ 4 := by
        have hgap : (2000 : ℝ) ≤ (k : ℝ) ^ ((45 : ℝ) / 100) := by
          have hr := Real.rpow_le_rpow (by positivity) hbig30 (by norm_num : (0 : ℝ) ≤ 45 / 100)
          have hval : (2000 : ℝ) ≤ (10 ^ 30 : ℝ) ^ ((45 : ℝ) / 100) := by
            rw [show (10 ^ 30 : ℝ) = (10 : ℝ) ^ (30 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
            have : (10 : ℝ) ^ (4 : ℝ) ≤ (10 : ℝ) ^ ((30 : ℝ) * (45 / 100)) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            norm_num at this ⊢; linarith only [this]
          exact hval.trans hr
        have hrew : (k : ℝ) ^ 4 = (k : ℝ) ^ ((45 : ℝ) / 100) * (k : ℝ) ^ ((355 : ℝ) / 100) := by
          rw [← Real.rpow_add hkpos, show (k : ℝ) ^ 4 = (k : ℝ) ^ (4 : ℝ) by norm_cast]; norm_num
        rw [hrew]
        have hm1 := mul_le_mul_of_nonneg_left hgap (show 0 ≤ (η2_c / (2 * 10 ^ 9)) * (k : ℝ) ^ ((355 : ℝ) / 100) by positivity)
        have hcoef : η2_c / 10 ^ 6 ≤ (η2_c / (2 * 10 ^ 9)) * 2000 := by linarith only [hη2_c_pos]
        have hm2 := mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg hkpos.le ((355 : ℝ) / 100))
        linarith only [hm1, hm2]
      have h1a := neg_abs_le (A1 - fk)
      have h2a := le_abs_self (A2 - f1)
      have h3a := le_abs_self T
      linarith only [h1a, h2a, h3a, herr, hq_lb, hT1, hT23, hT23', hfk_nn, hf1_0', hη2_pos]
    · push Not at h2
      by_cases h3 : θ ≤ θ₀
      · exact dcp_C_b'_nn_mid hCin_p hη2_c_pos hη2_eq hk1000 hk'_pos hk'_le2k hM2_bd hθ0_le_q hT23 hθ_nn hfk_nn hf1_0' h2 h3 hq_mid (hinner_err h3)
      · exact dcp_C_b'_nn_outer hCout_p hCtail_p hη2_c_pos hη2_eq hk1000 hM50_bd hSc_add_η1 hq_ge0' (hout1 (le_of_not_ge h3)) (hout2 (le_of_not_ge h3)) htbd

lemma dcp_C_b0_bounds {P : ℕ → ℝ → ℝ} (h0 : ∀ t, P 0 t = 1) (h1 : ∀ t, P 1 t = t)
    (hrec : ∀ (l : ℕ) (t : ℝ), ((l : ℝ) + 2) * P (l + 2) t = (2 * (l : ℝ) + 3) * t * P (l + 1) t - ((l : ℝ) + 1) * P l t)
    {ε Cf1 η1 η2 η2_c r : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 1 / 40000)
    (hη1_pos : 0 < η1) (hη2_pos : 0 < η2) (hη2c_eq : η2_c = ε / 20000) {k N M L : ℕ} (hη2_eq : η2 = η2_c * (k : ℝ) ^ 2)
    (hη1_u : η1 ≤ (ε ^ 2 / 4) * (k : ℝ) ^ 2) (_hk1000 : 1000 ≤ k) (hMk : M ≤ k) (hL_eq : L = M * k)
    (hCf1_p : 0 < Cf1) (hk_cf1 : 100 * Cf1 / ε ≤ (k : ℝ))
    {a1 c q : ℕ → ℝ} (ha1_s : Summable (fun l => |a1 l|)) (ha1_nn : ∀ l, 0 ≤ a1 l)
    (ha1_F1 : ∑' l, a1 l * P l 1 = r) (hr_lb : 4 * (k : ℝ) ^ 2 ≤ r)
    (hc_eq : ∀ l, c l = if l ≤ L then legKernelH N l * a1 l else 0)
    (hc_nn : ∀ l, 0 ≤ c l) (hSc_eq : ∑ l ∈ Finset.range (L + 1), |c l| = ∑ l ∈ Finset.range (L + 1), c l)
    (hSc_lb : 2 * ε ^ 2 * (k : ℝ) ^ 2 ≤ ∑ l ∈ Finset.range (L + 1), c l)
    (hq_sum : Summable (fun l => |q l|)) (hq_0 : q 0 ≤ 2)
    (hq_nn : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, 0 ≤ ∑' m, q m * P m (Real.cos θ))
    {g_b : ℝ → ℝ} (hgb_nn : ∀ x : ℝ, 0 ≤ g_b x) (hgb_lip : ∀ x : ℝ, |g_b x - 1| ≤ Cf1 * |x|) :
    let h0_val := g_b ((1 / 2) / (2 * Real.pi * (k : ℝ))) *
      ∑ l ∈ Finset.range (L + 1), c l * besselJ0 ((l : ℝ) / (k : ℝ) ^ 2 * (1 / 2))
    let b0 := (h0_val - η1 * g_b ((1 / 2) / (2 * Real.pi * (k : ℝ)))) + η2 * q 0 + η2
    0 < b0 ∧ b0 ≤ (1 + ε) * r := by
  intro h0_val b0
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  have hgb_lip0 : |g_b ((1 / 2) / (2 * Real.pi * (k : ℝ))) - 1| ≤ ε / 4 := by
    have hlip := hgb_lip ((1 / 2) / (2 * Real.pi * (k : ℝ)))
    rw [abs_of_pos (show 0 < (1 / 2) / (2 * Real.pi * (k : ℝ)) by positivity)] at hlip
    have h1' : 100 * Cf1 ≤ ε * (k : ℝ) := (div_le_iff₀' hε).1 hk_cf1
    have h2' : Cf1 * ((1 / 2) / (2 * Real.pi * (k : ℝ))) ≤ ε / 4 := by
      rw [show Cf1 * ((1 / 2) / (2 * Real.pi * (k : ℝ))) = Cf1 / (4 * Real.pi * (k : ℝ)) by ring,
        div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith only [h1', Real.pi_gt_three, hkpos, hε, hCf1_p]
    exact hlip.trans h2'
  have hj_lb : ∀ l ∈ Finset.range (L + 1), (1 / 2 : ℝ) ≤ besselJ0 ((l : ℝ) / (k : ℝ) ^ 2 * (1 / 2)) := fun l hl => by
    have hd := besselJ0_abs_sub_le ((l : ℝ) / (k : ℝ) ^ 2 * (1 / 2)) 0
    rw [show besselJ0 0 = 1 by unfold besselJ0; simp, sub_zero,
      abs_of_nonneg (show 0 ≤ (l : ℝ) / (k : ℝ) ^ 2 * (1 / 2) by positivity)] at hd
    have hlr : (l : ℝ) ≤ (M : ℝ) * (k : ℝ) := by
      have h := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl); rw [hL_eq] at h; exact_mod_cast h
    have hbd : (l : ℝ) / (k : ℝ) ^ 2 * (1 / 2) ≤ 1 / 2 := by
      rw [show (l : ℝ) / (k : ℝ) ^ 2 * (1 / 2) = (l : ℝ) / (2 * (k : ℝ) ^ 2) by ring,
        div_le_div_iff₀ (by positivity) (by norm_num)]
      have hMk' : (M : ℝ) ≤ (k : ℝ) := by exact_mod_cast hMk
      have hm := mul_le_mul_of_nonneg_right hMk' hkpos.le
      nlinarith only [hlr, hm]
    linarith only [(abs_le.1 hd).1, hbd]
  have hgb_lb : 1 - ε / 4 ≤ g_b ((1 / 2) / (2 * Real.pi * (k : ℝ))) := by linarith only [(abs_le.1 hgb_lip0).1]
  have hgb_ub : g_b ((1 / 2) / (2 * Real.pi * (k : ℝ))) ≤ 1 + ε / 4 := by linarith only [(abs_le.1 hgb_lip0).2]
  have hpos : 0 < b0 := by
    have hsum_j : ε ^ 2 * (k : ℝ) ^ 2 ≤ ∑ l ∈ Finset.range (L + 1), c l * besselJ0 ((l : ℝ) / (k : ℝ) ^ 2 * (1 / 2)) := by
      calc _ = (1 / 2) * (2 * ε ^ 2 * (k : ℝ) ^ 2) := by ring
        _ ≤ (1 / 2) * ∑ l ∈ Finset.range (L + 1), c l := mul_le_mul_of_nonneg_left hSc_lb (by norm_num)
        _ = ∑ l ∈ Finset.range (L + 1), c l * (1 / 2) := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ _ := Finset.sum_le_sum fun l hl => mul_le_mul_of_nonneg_left (hj_lb l hl) (hc_nn l)
    have hq0_ge : 0 ≤ q 0 := by
      have heq := leg_coeff_eq_int h0 h1 hrec hq_sum 0
      simp only [Nat.cast_zero, mul_zero, zero_add, h0, mul_one] at heq
      rw [← heq]; refine mul_nonneg (by norm_num) ?_
      let gcl : ℝ → ℝ := fun u => ∑' l, q l * P l (max (-1) (min 1 u))
      have hgcl_eq : ∀ u ∈ Set.Icc (-1 : ℝ) 1, gcl u = ∑' l, q l * P l u := fun u hu => by
        dsimp [gcl]; rw [min_eq_right hu.2, max_eq_right hu.1]
      have hgcl_cont : Continuous gcl :=
        (leg_tsum_continuous h0 h1 hrec hq_sum).comp_continuous
          (continuous_const.max (continuous_const.min continuous_id))
          fun u => ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
      have hint : 0 ≤ ∫ θ in (0 : ℝ)..Real.pi, gcl (Real.cos θ) * Real.sin θ :=
        intervalIntegral.integral_nonneg (μ := volume) Real.pi_pos.le fun θ hθ => by
          rw [hgcl_eq _ ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩]
          exact mul_nonneg (hq_nn θ hθ) (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)
      have hch := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := Real.pi)
        (f := Real.cos) (f' := fun θ => -Real.sin θ) (g := gcl)
        (fun θ _ => Real.hasDerivAt_cos θ) (Real.continuous_sin.neg.continuousOn) hgcl_cont
      simp only [Real.cos_zero, Real.cos_pi, mul_neg, Function.comp_apply] at hch
      rw [intervalIntegral.integral_neg, intervalIntegral.integral_symm (-1) 1] at hch
      have heq_int : ∫ u in (-1 : ℝ)..1, ∑' l, q l * P l u = ∫ u in (-1 : ℝ)..1, gcl u :=
        intervalIntegral.integral_congr fun u hu => by
          rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hu; exact (hgcl_eq u hu).symm
      rw [heq_int]; linarith only [hint, hch]
    have hq0_nn := mul_nonneg hη2_pos.le hq0_ge
    have hterm1 : (1 - ε / 4) * (ε ^ 2 * (k : ℝ) ^ 2) ≤ h0_val :=
      mul_le_mul hgb_lb hsum_j (by positivity) (hgb_nn _)
    have hterm2 : η1 * g_b ((1 / 2) / (2 * Real.pi * (k : ℝ))) ≤ ((ε ^ 2 / 4) * (k : ℝ) ^ 2) * (1 + ε / 4) :=
      mul_le_mul hη1_u hgb_ub (hgb_nn _) (by positivity)
    have hgap : 0 < ((1 - ε / 4) * (ε ^ 2 * (k : ℝ) ^ 2)) - (((ε ^ 2 / 4) * (k : ℝ) ^ 2) * (1 + ε / 4)) := by
      have hc : (1 - ε / 4) - (1 + ε / 4) / 4 > 0 := by linarith only [hε_le]
      have hm := mul_pos hc (show 0 < ε ^ 2 * (k : ℝ) ^ 2 by positivity)
      linarith only [hm]
    dsimp [b0]; linarith only [hterm1, hterm2, hgap, hq0_nn, hη2_pos]
  have hub : b0 ≤ (1 + ε) * r := by
    have hsum_j : ∑ l ∈ Finset.range (L + 1), c l * besselJ0 ((l : ℝ) / (k : ℝ) ^ 2 * (1 / 2)) ≤ r := by
      calc _ ≤ ∑ l ∈ Finset.range (L + 1), c l := Finset.sum_le_sum fun l _ =>
              (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (besselJ0_abs_le_one _)) (hc_nn l)).trans_eq (mul_one _)
        _ = ∑ l ∈ Finset.range (L + 1), |c l| := hSc_eq.symm
        _ ≤ ∑ l ∈ Finset.range (L + 1), a1 l := Finset.sum_le_sum fun l hl => by
            have hle : l ≤ L := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
            simp only [hc_eq l, hle, ↓reduceIte, abs_of_nonneg (mul_nonneg (legKernelH_bounds N l).1 (ha1_nn l))]
            exact (mul_le_mul_of_nonneg_right (legKernelH_bounds N l).2.1 (ha1_nn l)).trans_eq (one_mul _)
        _ ≤ ∑' l, a1 l * P l 1 := by
            simp_rw [leg_one h0 h1 hrec, mul_one]
            exact (ha1_s.congr fun l => abs_of_nonneg (ha1_nn l)).sum_le_tsum _ fun l _ => ha1_nn l
        _ = r := ha1_F1
    have hsum_nn : 0 ≤ ∑ l ∈ Finset.range (L + 1), c l * besselJ0 ((l : ℝ) / (k : ℝ) ^ 2 * (1 / 2)) :=
      Finset.sum_nonneg fun l hl => mul_nonneg (hc_nn l) (by linarith only [hj_lb l hl])
    have hfn_ub : h0_val ≤ (1 + ε / 4) * r := mul_le_mul hgb_ub hsum_j hsum_nn (by positivity)
    have hneg_η1 : 0 ≤ η1 * g_b ((1 / 2) / (2 * Real.pi * (k : ℝ))) := mul_nonneg hη1_pos.le (hgb_nn _)
    have h3η2 : η2 * q 0 + η2 ≤ (ε / 4) * r := by
      have h1' := mul_le_mul_of_nonneg_left hq_0 hη2_pos.le
      have h2' : η2 * 2 + η2 = (3 * ε / 20000) * (k : ℝ) ^ 2 := by rw [hη2_eq, hη2c_eq]; ring
      have h3' := mul_le_mul_of_nonneg_left hr_lb (show 0 ≤ ε / 4 by positivity)
      have h4' := mul_le_mul_of_nonneg_right (show 3 * ε / 20000 ≤ ε by linarith only [hε]) (sq_nonneg (k : ℝ))
      linarith only [h1', h2', h3', h4']
    have hr_nn : 0 ≤ r := le_trans (by positivity) hr_lb
    have he_r := mul_le_mul_of_nonneg_right (show 1 + ε / 4 + ε / 4 ≤ 1 + ε by linarith only [hε]) hr_nn
    dsimp [b0]; linarith only [hfn_ub, hneg_η1, h3η2, he_r]
  exact ⟨hpos, hub⟩

end GeoDCP
