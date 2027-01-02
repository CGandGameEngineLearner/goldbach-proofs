import Mathlib
import Conjectures.EdgePublic.GeoSmoothSignedWindingDiscCount.MV1AnalyticA

open MeasureTheory Filter Topology Real
open scoped ContDiff BigOperators

namespace GeoMV1

open GeoFreeBdy

private lemma linf_step_bound {K A ρ ρ' : ℝ} (hK1 : 1 ≤ K) (hA1 : 1 ≤ A)
    (hd_pos : 0 < 2 - ρ) (_hd_le1 : 2 - ρ ≤ 1)
    (hρ'_mem : ρ' ∈ Set.Ico (1 : ℝ) 2) (hρ'_lt : ρ' < 2)
    {m k : ℕ} (hrat' : ∀ j : ℕ, j ≤ m → 1 / (2 - ρ') ^ j ≤ Real.exp 1 / (2 - ρ) ^ j)
    (hmk : m = k + 2)
    (f : ℂ → ℝ) (hf : ContDiff ℝ sm f)
    (hbase : ∀ a b : ℕ, a + b ≤ 2 → ∀ w ∈ Metric.ball (0 : ℂ) 2, |iterD a b f w| ≤ K)
    (hif : ∀ s : ℕ, s < m → ∀ r ∈ Set.Ico (1 : ℝ) 2, ∀ a b : ℕ, a + b = s →
      l2Norm (Metric.ball 0 r) (iterD a b f) ≤ K * A ^ (s - 2) * aWeight s / (2 - r) ^ s)
    (s : ℕ) (hsk : s + 1 ≤ k) (a b : ℕ) (hab : a + b = s) (w : ℂ) (hw : w ∈ Metric.ball 0 ρ') :
    |iterD a b f w| ≤ 32 * Real.exp 2 * K * A ^ (s - 1) * vWeight s / (2 - ρ) ^ (if s ≤ 2 then 0 else s + 1) := by
  by_cases hs2 : s ≤ 2
  · simp only [hs2, ↓reduceIte, pow_zero, div_one]
    have hv1 : vWeight s = 1 := by unfold vWeight; rw [ite_eq_left hs2]
    have h0 := hbase a b (by omega) w (Metric.ball_subset_ball hρ'_lt.le hw)
    have hfac : (1 : ℝ) ≤ 32 * Real.exp 2 * A ^ (s - 1) := by
      have he2 : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 2)
      have hAs : (1 : ℝ) ≤ A ^ (s - 1) := one_le_pow₀ hA1 (n := s - 1)
      nlinarith
    rw [hv1, mul_one]
    exact h0.trans <| by
      rw [show 32 * Real.exp 2 * K * A ^ (s - 1) = K * (32 * Real.exp 2 * A ^ (s - 1)) by ring]
      exact le_mul_of_one_le_right (by linarith) hfac
  · simp only [hs2, ↓reduceIte]
    have hs3 : 3 ≤ s := by omega
    set δs := (2 - ρ') / ((s + 2 : ℕ) + 1 : ℝ)
    set ρs := ρ' + δs
    set ss := δs / A
    have hd'_pos : 0 < 2 - ρ' := by linarith [hρ'_lt]
    have hδs_pos : 0 < δs := by dsimp [δs]; positivity
    have hss_pos : 0 < ss := by dsimp [ss]; positivity
    have hss_le : ρ' + ss ≤ ρs := by dsimp [ρs, ss]; linarith [div_le_self hδs_pos.le hA1]
    have hρs_lt : ρs < 2 := by
      dsimp [ρs, δs]
      have hgt : (1 : ℝ) < ((s + 2 : ℕ) : ℝ) + 1 := by
        have : (1 : ℝ) < ((s + 3 : ℕ) : ℝ) := by exact_mod_cast (show 1 < s + 3 by omega)
        push_cast at this ⊢; linarith
      linarith [div_lt_self hd'_pos hgt]
    have hρs_mem : ρs ∈ Set.Ico (1 : ℝ) 2 := ⟨by linarith [hρ'_mem.1], hρs_lt⟩
    have hrats : ∀ j : ℕ, j ≤ s + 2 → 1 / (2 - ρs) ^ j ≤ Real.exp 1 / (2 - ρ') ^ j := fun j hjs => by
      have h := ratio_pow_le_exp (ρ := ρ') (R₁ := 2) (k := j) (m := s + 2) (by linarith [hρ'_lt])
        hjs (by omega)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      rw [div_le_iff₀ (by positivity)] at h
      linarith
    have hsob := abs_le_of_disc_sobolev (ρ := ρ') (R := ρ' + ss) (by linarith)
      (contDiff_iterD a b hf) w hw
    rw [show ρ' + ss - ρ' = ss by ring] at hsob
    have hdy_eq : dy (iterD a b f) = iterD a (b + 1) f := iterD_dy_comm a b hf
    rw [show dx (iterD a b f) = iterD (a + 1) b f from rfl, hdy_eq,
        show dx (iterD a (b + 1) f) = iterD (a + 1) (b + 1) f from rfl] at hsob
    have hm0 := (l2Norm_mono_set hss_le (contDiff_iterD a b hf)).trans
      (hif s (by omega) ρs hρs_mem a b hab)
    have hm1x := (l2Norm_mono_set hss_le (contDiff_iterD (a + 1) b hf)).trans
      (hif (s + 1) (by omega) ρs hρs_mem (a + 1) b (by omega))
    have hm1y := (l2Norm_mono_set hss_le (contDiff_iterD a (b + 1) hf)).trans
      (hif (s + 1) (by omega) ρs hρs_mem a (b + 1) (by omega))
    have hm2 := (l2Norm_mono_set hss_le (contDiff_iterD (a + 1) (b + 1) hf)).trans
      (hif (s + 2) (by omega) ρs hρs_mem (a + 1) (b + 1) (by omega))
    obtain ⟨hsw0, hsw1, hsw2⟩ := aWeight_step_le_v s
    have hA_s1 : A * A ^ (s - 2) = A ^ (s - 1) := by rw [← pow_succ']; congr 1; omega
    have hA_s2 : (1 / A) * A ^ s = A ^ (s - 1) := by
      rw [show A ^ s = A * A ^ (s - 1) by rw [← pow_succ']; congr 1; omega]
      field_simp [(lt_of_lt_of_le zero_lt_one hA1).ne']
    have hsub1 : s + 1 - 2 = s - 1 := by omega
    have hsub2 : s + 2 - 2 = s := by omega
    have hr_s1 : 1 / (2 - ρs) ^ (s + 1) ≤ Real.exp 2 / (2 - ρ) ^ (s + 1) :=
      (hrats (s + 1) (by omega)).trans <| by
        rw [show Real.exp 1 / (2 - ρ') ^ (s + 1) = Real.exp 1 * (1 / (2 - ρ') ^ (s + 1)) by ring]
        calc _ ≤ Real.exp 1 * (Real.exp 1 / (2 - ρ) ^ (s + 1)) :=
              mul_le_mul_of_nonneg_left (hrat' (s + 1) (by omega)) (Real.exp_pos 1).le
          _ = Real.exp 2 / (2 - ρ) ^ (s + 1) := by rw [mul_div_assoc', ← Real.exp_add]; norm_num
    have hr_s0 : 1 / (2 - ρ') * (1 / (2 - ρs) ^ s) ≤ Real.exp 2 / (2 - ρ) ^ (s + 1) :=
      (mul_le_mul_of_nonneg_left (hrats s (by omega)) (by positivity)).trans <| by
        have hl : 1 / (2 - ρ') * (Real.exp 1 / (2 - ρ') ^ s) =
            Real.exp 1 * (1 / (2 - ρ') ^ (s + 1)) := by
          rw [pow_succ]; field_simp [hd'_pos.ne']
        rw [hl]
        calc _ ≤ Real.exp 1 * (Real.exp 1 / (2 - ρ) ^ (s + 1)) :=
              mul_le_mul_of_nonneg_left (hrat' (s + 1) (by omega)) (Real.exp_pos 1).le
          _ = Real.exp 2 / (2 - ρ) ^ (s + 1) := by rw [mul_div_assoc', ← Real.exp_add]; norm_num
    have hr_s2 : (2 - ρ') * (1 / (2 - ρs) ^ (s + 2)) ≤ Real.exp 2 / (2 - ρ) ^ (s + 1) :=
      (mul_le_mul_of_nonneg_left (hrats (s + 2) (by omega)) hd'_pos.le).trans <| by
        have hl : (2 - ρ') * (Real.exp 1 / (2 - ρ') ^ (s + 2)) =
            Real.exp 1 * (1 / (2 - ρ') ^ (s + 1)) := by
          rw [show s + 2 = (s + 1) + 1 by omega, pow_succ]; field_simp [hd'_pos.ne']
        rw [hl]
        calc _ ≤ Real.exp 1 * (Real.exp 1 / (2 - ρ) ^ (s + 1)) :=
              mul_le_mul_of_nonneg_left (hrat' (s + 1) (by omega)) (Real.exp_pos 1).le
          _ = Real.exp 2 / (2 - ρ) ^ (s + 1) := by rw [mul_div_assoc', ← Real.exp_add]; norm_num
    have hT0 : 2 / ss * l2Norm (Metric.ball 0 (ρ' + ss)) (iterD a b f) ≤
        12 * Real.exp 2 * K * A ^ (s - 1) * vWeight s / (2 - ρ) ^ (s + 1) := by
      rw [show 2 / ss = 2 * A * ((s + 2 : ℕ) + 1 : ℝ) * (1 / (2 - ρ')) by
        dsimp [ss, δs]; field_simp [hd'_pos.ne', (lt_of_lt_of_le zero_lt_one hA1).ne']]
      have h3s : ((s + 2 : ℕ) + 1 : ℝ) ≤ (3 / 2 : ℝ) * (s + 1 : ℝ) := by
        push_cast; linarith [show (3 : ℝ) ≤ (s : ℝ) by exact_mod_cast hs3]
      calc _ ≤ (2 * A * ((3 / 2 : ℝ) * (s + 1 : ℝ)) * (1 / (2 - ρ'))) *
              (K * A ^ (s - 2) * aWeight s / (2 - ρs) ^ s) :=
            mul_le_mul (by gcongr) hm0 (l2Norm_nonneg _ _) (by positivity)
        _ = 3 * K * (A * A ^ (s - 2)) * ((s + 1 : ℝ) * aWeight s) *
              (1 / (2 - ρ') * (1 / (2 - ρs) ^ s)) := by ring
        _ ≤ 3 * K * A ^ (s - 1) * (4 * vWeight s) * (Real.exp 2 / (2 - ρ) ^ (s + 1)) := by
            rw [hA_s1]
            exact mul_le_mul (mul_le_mul_of_nonneg_left hsw0 (by positivity)) hr_s0
              (by positivity) (by have := vWeight_pos s; positivity)
        _ = _ := by ring
    have hT1 : ∀ gv : ℝ, gv ≤ K * A ^ (s + 1 - 2) * aWeight (s + 1) / (2 - ρs) ^ (s + 1) →
        gv ≤ 4 * Real.exp 2 * K * A ^ (s - 1) * vWeight s / (2 - ρ) ^ (s + 1) := fun gv hgv => by
      rw [hsub1] at hgv
      calc gv ≤ K * A ^ (s - 1) * aWeight (s + 1) * (1 / (2 - ρs) ^ (s + 1)) := by
            simpa [div_eq_mul_inv] using hgv
        _ ≤ K * A ^ (s - 1) * (4 * vWeight s) * (Real.exp 2 / (2 - ρ) ^ (s + 1)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hsw1 (by positivity)) hr_s1
              (by positivity) (by have := vWeight_pos s; positivity)
        _ = _ := by ring
    have hT2 : ss * l2Norm (Metric.ball 0 (ρ' + ss)) (iterD (a + 1) (b + 1) f) ≤
        4 * Real.exp 2 * K * A ^ (s - 1) * vWeight s / (2 - ρ) ^ (s + 1) := by
      have hss_le1 : ss ≤ (1 / A) * (1 / (s + 1 : ℝ)) * (2 - ρ') := by
        dsimp [ss, δs]
        have h1 : (s + 1 : ℝ) ≤ ((s + 2 : ℕ) + 1 : ℝ) := by push_cast; linarith
        have : (2 - ρ') / ((s + 2 : ℕ) + 1 : ℝ) ≤ (2 - ρ') / (s + 1 : ℝ) :=
          div_le_div_of_nonneg_left hd'_pos.le (by positivity) h1
        have h2 := div_le_div_of_nonneg_right this (le_trans zero_le_one hA1)
        exact h2.trans_eq (by ring)
      calc ss * l2Norm (Metric.ball 0 (ρ' + ss)) (iterD (a + 1) (b + 1) f)
          ≤ ((1 / A) * (1 / (s + 1 : ℝ)) * (2 - ρ')) *
              (K * A ^ (s + 2 - 2) * aWeight (s + 2) / (2 - ρs) ^ (s + 2)) :=
            mul_le_mul hss_le1 hm2 (l2Norm_nonneg _ _) (by positivity)
        _ = K * ((1 / A) * A ^ s) * (aWeight (s + 2) / (s + 1 : ℝ)) *
              ((2 - ρ') * (1 / (2 - ρs) ^ (s + 2))) := by rw [hsub2]; ring
        _ ≤ K * A ^ (s - 1) * (4 * vWeight s) * (Real.exp 2 / (2 - ρ) ^ (s + 1)) := by
            rw [hA_s2]
            exact mul_le_mul (mul_le_mul_of_nonneg_left hsw2 (by positivity)) hr_s2
              (by positivity) (by have := vWeight_pos s; positivity)
        _ = _ := by ring
    set S := Real.exp 2 * K * A ^ (s - 1) * vWeight s / (2 - ρ) ^ (s + 1)
    have hnn_S : 0 ≤ S :=
      div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos 2).le (by linarith))
        (pow_nonneg (by linarith) _)) (vWeight_pos s).le) (pow_nonneg hd_pos.le _)
    have hx_le := hT1 _ hm1x
    have hy_le := hT1 _ hm1y
    have hT0' : 2 / ss * l2Norm (Metric.ball 0 (ρ' + ss)) (iterD a b f) ≤ 12 * S :=
      hT0.trans_eq (by dsimp only [S]; ring)
    have hx' : l2Norm (Metric.ball 0 (ρ' + ss)) (iterD (a + 1) b f) ≤ 4 * S :=
      hx_le.trans_eq (by dsimp only [S]; ring)
    have hy' : l2Norm (Metric.ball 0 (ρ' + ss)) (iterD a (b + 1) f) ≤ 4 * S :=
      hy_le.trans_eq (by dsimp only [S]; ring)
    have hT2' : ss * l2Norm (Metric.ball 0 (ρ' + ss)) (iterD (a + 1) (b + 1) f) ≤ 4 * S :=
      hT2.trans_eq (by dsimp only [S]; ring)
    have hsum : 2 / ss * l2Norm (Metric.ball 0 (ρ' + ss)) (iterD a b f) +
        2 * (l2Norm (Metric.ball 0 (ρ' + ss)) (iterD (a + 1) b f) +
          l2Norm (Metric.ball 0 (ρ' + ss)) (iterD a (b + 1) f)) +
        ss * l2Norm (Metric.ball 0 (ρ' + ss)) (iterD (a + 1) (b + 1) f) ≤ 32 * S := by
      have h1 := add_le_add (add_le_add hT0'
        (mul_le_mul_of_nonneg_left (add_le_add hx' hy') (by norm_num : (0 : ℝ) ≤ 2))) hT2'
      linarith
    exact hsob.trans (hsum.trans_eq (by dsimp only [S]; ring))

private lemma trip_step_bound {K A ρ ρ' : ℝ} (hK1 : 1 ≤ K) (hA1 : 1 ≤ A)
    (hd_pos : 0 < 2 - ρ) (hd_le1 : 2 - ρ ≤ 1)
    (hρ'_mem : ρ' ∈ Set.Ico (1 : ℝ) 2) (hρ'_lt : ρ' < 2)
    {m k : ℕ} (hk1 : 1 ≤ k) (hrat' : ∀ j : ℕ, j ≤ m → 1 / (2 - ρ') ^ j ≤ Real.exp 1 / (2 - ρ) ^ j)
    (hmk : m = k + 2)
    (hL2_ρ' : ∀ (f : ℂ → ℝ),
      (∀ s : ℕ, s < m → ∀ r ∈ Set.Ico (1 : ℝ) 2, ∀ a b : ℕ, a + b = s →
        l2Norm (Metric.ball 0 r) (iterD a b f) ≤ K * A ^ (s - 2) * aWeight s / (2 - r) ^ s) →
      ∀ s : ℕ, s < m → ∀ a b : ℕ, a + b = s →
        l2Norm (Metric.ball 0 ρ') (iterD a b f) ≤ Real.exp 1 * K * A ^ (s - 2) * aWeight s / (2 - ρ) ^ s)
    (f g h : ℂ → ℝ) (hf : ContDiff ℝ sm f) (hg : ContDiff ℝ sm g) (hh : ContDiff ℝ sm h)
    (hbf : ∀ a b : ℕ, a + b ≤ 2 → ∀ w ∈ Metric.ball (0 : ℂ) 2, |iterD a b f w| ≤ K)
    (hbg : ∀ a b : ℕ, a + b ≤ 2 → ∀ w ∈ Metric.ball (0 : ℂ) 2, |iterD a b g w| ≤ K)
    (hbh : ∀ a b : ℕ, a + b ≤ 2 → ∀ w ∈ Metric.ball (0 : ℂ) 2, |iterD a b h w| ≤ K)
    (hif : ∀ s : ℕ, s < m → ∀ r ∈ Set.Ico (1 : ℝ) 2, ∀ a b : ℕ, a + b = s →
      l2Norm (Metric.ball 0 r) (iterD a b f) ≤ K * A ^ (s - 2) * aWeight s / (2 - r) ^ s)
    (hig : ∀ s : ℕ, s < m → ∀ r ∈ Set.Ico (1 : ℝ) 2, ∀ a b : ℕ, a + b = s →
      l2Norm (Metric.ball 0 r) (iterD a b g) ≤ K * A ^ (s - 2) * aWeight s / (2 - r) ^ s)
    (hih : ∀ s : ℕ, s < m → ∀ r ∈ Set.Ico (1 : ℝ) 2, ∀ a b : ℕ, a + b = s →
      l2Norm (Metric.ball 0 r) (iterD a b h) ≤ K * A ^ (s - 2) * aWeight s / (2 - r) ^ s)
    (a b : ℕ) (hab : a + b = k) :
    l2Norm (Metric.ball 0 ρ') (iterD a b (fun z => f z * (g z * h z))) ≤
      10 ^ 11 * Real.exp 3 * K ^ 3 * A ^ (m - 3) * aWeight m / (2 - ρ) ^ m := by
  rw [funext fun z => iterD_mul a b hf (hg.mul hh) z]
  refine (l2Norm_sum_le (Finset.range (a + 1)) _ fun i _ => ContDiff.sum fun j _ =>
    (contDiff_const.mul (contDiff_iterD i j hf)).mul (contDiff_iterD _ _ (hg.mul hh))).trans ?_
  have hstep : ∑ i ∈ Finset.range (a + 1),
      l2Norm (Metric.ball 0 ρ') (fun z => ∑ j ∈ Finset.range (b + 1),
        (Nat.choose a i : ℝ) * (Nat.choose b j : ℝ) *
        iterD i j f z * iterD (a - i) (b - j) (fun w => g w * h w) z) ≤
      (1024 * Real.exp 5 * K ^ 3 * A ^ (m - 3) / (2 - ρ) ^ m) *
      ∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (b + 1),
        (Nat.choose a i : ℝ) * (Nat.choose b j : ℝ) *
        ∑ i' ∈ Finset.range (a - i + 1), ∑ j' ∈ Finset.range (b - j + 1),
          (Nat.choose (a - i) i' : ℝ) * (Nat.choose (b - j) j' : ℝ) *
          (aWeight (i + j) * vWeight (i' + j') * vWeight (a - i - i' + (b - j - j'))) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i hi => ?_
    refine (l2Norm_sum_le (Finset.range (b + 1)) _ fun j _ =>
      (contDiff_const.mul (contDiff_iterD i j hf)).mul (contDiff_iterD _ _ (hg.mul hh))).trans ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j hj => ?_
    have hterm_eq : (fun z => (Nat.choose a i : ℝ) * (Nat.choose b j : ℝ) *
        iterD i j f z * iterD (a - i) (b - j) (fun w => g w * h w) z) =
        fun z => ((Nat.choose a i : ℝ) * (Nat.choose b j : ℝ)) *
        ∑ i' ∈ Finset.range (a - i + 1), ∑ j' ∈ Finset.range (b - j + 1),
          (Nat.choose (a - i) i' : ℝ) * (Nat.choose (b - j) j' : ℝ) *
          (iterD i j f z * (iterD i' j' g z * iterD (a - i - i') (b - j - j') h z)) :=
      funext fun z => by
        rw [iterD_mul (a - i) (b - j) hg hh z, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i' _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j' _ => by ring
    rw [hterm_eq, l2Norm_const_mul, abs_of_nonneg (by positivity)]
    rw [show ((1024 * Real.exp 5 * K ^ 3 * A ^ (m - 3) / (2 - ρ) ^ m) *
          ((Nat.choose a i : ℝ) * (Nat.choose b j : ℝ) *
            ∑ i' ∈ Finset.range (a - i + 1), ∑ j' ∈ Finset.range (b - j + 1),
              (Nat.choose (a - i) i' : ℝ) * (Nat.choose (b - j) j' : ℝ) *
              (aWeight (i + j) * vWeight (i' + j') * vWeight (a - i - i' + (b - j - j'))))) =
        ((Nat.choose a i : ℝ) * (Nat.choose b j : ℝ)) *
          ((1024 * Real.exp 5 * K ^ 3 * A ^ (m - 3) / (2 - ρ) ^ m) *
            ∑ i' ∈ Finset.range (a - i + 1), ∑ j' ∈ Finset.range (b - j + 1),
              (Nat.choose (a - i) i' : ℝ) * (Nat.choose (b - j) j' : ℝ) *
              (aWeight (i + j) * vWeight (i' + j') * vWeight (a - i - i' + (b - j - j')))) by ring]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (l2Norm_sum_le (Finset.range (a - i + 1)) _ fun i' _ => ContDiff.sum fun j' _ =>
      contDiff_const.mul ((contDiff_iterD i j hf).mul
        ((contDiff_iterD i' j' hg).mul (contDiff_iterD _ _ hh)))).trans ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i' hi' => ?_
    refine (l2Norm_sum_le (Finset.range (b - j + 1)) _ fun j' _ =>
      contDiff_const.mul ((contDiff_iterD i j hf).mul
        ((contDiff_iterD i' j' hg).mul (contDiff_iterD _ _ hh)))).trans ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j' hj' => ?_
    rw [l2Norm_const_mul, abs_of_nonneg (by positivity)]
    rw [show ((1024 * Real.exp 5 * K ^ 3 * A ^ (m - 3) / (2 - ρ) ^ m) *
          ((Nat.choose (a - i) i' : ℝ) * (Nat.choose (b - j) j' : ℝ) *
            (aWeight (i + j) * vWeight (i' + j') * vWeight (a - i - i' + (b - j - j'))))) =
        ((Nat.choose (a - i) i' : ℝ) * (Nat.choose (b - j) j' : ℝ)) *
          ((1024 * Real.exp 5 * K ^ 3 * A ^ (m - 3) / (2 - ρ) ^ m) *
            (aWeight (i + j) * vWeight (i' + j') * vWeight (a - i - i' + (b - j - j')))) by ring]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hi_le : i ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hj_le : j ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hi'_le : i' ≤ a - i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi')
    have hj'_le : j' ≤ b - j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj')
    set r := i + j; set s := i' + j'; set t := a - i - i' + (b - j - j')
    have ha_le_v : aWeight k ≤ 1024 * (aWeight 0 * vWeight k * vWeight 0) := by
      have h0 : aWeight 0 = 1 / 8 := by unfold aWeight; simp
      have hv0 : vWeight 0 = 1 := by unfold vWeight; simp
      rw [h0, hv0]; unfold aWeight vWeight
      by_cases hk2 : k ≤ 2
      · rw [ite_eq_left hk2, ite_eq_left hk2]; norm_num
      · rw [ite_eq_right hk2, ite_eq_right hk2]
        have h1 : (1 : ℝ) ≤ (k + 1 : ℝ) := by linarith [show (0 : ℝ) ≤ (k : ℝ) by positivity]
        have h2 : ((k - 2).factorial : ℝ) / (k + 1 : ℝ) ^ 2 ≤ ((k - 2).factorial : ℝ) / (k + 1 : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
        linarith [show 0 ≤ ((k - 2).factorial : ℝ) / (k + 1 : ℝ) by positivity]
    by_cases hsk_eq : s = k
    · have hr0 : r = 0 := by omega
      have ht0 : t = 0 := by omega
      have hi0 : i = 0 := by omega
      have hj0 : j = 0 := by omega
      have hre_eq : (fun z => iterD i j f z * (iterD i' j' g z * iterD (a - i - i') (b - j - j') h z)) =
          fun z => iterD i' j' g z * (iterD i j f z * iterD (a - i - i') (b - j - j') h z) :=
        funext fun _ => by ring
      rw [hre_eq]
      have hMfh : ∀ w ∈ Metric.ball 0 ρ',
          |iterD i j f w * iterD (a - i - i') (b - j - j') h w| ≤ K * K := fun w hw => by
        rw [abs_mul]
        exact mul_le_mul (hbf i j (by omega) w (Metric.ball_subset_ball hρ'_lt.le hw))
          (hbh _ _ (by omega) w (Metric.ball_subset_ball hρ'_lt.le hw)) (abs_nonneg _) (by linarith)
      refine (l2Norm_mul_le_sup (by positivity) (contDiff_iterD i' j' hg)
        ((contDiff_iterD i j hf).mul (contDiff_iterD _ _ hh)) hMfh).trans ?_
      refine (mul_le_mul_of_nonneg_left (hL2_ρ' g hig s (by omega) i' j' rfl) (by positivity)).trans ?_
      rw [hr0, ht0, hsk_eq]
      have hAp : A ^ (k - 2) ≤ A ^ (m - 3) := pow_le_pow_right₀ hA1 (by omega)
      have hdp : 1 / (2 - ρ) ^ k ≤ 1 / (2 - ρ) ^ m :=
        div_le_div_of_nonneg_left zero_le_one (by positivity)
          (pow_le_pow_of_le_one hd_pos.le hd_le1 (by omega))
      have he : Real.exp 1 ≤ Real.exp 5 := Real.exp_le_exp.mpr (by norm_num)
      have h1 : K * K * (Real.exp 1 * K * A ^ (k - 2) * aWeight k / (2 - ρ) ^ k) =
          (Real.exp 1 * K ^ 3) * (A ^ (k - 2) * (1 / (2 - ρ) ^ k)) * aWeight k := by ring
      rw [h1]
      have h2 : (Real.exp 1 * K ^ 3) * (A ^ (k - 2) * (1 / (2 - ρ) ^ k)) * aWeight k ≤
          (Real.exp 5 * K ^ 3) * (A ^ (m - 3) * (1 / (2 - ρ) ^ m)) *
          (1024 * (aWeight 0 * vWeight k * vWeight 0)) := by
        have hprod : A ^ (k - 2) * (1 / (2 - ρ) ^ k) ≤ A ^ (m - 3) * (1 / (2 - ρ) ^ m) :=
          mul_le_mul hAp hdp (by positivity) (by positivity)
        have := mul_le_mul (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ K ^ 3)) hprod (by positivity) (by positivity)
        exact mul_le_mul this ha_le_v (aWeight_pos k).le (by positivity)
      exact h2.trans_eq (by ring)
    · by_cases htk_eq : t = k
      · have hr0 : r = 0 := by omega
        have hs0 : s = 0 := by omega
        have hre_eq : (fun z => iterD i j f z * (iterD i' j' g z * iterD (a - i - i') (b - j - j') h z)) =
            fun z => iterD (a - i - i') (b - j - j') h z * (iterD i j f z * iterD i' j' g z) :=
          funext fun _ => by ring
        rw [hre_eq]
        have hMfg : ∀ w ∈ Metric.ball 0 ρ',
            |iterD i j f w * iterD i' j' g w| ≤ K * K := fun w hw => by
          rw [abs_mul]
          exact mul_le_mul (hbf i j (by omega) w (Metric.ball_subset_ball hρ'_lt.le hw))
            (hbg i' j' (by omega) w (Metric.ball_subset_ball hρ'_lt.le hw)) (abs_nonneg _) (by linarith)
        refine (l2Norm_mul_le_sup (by positivity) (contDiff_iterD _ _ hh)
          ((contDiff_iterD i j hf).mul (contDiff_iterD i' j' hg)) hMfg).trans ?_
        refine (mul_le_mul_of_nonneg_left (hL2_ρ' h hih t (by omega) _ _ rfl) (by positivity)).trans ?_
        rw [hr0, hs0, htk_eq]
        have hAp : A ^ (k - 2) ≤ A ^ (m - 3) := pow_le_pow_right₀ hA1 (by omega)
        have hdp : 1 / (2 - ρ) ^ k ≤ 1 / (2 - ρ) ^ m :=
          div_le_div_of_nonneg_left zero_le_one (by positivity)
            (pow_le_pow_of_le_one hd_pos.le hd_le1 (by omega))
        have he : Real.exp 1 ≤ Real.exp 5 := Real.exp_le_exp.mpr (by norm_num)
        have h1 : K * K * (Real.exp 1 * K * A ^ (k - 2) * aWeight k / (2 - ρ) ^ k) =
            (Real.exp 1 * K ^ 3) * (A ^ (k - 2) * (1 / (2 - ρ) ^ k)) * aWeight k := by ring
        rw [h1]
        have h2 : (Real.exp 1 * K ^ 3) * (A ^ (k - 2) * (1 / (2 - ρ) ^ k)) * aWeight k ≤
            (Real.exp 5 * K ^ 3) * (A ^ (m - 3) * (1 / (2 - ρ) ^ m)) *
            (1024 * (aWeight 0 * vWeight 0 * vWeight k)) := by
          have hprod : A ^ (k - 2) * (1 / (2 - ρ) ^ k) ≤ A ^ (m - 3) * (1 / (2 - ρ) ^ m) :=
            mul_le_mul hAp hdp (by positivity) (by positivity)
          have := mul_le_mul (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ K ^ 3)) hprod (by positivity) (by positivity)
          exact mul_le_mul this (by linarith [ha_le_v]) (aWeight_pos k).le (by positivity)
        exact h2.trans_eq (by ring)
      · have hfl := hL2_ρ' f hif r (by omega) i j rfl
        have hgl' := linf_step_bound hK1 hA1 hd_pos hd_le1 hρ'_mem hρ'_lt hrat' hmk g hg hbg hig s (by omega) i' j' rfl
        have hhl' := linf_step_bound hK1 hA1 hd_pos hd_le1 hρ'_mem hρ'_lt hrat' hmk h hh hbh hih t (by omega) (a - i - i') (b - j - j') rfl
        have hK_nn : 0 ≤ K := le_trans zero_le_one hK1
        have hA_nn : 0 ≤ A := le_trans zero_le_one hA1
        have h32 : (0 : ℝ) ≤ 32 := by norm_num
        have hvs_nn : 0 ≤ 32 * Real.exp 2 * K * A ^ (s - 1) * vWeight s / (2 - ρ) ^ (if s ≤ 2 then 0 else s + 1) :=
          div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h32 (Real.exp_pos 2).le) hK_nn)
            (pow_nonneg hA_nn (s - 1))) (vWeight_pos s).le) (pow_nonneg hd_pos.le _)
        have hvt_nn : 0 ≤ 32 * Real.exp 2 * K * A ^ (t - 1) * vWeight t / (2 - ρ) ^ (if t ≤ 2 then 0 else t + 1) :=
          div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h32 (Real.exp_pos 2).le) hK_nn)
            (pow_nonneg hA_nn (t - 1))) (vWeight_pos t).le) (pow_nonneg hd_pos.le _)
        have hMgh : ∀ w ∈ Metric.ball 0 ρ',
            |iterD i' j' g w * iterD (a - i - i') (b - j - j') h w| ≤
            (32 * Real.exp 2 * K * A ^ (s - 1) * vWeight s / (2 - ρ) ^ (if s ≤ 2 then 0 else s + 1)) *
            (32 * Real.exp 2 * K * A ^ (t - 1) * vWeight t / (2 - ρ) ^ (if t ≤ 2 then 0 else t + 1)) := fun w hw => by
          rw [abs_mul]
          exact mul_le_mul (hgl' w hw) (hhl' w hw) (abs_nonneg _) hvs_nn
        have hprod_nn : 0 ≤ (32 * Real.exp 2 * K * A ^ (s - 1) * vWeight s / (2 - ρ) ^ (if s ≤ 2 then 0 else s + 1)) *
            (32 * Real.exp 2 * K * A ^ (t - 1) * vWeight t / (2 - ρ) ^ (if t ≤ 2 then 0 else t + 1)) :=
          mul_nonneg hvs_nn hvt_nn
        refine (l2Norm_mul_le_sup hprod_nn
          (contDiff_iterD i j hf) ((contDiff_iterD i' j' hg).mul (contDiff_iterD (a - i - i') (b - j - j') hh)) hMgh).trans ?_
        exact (mul_le_mul_of_nonneg_left hfl hprod_nn).trans
          (trip_num_bound hK1 hA1 hd_pos hd_le1 (by omega) hmk.symm (by omega))
  have htw := triple_weight_sum_le a b; rw [hab] at htw
  have hfac_t : 0 ≤ 1024 * Real.exp 5 * K ^ 3 * A ^ (m - 3) / (2 - ρ) ^ m :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos 5).le)
      (pow_nonneg (le_trans zero_le_one hK1) 3))
      (pow_nonneg (le_trans zero_le_one hA1) (m - 3))) (pow_nonneg hd_pos.le m)
  exact trip_finish_bound hK1 hA1 hd_pos hmk (hstep.trans (mul_le_mul_of_nonneg_left htw hfac_t))

/-- Cauchy `L²` induction on `ball 0 ρ` (`ρ ∈ [1, 2)`) for solutions of `SatisfiesEntireGL`. -/
lemma entireGL_deriv_bounds {c_pot : ℝ} (hc_pos : 0 < c_pot) {u : ℂ → ℂ}
    (hgl : SatisfiesEntireGL c_pot u) :
    ∃ K A : ℝ, 1 ≤ K ∧ 1 ≤ A ∧
      ∀ (m : ℕ), ∀ ρ ∈ Set.Ico (1 : ℝ) 2, ∀ p q : ℕ, p + q = m →
        l2Norm (Metric.ball 0 ρ) (iterD p q (fun z => (u z).re)) ≤
          K * A ^ (m - 2) * aWeight m / (2 - ρ) ^ m ∧
        l2Norm (Metric.ball 0 ρ) (iterD p q (fun z => (u z).im)) ≤
          K * A ^ (m - 2) * aWeight m / (2 - ρ) ^ m := by
  obtain ⟨hu, _hbd, hpde⟩ := hgl
  set ur : ℂ → ℝ := fun z => (u z).re
  set ui : ℂ → ℝ := fun z => (u z).im
  have hur : ContDiff ℝ sm ur := Complex.reCLM.contDiff.comp hu
  have hui : ContDiff ℝ sm ui := Complex.imCLM.contDiff.comp hu
  have hlap_r : ∀ z, lap ur z =
      (z.im * dx ui z - z.re * dy ui z) +
      ((1 / 4 : ℝ) * (z.re * (z.re * ur z)) + (1 / 4 : ℝ) * (z.im * (z.im * ur z))) -
      c_pot * ur z + c_pot * (ur z * (ur z * ur z) + ur z * (ui z * ui z)) := fun z => by
    have h1 := lap_re hu z; rw [hpde z] at h1
    have hxi := dx_im hu z; have hyi := dy_im hu z
    have hns : ‖u z‖ ^ 2 = ur z ^ 2 + ui z ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; dsimp [ur, ui]; ring
    rw [hns] at h1
    simp [Complex.mul_re, Complex.mul_im, sq, ur, ui] at h1 hxi hyi ⊢
    rw [h1, hxi, hyi]; ring
  have hlap_i : ∀ z, lap ui z =
      (-z.im * dx ur z + z.re * dy ur z) +
      ((1 / 4 : ℝ) * (z.re * (z.re * ui z)) + (1 / 4 : ℝ) * (z.im * (z.im * ui z))) -
      c_pot * ui z + c_pot * (ui z * (ur z * ur z) + ui z * (ui z * ui z)) := fun z => by
    have h1 := lap_im hu z; rw [hpde z] at h1
    have hxr := dx_re hu z; have hyr := dy_re hu z
    have hns : ‖u z‖ ^ 2 = ur z ^ 2 + ui z ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; dsimp [ur, ui]; ring
    rw [hns] at h1
    simp [Complex.mul_re, Complex.mul_im, sq, ur, ui] at h1 hxr hyr ⊢
    rw [h1, hxr, hyr]; ring
  have hK_ex : ∃ K : ℝ, 1 ≤ K ∧ ∀ p q : ℕ, p + q ≤ 2 →
      l2Norm (Metric.ball 0 2) (iterD p q ur) ≤ K ∧
      l2Norm (Metric.ball 0 2) (iterD p q ui) ≤ K ∧
      (∀ w ∈ Metric.ball (0 : ℂ) 2, |iterD p q ur w| ≤ K ∧ |iterD p q ui w| ≤ K) := by
    have hsup : ∀ p q : ℕ, ∃ B : ℝ, 0 ≤ B ∧
        ∀ w ∈ Metric.ball (0 : ℂ) 2, |iterD p q ur w| ≤ B ∧ |iterD p q ui w| ≤ B := fun p q => by
      obtain ⟨Br, hBr⟩ := (isCompact_closedBall (0 : ℂ) 2).exists_bound_of_continuousOn
        (cont_of_sm (contDiff_iterD p q hur)).continuousOn
      obtain ⟨Bi, hBi⟩ := (isCompact_closedBall (0 : ℂ) 2).exists_bound_of_continuousOn
        (cont_of_sm (contDiff_iterD p q hui)).continuousOn
      refine ⟨max 0 (max Br Bi), le_max_left _ _, fun w hw => ?_⟩
      have hwc := Metric.ball_subset_closedBall hw
      have h1 := hBr w hwc; rw [Real.norm_eq_abs] at h1
      have h2 := hBi w hwc; rw [Real.norm_eq_abs] at h2
      exact ⟨h1.trans ((le_max_left _ _).trans (le_max_right _ _)),
             h2.trans ((le_max_right _ _).trans (le_max_right _ _))⟩
    choose B hBnn hB using hsup
    let S := ∑ p ∈ Finset.range 3, ∑ q ∈ Finset.range 3,
      (l2Norm (Metric.ball 0 2) (iterD p q ur) + l2Norm (Metric.ball 0 2) (iterD p q ui) + B p q)
    refine ⟨max 1 S, le_max_left _ _, fun p q hpq => ?_⟩
    have hpm : p ∈ Finset.range 3 := Finset.mem_range.mpr (by omega)
    have hqm : q ∈ Finset.range 3 := Finset.mem_range.mpr (by omega)
    have hnn : ∀ p' q', 0 ≤ l2Norm (Metric.ball 0 2) (iterD p' q' ur) +
        l2Norm (Metric.ball 0 2) (iterD p' q' ui) + B p' q' := fun p' q' =>
      by exact add_nonneg (add_nonneg (l2Norm_nonneg _ _) (l2Norm_nonneg _ _)) (hBnn p' q')
    have hle_S : l2Norm (Metric.ball 0 2) (iterD p q ur) +
        l2Norm (Metric.ball 0 2) (iterD p q ui) + B p q ≤ S :=
      (Finset.single_le_sum (fun q' _ => hnn p q') hqm).trans
        (Finset.single_le_sum (fun p' _ => Finset.sum_nonneg fun q' _ => hnn p' q') hpm)
    have hKg : S ≤ max 1 S := le_max_right _ _
    refine ⟨by linarith [l2Norm_nonneg (Metric.ball 0 2) (iterD p q ui), hBnn p q],
            by linarith [l2Norm_nonneg (Metric.ball 0 2) (iterD p q ur), hBnn p q],
            fun w hw => ⟨(hB p q w hw).1.trans (by linarith [l2Norm_nonneg (Metric.ball 0 2) (iterD p q ur), l2Norm_nonneg (Metric.ball 0 2) (iterD p q ui)]),
                         (hB p q w hw).2.trans (by linarith [l2Norm_nonneg (Metric.ball 0 2) (iterD p q ur), l2Norm_nonneg (Metric.ball 0 2) (iterD p q ui)])⟩⟩
  obtain ⟨K_raw, hK1_raw, hK_raw⟩ := hK_ex
  set K : ℝ := 8 * K_raw
  have hK1 : 1 ≤ K := by dsimp [K]; linarith
  have hK : ∀ p q : ℕ, p + q ≤ 2 →
      l2Norm (Metric.ball 0 2) (iterD p q ur) ≤ K / 8 ∧
      l2Norm (Metric.ball 0 2) (iterD p q ui) ≤ K / 8 ∧
      (∀ w ∈ Metric.ball (0 : ℂ) 2, |iterD p q ur w| ≤ K ∧ |iterD p q ui w| ≤ K) :=
    fun p q hpq => by
      obtain ⟨h1, h2, h3⟩ := hK_raw p q hpq
      exact ⟨by dsimp [K]; linarith, by dsimp [K]; linarith,
        fun w hw => ⟨(h3 w hw).1.trans (by dsimp [K]; linarith),
                     (h3 w hw).2.trans (by dsimp [K]; linarith)⟩⟩
  obtain ⟨C_c, hCc1, hcacc⟩ := exists_cacc_constants
  set A : ℝ := max 100 (10 ^ 13 * (1 + C_c + c_pot) * K ^ 2 * Real.exp 3)
  have hA1 : 1 ≤ A := le_trans (by norm_num) (le_max_left _ _)
  have hA_big : 10 ^ 13 * (1 + C_c + c_pot) * K ^ 2 * Real.exp 3 ≤ A := le_max_right _ _
  refine ⟨K, A, hK1, hA1, ?_⟩
  have hre_bd : ∀ w ∈ Metric.ball (0 : ℂ) 2, |w.re| ≤ 2 ∧ |w.im| ≤ 2 := fun w hw => by
    rw [Metric.mem_ball, dist_zero_right] at hw
    exact ⟨(Complex.abs_re_le_norm w).trans hw.le, (Complex.abs_im_le_norm w).trans hw.le⟩
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro ρ hρ p q hpq
    have hd_pos : 0 < 2 - ρ := by linarith [hρ.2]
    have hd_le1 : 2 - ρ ≤ 1 := by linarith [hρ.1]
    by_cases hm2 : m ≤ 2
    · have hw : aWeight m = 1 / 8 := by unfold aWeight; rw [ite_eq_left hm2]
      have hsub : m - 2 = 0 := by omega
      rw [hw, hsub, pow_zero, mul_one]
      obtain ⟨h1, h2, _⟩ := hK p q (by omega)
      have h1d : K / 8 ≤ K * (1 / 8) / (2 - ρ) ^ m := by
        rw [le_div_iff₀ (pow_pos hd_pos m)]
        have := pow_le_one₀ hd_pos.le hd_le1 (n := m); nlinarith
      exact ⟨((l2Norm_mono_set hρ.2.le (contDiff_iterD p q hur)).trans h1).trans h1d,
             ((l2Norm_mono_set hρ.2.le (contDiff_iterD p q hui)).trans h2).trans h1d⟩
    · set k := m - 2
      have hk1 : 1 ≤ k := by omega
      have hmk : m = k + 2 := by omega
      set δ := (2 - ρ) / (m + 1 : ℝ)
      have hδ_pos : 0 < δ := by dsimp [δ]; positivity
      set ρ' := ρ + δ
      have hρ'_lt : ρ' < 2 := by
        dsimp [ρ', δ]
        have hgt : (1 : ℝ) < (m : ℝ) + 1 := by
          have : (1 : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 < m + 1 by omega)
          push_cast at this; exact this
        linarith [div_lt_self hd_pos hgt]
      have hρ'_mem : ρ' ∈ Set.Ico (1 : ℝ) 2 := ⟨by linarith [hρ.1], hρ'_lt⟩
      have hrat' : ∀ j : ℕ, j ≤ m → 1 / (2 - ρ') ^ j ≤ Real.exp 1 / (2 - ρ) ^ j := fun j hjm => by
        have h := ratio_pow_le_exp (ρ := ρ) (R₁ := 2) (k := j) (m := m) (by linarith [hρ.2]) hjm (by omega)
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        rw [div_le_iff₀ (by positivity)] at h
        linarith
      -- Inductive `L²` bound on `ball 0 ρ'` for any `s < m`
      have hL2_ρ' : ∀ (f : ℂ → ℝ)
          (hif : ∀ s : ℕ, s < m → ∀ r ∈ Set.Ico (1 : ℝ) 2, ∀ a b : ℕ, a + b = s →
            l2Norm (Metric.ball 0 r) (iterD a b f) ≤ K * A ^ (s - 2) * aWeight s / (2 - r) ^ s)
          (s : ℕ) (hs : s < m) (a b : ℕ) (hab : a + b = s),
          l2Norm (Metric.ball 0 ρ') (iterD a b f) ≤
            Real.exp 1 * K * A ^ (s - 2) * aWeight s / (2 - ρ) ^ s := fun f hif s hs a b hab => by
        have h0 := hif s hs ρ' hρ'_mem a b hab
        calc _ ≤ K * A ^ (s - 2) * aWeight s * (1 / (2 - ρ') ^ s) := by
              simpa [div_eq_mul_inv] using h0
          _ ≤ K * A ^ (s - 2) * aWeight s * (Real.exp 1 / (2 - ρ) ^ s) :=
              mul_le_mul_of_nonneg_left (hrat' s (by omega)) (by have := aWeight_pos s; positivity)
          _ = _ := by ring
      have htrip := fun f g h hf hg hh hbf hbg hbh hif hig hih a b hab =>
        trip_step_bound hK1 hA1 hd_pos hd_le1 hρ'_mem hρ'_lt hk1 hrat' hmk hL2_ρ'
          f g h hf hg hh hbf hbg hbh hif hig hih a b hab
      -- Linear-term helpers: `iterD a b (z.re * f z)` and `iterD a b (z.im * f z)` (`a + b ≤ k + 1`)
      have hih_r : ∀ s : ℕ, s < m → ∀ r ∈ Set.Ico (1 : ℝ) 2, ∀ a b : ℕ, a + b = s →
          l2Norm (Metric.ball 0 r) (iterD a b ur) ≤ K * A ^ (s - 2) * aWeight s / (2 - r) ^ s :=
        fun s hs r hr a b hab => (ih s hs r hr a b hab).1
      have hih_i : ∀ s : ℕ, s < m → ∀ r ∈ Set.Ico (1 : ℝ) 2, ∀ a b : ℕ, a + b = s →
          l2Norm (Metric.ball 0 r) (iterD a b ui) ≤ K * A ^ (s - 2) * aWeight s / (2 - r) ^ s :=
        fun s hs r hr a b hab => (ih s hs r hr a b hab).2
      -- Quadratic term `z.re * (z.re * f z)` and `z.im * (z.im * f z)`
      have hquad_step : ∀ (f : ℂ → ℝ) (hf : ContDiff ℝ sm f)
          (hif : ∀ s : ℕ, s < m → ∀ r ∈ Set.Ico (1 : ℝ) 2, ∀ a b : ℕ, a + b = s →
            l2Norm (Metric.ball 0 r) (iterD a b f) ≤ K * A ^ (s - 2) * aWeight s / (2 - r) ^ s)
          (a b : ℕ) (hab : a + b = k),
          l2Norm (Metric.ball 0 ρ') (iterD a b (fun z => z.re * (z.re * f z))) ≤
            400 * Real.exp 1 * K * A ^ (m - 3) * aWeight m / (2 - ρ) ^ m ∧
          l2Norm (Metric.ball 0 ρ') (iterD a b (fun z => z.im * (z.im * f z))) ≤
            400 * Real.exp 1 * K * A ^ (m - 3) * aWeight m / (2 - ρ) ^ m :=
        fun f hf hif a b hab => quad_step_bound hK1 hA1 hd_pos hd_le1 hρ'_lt hk1 hmk hf
          (fun s hs c d hcd => hL2_ρ' f hif s hs c d hcd) a b hab
      -- Finish the step for any `(p, q)` with `p + q = m ≥ 3`: pick `(p₀, q₀)` with `p₀ + q₀ = k`
      -- and apply `l2Norm_cacc_H2` to `iterD p₀ q₀ ur` and `iterD p₀ q₀ ui`!
      have hfinish : ∀ (f g : ℂ → ℝ) (hf : ContDiff ℝ sm f) (hg : ContDiff ℝ sm g)
          (hif : ∀ s : ℕ, s < m → ∀ r ∈ Set.Ico (1 : ℝ) 2, ∀ a b : ℕ, a + b = s →
            l2Norm (Metric.ball 0 r) (iterD a b f) ≤ K * A ^ (s - 2) * aWeight s / (2 - r) ^ s)
          (hig : ∀ s : ℕ, s < m → ∀ r ∈ Set.Ico (1 : ℝ) 2, ∀ a b : ℕ, a + b = s →
            l2Norm (Metric.ball 0 r) (iterD a b g) ≤ K * A ^ (s - 2) * aWeight s / (2 - r) ^ s)
          (hbf : ∀ a b : ℕ, a + b ≤ 2 → ∀ w ∈ Metric.ball (0 : ℂ) 2, |iterD a b f w| ≤ K)
          (hbg : ∀ a b : ℕ, a + b ≤ 2 → ∀ w ∈ Metric.ball (0 : ℂ) 2, |iterD a b g w| ≤ K)
          (σ : ℝ) (hσ : |σ| = 1)
          (hlap : ∀ z, lap f z =
            (σ * (z.im * dx g z) - σ * (z.re * dy g z)) +
            ((1 / 4 : ℝ) * (z.re * (z.re * f z)) + (1 / 4 : ℝ) * (z.im * (z.im * f z))) -
            c_pot * f z + c_pot * (f z * (f z * f z) + f z * (g z * g z))),
          l2Norm (Metric.ball 0 ρ) (iterD p q f) ≤
            K * A ^ k * aWeight m / (2 - ρ) ^ m := by
        intro f g hf hg hif hig hbf hbg σ hσ hlap
        have hlap_bd : ∀ a b : ℕ, a + b = k →
            l2Norm (Metric.ball 0 ρ') (lap (iterD a b f)) ≤
              (10 ^ 12 * (1 + c_pot) * K ^ 3 * Real.exp 3) * A ^ (m - 3) * aWeight m / (2 - ρ) ^ m :=
          fun a b hab => lap_rhs_step_bound hc_pos hK1 hA1 hd_pos hd_le1 hρ'_lt hσ hk1 hmk hf hg
            (fun s hs c d hcd => hL2_ρ' f hif s hs c d hcd)
            (fun s hs c d hcd => hL2_ρ' g hig s hs c d hcd) hlap a b hab
            (htrip f f f hf hf hf hbf hbf hbf hif hif hif a b hab)
            (htrip f g g hf hg hg hbf hbg hbg hif hig hig a b hab)
        -- Decompose `iterD p q f` as `dx (dx _)`, `dx (dy _)`, or `dy (dy _)`
        have hcacc_apply : ∀ a b : ℕ, a + b = k →
            ∀ φ : ℂ → ℝ, (φ = dx (dx (iterD a b f)) ∨ φ = dx (dy (iterD a b f)) ∨ φ = dy (dy (iterD a b f))) →
            l2Norm (Metric.ball 0 ρ) φ ≤ K * A ^ k * aWeight m / (2 - ρ) ^ m :=
          fun a b hab φ hφ => cacc_finish_step hc_pos hCc1 hK1 hA1 hA_big
            (by linarith [hρ.1]) (by dsimp [ρ']; linarith) (by dsimp [ρ']; ring)
            hd_pos hd_le1 hk1 hmk rfl (fun hr h g hg => l2Norm_cacc_H2 hCc1 hcacc hr h hg)
            hf (fun s hs c d hcd => hL2_ρ' f hif s hs c d hcd) a b hab (hlap_bd a b hab) φ hφ
        by_cases hp2 : 2 ≤ p
        · have heq : iterD p q f = dx (dx (iterD (p - 2) q f)) := by
            change iterD p q f = iterD (p - 2 + 2) q f; congr 1; omega
          exact hcacc_apply (p - 2) q (by omega) (iterD p q f) (Or.inl heq)
        · by_cases hq2 : 2 ≤ q
          · have heq : iterD p q f = dy (dy (iterD p (q - 2) f)) := by
              rw [iterD_dy_comm p (q - 2) hf, iterD_dy_comm p (q - 2 + 1) hf]; congr 1; omega
            exact hcacc_apply p (q - 2) (by omega) (iterD p q f) (Or.inr (Or.inr heq))
          · have hp1 : p = 1 := by omega
            have hq1 : q = 1 := by omega
            have heq : iterD p q f = dx (dy (iterD 0 0 f)) := by subst hp1; subst hq1; rfl
            exact hcacc_apply 0 0 (by omega) (iterD p q f) (Or.inr (Or.inl heq))
      exact ⟨hfinish ur ui hur hui hih_r hih_i (fun a b h w hw => ((hK a b h).2.2 w hw).1)
          (fun a b h w hw => ((hK a b h).2.2 w hw).2) 1 (by norm_num) (fun z => by rw [hlap_r z]; ring),
        hfinish ui ur hui hur hih_i hih_r (fun a b h w hw => ((hK a b h).2.2 w hw).2)
          (fun a b h w hw => ((hK a b h).2.2 w hw).1) (-1) (by norm_num) (fun z => by rw [hlap_i z]; ring)⟩

/-- Every solution of `SatisfiesEntireGL` is real-analytic at every point of `ℂ`. -/
theorem entireGL_isRealAnalyticAt2D {c_pot : ℝ} (hc_pos : 0 < c_pot) {u : ℂ → ℂ}
    (hgl : SatisfiesEntireGL c_pot u) (z₀ : ℂ) :
    IsRealAnalyticAt2D (fun z => (u z).re) z₀ ∧ IsRealAnalyticAt2D (fun z => (u z).im) z₀ := by
  have hmt := satisfiesEntireGL_magTrans hgl z₀
  obtain ⟨K, A, hK1, hA1, hbd⟩ := entireGL_deriv_bounds hc_pos hmt
  set vr : ℂ → ℝ := fun w => (magTrans z₀ u w).re
  set vi : ℂ → ℝ := fun w => (magTrans z₀ u w).im
  have hvr : ContDiff ℝ sm vr := Complex.reCLM.contDiff.comp hmt.1
  have hvi : ContDiff ℝ sm vi := Complex.imCLM.contDiff.comp hmt.1
  have hsob_pt : ∀ (f : ℂ → ℝ) (hf : ContDiff ℝ sm f)
      (hif : ∀ m : ℕ, ∀ r ∈ Set.Ico (1 : ℝ) 2, ∀ a b : ℕ, a + b = m →
        l2Norm (Metric.ball 0 r) (iterD a b f) ≤ K * A ^ (m - 2) * aWeight m / (2 - r) ^ m)
      (p q : ℕ) (w : ℂ) (hw : w ∈ Metric.ball (0 : ℂ) 1),
      |iterD p q f w| ≤ 72 * K * (8 * A) ^ (p + q) * ((p + q).factorial : ℝ) := by
    intro f hf hif p q w hw
    set m := p + q
    have hsob := abs_le_of_disc_sobolev (z₀ := 0) (ρ := 1) (R := 3 / 2) (by norm_num)
      (contDiff_iterD p q hf) w hw
    rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num] at hsob
    have hdy_eq : dy (iterD p q f) = iterD p (q + 1) f := iterD_dy_comm p q hf
    rw [show dx (iterD p q f) = iterD (p + 1) q f from rfl, hdy_eq,
        show dx (iterD p (q + 1) f) = iterD (p + 1) (q + 1) f from rfl] at hsob
    have hrm : (3 / 2 : ℝ) ∈ Set.Ico (1 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
    have hd : (2 : ℝ) - 3 / 2 = 1 / 2 := by norm_num
    have h0 := hif m (3 / 2) hrm p q rfl
    have h1x := hif (m + 1) (3 / 2) hrm (p + 1) q (by omega)
    have h1y := hif (m + 1) (3 / 2) hrm p (q + 1) (by omega)
    have h2 := hif (m + 2) (3 / 2) hrm (p + 1) (q + 1) (by omega)
    rw [hd] at h0 h1x h1y h2
    have hbd_n : ∀ n : ℕ, n ≤ m + 2 →
        K * A ^ (n - 2) * aWeight n / (1 / 2 : ℝ) ^ n ≤
        8 * K * (8 * A) ^ m * (m.factorial : ℝ) := fun n hnm => by
      have hw_n : aWeight n ≤ (m.factorial : ℝ) := by
        unfold aWeight
        by_cases hn2 : n ≤ 2
        · rw [ite_eq_left hn2]
          have h1 : (1 : ℝ) ≤ (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
          linarith
        · rw [ite_eq_right hn2]
          calc ((n - 2).factorial : ℝ) / (n + 1 : ℝ) ^ 2
              ≤ ((n - 2).factorial : ℝ) := div_le_self (by positivity) (by
                have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; nlinarith)
            _ ≤ (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_le (by omega)
      have hpow_le : A ^ (n - 2) / (1 / 2 : ℝ) ^ n ≤ 4 * (8 * A) ^ m := by
        rw [div_eq_mul_inv, one_div, inv_pow, inv_inv]
        have h1 : A ^ (n - 2) ≤ A ^ m := pow_le_pow_right₀ hA1 (by omega)
        have h2' : (2 : ℝ) ^ n ≤ 4 * (2 : ℝ) ^ m := by
          calc (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (m + 2) := pow_le_pow_right₀ (by norm_num) hnm
            _ = 4 * (2 : ℝ) ^ m := by rw [pow_add]; norm_num; ring
        have h3 : A ^ m * (2 : ℝ) ^ m ≤ (8 * A) ^ m := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) m
        calc A ^ (n - 2) * (2 : ℝ) ^ n ≤ A ^ m * (4 * (2 : ℝ) ^ m) := by gcongr
          _ = 4 * (A ^ m * (2 : ℝ) ^ m) := by ring
          _ ≤ 4 * (8 * A) ^ m := by gcongr
      have hrew : K * A ^ (n - 2) * aWeight n / (1 / 2 : ℝ) ^ n =
          K * ((A ^ (n - 2) / (1 / 2 : ℝ) ^ n) * aWeight n) := by ring
      rw [hrew]
      have hprod : (A ^ (n - 2) / (1 / 2 : ℝ) ^ n) * aWeight n ≤ (4 * (8 * A) ^ m) * (m.factorial : ℝ) :=
        mul_le_mul hpow_le hw_n (aWeight_pos n).le (by positivity)
      have := mul_le_mul_of_nonneg_left hprod (by linarith : 0 ≤ K)
      linarith [show 0 ≤ K * (8 * A) ^ m * (m.factorial : ℝ) by positivity]
    have e0 := h0.trans (hbd_n m (by omega))
    have e1x := h1x.trans (hbd_n (m + 1) (by omega))
    have e1y := h1y.trans (hbd_n (m + 1) (by omega))
    have e2 := h2.trans (hbd_n (m + 2) le_rfl)
    linarith [show (0 : ℝ) ≤ K * (8 * A) ^ m * (m.factorial : ℝ) by positivity]
  -- Pull back real-analyticity from `magTrans z₀ u` to `u` via Leibniz with `exp(i φ(w))`
  let φ : ℂ → ℝ := fun w => (z₀.re * w.im - z₀.im * w.re) / 2
  have hcos_bd : ∀ a b : ℕ, ∀ w : ℂ,
      |iterD a b (fun w => Real.cos (φ w)) w| ≤ (1 + |z₀.re| + |z₀.im|) ^ (a + b) :=
    fun a b w => (trig_phase_deriv_bound z₀ a b w).1
  have hsin_bd : ∀ a b : ℕ, ∀ w : ℂ,
      |iterD a b (fun w => Real.sin (φ w)) w| ≤ (1 + |z₀.re| + |z₀.im|) ^ (a + b) :=
    fun a b w => (trig_phase_deriv_bound z₀ a b w).2
  -- Product of two `IsRealAnalyticAt2D` functions has the exact same Cauchy bound
  set M₀ : ℝ := max (8 * A) (1 + |z₀.re| + |z₀.im|)
  have hprod_bd : ∀ (f g : ℂ → ℝ), ContDiff ℝ sm f → ContDiff ℝ sm g →
      (∀ a b : ℕ, ∀ w ∈ Metric.ball (0 : ℂ) 1, |iterD a b f w| ≤ M₀ ^ (a + b)) →
      (∀ a b : ℕ, ∀ w ∈ Metric.ball (0 : ℂ) 1, |iterD a b g w| ≤ 72 * K * M₀ ^ (a + b) * ((a + b).factorial : ℝ)) →
      ∀ p q : ℕ, ∀ w ∈ Metric.ball (0 : ℂ) 1,
        |iterD p q (fun y => f y * g y) w| ≤ 72 * K * (2 * M₀) ^ (p + q) * ((p + q).factorial : ℝ) := by
    intro f g hf hg hfb hgb p q w hw
    rw [iterD_mul p q hf hg w]
    calc _ ≤ ∑ i ∈ Finset.range (p + 1), ∑ j ∈ Finset.range (q + 1),
              (Nat.choose p i : ℝ) * (Nat.choose q j : ℝ) *
              |iterD i j f w| * |iterD (p - i) (q - j) g w| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
            simp only [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
            exact le_rfl
      _ ≤ ∑ i ∈ Finset.range (p + 1), ∑ j ∈ Finset.range (q + 1),
              (Nat.choose p i : ℝ) * (Nat.choose q j : ℝ) *
              (72 * K * M₀ ^ (p + q) * ((p + q).factorial : ℝ)) := by
            refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
            have hi_le : i ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            have hj_le : j ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            have hf1 := hfb i j w hw
            have hg1 := hgb (p - i) (q - j) w hw
            have hfac : (((p - i) + (q - j)).factorial : ℝ) ≤ ((p + q).factorial : ℝ) := by
              exact_mod_cast Nat.factorial_le (by omega)
            have hpow : M₀ ^ (i + j) * M₀ ^ ((p - i) + (q - j)) = M₀ ^ (p + q) := by
              rw [← pow_add]; congr 1; omega
            have hmul := mul_le_mul hf1 hg1 (abs_nonneg _) (by positivity)
            calc _ = (Nat.choose p i : ℝ) * (Nat.choose q j : ℝ) *
                    (|iterD i j f w| * |iterD (p - i) (q - j) g w|) := by ring
              _ ≤ (Nat.choose p i : ℝ) * (Nat.choose q j : ℝ) *
                    (M₀ ^ (i + j) * (72 * K * M₀ ^ ((p - i) + (q - j)) * (((p - i) + (q - j)).factorial : ℝ))) :=
                  mul_le_mul_of_nonneg_left hmul (by positivity)
              _ = (Nat.choose p i : ℝ) * (Nat.choose q j : ℝ) *
                    (72 * K * (M₀ ^ (i + j) * M₀ ^ ((p - i) + (q - j))) * (((p - i) + (q - j)).factorial : ℝ)) := by ring
              _ ≤ (Nat.choose p i : ℝ) * (Nat.choose q j : ℝ) *
                    (72 * K * M₀ ^ (p + q) * ((p + q).factorial : ℝ)) := by rw [hpow]; gcongr
      _ = (∑ i ∈ Finset.range (p + 1), (Nat.choose p i : ℝ)) *
          (∑ j ∈ Finset.range (q + 1), (Nat.choose q j : ℝ)) *
          (72 * K * M₀ ^ (p + q) * ((p + q).factorial : ℝ)) := by
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
      _ = (2 : ℝ) ^ p * (2 : ℝ) ^ q * (72 * K * M₀ ^ (p + q) * ((p + q).factorial : ℝ)) := by
            have hp2 : ∑ i ∈ Finset.range (p + 1), (Nat.choose p i : ℝ) = (2 : ℝ) ^ p := by
              exact_mod_cast Nat.sum_range_choose p
            have hq2 : ∑ j ∈ Finset.range (q + 1), (Nat.choose q j : ℝ) = (2 : ℝ) ^ q := by
              exact_mod_cast Nat.sum_range_choose q
            rw [hp2, hq2]
      _ = 72 * K * (2 * M₀) ^ (p + q) * ((p + q).factorial : ℝ) := by rw [mul_pow, pow_add]; ring
  have hshift_eq : ∀ y : ℂ, u (z₀ + y) = Complex.exp (Complex.I * (φ y : ℂ)) * magTrans z₀ u y := fun y => by
    unfold magTrans; dsimp [φ]; rw [← mul_assoc, ← Complex.exp_add]
    have : Complex.I * (((z₀.re * y.im - z₀.im * y.re) / 2 : ℝ) : ℂ) +
        -Complex.I * (((z₀.re * y.im - z₀.im * y.re) / 2 : ℝ) : ℂ) = 0 := by ring
    rw [this, Complex.exp_zero, one_mul]
  have hφ_cd : ContDiff ℝ sm φ :=
    ((contDiff_const.mul Complex.imCLM.contDiff).sub
      (contDiff_const.mul Complex.reCLM.contDiff)).div_const 2
  have hcos_cd : ContDiff ℝ sm (fun w => Real.cos (φ w)) :=
    (Real.contDiff_cos.of_le smTop_le_top).comp hφ_cd
  have hsin_cd : ContDiff ℝ sm (fun w => Real.sin (φ w)) :=
    (Real.contDiff_sin.of_le smTop_le_top).comp hφ_cd
  have hvr_bd : ∀ a b : ℕ, ∀ w ∈ Metric.ball (0 : ℂ) 1,
      |iterD a b vr w| ≤ 72 * K * M₀ ^ (a + b) * ((a + b).factorial : ℝ) := fun a b w hw =>
    (hsob_pt vr hvr (fun m r hr c d h => (hbd m r hr c d h).1) a b w hw).trans <| by
      have : (8 * A) ^ (a + b) ≤ M₀ ^ (a + b) := pow_le_pow_left₀ (by positivity) (le_max_left _ _) _
      gcongr
  have hvi_bd : ∀ a b : ℕ, ∀ w ∈ Metric.ball (0 : ℂ) 1,
      |iterD a b vi w| ≤ 72 * K * M₀ ^ (a + b) * ((a + b).factorial : ℝ) := fun a b w hw =>
    (hsob_pt vi hvi (fun m r hr c d h => (hbd m r hr c d h).2) a b w hw).trans <| by
      have : (8 * A) ^ (a + b) ≤ M₀ ^ (a + b) := pow_le_pow_left₀ (by positivity) (le_max_left _ _) _
      gcongr
  have hcos_M : ∀ a b : ℕ, ∀ w ∈ Metric.ball (0 : ℂ) 1,
      |iterD a b (fun y => Real.cos (φ y)) w| ≤ M₀ ^ (a + b) := fun a b w _ =>
    (hcos_bd a b w).trans (pow_le_pow_left₀ (by positivity) (le_max_right _ _) _)
  have hsin_M : ∀ a b : ℕ, ∀ w ∈ Metric.ball (0 : ℂ) 1,
      |iterD a b (fun y => Real.sin (φ y)) w| ≤ M₀ ^ (a + b) := fun a b w _ =>
    (hsin_bd a b w).trans (pow_le_pow_left₀ (by positivity) (le_max_right _ _) _)
  have hshift_iter : ∀ (f : ℂ → ℝ) (hf : ContDiff ℝ sm f) (p q : ℕ) (y : ℂ),
      iterD p q (fun w => f (z₀ + w)) y = iterD p q f (z₀ + y) := fun f hf p q y => by
    induction p generalizing q y with
    | zero =>
      induction q generalizing y with
      | zero => rfl
      | succ q ih =>
        change dy (iterD 0 q (fun w => f (z₀ + w))) y = dy (iterD 0 q f) (z₀ + y)
        rw [funext ih]; unfold dy; simp only [add_assoc]
    | succ p ih =>
      change dx (iterD p q (fun w => f (z₀ + w))) y = dx (iterD p q f) (z₀ + y)
      rw [funext (fun w => ih q w)]; unfold dx; simp only [add_assoc]
  have hur_sh : (fun y => (u (z₀ + y)).re) =
      fun y => Real.cos (φ y) * vr y - Real.sin (φ y) * vi y := funext fun y => by
    rw [hshift_eq y, Complex.mul_re]
    have h1 : (Complex.exp (Complex.I * (φ y : ℂ))).re = Real.cos (φ y) := by
      rw [mul_comm, Complex.exp_mul_I, Complex.add_re, Complex.cos_ofReal_re,
          Complex.mul_re, Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im]
      ring
    have h2 : (Complex.exp (Complex.I * (φ y : ℂ))).im = Real.sin (φ y) := by
      rw [mul_comm, Complex.exp_mul_I, Complex.add_im, Complex.cos_ofReal_im,
          Complex.mul_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im]
      ring
    rw [h1, h2]
  have hui_sh : (fun y => (u (z₀ + y)).im) =
      fun y => Real.sin (φ y) * vr y + Real.cos (φ y) * vi y := funext fun y => by
    rw [hshift_eq y, Complex.mul_im]
    have h1 : (Complex.exp (Complex.I * (φ y : ℂ))).re = Real.cos (φ y) := by
      rw [mul_comm, Complex.exp_mul_I, Complex.add_re, Complex.cos_ofReal_re,
          Complex.mul_re, Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im]
      ring
    have h2 : (Complex.exp (Complex.I * (φ y : ℂ))).im = Real.sin (φ y) := by
      rw [mul_comm, Complex.exp_mul_I, Complex.add_im, Complex.cos_ofReal_im,
          Complex.mul_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im]
      ring
    rw [h1, h2]; ring
  have hM0_pos : 0 < M₀ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  refine ⟨⟨1, 144 * K, 2 * M₀, one_pos, by positivity, by positivity, fun p q w hw => ?_⟩,
          ⟨1, 144 * K, 2 * M₀, one_pos, by positivity, by positivity, fun p q w hw => ?_⟩⟩
  · have hy : w - z₀ ∈ Metric.ball (0 : ℂ) 1 := by
      simpa [Metric.mem_ball, dist_eq_norm] using hw
    rw [show w = z₀ + (w - z₀) by ring,
        ← hshift_iter (fun z => (u z).re) (Complex.reCLM.contDiff.comp hgl.1) p q (w - z₀),
        hur_sh, iterD_sub p q (hcos_cd.mul hvr) (hsin_cd.mul hvi)]
    have h1 := hprod_bd _ _ hcos_cd hvr hcos_M hvr_bd p q (w - z₀) hy
    have h2 := hprod_bd _ _ hsin_cd hvi hsin_M hvi_bd p q (w - z₀) hy
    exact (abs_sub _ _).trans (by linarith)
  · have hy : w - z₀ ∈ Metric.ball (0 : ℂ) 1 := by
      simpa [Metric.mem_ball, dist_eq_norm] using hw
    rw [show w = z₀ + (w - z₀) by ring,
        ← hshift_iter (fun z => (u z).im) (Complex.imCLM.contDiff.comp hgl.1) p q (w - z₀),
        hui_sh, iterD_add p q (hsin_cd.mul hvr) (hcos_cd.mul hvi)]
    have h1 := hprod_bd _ _ hsin_cd hvr hsin_M hvr_bd p q (w - z₀) hy
    have h2 := hprod_bd _ _ hcos_cd hvi hcos_M hvi_bd p q (w - z₀) hy
    exact (abs_add_le _ _).trans (by linarith)

/-- 1D directional derivatives of a smooth function in terms of `iterD`. -/
lemma iteratedDeriv_line_eq {f : ℂ → ℝ} (hf : ContDiff ℝ sm f) (z₀ v : ℂ) (n : ℕ) :
    ∀ t : ℝ, iteratedDeriv n (fun s : ℝ => f (z₀ + (s : ℂ) * v)) t =
      ∑ p ∈ Finset.range (n + 1),
        (Nat.choose n p : ℝ) * v.re ^ p * v.im ^ (n - p) *
        iterD p (n - p) f (z₀ + (t : ℂ) * v) := by
  induction n with
  | zero => intro t; simp [iterD]
  | succ n ih =>
    intro t
    rw [iteratedDeriv_succ, funext ih]
    have hd_line : ∀ g : ℂ → ℝ, ContDiff ℝ sm g →
        HasDerivAt (fun s : ℝ => g (z₀ + (s : ℂ) * v))
          (v.re * dx g (z₀ + (t : ℂ) * v) + v.im * dy g (z₀ + (t : ℂ) * v)) t := fun g hg => by
      have hg_lin : HasDerivAt (fun s : ℝ => z₀ + (s : ℂ) * v) v t := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const v).const_add z₀
      have hfd := HasFDerivAt.comp_hasDerivAt t (diff_of_sm hg _).hasFDerivAt hg_lin
      have hv_decomp : v = (v.re : ℝ) • (1 : ℂ) + (v.im : ℝ) • Complex.I := by
        apply Complex.ext <;> simp
      have hval : fderiv ℝ g (z₀ + (t : ℂ) * v) v =
          v.re * dx g (z₀ + (t : ℂ) * v) + v.im * dy g (z₀ + (t : ℂ) * v) := by
        calc fderiv ℝ g (z₀ + (t : ℂ) * v) v
            = fderiv ℝ g (z₀ + (t : ℂ) * v) ((v.re : ℝ) • (1 : ℂ) + (v.im : ℝ) • Complex.I) := by
                congr 1
          _ = v.re * dx g (z₀ + (t : ℂ) * v) + v.im * dy g (z₀ + (t : ℂ) * v) := by
                rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
                    dx_eq_fderiv (diff_of_sm hg _), dy_eq_fderiv (diff_of_sm hg _)]
      rw [hval] at hfd; exact hfd
    have hsum_d : HasDerivAt (fun s : ℝ => ∑ p ∈ Finset.range (n + 1),
        (Nat.choose n p : ℝ) * v.re ^ p * v.im ^ (n - p) *
        iterD p (n - p) f (z₀ + (s : ℂ) * v))
        (∑ p ∈ Finset.range (n + 1),
        (Nat.choose n p : ℝ) * v.re ^ p * v.im ^ (n - p) *
        (v.re * iterD (p + 1) (n - p) f (z₀ + (t : ℂ) * v) +
         v.im * iterD p (n - p + 1) f (z₀ + (t : ℂ) * v))) t := by
      refine HasDerivAt.fun_sum fun p _ => ?_
      have := (hd_line (iterD p (n - p) f) (contDiff_iterD p (n - p) hf)).const_mul
        ((Nat.choose n p : ℝ) * v.re ^ p * v.im ^ (n - p))
      rw [show dx (iterD p (n - p) f) = iterD (p + 1) (n - p) f from rfl,
          iterD_dy_comm p (n - p) hf] at this
      exact this
    rw [hsum_d.deriv]
    simp_rw [mul_add, Finset.sum_add_distrib]
    rw [Finset.sum_range_succ' (fun p => (Nat.choose (n + 1) p : ℝ) * v.re ^ p * v.im ^ (n + 1 - p) *
        iterD p (n + 1 - p) f (z₀ + (t : ℂ) * v)) (n + 1)]
    rw [Finset.sum_range_succ' (fun p => (Nat.choose n p : ℝ) * v.re ^ p * v.im ^ (n - p) *
        (v.im * iterD p (n - p + 1) f (z₀ + (t : ℂ) * v))) n]
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, mul_one, Nat.sub_zero]
    have h1 : ∑ p ∈ Finset.range n,
        (Nat.choose n (p + 1) : ℝ) * v.re ^ (p + 1) * v.im ^ (n - (p + 1)) *
        (v.im * iterD (p + 1) (n - (p + 1) + 1) f (z₀ + (t : ℂ) * v)) +
        ∑ p ∈ Finset.range (n + 1),
        (Nat.choose n p : ℝ) * v.re ^ p * v.im ^ (n - p) *
        (v.re * iterD (p + 1) (n - p) f (z₀ + (t : ℂ) * v)) =
        ∑ p ∈ Finset.range (n + 1),
        (Nat.choose (n + 1) (p + 1) : ℝ) * v.re ^ (p + 1) * v.im ^ (n + 1 - (p + 1)) *
        iterD (p + 1) (n + 1 - (p + 1)) f (z₀ + (t : ℂ) * v) := by
      rw [Finset.sum_range_succ (fun p => (Nat.choose n p : ℝ) * v.re ^ p * v.im ^ (n - p) *
          (v.re * iterD (p + 1) (n - p) f (z₀ + (t : ℂ) * v))) n,
          Finset.sum_range_succ (fun p => (Nat.choose (n + 1) (p + 1) : ℝ) * v.re ^ (p + 1) *
          v.im ^ (n + 1 - (p + 1)) * iterD (p + 1) (n + 1 - (p + 1)) f (z₀ + (t : ℂ) * v)) n]
      simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one]
      have hlast : v.re ^ n * (v.re * iterD (n + 1) 0 f (z₀ + (t : ℂ) * v)) =
          v.re ^ (n + 1) * iterD (n + 1) 0 f (z₀ + (t : ℂ) * v) := by rw [pow_succ]; ring
      rw [hlast, ← add_assoc, ← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun p hp => ?_
      have hlt : p < n := Finset.mem_range.mp hp
      have him_p : v.im ^ (n - (p + 1)) * v.im = v.im ^ (n - p) := by
        rw [← pow_succ]; congr 1; omega
      have hre_p : v.re ^ p * v.re = v.re ^ (p + 1) := by rw [← pow_succ]
      rw [show n - (p + 1) + 1 = n - p by omega, show n + 1 - (p + 1) = n - p by omega,
          Nat.choose_succ_succ n p]
      push_cast
      linear_combination
        (Nat.choose n (p + 1) : ℝ) * v.re ^ (p + 1) * iterD (p + 1) (n - p) f (z₀ + (t : ℂ) * v) * him_p +
        (Nat.choose n p : ℝ) * v.im ^ (n - p) * iterD (p + 1) (n - p) f (z₀ + (t : ℂ) * v) * hre_p
    have h0 : v.im ^ n * (v.im * iterD 0 (n + 1) f (z₀ + (t : ℂ) * v)) =
        v.im ^ (n + 1) * iterD 0 (n + 1) f (z₀ + (t : ℂ) * v) := by rw [pow_succ]; ring
    linarith

/-- If all derivatives of a real-analytic function vanish at `z₀`, it vanishes on a ball around `z₀`. -/
lemma eq_zero_ball_of_isRealAnalyticAt2D {f : ℂ → ℝ} (hf : ContDiff ℝ sm f) {z₀ : ℂ}
    (ha : IsRealAnalyticAt2D f z₀) (hzero : ∀ p q : ℕ, iterD p q f z₀ = 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ w ∈ Metric.ball z₀ ρ, f w = 0 := by
  obtain ⟨r, C, M, hr, hC, hM, hbd⟩ := ha
  set ρ := min r (1 / (4 * M))
  refine ⟨ρ, lt_min hr (by positivity), fun w hw => ?_⟩
  set v := w - z₀
  have hv_lt : ‖v‖ < ρ := by simpa [Metric.mem_ball, dist_eq_norm, v] using hw
  have hv_re : |v.re| ≤ ρ := (Complex.abs_re_le_norm v).trans hv_lt.le
  have hv_im : |v.im| ≤ ρ := (Complex.abs_im_le_norm v).trans hv_lt.le
  let g : ℝ → ℝ := fun t => f (z₀ + (t : ℂ) * v)
  have hg_cd : ∀ n : ℕ, ContDiff ℝ n g := fun n =>
    (hf.of_le (show (n : WithTop ℕ∞) ≤ sm from WithTop.coe_le_coe.mpr le_top)).comp
      (contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const))
  have hg_zero : ∀ n : ℕ, iteratedDeriv n g 0 = 0 := fun n => by
    rw [iteratedDeriv_line_eq hf z₀ v n 0]
    exact Finset.sum_eq_zero fun p _ => by simp [hzero]
  have hg_bd : ∀ n : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |iteratedDeriv n g t| ≤ C * (2 * M * ρ) ^ n * (n.factorial : ℝ) := fun n t ht => by
    rw [iteratedDeriv_line_eq hf z₀ v n t]
    have ht_ball : z₀ + (t : ℂ) * v ∈ Metric.ball z₀ r := by
      rw [Metric.mem_ball, dist_eq_norm, show z₀ + (t : ℂ) * v - z₀ = (t : ℂ) * v by ring,
          norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
      have : t * ‖v‖ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg v)
      linarith [min_le_left r (1 / (4 * M))]
    calc _ ≤ ∑ p ∈ Finset.range (n + 1),
              (Nat.choose n p : ℝ) * |v.re| ^ p * |v.im| ^ (n - p) *
              |iterD p (n - p) f (z₀ + (t : ℂ) * v)| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
            simp only [abs_mul, abs_pow, Nat.abs_cast, le_rfl]
      _ ≤ ∑ p ∈ Finset.range (n + 1),
              (Nat.choose n p : ℝ) * ρ ^ n * (C * M ^ n * (n.factorial : ℝ)) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hpn : p ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
            have h1 := pow_le_pow_left₀ (abs_nonneg _) hv_re p
            have h2 := pow_le_pow_left₀ (abs_nonneg _) hv_im (n - p)
            have h3 := hbd p (n - p) _ ht_ball
            rw [Nat.add_sub_cancel' hpn] at h3
            have h12 : |v.re| ^ p * |v.im| ^ (n - p) ≤ ρ ^ n :=
              (mul_le_mul h1 h2 (by positivity) (by positivity)).trans_eq
                (by rw [← pow_add, Nat.add_sub_cancel' hpn])
            calc _ = (Nat.choose n p : ℝ) * (|v.re| ^ p * |v.im| ^ (n - p)) *
                    |iterD p (n - p) f (z₀ + (t : ℂ) * v)| := by ring
              _ ≤ (Nat.choose n p : ℝ) * ρ ^ n * (C * M ^ n * (n.factorial : ℝ)) := by gcongr
      _ = (∑ p ∈ Finset.range (n + 1), (Nat.choose n p : ℝ)) *
          (C * (M * ρ) ^ n * (n.factorial : ℝ)) := by rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ = C * (2 * M * ρ) ^ n * (n.factorial : ℝ) := by
            have h2 : ∑ p ∈ Finset.range (n + 1), (Nat.choose n p : ℝ) = (2 : ℝ) ^ n := by
              exact_mod_cast Nat.sum_range_choose n
            rw [h2]; ring
  have h1 : ∀ n : ℕ, |g 1| ≤ C * (1 / 2 : ℝ) ^ n := fun n => by
    have hrem := taylor_mean_remainder_lagrange (f := g) (x₀ := 0) (x := 1) (n := n)
      (by norm_num) (by rw [Set.uIcc_of_le zero_le_one]; exact (hg_cd n).contDiffOn)
      (by
        rw [Set.uIcc_of_le zero_le_one, Set.uIoo_of_le zero_le_one]
        exact ((hg_cd (n + 1)).contDiffOn.differentiableOn_iteratedDerivWithin
          (by exact_mod_cast Nat.lt_succ_self n) (uniqueDiffOn_Icc zero_lt_one)).mono Set.Ioo_subset_Icc_self)
    obtain ⟨ξ, hξ, hξ_eq⟩ := hrem
    rw [Set.uIoo_of_le zero_le_one] at hξ
    rw [Set.uIcc_of_le zero_le_one] at hξ_eq
    have hξ_der : iteratedDerivWithin (n + 1) g (Set.Icc 0 1) ξ = iteratedDeriv (n + 1) g ξ :=
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
        (hg_cd (n + 1)).contDiffAt ⟨hξ.1.le, hξ.2.le⟩
    rw [hξ_der] at hξ_eq
    have hpoly : taylorWithinEval g n (Set.Icc 0 1) 0 1 = 0 := by
      rw [taylor_within_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      have heq : iteratedDerivWithin k g (Set.Icc 0 1) 0 = iteratedDeriv k g 0 :=
        iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
          (hg_cd k).contDiffAt (by norm_num)
      rw [heq, hg_zero k]; simp
    have hsub : g 1 = iteratedDeriv (n + 1) g ξ / ((n + 1).factorial : ℝ) := by
      rw [hpoly, sub_zero] at hξ_eq; simpa using hξ_eq
    have hfac_pos : (0 : ℝ) < ((n + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (n + 1)
    rw [hsub, abs_div, abs_of_pos hfac_pos]
    have h2mρ : 2 * M * ρ ≤ 1 / 2 := by
      have : ρ ≤ 1 / (4 * M) := min_le_right _ _
      have := (le_div_iff₀ (by positivity : 0 < 4 * M)).mp this
      linarith
    calc |iteratedDeriv (n + 1) g ξ| / ((n + 1).factorial : ℝ)
        ≤ C * (2 * M * ρ) ^ (n + 1) * ((n + 1).factorial : ℝ) / ((n + 1).factorial : ℝ) :=
          div_le_div_of_nonneg_right (hg_bd (n + 1) ξ ⟨hξ.1.le, hξ.2.le⟩) (by positivity)
      _ = C * (2 * M * ρ) ^ (n + 1) := mul_div_cancel_right₀ _ (by positivity)
      _ ≤ C * (1 / 2 : ℝ) ^ (n + 1) := by gcongr
      _ ≤ C * (1 / 2 : ℝ) ^ n := by
          have : (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2 : ℝ) ^ n := by rw [pow_succ]; linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n by positivity]
          nlinarith
  have hg1 : g 1 = 0 := by
    by_contra hne
    have hpos : 0 < |g 1| := abs_pos.mpr hne
    have htend : Tendsto (fun n : ℕ => C * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul C
    exact not_lt.mpr (ge_of_tendsto htend (Eventually.of_forall h1)) hpos
  simpa [g, v] using hg1

/-- 2D identity theorem for globally real-analytic functions on `ℂ`. -/
theorem eq_zero_of_isRealAnalytic2D_open {f : ℂ → ℝ} (hf : ContDiff ℝ sm f)
    (ha : ∀ z : ℂ, IsRealAnalyticAt2D f z)
    {U : Set ℂ} (hUo : IsOpen U) (hUne : U.Nonempty) (hz : ∀ z ∈ U, f z = 0) :
    ∀ z : ℂ, f z = 0 := by
  let S : Set ℂ := {z : ℂ | ∀ p q : ℕ, iterD p q f z = 0}
  have hS_closed : IsClosed S := by
    have : S = ⋂ p : ℕ, ⋂ q : ℕ, {z : ℂ | iterD p q f z = 0} := by
      ext z; simp [S]
    rw [this]
    exact isClosed_iInter fun p => isClosed_iInter fun q =>
      isClosed_eq (cont_of_sm (contDiff_iterD p q hf)) continuous_const
  have hS_open : IsOpen S := by
    rw [Metric.isOpen_iff]
    intro z hzS
    obtain ⟨ρ, hρ, hball⟩ := eq_zero_ball_of_isRealAnalyticAt2D hf (ha z) hzS
    refine ⟨ρ, hρ, fun w hw p q => ?_⟩
    have hiter_eq : ∀ a b : ℕ, ∀ u ∈ Metric.ball z ρ, iterD a b f u = 0 := by
      intro a b; induction a generalizing b with
      | zero =>
        induction b with
        | zero => exact hball
        | succ b ih => exact fun u hu => dy_eq_zero_of_zero_outside Metric.isOpen_ball ih hu
      | succ a ih => exact fun u hu => dx_eq_zero_of_zero_outside Metric.isOpen_ball (ih b) hu
    exact hiter_eq p q w hw
  have hS_ne : S.Nonempty := by
    obtain ⟨z₀, hz₀⟩ := hUne
    refine ⟨z₀, ?_⟩
    have hiter_eq : ∀ a b : ℕ, ∀ u ∈ U, iterD a b f u = 0 := by
      intro a b; induction a generalizing b with
      | zero =>
        induction b with
        | zero => exact hz
        | succ b ih => exact fun u hu => dy_eq_zero_of_zero_outside hUo ih hu
      | succ a ih => exact fun u hu => dx_eq_zero_of_zero_outside hUo (ih b) hu
    exact fun p q => hiter_eq p q z₀ hz₀
  have hS_univ : S = Set.univ :=
    IsClopen.eq_univ ⟨hS_closed, hS_open⟩ hS_ne
  intro z
  have hzS : z ∈ S := by rw [hS_univ]; trivial
  exact hzS 0 0

end GeoMV1
