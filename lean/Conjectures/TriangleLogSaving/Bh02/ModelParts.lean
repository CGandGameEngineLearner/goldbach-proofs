import Conjectures.TriangleLogSaving.Bh02.ModelHelpers

noncomputable section
namespace Bh02Proof
open Complex Filter Topology MeasureTheory Set Finset

def f0H (X y : ℝ) (M₀ : ℕ) (s : ℂ) : ℂ :=
  (∑ m ∈ Finset.Icc 1 M₀,
    if s = 0 then (Real.log (X / ((m : ℝ) * y)) : ℂ)
    else (((X / (m : ℝ) : ℝ) : ℂ) ^ s - (y : ℂ) ^ s) / s) +
  (X : ℂ) * (y : ℂ) ^ (s - 1) / (s - 1)

def f0f (β X y : ℝ) (M₀ : ℕ) (s : ℂ) : ℂ :=
  invZeta (s + 1 - (β : ℂ)) * f0H X y M₀ s


lemma norm_add_three_le (a b c : ℂ) : ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := by
  linarith only [norm_add_le (a + b) c, norm_add_le a b]

lemma norm_add_four_le (a b c d : ℂ) : ‖a + b + c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by
  linarith only [norm_add_le (a + b + c) d, norm_add_three_le a b c]

private lemma f0_I2_cont_L2 (hRH : RiemannHypothesis) {β : ℝ} (hβ1 : β < 1 / 2) :
    Continuous fun t : ℝ => LSeries (fun k => (g0 β k : ℂ)) ((2 : ℂ) + (t : ℂ) * I) := by
  have hre_gt : ∀ t : ℝ, 1 < (((2 : ℂ) + (t : ℂ) * I) + 1 - (β : ℂ)).re := fun t => by
    have : (((2 : ℂ) + (t : ℂ) * I) + 1 - (β : ℂ)).re = 3 - β := by
      simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.re_ofNat]; ring
    linarith only [this, hβ1]
  have h : (fun t : ℝ => LSeries (fun k => (g0 β k : ℂ)) ((2 : ℂ) + (t : ℂ) * I)) =
      fun t : ℝ => invZeta (((2 : ℂ) + (t : ℂ) * I) + 1 - (β : ℂ)) :=
    funext fun t => by
      rw [LSeries_g0 (by
        have : ((2 : ℂ) + (t : ℂ) * I).re = 2 := by
          simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im, Complex.re_ofNat]; ring
        linarith only [this, hβ1]),
        invZeta_eq_inv (fun heq => by
          have := congrArg Complex.re heq; rw [Complex.one_re] at this; linarith only [this, hre_gt t])]
  rw [h]; exact continuous_iff_continuousAt.mpr fun t =>
    (invZeta_differentiableAt hRH (by linarith only [hre_gt t])).continuousAt.comp
      (((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).add continuous_const).sub
        continuous_const).continuousAt

private lemma f0_I2_cont_L1 (hRH : RiemannHypothesis) {β : ℝ} (hβ1 : β < 1 / 2) :
    Continuous fun t : ℝ =>
      LSeries (fun k => ((g0 β k / (k : ℝ) : ℝ) : ℂ)) ((1 : ℂ) + (t : ℂ) * I) := by
  have h : (fun t : ℝ => LSeries (fun k => ((g0 β k / (k : ℝ) : ℝ) : ℂ)) ((1 : ℂ) + (t : ℂ) * I)) =
      fun t : ℝ => invZeta (((2 : ℂ) + (t : ℂ) * I) + 1 - (β : ℂ)) :=
    funext fun t => by
      rw [LSeries_g0_div (by simp; linarith), invZeta_eq_inv (fun h => by
        have := congrArg Complex.re h; simp at this; linarith)]
      congr 2; ring
  rw [h]; exact continuous_iff_continuousAt.mpr fun t =>
    (invZeta_differentiableAt hRH (by simp; linarith)).continuousAt.comp
      (((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).add continuous_const).sub
        continuous_const).continuousAt

private lemma f0_I2_pt {β X y : ℝ} {M₀ : ℕ} (hβ1 : β < 1 / 2) (t : ℝ) :
    f0f β X y M₀ ((2 : ℂ) + (t : ℂ) * I) =
      (∑ m ∈ Finset.Icc 1 M₀,
        (LSeries (fun k => (g0 β k : ℂ)) ((2 : ℂ) + (t : ℂ) * I) *
          ((X / (m : ℝ) : ℝ) : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I) / ((2 : ℂ) + (t : ℂ) * I) -
         LSeries (fun k => (g0 β k : ℂ)) ((2 : ℂ) + (t : ℂ) * I) *
          (y : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I) / ((2 : ℂ) + (t : ℂ) * I))) +
      (X : ℂ) * (LSeries (fun k => ((g0 β k / (k : ℝ) : ℝ) : ℂ)) ((1 : ℂ) + (t : ℂ) * I) *
        (y : ℂ) ^ ((1 : ℂ) + (t : ℂ) * I) / ((1 : ℂ) + (t : ℂ) * I)) := by
  set s : ℂ := (2 : ℂ) + (t : ℂ) * I
  have hs0 : s ≠ 0 := fun h => by have := congrArg Complex.re h; simp [s] at this
  have hs1 : s - 1 = (1 : ℂ) + (t : ℂ) * I := by dsimp only [s]; ring
  have hL2 : invZeta (s + 1 - (β : ℂ)) = LSeries (fun k => (g0 β k : ℂ)) s := by
    rw [LSeries_g0 (by simp [s]; linarith), invZeta_eq_inv (fun h => by
      have := congrArg Complex.re h; simp [s] at this; linarith)]
  have hL1 : invZeta (s + 1 - (β : ℂ)) =
      LSeries (fun k => ((g0 β k / (k : ℝ) : ℝ) : ℂ)) ((1 : ℂ) + (t : ℂ) * I) := by
    rw [LSeries_g0_div (by simp; linarith), invZeta_eq_inv (fun h => by
      have := congrArg Complex.re h; simp [s] at this; linarith)]
    congr 2; dsimp only [s]; ring
  dsimp only [f0f, f0H]
  rw [mul_add, Finset.mul_sum]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [ite_eq_right hs0, hL2]; ring
  · rw [hL1, hs1]; ring

private lemma f0_I2_hci_m (hRH : RiemannHypothesis) {β X : ℝ} {M₀ : ℕ} {T : ℝ}
    (hβ1 : β < 1 / 2) (hX_pos : 0 < X) (m : ℕ) (hm : m ∈ Finset.Icc 1 M₀) :
    IntervalIntegrable (fun t : ℝ =>
      LSeries (fun k => (g0 β k : ℂ)) ((2 : ℂ) + (t : ℂ) * I) *
        ((X / (m : ℝ) : ℝ) : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I) / ((2 : ℂ) + (t : ℂ) * I))
      volume (-T) T := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (Finset.mem_Icc.mp hm).1
  have hcont_L2 := f0_I2_cont_L2 hRH hβ1
  have hcont_cpow : Continuous fun t : ℝ => ((X / (m : ℝ) : ℝ) : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I) := by
    have : (fun t : ℝ => ((X / (m : ℝ) : ℝ) : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I)) =
        fun t : ℝ => Complex.exp (Complex.log ((X / (m : ℝ) : ℝ) : ℂ) * ((2 : ℂ) + (t : ℂ) * I)) :=
      funext fun t => Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (div_pos hX_pos hm0).ne') _
    rw [this]; exact Complex.continuous_exp.comp
      (continuous_const.mul (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)))
  have hcont_inv2 : Continuous fun t : ℝ => ((2 : ℂ) + (t : ℂ) * I)⁻¹ :=
    (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).inv₀ fun t h => by
      have := congrArg Complex.re h; norm_num at this
  simp_rw [div_eq_mul_inv]
  exact ((hcont_L2.mul hcont_cpow).mul hcont_inv2).intervalIntegrable _ _

private lemma f0_I2_hci_y (hRH : RiemannHypothesis) {β y T : ℝ}
    (hβ1 : β < 1 / 2) (hy_pos : 0 < y) :
    IntervalIntegrable (fun t : ℝ =>
      LSeries (fun k => (g0 β k : ℂ)) ((2 : ℂ) + (t : ℂ) * I) *
        (y : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I) / ((2 : ℂ) + (t : ℂ) * I))
      volume (-T) T := by
  have hcont_L2 := f0_I2_cont_L2 hRH hβ1
  have hcont_cpow : Continuous fun t : ℝ => (y : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I) := by
    have : (fun t : ℝ => (y : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I)) =
        fun t : ℝ => Complex.exp (Complex.log (y : ℂ) * ((2 : ℂ) + (t : ℂ) * I)) :=
      funext fun t => Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy_pos.ne') _
    rw [this]; exact Complex.continuous_exp.comp
      (continuous_const.mul (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)))
  have hcont_inv2 : Continuous fun t : ℝ => ((2 : ℂ) + (t : ℂ) * I)⁻¹ :=
    (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).inv₀ fun t h => by
      have := congrArg Complex.re h; norm_num at this
  simp_rw [div_eq_mul_inv]
  exact ((hcont_L2.mul hcont_cpow).mul hcont_inv2).intervalIntegrable _ _

private lemma f0_I2_hci_x (hRH : RiemannHypothesis) {β X y T : ℝ}
    (hβ1 : β < 1 / 2) (hy_pos : 0 < y) :
    IntervalIntegrable (fun t : ℝ =>
      (X : ℂ) * (LSeries (fun k => ((g0 β k / (k : ℝ) : ℝ) : ℂ)) ((1 : ℂ) + (t : ℂ) * I) *
        (y : ℂ) ^ ((1 : ℂ) + (t : ℂ) * I) / ((1 : ℂ) + (t : ℂ) * I)))
      volume (-T) T := by
  have hcont_L1 := f0_I2_cont_L1 hRH hβ1
  have hcont_cpow : Continuous fun t : ℝ => (y : ℂ) ^ ((1 : ℂ) + (t : ℂ) * I) := by
    have : (fun t : ℝ => (y : ℂ) ^ ((1 : ℂ) + (t : ℂ) * I)) =
        fun t : ℝ => Complex.exp (Complex.log (y : ℂ) * ((1 : ℂ) + (t : ℂ) * I)) :=
      funext fun t => Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy_pos.ne') _
    rw [this]; exact Complex.continuous_exp.comp
      (continuous_const.mul (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)))
  have hcont_inv1 : Continuous fun t : ℝ => ((1 : ℂ) + (t : ℂ) * I)⁻¹ :=
    (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).inv₀ fun t h => by
      have := congrArg Complex.re h; norm_num at this
  simp_rw [div_eq_mul_inv]
  exact (continuous_const.mul ((hcont_L1.mul hcont_cpow).mul hcont_inv1)).intervalIntegrable _ _

private lemma int_sum_sub_eq {T : ℝ} {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℂ) (G H : ℝ → ℂ)
    (hF : ∀ i ∈ s, IntervalIntegrable (F i) volume (-T) T)
    (hG : IntervalIntegrable G volume (-T) T)
    (hH : IntervalIntegrable H volume (-T) T) (c : ℂ) :
    c * (∫ t in (-T)..T, (∑ i ∈ s, (F i t - G t)) + H t) =
      (∑ i ∈ s, c * ∫ t in (-T)..T, F i t) -
      (s.card : ℂ) * (c * ∫ t in (-T)..T, G t) +
      c * ∫ t in (-T)..T, H t := by
  classical
  have hsum : (∫ t in (-T)..T, ∑ i ∈ s, (F i t - G t)) =
      (∑ i ∈ s, ∫ t in (-T)..T, F i t) - (s.card : ℂ) * ∫ t in (-T)..T, G t ∧
      IntervalIntegrable (fun t => ∑ i ∈ s, (F i t - G t)) volume (-T) T := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      obtain ⟨ih_eq, ih_int⟩ := ih fun i hi => hF i (Finset.mem_insert_of_mem hi)
      have ha_int := (hF a (Finset.mem_insert_self a s)).sub hG
      have heq : (fun t => ∑ i ∈ insert a s, (F i t - G t)) =
          fun t => (F a t - G t) + ∑ i ∈ s, (F i t - G t) := funext fun t => Finset.sum_insert ha
      refine ⟨?_, heq ▸ ha_int.add ih_int⟩
      rw [heq, intervalIntegral.integral_add ha_int ih_int,
        intervalIntegral.integral_sub (hF a (Finset.mem_insert_self a s)) hG,
        ih_eq, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
      push_cast; ring
  rw [intervalIntegral.integral_add hsum.2 hH, hsum.1, mul_add, mul_sub, Finset.mul_sum]
  ring

lemma f0_I2_eq (hRH : RiemannHypothesis) {β X y T : ℝ} {M₀ : ℕ}
    (_hβ0 : 0 < β) (hβ1 : β < 1 / 2) (hX_pos : 0 < X) (hy_pos : 0 < y) :
    (1 / (2 * (Real.pi : ℂ))) * ∫ t in (-T)..T, f0f β X y M₀ ((2 : ℂ) + (t : ℂ) * I) =
      (∑ m ∈ Finset.Icc 1 M₀,
        AnalyticNumberTheory.DirichletSeries.dirichletContourIntegral
          (fun k => (g0 β k : ℂ)) (X / (m : ℝ)) 2 T) -
      (M₀ : ℂ) * AnalyticNumberTheory.DirichletSeries.dirichletContourIntegral
          (fun k => (g0 β k : ℂ)) y 2 T +
      (X : ℂ) * AnalyticNumberTheory.DirichletSeries.dirichletContourIntegral
          (fun k => ((g0 β k / (k : ℝ) : ℝ) : ℂ)) y 1 T := by
  have h1 := int_sum_sub_eq (T := T) (Finset.Icc 1 M₀)
    (fun m t => LSeries (fun k => (g0 β k : ℂ)) ((2 : ℂ) + (t : ℂ) * I) *
      ((X / (m : ℝ) : ℝ) : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I) / ((2 : ℂ) + (t : ℂ) * I))
    (fun t => LSeries (fun k => (g0 β k : ℂ)) ((2 : ℂ) + (t : ℂ) * I) *
      (y : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I) / ((2 : ℂ) + (t : ℂ) * I))
    (fun t => (X : ℂ) * (LSeries (fun k => ((g0 β k / (k : ℝ) : ℝ) : ℂ)) ((1 : ℂ) + (t : ℂ) * I) *
      (y : ℂ) ^ ((1 : ℂ) + (t : ℂ) * I) / ((1 : ℂ) + (t : ℂ) * I)))
    (fun m hm => f0_I2_hci_m hRH hβ1 hX_pos m hm)
    (f0_I2_hci_y hRH hβ1 hy_pos)
    (f0_I2_hci_x hRH hβ1 hy_pos)
    (1 / (2 * (Real.pi : ℂ)))
  rw [intervalIntegral.integral_congr fun t _ => f0_I2_pt hβ1 t, h1, intervalIntegral.integral_const_mul]
  rw [show (Finset.Icc 1 M₀).card = M₀ by rw [Nat.card_Icc, Nat.add_sub_cancel]]
  dsimp only [AnalyticNumberTheory.DirichletSeries.dirichletContourIntegral]
  simp only [Complex.ofReal_ofNat, Complex.ofReal_one]
  ring

private lemma f0_per_m_pt {β : ℝ} {N M₀ m : ℕ}
    (hβ1 : β < 1 / 2)
    (hs_g2 : LSeriesSummable (fun k => (g0 β k : ℂ)) (2 : ℂ))
    (hg0_abs_le : ∀ n : ℕ, 1 ≤ n → |g0 β n| ≤ (n : ℝ) ^ (β - 1))
    (hN16 : 16 ≤ N) (hpilog2 : 1 ≤ Real.pi * Real.log 2)
    (hm : m ∈ Finset.Icc 1 M₀) :
    let X : ℝ := (N : ℝ) + 1 / 2
    let T : ℝ := X ^ 4
    let M_g2 : ℝ := ∑' n : ℕ, ‖LSeries.term (fun k => (g0 β k : ℂ)) (2 : ℂ) n‖
    ‖AnalyticNumberTheory.DirichletSeries.dirichletContourIntegral
        (fun k => (g0 β k : ℂ)) (X / (m : ℝ)) 2 T -
      ∑ d ∈ Finset.Icc 1 (N / m), (g0 β d : ℂ)‖ ≤
      (M_g2 + 12) * (X ^ 2 / T) := by
  intro X T M_g2
  have hM_g2_nn : 0 ≤ M_g2 := tsum_nonneg fun _ => norm_nonneg _
  have hX_ge : 16 ≤ X := by dsimp only [X]; linarith [show (16 : ℝ) ≤ N by exact_mod_cast hN16]
  have hX_pos : 0 < X := by linarith
  have hT_pos : 0 < T := by dsimp only [T]; positivity
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hfl_m : Nat.floor (X / (m : ℝ)) = N / m := by
    refine le_antisymm ?_ ?_
    · rw [Nat.le_div_iff_mul_le hm1]
      by_contra hlt; push Not at hlt
      have hge : ((N + 1 : ℕ) : ℝ) ≤ ((Nat.floor (X / (m : ℝ)) * m : ℕ) : ℝ) := by exact_mod_cast hlt
      have hle : (Nat.floor (X / (m : ℝ)) : ℝ) * (m : ℝ) ≤ X :=
        (le_div_iff₀ hm0).mp (Nat.floor_le (by positivity))
      push_cast at hge; dsimp only [X] at hle; linarith
    · rw [Nat.le_floor_iff (by positivity), le_div_iff₀ hm0]
      have : ((N / m * m : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.div_mul_le_self N m
      push_cast at this; dsimp only [X]; linarith
  have hdist : ∀ n : ℕ, 1 / (2 * (m : ℝ)) ≤ |X / (m : ℝ) - (n : ℝ)| := fun n => by
    have heq : X / (m : ℝ) - (n : ℝ) = ((2 * (N : ℤ) + 1 - 2 * (m : ℤ) * (n : ℤ) : ℤ) : ℝ) / (2 * (m : ℝ)) := by
      dsimp only [X]; push_cast; field_simp [hm0.ne']
    rw [heq, abs_div, abs_of_pos (by positivity : 0 < 2 * (m : ℝ))]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hne0 : (2 * (N : ℤ) + 1 - 2 * (m : ℤ) * (n : ℤ)) ≠ 0 := fun h => by
      have h1 : (2 * (N : ℤ) + 1 - 2 * ((m : ℤ) * (n : ℤ))) % 2 = 1 := by omega
      rw [mul_assoc] at h; rw [h] at h1; norm_num at h1
    exact_mod_cast Int.one_le_abs hne0
  have hne : ∀ n : ℕ, (n : ℝ) ≠ X / (m : ℝ) := fun n h => by
    have := hdist n; rw [h, sub_self, abs_zero] at this
    linarith [show (0 : ℝ) < 1 / (2 * (m : ℝ)) by positivity]
  have hp := AnalyticNumberTheory.DirichletSeries.perron_truncated_explicit
    (div_pos hX_pos hm0) (by norm_num : (0 : ℝ) < 2) hT_pos hs_g2
  rw [hfl_m] at hp
  have hhit0 : (∑ n ∈ Finset.Icc 1 ⌊2 * (X / (m : ℝ))⌋₊,
      if (n : ℝ) = X / (m : ℝ) then ‖(g0 β n : ℂ)‖ * (1 / 2 + 2 / (Real.pi * T)) else 0) = 0 :=
    Finset.sum_eq_zero fun n _ => ite_eq_right (hne n)
  rw [hhit0, add_zero] at hp
  have hterm1 : (X / (m : ℝ)) ^ (2 : ℝ) / (Real.pi * T * Real.log 2) * M_g2 ≤ M_g2 * (X ^ 2 / T) := by
    have hxm2 : (X / (m : ℝ)) ^ (2 : ℝ) ≤ X ^ 2 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact pow_le_pow_left₀ (by positivity) (div_le_self hX_pos.le (by exact_mod_cast hm1)) 2
    calc _ ≤ X ^ 2 / (1 * T) * M_g2 := by
          refine mul_le_mul_of_nonneg_right ?_ hM_g2_nn
          refine div_le_div₀ (by positivity) hxm2 (by positivity) ?_
          nlinarith [hpilog2]
      _ = M_g2 * (X ^ 2 / T) := by ring
  have hterm2 : (∑ n ∈ Finset.Icc 1 ⌊2 * (X / (m : ℝ))⌋₊,
      if X / (m : ℝ) / 2 ≤ (n : ℝ) ∧ (n : ℝ) ≠ X / (m : ℝ) then
        ‖(g0 β n : ℂ)‖ * ((2 : ℝ) ^ (2 : ℝ) * (2 * (X / (m : ℝ))) /
          (Real.pi * T * |X / (m : ℝ) - (n : ℝ)|))
      else 0) ≤ 12 * (X ^ 2 / T) := by
    have hle_pt : ∀ n ∈ Finset.Icc 1 ⌊2 * (X / (m : ℝ))⌋₊,
        (if X / (m : ℝ) / 2 ≤ (n : ℝ) ∧ (n : ℝ) ≠ X / (m : ℝ) then
          ‖(g0 β n : ℂ)‖ * ((2 : ℝ) ^ (2 : ℝ) * (2 * (X / (m : ℝ))) /
            (Real.pi * T * |X / (m : ℝ) - (n : ℝ)|))
        else 0) ≤ 6 * (m : ℝ) * (X / T) := fun n hn => by
      split_ifs
      · have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        have hgn : ‖(g0 β n : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_real, Real.norm_eq_abs]
          exact (hg0_abs_le n hn1).trans
            (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn1) (by linarith))
        have hden : 3 * T / (2 * (m : ℝ)) ≤ Real.pi * T * |X / (m : ℝ) - (n : ℝ)| := by
          calc 3 * T / (2 * (m : ℝ)) = 3 * T * (1 / (2 * (m : ℝ))) := by ring
            _ ≤ Real.pi * T * |X / (m : ℝ) - (n : ℝ)| :=
                mul_le_mul (mul_le_mul_of_nonneg_right (le_of_lt Real.pi_gt_three) hT_pos.le)
                  (hdist n) (by positivity) (by positivity)
        have hnum : (2 : ℝ) ^ (2 : ℝ) * (2 * (X / (m : ℝ))) ≤ 8 * X := by
          rw [show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]
          have := div_le_self hX_pos.le (by exact_mod_cast hm1 : (1 : ℝ) ≤ m); linarith
        calc _ ≤ 1 * ((8 * X) / (3 * T / (2 * (m : ℝ)))) :=
              mul_le_mul hgn (div_le_div₀ (by positivity) hnum (by positivity) hden)
                (by positivity) zero_le_one
          _ = (16 / 3 : ℝ) * (m : ℝ) * (X / T) := by field_simp [hm0.ne', hT_pos.ne']; ring
          _ ≤ 6 * (m : ℝ) * (X / T) := by gcongr; norm_num
      · positivity
    calc _ ≤ ∑ _n ∈ Finset.Icc 1 ⌊2 * (X / (m : ℝ))⌋₊, (6 * (m : ℝ) * (X / T)) :=
          Finset.sum_le_sum hle_pt
      _ = (⌊2 * (X / (m : ℝ))⌋₊ : ℝ) * (6 * (m : ℝ) * (X / T)) := by simp
      _ ≤ (2 * (X / (m : ℝ))) * (6 * (m : ℝ) * (X / T)) :=
          mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (by positivity)
      _ = 12 * (X ^ 2 / T) := by field_simp [hm0.ne', hT_pos.ne']; ring
  refine hp.trans ((add_le_add hterm1 hterm2).trans_eq (by ring))

private lemma f0_per_y {β : ℝ} {N M₀ : ℕ}
    (hβ1 : β < 1 / 2)
    (hs_g2 : LSeriesSummable (fun k => (g0 β k : ℂ)) (2 : ℂ))
    (hg0_abs_le : ∀ n : ℕ, 1 ≤ n → |g0 β n| ≤ (n : ℝ) ^ (β - 1))
    (hN16 : 16 ≤ N) (hM₀_hi : (M₀ : ℝ) ≤ 2 * Real.sqrt ((N : ℝ) + 1 / 2))
    (hpilog2 : 1 ≤ Real.pi * Real.log 2) :
    let X : ℝ := (N : ℝ) + 1 / 2
    let D : ℕ := Nat.floor (Real.sqrt X)
    let y : ℝ := (D : ℝ) + 1 / 2
    let T : ℝ := X ^ 4
    let M_g2 : ℝ := ∑' n : ℕ, ‖LSeries.term (fun k => (g0 β k : ℂ)) (2 : ℂ) n‖
    ‖(M₀ : ℂ) * (AnalyticNumberTheory.DirichletSeries.dirichletContourIntegral
        (fun k => (g0 β k : ℂ)) y 2 T - ∑ d ∈ Finset.Icc 1 D, (g0 β d : ℂ))‖ ≤
      8 * M_g2 + 96 := by
  intro X D y T M_g2
  have hM_g2_nn : 0 ≤ M_g2 := tsum_nonneg fun _ => norm_nonneg _
  have hX_ge : 16 ≤ X := by dsimp only [X]; linarith [show (16 : ℝ) ≤ N by exact_mod_cast hN16]
  have hX_pos : 0 < X := by linarith
  have hsq_ge : 4 ≤ Real.sqrt X := by rw [show (4 : ℝ) = Real.sqrt 16 by norm_num]; exact Real.sqrt_le_sqrt hX_ge
  have hy_hi : y ≤ 2 * Real.sqrt X := by dsimp only [y, D]; linarith [Nat.floor_le (Real.sqrt_nonneg X)]
  have hy_pos : 0 < y := by dsimp only [y]; positivity
  have hT_pos : 0 < T := by dsimp only [T]; positivity
  have hp := AnalyticNumberTheory.DirichletSeries.perron_truncated_half_integer
    (a := fun k => (g0 β k : ℂ)) (N := D) (by norm_num : (0 : ℝ) < 2) hT_pos hs_g2
  dsimp only at hp
  change ‖AnalyticNumberTheory.DirichletSeries.dirichletContourIntegral
      (fun k => (g0 β k : ℂ)) y 2 T - ∑ n ∈ Finset.Icc 1 D, (g0 β n : ℂ)‖ ≤
    y ^ (2 : ℝ) / (Real.pi * T * Real.log 2) * M_g2 +
      (2 : ℝ) ^ (2 : ℝ) * (4 * y) / (Real.pi * T) *
        ∑ n ∈ Finset.Icc 1 (2 * D + 1), ‖(g0 β n : ℂ)‖ at hp
  have hsum_g : (∑ n ∈ Finset.Icc 1 (2 * D + 1), ‖(g0 β n : ℂ)‖) ≤ 4 * Real.sqrt X := by
    calc _ ≤ ∑ _n ∈ Finset.Icc 1 (2 * D + 1), (1 : ℝ) := Finset.sum_le_sum fun n hn => by
          rw [Complex.norm_real, Real.norm_eq_abs]
          exact (hg0_abs_le n (Finset.mem_Icc.mp hn).1).trans
            (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (Finset.mem_Icc.mp hn).1) (by linarith))
      _ = ((2 * D + 1 : ℕ) : ℝ) := by simp
      _ ≤ 2 * y := by dsimp only [y]; push_cast; linarith
      _ ≤ 4 * Real.sqrt X := by linarith
  have hy2 : y ^ (2 : ℝ) ≤ 4 * X := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    calc y ^ 2 ≤ (2 * Real.sqrt X) ^ 2 := pow_le_pow_left₀ hy_pos.le hy_hi 2
      _ = 4 * X := by rw [mul_pow, Real.sq_sqrt hX_pos.le]; norm_num
  have h1 : y ^ (2 : ℝ) / (Real.pi * T * Real.log 2) * M_g2 ≤ 4 * M_g2 * (X / T) := by
    calc _ ≤ (4 * X) / (1 * T) * M_g2 :=
          mul_le_mul_of_nonneg_right (div_le_div₀ (by positivity) hy2 (by positivity) (by nlinarith)) hM_g2_nn
      _ = 4 * M_g2 * (X / T) := by ring
  have h2 : (2 : ℝ) ^ (2 : ℝ) * (4 * y) / (Real.pi * T) * ∑ n ∈ Finset.Icc 1 (2 * D + 1), ‖(g0 β n : ℂ)‖ ≤
      48 * (X / T) := by
    rw [show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]
    calc _ ≤ 4 * (4 * (2 * Real.sqrt X)) / (3 * T) * (4 * Real.sqrt X) :=
          mul_le_mul (div_le_div₀ (by positivity) (by linarith) (by positivity)
            (mul_le_mul_of_nonneg_right (le_of_lt Real.pi_gt_three) hT_pos.le)) hsum_g
            (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity)
      _ = (128 / 3 : ℝ) * (Real.sqrt X * Real.sqrt X / T) := by ring
      _ = (128 / 3 : ℝ) * (X / T) := by rw [Real.mul_self_sqrt hX_pos.le]
      _ ≤ 48 * (X / T) := by gcongr; norm_num
  have hp_bd : ‖AnalyticNumberTheory.DirichletSeries.dirichletContourIntegral
      (fun k => (g0 β k : ℂ)) y 2 T - ∑ n ∈ Finset.Icc 1 D, (g0 β n : ℂ)‖ ≤
      (4 * M_g2 + 48) * (X / T) :=
    hp.trans ((add_le_add h1 h2).trans_eq (by ring))
  rw [norm_mul, Complex.norm_natCast]
  calc (M₀ : ℝ) * _ ≤ (2 * Real.sqrt X) * ((4 * M_g2 + 48) * (X / T)) :=
        mul_le_mul hM₀_hi hp_bd (norm_nonneg _) (by positivity)
    _ = (8 * M_g2 + 96) * (Real.sqrt X * X / X ^ 4) := by dsimp only [T]; ring
    _ ≤ (8 * M_g2 + 96) * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [div_le_one (by positivity)]
        have hsq : Real.sqrt X ≤ X := by nlinarith [Real.sq_sqrt hX_pos.le, hsq_ge]
        have hX2 : X ≤ X ^ 2 := by nlinarith [hX_ge]
        have hX3 : X ^ 2 ≤ X ^ 3 := by nlinarith [hX_ge, hX2]
        nlinarith [hsq, hX_ge, hX2, hX3]
    _ = 8 * M_g2 + 96 := mul_one _

private lemma f0_per_x {β : ℝ} {N : ℕ}
    (hβ1 : β < 1 / 2)
    (hs_g1 : LSeriesSummable (fun k => ((g0 β k / (k : ℝ) : ℝ) : ℂ)) (1 : ℂ))
    (hg0_abs_le : ∀ n : ℕ, 1 ≤ n → |g0 β n| ≤ (n : ℝ) ^ (β - 1))
    (hN16 : 16 ≤ N) (hpilog2 : 1 ≤ Real.pi * Real.log 2) :
    let X : ℝ := (N : ℝ) + 1 / 2
    let D : ℕ := Nat.floor (Real.sqrt X)
    let y : ℝ := (D : ℝ) + 1 / 2
    let T : ℝ := X ^ 4
    let M_g1 : ℝ := ∑' n : ℕ, ‖LSeries.term (fun k => ((g0 β k / (k : ℝ) : ℝ) : ℂ)) (1 : ℂ) n‖
    ‖(X : ℂ) * (AnalyticNumberTheory.DirichletSeries.dirichletContourIntegral
        (fun k => ((g0 β k / (k : ℝ) : ℝ) : ℂ)) y 1 T -
      ∑ d ∈ Finset.Icc 1 D, ((g0 β d / (d : ℝ) : ℝ) : ℂ))‖ ≤
      2 * M_g1 + 24 := by
  intro X D y T M_g1
  have hM_g1_nn : 0 ≤ M_g1 := tsum_nonneg fun _ => norm_nonneg _
  have hX_ge : 16 ≤ X := by dsimp only [X]; linarith [show (16 : ℝ) ≤ N by exact_mod_cast hN16]
  have hX_pos : 0 < X := by linarith
  have hsq_ge : 4 ≤ Real.sqrt X := by rw [show (4 : ℝ) = Real.sqrt 16 by norm_num]; exact Real.sqrt_le_sqrt hX_ge
  have hy_hi : y ≤ 2 * Real.sqrt X := by dsimp only [y, D]; linarith [Nat.floor_le (Real.sqrt_nonneg X)]
  have hT_pos : 0 < T := by dsimp only [T]; positivity
  have hp := AnalyticNumberTheory.DirichletSeries.perron_truncated_half_integer
    (a := fun k => ((g0 β k / (k : ℝ) : ℝ) : ℂ)) (N := D) (by norm_num : (0 : ℝ) < 1) hT_pos hs_g1
  dsimp only at hp
  change ‖AnalyticNumberTheory.DirichletSeries.dirichletContourIntegral
      (fun k => ((g0 β k / (k : ℝ) : ℝ) : ℂ)) y 1 T -
        ∑ n ∈ Finset.Icc 1 D, ((g0 β n / (n : ℝ) : ℝ) : ℂ)‖ ≤
    y ^ (1 : ℝ) / (Real.pi * T * Real.log 2) * M_g1 +
      (2 : ℝ) ^ (1 : ℝ) * (4 * y) / (Real.pi * T) *
        ∑ n ∈ Finset.Icc 1 (2 * D + 1), ‖((g0 β n / (n : ℝ) : ℝ) : ℂ)‖ at hp
  have hsum_g : (∑ n ∈ Finset.Icc 1 (2 * D + 1), ‖((g0 β n / (n : ℝ) : ℝ) : ℂ)‖) ≤ 4 * Real.sqrt X := by
    calc _ ≤ ∑ _n ∈ Finset.Icc 1 (2 * D + 1), (1 : ℝ) := Finset.sum_le_sum fun n hn => by
          have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
          have hnR1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
          rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (by linarith : (0 : ℝ) < (n : ℝ))]
          exact (div_le_self (abs_nonneg _) hnR1).trans
            ((hg0_abs_le n hn1).trans (Real.rpow_le_one_of_one_le_of_nonpos hnR1 (by linarith)))
      _ = ((2 * D + 1 : ℕ) : ℝ) := by simp
      _ ≤ 2 * y := by dsimp only [y]; push_cast; linarith
      _ ≤ 4 * Real.sqrt X := by linarith
  have h1 : y ^ (1 : ℝ) / (Real.pi * T * Real.log 2) * M_g1 ≤ 2 * M_g1 * (X / T) := by
    rw [Real.rpow_one]
    have hsq : Real.sqrt X ≤ X := by nlinarith [Real.sq_sqrt hX_pos.le, hsq_ge]
    calc _ ≤ (2 * X) / (1 * T) * M_g1 :=
          mul_le_mul_of_nonneg_right (div_le_div₀ (by positivity) (by linarith) (by positivity) (by nlinarith)) hM_g1_nn
      _ = 2 * M_g1 * (X / T) := by ring
  have h2 : (2 : ℝ) ^ (1 : ℝ) * (4 * y) / (Real.pi * T) *
      ∑ n ∈ Finset.Icc 1 (2 * D + 1), ‖((g0 β n / (n : ℝ) : ℝ) : ℂ)‖ ≤ 24 * (X / T) := by
    rw [Real.rpow_one]
    calc _ ≤ 2 * (4 * (2 * Real.sqrt X)) / (3 * T) * (4 * Real.sqrt X) :=
          mul_le_mul (div_le_div₀ (by positivity) (by linarith) (by positivity)
            (mul_le_mul_of_nonneg_right (le_of_lt Real.pi_gt_three) hT_pos.le)) hsum_g
            (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity)
      _ = (64 / 3 : ℝ) * (Real.sqrt X * Real.sqrt X / T) := by ring
      _ = (64 / 3 : ℝ) * (X / T) := by rw [Real.mul_self_sqrt hX_pos.le]
      _ ≤ 24 * (X / T) := by gcongr; norm_num
  have hp_bd : ‖AnalyticNumberTheory.DirichletSeries.dirichletContourIntegral
      (fun k => ((g0 β k / (k : ℝ) : ℝ) : ℂ)) y 1 T -
        ∑ n ∈ Finset.Icc 1 D, ((g0 β n / (n : ℝ) : ℝ) : ℂ)‖ ≤
      (2 * M_g1 + 24) * (X / T) :=
    hp.trans ((add_le_add h1 h2).trans_eq (by ring))
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hX_pos]
  calc X * _ ≤ X * ((2 * M_g1 + 24) * (X / T)) :=
        mul_le_mul_of_nonneg_left hp_bd hX_pos.le
    _ = (2 * M_g1 + 24) * (X ^ 2 / X ^ 4) := by dsimp only [T]; ring
    _ ≤ (2 * M_g1 + 24) * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [div_le_one (by positivity)]
        exact pow_le_pow_right₀ (by linarith only [hX_ge]) (by norm_num : 2 ≤ 4)
    _ = 2 * M_g1 + 24 := mul_one _

private lemma norm_sub_add_three_le (a b c d e f : ℂ) :
    ‖(a - b + c) - (d - e + f)‖ ≤ ‖a - d‖ + ‖b - e‖ + ‖c - f‖ := by
  have heq : (a - b + c) - (d - e + f) = (a - d) + (-(b - e)) + (c - f) := by ring
  rw [heq]
  exact (norm_add_three_le _ _ _).trans_eq (by rw [norm_neg])

lemma f0_per_err {δ β : ℝ} {N M₀ : ℕ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 20) (hβ : β = 2 / 5 - 2 * δ)
    (hs_g2 : LSeriesSummable (fun k => (g0 β k : ℂ)) (2 : ℂ))
    (hs_g1 : LSeriesSummable (fun k => ((g0 β k / (k : ℝ) : ℝ) : ℂ)) (1 : ℂ))
    (hg0_abs_le : ∀ n : ℕ, 1 ≤ n → |g0 β n| ≤ (n : ℝ) ^ (β - 1))
    (hN16 : 16 ≤ N) (hM₀_hi : (M₀ : ℝ) ≤ 2 * Real.sqrt ((N : ℝ) + 1 / 2))
    (hpilog2 : 1 ≤ Real.pi * Real.log 2) :
    let X : ℝ := (N : ℝ) + 1 / 2
    let D : ℕ := Nat.floor (Real.sqrt X)
    let y : ℝ := (D : ℝ) + 1 / 2
    let T : ℝ := X ^ 4
    let M_g2 : ℝ := ∑' n : ℕ, ‖LSeries.term (fun k => (g0 β k : ℂ)) (2 : ℂ) n‖
    let M_g1 : ℝ := ∑' n : ℕ, ‖LSeries.term (fun k => ((g0 β k / (k : ℝ) : ℝ) : ℂ)) (1 : ℂ) n‖
    let C_per : ℝ := 10 * M_g2 + 2 * M_g1 + 144
    let S_main : ℝ :=
      (∑ m ∈ Finset.Icc 1 M₀, ∑ d ∈ Finset.Icc 1 (N / m), g0 β d) -
      (M₀ : ℝ) * (∑ d ∈ Finset.Icc 1 D, g0 β d) +
      X * (∑ d ∈ Finset.Icc 1 D, g0 β d / (d : ℝ))
    let I_vert2 : ℂ :=
      (∑ m ∈ Finset.Icc 1 M₀,
        AnalyticNumberTheory.DirichletSeries.dirichletContourIntegral
          (fun k => (g0 β k : ℂ)) (X / (m : ℝ)) 2 T) -
      (M₀ : ℂ) * AnalyticNumberTheory.DirichletSeries.dirichletContourIntegral
          (fun k => (g0 β k : ℂ)) y 2 T +
      (X : ℂ) * AnalyticNumberTheory.DirichletSeries.dirichletContourIntegral
          (fun k => ((g0 β k / (k : ℝ) : ℝ) : ℂ)) y 1 T
    ‖I_vert2 - (S_main : ℂ)‖ ≤ C_per * X ^ (1 / 5 - δ / 2) := by
  intro X D y T M_g2 M_g1 C_per S_main I_vert2
  have hβ1 : β < 1 / 2 := by linarith
  have hM_g2_nn : 0 ≤ M_g2 := tsum_nonneg fun _ => norm_nonneg _
  have hM_g1_nn : 0 ≤ M_g1 := tsum_nonneg fun _ => norm_nonneg _
  have hX_ge : 16 ≤ X := by dsimp only [X]; linarith [show (16 : ℝ) ≤ N by exact_mod_cast hN16]
  have hX_pos : 0 < X := by linarith
  have hsq_ge : 4 ≤ Real.sqrt X := by rw [show (4 : ℝ) = Real.sqrt 16 by norm_num]; exact Real.sqrt_le_sqrt hX_ge
  have hsum_m : ‖(∑ m ∈ Finset.Icc 1 M₀,
        AnalyticNumberTheory.DirichletSeries.dirichletContourIntegral
          (fun k => (g0 β k : ℂ)) (X / (m : ℝ)) 2 T) -
      ∑ m ∈ Finset.Icc 1 M₀, ∑ d ∈ Finset.Icc 1 (N / m), (g0 β d : ℂ)‖ ≤ 2 * M_g2 + 24 := by
    rw [← Finset.sum_sub_distrib]
    calc _ ≤ ∑ m ∈ Finset.Icc 1 M₀, (M_g2 + 12) * (X ^ 2 / T) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm =>
            f0_per_m_pt hβ1 hs_g2 hg0_abs_le hN16 hpilog2 hm)
      _ = (M₀ : ℝ) * ((M_g2 + 12) * (X ^ 2 / T)) := by simp
      _ ≤ (2 * Real.sqrt X) * ((M_g2 + 12) * (X ^ 2 / T)) := by gcongr
      _ = (2 * M_g2 + 24) * (Real.sqrt X * X ^ 2 / X ^ 4) := by dsimp only [T]; ring
      _ ≤ (2 * M_g2 + 24) * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_le_one (by positivity)]
          have hsq : Real.sqrt X ≤ X := by nlinarith [Real.sq_sqrt hX_pos.le, hsq_ge]
          have hX2 : X ≤ X ^ 2 := by nlinarith [hX_ge]
          have hX3 : X ^ 2 ≤ X ^ 3 := by nlinarith [hX_ge, hX2]
          nlinarith [hsq, hX_ge, hX2, hX3]
      _ = 2 * M_g2 + 24 := mul_one _
  have herr_y := f0_per_y hβ1 hs_g2 hg0_abs_le hN16 hM₀_hi hpilog2
  have herr_x := f0_per_x hβ1 hs_g1 hg0_abs_le hN16 hpilog2
  have hS_cast : (S_main : ℂ) =
      (∑ m ∈ Finset.Icc 1 M₀, ∑ d ∈ Finset.Icc 1 (N / m), (g0 β d : ℂ)) -
      (M₀ : ℂ) * (∑ d ∈ Finset.Icc 1 D, (g0 β d : ℂ)) +
      (X : ℂ) * (∑ d ∈ Finset.Icc 1 D, ((g0 β d / (d : ℝ) : ℝ) : ℂ)) := by
    dsimp only [S_main]; push_cast; rfl
  have htri : ‖I_vert2 - (S_main : ℂ)‖ ≤ C_per := by
    rw [hS_cast]
    dsimp only [I_vert2]
    refine (norm_sub_add_three_le _ _ _ _ _ _).trans ?_
    rw [← mul_sub, ← mul_sub]
    dsimp only [C_per]
    linarith only [hsum_m, herr_y, herr_x]
  calc _ ≤ C_per := htri
    _ = C_per * 1 := (mul_one _).symm
    _ ≤ C_per * X ^ (1 / 5 - δ / 2) :=
        mul_le_mul_of_nonneg_left (Real.one_le_rpow (by linarith only [hX_ge]) (by linarith only [hδ1]))
          (by dsimp only [C_per]; linarith only [hM_g2_nn, hM_g1_nn])

lemma f0_hor_bd {δ β X y C_iz : ℝ} {M₀ : ℕ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 20) (hβ : β = 2 / 5 - 2 * δ)
    (hC_iz : 0 < C_iz)
    (hbd_iz : ∀ s : ℂ, β - 1 / 2 + δ / 16 ≤ s.re → ‖invZeta (s + 1 - (β : ℂ))‖ ≤ C_iz * (1 + |s.im|) ^ (δ / 16))
    (hX_ge : 16 ≤ X) (hX_pos : 0 < X)
    (hy_hi : y ≤ 2 * Real.sqrt X) (hy_pos : 0 < y) (hy_ge1 : 1 ≤ y)
    (hM₀_hi : (M₀ : ℝ) ≤ 2 * Real.sqrt X)
    (sgn : ℝ) (hsgn : |sgn| = 1) :
    let η : ℝ := δ / 16
    let σ₁ : ℝ := β - 1 / 2 + η
    let T : ℝ := X ^ 4
    ‖(1 / (2 * (Real.pi : ℂ) * I)) *
      ∫ σ in σ₁..2, f0f β X y M₀ ((σ : ℂ) + ((sgn * T : ℝ) : ℂ) * I)‖ ≤
      10 * C_iz * X ^ (1 / 5 - δ / 2) := by
  intro η σ₁ T
  let H := f0H X y M₀
  let f := f0f β X y M₀
  have hβ0 : 0 < β := by linarith
  have hβ1 : β < 1 / 2 := by linarith
  have hη0 : 0 < η := by dsimp only [η]; linarith
  have hη1 : η ≤ 1 / 4 := by dsimp only [η]; linarith
  have hσlo : -1 / 4 < σ₁ := by dsimp only [σ₁, η]; linarith
  have hσhi : σ₁ < 0 := by dsimp only [σ₁, η]; linarith
  have hsq_ge : 4 ≤ Real.sqrt X := by rw [show (4 : ℝ) = Real.sqrt 16 by norm_num]; exact Real.sqrt_le_sqrt hX_ge
  have hT_ge1 : 1 ≤ T := one_le_pow₀ (by linarith)
  have hT_pos : 0 < T := by linarith
  have hhor_bd : ∀ sgn : ℝ, |sgn| = 1 →
      ‖(1 / (2 * (Real.pi : ℂ) * I)) *
        ∫ σ in σ₁..2, f ((σ : ℂ) + ((sgn * T : ℝ) : ℂ) * I)‖ ≤
        10 * C_iz * X ^ (1 / 5 - δ / 2) := by
    intro sgn hsgn
    have hpt : ∀ σ ∈ Set.Icc σ₁ 2, ‖f ((σ : ℂ) + ((sgn * T : ℝ) : ℂ) * I)‖ ≤ 12 * C_iz := by
      intro σ hσ
      set s : ℂ := (σ : ℂ) + ((sgn * T : ℝ) : ℂ) * I
      have hsre : σ₁ ≤ s.re := by simp [s]; exact hσ.1
      have hsim : |s.im| = T := by simp [s, abs_mul, hsgn, abs_of_pos hT_pos]
      have hs0 : s ≠ 0 := fun h => by
        have := congrArg Complex.im h; rw [Complex.zero_im] at this
        rw [this, abs_zero] at hsim; linarith
      have hns : T ≤ ‖s‖ := by
        have := Complex.abs_im_le_norm s; rwa [hsim] at this
      have hns1 : T ≤ ‖s - 1‖ := by
        have := Complex.abs_im_le_norm (s - 1)
        have him : (s - 1).im = s.im := by simp
        rw [him, hsim] at this; exact this
      have hiz : ‖invZeta (s + 1 - (β : ℂ))‖ ≤ 2 * C_iz * T ^ η := by
        refine (hbd_iz s hsre).trans ?_
        rw [hsim]
        have h1T : (1 + T) ^ η ≤ 2 * T ^ η := by
          have := Real.rpow_le_rpow (by linarith) (show 1 + T ≤ 2 * T by linarith) hη0.le
          rw [Real.mul_rpow (by norm_num) hT_pos.le] at this
          exact this.trans (mul_le_mul_of_nonneg_right
            ((Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith : η ≤ 1)).trans (by norm_num))
            (by positivity))
        nlinarith
      have hHs : ‖H s‖ ≤ 6 * X ^ ((5 : ℝ) / 2) / T := by
        dsimp only [H, f0H]
        have hsum_le : ‖∑ m ∈ Finset.Icc 1 M₀,
              if s = 0 then (Real.log (X / ((m : ℝ) * y)) : ℂ)
              else (((X / (m : ℝ) : ℝ) : ℂ) ^ s - (y : ℂ) ^ s) / s‖ ≤
            (M₀ : ℝ) * (2 * X ^ 2 / T) := by
          refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun m hm => ?_).trans_eq (by rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]))
          have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
          have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
          rw [ite_eq_right hs0, norm_div]
          have h1 : ‖((X / (m : ℝ) : ℝ) : ℂ) ^ s‖ ≤ X ^ 2 := by
            rw [Complex.norm_cpow_eq_rpow_re_of_pos (div_pos hX_pos hm0), show s.re = σ by simp [s]]
            have hxm_ge1 : 1 ≤ X / (m : ℝ) := (one_le_div hm0).mpr (by
              have hmM : (m : ℝ) ≤ M₀ := by exact_mod_cast (Finset.mem_Icc.mp hm).2
              nlinarith [Real.sq_sqrt hX_pos.le])
            have hxm_le : X / (m : ℝ) ≤ X := div_le_self hX_pos.le (by exact_mod_cast hm1)
            by_cases hσ0 : 0 ≤ σ
            · exact (Real.rpow_le_rpow (by positivity) hxm_le hσ0).trans
                ((Real.rpow_le_rpow_of_exponent_le (by linarith) hσ.2).trans_eq (by norm_num))
            · exact (Real.rpow_le_one_of_one_le_of_nonpos hxm_ge1 (by linarith)).trans (by nlinarith)
          have h2 : ‖(y : ℂ) ^ s‖ ≤ X ^ 2 := by
            rw [Complex.norm_cpow_eq_rpow_re_of_pos hy_pos, show s.re = σ by simp [s]]
            calc y ^ σ ≤ y ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hy_ge1 hσ.2
              _ ≤ (2 * Real.sqrt X) ^ 2 := by
                  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
                  exact pow_le_pow_left₀ hy_pos.le hy_hi 2
              _ = 4 * X := by rw [mul_pow, Real.sq_sqrt hX_pos.le]; norm_num
              _ ≤ X ^ 2 := by nlinarith [hX_ge]
          exact div_le_div₀ (by positivity) ((norm_sub_le _ _).trans (by linarith)) hT_pos hns
        have hlast_le : ‖(X : ℂ) * (y : ℂ) ^ (s - 1) / (s - 1)‖ ≤ X ^ 2 / T := by
          rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hX_pos,
            Complex.norm_cpow_eq_rpow_re_of_pos hy_pos]
          have hre : (s - 1).re = σ - 1 := by simp [s]
          rw [hre]
          have hy1 : y ^ (σ - 1) ≤ X := by
            calc y ^ (σ - 1) ≤ y ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hy_ge1 (by linarith [hσ.2])
              _ = y := Real.rpow_one y
              _ ≤ 2 * Real.sqrt X := hy_hi
              _ ≤ X := by nlinarith [Real.sq_sqrt hX_pos.le, hsq_ge]
          exact div_le_div₀ (by positivity) (by nlinarith [hy1, hX_pos]) hT_pos hns1
        have hpow52 : Real.sqrt X * X ^ 2 = X ^ ((5 : ℝ) / 2) := by
          rw [Real.sqrt_eq_rpow, show X ^ 2 = X ^ (2 : ℝ) by norm_num, ← Real.rpow_add hX_pos]
          norm_num
        have hX2_le : X ^ 2 ≤ Real.sqrt X * X ^ 2 := le_mul_of_one_le_left (by positivity) (by linarith only [hsq_ge])
        refine (norm_add_le _ _).trans ?_
        calc _ ≤ (M₀ : ℝ) * (2 * X ^ 2 / T) + X ^ 2 / T := add_le_add hsum_le hlast_le
          _ ≤ (2 * Real.sqrt X) * (2 * X ^ 2 / T) + Real.sqrt X * X ^ 2 / T := by gcongr
          _ = 5 * (Real.sqrt X * X ^ 2) / T := by ring
          _ ≤ 6 * (Real.sqrt X * X ^ 2) / T := by gcongr; norm_num
          _ = 6 * X ^ ((5 : ℝ) / 2) / T := by rw [hpow52]
      dsimp only [f, f0f]; rw [norm_mul]
      calc _ ≤ (2 * C_iz * T ^ η) * (6 * X ^ ((5 : ℝ) / 2) / T) :=
            mul_le_mul hiz hHs (norm_nonneg _) (by positivity)
        _ = 12 * C_iz * (X ^ ((5 : ℝ) / 2) * T ^ η / T) := by ring
        _ ≤ 12 * C_iz * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [div_le_one hT_pos]
            have hTη : T ^ η = X ^ (4 * η) := by
              dsimp only [T]; rw [show X ^ 4 = X ^ (4 : ℝ) by norm_num, ← Real.rpow_mul hX_pos.le]
            rw [hTη, ← Real.rpow_add hX_pos]
            dsimp only [T]; rw [show X ^ 4 = X ^ (4 : ℝ) by norm_num]
            exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ = 12 * C_iz := mul_one _
    rw [norm_mul, show ‖1 / (2 * (Real.pi : ℂ) * I)‖ = 1 / (2 * Real.pi) by
      simp [abs_of_pos Real.pi_pos]]
    have hlen : ‖∫ σ in σ₁..2, f ((σ : ℂ) + ((sgn * T : ℝ) : ℂ) * I)‖ ≤
        (12 * C_iz) * (2 - σ₁) := by
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := σ₁) (b := 2) (C := 12 * C_iz)
        (fun σ hσ => hpt σ (by
          rw [Set.uIoc_of_le (by linarith : σ₁ ≤ 2)] at hσ; exact ⟨hσ.1.le, hσ.2⟩))
      rwa [abs_of_pos (by linarith : 0 < 2 - σ₁)] at this
    calc (1 / (2 * Real.pi)) * ‖∫ σ in σ₁..2, f ((σ : ℂ) + ((sgn * T : ℝ) : ℂ) * I)‖
        ≤ (1 / 6) * ((12 * C_iz) * 3) :=
          mul_le_mul (div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith [Real.pi_gt_three]))
            (hlen.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity)))
            (norm_nonneg _) (by norm_num)
      _ = 6 * C_iz := by ring
      _ ≤ 10 * C_iz * X ^ (1 / 5 - δ / 2) := by
          have := Real.one_le_rpow (by linarith : 1 ≤ X) (by linarith : 0 ≤ 1 / 5 - δ / 2)
          nlinarith
  -- Vertical line bound on σ₁ + it, t ∈ [-T, T]
  exact hhor_bd sgn hsgn

lemma f0_mid_bd {δ β X y C_iz C_z C_em : ℝ} {M₀ : ℕ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 20) (hβ : β = 2 / 5 - 2 * δ)
    (hC_iz : 0 < C_iz) (hC_z : 0 < C_z) (hC_em : 0 < C_em)
    (hbd_iz : ∀ s : ℂ, β - 1 / 2 + δ / 16 ≤ s.re → ‖invZeta (s + 1 - (β : ℂ))‖ ≤ C_iz * (1 + |s.im|) ^ (δ / 16))
    (hbd_z : ∀ t : ℝ, ‖riemannZeta (((β - 1 / 2 + δ / 16 : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ C_z * (1 + |t|) ^ (1 / 2 - (β - 1 / 2 + δ / 16)))
    (hbd_em : ∀ M : ℕ, 1 ≤ M → ∀ t : ℝ, |t| ≤ Real.pi * (M : ℝ) →
      ‖(∑ m ∈ Finset.Icc 1 M, (m : ℂ) ^ (-(((β - 1 / 2 + δ / 16 : ℝ) : ℂ) + (t : ℂ) * I))) -
        (M : ℂ) ^ (1 - (((β - 1 / 2 + δ / 16 : ℝ) : ℂ) + (t : ℂ) * I)) / (1 - (((β - 1 / 2 + δ / 16 : ℝ) : ℂ) + (t : ℂ) * I)) -
        riemannZeta (((β - 1 / 2 + δ / 16 : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ C_em * (M : ℝ) ^ (-(β - 1 / 2 + δ / 16)))
    (hX_ge : 16 ≤ X) (hX_pos : 0 < X)
    (hy_lo : Real.sqrt X / 2 ≤ y) (hy_hi : y ≤ 2 * Real.sqrt X) (hy_pos : 0 < y)
    (hM₀_ge1 : 1 ≤ M₀) (hM₀_lo : Real.sqrt X / 4 ≤ (M₀ : ℝ)) (hM₀_hi : (M₀ : ℝ) ≤ 2 * Real.sqrt X)
    (hX_div_M0_ge : y ≤ X / (M₀ : ℝ)) (hu_sub_M0 : 0 ≤ X / y - (M₀ : ℝ) ∧ X / y - (M₀ : ℝ) ≤ 1)
    (hy_sigma_le : y ^ (β - 1 / 2 + δ / 16) ≤ 2 * X ^ ((β - 1 / 2 + δ / 16) / 2))
    (t : ℝ) (ht : |t| ≤ Real.pi * (M₀ : ℝ)) :
    let η : ℝ := δ / 16
    let σ₁ : ℝ := β - 1 / 2 + η
    ‖f0f β X y M₀ ((σ₁ : ℂ) + (t : ℂ) * I)‖ ≤
      C_iz * (1 + |t|) ^ η / ‖(σ₁ : ℂ) + (t : ℂ) * I‖ *
        ((C_em + 3) * 2 * X ^ (σ₁ / 2) + C_z * X ^ σ₁ * (1 + |t|) ^ (1 / 2 - σ₁)) := by
  intro η σ₁
  let u : ℝ := X / y
  let U₀ : ℝ := Real.pi * (M₀ : ℝ)
  let H := f0H X y M₀
  let f := f0f β X y M₀
  have hβ0 : 0 < β := by linarith
  have hβ1 : β < 1 / 2 := by linarith
  have hη0 : 0 < η := by dsimp only [η]; linarith
  have hη1 : η ≤ 1 / 4 := by dsimp only [η]; linarith
  have hσlo : -1 / 4 < σ₁ := by dsimp only [σ₁, η]; linarith
  have hσhi : σ₁ < 0 := by dsimp only [σ₁, η]; linarith
  have hM₀_pos : (0 : ℝ) < M₀ := by exact_mod_cast hM₀_ge1
  have hsq_ge : 4 ≤ Real.sqrt X := by rw [show (4 : ℝ) = Real.sqrt 16 by norm_num]; exact Real.sqrt_le_sqrt hX_ge
  have hH_rewrite : ∀ t : ℝ,
      let s : ℂ := (σ₁ : ℂ) + (t : ℂ) * I
      H s = (X : ℂ) ^ s * (∑ m ∈ Finset.Icc 1 M₀, (m : ℂ) ^ (-s)) / s -
        (M₀ : ℂ) * (y : ℂ) ^ s / s + (X : ℂ) * (y : ℂ) ^ (s - 1) / (s - 1) := by
    intro t s
    have hs0 : s ≠ 0 := fun h => by have := congrArg Complex.re h; simp [s] at this; linarith
    dsimp only [H, f0H]
    have hterm : ∀ m ∈ Finset.Icc 1 M₀,
        (if s = 0 then (Real.log (X / ((m : ℝ) * y)) : ℂ)
          else (((X / (m : ℝ) : ℝ) : ℂ) ^ s - (y : ℂ) ^ s) / s) =
        (X : ℂ) ^ s * (m : ℂ) ^ (-s) / s - (y : ℂ) ^ s / s := fun m hm => by
      have hm0 : (0 : ℝ) < m := by exact_mod_cast (Finset.mem_Icc.mp hm).1
      rw [ite_eq_right hs0, sub_div]
      congr 1; congr 1
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (div_pos hX_pos hm0).ne'),
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hX_pos.ne'),
        Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hm).1; omega)),
        ← Complex.exp_add, ← Complex.ofReal_log (div_pos hX_pos hm0).le,
        ← Complex.ofReal_log hX_pos.le, ← Complex.ofReal_natCast, ← Complex.ofReal_log hm0.le,
        Real.log_div hX_pos.ne' hm0.ne']
      congr 1; push_cast; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum]
    simp [mul_div_assoc]
  have hX_u_id : ∀ s : ℂ, (X : ℂ) ^ s * (u : ℂ) ^ (1 - s) = (u : ℂ) * (y : ℂ) ^ s ∧
      (u : ℂ) * (y : ℂ) ^ s = (X : ℂ) * (y : ℂ) ^ (s - 1) := by
    intro s
    have hu0 : 0 < u := div_pos hX_pos hy_pos
    have hXuy : (X : ℂ) = (u : ℂ) * (y : ℂ) := by
      dsimp only [u]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hy_pos.ne']
    have h2 : (u : ℂ) * (y : ℂ) ^ s = (X : ℂ) * (y : ℂ) ^ (s - 1) := by
      rw [hXuy, mul_assoc]
      congr 1
      rw [show (y : ℂ) * (y : ℂ) ^ (s - 1) = (y : ℂ) ^ (1 : ℂ) * (y : ℂ) ^ (s - 1) by rw [Complex.cpow_one],
        ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hy_pos.ne')]
      congr 2; ring
    refine ⟨?_, h2⟩
    rw [hXuy, Complex.cpow_def_of_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hu0.ne')
        (Complex.ofReal_ne_zero.mpr hy_pos.ne')),
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hu0.ne'),
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy_pos.ne'),
      ← Complex.exp_add, ← Complex.ofReal_mul, ← Complex.ofReal_log (mul_pos hu0 hy_pos).le,
      ← Complex.ofReal_log hu0.le, ← Complex.ofReal_log hy_pos.le,
      Real.log_mul hu0.ne' hy_pos.ne']
    rw [show (u : ℂ) = Complex.exp (Real.log u : ℂ) by
      rw [← Complex.ofReal_exp, Real.exp_log hu0], ← Complex.exp_add]
    congr 1; push_cast; ring
  have hmid_bd : ∀ t : ℝ, |t| ≤ U₀ →
      ‖f ((σ₁ : ℂ) + (t : ℂ) * I)‖ ≤
        C_iz * (1 + |t|) ^ η / ‖(σ₁ : ℂ) + (t : ℂ) * I‖ *
          ((C_em + 3) * 2 * X ^ (σ₁ / 2) + C_z * X ^ σ₁ * (1 + |t|) ^ (1 / 2 - σ₁)) := by
    intro t ht
    set s : ℂ := (σ₁ : ℂ) + (t : ℂ) * I
    have hs0 : s ≠ 0 := fun h => by have := congrArg Complex.re h; simp [s] at this; linarith
    have hs1 : s - 1 ≠ 0 := fun h => by have := congrArg Complex.re h; simp [s] at this; linarith
    have h1s : 1 - s ≠ 0 := fun h => hs1 (by linear_combination -h)
    have hre_s : s.re = σ₁ := by simp [s]
    have him_s : s.im = t := by simp [s]
    have hEM := hbd_em M₀ hM₀_ge1 t ht
    set Rem : ℂ := (∑ m ∈ Finset.Icc 1 M₀, (m : ℂ) ^ (-s)) -
      (M₀ : ℂ) ^ (1 - s) / (1 - s) - riemannZeta s
    have hsum_eq : (∑ m ∈ Finset.Icc 1 M₀, (m : ℂ) ^ (-s)) =
        riemannZeta s + (M₀ : ℂ) ^ (1 - s) / (1 - s) + Rem := by dsimp only [Rem]; ring
    have hH_mid : H s = (X : ℂ) ^ s * riemannZeta s / s + (X : ℂ) ^ s * Rem / s +
        (X : ℂ) ^ s * (((M₀ : ℂ) ^ (1 - s) - (u : ℂ) ^ (1 - s)) / (1 - s)) / s +
        (((u - (M₀ : ℝ) : ℝ) : ℂ) * (y : ℂ) ^ s) / s := by
      rw [hH_rewrite t, hsum_eq]
      obtain ⟨hu1, hu2⟩ := hX_u_id s
      have hcanc : (X : ℂ) ^ s * (u : ℂ) ^ (1 - s) / (1 - s) / s -
          (M₀ : ℂ) * (y : ℂ) ^ s / s + (X : ℂ) * (y : ℂ) ^ (s - 1) / (s - 1) =
          (((u - (M₀ : ℝ) : ℝ) : ℂ) * (y : ℂ) ^ s) / s := by
        rw [hu1, ← hu2]; push_cast
        field_simp [hs0, hs1, h1s]; ring
      linear_combination hcanc
    have hdiff_M0_u : ‖((M₀ : ℂ) ^ (1 - s) - (u : ℂ) ^ (1 - s)) / (1 - s)‖ ≤ 2 * (M₀ : ℝ) ^ (-σ₁) := by
      have hF : ∀ r ∈ Set.uIcc (M₀ : ℝ) u,
          HasDerivAt (fun x : ℝ => (x : ℂ) ^ (1 - s) / (1 - s)) ((r : ℂ) ^ (-s)) r := by
        intro r hr
        rw [Set.uIcc_of_le (show (M₀ : ℝ) ≤ u by linarith only [hu_sub_M0.1])] at hr
        have hr0 : 0 < r := lt_of_lt_of_le hM₀_pos hr.1
        have hd : HasDerivAt (fun x : ℝ => (x : ℂ) ^ (1 - s)) ((1 - s) * (r : ℂ) ^ ((1 - s) - 1)) r := by
          have heq : (fun x : ℝ => (x : ℂ) ^ (1 - s)) =ᶠ[𝓝 r]
              fun x : ℝ => Complex.exp ((1 - s) * (Real.log x : ℂ)) := by
            filter_upwards [Ioi_mem_nhds hr0] with x hx
            rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
              ← Complex.ofReal_log hx.le, mul_comm]
          have h1 := (Complex.hasDerivAt_exp _).comp r
            (((Real.hasDerivAt_log hr0.ne').ofReal_comp).const_mul (1 - s))
          refine (h1.congr_of_eventuallyEq heq).congr_deriv ?_
          have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
          rw [Complex.cpow_def_of_ne_zero hrC, ← Complex.ofReal_log hr0.le, Complex.ofReal_inv,
            show ((Real.log r : ℝ) : ℂ) * ((1 - s) - 1) =
              (1 - s) * ((Real.log r : ℝ) : ℂ) + (-((Real.log r : ℝ) : ℂ)) by ring,
            Complex.exp_add, Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_log hr0]
          ring
        refine (hd.div_const (1 - s)).congr_deriv ?_
        rw [show (1 - s) - 1 = -s by ring]; field_simp [h1s]
      have hc : ContinuousOn (fun r : ℝ => (r : ℂ) ^ (-s)) (Set.uIcc (M₀ : ℝ) u) := by
        intro r hr
        rw [Set.uIcc_of_le (show (M₀ : ℝ) ≤ u by linarith only [hu_sub_M0.1])] at hr
        exact (continuousAt_ofReal_cpow_const r (-s) (Or.inr (lt_of_lt_of_le hM₀_pos hr.1).ne')).continuousWithinAt
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF hc.intervalIntegrable
      rw [Complex.ofReal_natCast] at hftc
      rw [show ((M₀ : ℂ) ^ (1 - s) - (u : ℂ) ^ (1 - s)) / (1 - s) =
        -(∫ r in (M₀ : ℝ)..u, (r : ℂ) ^ (-s)) by rw [hftc]; ring, norm_neg]
      have hbd : ∀ r ∈ Set.uIoc (M₀ : ℝ) u, ‖(r : ℂ) ^ (-s)‖ ≤ 2 * (M₀ : ℝ) ^ (-σ₁) := by
        intro r hr
        rw [Set.uIoc_of_le (show (M₀ : ℝ) ≤ u by linarith only [hu_sub_M0.1])] at hr
        have hr0 : 0 < r := hM₀_pos.trans hr.1
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hr0, show (-s).re = -σ₁ by simp [s]]
        have hr_le : r ≤ 2 * (M₀ : ℝ) := by
          have := hr.2; linarith [hu_sub_M0.2, show (1 : ℝ) ≤ M₀ by exact_mod_cast hM₀_ge1]
        calc r ^ (-σ₁) ≤ (2 * (M₀ : ℝ)) ^ (-σ₁) := Real.rpow_le_rpow hr0.le hr_le (by linarith)
          _ = (2 : ℝ) ^ (-σ₁) * (M₀ : ℝ) ^ (-σ₁) := Real.mul_rpow (by norm_num) hM₀_pos.le
          _ ≤ 2 * (M₀ : ℝ) ^ (-σ₁) := mul_le_mul_of_nonneg_right
              ((Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith : -σ₁ ≤ 1)).trans (by norm_num))
              (by positivity)
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const hbd
      rw [abs_of_nonneg hu_sub_M0.1] at hle
      exact hle.trans (mul_le_of_le_one_right (by positivity) hu_sub_M0.2)
    have hXM0_le : X ^ σ₁ * (M₀ : ℝ) ^ (-σ₁) ≤ 2 * X ^ (σ₁ / 2) := by
      rw [Real.rpow_neg hM₀_pos.le, ← div_eq_mul_inv, ← Real.div_rpow hX_pos.le hM₀_pos.le]
      exact (Real.rpow_le_rpow_of_nonpos hy_pos hX_div_M0_ge hσhi.le).trans hy_sigma_le
    have hiz : ‖invZeta (s + 1 - (β : ℂ))‖ ≤ C_iz * (1 + |t|) ^ η := by
      simpa [him_s] using hbd_iz s (by dsimp only [σ₁, η] at hre_s; linarith only [hre_s])
    have hζ := hbd_z t
    have hH_le : ‖H s‖ ≤
        ((C_em + 3) * 2 * X ^ (σ₁ / 2) + C_z * X ^ σ₁ * (1 + |t|) ^ (1 / 2 - σ₁)) / ‖s‖ := by
      rw [hH_mid]
      have h1 : ‖(X : ℂ) ^ s * riemannZeta s / s‖ ≤ C_z * X ^ σ₁ * (1 + |t|) ^ (1 / 2 - σ₁) / ‖s‖ := by
        rw [norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hX_pos, hre_s]
        have hz_mul := mul_le_mul_of_nonneg_left hζ (Real.rpow_nonneg hX_pos.le σ₁)
        exact div_le_div_of_nonneg_right (hz_mul.trans_eq (by ring)) (norm_nonneg _)
      have h2 : ‖(X : ℂ) ^ s * Rem / s‖ ≤ C_em * 2 * X ^ (σ₁ / 2) / ‖s‖ := by
        rw [norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hX_pos, hre_s]
        refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
        calc X ^ σ₁ * ‖Rem‖ ≤ X ^ σ₁ * (C_em * (M₀ : ℝ) ^ (-σ₁)) :=
              mul_le_mul_of_nonneg_left hEM (by positivity)
          _ = C_em * (X ^ σ₁ * (M₀ : ℝ) ^ (-σ₁)) := by ring
          _ ≤ C_em * (2 * X ^ (σ₁ / 2)) := mul_le_mul_of_nonneg_left hXM0_le hC_em.le
          _ = C_em * 2 * X ^ (σ₁ / 2) := by ring
      have h3 : ‖(X : ℂ) ^ s * (((M₀ : ℂ) ^ (1 - s) - (u : ℂ) ^ (1 - s)) / (1 - s)) / s‖ ≤
          4 * X ^ (σ₁ / 2) / ‖s‖ := by
        rw [norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hX_pos, hre_s]
        refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
        calc X ^ σ₁ * _ ≤ X ^ σ₁ * (2 * (M₀ : ℝ) ^ (-σ₁)) :=
              mul_le_mul_of_nonneg_left hdiff_M0_u (by positivity)
          _ = 2 * (X ^ σ₁ * (M₀ : ℝ) ^ (-σ₁)) := by ring
          _ ≤ 2 * (2 * X ^ (σ₁ / 2)) := mul_le_mul_of_nonneg_left hXM0_le (by norm_num)
          _ = 4 * X ^ (σ₁ / 2) := by ring
      have h4 : ‖(((u - (M₀ : ℝ) : ℝ) : ℂ) * (y : ℂ) ^ s) / s‖ ≤ 2 * X ^ (σ₁ / 2) / ‖s‖ := by
        rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu_sub_M0.1,
          Complex.norm_cpow_eq_rpow_re_of_pos hy_pos, hre_s]
        exact div_le_div_of_nonneg_right
          ((mul_le_of_le_one_left (by positivity) hu_sub_M0.2).trans hy_sigma_le) (norm_nonneg _)
      refine (norm_add_four_le _ _ _ _).trans ?_
      have hsum_num : C_z * X ^ σ₁ * (1 + |t|) ^ (1 / 2 - σ₁) / ‖s‖ +
          C_em * 2 * X ^ (σ₁ / 2) / ‖s‖ + 4 * X ^ (σ₁ / 2) / ‖s‖ + 2 * X ^ (σ₁ / 2) / ‖s‖ =
          ((C_em + 3) * 2 * X ^ (σ₁ / 2) + C_z * X ^ σ₁ * (1 + |t|) ^ (1 / 2 - σ₁)) / ‖s‖ := by ring
      linarith
    dsimp only [f, f0f]
    rw [norm_mul]
    calc _ ≤ (C_iz * (1 + |t|) ^ η) *
          (((C_em + 3) * 2 * X ^ (σ₁ / 2) + C_z * X ^ σ₁ * (1 + |t|) ^ (1 / 2 - σ₁)) / ‖s‖) :=
          mul_le_mul hiz hH_le (norm_nonneg _) (by positivity)
      _ = (C_iz * (C_em + 3) * 2 * X ^ (σ₁ / 2) * (1 + |t|) ^ η +
            C_iz * C_z * X ^ σ₁ * ((1 + |t|) ^ η * (1 + |t|) ^ (1 / 2 - σ₁))) / ‖s‖ := by ring
      _ = C_iz * (1 + |t|) ^ η / ‖s‖ *
            ((C_em + 3) * 2 * X ^ (σ₁ / 2) + C_z * X ^ σ₁ * (1 + |t|) ^ (1 / 2 - σ₁)) := by ring
  exact hmid_bd t ht

lemma f0_mid_int {δ β X y C_iz C_z C_em : ℝ} {M₀ : ℕ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 20) (hβ : β = 2 / 5 - 2 * δ)
    (hC_iz : 0 < C_iz) (hC_z : 0 < C_z) (hC_em : 0 < C_em)
    (hX_ge : 16 ≤ X) (hX_pos : 0 < X)
    (hM₀_ge1 : 1 ≤ M₀) (hM₀_lo : Real.sqrt X / 4 ≤ (M₀ : ℝ)) (hM₀_hi : (M₀ : ℝ) ≤ 2 * Real.sqrt X)
    (hcf_vert : Continuous fun t : ℝ => f0f β X y M₀ (((β - 1 / 2 + δ / 16 : ℝ) : ℂ) + (t : ℂ) * I))
    (hmid_bd : ∀ t : ℝ, |t| ≤ Real.pi * (M₀ : ℝ) →
      ‖f0f β X y M₀ (((β - 1 / 2 + δ / 16 : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤
        C_iz * (1 + |t|) ^ (δ / 16) / ‖((β - 1 / 2 + δ / 16 : ℝ) : ℂ) + (t : ℂ) * I‖ *
          ((C_em + 3) * 2 * X ^ ((β - 1 / 2 + δ / 16) / 2) + C_z * X ^ (β - 1 / 2 + δ / 16) * (1 + |t|) ^ (1 / 2 - (β - 1 / 2 + δ / 16)))) :
    let η : ℝ := δ / 16
    let σ₁ : ℝ := β - 1 / 2 + η
    let U₀ : ℝ := Real.pi * (M₀ : ℝ)
    let C_rem : ℝ := 8 * C_iz * (C_em + 3) * (20 + 2 / η)
    let C_zet : ℝ := 40 * C_iz * C_z + 32 * C_iz * C_z / (1 - β)
    ‖(1 / (2 * (Real.pi : ℂ))) * ∫ t in (-U₀)..U₀, f0f β X y M₀ ((σ₁ : ℂ) + (t : ℂ) * I)‖ ≤
      (C_rem + C_zet) * X ^ (1 / 5 - δ / 2) := by
  intro η σ₁ U₀ C_rem C_zet
  let f := f0f β X y M₀
  have hβ0 : 0 < β := by linarith
  have hβ1 : β < 1 / 2 := by linarith
  have hη0 : 0 < η := by dsimp only [η]; linarith
  have hη1 : η ≤ 1 / 4 := by dsimp only [η]; linarith
  have hσlo : -1 / 4 < σ₁ := by dsimp only [σ₁, η]; linarith
  have hσhi : σ₁ < 0 := by dsimp only [σ₁, η]; linarith
  have hsq_ge : 4 ≤ Real.sqrt X := by rw [show (4 : ℝ) = Real.sqrt 16 by norm_num]; exact Real.sqrt_le_sqrt hX_ge
  have hU₀_ge : Real.sqrt X / 2 ≤ U₀ := by dsimp only [U₀]; nlinarith [Real.pi_gt_three]
  have hU₀_ge1 : 1 ≤ U₀ := by linarith
  have hU₀_hi : U₀ ≤ 8 * Real.sqrt X := by dsimp only [U₀]; nlinarith [Real.pi_le_four]
  have hns_lo : ∀ t : ℝ, (1 / 10 : ℝ) ≤ ‖(σ₁ : ℂ) + (t : ℂ) * I‖ := fun t => by
    have := Complex.abs_re_le_norm ((σ₁ : ℂ) + (t : ℂ) * I)
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero] at this
    rw [abs_of_neg hσhi] at this; dsimp only [σ₁, η] at this; linarith only [this, hβ, hδ0, hδ1]
  have hns_im : ∀ t : ℝ, |t| ≤ ‖(σ₁ : ℂ) + (t : ℂ) * I‖ := fun t => by
    have := Complex.abs_im_le_norm ((σ₁ : ℂ) + (t : ℂ) * I)
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, mul_zero,
      Complex.I_im, mul_one, zero_add, Complex.ofReal_re, add_zero] at this
    exact this
  have hmid_int : ‖(1 / (2 * (Real.pi : ℂ))) *
      ∫ t in (-U₀)..U₀, f ((σ₁ : ℂ) + (t : ℂ) * I)‖ ≤
      (C_rem + C_zet) * X ^ (1 / 5 - δ / 2) := by
    have hbd_pt : ∀ t ∈ Set.Icc (-U₀) U₀,
        ‖f ((σ₁ : ℂ) + (t : ℂ) * I)‖ ≤
          (C_iz * (C_em + 3) * 2 * X ^ (σ₁ / 2) * (1 + U₀) ^ η) * (1 / ‖(σ₁ : ℂ) + (t : ℂ) * I‖) +
          C_iz * C_z * X ^ σ₁ * ((1 + |t|) ^ (1 - β) / ‖(σ₁ : ℂ) + (t : ℂ) * I‖) := by
      intro t ht
      have h := hmid_bd t (abs_le.mpr ht)
      have h1U : (1 + |t|) ^ η ≤ (1 + U₀) ^ η :=
        Real.rpow_le_rpow (by linarith [abs_nonneg t]) (by linarith [abs_le.mpr ht]) hη0.le
      have hexp : (1 + |t|) ^ η * (1 + |t|) ^ (1 / 2 - σ₁) = (1 + |t|) ^ (1 - β) := by
        rw [← Real.rpow_add (by linarith [abs_nonneg t] : 0 < 1 + |t|),
          show η + (1 / 2 - σ₁) = 1 - β by dsimp only [σ₁]; ring]
      have hns_nn : 0 ≤ ‖(σ₁ : ℂ) + (t : ℂ) * I‖ := norm_nonneg _
      have hstep : C_iz * (1 + |t|) ^ η / ‖(σ₁ : ℂ) + (t : ℂ) * I‖ *
            ((C_em + 3) * 2 * X ^ (σ₁ / 2) + C_z * X ^ σ₁ * (1 + |t|) ^ (1 / 2 - σ₁)) =
          (C_iz * (C_em + 3) * 2 * X ^ (σ₁ / 2) * (1 + |t|) ^ η) * (1 / ‖(σ₁ : ℂ) + (t : ℂ) * I‖) +
          C_iz * C_z * X ^ σ₁ * (((1 + |t|) ^ η * (1 + |t|) ^ (1 / 2 - σ₁)) / ‖(σ₁ : ℂ) + (t : ℂ) * I‖) := by ring
      refine h.trans ((le_of_eq hstep).trans ?_)
      rw [hexp]
      refine add_le_add ?_ le_rfl
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h1U (by positivity)) (by positivity)
    have hc_inv : Continuous fun t : ℝ => 1 / ‖(σ₁ : ℂ) + (t : ℂ) * I‖ :=
      continuous_const.div (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).norm
        fun t => ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 10) (hns_lo t))
    have hc_z : Continuous fun t : ℝ => (1 + |t|) ^ (1 - β) / ‖(σ₁ : ℂ) + (t : ℂ) * I‖ :=
      ((continuous_const.add continuous_abs).rpow_const fun _ => Or.inr (by linarith)).div
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).norm
        fun t => ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 10) (hns_lo t))
    have hI1_le : (∫ t in (-U₀)..U₀, 1 / ‖(σ₁ : ℂ) + (t : ℂ) * I‖) ≤ (20 + 2 / η) * U₀ ^ η := by
      have hpos_int : (∫ t in (1 : ℝ)..U₀, 1 / ‖(σ₁ : ℂ) + (t : ℂ) * I‖) ≤ U₀ ^ η / η := by
        have hlog : Real.log U₀ ≤ U₀ ^ η / η := by
          have h1 : Real.log (U₀ ^ η) ≤ U₀ ^ η - 1 := Real.log_le_sub_one_of_pos (by positivity)
          rw [Real.log_rpow (by linarith)] at h1
          rw [le_div_iff₀ hη0]; linarith
        calc _ ≤ ∫ t in (1 : ℝ)..U₀, t⁻¹ :=
              intervalIntegral.integral_mono_on hU₀_ge1 (hc_inv.intervalIntegrable _ _)
                ((continuousOn_inv₀.mono fun t ht => by
                  rw [Set.uIcc_of_le hU₀_ge1] at ht; exact ne_of_gt (by linarith [ht.1])).intervalIntegrable)
                fun t ht => by
                  rw [one_div]; refine inv_anti₀ (by linarith [ht.1]) ?_
                  exact (le_abs_self t).trans (hns_im t)
          _ = Real.log U₀ - Real.log 1 := by
              have hF : ∀ t ∈ Set.uIcc (1 : ℝ) U₀, HasDerivAt Real.log t⁻¹ t := fun t ht => by
                rw [Set.uIcc_of_le hU₀_ge1] at ht; exact Real.hasDerivAt_log (ne_of_gt (by linarith [ht.1]))
              exact intervalIntegral.integral_eq_sub_of_hasDerivAt hF
                ((continuousOn_inv₀.mono fun t ht => by
                  rw [Set.uIcc_of_le hU₀_ge1] at ht; exact ne_of_gt (by linarith [ht.1])).intervalIntegrable)
          _ = Real.log U₀ := by simp
          _ ≤ U₀ ^ η / η := hlog
      have hneg_int : (∫ t in (-U₀)..(-1 : ℝ), 1 / ‖(σ₁ : ℂ) + (t : ℂ) * I‖) ≤ U₀ ^ η / η := by
        have heq : (∫ t in (-U₀)..(-1 : ℝ), 1 / ‖(σ₁ : ℂ) + (t : ℂ) * I‖) =
            ∫ t in (1 : ℝ)..U₀, 1 / ‖(σ₁ : ℂ) + (t : ℂ) * I‖ := by
          have h := intervalIntegral.integral_comp_neg (a := (1 : ℝ)) (b := U₀)
            (fun t : ℝ => 1 / ‖(σ₁ : ℂ) + (t : ℂ) * I‖)
          rw [← h]; refine intervalIntegral.integral_congr fun t _ => ?_
          congr 1
          have : (σ₁ : ℂ) + ((-t : ℝ) : ℂ) * I = starRingEnd ℂ ((σ₁ : ℂ) + (t : ℂ) * I) := by
            simp [Complex.conj_ofReal]
          rw [this, Complex.norm_conj]
        rw [heq]; exact hpos_int
      have hcen_int : (∫ t in (-1 : ℝ)..1, 1 / ‖(σ₁ : ℂ) + (t : ℂ) * I‖) ≤ 20 := by
        calc _ ≤ ∫ _t in (-1 : ℝ)..1, (10 : ℝ) :=
              intervalIntegral.integral_mono_on (by norm_num) (hc_inv.intervalIntegrable _ _)
                intervalIntegrable_const fun t _ => by
                  rw [one_div]; exact (inv_anti₀ (by norm_num) (hns_lo t)).trans_eq (by norm_num)
          _ = 20 := by rw [intervalIntegral.integral_const, smul_eq_mul]; norm_num
      rw [← intervalIntegral.integral_add_adjacent_intervals (hc_inv.intervalIntegrable (-U₀) (-1))
            (hc_inv.intervalIntegrable (-1) U₀),
          ← intervalIntegral.integral_add_adjacent_intervals (hc_inv.intervalIntegrable (-1) 1)
            (hc_inv.intervalIntegrable 1 U₀)]
      have h1U : 1 ≤ U₀ ^ η := Real.one_le_rpow hU₀_ge1 hη0.le
      calc _ ≤ U₀ ^ η / η + (20 + U₀ ^ η / η) := add_le_add hneg_int (add_le_add hcen_int hpos_int)
        _ = 20 + (2 / η) * U₀ ^ η := by ring
        _ ≤ 20 * U₀ ^ η + (2 / η) * U₀ ^ η := by linarith only [h1U]
        _ = (20 + 2 / η) * U₀ ^ η := by ring
    have hI2_le : (∫ t in (-U₀)..U₀, (1 + |t|) ^ (1 - β) / ‖(σ₁ : ℂ) + (t : ℂ) * I‖) ≤
        40 + 4 * U₀ ^ (1 - β) / (1 - β) := by
      have hpos_int : (∫ t in (1 : ℝ)..U₀, (1 + |t|) ^ (1 - β) / ‖(σ₁ : ℂ) + (t : ℂ) * I‖) ≤
          2 * U₀ ^ (1 - β) / (1 - β) := by
        have hc_p : ContinuousOn (fun t : ℝ => 2 * t ^ (-β)) (Set.uIcc 1 U₀) := fun t ht => by
          rw [Set.uIcc_of_le hU₀_ge1] at ht
          exact (continuousAt_const.mul
            (Real.continuousAt_rpow_const t (-β) (Or.inl (by linarith [ht.1])))).continuousWithinAt
        calc _ ≤ ∫ t in (1 : ℝ)..U₀, 2 * t ^ (-β) :=
              intervalIntegral.integral_mono_on hU₀_ge1 (hc_z.intervalIntegrable _ _)
                hc_p.intervalIntegrable fun t ht => by
                  have ht0 : 0 < t := by linarith [ht.1]
                  rw [abs_of_pos ht0]
                  have h1t : (1 + t) ^ (1 - β) ≤ 2 * t ^ (1 - β) := by
                    have h := Real.rpow_le_rpow (by linarith) (show 1 + t ≤ 2 * t by linarith [ht.1])
                      (by linarith : 0 ≤ 1 - β)
                    rw [Real.mul_rpow (by norm_num) ht0.le] at h
                    exact h.trans (mul_le_mul_of_nonneg_right
                      ((Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith : 1 - β ≤ 1)).trans
                        (by norm_num)) (by positivity))
                  calc (1 + t) ^ (1 - β) / ‖(σ₁ : ℂ) + (t : ℂ) * I‖
                      ≤ 2 * t ^ (1 - β) / t :=
                        div_le_div₀ (by positivity) h1t ht0 ((le_abs_self t).trans (hns_im t))
                    _ = 2 * t ^ (-β) := by
                        rw [mul_div_assoc, div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add ht0]
                        congr 2; ring
          _ = 2 * (U₀ ^ (1 - β) - 1) / (1 - β) := by
              have hF : ∀ t ∈ Set.uIcc (1 : ℝ) U₀,
                  HasDerivAt (fun x : ℝ => 2 * x ^ (1 - β) / (1 - β)) (2 * t ^ (-β)) t := by
                intro t ht; rw [Set.uIcc_of_le hU₀_ge1] at ht
                refine (((Real.hasDerivAt_rpow_const (Or.inl (by linarith [ht.1]))).const_mul 2).div_const
                  (1 - β)).congr_deriv ?_
                rw [show 1 - β - 1 = -β by ring]; field_simp [show 1 - β ≠ 0 by linarith]
              rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hc_p.intervalIntegrable,
                Real.one_rpow]; ring
          _ ≤ 2 * U₀ ^ (1 - β) / (1 - β) :=
              div_le_div_of_nonneg_right (by linarith) (by linarith)
      have hneg_int : (∫ t in (-U₀)..(-1 : ℝ), (1 + |t|) ^ (1 - β) / ‖(σ₁ : ℂ) + (t : ℂ) * I‖) ≤
          2 * U₀ ^ (1 - β) / (1 - β) := by
        have heq : (∫ t in (-U₀)..(-1 : ℝ), (1 + |t|) ^ (1 - β) / ‖(σ₁ : ℂ) + (t : ℂ) * I‖) =
            ∫ t in (1 : ℝ)..U₀, (1 + |t|) ^ (1 - β) / ‖(σ₁ : ℂ) + (t : ℂ) * I‖ := by
          have h := intervalIntegral.integral_comp_neg (a := (1 : ℝ)) (b := U₀)
            (fun t : ℝ => (1 + |t|) ^ (1 - β) / ‖(σ₁ : ℂ) + (t : ℂ) * I‖)
          rw [← h]; refine intervalIntegral.integral_congr fun t _ => ?_
          rw [abs_neg]; congr 1
          have : (σ₁ : ℂ) + ((-t : ℝ) : ℂ) * I = starRingEnd ℂ ((σ₁ : ℂ) + (t : ℂ) * I) := by
            simp [Complex.conj_ofReal]
          rw [this, Complex.norm_conj]
        rw [heq]; exact hpos_int
      have hcen_int : (∫ t in (-1 : ℝ)..1, (1 + |t|) ^ (1 - β) / ‖(σ₁ : ℂ) + (t : ℂ) * I‖) ≤ 40 := by
        calc _ ≤ ∫ _t in (-1 : ℝ)..1, (20 : ℝ) :=
              intervalIntegral.integral_mono_on (by norm_num) (hc_z.intervalIntegrable _ _)
                intervalIntegrable_const fun t ht => by
                  have h1 : (1 + |t|) ^ (1 - β) ≤ 2 :=
                    (Real.rpow_le_rpow (by positivity) (show 1 + |t| ≤ 2 by linarith [abs_le.mpr ht]) (by linarith)).trans
                      ((Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith : 1 - β ≤ 1)).trans (by norm_num))
                  exact (div_le_div₀ (by norm_num) h1 (by norm_num) (hns_lo t)).trans_eq (by norm_num)
          _ = 40 := by rw [intervalIntegral.integral_const, smul_eq_mul]; norm_num
      rw [← intervalIntegral.integral_add_adjacent_intervals (hc_z.intervalIntegrable (-U₀) (-1))
            (hc_z.intervalIntegrable (-1) U₀),
          ← intervalIntegral.integral_add_adjacent_intervals (hc_z.intervalIntegrable (-1) 1)
            (hc_z.intervalIntegrable 1 U₀)]
      calc _ ≤ 2 * U₀ ^ (1 - β) / (1 - β) + (40 + 2 * U₀ ^ (1 - β) / (1 - β)) := add_le_add hneg_int (add_le_add hcen_int hpos_int)
        _ = 40 + 4 * U₀ ^ (1 - β) / (1 - β) := by ring
    have hrem_term : (C_iz * (C_em + 3) * 2 * X ^ (σ₁ / 2) * (1 + U₀) ^ η) * ((20 + 2 / η) * U₀ ^ η) ≤
        C_rem * X ^ (1 / 5 - δ / 2) := by
      have h1U : (1 + U₀) ^ η ≤ 2 * U₀ ^ η := by
        have h := Real.rpow_le_rpow (by linarith) (show 1 + U₀ ≤ 2 * U₀ by linarith) hη0.le
        rw [Real.mul_rpow (by norm_num) (by linarith)] at h
        exact h.trans (mul_le_mul_of_nonneg_right
          ((Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith : η ≤ 1)).trans (by norm_num))
          (by positivity))
      have hU2 : U₀ ^ η * U₀ ^ η ≤ 2 * X ^ η := by
        rw [← Real.rpow_add (by linarith : 0 < U₀), show η + η = 2 * η by ring]
        calc U₀ ^ (2 * η) ≤ (8 * Real.sqrt X) ^ (2 * η) :=
              Real.rpow_le_rpow (by linarith) hU₀_hi (by linarith)
          _ = (8 : ℝ) ^ (2 * η) * X ^ η := by
              rw [Real.mul_rpow (by norm_num) (Real.sqrt_nonneg X), Real.sqrt_eq_rpow,
                ← Real.rpow_mul hX_pos.le]; congr 2; ring
          _ ≤ 2 * X ^ η := mul_le_mul_of_nonneg_right
              ((Real.rpow_le_rpow_of_exponent_le (by norm_num) (by dsimp only [η]; linarith : 2 * η ≤ 1 / 3)).trans
                (by rw [show (8 : ℝ) = 2 ^ 3 by norm_num, ← Real.rpow_natCast (2 : ℝ) 3,
                  ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num)) (by positivity)
      have hXneg : X ^ (σ₁ / 2) * X ^ η ≤ 1 := by
        rw [← Real.rpow_add hX_pos]
        exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by dsimp only [σ₁, η]; linarith)
      calc _ ≤ (C_iz * (C_em + 3) * 2 * X ^ (σ₁ / 2) * (2 * U₀ ^ η)) * ((20 + 2 / η) * U₀ ^ η) := by gcongr
        _ = 4 * C_iz * (C_em + 3) * (20 + 2 / η) * (X ^ (σ₁ / 2) * (U₀ ^ η * U₀ ^ η)) := by ring
        _ ≤ 4 * C_iz * (C_em + 3) * (20 + 2 / η) * (X ^ (σ₁ / 2) * (2 * X ^ η)) := by gcongr
        _ = C_rem * (X ^ (σ₁ / 2) * X ^ η) := by dsimp only [C_rem]; ring
        _ ≤ C_rem * 1 := mul_le_mul_of_nonneg_left hXneg (by positivity)
        _ ≤ C_rem * X ^ (1 / 5 - δ / 2) := mul_le_mul_of_nonneg_left
            (Real.one_le_rpow (by linarith) (by linarith)) (by positivity)
    have hzet_term : (C_iz * C_z * X ^ σ₁) * (40 + 4 * U₀ ^ (1 - β) / (1 - β)) ≤
        C_zet * X ^ (1 / 5 - δ / 2) := by
      have hX1 : X ^ σ₁ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) hσhi.le
      have hXU : X ^ σ₁ * U₀ ^ (1 - β) ≤ 8 * X ^ (1 / 5 - δ / 2) := by
        calc X ^ σ₁ * U₀ ^ (1 - β) ≤ X ^ σ₁ * (8 * Real.sqrt X) ^ (1 - β) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) hU₀_hi (by linarith)) (by positivity)
          _ = (8 : ℝ) ^ (1 - β) * (X ^ σ₁ * X ^ ((1 - β) / 2)) := by
              rw [Real.mul_rpow (by norm_num) (Real.sqrt_nonneg X), Real.sqrt_eq_rpow,
                ← Real.rpow_mul hX_pos.le]; ring_nf
          _ ≤ 8 * X ^ (1 / 5 - δ / 2) := by
              rw [← Real.rpow_add hX_pos]
              refine mul_le_mul
                ((Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith : 1 - β ≤ 1)).trans (by norm_num))
                (Real.rpow_le_rpow_of_exponent_le (by linarith) (by dsimp only [σ₁, η]; linarith))
                (by positivity) (by norm_num)
      calc (C_iz * C_z * X ^ σ₁) * (40 + 4 * U₀ ^ (1 - β) / (1 - β))
          = 40 * C_iz * C_z * X ^ σ₁ + 4 * C_iz * C_z * (X ^ σ₁ * U₀ ^ (1 - β)) / (1 - β) := by ring
        _ ≤ 40 * C_iz * C_z * 1 + 4 * C_iz * C_z * (8 * X ^ (1 / 5 - δ / 2)) / (1 - β) := by
            refine add_le_add (mul_le_mul_of_nonneg_left hX1 (by positivity)) ?_
            exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hXU (by positivity)) (by linarith)
        _ ≤ 40 * C_iz * C_z * X ^ (1 / 5 - δ / 2) +
              32 * C_iz * C_z / (1 - β) * X ^ (1 / 5 - δ / 2) := by
            have h1 := Real.one_le_rpow (by linarith : 1 ≤ X) (by linarith : 0 ≤ 1 / 5 - δ / 2)
            refine add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity)) (le_of_eq (by ring))
        _ = C_zet * X ^ (1 / 5 - δ / 2) := by dsimp only [C_zet]; ring
    rw [norm_mul, show ‖1 / (2 * (Real.pi : ℂ))‖ = 1 / (2 * Real.pi) by
      simp [abs_of_pos Real.pi_pos]]
    have hcoef : (1 / (2 * Real.pi) : ℝ) ≤ 1 := by
      rw [div_le_one (by linarith [Real.pi_gt_three])]; linarith [Real.pi_gt_three]
    have hint_le : ‖∫ t in (-U₀)..U₀, f ((σ₁ : ℂ) + (t : ℂ) * I)‖ ≤
        (C_rem + C_zet) * X ^ (1 / 5 - δ / 2) := by
      refine (intervalIntegral.norm_integral_le_integral_norm (by linarith)).trans ?_
      have hmono := intervalIntegral.integral_mono_on (μ := volume) (by linarith)
        (hcf_vert.norm.intervalIntegrable (-U₀) U₀)
        (((hc_inv.intervalIntegrable (-U₀) U₀).const_mul _).add ((hc_z.intervalIntegrable (-U₀) U₀).const_mul _))
        hbd_pt
      rw [intervalIntegral.integral_add ((hc_inv.intervalIntegrable (-U₀) U₀).const_mul _)
          ((hc_z.intervalIntegrable (-U₀) U₀).const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
      refine hmono.trans ?_
      calc _ ≤ (C_iz * (C_em + 3) * 2 * X ^ (σ₁ / 2) * (1 + U₀) ^ η) * ((20 + 2 / η) * U₀ ^ η) +
            (C_iz * C_z * X ^ σ₁) * (40 + 4 * U₀ ^ (1 - β) / (1 - β)) := by gcongr
        _ ≤ _ := by linarith
    exact (mul_le_of_le_one_left (norm_nonneg _) hcoef).trans hint_le
  -- Tail integral on [U₀, T] and [-T, -U₀]
  exact hmid_int
