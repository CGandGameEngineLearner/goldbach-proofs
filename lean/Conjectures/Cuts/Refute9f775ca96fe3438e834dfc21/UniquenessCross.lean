import Mathlib
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.DomainAndBessel
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.RadialSolution
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.DiskIBP
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.EulerLagrange
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.EulerLagrangeStrong
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.AnalyticExt
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.PhaseAndCoulomb
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.DirichletGreen
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.DirichletGreenBase
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.DirichletGreenPDE
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.DirichletGreenL2
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.ClearingOutBase
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.ClearingOut
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.UniquenessGrid
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.UniquenessBase

namespace SingleWellRefute

open Set MeasureTheory Filter Topology Metric
open scoped ContDiff Classical

lemma sq_add_le_two (a b : ℝ) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

lemma integrableOn_finset_sum_eq {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} (t : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ t, IntegrableOn (f i) s μ) :
    IntegrableOn (fun x => ∑ i ∈ t, f i x) s μ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have hEq : (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hEq]
    exact (hf a (Finset.mem_insert_self a t)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma setIntegral_finset_sum_eq {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} (t : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ t, IntegrableOn (f i) s μ) :
    ∫ x in s, (∑ i ∈ t, f i x) ∂μ = ∑ i ∈ t, ∫ x in s, f i x ∂μ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have hEq : (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hEq, Finset.sum_insert ha,
        integral_add (hf a (Finset.mem_insert_self a t))
          (integrableOn_finset_sum_eq t f fun i hi => hf i (Finset.mem_insert_of_mem hi)),
        ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

lemma pot_pointwise_bound {K h f ρ u : ℝ} (hK : 0 < K) (hhK : h ^ 4 ≤ K)
    (hu : u ^ 2 = f ^ 2 * ρ ^ 2) (hfb : |1 - f ^ 2| ≤ 4 * h ^ 2 / K ^ 2) :
    K ^ 2 * (1 - u ^ 2) ^ 2 / 8 ≤ 4 / K + K ^ 2 / 4 * f ^ 4 * (1 - ρ ^ 2) ^ 2 := by
  have hsq1 : (1 - f ^ 2) ^ 2 ≤ (4 * h ^ 2 / K ^ 2) ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) hfb 2
    rwa [sq_abs] at this
  have hterm1 : K ^ 2 / 4 * (1 - f ^ 2) ^ 2 ≤ 4 / K := by
    calc K ^ 2 / 4 * (1 - f ^ 2) ^ 2
        ≤ K ^ 2 / 4 * (4 * h ^ 2 / K ^ 2) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq1 (by positivity)
      _ = 4 * h ^ 4 / K ^ 2 := by field_simp [hK.ne']
      _ ≤ 4 * K / K ^ 2 := by
            exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hhK (by norm_num)) (by positivity)
      _ = 4 / K := by field_simp [hK.ne']
  rw [hu, show 1 - f ^ 2 * ρ ^ 2 = (1 - f ^ 2) + f ^ 2 * (1 - ρ ^ 2) by ring]
  have hsq2 : ((1 - f ^ 2) + f ^ 2 * (1 - ρ ^ 2)) ^ 2 ≤
      2 * (1 - f ^ 2) ^ 2 + 2 * (f ^ 2 * (1 - ρ ^ 2)) ^ 2 := sq_add_le_two _ _
  have hmul : K ^ 2 / 8 * ((1 - f ^ 2) + f ^ 2 * (1 - ρ ^ 2)) ^ 2 ≤
      K ^ 2 / 8 * (2 * (1 - f ^ 2) ^ 2 + 2 * (f ^ 2 * (1 - ρ ^ 2)) ^ 2) :=
    mul_le_mul_of_nonneg_left hsq2 (by positivity)
  have heqL : K ^ 2 * ((1 - f ^ 2) + f ^ 2 * (1 - ρ ^ 2)) ^ 2 / 8 =
      K ^ 2 / 8 * ((1 - f ^ 2) + f ^ 2 * (1 - ρ ^ 2)) ^ 2 := by ring
  have heqR : K ^ 2 / 8 * (2 * (1 - f ^ 2) ^ 2 + 2 * (f ^ 2 * (1 - ρ ^ 2)) ^ 2) =
      K ^ 2 / 4 * (1 - f ^ 2) ^ 2 + K ^ 2 / 4 * f ^ 4 * (1 - ρ ^ 2) ^ 2 := by ring
  linarith only [hterm1, hmul, heqL, heqR]

lemma bad_dilated_bd {d : ℝ} (hd_pos : 0 < d) (hd_sm : d ≤ 1 / 4)
    {b q : ℤ × ℤ} {z : ℂ} (hz : z ∈ closure unitDisk)
    (hx1 : (b.1 : ℝ) * d ≤ z.re) (hx2 : z.re ≤ ((b.1 : ℝ) + 1) * d)
    (hy1 : (b.2 : ℝ) * d ≤ z.im) (hy2 : z.im ≤ ((b.2 : ℝ) + 1) * d)
    (hq1 : (-1 : ℤ) ≤ q.1 ∧ q.1 ≤ 1) (hq2 : (-1 : ℤ) ≤ q.2 ∧ q.2 ≤ 1) :
    |((b.1 + q.1 : ℤ) : ℝ) * d| ≤ 2 ∧ |((b.2 + q.2 : ℤ) : ℝ) * d| ≤ 2 := by
  have hz_n : ‖z‖ ≤ 1 := by rwa [unitDisk_closure, mem_closedBall_zero_iff] at hz
  have hzr := abs_le.1 ((Complex.abs_re_le_norm z).trans hz_n)
  have hzi := abs_le.1 ((Complex.abs_im_le_norm z).trans hz_n)
  have hq1r : (-1 : ℝ) ≤ (q.1 : ℝ) ∧ (q.1 : ℝ) ≤ 1 := ⟨by exact_mod_cast hq1.1, by exact_mod_cast hq1.2⟩
  have hq2r : (-1 : ℝ) ≤ (q.2 : ℝ) ∧ (q.2 : ℝ) ≤ 1 := ⟨by exact_mod_cast hq2.1, by exact_mod_cast hq2.2⟩
  constructor
  · push_cast
    exact abs_le.2 ⟨by linarith only [hx2, hzr.1, hd_sm, mul_le_mul_of_nonneg_right hq1r.1 hd_pos.le],
      by linarith only [hx1, hzr.2, hd_sm, mul_le_mul_of_nonneg_right hq1r.2 hd_pos.le]⟩
  · push_cast
    exact abs_le.2 ⟨by linarith only [hy2, hzi.1, hd_sm, mul_le_mul_of_nonneg_right hq2r.1 hd_pos.le],
      by linarith only [hy1, hzi.2, hd_sm, mul_le_mul_of_nonneg_right hq2r.2 hd_pos.le]⟩

lemma sixteen_le_inv_two_e14 {K : ℝ} (hK_16 : (10 : ℝ) ^ 16 ≤ K) :
    16 / K ^ 3 ≤ 1 / (2 * (10 : ℝ) ^ 14) := by
  have h1 : (1 : ℝ) ≤ K := le_trans (by norm_num) hK_16
  have h2 : K ≤ K ^ 2 := by nlinarith only [h1]
  have h3 : K ^ 2 ≤ K ^ 3 := by nlinarith only [h1, h2]
  have hK3 : (10 : ℝ) ^ 16 ≤ K ^ 3 := by linarith only [hK_16, h2, h3]
  have h16_pos : (0 : ℝ) < (10 : ℝ) ^ 16 := by norm_num
  calc 16 / K ^ 3
      ≤ 16 / (10 : ℝ) ^ 16 := div_le_div_of_nonneg_left (by norm_num) h16_pos hK3
    _ ≤ 1 / (2 * (10 : ℝ) ^ 14) := by norm_num

lemma eq_zero_of_cont_nonneg_int_zero {f : ℂ → ℝ} (hf_c : Continuous f)
    (hf_nn : ∀ z ∈ unitDisk, 0 ≤ f z) (hf_int0 : ∫ z in unitDisk, f z = 0) :
    ∀ z ∈ unitDisk, f z = 0 := fun z hz => by
  by_contra hne
  have hpos : 0 < f z := lt_of_le_of_ne (hf_nn z hz) (Ne.symm hne)
  have hopen : IsOpen {w ∈ unitDisk | f z / 2 < f w} :=
    unitDisk_isOpen.inter (isOpen_lt continuous_const hf_c)
  obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.1 hopen z ⟨hz, by linarith⟩
  have hfin : IsFiniteMeasure (volume.restrict (ball z ε)) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact lt_of_le_of_lt (measure_mono (μ := volume) ball_subset_closedBall)
          (isCompact_closedBall z ε).measure_lt_top⟩
  have hiF : IntegrableOn f unitDisk volume := hint_unitDisk_of_cont hf_c
  have hsub_u : ball z ε ⊆ unitDisk := fun w hw => (hε_sub hw).1
  have h1 := setIntegral_mono_on (integrable_const (f z / 2)) (hiF.mono_set hsub_u)
    measurableSet_ball fun w hw => (hε_sub hw).2.le
  have h2 := setIntegral_mono_set hiF
    ((ae_restrict_iff' unitDisk_isOpen.measurableSet).2 (Eventually.of_forall hf_nn))
    (Eventually.of_forall hsub_u)
  rw [setIntegral_const, smul_eq_mul, mul_comm] at h1
  have hvp : 0 < volume.real (ball z ε) := by rw [volume_real_ball z hε_pos.le]; positivity
  linarith only [hf_int0, h1, h2, mul_pos (half_pos hpos) hvp]

lemma zero_of_sum4_zero {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hsum : a + b + c + d = 0) : c = 0 ∧ d = 0 :=
  ⟨by linarith only [ha, hb, hc, hd, hsum], by linarith only [ha, hb, hc, hd, hsum]⟩

lemma e0_cont {K : ℝ} {U : Field} {f₀ B₀ ρe ψx ψy : ℂ → ℝ}
    (hf0_cd : ContDiff ℝ 2 f₀) (hB0_cd : ContDiff ℝ 2 B₀) (hρe_cd : ContDiff ℝ 2 ρe)
    (hψx_cd : ContDiff ℝ 1 ψx) (hψy_cd : ContDiff ℝ 1 ψy) (hU : okF U) :
    Continuous (fun z =>
      f₀ z ^ 2 * (dx ρe z ^ 2 + dy ρe z ^ 2) + f₀ z ^ 2 * ρe z ^ 2 * (ψx z ^ 2 + ψy z ^ 2) +
        (magB U z - B₀ z) ^ 2 + K ^ 2 / 4 * f₀ z ^ 4 * (1 - ρe z ^ 2) ^ 2) :=
  ((((hf0_cd.continuous.pow 2).mul (((contDiff_dx (n := 1) hρe_cd).continuous.pow 2).add
      ((contDiff_dy (n := 1) hρe_cd).continuous.pow 2))).add
    (((hf0_cd.continuous.pow 2).mul (hρe_cd.continuous.pow 2)).mul
      ((hψx_cd.continuous.pow 2).add (hψy_cd.continuous.pow 2)))).add
    (((contDiff_top_magB hU).continuous.sub hB0_cd.continuous).pow 2)).add
    ((continuous_const.mul (hf0_cd.continuous.pow 4)).mul ((continuous_const.sub (hρe_cd.continuous.pow 2)).pow 2))

lemma int_pot_le_E0 {K : ℝ} {U : Field} {f₀ B₀ ρe ψx ψy : ℂ → ℝ}
    (hf0_cd : ContDiff ℝ 2 f₀) (hB0_cd : ContDiff ℝ 2 B₀) (hρe_cd : ContDiff ℝ 2 ρe)
    (hψx_cd : ContDiff ℝ 1 ψx) (hψy_cd : ContDiff ℝ 1 ψy) (hU : okF U) :
    ∫ w in unitDisk, K ^ 2 / 4 * f₀ w ^ 4 * (1 - ρe w ^ 2) ^ 2 ≤
      ∫ z in unitDisk,
        f₀ z ^ 2 * (dx ρe z ^ 2 + dy ρe z ^ 2) + f₀ z ^ 2 * ρe z ^ 2 * (ψx z ^ 2 + ψy z ^ 2) +
          (magB U z - B₀ z) ^ 2 + K ^ 2 / 4 * f₀ z ^ 4 * (1 - ρe z ^ 2) ^ 2 :=
  setIntegral_mono_on
    (hint_unitDisk_of_cont ((continuous_const.mul (hf0_cd.continuous.pow 4)).mul
      ((continuous_const.sub (hρe_cd.continuous.pow 2)).pow 2)))
    (hint_unitDisk_of_cont (e0_cont hf0_cd hB0_cd hρe_cd hψx_cd hψy_cd hU))
    unitDisk_isOpen.measurableSet fun z _ => by
      linarith only [show 0 ≤ f₀ z ^ 2 * (dx ρe z ^ 2 + dy ρe z ^ 2) by positivity,
        show 0 ≤ f₀ z ^ 2 * ρe z ^ 2 * (ψx z ^ 2 + ψy z ^ 2) by positivity,
        sq_nonneg (magB U z - B₀ z)]

lemma int_psi_le_E0 {K : ℝ} {U : Field} {f₀ B₀ ρe ψx ψy : ℂ → ℝ}
    (hf0_cd : ContDiff ℝ 2 f₀) (hB0_cd : ContDiff ℝ 2 B₀) (hρe_cd : ContDiff ℝ 2 ρe)
    (hψx_cd : ContDiff ℝ 1 ψx) (hψy_cd : ContDiff ℝ 1 ψy) (hU : okF U) :
    ∫ z in unitDisk, f₀ z ^ 2 * ρe z ^ 2 * (ψx z ^ 2 + ψy z ^ 2) ≤
      ∫ z in unitDisk,
        f₀ z ^ 2 * (dx ρe z ^ 2 + dy ρe z ^ 2) + f₀ z ^ 2 * ρe z ^ 2 * (ψx z ^ 2 + ψy z ^ 2) +
          (magB U z - B₀ z) ^ 2 + K ^ 2 / 4 * f₀ z ^ 4 * (1 - ρe z ^ 2) ^ 2 :=
  setIntegral_mono_on
    (hint_unitDisk_of_cont (((hf0_cd.continuous.pow 2).mul (hρe_cd.continuous.pow 2)).mul
      ((hψx_cd.continuous.pow 2).add (hψy_cd.continuous.pow 2))))
    (hint_unitDisk_of_cont (e0_cont hf0_cd hB0_cd hρe_cd hψx_cd hψy_cd hU))
    unitDisk_isOpen.measurableSet fun z _ => by
      linarith only [show 0 ≤ f₀ z ^ 2 * (dx ρe z ^ 2 + dy ρe z ^ 2) by positivity,
        sq_nonneg (magB U z - B₀ z),
        show 0 ≤ K ^ 2 / 4 * f₀ z ^ 4 * (1 - ρe z ^ 2) ^ 2 by positivity]

private lemma e0_out_bound {K h r d t E₀ : ℝ} {U : Field}
    {f₀ B₀ A0x A0y χe ρe ψx ψy crossFn : ℂ → ℝ} {S_bad S_big : Finset (ℤ × ℤ)} {T_w : Set ℂ}
    (hU : okF U) (hh : 0 < h) (h8 : 8 * h ≤ K) (hr_lt1 : r < 1) (hr_pos : 0 < r) (hr_ge_d : 1 - d / 4 ≤ r)
    (ht : 0 < t ∧ t ≤ d / 2) (hTw_m : MeasurableSet T_w)
    (hTw_def : T_w = (fun z : ℂ => (r : ℂ) * z) '' {z : ℂ | ∃ p ∈ S_big,
      (p.1 : ℝ) * d - t ≤ z.re ∧ z.re ≤ ((p.1 : ℝ) + 1) * d + t ∧
      (p.2 : ℝ) * d - t ≤ z.im ∧ z.im ≤ ((p.2 : ℝ) + 1) * d + t})
    (hcross_def : crossFn = fun z => 2 * f₀ z ^ 2 * (1 - ρe z ^ 2) * (A0x z * ψx z + A0y z * ψy z))
    (hcr_c : Continuous crossFn)
    (hf0_cd : ContDiff ℝ 2 f₀) (hB0_cd : ContDiff ℝ 2 B₀) (hρe_cd : ContDiff ℝ 2 ρe)
    (hψx_cd : ContDiff ℝ 1 ψx) (hψy_cd : ContDiff ℝ 1 ψy)
    (hE0_def : E₀ = ∫ z in unitDisk,
      f₀ z ^ 2 * (dx ρe z ^ 2 + dy ρe z ^ 2) + f₀ z ^ 2 * ρe z ^ 2 * (ψx z ^ 2 + ψy z ^ 2) +
        (magB U z - B₀ z) ^ 2 + K ^ 2 / 4 * f₀ z ^ 4 * (1 - ρe z ^ 2) ^ 2)
    (hS_bad_cover : ∀ z ∈ closure unitDisk, ‖U.1 z‖ < 1 / 2 →
      ∃ p ∈ S_bad, (p.1 : ℝ) * d ≤ z.re ∧ z.re ≤ ((p.1 : ℝ) + 1) * d ∧
        (p.2 : ℝ) * d ≤ z.im ∧ z.im ≤ ((p.2 : ℝ) + 1) * d)
    (hS_big_mem : ∀ p ∈ S_bad, ∀ q : ℤ × ℤ, (-1 : ℤ) ≤ q.1 → q.1 ≤ 1 → (-1 : ℤ) ≤ q.2 → q.2 ≤ 1 →
      (p.1 + q.1, p.2 + q.2) ∈ S_big)
    (hU_eq_cl : ∀ z ∈ closure unitDisk, U.1 z = (f₀ z * ρe z : ℝ) * Complex.exp ((χe z : ℂ) * Complex.I))
    (hA0_bd : ∀ z ∈ closure unitDisk, A0x z ^ 2 + A0y z ^ 2 ≤ h ^ 2 / 4) :
    |∫ w in ball (0 : ℂ) r \ T_w, crossFn w| ≤ E₀ / 2 := by
  have hmem_Tw : ∀ z, (∃ p ∈ S_big, (p.1 : ℝ) * d - t ≤ z.re ∧ z.re ≤ ((p.1 : ℝ) + 1) * d + t ∧
      (p.2 : ℝ) * d - t ≤ z.im ∧ z.im ≤ ((p.2 : ℝ) + 1) * d + t) → (r : ℂ) * z ∈ T_w := fun z hz => by
    rw [hTw_def]; exact ⟨z, hz, rfl⟩
  have hcr_at : ∀ w, crossFn w = 2 * f₀ w ^ 2 * (1 - ρe w ^ 2) * (A0x w * ψx w + A0y w * ψy w) := fun w => by
    rw [hcross_def]
  calc |∫ w in ball (0 : ℂ) r \ T_w, crossFn w|
      ≤ ∫ w in ball (0 : ℂ) r \ T_w, |crossFn w| := abs_integral_le_integral_abs
    _ ≤ ∫ w in ball (0 : ℂ) r \ T_w, (1 / 2 * (f₀ w ^ 2 * ρe w ^ 2 * (ψx w ^ 2 + ψy w ^ 2)) +
          1 / 2 * (K ^ 2 / 4 * f₀ w ^ 4 * (1 - ρe w ^ 2) ^ 2)) := by
        refine setIntegral_mono_on ((hint_unitDisk_of_cont hcr_c).mono_set (sdiff_subset.trans (ball_subset_ball hr_lt1.le))).abs
          (hint_unitDisk_of_cont ((((hf0_cd.continuous.pow 2).mul (hρe_cd.continuous.pow 2)).mul ((hψx_cd.continuous.pow 2).add (hψy_cd.continuous.pow 2))).const_mul (1 / 2) |>.add
            (((continuous_const.mul (hf0_cd.continuous.pow 4)).mul ((continuous_const.sub (hρe_cd.continuous.pow 2)).pow 2)).const_mul (1 / 2)))
            |>.mono_set (sdiff_subset.trans (ball_subset_ball hr_lt1.le)))
          (measurableSet_ball.diff hTw_m) fun w hw => ?_
        have hwD : w ∈ unitDisk := ball_subset_ball hr_lt1.le hw.1
        have hge_half : 1 / 2 ≤ ‖U.1 w‖ := by
          by_contra hlt; push Not at hlt
          obtain ⟨p, hp, hx1, hx2, hy1, hy2⟩ := hS_bad_cover w (subset_closure hwD) hlt
          set z : ℂ := ((r⁻¹ : ℝ) : ℂ) * w
          have hdiff_n : ‖z - w‖ ≤ d / 4 := by
            rw [show z - w = (((1 - r) / r : ℝ) : ℂ) * w by dsimp only [z]; push_cast; field_simp [hr_pos.ne'],
                norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (by linarith) hr_pos.le)]
            have hwn : ‖w‖ < r := by simpa [mem_ball_zero_iff] using hw.1
            calc (1 - r) / r * ‖w‖ ≤ (1 - r) / r * r := by gcongr
              _ = 1 - r := div_mul_cancel₀ _ hr_pos.ne'
              _ ≤ d / 4 := by linarith
          have hxr := abs_le.1 ((Complex.abs_re_le_norm (z - w)).trans hdiff_n)
          have hyi := abs_le.1 ((Complex.abs_im_le_norm (z - w)).trans hdiff_n)
          rw [Complex.sub_re] at hxr; rw [Complex.sub_im] at hyi
          set dx_i : ℤ := if z.re < (p.1 : ℝ) * d then -1 else if ((p.1 : ℝ) + 1) * d < z.re then 1 else 0
          set dy_i : ℤ := if z.im < (p.2 : ℝ) * d then -1 else if ((p.2 : ℝ) + 1) * d < z.im then 1 else 0
          have hp_big : (p.1 + dx_i, p.2 + dy_i) ∈ S_big := hS_big_mem p hp (dx_i, dy_i) (by dsimp only [dx_i]; split_ifs <;> omega) (by dsimp only [dx_i]; split_ifs <;> omega) (by dsimp only [dy_i]; split_ifs <;> omega) (by dsimp only [dy_i]; split_ifs <;> omega)
          refine hw.2 (hmem_Tw z ⟨(p.1 + dx_i, p.2 + dy_i), hp_big, ?_, ?_, ?_, ?_⟩ |> fun h => by
            rwa [show (r : ℂ) * z = w by dsimp only [z]; simp [hr_pos.ne']] at h)
          · dsimp only [dx_i]; split_ifs with h1 h2 <;> push_cast <;> linarith [ht.1]
          · dsimp only [dx_i]; split_ifs with h1 h2 <;> push_cast <;> linarith [ht.1]
          · dsimp only [dy_i]; split_ifs with h1 h2 <;> push_cast <;> linarith [ht.1]
          · dsimp only [dy_i]; split_ifs with h1 h2 <;> push_cast <;> linarith [ht.1]
        have hfρ_sq : 1 / 4 ≤ f₀ w ^ 2 * ρe w ^ 2 := by
          have hn : ‖U.1 w‖ ^ 2 = f₀ w ^ 2 * ρe w ^ 2 := by
            rw [hU_eq_cl w (subset_closure hwD), norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
                Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring
          rw [← hn]; nlinarith
        have hA2 := hA0_bd w (subset_closure hwD)
        have hcs : (A0x w * ψx w + A0y w * ψy w) ^ 2 ≤ (A0x w ^ 2 + A0y w ^ 2) * (ψx w ^ 2 + ψy w ^ 2) := by
          nlinarith [sq_nonneg (A0x w * ψy w - A0y w * ψx w)]
        have hyoung : 2 * |f₀ w ^ 2 * (1 - ρe w ^ 2) * (A0x w * ψx w + A0y w * ψy w)| ≤
            1 / 2 * (f₀ w ^ 2 * ρe w ^ 2 * (ψx w ^ 2 + ψy w ^ 2)) +
            1 / 2 * (K ^ 2 / 4 * f₀ w ^ 4 * (1 - ρe w ^ 2) ^ 2) := by
          set a := f₀ w ^ 2 * ρe w ^ 2 * (ψx w ^ 2 + ψy w ^ 2)
          set b := K ^ 2 / 4 * f₀ w ^ 4 * (1 - ρe w ^ 2) ^ 2
          have hab_sq : (2 * |f₀ w ^ 2 * (1 - ρe w ^ 2) * (A0x w * ψx w + A0y w * ψy w)|) ^ 2 ≤ (1 / 2 * a + 1 / 2 * b) ^ 2 := by
            have h1 : (2 * |f₀ w ^ 2 * (1 - ρe w ^ 2) * (A0x w * ψx w + A0y w * ψy w)|) ^ 2 =
                4 * f₀ w ^ 4 * (1 - ρe w ^ 2) ^ 2 * (A0x w * ψx w + A0y w * ψy w) ^ 2 := by
              rw [mul_pow, sq_abs]; ring
            have h2 : 4 * f₀ w ^ 4 * (1 - ρe w ^ 2) ^ 2 * (A0x w * ψx w + A0y w * ψy w) ^ 2 ≤
                h ^ 2 * f₀ w ^ 4 * (1 - ρe w ^ 2) ^ 2 * (ψx w ^ 2 + ψy w ^ 2) := by
              calc _ ≤ 4 * f₀ w ^ 4 * (1 - ρe w ^ 2) ^ 2 * ((h ^ 2 / 4) * (ψx w ^ 2 + ψy w ^ 2)) := by
                      gcongr; exact hcs.trans (mul_le_mul_of_nonneg_right hA2 (by positivity))
                _ = _ := by ring
            have h3 : h ^ 2 * f₀ w ^ 4 * (1 - ρe w ^ 2) ^ 2 * (ψx w ^ 2 + ψy w ^ 2) ≤
                (1 / 4) * a * b := by
              dsimp only [a, b]
              have hh2 : h ^ 2 ≤ K ^ 2 / 64 := by nlinarith only [h8, hh]
              have hfac : h ^ 2 ≤ K ^ 2 / 16 * (f₀ w ^ 2 * ρe w ^ 2) := by nlinarith
              have : h ^ 2 * (f₀ w ^ 4 * (1 - ρe w ^ 2) ^ 2 * (ψx w ^ 2 + ψy w ^ 2)) ≤
                  (K ^ 2 / 16 * (f₀ w ^ 2 * ρe w ^ 2)) * (f₀ w ^ 4 * (1 - ρe w ^ 2) ^ 2 * (ψx w ^ 2 + ψy w ^ 2)) :=
                mul_le_mul_of_nonneg_right hfac (by positivity)
              linarith
            nlinarith [sq_nonneg (a - b)]
          nlinarith [show 0 ≤ 2 * |f₀ w ^ 2 * (1 - ρe w ^ 2) * (A0x w * ψx w + A0y w * ψy w)| by positivity,
            show 0 ≤ 1 / 2 * a + 1 / 2 * b by positivity]
        rw [hcr_at w, show |2 * f₀ w ^ 2 * (1 - ρe w ^ 2) * (A0x w * ψx w + A0y w * ψy w)| =
          2 * |f₀ w ^ 2 * (1 - ρe w ^ 2) * (A0x w * ψx w + A0y w * ψy w)| by
          rw [show 2 * f₀ w ^ 2 * (1 - ρe w ^ 2) * (A0x w * ψx w + A0y w * ψy w) =
            2 * (f₀ w ^ 2 * (1 - ρe w ^ 2) * (A0x w * ψx w + A0y w * ψy w)) by ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]]
        exact hyoung
    _ ≤ 1 / 2 * E₀ := by
        rw [hE0_def]
        have hI_out : IntegrableOn (fun w => 1 / 2 * (f₀ w ^ 2 * ρe w ^ 2 * (ψx w ^ 2 + ψy w ^ 2)) +
            1 / 2 * (K ^ 2 / 4 * f₀ w ^ 4 * (1 - ρe w ^ 2) ^ 2)) unitDisk volume :=
          hint_unitDisk_of_cont ((((hf0_cd.continuous.pow 2).mul (hρe_cd.continuous.pow 2)).mul
            ((hψx_cd.continuous.pow 2).add (hψy_cd.continuous.pow 2))).const_mul (1 / 2) |>.add
            (((continuous_const.mul (hf0_cd.continuous.pow 4)).mul
              ((continuous_const.sub (hρe_cd.continuous.pow 2)).pow 2)).const_mul (1 / 2)))
        have hmono := setIntegral_mono_set (s := ball (0 : ℂ) r \ T_w) (t := unitDisk) hI_out
          (ae_of_all _ fun w => add_nonneg
            (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
              (mul_nonneg (mul_nonneg (sq_nonneg (f₀ w)) (sq_nonneg (ρe w)))
                (add_nonneg (sq_nonneg (ψx w)) (sq_nonneg (ψy w)))))
            (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
              (mul_nonneg (mul_nonneg (div_nonneg (sq_nonneg K) (by norm_num : (0 : ℝ) ≤ 4))
                (by rw [show f₀ w ^ 4 = (f₀ w ^ 2) ^ 2 by ring]; exact sq_nonneg _))
                (sq_nonneg (1 - ρe w ^ 2)))))
          (Eventually.of_forall (sdiff_subset.trans (ball_subset_ball hr_lt1.le)))
        refine hmono.trans ?_
        rw [← integral_const_mul]
        refine setIntegral_mono_on
          (hint_unitDisk_of_cont ((((hf0_cd.continuous.pow 2).mul (hρe_cd.continuous.pow 2)).mul ((hψx_cd.continuous.pow 2).add (hψy_cd.continuous.pow 2))).const_mul (1 / 2) |>.add
            (((continuous_const.mul (hf0_cd.continuous.pow 4)).mul ((continuous_const.sub (hρe_cd.continuous.pow 2)).pow 2)).const_mul (1 / 2))))
          ((hint_unitDisk_of_cont (e0_cont hf0_cd hB0_cd hρe_cd hψx_cd hψy_cd hU)).const_mul (1 / 2))
          unitDisk_isOpen.measurableSet fun z _ => by
            linarith only [show 0 ≤ f₀ z ^ 2 * (dx ρe z ^ 2 + dy ρe z ^ 2) by positivity,
              sq_nonneg (magB U z - B₀ z)]
    _ = E₀ / 2 := by ring

private lemma e0_dx_mul_r {B₀ : ℂ → ℝ} (hB0_cd : ContDiff ℝ 2 B₀) (r : ℝ) (z : ℂ) :
    dx (fun w => B₀ ((r : ℂ) * w)) z = r * dx B₀ ((r : ℂ) * z) := by
  have hd := ((hB0_cd.differentiable (by norm_num)).differentiableAt (x := (r : ℂ) * z)).hasFDerivAt
  have hlin : HasDerivAt (fun s : ℝ => (r : ℂ) * (z + (s : ℂ))) (r : ℂ) 0 := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    have : (fun s : ℝ => (r : ℂ) * (z + ((0 + s : ℝ) : ℂ)) - (r : ℂ) * (z + ((0 : ℝ) : ℂ)) - s • (r : ℂ)) = fun _ => 0 := by
      funext s; rw [Complex.real_smul]; push_cast; ring
    rw [this]; exact Asymptotics.isLittleO_zero _ _
  have hd' : HasFDerivAt B₀ (fderiv ℝ B₀ ((r : ℂ) * z)) ((r : ℂ) * (z + ((0 : ℝ) : ℂ))) := by simpa using hd
  unfold dx
  rw [show deriv (fun t : ℝ => B₀ ((r : ℂ) * (z + (t : ℂ)))) 0 =
        deriv (B₀ ∘ fun s : ℝ => (r : ℂ) * (z + (s : ℂ))) 0 from rfl,
      (hd'.comp_hasDerivAt (x := (0 : ℝ)) hlin).deriv,
      show (fderiv ℝ B₀ ((r : ℂ) * z)) (r : ℂ) = (fderiv ℝ B₀ ((r : ℂ) * z)) (r • (1 : ℂ)) by
        congr 1; simp [Complex.real_smul],
      map_smul, smul_eq_mul,
      ← dx_eq_fderiv ((hB0_cd.differentiable (by norm_num)).differentiableAt (x := (r : ℂ) * z))]
  rfl

private lemma e0_dy_mul_r {B₀ : ℂ → ℝ} (hB0_cd : ContDiff ℝ 2 B₀) (r : ℝ) (z : ℂ) :
    dy (fun w => B₀ ((r : ℂ) * w)) z = r * dy B₀ ((r : ℂ) * z) := by
  have hd := ((hB0_cd.differentiable (by norm_num)).differentiableAt (x := (r : ℂ) * z)).hasFDerivAt
  have hlin : HasDerivAt (fun s : ℝ => (r : ℂ) * (z + Complex.I * (s : ℂ))) ((r : ℂ) * Complex.I) 0 := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    have : (fun s : ℝ => (r : ℂ) * (z + Complex.I * ((0 + s : ℝ) : ℂ)) - (r : ℂ) * (z + Complex.I * ((0 : ℝ) : ℂ)) - s • ((r : ℂ) * Complex.I)) = fun _ => 0 := by
      funext s; rw [Complex.real_smul]; push_cast; ring
    rw [this]; exact Asymptotics.isLittleO_zero _ _
  have hd' : HasFDerivAt B₀ (fderiv ℝ B₀ ((r : ℂ) * z)) ((r : ℂ) * (z + Complex.I * ((0 : ℝ) : ℂ))) := by simpa using hd
  unfold dy
  rw [show deriv (fun t : ℝ => B₀ ((r : ℂ) * (z + Complex.I * (t : ℂ)))) 0 =
        deriv (B₀ ∘ fun s : ℝ => (r : ℂ) * (z + Complex.I * (s : ℂ))) 0 from rfl,
      (hd'.comp_hasDerivAt (x := (0 : ℝ)) hlin).deriv,
      show (fderiv ℝ B₀ ((r : ℂ) * z)) ((r : ℂ) * Complex.I) = (fderiv ℝ B₀ ((r : ℂ) * z)) (r • Complex.I) by
        simp [Complex.real_smul],
      map_smul, smul_eq_mul,
      ← dy_eq_fderiv ((hB0_cd.differentiable (by norm_num)).differentiableAt (x := (r : ℂ) * z))]
  rfl

private lemma e0_tw_vol {r d t : ℝ} {S_big : Finset (ℤ × ℤ)} {T_w : Set ℂ}
    (hr_pos : 0 < r) (hr_lt1 : r < 1) (hd_pos : 0 < d) (ht : 0 < t ∧ t ≤ d / 2)
    (hTw_def : T_w = (fun z : ℂ => (r : ℂ) * z) '' {z : ℂ | ∃ p ∈ S_big,
      (p.1 : ℝ) * d - t ≤ z.re ∧ z.re ≤ ((p.1 : ℝ) + 1) * d + t ∧
      (p.2 : ℝ) * d - t ≤ z.im ∧ z.im ≤ ((p.2 : ℝ) + 1) * d + t}) :
    volume.real T_w ≤ 4 * (S_big.card : ℝ) * d ^ 2 := by
  have hsub_sq : T_w ⊆ ⋃ p ∈ S_big, {w : ℂ |
      r * ((p.1 : ℝ) * d - t) ≤ w.re ∧ w.re ≤ r * (((p.1 : ℝ) + 1) * d + t) ∧
      r * ((p.2 : ℝ) * d - t) ≤ w.im ∧ w.im ≤ r * (((p.2 : ℝ) + 1) * d + t)} := by
    rw [hTw_def]; rintro _ ⟨z, ⟨p, hp, hx1, hx2, hy1, hy2⟩, rfl⟩
    exact mem_biUnion hp ⟨by simp; nlinarith only [hr_pos, hx1], by simp; nlinarith only [hr_pos, hx2],
      by simp; nlinarith only [hr_pos, hy1], by simp; nlinarith only [hr_pos, hy2]⟩
  have hsq_vol : ∀ p : ℤ × ℤ, volume {w : ℂ |
      r * ((p.1 : ℝ) * d - t) ≤ w.re ∧ w.re ≤ r * (((p.1 : ℝ) + 1) * d + t) ∧
      r * ((p.2 : ℝ) * d - t) ≤ w.im ∧ w.im ≤ r * (((p.2 : ℝ) + 1) * d + t)} ≤ ENNReal.ofReal (4 * d ^ 2) := fun p => by
    have hvp := Complex.volume_preserving_equiv_real_prod.symm
    rw [← hvp.measure_preimage_emb Complex.measurableEquivRealProd.symm.measurableEmbedding]
    have hpre : Complex.measurableEquivRealProd.symm ⁻¹' {w : ℂ |
        r * ((p.1 : ℝ) * d - t) ≤ w.re ∧ w.re ≤ r * (((p.1 : ℝ) + 1) * d + t) ∧
        r * ((p.2 : ℝ) * d - t) ≤ w.im ∧ w.im ≤ r * (((p.2 : ℝ) + 1) * d + t)} =
        Icc (r * ((p.1 : ℝ) * d - t)) (r * (((p.1 : ℝ) + 1) * d + t)) ×ˢ
        Icc (r * ((p.2 : ℝ) * d - t)) (r * (((p.2 : ℝ) + 1) * d + t)) := by ext q; simp [Prod.le_def]; tauto
    rw [hpre, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
        ← ENNReal.ofReal_mul (sub_nonneg.2 (by nlinarith only [hr_pos, hd_pos, ht.1, ht.2]))]
    exact ENNReal.ofReal_le_ofReal (by
      have hw : r * (((p.1 : ℝ) + 1) * d + t) - r * ((p.1 : ℝ) * d - t) ≤ 2 * d := by
        have h1 : r * (d + 2 * t) ≤ 1 * (2 * d) := mul_le_mul hr_lt1.le (by linarith only [ht.2]) (by linarith only [hd_pos, ht.1]) zero_le_one
        linarith only [h1]
      have hh : r * (((p.2 : ℝ) + 1) * d + t) - r * ((p.2 : ℝ) * d - t) ≤ 2 * d := by
        have h1 : r * (d + 2 * t) ≤ 1 * (2 * d) := mul_le_mul hr_lt1.le (by linarith only [ht.2]) (by linarith only [hd_pos, ht.1]) zero_le_one
        linarith only [h1]
      have hwn : 0 ≤ r * (((p.1 : ℝ) + 1) * d + t) - r * ((p.1 : ℝ) * d - t) := by nlinarith only [hr_pos, hd_pos, ht.1, ht.2]
      have hhn : 0 ≤ r * (((p.2 : ℝ) + 1) * d + t) - r * ((p.2 : ℝ) * d - t) := by nlinarith only [hr_pos, hd_pos, ht.1, ht.2]
      exact (mul_le_mul hw hh hhn (by linarith only [hd_pos])).trans_eq (by ring))
  have hv_le : volume T_w ≤ ENNReal.ofReal (4 * (S_big.card : ℝ) * d ^ 2) :=
    calc volume T_w ≤ ∑ p ∈ S_big, volume _ := (measure_mono hsub_sq).trans (measure_biUnion_finset_le _ _)
      _ ≤ ∑ _p ∈ S_big, ENNReal.ofReal (4 * d ^ 2) := Finset.sum_le_sum fun p _ => hsq_vol p
      _ = ENNReal.ofReal (4 * (S_big.card : ℝ) * d ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  rw [measureReal_def]; exact ENNReal.toReal_le_of_le_ofReal (by positivity) hv_le

private lemma e0_in1_bound {K h r d t E₀ : ℝ} {Ge_r : ℝ → ℝ}
    {f₀ B₀ A0x A0y ωx ωy F_r φ_r g_r gFn : ℂ → ℝ} {S_big : Finset (ℤ × ℤ)} {T_z T_w : Set ℂ}
    (hK_pos : 0 < K) (hh : 0 < h) (hh_le_K : h ≤ K ^ ((1 : ℝ) / 4))
    (hK14_ge : (10 : ℝ) ^ 35 ≤ K ^ ((1 : ℝ) / 4)) (hE0_pos : 0 < E₀)
    (hr_pos : 0 < r) (hr_lt1 : r < 1) (hd_eq : d = 1 / (2 * K))
    (hTz_def : T_z = {z : ℂ | ∃ p ∈ S_big,
      (p.1 : ℝ) * d - t ≤ z.re ∧ z.re ≤ ((p.1 : ℝ) + 1) * d + t ∧
      (p.2 : ℝ) * d - t ≤ z.im ∧ z.im ≤ ((p.2 : ℝ) + 1) * d + t})
    (hTw_def : T_w = (fun z : ℂ => (r : ℂ) * z) '' T_z)
    (hFr_def : F_r = fun z => B₀ ((r : ℂ) * z) - Ge_r (r ^ 2))
    (hgr_def : g_r = fun z => r ^ 2 * gFn ((r : ℂ) * z))
    (hB0_cd : ContDiff ℝ 2 B₀)
    (hB0_grad : ∀ z ∈ unitDisk, dx B₀ z = f₀ z ^ 2 * A0y z ∧ -dy B₀ z = f₀ z ^ 2 * A0x z)
    (hmul_maps : MapsTo (fun z : ℂ => (r : ℂ) * z) (closure unitDisk) unitDisk)
    (hφr_dx : ∀ z ∈ closure unitDisk, dx φ_r z = r * ωx ((r : ℂ) * z))
    (hφr_dy : ∀ z ∈ closure unitDisk, dy φ_r z = r * ωy ((r : ℂ) * z))
    (hgFn_c : ContinuousOn gFn (closure unitDisk))
    (hgFn_nn : ∀ z, 0 ≤ gFn z)
    (hgFn_int : ∫ z in unitDisk, gFn z ≤ 40 * E₀)
    (hS_bad_E0 : (S_big.card : ℝ) ≤ 45 * 10 ^ 15 * E₀)
    (hS_bad_h : (S_big.card : ℝ) ≤ 18 * 10 ^ 16 * (h ^ 2 + 1))
    (hbox : |∫ z in T_z ∩ unitDisk, (dx F_r z * dy φ_r z - dy F_r z * dx φ_r z)| ≤
      (h / 2) * (8 * (S_big.card : ℝ) * d) * Real.sqrt (8 * (S_big.card : ℝ) * d) *
        Real.sqrt ((4 / d) * ∫ z in unitDisk, g_r z)) :
    |∫ w in ball (0 : ℂ) r ∩ T_w, 2 * f₀ w ^ 2 * (A0x w * ωx w + A0y w * ωy w)| ≤ E₀ / 16 := by
  have hd_pos : 0 < d := by rw [hd_eq]; positivity
  have hSb_E : (S_big.card : ℝ) ≤ 45 * 10 ^ 15 * E₀ := hS_bad_E0
  have hSb_h : (S_big.card : ℝ) ≤ 18 * 10 ^ 16 * (h ^ 2 + 1) := hS_bad_h
  have h_dummy_g := hgFn_nn
  have him_Tw : ∀ z, z ∈ T_z → (r : ℂ) * z ∈ T_w := fun z hz => by rw [hTw_def]; exact ⟨z, hz, rfl⟩
  have hscale : ∫ w in ball (0 : ℂ) r ∩ T_w, 2 * f₀ w ^ 2 * (A0x w * ωx w + A0y w * ωy w) =
      2 * ∫ z in T_z ∩ unitDisk, (dx F_r z * dy φ_r z - dy F_r z * dx φ_r z) := by
    have h1 := setIntegral_comp_mul_real_complex hr_pos (S := T_z ∩ unitDisk)
      (by
        have hTz_m : MeasurableSet T_z := by
          have : T_z = ⋃ p ∈ S_big, {z : ℂ | (p.1 : ℝ) * d - t ≤ z.re ∧ z.re ≤ ((p.1 : ℝ) + 1) * d + t ∧
              (p.2 : ℝ) * d - t ≤ z.im ∧ z.im ≤ ((p.2 : ℝ) + 1) * d + t} := by
            ext z; rw [hTz_def]; simp only [mem_ofPred_eq, mem_iUnion, exists_prop]
          rw [this]
          exact MeasurableSet.biUnion S_big.countable_toSet fun _ _ =>
            (isClosed_le continuous_const Complex.continuous_re).measurableSet.inter
            ((isClosed_le Complex.continuous_re continuous_const).measurableSet.inter
            ((isClosed_le continuous_const Complex.continuous_im).measurableSet.inter
              (isClosed_le Complex.continuous_im continuous_const).measurableSet))
        exact hTz_m.inter unitDisk_isOpen.measurableSet)
      (fun w => f₀ w ^ 2 * (A0x w * ωx w + A0y w * ωy w))
    have him : (fun z : ℂ => (r : ℂ) * z) '' (T_z ∩ unitDisk) = ball (0 : ℂ) r ∩ T_w := by
      ext w; constructor
      · rintro ⟨z, ⟨hzt, hzd⟩, rfl⟩
        exact ⟨by
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
          have hzn : ‖z‖ < 1 := by rwa [unitDisk, mem_ball_zero_iff] at hzd
          have hm := mul_lt_mul_of_pos_left hzn hr_pos
          rwa [mul_one] at hm, him_Tw z hzt⟩
      · rintro ⟨hwb, hwT⟩
        rw [hTw_def] at hwT; obtain ⟨z, hzt, rfl⟩ := hwT
        exact ⟨z, ⟨hzt, by rw [unitDisk, mem_ball_zero_iff]; rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le] at hwb; nlinarith only [hr_pos, hwb]⟩, rfl⟩
    rw [him] at h1
    rw [show (∫ w in ball (0 : ℂ) r ∩ T_w, 2 * f₀ w ^ 2 * (A0x w * ωx w + A0y w * ωy w)) =
        2 * ∫ w in ball (0 : ℂ) r ∩ T_w, f₀ w ^ 2 * (A0x w * ωx w + A0y w * ωy w) by
      rw [← integral_const_mul]; congr 1; funext w; ring]
    congr 1; rw [h1, ← integral_const_mul]
    have hcon : EqOn (fun z => r ^ 2 * (f₀ ((r : ℂ) * z) ^ 2 * (A0x ((r : ℂ) * z) * ωx ((r : ℂ) * z) + A0y ((r : ℂ) * z) * ωy ((r : ℂ) * z))))
        (fun z => dx F_r z * dy φ_r z - dy F_r z * dx φ_r z) (T_z ∩ unitDisk) := fun z hz => by
      have hmz := hmul_maps (subset_closure hz.2)
      have hdx_e : dx F_r z = r * dx B₀ ((r : ℂ) * z) := by
        rw [hFr_def]; unfold dx; rw [deriv_sub_const]; exact e0_dx_mul_r hB0_cd r z
      have hdy_e : dy F_r z = r * dy B₀ ((r : ℂ) * z) := by
        rw [hFr_def]; unfold dy; rw [deriv_sub_const]; exact e0_dy_mul_r hB0_cd r z
      obtain ⟨hbx, hby⟩ := hB0_grad ((r : ℂ) * z) hmz
      dsimp only
      rw [hdx_e, hdy_e, hφr_dx z (subset_closure hz.2), hφr_dy z (subset_closure hz.2), hbx,
          show dy B₀ ((r : ℂ) * z) = -(f₀ ((r : ℂ) * z) ^ 2 * A0x ((r : ℂ) * z)) by linarith]; ring
    have hTz_m : MeasurableSet T_z := by
      have : T_z = ⋃ p ∈ S_big, {z : ℂ | (p.1 : ℝ) * d - t ≤ z.re ∧ z.re ≤ ((p.1 : ℝ) + 1) * d + t ∧
          (p.2 : ℝ) * d - t ≤ z.im ∧ z.im ≤ ((p.2 : ℝ) + 1) * d + t} := by
        ext z; rw [hTz_def]; simp only [mem_ofPred_eq, mem_iUnion, exists_prop]
      rw [this]
      exact MeasurableSet.biUnion S_big.countable_toSet fun _ _ =>
        (isClosed_le continuous_const Complex.continuous_re).measurableSet.inter
        ((isClosed_le Complex.continuous_re continuous_const).measurableSet.inter
        ((isClosed_le continuous_const Complex.continuous_im).measurableSet.inter
          (isClosed_le Complex.continuous_im continuous_const).measurableSet))
    exact (setIntegral_congr_fun (hTz_m.inter unitDisk_isOpen.measurableSet) hcon).trans rfl |> fun heq => by
      rw [show (∫ z in T_z ∩ unitDisk, r ^ 2 * (f₀ ((r : ℂ) * z) ^ 2 * (A0x ((r : ℂ) * z) * ωx ((r : ℂ) * z) + A0y ((r : ℂ) * z) * ωy ((r : ℂ) * z)))) =
        ∫ z in T_z ∩ unitDisk, (dx F_r z * dy φ_r z - dy F_r z * dx φ_r z) from heq]
  rw [hscale, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hgr_int : ∫ z in unitDisk, g_r z ≤ 40 * E₀ := by
    have h1 := setIntegral_comp_mul_real_complex hr_pos unitDisk_isOpen.measurableSet gFn
    have him : (fun z : ℂ => (r : ℂ) * z) '' unitDisk = ball (0 : ℂ) r := by
      ext w; constructor
      · rintro ⟨z, hz, rfl⟩
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
        have hzn : ‖z‖ < 1 := by rwa [unitDisk, mem_ball_zero_iff] at hz
        have hm := mul_lt_mul_of_pos_left hzn hr_pos; rwa [mul_one] at hm
      · intro hw; exact ⟨((r⁻¹ : ℝ) : ℂ) * w, by rw [unitDisk, mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hr_pos.le)]; rw [mem_ball_zero_iff] at hw; rwa [inv_mul_lt_iff₀ hr_pos, mul_one], by simp [hr_pos.ne']⟩
    rw [him] at h1
    have h2 := setIntegral_mono_set
      ((hgFn_c.integrableOn_compact (μ := volume) unitDisk_isCompact_closure).mono_set subset_closure)
      (ae_of_all _ fun _ => hgFn_nn _)
      (Eventually.of_forall (ball_subset_ball hr_lt1.le))
    have hgr_eq : (∫ z in unitDisk, g_r z) = r ^ 2 * ∫ z in unitDisk, gFn ((r : ℂ) * z) := by
      rw [hgr_def, integral_const_mul]
    linarith only [h1, h2, hgr_eq, hgFn_int]
  have hh3 : h * (h ^ 2 + 1) ≤ 2 * K ^ ((3 : ℝ) / 4) := by
    have hK34 : 1 ≤ K ^ ((3 : ℝ) / 4) := by
      have h14 : 1 ≤ K ^ ((1 : ℝ) / 4) := le_trans (by norm_num) hK14_ge
      have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) h14 3
      rw [one_pow, ← Real.rpow_natCast (K ^ ((1 : ℝ) / 4)) 3, ← Real.rpow_mul hK_pos.le] at hp
      norm_num at hp; exact hp
    by_cases h1 : h ≤ 1
    · nlinarith
    · push Not at h1
      have hp : h ^ 3 ≤ K ^ ((3 : ℝ) / 4) := by
        have := pow_le_pow_left₀ hh.le hh_le_K 3
        rw [← Real.rpow_natCast (K ^ ((1 : ℝ) / 4)) 3, ← Real.rpow_mul hK_pos.le] at this; norm_num at this; exact this
      nlinarith
  have hnum : 2 * (h / 2 * (8 * (S_big.card : ℝ) * d) * Real.sqrt (8 * (S_big.card : ℝ) * d) *
      Real.sqrt ((4 / d) * ∫ z in unitDisk, g_r z)) ≤ E₀ / 16 := by
    have hrad1 : Real.sqrt (8 * (S_big.card : ℝ) * d) ≤ Real.sqrt (8 * d * (45 * 10 ^ 15 * E₀)) :=
      Real.sqrt_le_sqrt (by nlinarith)
    have hrad2 : Real.sqrt ((4 / d) * ∫ z in unitDisk, g_r z) ≤ Real.sqrt ((4 / d) * (40 * E₀)) :=
      Real.sqrt_le_sqrt (by gcongr)
    have hprod_sq : Real.sqrt (8 * d * (45 * 10 ^ 15 * E₀)) * Real.sqrt ((4 / d) * (40 * E₀)) =
        Real.sqrt (576 * 10 ^ 17) * E₀ := by
      rw [← Real.sqrt_mul (by positivity)]
      have : 8 * d * (45 * 10 ^ 15 * E₀) * ((4 / d) * (40 * E₀)) = (576 * 10 ^ 17) * E₀ ^ 2 := by
        field_simp [hd_pos.ne']; ring
      rw [this, Real.sqrt_mul (by norm_num), Real.sqrt_sq hE0_pos.le]
    have hs_c : Real.sqrt (576 * 10 ^ 17) ≤ 10 ^ 10 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hhd : h * (h ^ 2 + 1) * d ≤ 1 / K ^ ((1 : ℝ) / 4) := by
      calc h * (h ^ 2 + 1) * d ≤ (2 * K ^ ((3 : ℝ) / 4)) * (1 / (2 * K)) :=
            mul_le_mul hh3 hd_eq.le hd_pos.le (by positivity)
        _ = K ^ ((3 : ℝ) / 4) / K := by ring
        _ = 1 / K ^ ((1 : ℝ) / 4) := by
              rw [div_eq_div_iff hK_pos.ne' (Real.rpow_pos_of_pos hK_pos _).ne', one_mul, ← Real.rpow_add hK_pos]; norm_num
    calc 2 * (h / 2 * (8 * (S_big.card : ℝ) * d) * Real.sqrt (8 * (S_big.card : ℝ) * d) *
          Real.sqrt ((4 / d) * ∫ z in unitDisk, g_r z))
        ≤ 8 * h * (S_big.card : ℝ) * d * (Real.sqrt (8 * d * (45 * 10 ^ 15 * E₀)) * Real.sqrt ((4 / d) * (40 * E₀))) := by
            have := mul_le_mul hrad1 hrad2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
            have hc0 : 0 ≤ 8 * h * (S_big.card : ℝ) * d := by positivity
            nlinarith
      _ = 8 * h * (S_big.card : ℝ) * d * (Real.sqrt (576 * 10 ^ 17) * E₀) := by rw [hprod_sq]
      _ ≤ 8 * h * (18 * 10 ^ 16 * (h ^ 2 + 1)) * d * (10 ^ 10 * E₀) := by gcongr
      _ = (144 * 10 ^ 26) * (h * (h ^ 2 + 1) * d) * E₀ := by ring
      _ ≤ (144 * 10 ^ 26) * (1 / K ^ ((1 : ℝ) / 4)) * E₀ := by gcongr
      _ ≤ (144 * 10 ^ 26) * (1 / (10 : ℝ) ^ 35) * E₀ := by gcongr
      _ ≤ E₀ / 16 := by nlinarith
  exact (mul_le_mul_of_nonneg_left hbox (by norm_num : (0 : ℝ) ≤ 2)).trans hnum

private lemma r_mul_mem_closedBall_five {r d t : ℝ} {p : ℤ × ℤ} {z : ℂ}
    (hr_pos : 0 < r) (hr_lt1 : r < 1) (hd_le1 : d ≤ 1) (ht : 0 < t ∧ t ≤ d / 2)
    (hb : |(p.1 : ℝ) * d| ≤ 2 ∧ |(p.2 : ℝ) * d| ≤ 2)
    (hx1 : (p.1 : ℝ) * d - t ≤ z.re) (hx2 : z.re ≤ ((p.1 : ℝ) + 1) * d + t)
    (hy1 : (p.2 : ℝ) * d - t ≤ z.im) (hy2 : z.im ≤ ((p.2 : ℝ) + 1) * d + t) :
    (r : ℂ) * z ∈ closedBall (0 : ℂ) 5 := by
  rw [mem_closedBall_zero_iff]
  have hzr : |z.re| ≤ 7 / 2 := abs_le.2 ⟨by linarith only [hx1, (abs_le.1 hb.1).1, ht.2, hd_le1],
    by linarith only [hx2, (abs_le.1 hb.1).2, ht.2, hd_le1, show ((p.1 : ℝ) + 1) * d = (p.1 : ℝ) * d + d by ring]⟩
  have hzi : |z.im| ≤ 7 / 2 := abs_le.2 ⟨by linarith only [hy1, (abs_le.1 hb.2).1, ht.2, hd_le1],
    by linarith only [hy2, (abs_le.1 hb.2).2, ht.2, hd_le1, show ((p.2 : ℝ) + 1) * d = (p.2 : ℝ) * d + d by ring]⟩
  have hrx : (r * z.re) ^ 2 ≤ 49 / 4 := by
    have h1 : |r * z.re| ≤ 7 / 2 := by
      rw [abs_mul, abs_of_pos hr_pos]
      exact (mul_le_mul hr_lt1.le hzr (abs_nonneg _) (by norm_num)).trans (by norm_num)
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs] at h2; linarith only [h2]
  have hry : (r * z.im) ^ 2 ≤ 49 / 4 := by
    have h1 : |r * z.im| ≤ 7 / 2 := by
      rw [abs_mul, abs_of_pos hr_pos]
      exact (mul_le_mul hr_lt1.le hzi (abs_nonneg _) (by norm_num)).trans (by norm_num)
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs] at h2; linarith only [h2]
  have hsq : ‖(r : ℂ) * z‖ ^ 2 ≤ 25 := by
    rw [norm_sq_eq_re_im]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.mul_im, add_zero]
    linarith only [hrx, hry]
  nlinarith only [hsq, norm_nonneg ((r : ℂ) * z)]

private lemma e0_in2_bound {K h r d t E₀ : ℝ}
    {f₀ A0x A0y ax ay : ℂ → ℝ} {S_big : Finset (ℤ × ℤ)} {T_w : Set ℂ}
    (hK_pos : 0 < K) (hK_20 : (10 : ℝ) ^ 20 ≤ K) (hhK : h ^ 4 ≤ K)
    (hr_pos : 0 < r) (hr_lt1 : r < 1) (hd_eq : d = 1 / (2 * K)) (hd_le1 : d ≤ 1)
    (ht : 0 < t ∧ t ≤ d / 2) (hTw_m : MeasurableSet T_w) (hTw_vol : volume.real T_w ≤ 4 * (S_big.card : ℝ) * d ^ 2)
    (hTw_def : T_w = (fun z : ℂ => (r : ℂ) * z) '' {z : ℂ | ∃ p ∈ S_big,
      (p.1 : ℝ) * d - t ≤ z.re ∧ z.re ≤ ((p.1 : ℝ) + 1) * d + t ∧
      (p.2 : ℝ) * d - t ≤ z.im ∧ z.im ≤ ((p.2 : ℝ) + 1) * d + t})
    (hS_big_bd : ∀ p ∈ S_big, |(p.1 : ℝ) * d| ≤ 2 ∧ |(p.2 : ℝ) * d| ≤ 2)
    (hf0_cd : ContDiff ℝ 2 f₀) (hA0x_c : Continuous A0x) (hA0y_c : Continuous A0y)
    (hax_c : ContinuousOn ax (closure unitDisk)) (hay_c : ContinuousOn ay (closure unitDisk))
    (hf0_bd : ∀ z ∈ closure unitDisk, 1 / 2 ≤ f₀ z ∧ f₀ z ≤ 1 ∧ |1 - f₀ z ^ 2| ≤ 4 * h ^ 2 / K ^ 2)
    (hA0_bd : ∀ z ∈ closure unitDisk, A0x z ^ 2 + A0y z ^ 2 ≤ h ^ 2 / 4)
    (ha_l2 : ∫ z in unitDisk, (ax z ^ 2 + ay z ^ 2) ≤ 4 * E₀)
    (hSb_E : (S_big.card : ℝ) ≤ 45 * 10 ^ 15 * E₀) :
    |∫ w in ball (0 : ℂ) r ∩ T_w, 2 * f₀ w ^ 2 * (A0x w * ax w + A0y w * ay w)| ≤ E₀ / 16 := by
  have hd_pos : 0 < d := by rw [hd_eq]; positivity
  have hS_big_card : (S_big.card : ℝ) ≤ 45 * 10 ^ 15 * E₀ := hSb_E
  have hfin_i : IsFiniteMeasure (volume.restrict (ball (0 : ℂ) r ∩ T_w)) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact lt_of_le_of_lt (measure_mono (inter_subset_left.trans ((ball_subset_ball hr_lt1.le).trans subset_closure)))
          unitDisk_isCompact_closure.measure_lt_top⟩
  have hS_a : ∫ w in ball (0 : ℂ) r ∩ T_w, (ax w ^ 2 + ay w ^ 2) ≤ 4 * E₀ := by
    have hi : IntegrableOn (fun w => ax w ^ 2 + ay w ^ 2) unitDisk volume :=
      (((hax_c.pow 2).add (hay_c.pow 2)).integrableOn_compact unitDisk_isCompact_closure).mono_set subset_closure
    exact (setIntegral_mono_set hi (ae_of_all _ fun _ => by positivity)
      (Eventually.of_forall (inter_subset_left.trans (ball_subset_ball hr_lt1.le)))).trans ha_l2
  have hS_b : ∫ w in ball (0 : ℂ) r ∩ T_w, f₀ w ^ 4 * (A0x w ^ 2 + A0y w ^ 2) ≤ h ^ 2 * (S_big.card : ℝ) * d ^ 2 := by
    have hsub : ball (0 : ℂ) r ∩ T_w ⊆ unitDisk := inter_subset_left.trans (ball_subset_ball hr_lt1.le)
    have hi := (hint_unitDisk_of_cont ((hf0_cd.continuous.pow 4).mul ((hA0x_c.pow 2).add (hA0y_c.pow 2)))).mono_set hsub
    calc _ ≤ ∫ _ in ball (0 : ℂ) r ∩ T_w, h ^ 2 / 4 :=
            setIntegral_mono_on hi (integrable_const _) (measurableSet_ball.inter hTw_m) fun w hw => by
              have hwD : w ∈ unitDisk := ball_subset_ball hr_lt1.le hw.1
              have hf1 := (hf0_bd w (subset_closure hwD)).2.1
              have hf0 := (hf0_bd w (subset_closure hwD)).1
              have hf4 : f₀ w ^ 4 ≤ 1 := pow_le_one₀ (by linarith only [hf0]) hf1
              have hA := hA0_bd w (subset_closure hwD)
              calc f₀ w ^ 4 * (A0x w ^ 2 + A0y w ^ 2)
                  ≤ 1 * (h ^ 2 / 4) := mul_le_mul hf4 hA (add_nonneg (sq_nonneg _) (sq_nonneg _)) (by norm_num)
                _ = h ^ 2 / 4 := one_mul _
      _ = h ^ 2 / 4 * volume.real (ball (0 : ℂ) r ∩ T_w) := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ h ^ 2 / 4 * volume.real T_w := mul_le_mul_of_nonneg_left
            (measureReal_mono inter_subset_right (lt_of_le_of_lt (measure_mono (show T_w ⊆ _ from by
              rw [hTw_def]; rintro _ ⟨z, ⟨p, hp, hx1, hx2, hy1, hy2⟩, rfl⟩
              exact r_mul_mem_closedBall_five hr_pos hr_lt1 hd_le1 ht (hS_big_bd p hp) hx1 hx2 hy1 hy2))
              (isCompact_closedBall 0 5).measure_lt_top).ne) (by positivity)
      _ ≤ h ^ 2 / 4 * (4 * (S_big.card : ℝ) * d ^ 2) := by gcongr
      _ = h ^ 2 * (S_big.card : ℝ) * d ^ 2 := by ring
  have hhi_i : IntegrableOn (fun w => 2 * f₀ w ^ 2 * (A0x w * ax w + A0y w * ay w)) (ball (0 : ℂ) r ∩ T_w) volume :=
    (((continuousOn_const.mul (hf0_cd.continuous.continuousOn.pow 2)).mul
      ((hA0x_c.continuousOn.mul hax_c).add (hA0y_c.continuousOn.mul hay_c))).integrableOn_compact
      unitDisk_isCompact_closure).mono_set (inter_subset_left.trans ((ball_subset_ball hr_lt1.le).trans subset_closure))
  have hpt_y : ∀ w ∈ ball (0 : ℂ) r ∩ T_w, ∀ s : ℝ, 0 < s →
      |2 * f₀ w ^ 2 * (A0x w * ax w + A0y w * ay w)| ≤
        s * (f₀ w ^ 4 * (A0x w ^ 2 + A0y w ^ 2)) + (1 / s) * (ax w ^ 2 + ay w ^ 2) := fun w _ s hs => by
    have hcs : (A0x w * ax w + A0y w * ay w) ^ 2 ≤ (A0x w ^ 2 + A0y w ^ 2) * (ax w ^ 2 + ay w ^ 2) := by
      nlinarith [sq_nonneg (A0x w * ay w - A0y w * ax w)]
    have hsq : |2 * f₀ w ^ 2 * (A0x w * ax w + A0y w * ay w)| ^ 2 ≤
        (s * (f₀ w ^ 4 * (A0x w ^ 2 + A0y w ^ 2)) + (1 / s) * (ax w ^ 2 + ay w ^ 2)) ^ 2 := by
      rw [sq_abs]
      have h1 : (2 * f₀ w ^ 2 * (A0x w * ax w + A0y w * ay w)) ^ 2 ≤
          4 * (f₀ w ^ 4 * (A0x w ^ 2 + A0y w ^ 2)) * (ax w ^ 2 + ay w ^ 2) := by
        calc _ = 4 * f₀ w ^ 4 * (A0x w * ax w + A0y w * ay w) ^ 2 := by ring
          _ ≤ 4 * f₀ w ^ 4 * ((A0x w ^ 2 + A0y w ^ 2) * (ax w ^ 2 + ay w ^ 2)) := by gcongr
          _ = _ := by ring
      have h2 : 4 * (f₀ w ^ 4 * (A0x w ^ 2 + A0y w ^ 2)) * (ax w ^ 2 + ay w ^ 2) =
          4 * (s * (f₀ w ^ 4 * (A0x w ^ 2 + A0y w ^ 2))) * ((1 / s) * (ax w ^ 2 + ay w ^ 2)) := by field_simp [hs.ne']
      rw [h2] at h1; nlinarith [sq_nonneg (s * (f₀ w ^ 4 * (A0x w ^ 2 + A0y w ^ 2)) - (1 / s) * (ax w ^ 2 + ay w ^ 2))]
    nlinarith [abs_nonneg (2 * f₀ w ^ 2 * (A0x w * ax w + A0y w * ay w)),
      show 0 ≤ s * (f₀ w ^ 4 * (A0x w ^ 2 + A0y w ^ 2)) + (1 / s) * (ax w ^ 2 + ay w ^ 2) by positivity]
  have hs_pos : (0 : ℝ) < 128 := by norm_num
  have hI1_2 : IntegrableOn (fun w => f₀ w ^ 4 * (A0x w ^ 2 + A0y w ^ 2)) (ball (0 : ℂ) r ∩ T_w) volume :=
    (hint_unitDisk_of_cont ((hf0_cd.continuous.pow 4).mul ((hA0x_c.pow 2).add (hA0y_c.pow 2)))).mono_set
      (inter_subset_left.trans (ball_subset_ball hr_lt1.le))
  have hI2_2 : IntegrableOn (fun w => ax w ^ 2 + ay w ^ 2) (ball (0 : ℂ) r ∩ T_w) volume :=
    (((hax_c.pow 2).add (hay_c.pow 2)).integrableOn_compact unitDisk_isCompact_closure).mono_set
      (inter_subset_left.trans ((ball_subset_ball hr_lt1.le).trans subset_closure))
  have hadd_i : IntegrableOn (fun w => 128 * (f₀ w ^ 4 * (A0x w ^ 2 + A0y w ^ 2)) + (1 / 128) * (ax w ^ 2 + ay w ^ 2))
      (ball (0 : ℂ) r ∩ T_w) volume :=
    (hI1_2.const_mul 128).add (hI2_2.const_mul (1 / 128))
  calc |∫ w in ball (0 : ℂ) r ∩ T_w, 2 * f₀ w ^ 2 * (A0x w * ax w + A0y w * ay w)|
      ≤ ∫ w in ball (0 : ℂ) r ∩ T_w, |2 * f₀ w ^ 2 * (A0x w * ax w + A0y w * ay w)| := abs_integral_le_integral_abs
    _ ≤ ∫ w in ball (0 : ℂ) r ∩ T_w,
          (128 * (f₀ w ^ 4 * (A0x w ^ 2 + A0y w ^ 2)) + (1 / 128) * (ax w ^ 2 + ay w ^ 2)) :=
        setIntegral_mono_on hhi_i.abs hadd_i
          (measurableSet_ball.inter hTw_m) fun w hw => hpt_y w hw 128 hs_pos
    _ = 128 * (∫ w in ball (0 : ℂ) r ∩ T_w, f₀ w ^ 4 * (A0x w ^ 2 + A0y w ^ 2)) +
          (1 / 128) * (∫ w in ball (0 : ℂ) r ∩ T_w, (ax w ^ 2 + ay w ^ 2)) := by
        rw [integral_add
          (f := fun w => 128 * (f₀ w ^ 4 * (A0x w ^ 2 + A0y w ^ 2)))
          (g := fun w => (1 / 128) * (ax w ^ 2 + ay w ^ 2))
          (hI1_2.const_mul 128) (hI2_2.const_mul (1 / 128)),
          integral_const_mul, integral_const_mul]
    _ ≤ 128 * (h ^ 2 * (S_big.card : ℝ) * d ^ 2) + (1 / 128) * (4 * E₀) := by linarith only [hS_b, hS_a]
    _ ≤ 128 * (h ^ 2 * (45 * 10 ^ 15 * E₀) * d ^ 2) + E₀ / 32 := by
        have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSb_E (sq_nonneg h)) (sq_nonneg d)) (by norm_num : (0 : ℝ) ≤ 128)
        linarith only [hm]
    _ ≤ E₀ / 16 := by
          have hhd2 : h ^ 2 * d ^ 2 ≤ 1 / (4 * K) := by
            have hh2 : h ^ 2 ≤ K := by nlinarith [sq_nonneg h]
            rw [hd_eq]; calc h ^ 2 * (1 / (2 * K)) ^ 2 = h ^ 2 / (4 * K ^ 2) := by ring
              _ ≤ K / (4 * K ^ 2) := by gcongr
              _ = 1 / (4 * K) := by field_simp [hK_pos.ne']
          have : 128 * (45 * 10 ^ 15) * (h ^ 2 * d ^ 2) ≤ 1 / 32 := by
            calc _ ≤ 128 * (45 * 10 ^ 15) * (1 / (4 * K)) := by gcongr
              _ ≤ 128 * (45 * 10 ^ 15) * (1 / (4 * 10 ^ 20)) := by gcongr
              _ ≤ 1 / 32 := by norm_num
          nlinarith

private lemma e0_in3_bound {K h r d t E₀ : ℝ} {U : Field}
    {f₀ B₀ A0x A0y χe ρe ψx ψy : ℂ → ℝ} {S_big : Finset (ℤ × ℤ)} {T_w : Set ℂ}
    (hU : okF U) (hK_pos : 0 < K) (hK_20 : (10 : ℝ) ^ 20 ≤ K) (hhK : h ^ 4 ≤ K)
    (hr_pos : 0 < r) (hr_lt1 : r < 1) (hd_eq : d = 1 / (2 * K)) (hd_le1 : d ≤ 1)
    (ht : 0 < t ∧ t ≤ d / 2) (hTw_m : MeasurableSet T_w) (hTw_vol : volume.real T_w ≤ 4 * (S_big.card : ℝ) * d ^ 2)
    (hTw_def : T_w = (fun z : ℂ => (r : ℂ) * z) '' {z : ℂ | ∃ p ∈ S_big,
      (p.1 : ℝ) * d - t ≤ z.re ∧ z.re ≤ ((p.1 : ℝ) + 1) * d + t ∧
      (p.2 : ℝ) * d - t ≤ z.im ∧ z.im ≤ ((p.2 : ℝ) + 1) * d + t})
    (hS_big_bd : ∀ p ∈ S_big, |(p.1 : ℝ) * d| ≤ 2 ∧ |(p.2 : ℝ) * d| ≤ 2)
    (hnorm_le : ∀ z ∈ closure unitDisk, ‖U.1 z‖ ≤ 1)
    (hU_eq_cl : ∀ z ∈ closure unitDisk, U.1 z = (f₀ z * ρe z : ℝ) * Complex.exp ((χe z : ℂ) * Complex.I))
    (hf0_cd : ContDiff ℝ 2 f₀) (hB0_cd : ContDiff ℝ 2 B₀) (hρe_cd : ContDiff ℝ 2 ρe)
    (hA0x_c : Continuous A0x) (hA0y_c : Continuous A0y)
    (hψx_cd : ContDiff ℝ 1 ψx) (hψy_cd : ContDiff ℝ 1 ψy)
    (hA0_bd : ∀ z ∈ closure unitDisk, A0x z ^ 2 + A0y z ^ 2 ≤ h ^ 2 / 4)
    (hE0_def : E₀ = ∫ z in unitDisk,
      f₀ z ^ 2 * (dx ρe z ^ 2 + dy ρe z ^ 2) + f₀ z ^ 2 * ρe z ^ 2 * (ψx z ^ 2 + ψy z ^ 2) +
        (magB U z - B₀ z) ^ 2 + K ^ 2 / 4 * f₀ z ^ 4 * (1 - ρe z ^ 2) ^ 2)
    (hSb_E : (S_big.card : ℝ) ≤ 45 * 10 ^ 15 * E₀) :
    |∫ w in ball (0 : ℂ) r ∩ T_w, 2 * f₀ w ^ 2 * ρe w ^ 2 * (A0x w * ψx w + A0y w * ψy w)| ≤ E₀ / 16 := by
  have hd_pos : 0 < d := by rw [hd_eq]; positivity
  have hfin_i : IsFiniteMeasure (volume.restrict (ball (0 : ℂ) r ∩ T_w)) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact lt_of_le_of_lt (measure_mono (inter_subset_left.trans ((ball_subset_ball hr_lt1.le).trans subset_closure)))
          unitDisk_isCompact_closure.measure_lt_top⟩
  have hS_ψ : ∫ w in ball (0 : ℂ) r ∩ T_w, f₀ w ^ 2 * ρe w ^ 2 * (ψx w ^ 2 + ψy w ^ 2) ≤ E₀ := by
    have hi := hint_unitDisk_of_cont (((hf0_cd.continuous.pow 2).mul (hρe_cd.continuous.pow 2)).mul ((hψx_cd.continuous.pow 2).add (hψy_cd.continuous.pow 2)))
    refine (setIntegral_mono_set hi
      (ae_of_all _ fun _ => mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
      (Eventually.of_forall (inter_subset_left.trans (ball_subset_ball hr_lt1.le)))).trans ?_
    rw [hE0_def]
    exact int_psi_le_E0 (K := K) hf0_cd hB0_cd hρe_cd hψx_cd hψy_cd hU
  have hS_b : ∫ w in ball (0 : ℂ) r ∩ T_w, f₀ w ^ 2 * ρe w ^ 2 * (A0x w ^ 2 + A0y w ^ 2) ≤ h ^ 2 * (S_big.card : ℝ) * d ^ 2 := by
    have hsub : ball (0 : ℂ) r ∩ T_w ⊆ unitDisk := inter_subset_left.trans (ball_subset_ball hr_lt1.le)
    have hi := (hint_unitDisk_of_cont (((hf0_cd.continuous.pow 2).mul (hρe_cd.continuous.pow 2)).mul ((hA0x_c.pow 2).add (hA0y_c.pow 2)))).mono_set hsub
    calc _ ≤ ∫ _ in ball (0 : ℂ) r ∩ T_w, h ^ 2 / 4 :=
            setIntegral_mono_on hi (integrable_const _) (measurableSet_ball.inter hTw_m) fun w hw => by
              have hwD : w ∈ unitDisk := ball_subset_ball hr_lt1.le hw.1
              have hfρ : f₀ w ^ 2 * ρe w ^ 2 ≤ 1 := by
                have hn : ‖U.1 w‖ ^ 2 = f₀ w ^ 2 * ρe w ^ 2 := by
                  rw [hU_eq_cl w (subset_closure hwD), norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
                      Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring
                rw [← hn]; nlinarith [hnorm_le w (subset_closure hwD), norm_nonneg (U.1 w)]
              have hA := hA0_bd w (subset_closure hwD)
              calc f₀ w ^ 2 * ρe w ^ 2 * (A0x w ^ 2 + A0y w ^ 2)
                  ≤ 1 * (h ^ 2 / 4) := mul_le_mul hfρ hA (add_nonneg (sq_nonneg _) (sq_nonneg _)) (by norm_num)
                _ = h ^ 2 / 4 := one_mul _
      _ = h ^ 2 / 4 * volume.real (ball (0 : ℂ) r ∩ T_w) := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ h ^ 2 / 4 * volume.real T_w := mul_le_mul_of_nonneg_left
            (measureReal_mono inter_subset_right (lt_of_le_of_lt (measure_mono (show T_w ⊆ closedBall (0 : ℂ) 5 from by
              rw [hTw_def]; rintro _ ⟨z, ⟨p, hp, hx1, hx2, hy1, hy2⟩, rfl⟩
              exact r_mul_mem_closedBall_five hr_pos hr_lt1 hd_le1 ht (hS_big_bd p hp) hx1 hx2 hy1 hy2)) (isCompact_closedBall 0 5).measure_lt_top).ne) (by positivity)
      _ ≤ h ^ 2 / 4 * (4 * (S_big.card : ℝ) * d ^ 2) := by gcongr
      _ = h ^ 2 * (S_big.card : ℝ) * d ^ 2 := by ring
  have hhi_i : IntegrableOn (fun w => 2 * f₀ w ^ 2 * ρe w ^ 2 * (A0x w * ψx w + A0y w * ψy w)) (ball (0 : ℂ) r ∩ T_w) volume :=
    (hint_unitDisk_of_cont (((continuous_const.mul (hf0_cd.continuous.pow 2)).mul (hρe_cd.continuous.pow 2)).mul
      ((hA0x_c.mul hψx_cd.continuous).add (hA0y_c.mul hψy_cd.continuous)))).mono_set (inter_subset_left.trans (ball_subset_ball hr_lt1.le))
  have hI1_3 : IntegrableOn (fun w => f₀ w ^ 2 * ρe w ^ 2 * (A0x w ^ 2 + A0y w ^ 2)) (ball (0 : ℂ) r ∩ T_w) volume :=
    (hint_unitDisk_of_cont (((hf0_cd.continuous.pow 2).mul (hρe_cd.continuous.pow 2)).mul ((hA0x_c.pow 2).add (hA0y_c.pow 2)))).mono_set
      (inter_subset_left.trans (ball_subset_ball hr_lt1.le))
  have hI2_3 : IntegrableOn (fun w => f₀ w ^ 2 * ρe w ^ 2 * (ψx w ^ 2 + ψy w ^ 2)) (ball (0 : ℂ) r ∩ T_w) volume :=
    (hint_unitDisk_of_cont (((hf0_cd.continuous.pow 2).mul (hρe_cd.continuous.pow 2)).mul ((hψx_cd.continuous.pow 2).add (hψy_cd.continuous.pow 2)))).mono_set
      (inter_subset_left.trans (ball_subset_ball hr_lt1.le))
  have hadd_i3 : IntegrableOn (fun w => 32 * (f₀ w ^ 2 * ρe w ^ 2 * (A0x w ^ 2 + A0y w ^ 2)) +
      (1 / 32) * (f₀ w ^ 2 * ρe w ^ 2 * (ψx w ^ 2 + ψy w ^ 2))) (ball (0 : ℂ) r ∩ T_w) volume :=
    (hI1_3.const_mul 32).add (hI2_3.const_mul (1 / 32))
  calc |∫ w in ball (0 : ℂ) r ∩ T_w, 2 * f₀ w ^ 2 * ρe w ^ 2 * (A0x w * ψx w + A0y w * ψy w)|
      ≤ ∫ w in ball (0 : ℂ) r ∩ T_w, |2 * f₀ w ^ 2 * ρe w ^ 2 * (A0x w * ψx w + A0y w * ψy w)| := abs_integral_le_integral_abs
    _ ≤ ∫ w in ball (0 : ℂ) r ∩ T_w,
          (32 * (f₀ w ^ 2 * ρe w ^ 2 * (A0x w ^ 2 + A0y w ^ 2)) + (1 / 32) * (f₀ w ^ 2 * ρe w ^ 2 * (ψx w ^ 2 + ψy w ^ 2))) :=
        setIntegral_mono_on hhi_i.abs hadd_i3
          (measurableSet_ball.inter hTw_m) fun w _ => by
            set a := f₀ w ^ 2 * ρe w ^ 2 * (A0x w ^ 2 + A0y w ^ 2)
            set b := f₀ w ^ 2 * ρe w ^ 2 * (ψx w ^ 2 + ψy w ^ 2)
            have hcs : (A0x w * ψx w + A0y w * ψy w) ^ 2 ≤ (A0x w ^ 2 + A0y w ^ 2) * (ψx w ^ 2 + ψy w ^ 2) := by
              nlinarith only [sq_nonneg (A0x w * ψy w - A0y w * ψx w)]
            have hsq : |2 * f₀ w ^ 2 * ρe w ^ 2 * (A0x w * ψx w + A0y w * ψy w)| ^ 2 ≤ (32 * a + (1 / 32) * b) ^ 2 := by
              rw [sq_abs]
              have h1 : (2 * f₀ w ^ 2 * ρe w ^ 2 * (A0x w * ψx w + A0y w * ψy w)) ^ 2 ≤ 4 * a * b := by
                dsimp only [a, b]
                calc _ = 4 * f₀ w ^ 4 * ρe w ^ 4 * (A0x w * ψx w + A0y w * ψy w) ^ 2 := by ring
                  _ ≤ 4 * f₀ w ^ 4 * ρe w ^ 4 * ((A0x w ^ 2 + A0y w ^ 2) * (ψx w ^ 2 + ψy w ^ 2)) :=
                        mul_le_mul_of_nonneg_left hcs (by rw [show f₀ w ^ 4 = (f₀ w ^ 2) ^ 2 by ring, show ρe w ^ 4 = (ρe w ^ 2) ^ 2 by ring]; positivity)
                  _ = _ := by ring
              nlinarith only [h1, sq_nonneg (32 * a - (1 / 32) * b)]
            have hbn : 0 ≤ 32 * a + (1 / 32) * b := by
              exact add_nonneg (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (add_nonneg (sq_nonneg _) (sq_nonneg _))))
                (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (add_nonneg (sq_nonneg _) (sq_nonneg _))))
            nlinarith only [hsq, abs_nonneg (2 * f₀ w ^ 2 * ρe w ^ 2 * (A0x w * ψx w + A0y w * ψy w)), hbn]
    _ = 32 * (∫ w in ball (0 : ℂ) r ∩ T_w, f₀ w ^ 2 * ρe w ^ 2 * (A0x w ^ 2 + A0y w ^ 2)) +
          (1 / 32) * (∫ w in ball (0 : ℂ) r ∩ T_w, f₀ w ^ 2 * ρe w ^ 2 * (ψx w ^ 2 + ψy w ^ 2)) := by
        rw [integral_add
          (f := fun w => 32 * (f₀ w ^ 2 * ρe w ^ 2 * (A0x w ^ 2 + A0y w ^ 2)))
          (g := fun w => (1 / 32) * (f₀ w ^ 2 * ρe w ^ 2 * (ψx w ^ 2 + ψy w ^ 2)))
          (hI1_3.const_mul 32) (hI2_3.const_mul (1 / 32)),
          integral_const_mul, integral_const_mul]
    _ ≤ 32 * (h ^ 2 * (45 * 10 ^ 15 * E₀) * d ^ 2) + E₀ / 32 := by
        have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSb_E (sq_nonneg h)) (sq_nonneg d)) (by norm_num : (0 : ℝ) ≤ 32)
        linarith only [hS_b, hS_ψ, hm]
    _ ≤ E₀ / 16 := by
          have hhd2 : h ^ 2 * d ^ 2 ≤ 1 / (4 * K) := by
            have hh2 : h ^ 2 ≤ K := by by_cases h1 : h ≤ 1 <;> nlinarith only [sq_nonneg h, h1, hhK, hK_20]
            rw [hd_eq]; calc h ^ 2 * (1 / (2 * K)) ^ 2 = h ^ 2 / (4 * K ^ 2) := by ring
              _ ≤ K / (4 * K ^ 2) := by gcongr
              _ = 1 / (4 * K) := by field_simp [hK_pos.ne']
          have hE0_nn : 0 ≤ E₀ := le_trans (setIntegral_nonneg (measurableSet_ball.inter hTw_m) fun _ _ =>
            mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (add_nonneg (sq_nonneg _) (sq_nonneg _))) hS_ψ
          have hc : 32 * (45 * 10 ^ 15) * (h ^ 2 * d ^ 2) ≤ 1 / 32 := by
            calc 32 * (45 * 10 ^ 15) * (h ^ 2 * d ^ 2)
                ≤ 32 * (45 * 10 ^ 15) * (1 / (4 * K)) := by gcongr
              _ ≤ 32 * (45 * 10 ^ 15) * (1 / (4 * (10 : ℝ) ^ 20)) := by gcongr
              _ ≤ 1 / 32 := by norm_num
          nlinarith only [hc, hE0_nn]

private lemma e0_fr_lip {h r : ℝ} {Ge_r : ℝ → ℝ} (hr_pos : 0 < r) (hr_lt1 : r < 1)
    (hGe_lip : ∀ z₁ z₂ : ℂ,
      |(if ‖z₁‖ ≤ 1 then Ge_r (z₁.re ^ 2 + z₁.im ^ 2) - h else 0) -
       (if ‖z₂‖ ≤ 1 then Ge_r (z₂.re ^ 2 + z₂.im ^ 2) - h else 0)| ≤ (h / 2) * ‖z₁ - z₂‖)
    (hh : 0 < h) :
    ∀ z₁ z₂ : ℂ,
      |(if ‖z₁‖ ≤ 1 then Ge_r (((r : ℂ) * z₁).re ^ 2 + ((r : ℂ) * z₁).im ^ 2) - Ge_r (r ^ 2) else 0) -
       (if ‖z₂‖ ≤ 1 then Ge_r (((r : ℂ) * z₂).re ^ 2 + ((r : ℂ) * z₂).im ^ 2) - Ge_r (r ^ 2) else 0)| ≤
      (h / 2) * ‖z₁ - z₂‖ := by
  intro z₁ z₂
  set w₁ := min ‖z₁‖ 1; set w₂ := min ‖z₂‖ 1
  have hrew : ∀ z : ℂ, (if ‖z‖ ≤ 1 then Ge_r (((r : ℂ) * z).re ^ 2 + ((r : ℂ) * z).im ^ 2) - Ge_r (r ^ 2) else 0) =
      Ge_r (r ^ 2 * (min ‖z‖ 1) ^ 2) - Ge_r (r ^ 2) := fun z => by
    by_cases hz : ‖z‖ ≤ 1
    · rw [ite_eq_left hz, min_eq_left hz,
          show ((r : ℂ) * z).re ^ 2 + ((r : ℂ) * z).im ^ 2 = r ^ 2 * ‖z‖ ^ 2 by
            rw [← norm_sq_eq_re_im, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, mul_pow]]
    · rw [ite_eq_right hz, min_eq_right (not_le.1 hz).le, one_pow, mul_one, sub_self]
  rw [hrew z₁, hrew z₂, show (Ge_r (r ^ 2 * w₁ ^ 2) - Ge_r (r ^ 2)) - (Ge_r (r ^ 2 * w₂ ^ 2) - Ge_r (r ^ 2)) =
    Ge_r (r ^ 2 * w₁ ^ 2) - Ge_r (r ^ 2 * w₂ ^ 2) by ring]
  have hl := hGe_lip ((r * w₁ : ℝ) : ℂ) ((r * w₂ : ℝ) : ℂ)
  have h1 : ‖((r * w₁ : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hr_pos.le (le_min (norm_nonneg _) zero_le_one))]
    nlinarith only [hr_pos, hr_lt1, min_le_right ‖z₁‖ 1, le_min (norm_nonneg z₁) zero_le_one]
  have h2 : ‖((r * w₂ : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hr_pos.le (le_min (norm_nonneg _) zero_le_one))]
    nlinarith only [hr_pos, hr_lt1, min_le_right ‖z₂‖ 1, le_min (norm_nonneg z₂) zero_le_one]
  rw [ite_eq_left h1, ite_eq_left h2] at hl
  have hre_sq : ∀ x : ℝ, (x : ℂ).re ^ 2 + (x : ℂ).im ^ 2 = x ^ 2 := fun x => by simp
  rw [hre_sq, hre_sq, show (Ge_r ((r * w₁) ^ 2) - h) - (Ge_r ((r * w₂) ^ 2) - h) =
    Ge_r (r ^ 2 * w₁ ^ 2) - Ge_r (r ^ 2 * w₂ ^ 2) by ring_nf] at hl
  refine hl.trans (mul_le_mul_of_nonneg_left ?_ (by linarith only [hh]))
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, show r * w₁ - r * w₂ = r * (w₁ - w₂) by ring,
      abs_mul, abs_of_pos hr_pos]
  have hmin_l : |w₁ - w₂| ≤ |‖z₁‖ - ‖z₂‖| := by
    dsimp only [w₁, w₂]
    by_cases ha : ‖z₁‖ ≤ 1 <;> by_cases hb : ‖z₂‖ ≤ 1
    · rw [min_eq_left ha, min_eq_left hb]
    · rw [min_eq_left ha, min_eq_right (not_le.1 hb).le]
      rw [abs_of_nonpos (by linarith only [ha]), abs_of_nonpos (by linarith only [ha, not_le.1 hb])]
      linarith only [not_le.1 hb]
    · rw [min_eq_right (not_le.1 ha).le, min_eq_left hb]
      rw [abs_of_nonneg (by linarith only [hb]), abs_of_nonneg (by linarith only [hb, not_le.1 ha])]
      linarith only [not_le.1 ha]
    · rw [min_eq_right (not_le.1 ha).le, min_eq_right (not_le.1 hb).le, sub_self, abs_zero]
      exact abs_nonneg _
  calc r * |w₁ - w₂| ≤ 1 * |‖z₁‖ - ‖z₂‖| := mul_le_mul hr_lt1.le hmin_l (abs_nonneg _) zero_le_one
    _ ≤ ‖z₁ - z₂‖ := by rw [one_mul]; exact abs_norm_sub_norm_le z₁ z₂

private lemma e0_dxfr_bd {K h r : ℝ} {B₀ f₀ A0x A0y : ℂ → ℝ} (c : ℝ)
    (hh : 0 < h) (hr_pos : 0 < r) (hr_lt1 : r < 1)
    (hB0_cd : ContDiff ℝ 2 B₀)
    (hmul_maps : MapsTo (fun z : ℂ => (r : ℂ) * z) (closure unitDisk) unitDisk)
    (hB0_grad : ∀ z ∈ unitDisk, dx B₀ z = f₀ z ^ 2 * A0y z ∧ -dy B₀ z = f₀ z ^ 2 * A0x z)
    (hf0_bd : ∀ z ∈ closure unitDisk, 1 / 2 ≤ f₀ z ∧ f₀ z ≤ 1 ∧ |1 - f₀ z ^ 2| ≤ 4 * h ^ 2 / K ^ 2)
    (hA0_bd : ∀ z ∈ closure unitDisk, A0x z ^ 2 + A0y z ^ 2 ≤ h ^ 2 / 4) :
    ∃ M : ℝ, ∀ z ∈ unitDisk, ‖dx (fun w => B₀ ((r : ℂ) * w) - c) z‖ ≤ M ∧ ‖dy (fun w => B₀ ((r : ℂ) * w) - c) z‖ ≤ M := by
  refine ⟨h, fun z hz => ?_⟩
  have hmz := hmul_maps (subset_closure hz)
  have hdx_e : dx (fun w => B₀ ((r : ℂ) * w) - c) z = r * dx B₀ ((r : ℂ) * z) := by
    unfold dx; rw [deriv_sub_const]; exact e0_dx_mul_r hB0_cd r z
  have hdy_e : dy (fun w => B₀ ((r : ℂ) * w) - c) z = r * dy B₀ ((r : ℂ) * z) := by
    unfold dy; rw [deriv_sub_const]; exact e0_dy_mul_r hB0_cd r z
  obtain ⟨hbx, hby⟩ := hB0_grad ((r : ℂ) * z) hmz
  have hAb := hA0_bd ((r : ℂ) * z) (subset_closure hmz)
  have hfb := (hf0_bd ((r : ℂ) * z) (subset_closure hmz)).2.1
  have hfb0 : 0 ≤ f₀ ((r : ℂ) * z) := by linarith only [(hf0_bd ((r : ℂ) * z) (subset_closure hmz)).1]
  rw [hdx_e, hdy_e, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hr_pos, hbx,
      show dy B₀ ((r : ℂ) * z) = -(f₀ ((r : ℂ) * z) ^ 2 * A0x ((r : ℂ) * z)) by linarith only [hby], abs_neg]
  have hAx : |A0x ((r : ℂ) * z)| ≤ h / 2 := by
    nlinarith only [hAb, sq_abs (A0x ((r : ℂ) * z)), sq_nonneg (A0y ((r : ℂ) * z)), abs_nonneg (A0x ((r : ℂ) * z)), hh]
  have hAy : |A0y ((r : ℂ) * z)| ≤ h / 2 := by
    nlinarith only [hAb, sq_abs (A0y ((r : ℂ) * z)), sq_nonneg (A0x ((r : ℂ) * z)), abs_nonneg (A0y ((r : ℂ) * z)), hh]
  have hf2 : f₀ ((r : ℂ) * z) ^ 2 ≤ 1 := by nlinarith only [hfb0, hfb]
  constructor
  · rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    have h1 : f₀ ((r : ℂ) * z) ^ 2 * |A0y ((r : ℂ) * z)| ≤ h / 2 := by
      nlinarith only [hf2, hAy, abs_nonneg (A0y ((r : ℂ) * z)), hh]
    nlinarith only [hr_pos, hr_lt1, h1, hh]
  · rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    have h1 : f₀ ((r : ℂ) * z) ^ 2 * |A0x ((r : ℂ) * z)| ≤ h / 2 := by
      nlinarith only [hf2, hAx, abs_nonneg (A0x ((r : ℂ) * z)), hh]
    nlinarith only [hr_pos, hr_lt1, h1, hh]

private lemma e0_gr_dom {r d : ℝ} {U : Field}
    {f₀ χe ρe ψx ψy ax ay φ_r : ℂ → ℝ} {S_bad S_big : Finset (ℤ × ℤ)}
    (hr_lt1 : r < 1) (hr_ge_d : 1 - d / 4 ≤ r)
    (hmul_maps : MapsTo (fun z : ℂ => (r : ℂ) * z) (closure unitDisk) unitDisk)
    (hS_bad_cover : ∀ z ∈ closure unitDisk, ‖U.1 z‖ < 1 / 2 →
      ∃ p ∈ S_bad, (p.1 : ℝ) * d ≤ z.re ∧ z.re ≤ ((p.1 : ℝ) + 1) * d ∧
        (p.2 : ℝ) * d ≤ z.im ∧ z.im ≤ ((p.2 : ℝ) + 1) * d)
    (hS_big_mem : ∀ p ∈ S_bad, ∀ q : ℤ × ℤ, (-1 : ℤ) ≤ q.1 → q.1 ≤ 1 → (-1 : ℤ) ≤ q.2 → q.2 ≤ 1 →
      (p.1 + q.1, p.2 + q.2) ∈ S_big)
    (hU_eq_cl : ∀ z ∈ closure unitDisk, U.1 z = (f₀ z * ρe z : ℝ) * Complex.exp ((χe z : ℂ) * Complex.I))
    (hφr_dx : ∀ z ∈ closure unitDisk, dx φ_r z = r * (ψx ((r : ℂ) * z) + ax ((r : ℂ) * z)))
    (hφr_dy : ∀ z ∈ closure unitDisk, dy φ_r z = r * (ψy ((r : ℂ) * z) + ay ((r : ℂ) * z))) :
    ∀ z ∈ unitDisk,
      (∀ p ∈ S_big, ¬ ((p.1 : ℝ) * d ≤ z.re ∧ z.re ≤ ((p.1 : ℝ) + 1) * d ∧
        (p.2 : ℝ) * d ≤ z.im ∧ z.im ≤ ((p.2 : ℝ) + 1) * d)) →
      dx φ_r z ^ 2 + dy φ_r z ^ 2 ≤
        r ^ 2 * (8 * (f₀ ((r : ℂ) * z) ^ 2 * ρe ((r : ℂ) * z) ^ 2 *
          (ψx ((r : ℂ) * z) ^ 2 + ψy ((r : ℂ) * z) ^ 2) + (ax ((r : ℂ) * z) ^ 2 + ay ((r : ℂ) * z) ^ 2))) := by
  intro z hz hnot
  have hmz := hmul_maps (subset_closure hz)
  have hge_half : 1 / 2 ≤ ‖U.1 ((r : ℂ) * z)‖ := by
    by_contra hlt; push Not at hlt
    obtain ⟨p, hp, hx1, hx2, hy1, hy2⟩ := hS_bad_cover ((r : ℂ) * z) (subset_closure hmz) hlt
    have hdiff_n : ‖z - (r : ℂ) * z‖ ≤ d / 4 := by
      rw [show z - (r : ℂ) * z = ((1 - r : ℝ) : ℂ) * z by push_cast; ring, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by linarith only [hr_lt1])]
      have hzn : ‖z‖ < 1 := by rwa [unitDisk, mem_ball_zero_iff] at hz
      have h1 : (1 - r) * ‖z‖ ≤ (1 - r) * 1 := mul_le_mul_of_nonneg_left hzn.le (by linarith only [hr_lt1])
      linarith only [h1, hr_ge_d]
    have hxr := abs_le.1 ((Complex.abs_re_le_norm (z - (r : ℂ) * z)).trans hdiff_n)
    have hyi := abs_le.1 ((Complex.abs_im_le_norm (z - (r : ℂ) * z)).trans hdiff_n)
    rw [Complex.sub_re] at hxr; rw [Complex.sub_im] at hyi
    set dx_i : ℤ := if z.re < (p.1 : ℝ) * d then -1 else if ((p.1 : ℝ) + 1) * d < z.re then 1 else 0
    set dy_i : ℤ := if z.im < (p.2 : ℝ) * d then -1 else if ((p.2 : ℝ) + 1) * d < z.im then 1 else 0
    have hp_big : (p.1 + dx_i, p.2 + dy_i) ∈ S_big :=
      hS_big_mem p hp (dx_i, dy_i) (by dsimp only [dx_i]; split_ifs <;> omega) (by dsimp only [dx_i]; split_ifs <;> omega)
        (by dsimp only [dy_i]; split_ifs <;> omega) (by dsimp only [dy_i]; split_ifs <;> omega)
    refine hnot (p.1 + dx_i, p.2 + dy_i) hp_big ⟨?_, ?_, ?_, ?_⟩
    · dsimp only [dx_i]; split_ifs <;> push_cast <;> linarith
    · dsimp only [dx_i]; split_ifs <;> push_cast <;> linarith
    · dsimp only [dy_i]; split_ifs <;> push_cast <;> linarith
    · dsimp only [dy_i]; split_ifs <;> push_cast <;> linarith
  have hfρ_sq : 1 / 4 ≤ f₀ ((r : ℂ) * z) ^ 2 * ρe ((r : ℂ) * z) ^ 2 := by
    have hn : ‖U.1 ((r : ℂ) * z)‖ ^ 2 = f₀ ((r : ℂ) * z) ^ 2 * ρe ((r : ℂ) * z) ^ 2 := by
      rw [hU_eq_cl ((r : ℂ) * z) (subset_closure hmz), norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring
    rw [← hn]; nlinarith only [hge_half]
  rw [hφr_dx z (subset_closure hz), hφr_dy z (subset_closure hz)]
  have h2x := sq_add_le_two (ψx ((r : ℂ) * z)) (ax ((r : ℂ) * z))
  have h2y := sq_add_le_two (ψy ((r : ℂ) * z)) (ay ((r : ℂ) * z))
  have hsum : (ψx ((r : ℂ) * z) + ax ((r : ℂ) * z)) ^ 2 + (ψy ((r : ℂ) * z) + ay ((r : ℂ) * z)) ^ 2 ≤
      8 * (f₀ ((r : ℂ) * z) ^ 2 * ρe ((r : ℂ) * z) ^ 2 *
        (ψx ((r : ℂ) * z) ^ 2 + ψy ((r : ℂ) * z) ^ 2) + (ax ((r : ℂ) * z) ^ 2 + ay ((r : ℂ) * z) ^ 2)) := by
    have hm := mul_le_mul_of_nonneg_right hfρ_sq (add_nonneg (sq_nonneg (ψx ((r : ℂ) * z))) (sq_nonneg (ψy ((r : ℂ) * z))))
    linarith only [h2x, h2y, hm, sq_nonneg (ax ((r : ℂ) * z)), sq_nonneg (ay ((r : ℂ) * z))]
  have hm2 := mul_le_mul_of_nonneg_left hsum (sq_nonneg r)
  linarith only [hm2, show (r * (ψx ((r : ℂ) * z) + ax ((r : ℂ) * z))) ^ 2 + (r * (ψy ((r : ℂ) * z) + ay ((r : ℂ) * z))) ^ 2 =
    r ^ 2 * ((ψx ((r : ℂ) * z) + ax ((r : ℂ) * z)) ^ 2 + (ψy ((r : ℂ) * z) + ay ((r : ℂ) * z)) ^ 2) by ring]

private lemma e0_tail_bound {r Mcr Mcr0 E₀ : ℝ} {crossFn : ℂ → ℝ}
    (hr_pos : 0 < r) (hr_lt1 : r < 1) (hcr_c : Continuous crossFn)
    (hMcr : ∀ x ∈ closure unitDisk, ‖crossFn x‖ ≤ Mcr) (hMcr_le : Mcr ≤ Mcr0)
    (hMcr_pos : 0 < Mcr0) (h1r : 1 - r ≤ E₀ / (128 * Mcr0)) :
    |∫ z in unitDisk \ ball (0 : ℂ) r, crossFn z| ≤ E₀ / 16 := by
  have hfin_t : IsFiniteMeasure (volume.restrict (unitDisk \ ball (0 : ℂ) r)) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact lt_of_le_of_lt (measure_mono (sdiff_subset.trans subset_closure)) unitDisk_isCompact_closure.measure_lt_top⟩
  have hvol : volume.real (unitDisk \ ball (0 : ℂ) r) = Real.pi * (1 - r ^ 2) := by
    have hb1_fin : volume (ball (0 : ℂ) 1) ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono (μ := volume) ball_subset_closedBall)
        (isCompact_closedBall (0 : ℂ) 1).measure_lt_top).ne
    rw [show unitDisk = ball (0 : ℂ) 1 from rfl,
        measureReal_def,
        measure_sdiff (ball_subset_ball hr_lt1.le) measurableSet_ball.nullMeasurableSet
          (ne_top_of_le_ne_top hb1_fin (measure_mono (ball_subset_ball hr_lt1.le))),
        ENNReal.toReal_sub_of_le (measure_mono (ball_subset_ball hr_lt1.le)) hb1_fin,
        ← measureReal_def, ← measureReal_def,
        volume_real_ball (0 : ℂ) (by norm_num : (0 : ℝ) ≤ 1),
        volume_real_ball (0 : ℂ) hr_pos.le]; ring
  have hpi_bd : Real.pi * (1 - r ^ 2) ≤ 4 * (2 * (1 - r)) := by
    have h1 : 1 - r ^ 2 = (1 + r) * (1 - r) := by ring
    have h2 : 1 - r ^ 2 ≤ 2 * (1 - r) := by
      rw [h1]; exact mul_le_mul_of_nonneg_right (by linarith only [hr_lt1]) (by linarith only [hr_lt1])
    have h3 : 0 ≤ 1 - r ^ 2 := by rw [h1]; exact mul_nonneg (by linarith only [hr_pos]) (by linarith only [hr_lt1])
    exact mul_le_mul Real.pi_lt_four.le h2 h3 (by norm_num)
  calc |∫ z in unitDisk \ ball (0 : ℂ) r, crossFn z|
      ≤ ∫ z in unitDisk \ ball (0 : ℂ) r, |crossFn z| := abs_integral_le_integral_abs
    _ ≤ ∫ _ in unitDisk \ ball (0 : ℂ) r, Mcr0 :=
          setIntegral_mono_on ((hint_unitDisk_of_cont hcr_c).mono_set sdiff_subset).abs (integrable_const Mcr0)
            (unitDisk_isOpen.measurableSet.diff measurableSet_ball) fun z hz =>
            (show |crossFn z| ≤ Mcr by simpa [Real.norm_eq_abs] using hMcr z (subset_closure hz.1)).trans hMcr_le
    _ = Mcr0 * (Real.pi * (1 - r ^ 2)) := by rw [setIntegral_const, smul_eq_mul, mul_comm, hvol]
    _ ≤ Mcr0 * (4 * (2 * (1 - r))) := mul_le_mul_of_nonneg_left hpi_bd hMcr_pos.le
    _ ≤ Mcr0 * (8 * (E₀ / (128 * Mcr0))) := mul_le_mul_of_nonneg_left (by linarith only [h1r]) hMcr_pos.le
    _ = E₀ / 16 := by field_simp [hMcr_pos.ne']; ring

private lemma e0_phi_r_dx {r : ℝ} {φ ωx ωy : ℂ → ℝ} {z : ℂ}
    (hfd : HasFDerivAt φ (ωx ((r : ℂ) * z) • Complex.reCLM + ωy ((r : ℂ) * z) • Complex.imCLM) ((r : ℂ) * z)) :
    dx (fun w => φ ((r : ℂ) * w)) z = r * ωx ((r : ℂ) * z) := by
  have hlin : HasDerivAt (fun s : ℝ => (r : ℂ) * (z + (s : ℂ))) (r : ℂ) 0 := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    have : (fun s : ℝ => (r : ℂ) * (z + ((0 + s : ℝ) : ℂ)) - (r : ℂ) * (z + ((0 : ℝ) : ℂ)) - s • (r : ℂ)) = fun _ => 0 := by
      funext s; rw [Complex.real_smul]; push_cast; ring
    rw [this]; exact Asymptotics.isLittleO_zero _ _
  have hfd' : HasFDerivAt φ (ωx ((r : ℂ) * z) • Complex.reCLM + ωy ((r : ℂ) * z) • Complex.imCLM) ((r : ℂ) * (z + ((0 : ℝ) : ℂ))) := by
    simpa using hfd
  have hd := hfd'.comp_hasDerivAt (x := (0 : ℝ)) hlin
  change deriv (φ ∘ fun s : ℝ => (r : ℂ) * (z + (s : ℂ))) 0 = _
  rw [hd.deriv]; simp [mul_comm]

private lemma e0_phi_r_dy {r : ℝ} {φ ωx ωy : ℂ → ℝ} {z : ℂ}
    (hfd : HasFDerivAt φ (ωx ((r : ℂ) * z) • Complex.reCLM + ωy ((r : ℂ) * z) • Complex.imCLM) ((r : ℂ) * z)) :
    dy (fun w => φ ((r : ℂ) * w)) z = r * ωy ((r : ℂ) * z) := by
  have hlin : HasDerivAt (fun s : ℝ => (r : ℂ) * (z + Complex.I * (s : ℂ))) ((r : ℂ) * Complex.I) 0 := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    have : (fun s : ℝ => (r : ℂ) * (z + Complex.I * ((0 + s : ℝ) : ℂ)) - (r : ℂ) * (z + Complex.I * ((0 : ℝ) : ℂ)) - s • ((r : ℂ) * Complex.I)) = fun _ => 0 := by
      funext s; rw [Complex.real_smul]; push_cast; ring
    rw [this]; exact Asymptotics.isLittleO_zero _ _
  have hfd' : HasFDerivAt φ (ωx ((r : ℂ) * z) • Complex.reCLM + ωy ((r : ℂ) * z) • Complex.imCLM) ((r : ℂ) * (z + Complex.I * ((0 : ℝ) : ℂ))) := by
    simpa using hfd
  have hd := hfd'.comp_hasDerivAt (x := (0 : ℝ)) hlin
  change deriv (φ ∘ fun s : ℝ => (r : ℂ) * (z + Complex.I * (s : ℂ))) 0 = _
  rw [hd.deriv]; simp [mul_comm]

private lemma e0_assemble_false {r E₀ : ℝ} {f₀ A0x A0y ρe ψx ψy ax ay : ℂ → ℝ} {T_w : Set ℂ}
    (hr_lt1 : r < 1) (hTw_m : MeasurableSet T_w)
    (hf0_cd : ContDiff ℝ 2 f₀) (hA0x_c : Continuous A0x) (hA0y_c : Continuous A0y)
    (hρe_cd : ContDiff ℝ 2 ρe) (hψx_cd : ContDiff ℝ 1 ψx) (hψy_cd : ContDiff ℝ 1 ψy)
    (hax_c : ContinuousOn ax (closure unitDisk)) (hay_c : ContinuousOn ay (closure unitDisk))
    (hE0_pos : 0 < E₀)
    (hLM : E₀ + 2 * ∫ z in unitDisk, f₀ z ^ 2 * (1 - ρe z ^ 2) * (A0x z * ψx z + A0y z * ψy z) ≤ 0)
    (htail : |∫ z in unitDisk \ ball (0 : ℂ) r, 2 * f₀ z ^ 2 * (1 - ρe z ^ 2) * (A0x z * ψx z + A0y z * ψy z)| ≤ E₀ / 16)
    (h_out : |∫ w in ball (0 : ℂ) r \ T_w, 2 * f₀ w ^ 2 * (1 - ρe w ^ 2) * (A0x w * ψx w + A0y w * ψy w)| ≤ E₀ / 2)
    (h_in_1 : |∫ w in ball (0 : ℂ) r ∩ T_w, 2 * f₀ w ^ 2 * (A0x w * (ψx w + ax w) + A0y w * (ψy w + ay w))| ≤ E₀ / 16)
    (h_in_2 : |∫ w in ball (0 : ℂ) r ∩ T_w, 2 * f₀ w ^ 2 * (A0x w * ax w + A0y w * ay w)| ≤ E₀ / 16)
    (h_in_3 : |∫ w in ball (0 : ℂ) r ∩ T_w, 2 * f₀ w ^ 2 * ρe w ^ 2 * (A0x w * ψx w + A0y w * ψy w)| ≤ E₀ / 16) :
    False := by
  let crossFn : ℂ → ℝ := fun z => 2 * f₀ z ^ 2 * (1 - ρe z ^ 2) * (A0x z * ψx z + A0y z * ψy z)
  have hcr_c : Continuous crossFn :=
    ((continuous_const.mul (hf0_cd.continuous.pow 2)).mul (continuous_const.sub (hρe_cd.continuous.pow 2))).mul
      ((hA0x_c.mul hψx_cd.continuous).add (hA0y_c.mul hψy_cd.continuous))
  have hsplit_all : ∫ w in unitDisk, crossFn w =
      (∫ w in unitDisk \ ball (0 : ℂ) r, crossFn w) +
      (∫ w in ball (0 : ℂ) r \ T_w, crossFn w) +
      (∫ w in ball (0 : ℂ) r ∩ T_w, crossFn w) := by
    have hi := hint_unitDisk_of_cont hcr_c
    have h1 : ∫ w in unitDisk, crossFn w =
        (∫ w in unitDisk \ ball (0 : ℂ) r, crossFn w) + (∫ w in ball (0 : ℂ) r, crossFn w) := by
      have hu : unitDisk \ ball (0 : ℂ) r ∪ ball (0 : ℂ) r = unitDisk := by
        ext x; simp only [mem_union, Set.mem_sdiff]; constructor
        · rintro (⟨h1, _⟩ | h2); exact h1; exact ball_subset_ball hr_lt1.le h2
        · intro hx; by_cases hb : x ∈ ball (0 : ℂ) r; exact Or.inr hb; exact Or.inl ⟨hx, hb⟩
      rw [← setIntegral_union disjoint_sdiff_self_left measurableSet_ball
          (hi.mono_set sdiff_subset) (hi.mono_set (ball_subset_ball hr_lt1.le)), hu]
    have h2 : ∫ w in ball (0 : ℂ) r, crossFn w =
        (∫ w in ball (0 : ℂ) r \ T_w, crossFn w) + (∫ w in ball (0 : ℂ) r ∩ T_w, crossFn w) := by
      have hd : Disjoint (ball (0 : ℂ) r \ T_w) (ball (0 : ℂ) r ∩ T_w) :=
        disjoint_left.2 fun _ ha hb => ha.2 hb.2
      rw [← setIntegral_union hd (measurableSet_ball.inter hTw_m)
          (hi.mono_set (sdiff_subset.trans (ball_subset_ball hr_lt1.le)))
          (hi.mono_set (inter_subset_left.trans (ball_subset_ball hr_lt1.le))),
          sdiff_union_inter]
    linarith only [h1, h2]
  have h_in_all : |∫ w in ball (0 : ℂ) r ∩ T_w, crossFn w| ≤ 3 * E₀ / 16 := by
    have hωx_c : ContinuousOn (fun w => ψx w + ax w) (closure unitDisk) := hψx_cd.continuous.continuousOn.add hax_c
    have hωy_c : ContinuousOn (fun w => ψy w + ay w) (closure unitDisk) := hψy_cd.continuous.continuousOn.add hay_c
    have hhi1 : IntegrableOn (fun w => 2 * f₀ w ^ 2 * (A0x w * (ψx w + ax w) + A0y w * (ψy w + ay w))) (ball (0 : ℂ) r ∩ T_w) volume :=
      (((continuousOn_const.mul (hf0_cd.continuous.continuousOn.pow 2)).mul
        ((hA0x_c.continuousOn.mul hωx_c).add (hA0y_c.continuousOn.mul hωy_c))).integrableOn_compact
        unitDisk_isCompact_closure).mono_set (inter_subset_left.trans ((ball_subset_ball hr_lt1.le).trans subset_closure))
    have hhi2 : IntegrableOn (fun w => 2 * f₀ w ^ 2 * (A0x w * ax w + A0y w * ay w)) (ball (0 : ℂ) r ∩ T_w) volume :=
      (((continuousOn_const.mul (hf0_cd.continuous.continuousOn.pow 2)).mul
        ((hA0x_c.continuousOn.mul hax_c).add (hA0y_c.continuousOn.mul hay_c))).integrableOn_compact
        unitDisk_isCompact_closure).mono_set (inter_subset_left.trans ((ball_subset_ball hr_lt1.le).trans subset_closure))
    have hhi3 : IntegrableOn (fun w => 2 * f₀ w ^ 2 * ρe w ^ 2 * (A0x w * ψx w + A0y w * ψy w)) (ball (0 : ℂ) r ∩ T_w) volume :=
      (hint_unitDisk_of_cont (((continuous_const.mul (hf0_cd.continuous.pow 2)).mul (hρe_cd.continuous.pow 2)).mul
        ((hA0x_c.mul hψx_cd.continuous).add (hA0y_c.mul hψy_cd.continuous)))).mono_set (inter_subset_left.trans (ball_subset_ball hr_lt1.le))
    have hhi12 : IntegrableOn (fun w => 2 * f₀ w ^ 2 * (A0x w * (ψx w + ax w) + A0y w * (ψy w + ay w)) -
        2 * f₀ w ^ 2 * (A0x w * ax w + A0y w * ay w)) (ball (0 : ℂ) r ∩ T_w) volume := hhi1.sub hhi2
    have heq_in : ∫ w in ball (0 : ℂ) r ∩ T_w, crossFn w =
        (∫ w in ball (0 : ℂ) r ∩ T_w, 2 * f₀ w ^ 2 * (A0x w * (ψx w + ax w) + A0y w * (ψy w + ay w))) -
        (∫ w in ball (0 : ℂ) r ∩ T_w, 2 * f₀ w ^ 2 * (A0x w * ax w + A0y w * ay w)) -
        (∫ w in ball (0 : ℂ) r ∩ T_w, 2 * f₀ w ^ 2 * ρe w ^ 2 * (A0x w * ψx w + A0y w * ψy w)) := by
      rw [← integral_sub hhi1 hhi2, ← integral_sub hhi12 hhi3]
      refine setIntegral_congr_fun (measurableSet_ball.inter hTw_m) fun w _ => by
        dsimp only [crossFn]; ring
    rw [heq_in]
    set I1 := ∫ w in ball (0 : ℂ) r ∩ T_w, 2 * f₀ w ^ 2 * (A0x w * (ψx w + ax w) + A0y w * (ψy w + ay w))
    set I2 := ∫ w in ball (0 : ℂ) r ∩ T_w, 2 * f₀ w ^ 2 * (A0x w * ax w + A0y w * ay w)
    set I3 := ∫ w in ball (0 : ℂ) r ∩ T_w, 2 * f₀ w ^ 2 * ρe w ^ 2 * (A0x w * ψx w + A0y w * ψy w)
    calc |(I1 - I2) - I3| ≤ |I1 - I2| + |I3| := abs_sub (I1 - I2) I3
      _ ≤ (|I1| + |I2|) + |I3| := by linarith only [abs_sub I1 I2]
      _ ≤ 3 * E₀ / 16 := by linarith only [h_in_1, h_in_2, h_in_3]
  have htot : |∫ w in unitDisk, crossFn w| ≤ 3 * E₀ / 4 := by
    rw [hsplit_all]
    linarith only [htail, h_out, h_in_all, hE0_pos,
      abs_add_le ((∫ w in unitDisk \ ball (0 : ℂ) r, crossFn w) + (∫ w in ball (0 : ℂ) r \ T_w, crossFn w))
        (∫ w in ball (0 : ℂ) r ∩ T_w, crossFn w),
      abs_add_le (∫ w in unitDisk \ ball (0 : ℂ) r, crossFn w) (∫ w in ball (0 : ℂ) r \ T_w, crossFn w)]
  have hLM' : E₀ + ∫ w in unitDisk, crossFn w ≤ 0 := by
    have heq : 2 * ∫ z in unitDisk, f₀ z ^ 2 * (1 - ρe z ^ 2) * (A0x z * ψx z + A0y z * ψy z) =
        ∫ w in unitDisk, crossFn w := by
      rw [← integral_const_mul]; congr 1; funext w; dsimp only [crossFn]; ring
    linarith only [hLM, heq]
  linarith only [hLM', (abs_le.1 htot).1, hE0_pos]

lemma e0_cross_contradiction {K h E₀ : ℝ} {U : Field}
    (hh : 0 < h) (hhK : h ^ 4 ≤ K) (hU : okF U)
    (hK_pos : 0 < K) (hK_100 : (100 : ℝ) ≤ K)
    (hh_le_K : h ≤ K ^ ((1 : ℝ) / 4)) (hK14_ge : (10 : ℝ) ^ 35 ≤ K ^ ((1 : ℝ) / 4))
    (h8 : 8 * h ≤ K) (hnorm_le : ∀ z ∈ closure unitDisk, ‖U.1 z‖ ≤ 1)
    {Ge_r : ℝ → ℝ} (hGe_r_cd : ContDiff ℝ 2 Ge_r)
    (hGe_lip : ∀ z₁ z₂ : ℂ,
      |(if ‖z₁‖ ≤ 1 then Ge_r (z₁.re ^ 2 + z₁.im ^ 2) - h else 0) -
       (if ‖z₂‖ ≤ 1 then Ge_r (z₂.re ^ 2 + z₂.im ^ 2) - h else 0)| ≤ (h / 2) * ‖z₁ - z₂‖)
    {f₀ A0x A0y χe ρe ψx ψy ax ay φ : ℂ → ℝ}
    (hf0_cd : ContDiff ℝ 2 f₀) (hA0x_c : Continuous A0x) (hA0y_c : Continuous A0y)
    (hρe_cd : ContDiff ℝ 2 ρe) (hψx_cd : ContDiff ℝ 1 ψx) (hψy_cd : ContDiff ℝ 1 ψy)
    (hf0_bd : ∀ z ∈ closure unitDisk, 1 / 2 ≤ f₀ z ∧ f₀ z ≤ 1 ∧ |1 - f₀ z ^ 2| ≤ 4 * h ^ 2 / K ^ 2)
    (hA0_bd : ∀ z ∈ closure unitDisk, A0x z ^ 2 + A0y z ^ 2 ≤ h ^ 2 / 4)
    (hB0_grad : ∀ z ∈ unitDisk,
      dx (fun w => Ge_r (w.re ^ 2 + w.im ^ 2)) z = f₀ z ^ 2 * A0y z ∧
      -dy (fun w => Ge_r (w.re ^ 2 + w.im ^ 2)) z = f₀ z ^ 2 * A0x z)
    (hU_eq_cl : ∀ z ∈ closure unitDisk, U.1 z = (f₀ z * ρe z : ℝ) * Complex.exp ((χe z : ℂ) * Complex.I))
    (hax_c : ContinuousOn ax (closure unitDisk)) (hay_c : ContinuousOn ay (closure unitDisk))
    (hE0_def : E₀ = ∫ z in unitDisk,
      f₀ z ^ 2 * (dx ρe z ^ 2 + dy ρe z ^ 2) + f₀ z ^ 2 * ρe z ^ 2 * (ψx z ^ 2 + ψy z ^ 2) +
        (magB U z - Ge_r (z.re ^ 2 + z.im ^ 2)) ^ 2 + K ^ 2 / 4 * f₀ z ^ 4 * (1 - ρe z ^ 2) ^ 2)
    (ha_l2 : ∫ z in unitDisk, (ax z ^ 2 + ay z ^ 2) ≤ 4 * E₀)
    (hφ_fderiv : ∀ z ∈ unitDisk, HasFDerivAt φ ((fun w => ψx w + ax w) z • Complex.reCLM + (fun w => ψy w + ay w) z • Complex.imCLM) z)
    (hφ_cd2 : ContDiffOn ℝ 2 φ unitDisk)
    (hE0_pos : 0 < E₀)
    (hLM : E₀ + 2 * ∫ z in unitDisk, f₀ z ^ 2 * (1 - ρe z ^ 2) * (A0x z * ψx z + A0y z * ψy z) ≤ 0)
    (S_bad S_big : Finset (ℤ × ℤ))
    (hS_bad_cover : ∀ z ∈ closure unitDisk, ‖U.1 z‖ < 1 / 2 →
      ∃ p ∈ S_bad, (p.1 : ℝ) * (1 / (2 * K)) ≤ z.re ∧ z.re ≤ ((p.1 : ℝ) + 1) * (1 / (2 * K)) ∧
        (p.2 : ℝ) * (1 / (2 * K)) ≤ z.im ∧ z.im ≤ ((p.2 : ℝ) + 1) * (1 / (2 * K)))
    (hS_big_mem : ∀ p ∈ S_bad, ∀ q : ℤ × ℤ, (-1 : ℤ) ≤ q.1 → q.1 ≤ 1 → (-1 : ℤ) ≤ q.2 → q.2 ≤ 1 →
      (p.1 + q.1, p.2 + q.2) ∈ S_big)
    (hS_bad_E0 : (S_bad.card : ℝ) ≤ 5 * 10 ^ 15 * E₀)
    (hS_bad_h : (S_bad.card : ℝ) ≤ 2 * 10 ^ 16 * (h ^ 2 + 1))
    (hS_big_card : (S_big.card : ℝ) ≤ 9 * (S_bad.card : ℝ))
    (hS_big_bd : ∀ p ∈ S_big, |(p.1 : ℝ) * (1 / (2 * K))| ≤ 2 ∧ |(p.2 : ℝ) * (1 / (2 * K))| ≤ 2) :
    False := by
  let B₀ : ℂ → ℝ := fun z => Ge_r (z.re ^ 2 + z.im ^ 2)
  have hB0_cd : ContDiff ℝ 2 B₀ := hGe_r_cd.comp ((Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2))
  let ωx : ℂ → ℝ := fun z => ψx z + ax z
  let ωy : ℂ → ℝ := fun z => ψy z + ay z
  have hωx_c : ContinuousOn ωx (closure unitDisk) := hψx_cd.continuous.continuousOn.add hax_c
  have hωy_c : ContinuousOn ωy (closure unitDisk) := hψy_cd.continuous.continuousOn.add hay_c
  let d : ℝ := 1 / (2 * K)
  have hd_pos : 0 < d := by positivity
  have hd_le1 : d ≤ 1 := by unfold d; rw [div_le_one (by positivity)]; linarith only [hK_100]
  let gFn : ℂ → ℝ := fun z => 8 * (f₀ z ^ 2 * ρe z ^ 2 * (ψx z ^ 2 + ψy z ^ 2) + (ax z ^ 2 + ay z ^ 2))
  have hgFn_c : ContinuousOn gFn (closure unitDisk) :=
    continuousOn_const.mul ((((hf0_cd.continuous.continuousOn.pow 2).mul (hρe_cd.continuous.continuousOn.pow 2)).mul
      ((hψx_cd.continuous.continuousOn.pow 2).add (hψy_cd.continuous.continuousOn.pow 2))).add
      ((hax_c.pow 2).add (hay_c.pow 2)))
  have hgFn_int : ∫ z in unitDisk, gFn z ≤ 40 * E₀ := by
    have hi1 : IntegrableOn (fun z => f₀ z ^ 2 * ρe z ^ 2 * (ψx z ^ 2 + ψy z ^ 2)) unitDisk volume :=
      hint_unitDisk_of_cont (((hf0_cd.continuous.pow 2).mul (hρe_cd.continuous.pow 2)).mul
        ((hψx_cd.continuous.pow 2).add (hψy_cd.continuous.pow 2)))
    have hi2 : IntegrableOn (fun z => ax z ^ 2 + ay z ^ 2) unitDisk volume :=
      (((hax_c.pow 2).add (hay_c.pow 2)).integrableOn_compact unitDisk_isCompact_closure).mono_set subset_closure
    have h1 : ∫ z in unitDisk, f₀ z ^ 2 * ρe z ^ 2 * (ψx z ^ 2 + ψy z ^ 2) ≤ E₀ := by
      rw [hE0_def]; exact int_psi_le_E0 (K := K) hf0_cd hB0_cd hρe_cd hψx_cd hψy_cd hU
    rw [show (∫ z in unitDisk, gFn z) = 8 * ∫ z in unitDisk, (f₀ z ^ 2 * ρe z ^ 2 * (ψx z ^ 2 + ψy z ^ 2) + (ax z ^ 2 + ay z ^ 2)) by
      unfold gFn; exact integral_const_mul _ _,
      integral_add (f := fun z => f₀ z ^ 2 * ρe z ^ 2 * (ψx z ^ 2 + ψy z ^ 2))
        (g := fun z => ax z ^ 2 + ay z ^ 2) hi1 hi2]
    linarith only [h1, ha_l2]
  set crossFn : ℂ → ℝ := fun z => 2 * f₀ z ^ 2 * (1 - ρe z ^ 2) * (A0x z * ψx z + A0y z * ψy z)
  have hcr_c : Continuous crossFn :=
    ((continuous_const.mul (hf0_cd.continuous.pow 2)).mul (continuous_const.sub (hρe_cd.continuous.pow 2))).mul
      ((hA0x_c.mul hψx_cd.continuous).add (hA0y_c.mul hψy_cd.continuous))
  obtain ⟨Mcr, hMcr⟩ := unitDisk_isCompact_closure.exists_bound_of_continuousOn hcr_c.continuousOn
  set Mcr0 : ℝ := max Mcr 1
  have hMcr_pos : 0 < Mcr0 := by positivity
  set r : ℝ := max (1 - d / 4) (1 - E₀ / (128 * Mcr0))
  have hr_lt1 : r < 1 := max_lt (by linarith) (by linarith [div_pos hE0_pos (by positivity : 0 < 128 * Mcr0)])
  have hr_ge_d : 1 - d / 4 ≤ r := le_max_left _ _
  have hr_gt_half : 1 / 2 < r := by
    have : d ≤ 1 := hd_le1; linarith
  have hr_pos : 0 < r := by linarith
  -- Tail bound: |∫_{unitDisk \ ball 0 r} crossFn| ≤ E₀ / 16
  have htail : |∫ z in unitDisk \ ball (0 : ℂ) r, crossFn z| ≤ E₀ / 16 :=
    e0_tail_bound hr_pos hr_lt1 hcr_c hMcr (le_max_left _ _) hMcr_pos
      (by linarith only [le_max_right (1 - d / 4) (1 - E₀ / (128 * Mcr0))])
  -- Apply boxUnion_bound to scaled functions F_r, φ_r, g_r on unitDisk with grid S_big
  set F_r : ℂ → ℝ := fun z => B₀ ((r : ℂ) * z) - Ge_r (r ^ 2)
  set φ_r : ℂ → ℝ := fun z => φ ((r : ℂ) * z)
  set g_r : ℂ → ℝ := fun z => r ^ 2 * gFn ((r : ℂ) * z)
  have hmul_maps : MapsTo (fun z : ℂ => (r : ℂ) * z) (closure unitDisk) unitDisk := fun z hz => by
    rw [unitDisk, mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    have hz1 : ‖z‖ ≤ 1 := by simpa [unitDisk_closure, mem_closedBall_zero_iff] using hz
    nlinarith
  have hFr_cd : ContDiff ℝ 2 F_r := (hB0_cd.comp (contDiff_const.mul contDiff_id)).sub contDiff_const
  have hφr_cd2 : ContDiffOn ℝ 2 φ_r unitDisk :=
    hφ_cd2.comp (contDiff_const.mul contDiff_id).contDiffOn fun z hz => hmul_maps (subset_closure hz)
  have hφr_c : ContinuousOn φ_r (closure unitDisk) :=
    hφ_cd2.continuousOn.comp (continuous_const.mul continuous_id).continuousOn hmul_maps
  have hφr_dx : ∀ z ∈ closure unitDisk, dx φ_r z = r * ωx ((r : ℂ) * z) := fun z hz =>
    e0_phi_r_dx (ωx := ωx) (ωy := ωy) (hφ_fderiv ((r : ℂ) * z) (hmul_maps hz))
  have hφr_dy : ∀ z ∈ closure unitDisk, dy φ_r z = r * ωy ((r : ℂ) * z) := fun z hz =>
    e0_phi_r_dy (ωx := ωx) (ωy := ωy) (hφ_fderiv ((r : ℂ) * z) (hmul_maps hz))
  have hdxφr_c : ContinuousOn (dx φ_r) (closure unitDisk) :=
    (continuousOn_const.mul (hωx_c.comp (continuous_const.mul continuous_id).continuousOn (hmul_maps.mono subset_rfl subset_closure))).congr
      fun z hz => hφr_dx z hz
  have hdyφr_c : ContinuousOn (dy φ_r) (closure unitDisk) :=
    (continuousOn_const.mul (hωy_c.comp (continuous_const.mul continuous_id).continuousOn (hmul_maps.mono subset_rfl subset_closure))).congr
      fun z hz => hφr_dy z hz
  have hFr_lip : ∀ z₁ z₂ : ℂ, |(if ‖z₁‖ ≤ 1 then F_r z₁ else 0) - (if ‖z₂‖ ≤ 1 then F_r z₂ else 0)| ≤ (h / 2) * ‖z₁ - z₂‖ :=
    e0_fr_lip hr_pos hr_lt1 hGe_lip hh
  have hdxFr_bd : ∃ M : ℝ, ∀ z ∈ unitDisk, ‖dx F_r z‖ ≤ M ∧ ‖dy F_r z‖ ≤ M :=
    e0_dxfr_bd (Ge_r (r ^ 2)) hh hr_pos hr_lt1 hB0_cd hmul_maps hB0_grad hf0_bd hA0_bd
  have hgr_dom : ∀ z ∈ unitDisk,
      (∀ p ∈ S_big, ¬ ((p.1 : ℝ) * d ≤ z.re ∧ z.re ≤ ((p.1 : ℝ) + 1) * d ∧
        (p.2 : ℝ) * d ≤ z.im ∧ z.im ≤ ((p.2 : ℝ) + 1) * d)) →
      dx φ_r z ^ 2 + dy φ_r z ^ 2 ≤ g_r z :=
    e0_gr_dom hr_lt1 hr_ge_d hmul_maps hS_bad_cover hS_big_mem hU_eq_cl hφr_dx hφr_dy
  have hFr_c1 : ContDiffOn ℝ 1 F_r unitDisk := (hFr_cd.of_le (by norm_num)).contDiffOn
  have hFr_rad : ∃ G : ℝ → ℝ, ContinuousOn G (Icc 0 1) ∧ ∀ z ∈ closure unitDisk, F_r z = G (‖z‖ ^ 2) :=
    ⟨fun s => Ge_r (r ^ 2 * s) - Ge_r (r ^ 2),
      ((hGe_r_cd.continuous.comp (continuous_const_mul (r ^ 2))).sub continuous_const).continuousOn,
      fun z _ => by
        dsimp only [F_r, B₀]
        have heq : ((r : ℂ) * z).re ^ 2 + ((r : ℂ) * z).im ^ 2 = r ^ 2 * ‖z‖ ^ 2 := by
          rw [← norm_sq_eq_re_im, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, mul_pow]
        rw [heq]⟩
  have hFr_zero : ∀ z : ℂ, ‖z‖ = 1 → F_r z = 0 := fun z hz => by
    dsimp only [F_r, B₀]
    have heq : ((r : ℂ) * z).re ^ 2 + ((r : ℂ) * z).im ^ 2 = r ^ 2 := by
      rw [← norm_sq_eq_re_im, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, hz, mul_one]
    rw [heq, sub_self]
  have hgr_c : ContinuousOn g_r (closure unitDisk) :=
    ContinuousOn.mul continuousOn_const
      (hgFn_c.comp (continuous_const.mul continuous_id).continuousOn
        (fun z hz => subset_closure (hmul_maps hz)))
  have hgr_nn : ∀ z ∈ unitDisk, 0 ≤ g_r z := fun z _ =>
    mul_nonneg (sq_nonneg r) (mul_nonneg (by norm_num) (add_nonneg
      (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
      (add_nonneg (sq_nonneg _) (sq_nonneg _))))
  obtain ⟨t, ht, hbox⟩ := boxUnion_bound (S := S_big) (d := d) (L_F := h / 2)
    (F := F_r) (φ := φ_r) (g := g_r)
    hd_pos hd_le1 (by linarith only [hh] : 0 ≤ h / 2) hS_big_bd
    hFr_c1 hFr_cd.continuous.continuousOn hFr_rad hFr_zero hFr_lip
    hφr_cd2 hφr_c hdxφr_c hdyφr_c hdxFr_bd hgr_c hgr_nn hgr_dom
  set T_z : Set ℂ := {z : ℂ | ∃ p ∈ S_big,
    (p.1 : ℝ) * d - t ≤ z.re ∧ z.re ≤ ((p.1 : ℝ) + 1) * d + t ∧
    (p.2 : ℝ) * d - t ≤ z.im ∧ z.im ≤ ((p.2 : ℝ) + 1) * d + t}
  set T_w : Set ℂ := (fun z : ℂ => (r : ℂ) * z) '' T_z
  have hTw_m : MeasurableSet T_w := by
    have hTz_m : MeasurableSet T_z := by
      have : T_z = ⋃ p ∈ S_big, {z : ℂ | (p.1 : ℝ) * d - t ≤ z.re ∧ z.re ≤ ((p.1 : ℝ) + 1) * d + t ∧
          (p.2 : ℝ) * d - t ≤ z.im ∧ z.im ≤ ((p.2 : ℝ) + 1) * d + t} := by
        ext z; simp only [T_z, mem_ofPred_eq, mem_iUnion, exists_prop]
      rw [this]
      exact MeasurableSet.biUnion S_big.countable_toSet fun _ _ =>
        (isClosed_le continuous_const Complex.continuous_re).measurableSet.inter
        ((isClosed_le Complex.continuous_re continuous_const).measurableSet.inter
        ((isClosed_le continuous_const Complex.continuous_im).measurableSet.inter
          (isClosed_le Complex.continuous_im continuous_const).measurableSet))
    have hpre : T_w = (fun w : ℂ => ((r⁻¹ : ℝ) : ℂ) * w) ⁻¹' T_z := by
      ext w; constructor
      · rintro ⟨z, hz, rfl⟩; simpa [mem_preimage, ← mul_assoc, hr_pos.ne'] using hz
      · intro hw; exact ⟨((r⁻¹ : ℝ) : ℂ) * w, hw, by simp [hr_pos.ne']⟩
    rw [hpre]; exact (continuous_const.mul continuous_id).measurable hTz_m
  have hTw_vol : volume.real T_w ≤ 4 * (S_big.card : ℝ) * d ^ 2 :=
    e0_tw_vol hr_pos hr_lt1 hd_pos ⟨ht.1, ht.2.le⟩ rfl
  have hK_20 : (10 : ℝ) ^ 20 ≤ K :=
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 20 ≤ 35)).trans
      (hK14_ge.trans (by
        calc K ^ ((1 : ℝ) / 4) ≤ K ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hK_100]) (by norm_num)
          _ = K := Real.rpow_one K))
  have hSb_E : (S_big.card : ℝ) ≤ 45 * 10 ^ 15 * E₀ := by linarith only [hS_big_card, hS_bad_E0]
  have hSb_h : (S_big.card : ℝ) ≤ 18 * 10 ^ 16 * (h ^ 2 + 1) := by linarith only [hS_big_card, hS_bad_h]
  have h_out : |∫ w in ball (0 : ℂ) r \ T_w, crossFn w| ≤ E₀ / 2 :=
    e0_out_bound hU hh h8 hr_lt1 hr_pos hr_ge_d ⟨ht.1, ht.2.le⟩ hTw_m rfl rfl hcr_c hf0_cd hB0_cd hρe_cd hψx_cd hψy_cd hE0_def
      hS_bad_cover hS_big_mem hU_eq_cl hA0_bd
  have h_in_1 : |∫ w in ball (0 : ℂ) r ∩ T_w, 2 * f₀ w ^ 2 * (A0x w * ωx w + A0y w * ωy w)| ≤ E₀ / 16 :=
    e0_in1_bound hK_pos hh hh_le_K hK14_ge hE0_pos hr_pos hr_lt1 rfl rfl rfl rfl rfl
      hB0_cd hB0_grad hmul_maps hφr_dx hφr_dy hgFn_c (fun z => by dsimp only [gFn]; positivity) hgFn_int
      hSb_E hSb_h hbox
  have h_in_2 : |∫ w in ball (0 : ℂ) r ∩ T_w, 2 * f₀ w ^ 2 * (A0x w * ax w + A0y w * ay w)| ≤ E₀ / 16 :=
    e0_in2_bound hK_pos hK_20 hhK hr_pos hr_lt1 rfl hd_le1 ⟨ht.1, ht.2.le⟩ hTw_m hTw_vol rfl hS_big_bd hf0_cd hA0x_c hA0y_c
      hax_c hay_c hf0_bd hA0_bd ha_l2 hSb_E
  have h_in_3 : |∫ w in ball (0 : ℂ) r ∩ T_w, 2 * f₀ w ^ 2 * ρe w ^ 2 * (A0x w * ψx w + A0y w * ψy w)| ≤ E₀ / 16 :=
    e0_in3_bound hU hK_pos hK_20 hhK hr_pos hr_lt1 rfl hd_le1 ⟨ht.1, ht.2.le⟩ hTw_m hTw_vol rfl hS_big_bd hnorm_le hU_eq_cl
      hf0_cd hB0_cd hρe_cd hA0x_c hA0y_c hψx_cd hψy_cd hA0_bd hE0_def hSb_E
  exact e0_assemble_false hr_lt1 hTw_m hf0_cd hA0x_c hA0y_c hρe_cd hψx_cd hψy_cd hax_c hay_c
    hE0_pos hLM htail h_out h_in_1 h_in_2 h_in_3


end SingleWellRefute
