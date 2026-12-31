import Mathlib
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.SphereGeom
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.NewtonShell
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.NewtonianBase
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.EqualAreaChart
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.EqualAreaDiv
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ShortKernel
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.TruncatedCount
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ChartPullback
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ExtPotentialNear
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ExtPotentialShell

noncomputable section

open Set Function Metric MeasureTheory Real Filter
open scoped Topology Pointwise ENNReal NNReal BigOperators ContDiff
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.EqualAreaChart
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.TruncatedBivariate
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ChartPullback

namespace Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ExtPotential

/-! ### Section 4: Kernel Splitting and Macroscopic/Universal Derivative Bounds -/

private lemma continuous_sum_finset {ι α : Type*} [TopologicalSpace α] (s : Finset ι)
    {g : ι → α → ℝ} (hg : ∀ i ∈ s, Continuous (g i)) :
    Continuous (fun x => ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_sum_finset {ι α : Type*} [TopologicalSpace α] (s : Finset ι) {t : Set α}
    {g : ι → α → ℝ} (hg : ∀ i ∈ s, ContinuousOn (g i) t) :
    ContinuousOn (fun x => ∑ i ∈ s, g i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

lemma integral_sum_finset {ι α : Type*} [MeasurableSpace α] {μ : Measure α} (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ a, (∑ i ∈ s, f i a) ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs : Integrable (fun x => ∑ i ∈ s, f i x) μ := integrable_finsetSum s fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s)) hs, ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private lemma shellK_ab_le {T : ℝ} (hT : 0 < T) : (2 * T) ^ (-2 : ℝ) ≤ T ^ (-2 : ℝ) := by
  rw [ShortKernel.rpow_neg_two_eq_inv_sq (by positivity), ShortKernel.rpow_neg_two_eq_inv_sq hT]
  exact inv_anti₀ (sq_pos_of_pos hT) (by nlinarith)

private lemma norm_iteratedFDeriv_finset_sum_le {ι E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (s : Finset ι) {f : ι → E' → ℝ} {k : ℕ} (hk : k ≠ 0) {x : E'}
    (hf : ∀ i ∈ s, ContDiffAt ℝ k (f i) x) :
    ContDiffAt ℝ k (fun z => ∑ i ∈ s, f i z) x ∧
    ‖iteratedFDeriv ℝ k (fun z => ∑ i ∈ s, f i z) x‖ ≤ ∑ i ∈ s, ‖iteratedFDeriv ℝ k (f i) x‖ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simpa using contDiffAt_const, ?_⟩
    simp only [Finset.sum_empty]
    rw [iteratedFDeriv_const_of_ne hk, Pi.zero_apply, norm_zero]
  | insert a s ha ih =>
    obtain ⟨hcd_s, hbd_s⟩ := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hcd_a := hf a (Finset.mem_insert_self a s)
    simp_rw [Finset.sum_insert ha]
    refine ⟨hcd_a.add hcd_s, ?_⟩
    change ‖iteratedFDeriv ℝ k (f a + fun z => ∑ i ∈ s, f i z) x‖ ≤ _
    rw [iteratedFDeriv_add_apply hcd_a hcd_s]
    exact (norm_add_le _ _).trans (add_le_add le_rfl hbd_s)

lemma tailK_eq_shellK_add_tailK {s T : ℝ} (hs : 0 < s) (hT : 0 < T) (r : ℝ) :
    ShortKernel.tailK s T r =
      ShortKernel.shellK s ((2 * T) ^ (-2 : ℝ)) (T ^ (-2 : ℝ)) r + ShortKernel.tailK s (2 * T) r := by
  unfold ShortKernel.tailK ShortKernel.shellK
  rw [← mul_add, add_comm]; congr 1
  set a := (2 * T) ^ (-2 : ℝ); set b := T ^ (-2 : ℝ)
  have ha : 0 < a := rpow_pos_of_pos (by positivity) _
  have hb : 0 < b := rpow_pos_of_pos hT _
  have hab : a < b := by
    dsimp [a, b]; rw [ShortKernel.rpow_neg_two_eq_inv_sq (by positivity), ShortKernel.rpow_neg_two_eq_inv_sq hT]
    exact inv_strictAnti₀ (sq_pos_of_pos hT) (by nlinarith)
  have hint := RieszPosDef.integrableOn_exp_mul_rpow_Ioo (half_pos hs) hb (sq_nonneg r) measurableSet_Ioo Subset.rfl
  rw [← setIntegral_union (Set.disjoint_left.mpr fun _ (h1 : _ ∈ Ioo 0 a) (h2 : _ ∈ Ioo a b) => not_lt_of_gt h1.2 h2.1)
    measurableSet_Ioo (hint.mono_set (Ioo_subset_Ioo_right hab.le)) (hint.mono_set (Ioo_subset_Ioo_left ha.le))]
  refine setIntegral_congr_set ?_
  have hdiff : (Ioo (0 : ℝ) a ∪ Ioo a b : Set ℝ) = Ioo 0 b \ {a} := by
    ext t; simp only [mem_union, mem_Ioo, Set.mem_sdiff, mem_singleton_iff]
    exact ⟨fun h => h.elim (fun ⟨h0, h1⟩ => ⟨⟨h0, lt_trans h1 hab⟩, h1.ne⟩) (fun ⟨h1, h2⟩ => ⟨⟨lt_trans ha h1, h2⟩, h1.ne'⟩),
           fun ⟨⟨h0, h2⟩, hne⟩ => (lt_or_gt_of_ne hne).imp (fun h => ⟨h0, h⟩) (fun h => ⟨h, h2⟩)⟩
  rw [hdiff]; exact (sdiff_ae_eq_self.mpr (measure_mono_null inter_subset_right (measure_singleton a))).symm

lemma tailK_eq_sum_shellK_add_tailK {s L : ℝ} (hs : 0 < s) (hL : 0 < L) (J : ℕ) (r : ℝ) :
    ShortKernel.tailK s L r =
      (∑ j ∈ Finset.range J, ShortKernel.shellK s (((2 : ℝ) ^ (j + 1) * L) ^ (-2 : ℝ))
        (((2 : ℝ) ^ j * L) ^ (-2 : ℝ)) r) + ShortKernel.tailK s ((2 : ℝ) ^ J * L) r := by
  induction J with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, add_assoc]; congr 1
    have h1 := tailK_eq_shellK_add_tailK hs (mul_pos (pow_pos two_pos n) hL) r
    rwa [show 2 * ((2 : ℝ) ^ n * L) = (2 : ℝ) ^ (n + 1) * L by rw [pow_succ']; ring] at h1

lemma rpow_eq_shortK_add_shells_add_tailK {s r : ℝ} (hs : 0 < s) (hr : 0 < r) (J : ℕ) :
    r ^ (-s) = ShortKernel.shortK s 1 r +
      (∑ j ∈ Finset.range J, ShortKernel.shellK s (((2 : ℝ) ^ (j + 1)) ^ (-2 : ℝ)) (((2 : ℝ) ^ j) ^ (-2 : ℝ)) r) +
        ShortKernel.tailK s ((2 : ℝ) ^ J) r := by
  rw [← ShortKernel.shortK_add_tailK hs zero_lt_one hr, tailK_eq_sum_shellK_add_tailK hs zero_lt_one J r]
  simp only [mul_one, add_assoc]

lemma shellK_univ_fderiv_bound (d : ℕ) (hd : 2 ≤ d) :
    ∃ C_su > 0, ∀ {N : ℕ}, 2 ≤ N → ∀ {x : Fin N → Sphere d}, IsNewtonMinimizer d N x →
      ∀ (y : Sphere d) {T : ℝ}, 1 ≤ T → T ≤ R_scale d N / 2 →
        ∀ k ≤ 2, ‖iteratedFDeriv ℝ k (potOnSphVec d N x univ
          (ShortKernel.shellKVec (d + 1) ((d : ℝ) - 1) ((2 * T) ^ (-2 : ℝ)) (T ^ (-2 : ℝ)))) y.1‖ ≤
            C_su * (R_scale d N / T) ^ k := by
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
  have hs : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  obtain ⟨C_sa, hCsa_pos, hCsa⟩ := sphere_signed_annulus_bound d hd
  choose Ck hCk_pos hCk using fun j => ShortKernel.shellKVec_iteratedFDeriv_bound (d + 1) ((d : ℝ) - 1) j hs
  let M_k : ℝ := max (Ck 0) (max (Ck 1) (max (Ck 2) (max (Ck 3) (Ck 4))))
  have hMk_pos : 0 < M_k := lt_of_lt_of_le (hCk_pos 0) (le_max_left _ _)
  have hCk_le : ∀ j ≤ 4, Ck j ≤ M_k := fun j hj => by
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> simp [M_k]
  refine ⟨C_sa * M_k, by positivity, fun {N} hN {x} hx y {T} hT1 hTR => ?_⟩
  let R := R_scale d N; have hR : 0 < R := R_scale_pos (by omega); have hT_pos : 0 < T := by linarith
  have ha_pos : 0 < (2 * T) ^ (-2 : ℝ) := rpow_pos_of_pos (by positivity) _
  have hab : (2 * T) ^ (-2 : ℝ) ≤ T ^ (-2 : ℝ) := shellK_ab_le hT_pos
  refine potOnSphVec_kernel_fderiv_bound hd (by omega) x univ
    (ShortKernel.shellKVec_contDiff_infty hs ha_pos hab) hT_pos hMk_pos.le hCsa_pos.le
    (fun z => (exp_pos _).le)
    (fun j hj z => (hCk j T hT_pos z).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hCk_le j hj) (by positivity)) (exp_pos _).le))
    (y := y.1) fun {G M_G} hG_cd hMG hG_bd => ?_
  rw [potOnSphVec_univ_eq_sphSigned]
  have h0 := hCsa hN hx y hT1 hTR le_rfl (by norm_num) hMG ((cd2 hG_cd).comp ((contDiff_const.sub contDiff_id).const_smul R))
    (fun _ hw => absurd hw (not_lt_of_ge (norm_nonneg _))) fun m hm w => by
      refine (norm_iteratedFDeriv_comp_neg_scale_le hG_cd hR y.1 m w).trans ?_
      have hb := hG_bd m hm (R • (y.1 - w)); rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR, norm_sub_rev] at hb
      have he := exp_neg_div_le (sq_nonneg (R * ‖w - y.1‖)) (by positivity : 0 < 8 * T ^ 2) (by nlinarith [sq_nonneg T] : 8 * T ^ 2 ≤ 16 * T ^ 2)
      have hp : R ^ m * T ^ (-(m : ℤ)) = (R / T) ^ m := by rw [zpow_neg, zpow_natCast, div_pow, div_eq_mul_inv]
      calc _ ≤ R ^ m * (M_G * T ^ (-(m : ℤ)) * exp (-(R * ‖w - y.1‖) ^ 2 / (8 * T ^ 2))) := mul_le_mul_of_nonneg_left hb (by positivity)
        _ = M_G * (R ^ m * T ^ (-(m : ℤ))) * exp (-(R * ‖w - y.1‖) ^ 2 / (8 * T ^ 2)) := by ring
        _ ≤ M_G * (R / T) ^ m * exp (-(R * ‖w - y.1‖) ^ 2 / (16 * T ^ 2)) := by rw [hp]; exact mul_le_mul_of_nonneg_left he (by positivity)
  simp only [mul_zero, zero_pow two_ne_zero, zero_div, neg_zero, exp_zero, mul_one] at h0
  exact h0

lemma tailK_macro_univ_fderiv_bound (d : ℕ) (hd : 2 ≤ d) :
    ∃ C_tm > 0, ∀ {N : ℕ}, 2 ≤ N → ∀ {x : Fin N → Sphere d}, IsNewtonMinimizer d N x →
      ∀ (y : Sphere d) {T_top : ℝ}, R_scale d N / 4 ≤ T_top → T_top ≤ R_scale d N →
        ∀ k ≤ 2, ‖iteratedFDeriv ℝ k (potOnSphVec d N x univ
          (ShortKernel.tailKVec (d + 1) ((d : ℝ) - 1) T_top)) y.1‖ ≤
            C_tm * (R_scale d N / T_top) ^ k := by
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
  have hs : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  obtain ⟨C_mac, hCmac_pos, hCmac⟩ := sphere_macro_signed_bound d hd
  choose Ck hCk_pos hCk using fun j => ShortKernel.tailKVec_iteratedFDeriv_bound (d + 1) ((d : ℝ) - 1) j hs
  let M_k : ℝ := max (Ck 0) (max (Ck 1) (max (Ck 2) (max (Ck 3) (Ck 4))))
  have hMk_pos : 0 < M_k := lt_of_lt_of_le (hCk_pos 0) (le_max_left _ _)
  have hCk_le : ∀ j ≤ 4, Ck j ≤ M_k := fun j hj => by
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> simp [M_k]
  refine ⟨(C_mac * 16 * (4 : ℝ) ^ (d - 1)) * M_k, by positivity, fun {N} hN {x} hx y {T_top} hT_ge hT_le => ?_⟩
  let R := R_scale d N; have hR : 0 < R := R_scale_pos (by omega); have hT_pos : 0 < T_top := by linarith
  have hRT_le4 : R / T_top ≤ 4 := (div_le_iff₀ hT_pos).mpr (by linarith)
  refine potOnSphVec_kernel_fderiv_bound hd (by omega) x univ
    (ShortKernel.tailKVec_contDiff_infty hs hT_pos) hT_pos hMk_pos.le (by positivity)
    (fun _ => zero_le_one)
    (fun j hj z => by
      rw [mul_one]
      exact (hCk j T_top hT_pos z).trans (mul_le_mul (hCk_le j hj)
        (rpow_le_rpow_of_nonpos hT_pos (by linarith [norm_nonneg z]) (by have : (0 : ℝ) ≤ j := Nat.cast_nonneg j; linarith))
        (by positivity) hMk_pos.le))
    (y := y.1) fun {G M_G} hG_cd hMG hG_bd => ?_
  rw [potOnSphVec_univ_eq_sphSigned]
  have hm := hCmac hN hx (by positivity : 0 ≤ 16 * M_G) ((cd2 hG_cd).comp ((contDiff_const.sub contDiff_id).const_smul R)) fun m hm w => by
    refine (norm_iteratedFDeriv_comp_neg_scale_le hG_cd hR y.1 m w).trans ?_
    have hb := hG_bd m hm (R • (y.1 - w)); rw [mul_one] at hb
    have hp : R ^ m * T_top ^ (-(m : ℤ)) = (R / T_top) ^ m := by rw [zpow_neg, zpow_natCast, div_pow, div_eq_mul_inv]
    have h16 : (R / T_top) ^ m ≤ 16 := ((pow_le_pow_left₀ (by positivity) hRT_le4 m).trans (pow_le_pow_right₀ (by norm_num) hm)).trans (by norm_num)
    calc _ ≤ R ^ m * (M_G * T_top ^ (-(m : ℤ))) := mul_le_mul_of_nonneg_left hb (by positivity)
      _ = M_G * (R / T_top) ^ m := by rw [← hp]; ring
      _ ≤ 16 * M_G := by nlinarith
  have hR_le : R ^ (d - 1) ≤ (4 : ℝ) ^ (d - 1) * T_top ^ (d - 1) := by rw [← mul_pow]; exact pow_le_pow_left₀ hR.le (by linarith) _
  exact hm.trans ((mul_le_mul_of_nonneg_left hR_le (by positivity)).trans_eq (by ring))

/-! ### Section 6: Tail Potential (`P_tail = P_tail_full - P_tail_in`) -/

private lemma P_tail_in_fderiv_bound (d : ℕ) (hd : 2 ≤ d) :
    ∃ C_in > 0, ∀ {N : ℕ}, 2 ≤ N → ∀ {x : Fin N → Sphere d}, IsNewtonMinimizer d N x →
      ∀ (U : E d ≃ₗᵢ[ℝ] E d) (z0 : Ed d) {W : ℝ},
        1 ≤ W → (d : ℝ) * W ≤ R_scale d N / 128 →
        ‖z0‖ + (8 * (d : ℝ)) * W ≤ R_scale d N / 16 →
        let D := extBox d z0 W
        let L_W : ℝ := (2 : ℝ) ^ (Nat.clog 2 ⌈W⌉₊)
        let P_in : Ed d → ℝ := fun u => potOnSphVec d N x (eaMicroSph d N hd U D)
          (ShortKernel.tailKVec (d + 1) ((d : ℝ) - 1) L_W) (eaUnit d hd U ((R_scale d N)⁻¹ • u))
        ContDiffOn ℝ 2 P_in (ball 0 (R_scale d N / 4)) ∧
        ∀ u ∈ closedBall z0 (2 * (d : ℝ) * W), ∀ k ≤ 2,
          ‖iteratedFDeriv ℝ k P_in u‖ ≤ C_in * W ^ (-(k : ℤ)) * log (2 * W) := by
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
  have hs : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  obtain ⟨C12_f, hC12f_pos, hC12f⟩ := chartPts_coarseCountHyp d hd
  obtain ⟨C13, hC13_pos, hC13⟩ := truncated_count_bound d hd (2 * d) (half_pos (c_sep_pos hd)) (ρ_sph_pos d) hC12f_pos
  obtain ⟨C_ch, hCch_pos, hCch⟩ := norm_iteratedFDeriv_comp_eaUnit_scale d hd
  obtain ⟨C_ψ, hCψ_ge1, hrad⟩ := radCut_bound_exists d
  choose Ck hCk_pos hCk using fun j => ShortKernel.tailKVec_iteratedFDeriv_bound (d + 1) ((d : ℝ) - 1) j hs
  let M_k : ℝ := max (Ck 0) (max (Ck 1) (max (Ck 2) (max (Ck 3) (Ck 4))))
  have hMk_pos : 0 < M_k := lt_of_lt_of_le (hCk_pos 0) (le_max_left _ _)
  have hCk_le : ∀ j ≤ 4, Ck j ≤ M_k := fun j hj => by
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> simp [M_k]
  have hlog2_pos : 0 < log 2 := log_pos (by norm_num)
  let C_log : ℝ := 1 + log (2 * (d : ℝ)) / log 2
  have hClog_pos : 0 < C_log := add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (log_nonneg (by linarith)) hlog2_pos.le)
  let C_op0 : ℝ := C13 * (4 * (4 * C_ψ) * (C_ch * (2 * (d : ℝ)) ^ 2)) * (2 * (d : ℝ)) ^ (d - 1) * C_log
  have hCop0_pos : 0 < C_op0 := by dsimp [C_op0]; positivity
  let C_in : ℝ := C_ch * (C_op0 * M_k)
  have hCin_pos : 0 < C_in := by dsimp [C_in]; positivity
  refine ⟨C_in, hCin_pos, fun {N} hN {x} hx U z0 {W} hW1 hdW hz0 => ?_⟩
  let R := R_scale d N; have hR : 0 < R := R_scale_pos (by omega)
  let D := extBox d z0 W; have hD_meas : MeasurableSet D := extBox_measurableSet d z0 W
  have hD_sub_cb : D ⊆ closedBall z0 ((d : ℝ) * W) := extBox_subset_closedBall d (by omega) z0 (by linarith)
  have hcb_ball4 : ∀ u : Ed d, ‖u - z0‖ ≤ 4 * (d : ℝ) * W → u ∈ ball (0 : Ed d) (R / 4) := fun u hu => by
    rw [mem_ball, dist_zero_right]; have htri := norm_add_le (u - z0) z0; rw [sub_add_cancel] at htri
    dsimp only [R]; linarith [hz0, hu, htri, hR, show (0 : ℝ) ≤ (d : ℝ) * W by positivity]
  have hD_sub4 : D ⊆ ball 0 (R / 4) := fun u hu => hcb_ball4 u (by have := hD_sub_cb hu; rw [mem_closedBall, dist_eq_norm] at this; nlinarith [hd2, hW1])
  let L_W : ℝ := (2 : ℝ) ^ (Nat.clog 2 ⌈W⌉₊)
  have hLW_bds := dyadic_clog_bounds zero_lt_one (by linarith : 0 < W) (by linarith : 1 ≤ 2 * W)
  simp only [div_one, mul_one] at hLW_bds
  have hLW_pos : 0 < L_W := by dsimp [L_W]; linarith
  have hLW_leR : L_W ≤ R := by dsimp [L_W, R]; nlinarith [hd2, hW1, hdW, hLW_bds.2]
  let K_L := ShortKernel.tailKVec (d + 1) ((d : ℝ) - 1) L_W
  have hKL_cd : ContDiff ℝ (⊤ : ℕ∞) K_L := ShortKernel.tailKVec_contDiff_infty hs hLW_pos
  obtain ⟨hH_cd, _, _⟩ := potOnSphVec_derivs (by omega : 1 ≤ N) x (eaMicroSph d N hd U D) hKL_cd
  have hea_cd : ContDiffOn ℝ 2 (fun u : Ed d => eaUnit d hd U (R⁻¹ • u)) (ball 0 (R / 4)) := by
    have heq : (fun u : Ed d => eaUnit d hd U (R⁻¹ • u)) = fun u => R⁻¹ • eaMicro d hd U R u := funext fun u => by simp [eaMicro, inv_smul_smul₀ hR.ne']
    rw [heq]; exact ((eaMicro_contDiffOn d hd U hR).of_le (WithTop.coe_le_coe.mpr le_top)).const_smul R⁻¹ |>.mono (ball_subset_ball (by linarith))
  refine ⟨hH_cd.comp_contDiffOn hea_cd, fun u0 hu0 k hk => ?_⟩
  have hu0z : ‖u0 - z0‖ ≤ 2 * (d : ℝ) * W := by simpa [mem_closedBall, dist_eq_norm] using hu0
  have hu0_le2 : ‖u0‖ ≤ R / 2 := by have htri := norm_add_le (u0 - z0) z0; rw [sub_add_cancel] at htri; dsimp only [R]; nlinarith [hd2, hW1, hz0, hu0z, htri, hR]
  have hlogW_ge : log 2 ≤ log (2 * W) := log_le_log (by norm_num) (by linarith)
  have hlogW_nn : 0 ≤ log (2 * W) := by linarith
  let t : ℝ := 2 * (d : ℝ) * W; have ht_pos : 0 < t := by positivity
  obtain ⟨hχ_s, _, hχ_1, hχ_0, hχ_bd⟩ := hrad z0 (show 0 < (d : ℝ) * W by positivity)
  let χD : Ed d → ℝ := radCut z0 ((d : ℝ) * W)
  have hχ_bd_t : ∀ j ≤ 2, ∀ v, ‖iteratedFDeriv ℝ j χD v‖ ≤ (4 * C_ψ) * t ^ (-(j : ℤ)) := fun j hj v => by
    have h1 := radCut_rescale_le (by positivity : 0 < (d : ℝ) * W) ht_pos (by linarith) (c := 1 / 2) (by norm_num) (by dsimp [t]; linarith) hχ_bd hj v
    rw [show max (1 : ℝ) (((1 / 2 : ℝ)⁻¹) ^ 2) = 4 by norm_num] at h1; exact h1.trans_eq (by ring)
  obtain ⟨u_p, c_p, cl_p, hu_p, hD_poly⟩ := extBox_eq_polyRegion d z0 W
  have hsep := chartPts_separation hd hN U hx; have hch := hC12f hN U hx
  have hlog_t : log (2 * t) ≤ C_log * log (2 * W) := by
    have hsp : log (2 * t) = log (2 * (d : ℝ)) + log (2 * W) := by
      rw [← log_mul (by positivity) (by positivity)]; congr 1; dsimp [t]; ring
    rw [hsp]; dsimp [C_log]
    have h1 : log (2 * (d : ℝ)) ≤ (log (2 * (d : ℝ)) / log 2) * log (2 * W) := by
      rw [div_mul_eq_mul_div, mul_div_assoc]; exact le_mul_of_one_le_right (log_nonneg (by linarith)) ((one_le_div hlog2_pos).mpr hlogW_ge)
    linarith
  have hpot_in : ∀ {G : E d → ℝ} {M_G : ℝ}, ContDiff ℝ (⊤ : ℕ∞) G → 0 ≤ M_G →
      (∀ m ≤ 2, ∀ z : E d, ‖iteratedFDeriv ℝ m G z‖ ≤ M_G * L_W ^ (-(m : ℤ)) * 1) →
      |potOnSphVec d N x (eaMicroSph d N hd U D) G (eaUnit d hd U (R⁻¹ • u0))| ≤ (C_op0 * log (2 * W)) * M_G * L_W ^ (d - 1) := by
    intro G M_G hG_cd hMG hG_bd
    rw [potOnSphVec_eaMicroSph_eq_eucSigned hd (by omega) U x hD_meas hD_sub4 hG_cd.continuous]
    let gG : Ed d → ℝ := fun v => G (R • (eaUnit d hd U (R⁻¹ • u0) - eaUnit d hd U (R⁻¹ • v)))
    rw [eucSigned_congr hD_meas (g := fun v => χD v * gG v) fun v hv => by
      rw [show χD v = 1 from hχ_1 v (by simpa [mem_closedBall, dist_eq_norm] using hD_sub_cb hv), one_mul]]
    have hgG_cd : ContDiffOn ℝ 2 gG (ball 0 (R / 4)) := ((cd2 hG_cd).comp ((contDiff_const.sub contDiff_id).const_smul R)).comp_contDiffOn hea_cd
    have hprod_cd : ContDiff ℝ 2 (fun v => χD v * gG v) := contDiff_iff_contDiffAt.mpr fun v => by
      by_cases hv : ‖v - z0‖ < 3 * t / 2
      · exact (cd2 hχ_s).contDiffAt.mul (hgG_cd.contDiffAt (isOpen_ball.mem_nhds (hcb_ball4 v (by dsimp [t] at hv; linarith))))
      · push Not at hv
        exact contDiffAt_const.congr_of_eventuallyEq (by
          filter_upwards [(isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).mem_nhds (show t < ‖v - z0‖ by linarith)] with w hw
          change t < ‖w - z0‖ at hw
          rw [show χD w = 0 from hχ_0 w (by dsimp [t] at hw; linarith), zero_mul])
    have hprod_bd : ∀ m ≤ 2, ∀ v : Ed d, ‖iteratedFDeriv ℝ m (fun w => χD w * gG w) v‖ ≤
        (4 * (4 * C_ψ) * (C_ch * (2 * (d : ℝ)) ^ 2 * M_G)) * t ^ (-(m : ℤ)) := fun m hm v => by
      by_cases hv : t < ‖v - z0‖
      · have hev : (fun w => χD w * gG w) =ᶠ[𝓝 v] 0 := by
          filter_upwards [(isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).mem_nhds hv] with w hw
          change t < ‖w - z0‖ at hw
          show χD w * gG w = 0
          dsimp only [χD]; rw [hχ_0 w (by dsimp [t] at hw; linarith), zero_mul]
        rw [iteratedFDeriv_eq_zero_of_eventuallyEq_zero hev m, norm_zero]; positivity
      · push Not at hv
        have hv4 : v ∈ ball (0 : Ed d) (R / 4) := hcb_ball4 v (by dsimp [t] at hv; linarith)
        have hv_le2 : ‖v‖ ≤ R / 2 := by rw [mem_ball, dist_zero_right] at hv4; linarith
        have hg_v : ∀ j ≤ 2, ‖iteratedFDeriv ℝ j gG v‖ ≤ (C_ch * (2 * (d : ℝ)) ^ 2 * M_G) * t ^ (-(j : ℤ)) := fun j hj => by
          have hch_v := hCch U (R := R) (S := L_W) (M := M_G) (H := fun w => G (R • (eaUnit d hd U (R⁻¹ • u0) - w))) hLW_pos hLW_leR hMG hv_le2
            ((cd2 hG_cd).comp ((contDiff_const.sub contDiff_id).const_smul R)).contDiffAt
            (fun i hi => (norm_iteratedFDeriv_comp_neg_scale_le hG_cd hR (eaUnit d hd U (R⁻¹ • u0)) i (eaUnit d hd U (R⁻¹ • v))).trans (by
              have hb := hG_bd i hi (R • (eaUnit d hd U (R⁻¹ • u0) - eaUnit d hd U (R⁻¹ • v))); rw [mul_one] at hb
              calc R ^ i * ‖iteratedFDeriv ℝ i G (R • (eaUnit d hd U (R⁻¹ • u0) - eaUnit d hd U (R⁻¹ • v)))‖
                  ≤ R ^ i * (M_G * L_W ^ (-(i : ℤ))) := mul_le_mul_of_nonneg_left hb (by positivity)
                _ = M_G * (R / L_W) ^ i := by rw [zpow_neg, zpow_natCast, div_pow, div_eq_mul_inv]; ring)) j hj
          have hL_t : L_W ^ (-(j : ℤ)) ≤ (2 * (d : ℝ)) ^ 2 * t ^ (-(j : ℤ)) := by
            have hle : t / (2 * (d : ℝ)) ≤ L_W := by dsimp [t, L_W]; rw [show 2 * (d : ℝ) * W / (2 * (d : ℝ)) = W by field_simp [show (d : ℝ) ≠ 0 by positivity]]; exact hLW_bds.1
            rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast]
            have hinv := inv_anti₀ (pow_pos (div_pos ht_pos (by positivity)) j) (pow_le_pow_left₀ (by positivity) hle j)
            rw [div_pow, inv_div, div_eq_mul_inv] at hinv
            exact hinv.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) hj) (by positivity))
          exact hch_v.trans (by calc C_ch * M_G * L_W ^ (-(j : ℤ)) ≤ C_ch * M_G * ((2 * (d : ℝ)) ^ 2 * t ^ (-(j : ℤ))) := mul_le_mul_of_nonneg_left hL_t (by positivity)
            _ = _ := by ring)
        exact norm_iteratedFDeriv_mul_pt_le (cd2 hχ_s).contDiffAt (hgG_cd.contDiffAt (isOpen_ball.mem_nhds hv4))
          (by positivity) (by positivity) ht_pos (fun j hj => hχ_bd_t j hj v) hg_v hm
    have h13 := hC13 _ _ hsep (R / 16) (R / 64) (by dsimp only [R]; nlinarith [hd2, hW1, hdW]) hch u_p hu_p c_p cl_p z0 t
      (4 * (4 * C_ψ) * (C_ch * (2 * (d : ℝ)) ^ 2 * M_G)) (by dsimp [t]; nlinarith [hd2, hW1]) (by dsimp [t, R]; linarith)
      (by dsimp [t, R]; linarith) (by positivity) (fun v => χD v * gG v) hprod_cd
      (fun v hv => by rw [show χD v = 0 from hχ_0 v (by dsimp [t] at hv; linarith), zero_mul]) hprod_bd
    rw [← hD_poly] at h13
    have ht_pow : t ^ (d - 1) ≤ (2 * (d : ℝ)) ^ (d - 1) * L_W ^ (d - 1) := by
      dsimp [t]; rw [mul_pow]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hLW_bds.1 _) (by positivity)
    calc |eucSigned d (chartCard d hd U N x) (chartPts d hd U N x) (ρ_sph d) D (fun v => χD v * gG v)|
        ≤ C13 * (4 * (4 * C_ψ) * (C_ch * (2 * (d : ℝ)) ^ 2 * M_G)) * t ^ (d - 1) * log (2 * t) := h13
      _ ≤ C13 * (4 * (4 * C_ψ) * (C_ch * (2 * (d : ℝ)) ^ 2 * M_G)) * ((2 * (d : ℝ)) ^ (d - 1) * L_W ^ (d - 1)) * (C_log * log (2 * W)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left ht_pow (by positivity)) hlog_t (log_nonneg (by dsimp [t]; nlinarith [hd2, hW1])) (by positivity)
      _ = (C_op0 * log (2 * W)) * M_G * L_W ^ (d - 1) := by dsimp [C_op0]; ring
  have hH_bd := potOnSphVec_kernel_fderiv_bound hd (by omega) x (eaMicroSph d N hd U D) hKL_cd hLW_pos hMk_pos.le (mul_nonneg hCop0_pos.le hlogW_nn)
    (fun _ => zero_le_one)
    (fun j hj z => by
      rw [mul_one]
      exact (hCk j L_W hLW_pos z).trans (mul_le_mul (hCk_le j hj)
        (rpow_le_rpow_of_nonpos hLW_pos (by linarith [norm_nonneg z]) (by have : (0 : ℝ) ≤ j := Nat.cast_nonneg j; linarith))
        (by positivity) hMk_pos.le)) hpot_in
  have hch_u0 := hCch U (R := R) (S := L_W) (M := C_op0 * log (2 * W) * M_k) (H := potOnSphVec d N x (eaMicroSph d N hd U D) K_L)
    hLW_pos hLW_leR (mul_nonneg (mul_nonneg hCop0_pos.le hlogW_nn) hMk_pos.le) hu0_le2 hH_cd.contDiffAt hH_bd k hk
  have hLW_W : L_W ^ (-(k : ℤ)) ≤ W ^ (-(k : ℤ)) := by
    rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast]
    exact inv_anti₀ (pow_pos (by linarith) k) (pow_le_pow_left₀ (by linarith) hLW_bds.1 k)
  exact hch_u0.trans ((mul_le_mul_of_nonneg_left hLW_W (mul_nonneg hCch_pos.le (mul_nonneg (mul_nonneg hCop0_pos.le hlogW_nn) hMk_pos.le))).trans_eq (by dsimp [C_in]; ring))

private lemma P_tail_full_sph_derivs_12 (d : ℕ) (hd : 2 ≤ d) :
    ∃ C_H > 0, ∀ {N : ℕ}, 2 ≤ N → ∀ {x : Fin N → Sphere d}, IsNewtonMinimizer d N x →
      ∀ (y : Sphere d) {L_W : ℝ}, 1 ≤ L_W → L_W ≤ R_scale d N / 4 →
        ∀ k, 1 ≤ k → k ≤ 2 →
          ‖iteratedFDeriv ℝ k (potOnSphVec d N x univ (ShortKernel.tailKVec (d + 1) ((d : ℝ) - 1) L_W)) y.1‖ ≤
            C_H * (R_scale d N / L_W) ^ k := by
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
  have hs : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  obtain ⟨C_su, hCsu_pos, hCsu⟩ := shellK_univ_fderiv_bound d hd
  obtain ⟨C_tm, hCtm_pos, hCtm⟩ := tailK_macro_univ_fderiv_bound d hd
  let C_H : ℝ := 2 * C_su + C_tm
  refine ⟨C_H, by positivity, fun {N} hN {x} hx y {L_W} hLW1 hLW_leR4 k hk1 hk2 => ?_⟩
  let R := R_scale d N; have hR : 0 < R := R_scale_pos (by omega); have hLW_pos : 0 < L_W := by linarith
  let J_t : ℕ := Nat.clog 2 ⌈(R / 4) / L_W⌉₊
  let T_top : ℝ := (2 : ℝ) ^ J_t * L_W
  obtain ⟨hTtop_ge, hTtop_le⟩ := dyadic_clog_bounds hLW_pos (by positivity : 0 < R / 4) (by linarith)
  change R / 4 ≤ T_top at hTtop_ge; change T_top ≤ 2 * (R / 4) at hTtop_le
  have hTtop_leR : T_top ≤ R_scale d N := by dsimp only [R] at hTtop_le hR; linarith
  have hTj_bds : ∀ j ∈ Finset.range J_t, 1 ≤ (2 : ℝ) ^ j * L_W ∧ (2 : ℝ) ^ j * L_W ≤ R / 2 := fun j hj => by
    have hj_lt : j < J_t := Finset.mem_range.mp hj
    have h1 : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ J_t := pow_le_pow_right₀ (by norm_num) hj_lt.le
    exact ⟨one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hLW1,
      (mul_le_mul_of_nonneg_right h1 hLW_pos.le).trans (by linarith)⟩
  let Hj : ℕ → E d → ℝ := fun j => potOnSphVec d N x univ
    (ShortKernel.shellKVec (d + 1) ((d : ℝ) - 1) (((2 : ℝ) ^ (j + 1) * L_W) ^ (-2 : ℝ)) (((2 : ℝ) ^ j * L_W) ^ (-2 : ℝ)))
  let Htop : E d → ℝ := potOnSphVec d N x univ (ShortKernel.tailKVec (d + 1) ((d : ℝ) - 1) T_top)
  have hHj_cd : ∀ j ∈ Finset.range J_t, ContDiffAt ℝ k (Hj j) y.1 := fun j _ => by
    have hab : ((2 : ℝ) ^ (j + 1) * L_W) ^ (-2 : ℝ) ≤ ((2 : ℝ) ^ j * L_W) ^ (-2 : ℝ) := by
      rw [pow_succ', mul_assoc]; exact shellK_ab_le (by positivity)
    exact ((potOnSphVec_derivs (by omega : 1 ≤ N) x univ (ShortKernel.shellKVec_contDiff_infty hs (rpow_pos_of_pos (by positivity) _) hab)).1.contDiffAt).of_le (by exact_mod_cast hk2)
  have hHtop_cd : ContDiffAt ℝ k Htop y.1 :=
    ((potOnSphVec_derivs (by omega : 1 ≤ N) x univ (ShortKernel.tailKVec_contDiff_infty hs (by linarith))).1.contDiffAt).of_le (by exact_mod_cast hk2)
  have hH_eq : potOnSphVec d N x univ (ShortKernel.tailKVec (d + 1) ((d : ℝ) - 1) L_W) =
      fun z => (∑ j ∈ Finset.range J_t, Hj j z) + Htop z := funext fun z => by
    simp only [potOnSphVec_univ_eq_sphSigned, Hj, Htop]
    let fsum : E d → ℝ := fun w => ∑ j ∈ Finset.range J_t, ShortKernel.shellKVec (d + 1) ((d : ℝ) - 1)
      (((2 : ℝ) ^ (j + 1) * L_W) ^ (-2 : ℝ)) (((2 : ℝ) ^ j * L_W) ^ (-2 : ℝ)) (R_scale d N • (z - w))
    let ftop : E d → ℝ := fun w => ShortKernel.tailKVec (d + 1) ((d : ℝ) - 1) T_top (R_scale d N • (z - w))
    have hcongr : ∀ ζ : Sphere d, ShortKernel.tailKVec (d + 1) ((d : ℝ) - 1) L_W (R_scale d N • (z - ζ.1)) =
        fsum ζ.1 + ftop ζ.1 := fun ζ => by
      simpa [fsum, ftop, T_top, ShortKernel.tailKVec, ShortKernel.shellKVec] using tailK_eq_sum_shellK_add_tailK hs hLW_pos J_t ‖R_scale d N • (z - ζ.1)‖
    rw [sphSigned_congr_sphere (g₂ := fun w => fsum w + ftop w) hcongr]
    have hc_s : ∀ j ∈ Finset.range J_t, Continuous (fun w : E d => ShortKernel.shellKVec (d + 1) ((d : ℝ) - 1)
        (((2 : ℝ) ^ (j + 1) * L_W) ^ (-2 : ℝ)) (((2 : ℝ) ^ j * L_W) ^ (-2 : ℝ)) (R_scale d N • (z - w))) := fun j _ => by
      have hab : ((2 : ℝ) ^ (j + 1) * L_W) ^ (-2 : ℝ) ≤ ((2 : ℝ) ^ j * L_W) ^ (-2 : ℝ) := by
        rw [pow_succ', mul_assoc]; exact shellK_ab_le (by positivity)
      exact (ShortKernel.shellKVec_contDiff_infty hs (rpow_pos_of_pos (by positivity) _) hab).continuous.comp ((continuous_const.sub continuous_id).const_smul (R_scale d N))
    have hc_t : Continuous ftop := (ShortKernel.tailKVec_contDiff_infty hs (by linarith)).continuous.comp ((continuous_const.sub continuous_id).const_smul (R_scale d N))
    rw [sphSigned_add (continuous_sum_finset _ hc_s) hc_t, sphSigned_finset_sum (Finset.range J_t) hc_s]
  obtain ⟨hsum_cd, hsum_tri⟩ := norm_iteratedFDeriv_finset_sum_le (Finset.range J_t) (by omega : k ≠ 0) hHj_cd
  have hgeom_half : ∑ j ∈ Finset.range J_t, (1 / 2 : ℝ) ^ j ≤ 2 := by
    rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
    have hnn : 0 ≤ (1 / 2 : ℝ) ^ J_t := by positivity
    norm_num; linarith
  have h2j_pos : ∀ j : ℕ, (0 : ℝ) < (2 : ℝ) ^ j := fun j => pow_pos (by norm_num) j
  have hterm : ∀ j ∈ Finset.range J_t, ‖iteratedFDeriv ℝ k (Hj j) y.1‖ ≤ (C_su * (R / L_W) ^ k) * (1 / 2 : ℝ) ^ j := fun j hj => by
    have h1 := hCsu hN hx y (hTj_bds j hj).1 (hTj_bds j hj).2 k hk2
    rw [show 2 * ((2 : ℝ) ^ j * L_W) = (2 : ℝ) ^ (j + 1) * L_W by rw [pow_succ']; ring] at h1
    have hpow_le : ((1 / 2 : ℝ) ^ j) ^ k ≤ (1 / 2 : ℝ) ^ j := by
      have h12 : (1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      exact (pow_le_pow_of_le_one (by positivity) h12 hk1).trans_eq (pow_one _)
    have heq : C_su * (R / ((2 : ℝ) ^ j * L_W)) ^ k = (C_su * (R / L_W) ^ k) * ((1 / 2 : ℝ) ^ j) ^ k := by
      rw [show R / ((2 : ℝ) ^ j * L_W) = (R / L_W) * (1 / 2 : ℝ) ^ j by rw [one_div, inv_pow]; field_simp [(h2j_pos j).ne', hLW_pos.ne'], mul_pow]; ring
    exact h1.trans (heq.le.trans (mul_le_mul_of_nonneg_left hpow_le (by positivity)))
  have hsum : ‖iteratedFDeriv ℝ k (fun z => ∑ j ∈ Finset.range J_t, Hj j z) y.1‖ ≤ 2 * C_su * (R / L_W) ^ k :=
    hsum_tri.trans ((Finset.sum_le_sum hterm).trans ((Finset.mul_sum _ _ _).symm.le.trans
      ((mul_le_mul_of_nonneg_left hgeom_half (by positivity)).trans_eq (by ring))))
  have htop : ‖iteratedFDeriv ℝ k Htop y.1‖ ≤ C_tm * (R / L_W) ^ k := by
    have h1 := hCtm hN hx y hTtop_ge hTtop_leR k hk2
    exact h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left hR.le hLW_pos (by linarith)) k) hCtm_pos.le)
  rw [hH_eq]; change ‖iteratedFDeriv ℝ k ((fun z => ∑ j ∈ Finset.range J_t, Hj j z) + Htop) y.1‖ ≤ _
  rw [iteratedFDeriv_add_apply hsum_cd hHtop_cd]
  exact (norm_add_le _ _).trans (by dsimp only [C_H, R]; linarith [hsum, htop])

private lemma P_tail_full_derivs_12 (d : ℕ) (hd : 2 ≤ d) :
    ∃ C_f1 > 0, ∀ {N : ℕ}, 2 ≤ N → ∀ {x : Fin N → Sphere d}, IsNewtonMinimizer d N x →
      ∀ (U : E d ≃ₗᵢ[ℝ] E d) (z0 : Ed d) {W : ℝ},
        1 ≤ W → (d : ℝ) * W ≤ R_scale d N / 128 →
        ‖z0‖ + (8 * (d : ℝ)) * W ≤ R_scale d N / 16 →
        let L_W : ℝ := (2 : ℝ) ^ (Nat.clog 2 ⌈W⌉₊)
        let P_full : Ed d → ℝ := fun u => potOnSphVec d N x univ
          (ShortKernel.tailKVec (d + 1) ((d : ℝ) - 1) L_W) (eaUnit d hd U ((R_scale d N)⁻¹ • u))
        ContDiffOn ℝ 2 P_full (ball 0 (R_scale d N / 4)) ∧
        ∀ u ∈ closedBall z0 (3 * (d : ℝ) * W),
          ‖fderiv ℝ P_full u‖ ≤ C_f1 * W ^ (-(1 : ℤ)) ∧
          ‖iteratedFDeriv ℝ 2 P_full u‖ ≤ C_f1 * W ^ (-(2 : ℤ)) := by
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
  have hs : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  obtain ⟨C_H, hCH_pos, hCH⟩ := P_tail_full_sph_derivs_12 d hd
  obtain ⟨C1, hC1_pos, hbd1⟩ := eaMicro_iteratedFDeriv_bound d hd 1
  obtain ⟨C2, hC2_pos, hbd2⟩ := eaMicro_iteratedFDeriv_bound d hd 2
  let C_f1 : ℝ := max (C1 * C_H) ((C1 ^ 2 + C2) * C_H)
  refine ⟨C_f1, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun {N} hN {x} hx U z0 {W} hW1 hdW hz0 => ?_⟩
  let R := R_scale d N; have hR : 0 < R := R_scale_pos (by omega)
  let L_W : ℝ := (2 : ℝ) ^ (Nat.clog 2 ⌈W⌉₊)
  have hLW_bds := dyadic_clog_bounds zero_lt_one (by linarith : 0 < W) (by linarith : 1 ≤ 2 * W)
  simp only [div_one, mul_one] at hLW_bds
  have hLW_pos : 0 < L_W := by dsimp [L_W]; linarith
  have hLW_leR4 : L_W ≤ R / 4 := by dsimp [L_W, R]; nlinarith [hd2, hW1, hdW, hLW_bds.2]
  let K_L := ShortKernel.tailKVec (d + 1) ((d : ℝ) - 1) L_W
  have hKL_cd : ContDiff ℝ (⊤ : ℕ∞) K_L := ShortKernel.tailKVec_contDiff_infty hs hLW_pos
  obtain ⟨hH_cd, _, _⟩ := potOnSphVec_derivs (by omega : 1 ≤ N) x univ hKL_cd
  let g : Ed d → E d := fun u => eaUnit d hd U (R⁻¹ • u)
  have hg_eq : g = fun u : Ed d => R⁻¹ • eaMicro d hd U R u := funext fun u => by simp [g, eaMicro, inv_smul_smul₀ hR.ne']
  have hea_cd : ContDiffOn ℝ 2 g (ball 0 (R / 4)) := by
    rw [hg_eq]; exact ((eaMicro_contDiffOn d hd U hR).of_le (WithTop.coe_le_coe.mpr le_top)).const_smul R⁻¹ |>.mono (ball_subset_ball (by linarith))
  refine ⟨hH_cd.comp_contDiffOn hea_cd, fun u hu => ?_⟩
  have hu_le2 : ‖u‖ ≤ R / 2 := by
    rw [mem_closedBall, dist_eq_norm] at hu; have htri := norm_add_le (u - z0) z0; rw [sub_add_cancel] at htri; dsimp only [R]; nlinarith [hd2, hW1, hz0, hu, htri, hR]
  have hu'_le : ‖R⁻¹ • u‖ ≤ 1 / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
    exact (mul_le_mul_of_nonneg_left hu_le2 (inv_nonneg.mpr hR.le)).trans_eq (by field_simp [hR.ne'])
  let y : Sphere d := eaUnitSphere d hd U (R⁻¹ • u)
  have hy : y.1 = g u := eaUnitSphere_val_of_le d hd U hu'_le
  have hH_d1 : ‖fderiv ℝ (potOnSphVec d N x univ K_L) (g u)‖ ≤ C_H * (R / L_W) := by
    have h1 := hCH hN hx y (by dsimp [L_W]; linarith [hLW_bds.1]) hLW_leR4 1 le_rfl (by omega)
    rw [norm_iteratedFDeriv_one, pow_one, hy] at h1; exact h1
  have hH_d2 : ‖fderiv ℝ (fderiv ℝ (potOnSphVec d N x univ K_L)) (g u)‖ ≤ C_H * (R / L_W) ^ 2 := by
    have h2 := hCH hN hx y (by dsimp [L_W]; linarith [hLW_bds.1]) hLW_leR4 2 (by omega) le_rfl
    rw [← norm_fderiv_fderiv_eq, hy] at h2; exact h2
  have hmicro_cd : ContDiffAt ℝ 2 (eaMicro d hd U R) u :=
    ((eaMicro_contDiffOn d hd U hR).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt (isOpen_ball.mem_nhds (by rw [mem_ball, dist_zero_right]; linarith))
  have hg_cd : ContDiffAt ℝ 2 g u := by rw [hg_eq]; exact hmicro_cd.const_smul R⁻¹
  have hu_cb : u ∈ closedBall (0 : Ed d) (R / 2) := by rw [mem_closedBall, dist_zero_right]; exact hu_le2
  have hg_d1 : ‖fderiv ℝ g u‖ ≤ C1 * R⁻¹ := by
    rw [← norm_iteratedFDeriv_one, hg_eq, iteratedFDeriv_const_smul_apply' (a := R⁻¹) (hmicro_cd.of_le (by norm_num)), norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
    have hb := hbd1 U hR u hu_cb; simp only [Nat.cast_one, sub_self, zpow_zero, mul_one] at hb
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right hb (inv_nonneg.mpr hR.le)
  have hg_d2 : ‖fderiv ℝ (fderiv ℝ g) u‖ ≤ C2 * R⁻¹ ^ 2 := by
    rw [norm_fderiv_fderiv_eq, hg_eq, iteratedFDeriv_const_smul_apply' (a := R⁻¹) hmicro_cd, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
    have hb := hbd2 U hR u hu_cb; rw [show (1 - ((2 : ℕ) : ℤ)) = -(1 : ℤ) by norm_num, zpow_neg, zpow_one] at hb
    exact (mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hR.le)).trans_eq (by ring)
  have hLW_inv : L_W⁻¹ ≤ W⁻¹ := inv_anti₀ (by linarith) hLW_bds.1
  constructor
  · change ‖fderiv ℝ ((potOnSphVec d N x univ K_L) ∘ g) u‖ ≤ _
    rw [((hH_cd.contDiffAt.differentiableAt (by norm_num)).hasFDerivAt.comp u (hg_cd.differentiableAt (by norm_num)).hasFDerivAt).fderiv, zpow_neg, zpow_one]
    calc _ ≤ (C_H * (R / L_W)) * (C1 * R⁻¹) := (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hH_d1 hg_d1 (norm_nonneg _) (by positivity))
      _ = (C1 * C_H) * L_W⁻¹ := by field_simp [hR.ne', hLW_pos.ne']
      _ ≤ C_f1 * W⁻¹ := mul_le_mul (le_max_left _ _) hLW_inv (inv_nonneg.mpr hLW_pos.le) (by positivity)
  · have h2 := norm_iteratedFDeriv_comp_two_le (H := potOnSphVec d N x univ K_L) (g := g) hH_cd.contDiffAt hg_cd hH_d1 hH_d2 hg_d1 hg_d2
      (by positivity) (by positivity) (by positivity) (by positivity)
    have hLR_inv : (L_W * R)⁻¹ ≤ W ^ (-(2 : ℤ)) := by rw [zpow_neg, zpow_two]; exact inv_anti₀ (by positivity) (by nlinarith [hLW_bds.1, hLW_leR4])
    have hL2_inv : L_W ^ (-(2 : ℤ)) ≤ W ^ (-(2 : ℤ)) := by rw [zpow_neg, zpow_two, zpow_neg, zpow_two]; exact inv_anti₀ (by positivity) (by nlinarith [hLW_bds.1])
    have ht1 : C_H * (R / L_W) * (C2 * R⁻¹ ^ 2) ≤ C2 * C_H * W ^ (-(2 : ℤ)) := by
      rw [show C_H * (R / L_W) * (C2 * R⁻¹ ^ 2) = C2 * C_H * (L_W * R)⁻¹ by field_simp [hR.ne', hLW_pos.ne']]
      exact mul_le_mul_of_nonneg_left hLR_inv (by positivity)
    have ht2 : C_H * (R / L_W) ^ 2 * (C1 * R⁻¹) ^ 2 ≤ C1 ^ 2 * C_H * W ^ (-(2 : ℤ)) := by
      rw [show C_H * (R / L_W) ^ 2 * (C1 * R⁻¹) ^ 2 = C1 ^ 2 * C_H * L_W ^ (-(2 : ℤ)) by rw [zpow_neg, zpow_two]; field_simp [hR.ne', hLW_pos.ne']]
      exact mul_le_mul_of_nonneg_left hL2_inv (by positivity)
    change ‖iteratedFDeriv ℝ 2 ((potOnSphVec d N x univ K_L) ∘ g) u‖ ≤ _
    calc _ ≤ ((C1 ^ 2 + C2) * C_H) * W ^ (-(2 : ℤ)) := by linarith [h2, ht1, ht2]
      _ ≤ C_f1 * W ^ (-(2 : ℤ)) := mul_le_mul_of_nonneg_right (le_max_right _ _) (zpow_nonneg (by linarith) _)

private lemma sphere_zonal_integral_const {d : ℕ} (hd : 2 ≤ d) (g : ℝ → ℝ)
    (hg_nn : ∀ t, 0 ≤ g t) (hg_m : Measurable g) (y₁ y₂ : Sphere d) :
    ∫ ζ : Sphere d, g ‖y₁.1 - ζ.1‖ ∂(σ d) = ∫ ζ : Sphere d, g ‖y₂.1 - ζ.1‖ ∂(σ d) := by
  have hm : Measurable (fun t : ℝ => ENNReal.ofReal (g t)) := ENNReal.measurable_ofReal.comp hg_m
  have heq : ∀ y : Sphere d, ∫ ζ : Sphere d, g ‖y.1 - ζ.1‖ ∂(σ d) =
      (∫⁻ ζ : Sphere d, ENNReal.ofReal (g ‖ζ.1 - y.1‖) ∂(σ d)).toReal := fun y => by
    have hnorm_m : Measurable (fun ζ : Sphere d => ‖y.1 - ζ.1‖) :=
      (continuous_const.sub continuous_subtype_val).norm.measurable
    have hm_y : AEStronglyMeasurable (fun ζ : Sphere d => g ‖y.1 - ζ.1‖) (σ d) := (hg_m.comp hnorm_m).aestronglyMeasurable
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => hg_nn _) hm_y]
    exact congrArg ENNReal.toReal (lintegral_congr fun ζ => by rw [norm_sub_rev])
  rw [heq y₁, heq y₂, lintegral_zonal_dist hd y₁ _ hm, lintegral_zonal_dist hd y₂ _ hm]

private lemma P_tail_full_pointwise_split {d N : ℕ} (hd : 2 ≤ d) (hN : 2 ≤ N)
    (x : Fin N → Sphere d) (yu : Sphere d) (J_W : ℕ) (hne_x : ∀ j : Fin N, yu.1 ≠ (x j).1) :
    let R := R_scale d N; let L_W : ℝ := (2 : ℝ) ^ J_W
    |potOnSphVec d N x univ (ShortKernel.tailKVec (d + 1) ((d : ℝ) - 1) L_W) yu.1| ≤
      |R ^ (-((d : ℝ) - 1)) * (U_full d N x yu.1 - (N : ℝ))| +
      (∑ j : Fin N, ShortKernel.shortK ((d : ℝ) - 1) 1 (R * ‖yu.1 - (x j).1‖)) +
      ((N : ℝ) * ∫ ζ : Sphere d, ShortKernel.shortK ((d : ℝ) - 1) 1 (R * ‖yu.1 - ζ.1‖) ∂(σ d)) +
      |∑ j ∈ Finset.range J_W, potOnSphVec d N x univ
        (ShortKernel.shellKVec (d + 1) ((d : ℝ) - 1) (((2 : ℝ) ^ (j + 1)) ^ (-2 : ℝ)) (((2 : ℝ) ^ j) ^ (-2 : ℝ))) yu.1| := by
  dsimp only
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
  have hs : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  let R := R_scale d N; have hR : 0 < R := R_scale_pos (by omega)
  let L_W : ℝ := (2 : ℝ) ^ J_W; have hLW_pos : 0 < L_W := by dsimp [L_W]; positivity
  have hpos_x : ∀ j : Fin N, 0 < R * ‖yu.1 - (x j).1‖ := fun j => mul_pos hR (norm_pos_iff.mpr (sub_ne_zero.mpr (hne_x j)))
  have hsum_eq : ∑ j : Fin N, (R * ‖yu.1 - (x j).1‖) ^ (-((d : ℝ) - 1)) =
      (∑ j : Fin N, ShortKernel.shortK ((d : ℝ) - 1) 1 (R * ‖yu.1 - (x j).1‖)) +
      (∑ j ∈ Finset.range J_W, ∑ i : Fin N, ShortKernel.shellK ((d : ℝ) - 1) (((2 : ℝ) ^ (j + 1)) ^ (-2 : ℝ)) (((2 : ℝ) ^ j) ^ (-2 : ℝ)) (R * ‖yu.1 - (x i).1‖)) +
      ∑ i : Fin N, ShortKernel.tailK ((d : ℝ) - 1) L_W (R * ‖yu.1 - (x i).1‖) := by
    have hpt : ∀ i : Fin N, (R * ‖yu.1 - (x i).1‖) ^ (-((d : ℝ) - 1)) =
        ShortKernel.shortK ((d : ℝ) - 1) 1 (R * ‖yu.1 - (x i).1‖) +
        (∑ j ∈ Finset.range J_W, ShortKernel.shellK ((d : ℝ) - 1) (((2 : ℝ) ^ (j + 1)) ^ (-2 : ℝ)) (((2 : ℝ) ^ j) ^ (-2 : ℝ)) (R * ‖yu.1 - (x i).1‖)) +
        ShortKernel.tailK ((d : ℝ) - 1) L_W (R * ‖yu.1 - (x i).1‖) := fun i => rpow_eq_shortK_add_shells_add_tailK hs (hpos_x i) J_W
    rw [Finset.sum_congr rfl fun i _ => hpt i, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm]
  have hU_eq : R ^ (-((d : ℝ) - 1)) * U_full d N x yu.1 = ∑ j : Fin N, (R * ‖yu.1 - (x j).1‖) ^ (-((d : ℝ) - 1)) := by
    unfold U_full; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_rpow hR.le (norm_nonneg _)]
  have hint_rpow_val : ∫ ζ : Sphere d, (R * ‖yu.1 - ζ.1‖) ^ (-((d : ℝ) - 1)) ∂(σ d) = R ^ (-((d : ℝ) - 1)) := by
    have h1 : (fun ζ : Sphere d => (R * ‖yu.1 - ζ.1‖) ^ (-((d : ℝ) - 1))) = fun ζ => R ^ (-((d : ℝ) - 1)) * ‖yu.1 - ζ.1‖ ^ (-((d : ℝ) - 1)) :=
      funext fun ζ => mul_rpow hR.le (norm_nonneg _)
    rw [h1, integral_const_mul, (newton_shell_inner hd (x := yu.1) (by rw [norm_sphere_val])).2, mul_one]
  have hint_sh : ∀ j ∈ Finset.range J_W, Integrable (fun ζ : Sphere d =>
      ShortKernel.shellK ((d : ℝ) - 1) (((2 : ℝ) ^ (j + 1)) ^ (-2 : ℝ)) (((2 : ℝ) ^ j) ^ (-2 : ℝ)) (R * ‖yu.1 - ζ.1‖)) (σ d) := fun j _ => by
    have hab : ((2 : ℝ) ^ (j + 1)) ^ (-2 : ℝ) ≤ ((2 : ℝ) ^ j) ^ (-2 : ℝ) := by rw [pow_succ']; exact shellK_ab_le (by positivity)
    have hc : Continuous (fun ζ : Sphere d => ShortKernel.shellKVec (d + 1) ((d : ℝ) - 1) (((2 : ℝ) ^ (j + 1)) ^ (-2 : ℝ)) (((2 : ℝ) ^ j) ^ (-2 : ℝ)) (R • (yu.1 - ζ.1))) :=
      (ShortKernel.shellKVec_contDiff_infty hs (rpow_pos_of_pos (by positivity) _) hab).continuous.comp ((continuous_const.sub continuous_subtype_val).const_smul R)
    simpa [ShortKernel.shellKVec, norm_smul, Real.norm_eq_abs, abs_of_pos hR] using hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_tail : Integrable (fun ζ : Sphere d => ShortKernel.tailK ((d : ℝ) - 1) L_W (R * ‖yu.1 - ζ.1‖)) (σ d) := by
    have hc : Continuous (fun ζ : Sphere d => ShortKernel.tailKVec (d + 1) ((d : ℝ) - 1) L_W (R • (yu.1 - ζ.1))) :=
      (ShortKernel.tailKVec_contDiff_infty hs hLW_pos).continuous.comp ((continuous_const.sub continuous_subtype_val).const_smul R)
    simpa [ShortKernel.tailKVec, norm_smul, Real.norm_eq_abs, abs_of_pos hR] using hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_short : Integrable (fun ζ : Sphere d => ShortKernel.shortK ((d : ℝ) - 1) 1 (R * ‖yu.1 - ζ.1‖)) (σ d) :=
    shortK_sphere_integrable (N := N) hd (by omega) yu
  have hint_sum_sh : Integrable (fun ζ : Sphere d => ∑ j ∈ Finset.range J_W, ShortKernel.shellK ((d : ℝ) - 1)
      (((2 : ℝ) ^ (j + 1)) ^ (-2 : ℝ)) (((2 : ℝ) ^ j) ^ (-2 : ℝ)) (R * ‖yu.1 - ζ.1‖)) (σ d) :=
    integrable_finsetSum _ hint_sh
  have hint_12 : Integrable (fun ζ : Sphere d => ShortKernel.shortK ((d : ℝ) - 1) 1 (R * ‖yu.1 - ζ.1‖) +
      ∑ j ∈ Finset.range J_W, ShortKernel.shellK ((d : ℝ) - 1) (((2 : ℝ) ^ (j + 1)) ^ (-2 : ℝ)) (((2 : ℝ) ^ j) ^ (-2 : ℝ)) (R * ‖yu.1 - ζ.1‖)) (σ d) :=
    hint_short.add hint_sum_sh
  have hint_eq : R ^ (-((d : ℝ) - 1)) = (∫ ζ : Sphere d, ShortKernel.shortK ((d : ℝ) - 1) 1 (R * ‖yu.1 - ζ.1‖) ∂(σ d)) +
      (∑ j ∈ Finset.range J_W, ∫ ζ : Sphere d, ShortKernel.shellK ((d : ℝ) - 1) (((2 : ℝ) ^ (j + 1)) ^ (-2 : ℝ)) (((2 : ℝ) ^ j) ^ (-2 : ℝ)) (R * ‖yu.1 - ζ.1‖) ∂(σ d)) +
      ∫ ζ : Sphere d, ShortKernel.tailK ((d : ℝ) - 1) L_W (R * ‖yu.1 - ζ.1‖) ∂(σ d) := by
    rw [← hint_rpow_val]
    have hae_ζ : ∀ᵐ ζ ∂(σ d), (R * ‖yu.1 - ζ.1‖) ^ (-((d : ℝ) - 1)) =
        ShortKernel.shortK ((d : ℝ) - 1) 1 (R * ‖yu.1 - ζ.1‖) +
        (∑ j ∈ Finset.range J_W, ShortKernel.shellK ((d : ℝ) - 1) (((2 : ℝ) ^ (j + 1)) ^ (-2 : ℝ)) (((2 : ℝ) ^ j) ^ (-2 : ℝ)) (R * ‖yu.1 - ζ.1‖)) +
        ShortKernel.tailK ((d : ℝ) - 1) L_W (R * ‖yu.1 - ζ.1‖) := by
      filter_upwards [compl_mem_ae_iff.mpr (sigma_singleton_eq_zero hd yu)] with ζ hζ
      have hne : 0 < R * ‖yu.1 - ζ.1‖ := mul_pos hR (norm_pos_iff.mpr (sub_ne_zero.mpr fun h => hζ (Subtype.ext h.symm)))
      exact rpow_eq_shortK_add_shells_add_tailK hs hne J_W
    rw [integral_congr_ae hae_ζ, integral_add hint_12 hint_tail, integral_add hint_short hint_sum_sh, integral_sum_finset _ hint_sh]
  have hpf : potOnSphVec d N x univ (ShortKernel.tailKVec (d + 1) ((d : ℝ) - 1) L_W) yu.1 =
      (∑ i : Fin N, ShortKernel.tailK ((d : ℝ) - 1) L_W (R * ‖yu.1 - (x i).1‖)) -
      (N : ℝ) * ∫ ζ : Sphere d, ShortKernel.tailK ((d : ℝ) - 1) L_W (R * ‖yu.1 - ζ.1‖) ∂(σ d) := by
    rw [potOnSphVec_univ_eq_sphSigned]; unfold sphSigned; dsimp only [R]
    simp only [ShortKernel.tailKVec, norm_smul, Real.norm_eq_abs, abs_of_pos (R_scale_pos (by omega : 1 ≤ N))]
  have hsh : (∑ j ∈ Finset.range J_W, potOnSphVec d N x univ
        (ShortKernel.shellKVec (d + 1) ((d : ℝ) - 1) (((2 : ℝ) ^ (j + 1)) ^ (-2 : ℝ)) (((2 : ℝ) ^ j) ^ (-2 : ℝ))) yu.1) =
      (∑ j ∈ Finset.range J_W, ∑ i : Fin N, ShortKernel.shellK ((d : ℝ) - 1) (((2 : ℝ) ^ (j + 1)) ^ (-2 : ℝ)) (((2 : ℝ) ^ j) ^ (-2 : ℝ)) (R * ‖yu.1 - (x i).1‖)) -
      (N : ℝ) * ∑ j ∈ Finset.range J_W, ∫ ζ : Sphere d, ShortKernel.shellK ((d : ℝ) - 1) (((2 : ℝ) ^ (j + 1)) ^ (-2 : ℝ)) (((2 : ℝ) ^ j) ^ (-2 : ℝ)) (R * ‖yu.1 - ζ.1‖) ∂(σ d) := by
    simp_rw [potOnSphVec_univ_eq_sphSigned]; unfold sphSigned; dsimp only [R]
    simp only [ShortKernel.shellKVec, norm_smul, Real.norm_eq_abs, abs_of_pos (R_scale_pos (by omega : 1 ≤ N)), Finset.sum_sub_distrib, ← Finset.mul_sum]
  set F_val := R ^ (-((d : ℝ) - 1)) * (U_full d N x yu.1 - (N : ℝ))
  set Sd_val := ∑ j : Fin N, ShortKernel.shortK ((d : ℝ) - 1) 1 (R * ‖yu.1 - (x j).1‖)
  set Sc_val := (N : ℝ) * ∫ ζ : Sphere d, ShortKernel.shortK ((d : ℝ) - 1) 1 (R * ‖yu.1 - ζ.1‖) ∂(σ d)
  set Sh_val := ∑ j ∈ Finset.range J_W, potOnSphVec d N x univ
    (ShortKernel.shellKVec (d + 1) ((d : ℝ) - 1) (((2 : ℝ) ^ (j + 1)) ^ (-2 : ℝ)) (((2 : ℝ) ^ j) ^ (-2 : ℝ))) yu.1
  have hPfull_eq : potOnSphVec d N x univ (ShortKernel.tailKVec (d + 1) ((d : ℝ) - 1) L_W) yu.1 = F_val - (Sd_val - Sc_val) - Sh_val := by
    have hF : F_val = (∑ j : Fin N, (R * ‖yu.1 - (x j).1‖) ^ (-((d : ℝ) - 1))) - (N : ℝ) * R ^ (-((d : ℝ) - 1)) := by
      dsimp only [F_val]; rw [mul_sub, hU_eq]; ring
    have hmul_int := congrArg (fun v => (N : ℝ) * v) hint_eq
    linarith [hF, hsum_eq, hpf, hsh, hmul_int]
  have hSd_nn : 0 ≤ Sd_val := Finset.sum_nonneg fun j _ => ShortKernel.shortK_nonneg hs zero_lt_one _
  have hSc_nn : 0 ≤ Sc_val := mul_nonneg (Nat.cast_nonneg N) (integral_nonneg fun ζ => ShortKernel.shortK_nonneg hs zero_lt_one _)
  change |potOnSphVec d N x univ (ShortKernel.tailKVec (d + 1) ((d : ℝ) - 1) L_W) yu.1| ≤ |F_val| + Sd_val + Sc_val + |Sh_val|
  rw [hPfull_eq, abs_le]; constructor <;> linarith [le_abs_self F_val, neg_abs_le F_val, le_abs_self Sh_val, neg_abs_le Sh_val]

private lemma P_tail_Fpot_unit_cube_bound (d : ℕ) (hd : 2 ≤ d) :
    ∃ C_Fp > 0, ∀ {N : ℕ}, 2 ≤ N → ∀ {x : Fin N → Sphere d}, IsNewtonMinimizer d N x →
      ∀ (U : E d ≃ₗᵢ[ℝ] E d) (u0 : Ed d),
        closedBall u0 (d : ℝ) ⊆ ball (0 : Ed d) (R_scale d N / 4) →
        let F_pot : Ed d → ℝ := fun u => (R_scale d N) ^ (-((d : ℝ) - 1)) * (U_full d N x (eaUnit d hd U ((R_scale d N)⁻¹ • u)) - (N : ℝ))
        IntegrableOn (fun u => |F_pot u|) (extBox d u0 1) volume ∧
        ∫ u in extBox d u0 1, |F_pot u| ∂volume ≤ C_Fp := by
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
  obtain ⟨C_L1, hCL1_pos, hCL1⟩ := local_L1_F_bound hd
  have hρ_pos : 0 < ρ_sph d := ρ_sph_pos d
  let C_Fp : ℝ := (C_L1 / ρ_sph d) * ((2 * (d : ℝ)) ^ d + 2 * (d : ℝ))
  refine ⟨C_Fp, by positivity, fun {N} hN {x} hx U u0 hC1_sub_4 => ?_⟩
  let R := R_scale d N; have hR : 0 < R := R_scale_pos (by omega); have hh_pos : 0 < hScale d N := hScale_pos (by omega)
  let C1 := extBox d u0 1; have hC1_meas : MeasurableSet C1 := extBox_measurableSet d u0 1
  have hC1_sub_d : C1 ⊆ closedBall u0 (d : ℝ) := by simpa using extBox_subset_closedBall d (by omega) u0 zero_le_one
  have hC1_sub_R2 : C1 ⊆ ball (0 : Ed d) (R_scale d N / 2) := fun v hv => ball_subset_ball (by linarith) (hC1_sub_4 (hC1_sub_d hv))
  have hu0_le2 : ‖u0‖ ≤ R / 2 := by have := hC1_sub_4 (mem_closedBall_self (by positivity)); rw [mem_ball, dist_zero_right] at this; linarith
  have hu0'_le : ‖R⁻¹ • u0‖ ≤ 1 / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
    exact (mul_le_mul_of_nonneg_left hu0_le2 (inv_nonneg.mpr hR.le)).trans_eq (by field_simp [hR.ne'])
  let y0 : Sphere d := eaUnitSphere d hd U (R⁻¹ • u0)
  have hy0 : y0.1 = eaUnit d hd U (R⁻¹ • u0) := eaUnitSphere_val_of_le d hd U hu0'_le
  have hF_meas_sph : AEStronglyMeasurable (fun ζ : Sphere d => |U_full d N x ζ.1 - (N : ℝ)|) ((σ d).restrict (eaMicroSph d N hd U C1)) := by
    have hm_U : Measurable (fun ζ : Sphere d => U_full d N x ζ.1) := by
      unfold U_full; exact Finset.measurable_sum Finset.univ fun j _ =>
        ((continuous_subtype_val.sub continuous_const).norm.measurable).pow_const (-((d : ℝ) - 1))
    exact ((hm_U.sub measurable_const).abs).aestronglyMeasurable
  have hC1_sph_sub : eaMicroSph d N hd U C1 ⊆ {ζ : Sphere d | ‖ζ.1 - y0.1‖ ≤ 2 * (d : ℝ) * hScale d N} := by
    rintro ζ ⟨v, ⟨u, huC, rfl⟩, hζ⟩
    have hu2 : ‖u‖ ≤ R / 2 := by have := hC1_sub_4 (hC1_sub_d huC); rw [mem_ball, dist_zero_right] at this; linarith
    have hbi := (eaMicro_bilipschitz d hd U hR hu2 hu0_le2).2
    have hdu : ‖u - u0‖ ≤ (d : ℝ) := by simpa [mem_closedBall, dist_eq_norm] using hC1_sub_d huC
    have hmd : ‖eaMicro d hd U R u - eaMicro d hd U R u0‖ = R * ‖ζ.1 - y0.1‖ := by
      unfold eaMicro; rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hR, hζ, hy0]
    show ‖ζ.1 - y0.1‖ ≤ 2 * (d : ℝ) * hScale d N
    have h1 : R * ‖ζ.1 - y0.1‖ ≤ 2 * (d : ℝ) := by linarith
    calc ‖ζ.1 - y0.1‖ = hScale d N * (R * ‖ζ.1 - y0.1‖) := by dsimp [R, R_scale]; field_simp [hh_pos.ne']
      _ ≤ hScale d N * (2 * (d : ℝ)) := mul_le_mul_of_nonneg_left h1 hh_pos.le
      _ = 2 * (d : ℝ) * hScale d N := by ring
  have hU_full_int : Integrable (fun ζ : Sphere d => |U_full d N x ζ.1 - (N : ℝ)|) (σ d) := by
    refine (Integrable.sub ?_ (integrable_const (N : ℝ))).abs
    unfold U_full; refine integrable_finsetSum _ fun j _ => ?_
    exact (newton_shell_inner hd (x := (x j).1) (by rw [norm_sphere_val])).1.congr (Eventually.of_forall fun ζ => by dsimp only; rw [norm_sub_rev])
  let F_pot : Ed d → ℝ := fun u => R ^ (-((d : ℝ) - 1)) * (U_full d N x (eaUnit d hd U (R⁻¹ • u)) - (N : ℝ))
  have hF_abs_eq : (fun u => |F_pot u|) = fun u => R ^ (-((d : ℝ) - 1)) * |U_full d N x (eaUnit d hd U (R⁻¹ • u)) - (N : ℝ)| :=
    funext fun u => by dsimp only [F_pot]; rw [abs_mul, abs_of_pos (rpow_pos_of_pos hR _)]
  have h1_int : IntegrableOn (fun u => |U_full d N x (eaUnit d hd U (R⁻¹ • u)) - (N : ℝ)|) C1 volume :=
    (integrableOn_eaMicro_iff d N hd (by omega) U hC1_meas hC1_sub_R2
      (f := fun y : E d => |U_full d N x y - (N : ℝ)|) hF_meas_sph).mpr hU_full_int.integrableOn
  refine ⟨by rw [hF_abs_eq]; exact h1_int.const_mul _, ?_⟩
  have hpull := integral_eaMicro_eq_sigma d N hd (by omega) U hC1_meas hC1_sub_R2
    (f := fun y : E d => |U_full d N x y - (N : ℝ)|) hF_meas_sph
  have hL1 := hCL1 hN hx y0 (r := 2 * (d : ℝ) * hScale d N) (by positivity)
  have hsub_int : ∫ ζ in eaMicroSph d N hd U C1, |U_full d N x ζ.1 - (N : ℝ)| ∂(σ d) ≤
      ∫ ζ in {ζ : Sphere d | ‖ζ.1 - y0.1‖ ≤ 2 * (d : ℝ) * hScale d N}, |U_full d N x ζ.1 - (N : ℝ)| ∂(σ d) :=
    setIntegral_mono_set hU_full_int.integrableOn (Eventually.of_forall fun _ => abs_nonneg _) (Eventually.of_forall fun _ h => hC1_sph_sub h)
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hNR : (N : ℝ) * R ^ (-((d : ℝ) - 1)) * hScale d N = 1 := by
    have hRh : R = (hScale d N)⁻¹ := rfl
    rw [hRh, inv_rpow hh_pos.le, ← rpow_neg hh_pos.le, neg_neg, show (N : ℝ) * (hScale d N) ^ ((d : ℝ) - 1) * hScale d N =
      (N : ℝ) * ((hScale d N) ^ ((d : ℝ) - 1) * (hScale d N) ^ (1 : ℝ)) by rw [rpow_one]; ring,
      ← rpow_add hh_pos, sub_add_cancel, rpow_natCast, hScale_pow_d (by omega) (by omega), mul_inv_cancel₀ hN_pos.ne']
  have hNpow : (N : ℝ) ^ (1 - 1 / (d : ℝ)) * (hScale d N) ^ d = hScale d N := by
    refine (pow_left_inj₀ (by positivity) hh_pos.le (by omega : d ≠ 0)).mp ?_
    rw [mul_pow, ← rpow_natCast ((N : ℝ) ^ _), ← rpow_mul hN_pos.le, hScale_pow_d (by omega) (by omega)]
    have hexp : (1 - 1 / (d : ℝ)) * (d : ℝ) = (d : ℝ) - 1 := by field_simp [show (d : ℝ) ≠ 0 by positivity]
    rw [hexp, inv_pow, ← rpow_natCast (N : ℝ) d, ← rpow_neg hN_pos.le, ← rpow_add hN_pos,
      show (d : ℝ) - 1 + -(d : ℝ) = -1 by ring, rpow_neg_one]
  have hF_eq : ∫ u in C1, |F_pot u| ∂volume =
      (R ^ (-((d : ℝ) - 1)) * (N : ℝ) / ρ_sph d) * ∫ ζ in eaMicroSph d N hd U C1, |U_full d N x ζ.1 - (N : ℝ)| ∂(σ d) := by
    rw [hF_abs_eq, integral_const_mul, ← inv_mul_cancel_left₀ hρ_pos.ne' (∫ u in C1, |U_full d N x (eaUnit d hd U (R⁻¹ • u)) - (N : ℝ)| ∂volume)]
    dsimp only [R] at hpull ⊢; rw [hpull]; dsimp only [eaMicroSph]; ring
  change ∫ u in C1, |F_pot u| ∂volume ≤ C_Fp; rw [hF_eq]
  calc _ ≤ (R ^ (-((d : ℝ) - 1)) * (N : ℝ) / ρ_sph d) * (C_L1 * ((N : ℝ) ^ (1 - 1 / (d : ℝ)) * (2 * (d : ℝ) * hScale d N) ^ d + 2 * (d : ℝ) * hScale d N)) :=
        mul_le_mul_of_nonneg_left (hsub_int.trans hL1) (by positivity)
    _ = (C_L1 / ρ_sph d) * (((2 * (d : ℝ)) ^ d + 2 * (d : ℝ)) * ((N : ℝ) * R ^ (-((d : ℝ) - 1)) * hScale d N)) := by
        rw [mul_pow, mul_left_comm ((N : ℝ) ^ (1 - 1 / (d : ℝ))), hNpow]; ring
    _ = C_Fp := by rw [hNR, mul_one]

private lemma P_tail_full_L1_unit_cube (d : ℕ) (hd : 2 ≤ d) :
    ∃ C_u1 > 0, ∀ {N : ℕ}, 2 ≤ N → ∀ {x : Fin N → Sphere d}, IsNewtonMinimizer d N x →
      ∀ (U : E d ≃ₗᵢ[ℝ] E d) (z0 u0 : Ed d) {W : ℝ},
        1 ≤ W → (d : ℝ) * W ≤ R_scale d N / 128 →
        ‖z0‖ + (8 * (d : ℝ)) * W ≤ R_scale d N / 16 →
        u0 ∈ closedBall z0 (2 * (d : ℝ) * W) →
        let L_W : ℝ := (2 : ℝ) ^ (Nat.clog 2 ⌈W⌉₊)
        let P_full : Ed d → ℝ := fun u => potOnSphVec d N x univ
          (ShortKernel.tailKVec (d + 1) ((d : ℝ) - 1) L_W) (eaUnit d hd U ((R_scale d N)⁻¹ • u))
        ∫ u in extBox d u0 1, |P_full u| ∂volume ≤ C_u1 * log (2 * W) := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
  have hs : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  obtain ⟨C_Fp, hCFp_pos, hCFp⟩ := P_tail_Fpot_unit_cube_bound d hd
  obtain ⟨C_bi, hCbi_pos, hCbi⟩ := shortK_ball_integral_bound d hd
  obtain ⟨C_z, hCz_pos, hCz⟩ := shortK_zonal_integral_decay d hd
  obtain ⟨C_su, hCsu_pos, hCsu⟩ := shellK_univ_fderiv_bound d hd
  have hlog2_pos : 0 < log 2 := log_pos (by norm_num)
  let C_c0 : ℝ := C_Fp + C_bi + C_z
  let C_u1 : ℝ := C_c0 / log 2 + C_su / log 2
  refine ⟨C_u1, by positivity, fun {N} hN {x} hx U z0 u0 {W} hW1 hdW hz0 hu0 => ?_⟩
  let R := R_scale d N; have hR : 0 < R := R_scale_pos (by omega)
  let J_W := Nat.clog 2 ⌈W⌉₊; let L_W : ℝ := (2 : ℝ) ^ J_W
  have hJW_bds := dyadic_clog_bounds zero_lt_one (by linarith : 0 < W) (by linarith : 1 ≤ 2 * W)
  simp only [div_one, mul_one] at hJW_bds
  have hLW_pos : 0 < L_W := by dsimp [L_W]; positivity
  have hJW_le : (J_W : ℝ) ≤ log (2 * W) / log 2 := by
    rw [le_div_iff₀ hlog2_pos]; have h := log_le_log (pow_pos two_pos J_W) hJW_bds.2; rwa [log_pow] at h
  have hlogW_ge : log 2 ≤ log (2 * W) := log_le_log (by norm_num) (by linarith)
  let P_full : Ed d → ℝ := fun u => potOnSphVec d N x univ (ShortKernel.tailKVec (d + 1) ((d : ℝ) - 1) L_W) (eaUnit d hd U (R⁻¹ • u))
  let C1 := extBox d u0 1; have hC1_meas : MeasurableSet C1 := extBox_measurableSet d u0 1
  have hC1_sub_d : C1 ⊆ closedBall u0 (d : ℝ) := by simpa using extBox_subset_closedBall d (by omega) u0 zero_le_one
  have hu0z : ‖u0 - z0‖ ≤ 2 * (d : ℝ) * W := by simpa [mem_closedBall, dist_eq_norm] using hu0
  have hC1_sub_4 : closedBall u0 (d : ℝ) ⊆ ball (0 : Ed d) (R / 4) := fun v hv => by
    rw [mem_closedBall, dist_eq_norm] at hv; rw [mem_ball, dist_zero_right]
    have h1 := norm_add_le (v - u0) (u0 - z0); rw [sub_add_sub_cancel] at h1
    have h2 := norm_add_le (v - z0) z0; rw [sub_add_cancel] at h2; dsimp only [R]; nlinarith [hd2, hW1, hdW, hz0, hu0z, hv, h1, h2]
  have hC1_sub_R2 : C1 ⊆ ball (0 : Ed d) (R_scale d N / 2) := fun v hv => ball_subset_ball (by linarith) (hC1_sub_4 (hC1_sub_d hv))
  have hvol1 : volume.real C1 = 1 := by simpa using extBox_volume_real d u0 zero_le_one
  have hfin1 : volume C1 ≠ ⊤ := by rw [extBox_volume d u0 zero_le_one]; exact ENNReal.ofReal_ne_top
  have hea_c : ContinuousOn (fun u : Ed d => eaUnit d hd U (R⁻¹ • u)) (closedBall u0 (d : ℝ)) := by
    have heq : (fun u : Ed d => eaUnit d hd U (R⁻¹ • u)) = fun u => R⁻¹ • eaMicro d hd U R u := funext fun u => by simp [eaMicro, inv_smul_smul₀ hR.ne']
    rw [heq]; exact ((eaMicro_contDiffOn d hd U hR).continuousOn.const_smul R⁻¹).mono (hC1_sub_4.trans (ball_subset_ball (by linarith)))
  have hPf_int : IntegrableOn P_full C1 volume := by
    have hH_c := (potOnSphVec_derivs (by omega : 1 ≤ N) x univ (ShortKernel.tailKVec_contDiff_infty hs hLW_pos)).1.continuous
    exact ((hH_c.comp_continuousOn hea_c).integrableOn_compact (isCompact_closedBall _ _)).mono_set hC1_sub_d
  let S_bad : Set (Ed d) := ⋃ j : Fin N, {u ∈ C1 | eaUnit d hd U (R⁻¹ • u) = (x j).1}
  have hSbad_zero : volume S_bad = 0 := by
    refine Set.Finite.measure_zero (Set.finite_iUnion fun j => Set.Subsingleton.finite fun u hu v hv => ?_) volume
    have hu2 : ‖u‖ ≤ R / 2 := by have := hC1_sub_4 (hC1_sub_d hu.1); rw [mem_ball, dist_zero_right] at this; linarith
    have hv2 : ‖v‖ ≤ R / 2 := by have := hC1_sub_4 (hC1_sub_d hv.1); rw [mem_ball, dist_zero_right] at this; linarith
    have hbi := (eaMicro_bilipschitz d hd U hR hu2 hv2).1
    have h0 : eaMicro d hd U R u = eaMicro d hd U R v := by unfold eaMicro; rw [hu.2, hv.2]
    rw [h0, sub_self, norm_zero] at hbi; exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by linarith) (norm_nonneg _)))
  let shSum : Ed d → ℝ := fun u => ∑ j ∈ Finset.range J_W, potOnSphVec d N x univ
    (ShortKernel.shellKVec (d + 1) ((d : ℝ) - 1) (((2 : ℝ) ^ (j + 1)) ^ (-2 : ℝ)) (((2 : ℝ) ^ j) ^ (-2 : ℝ))) (eaUnit d hd U (R⁻¹ • u))
  let F_pot : Ed d → ℝ := fun u => R ^ (-((d : ℝ) - 1)) * (U_full d N x (eaUnit d hd U (R⁻¹ • u)) - (N : ℝ))
  let S_disc : Ed d → ℝ := fun u => ∑ j : Fin N, ShortKernel.shortK ((d : ℝ) - 1) 1 (R * ‖eaUnit d hd U (R⁻¹ • u) - (x j).1‖)
  let S_cont : Ed d → ℝ := fun u => (N : ℝ) * ∫ ζ : Sphere d, ShortKernel.shortK ((d : ℝ) - 1) 1 (R * ‖eaUnit d hd U (R⁻¹ • u) - ζ.1‖) ∂(σ d)
  have hyu_eq : ∀ u ∈ C1, (eaUnitSphere d hd U (R⁻¹ • u)).1 = eaUnit d hd U (R⁻¹ • u) := fun u hu => by
    have hu2 : ‖u‖ ≤ R / 2 := by have := hC1_sub_4 (hC1_sub_d hu); rw [mem_ball, dist_zero_right] at this; linarith
    refine eaUnitSphere_val_of_le d hd U ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
    exact (mul_le_mul_of_nonneg_left hu2 (inv_nonneg.mpr hR.le)).trans_eq (by field_simp [hR.ne'])
  have hae_bd : ∀ᵐ u ∂(volume.restrict C1), |P_full u| ≤ |F_pot u| + S_disc u + S_cont u + |shSum u| := by
    have hae_not_bad : ∀ᵐ u ∂(volume.restrict C1), u ∈ C1 ∧ u ∉ S_bad := by
      rw [ae_restrict_iff' hC1_meas]; filter_upwards [compl_mem_ae_iff.mpr hSbad_zero] with u hu hC; exact ⟨hC, hu⟩
    filter_upwards [hae_not_bad] with u ⟨huC, huNB⟩
    have hyu := hyu_eq u huC
    have hne_x : ∀ j : Fin N, (eaUnitSphere d hd U (R⁻¹ • u)).1 ≠ (x j).1 := fun j heq => huNB (Set.mem_iUnion.mpr ⟨j, huC, hyu ▸ heq⟩)
    simpa only [P_full, F_pot, S_disc, S_cont, shSum, L_W, R, hyu] using P_tail_full_pointwise_split hd hN x (eaUnitSphere d hd U (R⁻¹ • u)) J_W hne_x
  obtain ⟨hF_int, hF_bd⟩ := hCFp hN hx U u0 hC1_sub_4
  change IntegrableOn (fun u => |F_pot u|) C1 volume at hF_int
  change ∫ u in C1, |F_pot u| ∂volume ≤ C_Fp at hF_bd
  have hSd_int : IntegrableOn S_disc C1 volume := by
    refine integrable_finsetSum _ fun j _ => ?_
    have hm : AEStronglyMeasurable (fun ζ : Sphere d => ShortKernel.shortK ((d : ℝ) - 1) 1 (R * ‖ζ.1 - (x j).1‖)) ((σ d).restrict (eaMicroSph d N hd U C1)) :=
      ((shortK_measurable hs zero_lt_one).comp (((continuous_subtype_val.sub continuous_const).norm.const_mul R).measurable)).aestronglyMeasurable
    exact (integrableOn_eaMicro_iff d N hd (by omega) U hC1_meas hC1_sub_R2
      (f := fun y : E d => ShortKernel.shortK ((d : ℝ) - 1) 1 (R * ‖y - (x j).1‖)) hm).mpr
      ((shortK_sphere_integrable (N := N) hd (by omega) (x j)).congr (Eventually.of_forall fun ζ => by dsimp only; rw [norm_sub_rev])).integrableOn
  have hSd_bd : ∫ u in C1, S_disc u ∂volume ≤ C_bi := by
    have hu0_rad : ‖u0‖ + (d : ℝ) < R / 2 := by
      have := hC1_sub_4 (mem_closedBall_self (by positivity)); rw [mem_ball, dist_zero_right] at this; dsimp only [R]; nlinarith [hd2, hW1, hdW]
    have h1 := hCbi hN hx U u0 hC1_meas hC1_sub_d hu0_rad Finset.univ le_rfl (fun _ _ _ _ => by positivity)
    simpa [S_disc] using h1
  have hu0_C1 : u0 ∈ C1 := fun i => by dsimp only [C1, extBox]; exact ⟨le_rfl, by linarith⟩
  have hSc_pt : ∀ u ∈ C1, S_cont u ≤ C_z := fun u hu => by
    have h1 := hCz hN (eaUnitSphere d hd U (R⁻¹ • u)) (r0 := 0) le_rfl
    simp only [zero_pow two_ne_zero, neg_zero, zero_div, exp_zero, mul_one] at h1
    have hset : {ζ : Sphere d | (0 : ℝ) ≤ R * ‖(eaUnitSphere d hd U (R⁻¹ • u)).1 - ζ.1‖} = univ := by ext ζ; simp; positivity
    rw [hset, setIntegral_univ] at h1; simpa [S_cont, hyu_eq u hu] using h1
  have hSc_ae : S_cont =ᵐ[volume.restrict C1] fun _ => S_cont u0 := by
    change ∀ᵐ u ∂(volume.restrict C1), S_cont u = S_cont u0
    rw [ae_restrict_iff' hC1_meas]; exact Eventually.of_forall fun u hu => by
      dsimp only [S_cont, R]; rw [← hyu_eq u hu, ← hyu_eq u0 hu0_C1]
      exact congrArg ((N : ℝ) * ·) (sphere_zonal_integral_const hd (fun t => ShortKernel.shortK ((d : ℝ) - 1) 1 (R_scale d N * t))
        (fun _ => ShortKernel.shortK_nonneg hs zero_lt_one _) ((shortK_measurable hs zero_lt_one).comp (measurable_const.mul measurable_id)) _ _)
  have hSc_int : IntegrableOn S_cont C1 volume := (integrableOn_const hfin1).congr hSc_ae.symm
  have hSc_bd : ∫ u in C1, S_cont u ∂volume ≤ C_z := by
    rw [integral_congr_ae hSc_ae, setIntegral_const, hvol1, one_smul]; exact hSc_pt u0 hu0_C1
  have hsh_pt : ∀ u ∈ C1, |shSum u| ≤ (C_su / log 2) * log (2 * W) := fun u hu => by
    let yu : Sphere d := eaUnitSphere d hd U (R⁻¹ • u)
    have hLW_leR2 : (2 : ℝ) ^ J_W ≤ R / 2 := by dsimp only [R]; nlinarith [hd2, hW1, hdW, hJW_bds.2]
    have hterm : ∀ j ∈ Finset.range J_W, |potOnSphVec d N x univ
          (ShortKernel.shellKVec (d + 1) ((d : ℝ) - 1) (((2 : ℝ) ^ (j + 1)) ^ (-2 : ℝ)) (((2 : ℝ) ^ j) ^ (-2 : ℝ))) yu.1| ≤ C_su := fun j hj => by
      have hj_le : (2 : ℝ) ^ j ≤ R / 2 := (pow_le_pow_right₀ (by norm_num) (Finset.mem_range.mp hj).le).trans hLW_leR2
      have h1 := hCsu hN hx yu (one_le_pow₀ (by norm_num)) hj_le 0 (by omega)
      simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs, pow_succ'] using h1
    calc |shSum u| ≤ ∑ j ∈ Finset.range J_W, |potOnSphVec d N x univ
          (ShortKernel.shellKVec (d + 1) ((d : ℝ) - 1) (((2 : ℝ) ^ (j + 1)) ^ (-2 : ℝ)) (((2 : ℝ) ^ j) ^ (-2 : ℝ))) yu.1| := by
          dsimp only [shSum]; rw [← hyu_eq u hu]; exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range J_W, C_su := Finset.sum_le_sum hterm
      _ = (J_W : ℝ) * C_su := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (log (2 * W) / log 2) * C_su := mul_le_mul_of_nonneg_right hJW_le hCsu_pos.le
      _ = (C_su / log 2) * log (2 * W) := by ring
  have hsh_int : IntegrableOn (fun u => |shSum u|) C1 volume := by
    have hc : ContinuousOn shSum (closedBall u0 (d : ℝ)) := continuousOn_sum_finset _ fun j _ => by
      have hab : ((2 : ℝ) ^ (j + 1)) ^ (-2 : ℝ) ≤ ((2 : ℝ) ^ j) ^ (-2 : ℝ) := by rw [pow_succ']; exact shellK_ab_le (by positivity)
      exact ((potOnSphVec_derivs (by omega : 1 ≤ N) x univ (ShortKernel.shellKVec_contDiff_infty hs (rpow_pos_of_pos (by positivity) _) hab)).1.continuous).comp_continuousOn hea_c
    exact ((hc.integrableOn_compact (isCompact_closedBall _ _)).mono_set hC1_sub_d).abs
  have hsh_bd : ∫ u in C1, |shSum u| ∂volume ≤ (C_su / log 2) * log (2 * W) := by
    have h1 := setIntegral_mono_on hsh_int (integrableOn_const hfin1) hC1_meas hsh_pt
    rwa [setIntegral_const, hvol1, one_smul] at h1
  have h12 : IntegrableOn (fun u => |F_pot u| + S_disc u) C1 volume := hF_int.add hSd_int
  have h123 : IntegrableOn (fun u => |F_pot u| + S_disc u + S_cont u) C1 volume := h12.add hSc_int
  have h1234 : IntegrableOn (fun u => |F_pot u| + S_disc u + S_cont u + |shSum u|) C1 volume := h123.add hsh_int
  have hmono := integral_mono_ae hPf_int.abs h1234 hae_bd
  rw [integral_add h123 hsh_int, integral_add h12 hSc_int, integral_add hF_int hSd_int] at hmono
  have h1_le : (1 : ℝ) ≤ log (2 * W) / log 2 := (one_le_div hlog2_pos).mpr hlogW_ge
  calc ∫ u in C1, |P_full u| ∂volume ≤ C_c0 + (C_su / log 2) * log (2 * W) := by dsimp [C_c0]; linarith [hmono, hF_bd, hSd_bd, hSc_bd, hsh_bd]
    _ ≤ C_c0 * (log (2 * W) / log 2) + (C_su / log 2) * log (2 * W) := add_le_add (le_mul_of_one_le_right (by dsimp [C_c0]; positivity) h1_le) le_rfl
    _ = C_u1 * log (2 * W) := by dsimp [C_u1]; ring

private lemma abs_le_mvt_add_unit_cube {d : ℕ} (hd : 1 ≤ d) {f : Ed d → ℝ} {u0 : Ed d} {R M : ℝ}
    (hM : 0 ≤ M) (hsub : closedBall u0 (d : ℝ) ⊆ ball (0 : Ed d) (R / 4))
    (hf_cd : ContDiffOn ℝ 2 f (ball 0 (R / 4)))
    (hf_d1 : ∀ v ∈ closedBall u0 (d : ℝ), ‖fderiv ℝ f v‖ ≤ M) :
    |f u0| ≤ M * (d : ℝ) + ∫ u in extBox d u0 1, |f u| ∂volume := by
  let C1 := extBox d u0 1; have hC1_meas : MeasurableSet C1 := extBox_measurableSet d u0 1
  have hC1_sub_d : C1 ⊆ closedBall u0 (d : ℝ) := by simpa using extBox_subset_closedBall d hd u0 zero_le_one
  have hdiff : ∀ v ∈ closedBall u0 (d : ℝ), DifferentiableAt ℝ f v := fun v hv =>
    (hf_cd.contDiffAt (isOpen_ball.mem_nhds (hsub hv))).differentiableAt (by decide)
  have hmvt : ∀ u ∈ C1, |f u0 - f u| ≤ M * (d : ℝ) := fun u hu => by
    have h1 := Convex.norm_image_sub_le_of_norm_fderiv_le (f := f) hdiff hf_d1 (convex_closedBall u0 (d : ℝ))
      (hC1_sub_d hu) (mem_closedBall_self (by positivity))
    rw [Real.norm_eq_abs, norm_sub_rev] at h1
    have hdu : ‖u - u0‖ ≤ (d : ℝ) := by simpa [mem_closedBall, dist_eq_norm] using hC1_sub_d hu
    exact h1.trans (mul_le_mul_of_nonneg_left hdu hM)
  have hf_int : IntegrableOn f C1 volume :=
    ((hf_cd.continuousOn.mono hsub).integrableOn_compact (isCompact_closedBall _ _)).mono_set hC1_sub_d
  have hvol1 : volume.real C1 = 1 := by simpa using extBox_volume_real d u0 zero_le_one
  have hfin : volume C1 ≠ ⊤ := by rw [extBox_volume d u0 zero_le_one]; exact ENNReal.ofReal_ne_top
  have hsub_pt : ∀ u ∈ C1, |f u0| ≤ M * (d : ℝ) + |f u| := fun u hu => by
    have h1 := hmvt u hu; rw [abs_le] at h1; rw [abs_le]; constructor <;> linarith [le_abs_self (f u), neg_abs_le (f u)]
  have hadd : IntegrableOn (fun u => M * (d : ℝ) + |f u|) C1 volume := (integrableOn_const hfin).add hf_int.abs
  have hmono := setIntegral_mono_on (integrableOn_const hfin) hadd hC1_meas hsub_pt
  rwa [setIntegral_const, hvol1, one_smul, integral_add (integrableOn_const hfin) hf_int.abs, setIntegral_const, hvol1, one_smul] at hmono

private lemma P_tail_full_fderiv_bound (d : ℕ) (hd : 2 ≤ d) :
    ∃ C_fl > 0, ∀ {N : ℕ}, 2 ≤ N → ∀ {x : Fin N → Sphere d}, IsNewtonMinimizer d N x →
      ∀ (U : E d ≃ₗᵢ[ℝ] E d) (z0 : Ed d) {W : ℝ},
        1 ≤ W → (d : ℝ) * W ≤ R_scale d N / 128 →
        ‖z0‖ + (8 * (d : ℝ)) * W ≤ R_scale d N / 16 →
        let L_W : ℝ := (2 : ℝ) ^ (Nat.clog 2 ⌈W⌉₊)
        let P_full : Ed d → ℝ := fun u => potOnSphVec d N x univ
          (ShortKernel.tailKVec (d + 1) ((d : ℝ) - 1) L_W) (eaUnit d hd U ((R_scale d N)⁻¹ • u))
        ContDiffOn ℝ 2 P_full (ball 0 (R_scale d N / 4)) ∧
        ∀ u ∈ closedBall z0 (2 * (d : ℝ) * W), ∀ k ≤ 2,
          ‖iteratedFDeriv ℝ k P_full u‖ ≤ C_fl * W ^ (-(k : ℤ)) * log (2 * W) := by
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
  obtain ⟨C_f1, hCf1_pos, hCf1⟩ := P_tail_full_derivs_12 d hd
  obtain ⟨C_u1, hCu1_pos, hCu1⟩ := P_tail_full_L1_unit_cube d hd
  have hlog2_pos : 0 < log 2 := log_pos (by norm_num)
  let C_fl : ℝ := max (C_f1 / log 2) (C_f1 * (d : ℝ) / log 2 + C_u1)
  refine ⟨C_fl, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun {N} hN {x} hx U z0 {W} hW1 hdW hz0 => ?_⟩
  let R := R_scale d N; have hR : 0 < R := R_scale_pos (by omega)
  let L_W : ℝ := (2 : ℝ) ^ (Nat.clog 2 ⌈W⌉₊)
  have hlogW_ge : log 2 ≤ log (2 * W) := log_le_log (by norm_num) (by linarith)
  have hlogW_nn : 0 ≤ log (2 * W) := by linarith
  have hge1 : (1 : ℝ) ≤ log (2 * W) / log 2 := (one_le_div hlog2_pos).mpr hlogW_ge
  let P_full : Ed d → ℝ := fun u => potOnSphVec d N x univ (ShortKernel.tailKVec (d + 1) ((d : ℝ) - 1) L_W) (eaUnit d hd U (R⁻¹ • u))
  obtain ⟨hPf_cd, hPf_d12⟩ := hCf1 hN hx U z0 hW1 hdW hz0
  change ContDiffOn ℝ 2 P_full (ball 0 (R / 4)) at hPf_cd
  change ∀ u ∈ closedBall z0 (3 * (d : ℝ) * W), ‖fderiv ℝ P_full u‖ ≤ C_f1 * W ^ (-(1 : ℤ)) ∧ ‖iteratedFDeriv ℝ 2 P_full u‖ ≤ C_f1 * W ^ (-(2 : ℤ)) at hPf_d12
  refine ⟨hPf_cd, fun u0 hu0 k hk => ?_⟩
  have hu0_cb3 : u0 ∈ closedBall z0 (3 * (d : ℝ) * W) := closedBall_subset_closedBall (by nlinarith [hd2, hW1]) hu0
  have hk_c : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk_c with rfl | rfl | rfl
  · simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, Nat.cast_zero, neg_zero, zpow_zero, mul_one]
    have hC1_sub_3 : closedBall u0 (d : ℝ) ⊆ closedBall z0 (3 * (d : ℝ) * W) := fun v hv => by
      rw [mem_closedBall, dist_eq_norm] at hv hu0 ⊢; have htri := norm_add_le (v - u0) (u0 - z0); rw [sub_add_sub_cancel] at htri; nlinarith [hd2, hW1]
    have hC1_sub_4 : closedBall u0 (d : ℝ) ⊆ ball (0 : Ed d) (R / 4) := fun v hv => by
      have hv3 := hC1_sub_3 hv; rw [mem_closedBall, dist_eq_norm] at hv3; rw [mem_ball, dist_zero_right]
      have htri := norm_add_le (v - z0) z0; rw [sub_add_cancel] at htri; dsimp only [R]; nlinarith [hd2, hW1, hdW, hz0, hv3, htri]
    have hpt_L1 := abs_le_mvt_add_unit_cube (by omega) hCf1_pos.le hC1_sub_4 hPf_cd fun v hv =>
      ((hPf_d12 v (hC1_sub_3 hv)).1).trans (by rw [zpow_neg, zpow_one]; exact mul_le_of_le_one_right hCf1_pos.le (inv_le_one_of_one_le₀ hW1))
    have hL1 : ∫ u in extBox d u0 1, |P_full u| ∂volume ≤ C_u1 * log (2 * W) := hCu1 hN hx U z0 u0 hW1 hdW hz0 hu0
    calc |P_full u0| ≤ C_f1 * (d : ℝ) + C_u1 * log (2 * W) := by linarith [hpt_L1, hL1]
      _ ≤ (C_f1 * (d : ℝ)) * (log (2 * W) / log 2) + C_u1 * log (2 * W) := add_le_add (le_mul_of_one_le_right (show 0 ≤ C_f1 * (d : ℝ) by positivity) hge1) le_rfl
      _ = (C_f1 * (d : ℝ) / log 2 + C_u1) * log (2 * W) := by ring
      _ ≤ C_fl * log (2 * W) := mul_le_mul_of_nonneg_right (le_max_right _ _) hlogW_nn
  · rw [norm_iteratedFDeriv_one]
    calc ‖fderiv ℝ P_full u0‖ ≤ C_f1 * W ^ (-(1 : ℤ)) := (hPf_d12 u0 hu0_cb3).1
      _ ≤ (C_f1 * W ^ (-(1 : ℤ))) * (log (2 * W) / log 2) := le_mul_of_one_le_right (by positivity) hge1
      _ = (C_f1 / log 2) * W ^ (-(1 : ℤ)) * log (2 * W) := by ring
      _ ≤ C_fl * W ^ (-(1 : ℤ)) * log (2 * W) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (zpow_nonneg (by linarith) _)) hlogW_nn
  · calc ‖iteratedFDeriv ℝ 2 P_full u0‖ ≤ C_f1 * W ^ (-(2 : ℤ)) := (hPf_d12 u0 hu0_cb3).2
      _ ≤ (C_f1 * W ^ (-(2 : ℤ))) * (log (2 * W) / log 2) := le_mul_of_one_le_right (by positivity) hge1
      _ = (C_f1 / log 2) * W ^ (-(2 : ℤ)) * log (2 * W) := by ring
      _ ≤ C_fl * W ^ (-(2 : ℤ)) * log (2 * W) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (zpow_nonneg (by linarith) _)) hlogW_nn

lemma P_tail_bounds (d : ℕ) (hd : 2 ≤ d) :
    ∃ C_t > 0, ∀ {N : ℕ}, 2 ≤ N → ∀ {x : Fin N → Sphere d}, IsNewtonMinimizer d N x →
      ∀ (U : E d ≃ₗᵢ[ℝ] E d) (z0 : Ed d) {W : ℝ},
        1 ≤ W → (d : ℝ) * W ≤ R_scale d N / 128 →
        ‖z0‖ + (8 * (d : ℝ)) * W ≤ R_scale d N / 16 →
        let D := extBox d z0 W
        let L_W : ℝ := (2 : ℝ) ^ (Nat.clog 2 ⌈W⌉₊)
        let P_tail : Ed d → ℝ := fun u => potOnSphVec d N x (eaMicroSph d N hd U D)ᶜ
          (ShortKernel.tailKVec (d + 1) ((d : ℝ) - 1) L_W) (eaUnit d hd U ((R_scale d N)⁻¹ • u))
        IntegrableOn P_tail D volume ∧
        (∀ u ∈ D, |P_tail u| ≤ C_t * log (2 * W)) ∧
        (∫ u in D, |P_tail u| ∂volume ≤ C_t * W ^ d * log (2 * W)) ∧
        (|eucSigned d (chartCard d hd U N x) (chartPts d hd U N x) (ρ_sph d) D P_tail| ≤
          C_t * W ^ (d - 1) * (log (2 * W)) ^ 2) := by
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
  have hs : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  obtain ⟨C_fl, hCfl_pos, hCfl⟩ := P_tail_full_fderiv_bound d hd
  obtain ⟨C_in, hCin_pos, hCin⟩ := P_tail_in_fderiv_bound d hd
  obtain ⟨C12_f, hC12f_pos, hC12f⟩ := chartPts_coarseCountHyp d hd
  obtain ⟨C13, hC13_pos, hC13⟩ := truncated_count_bound d hd (2 * d) (half_pos (c_sep_pos hd)) (ρ_sph_pos d) hC12f_pos
  obtain ⟨C_ψ, hCψ_ge1, hrad⟩ := radCut_bound_exists d
  have hlog2_pos : 0 < log 2 := log_pos (by norm_num)
  let C_c2 : ℝ := C_fl + C_in
  let C_log : ℝ := 1 + log (2 * (d : ℝ)) / log 2
  have hClog_pos : 0 < C_log := add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (log_nonneg (by linarith)) hlog2_pos.le)
  let C_sgn : ℝ := C13 * (4 * (4 * C_ψ) * (C_c2 * (2 * (d : ℝ)) ^ 2)) * (2 * (d : ℝ)) ^ (d - 1) * C_log
  let C_t : ℝ := max C_c2 C_sgn
  refine ⟨C_t, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun {N} hN {x} hx U z0 {W} hW1 hdW hz0 => ?_⟩
  let R := R_scale d N; have hR : 0 < R := R_scale_pos (by omega)
  let D := extBox d z0 W; have hD_meas : MeasurableSet D := extBox_measurableSet d z0 W
  have hD_sub_cb : D ⊆ closedBall z0 ((d : ℝ) * W) := extBox_subset_closedBall d (by omega) z0 (by linarith)
  have hcb_ball4 : ∀ u : Ed d, ‖u - z0‖ ≤ 4 * (d : ℝ) * W → u ∈ ball (0 : Ed d) (R / 4) := fun u hu => by
    rw [mem_ball, dist_zero_right]; have htri := norm_add_le (u - z0) z0; rw [sub_add_cancel] at htri
    dsimp only [R]; linarith [hz0, hu, htri, hR, show (0 : ℝ) ≤ (d : ℝ) * W by positivity]
  have hD_sub4 : D ⊆ ball 0 (R / 4) := fun u hu => hcb_ball4 u (by have := hD_sub_cb hu; rw [mem_closedBall, dist_eq_norm] at this; nlinarith [hd2, hW1])
  have hDsph_m : MeasurableSet (eaMicroSph d N hd U D) := measurableSet_eaMicroSph d N hd (by omega) U hD_meas (hD_sub4.trans (ball_subset_ball (by linarith)))
  let L_W : ℝ := (2 : ℝ) ^ (Nat.clog 2 ⌈W⌉₊)
  have hLW_pos : 0 < L_W := by dsimp [L_W]; positivity
  let K_L := ShortKernel.tailKVec (d + 1) ((d : ℝ) - 1) L_W
  have hKL_c : Continuous K_L := (ShortKernel.tailKVec_contDiff_infty hs hLW_pos).continuous
  let P_full : Ed d → ℝ := fun u => potOnSphVec d N x univ K_L (eaUnit d hd U (R⁻¹ • u))
  let P_in : Ed d → ℝ := fun u => potOnSphVec d N x (eaMicroSph d N hd U D) K_L (eaUnit d hd U (R⁻¹ • u))
  let P_tail : Ed d → ℝ := fun u => potOnSphVec d N x (eaMicroSph d N hd U D)ᶜ K_L (eaUnit d hd U (R⁻¹ • u))
  have hPt_eq : P_tail = fun u => P_full u - P_in u := funext fun u => potOnSphVec_compl_eq_sub x hDsph_m hKL_c _
  obtain ⟨hPf_cd, hPf_bd⟩ := hCfl hN hx U z0 hW1 hdW hz0
  change ContDiffOn ℝ 2 P_full (ball 0 (R / 4)) at hPf_cd
  change ∀ u ∈ closedBall z0 (2 * (d : ℝ) * W), ∀ k ≤ 2, ‖iteratedFDeriv ℝ k P_full u‖ ≤ C_fl * W ^ (-(k : ℤ)) * log (2 * W) at hPf_bd
  obtain ⟨hPi_cd, hPi_bd⟩ := hCin hN hx U z0 hW1 hdW hz0
  change ContDiffOn ℝ 2 P_in (ball 0 (R / 4)) at hPi_cd
  change ∀ u ∈ closedBall z0 (2 * (d : ℝ) * W), ∀ k ≤ 2, ‖iteratedFDeriv ℝ k P_in u‖ ≤ C_in * W ^ (-(k : ℤ)) * log (2 * W) at hPi_bd
  have hPt_cd : ContDiffOn ℝ 2 P_tail (ball 0 (R / 4)) := by rw [hPt_eq]; exact hPf_cd.sub hPi_cd
  have hPt_bd : ∀ u ∈ closedBall z0 (2 * (d : ℝ) * W), ∀ k ≤ 2, ‖iteratedFDeriv ℝ k P_tail u‖ ≤ C_c2 * W ^ (-(k : ℤ)) * log (2 * W) := fun u hu k hk => by
    have hu4 : u ∈ ball (0 : Ed d) (R / 4) := hcb_ball4 u (by rw [mem_closedBall, dist_eq_norm] at hu; nlinarith [hd2, hW1])
    have hsub : iteratedFDeriv ℝ k P_tail u = iteratedFDeriv ℝ k P_full u - iteratedFDeriv ℝ k P_in u := by
      rw [hPt_eq]
      exact iteratedFDeriv_sub_apply ((hPf_cd.contDiffAt (isOpen_ball.mem_nhds hu4)).of_le (by exact_mod_cast hk))
        ((hPi_cd.contDiffAt (isOpen_ball.mem_nhds hu4)).of_le (by exact_mod_cast hk))
    rw [hsub]; exact (norm_sub_le _ _).trans (by dsimp [C_c2]; linarith [hPf_bd u hu k hk, hPi_bd u hu k hk])
  have hlogW_ge : log 2 ≤ log (2 * W) := log_le_log (by norm_num) (by linarith)
  have hlogW_nn : 0 ≤ log (2 * W) := by linarith
  have hPt_int : IntegrableOn P_tail D volume :=
    ((hPt_cd.continuousOn.mono fun u hu => hcb_ball4 u (by rw [mem_closedBall, dist_eq_norm] at hu; nlinarith [hd2, hW1])).integrableOn_compact
      (isCompact_closedBall _ _)).mono_set hD_sub_cb
  have hPt_pt : ∀ u ∈ D, |P_tail u| ≤ C_c2 * log (2 * W) := fun u hu => by
    have h0 := hPt_bd u (closedBall_subset_closedBall (by nlinarith [hd2, hW1]) (hD_sub_cb hu)) 0 (by omega)
    simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using h0
  have hPt_L1 : ∫ u in D, |P_tail u| ∂volume ≤ C_c2 * W ^ d * log (2 * W) := by
    have h1 := setIntegral_mono_on hPt_int.abs (integrableOn_const (by rw [extBox_volume d z0 (by linarith)]; exact ENNReal.ofReal_ne_top)) hD_meas hPt_pt
    rw [setIntegral_const, extBox_volume_real d z0 (by linarith), smul_eq_mul] at h1; linarith
  let t : ℝ := 2 * (d : ℝ) * W; have ht_pos : 0 < t := by positivity
  obtain ⟨hχ_s, _, hχ_1, hχ_0, hχ_bd⟩ := hrad z0 (show 0 < (d : ℝ) * W by positivity)
  let χD : Ed d → ℝ := radCut z0 ((d : ℝ) * W)
  have hχ_bd_t : ∀ j ≤ 2, ∀ v, ‖iteratedFDeriv ℝ j χD v‖ ≤ (4 * C_ψ) * t ^ (-(j : ℤ)) := fun j hj v => by
    have h1 := radCut_rescale_le (by positivity : 0 < (d : ℝ) * W) ht_pos (by linarith) (c := 1 / 2) (by norm_num) (by dsimp [t]; linarith) hχ_bd hj v
    rw [show max (1 : ℝ) (((1 / 2 : ℝ)⁻¹) ^ 2) = 4 by norm_num] at h1; exact h1.trans_eq (by ring)
  have hprod_cd : ContDiff ℝ 2 (fun v => χD v * P_tail v) := contDiff_iff_contDiffAt.mpr fun v => by
    by_cases hv : ‖v - z0‖ < 3 * t / 2
    · exact (cd2 hχ_s).contDiffAt.mul (hPt_cd.contDiffAt (isOpen_ball.mem_nhds (hcb_ball4 v (by dsimp [t] at hv; linarith))))
    · push Not at hv
      exact contDiffAt_const.congr_of_eventuallyEq (by
        filter_upwards [(isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).mem_nhds (show t < ‖v - z0‖ by linarith)] with w hw
        change t < ‖w - z0‖ at hw
        rw [show χD w = 0 from hχ_0 w (by dsimp [t] at hw; linarith), zero_mul])
  have hprod_bd : ∀ m ≤ 2, ∀ v : Ed d, ‖iteratedFDeriv ℝ m (fun w => χD w * P_tail w) v‖ ≤
      (4 * (4 * C_ψ) * (C_c2 * (2 * (d : ℝ)) ^ 2 * log (2 * W))) * t ^ (-(m : ℤ)) := fun m hm v => by
    by_cases hv : t < ‖v - z0‖
    · have hev : (fun w => χD w * P_tail w) =ᶠ[𝓝 v] 0 := by
        filter_upwards [(isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).mem_nhds hv] with w hw
        change t < ‖w - z0‖ at hw
        show χD w * P_tail w = 0
        dsimp only [χD]; rw [hχ_0 w (by dsimp [t] at hw; linarith), zero_mul]
      rw [iteratedFDeriv_eq_zero_of_eventuallyEq_zero hev m, norm_zero]; positivity
    · push Not at hv
      have hv_cb2 : v ∈ closedBall z0 (2 * (d : ℝ) * W) := by simpa [mem_closedBall, dist_eq_norm, t] using hv
      have hv4 : v ∈ ball (0 : Ed d) (R / 4) := hcb_ball4 v (by dsimp [t] at hv; linarith)
      have hPt_v : ∀ j ≤ 2, ‖iteratedFDeriv ℝ j P_tail v‖ ≤ (C_c2 * (2 * (d : ℝ)) ^ 2 * log (2 * W)) * t ^ (-(j : ℤ)) := fun j hj => by
        have hW_t : W ^ (-(j : ℤ)) ≤ (2 * (d : ℝ)) ^ 2 * t ^ (-(j : ℤ)) := by
          dsimp [t]; rw [mul_zpow, zpow_neg, zpow_natCast, zpow_neg, zpow_natCast]
          have h1 : (1 : ℝ) ≤ (2 * (d : ℝ)) ^ 2 * ((2 * (d : ℝ)) ^ j)⁻¹ := by
            rw [← div_eq_mul_inv, one_le_div (by positivity)]; exact pow_le_pow_right₀ (by linarith) hj
          calc (W ^ j)⁻¹ = 1 * (W ^ j)⁻¹ := (one_mul _).symm
            _ ≤ ((2 * (d : ℝ)) ^ 2 * ((2 * (d : ℝ)) ^ j)⁻¹) * (W ^ j)⁻¹ := mul_le_mul_of_nonneg_right h1 (by positivity)
            _ = _ := by ring
        exact (hPt_bd v hv_cb2 j hj).trans (by
          calc C_c2 * W ^ (-(j : ℤ)) * log (2 * W) ≤ C_c2 * ((2 * (d : ℝ)) ^ 2 * t ^ (-(j : ℤ))) * log (2 * W) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW_t (by positivity)) hlogW_nn
            _ = _ := by ring)
      exact norm_iteratedFDeriv_mul_pt_le (cd2 hχ_s).contDiffAt (hPt_cd.contDiffAt (isOpen_ball.mem_nhds hv4))
        (by positivity) (by positivity) ht_pos (fun j hj => hχ_bd_t j hj v) hPt_v hm
  obtain ⟨u_p, c_p, cl_p, hu_p, hD_poly⟩ := extBox_eq_polyRegion d z0 W
  have h13 := hC13 _ _ (chartPts_separation hd hN U hx) (R / 16) (R / 64) (by dsimp only [R]; nlinarith [hd2, hW1, hdW]) (hC12f hN U hx)
    u_p hu_p c_p cl_p z0 t (4 * (4 * C_ψ) * (C_c2 * (2 * (d : ℝ)) ^ 2 * log (2 * W)))
    (by dsimp [t]; nlinarith [hd2, hW1]) (by dsimp [t, R]; linarith) (by dsimp [t, R]; linarith) (by positivity)
    (fun v => χD v * P_tail v) hprod_cd (fun v hv => by rw [show χD v = 0 from hχ_0 v (by dsimp [t] at hv; linarith), zero_mul]) hprod_bd
  rw [← hD_poly] at h13
  have hlog_t : log (2 * t) ≤ C_log * log (2 * W) := by
    have hsp : log (2 * t) = log (2 * (d : ℝ)) + log (2 * W) := by rw [← log_mul (by positivity) (by positivity)]; congr 1; dsimp [t]; ring
    rw [hsp]; dsimp [C_log]
    have h1 : log (2 * (d : ℝ)) ≤ (log (2 * (d : ℝ)) / log 2) * log (2 * W) := by
      rw [div_mul_eq_mul_div, mul_div_assoc]; exact le_mul_of_one_le_right (log_nonneg (by linarith)) ((one_le_div hlog2_pos).mpr hlogW_ge)
    linarith
  have hPt_sgn : |eucSigned d (chartCard d hd U N x) (chartPts d hd U N x) (ρ_sph d) D P_tail| ≤ C_sgn * W ^ (d - 1) * (log (2 * W)) ^ 2 := by
    rw [eucSigned_congr hD_meas (g := fun v => χD v * P_tail v) fun v hv => by
      rw [show χD v = 1 from hχ_1 v (by simpa [mem_closedBall, dist_eq_norm] using hD_sub_cb hv), one_mul]]
    calc _ ≤ C13 * (4 * (4 * C_ψ) * (C_c2 * (2 * (d : ℝ)) ^ 2 * log (2 * W))) * t ^ (d - 1) * (C_log * log (2 * W)) :=
          h13.trans (mul_le_mul_of_nonneg_left hlog_t (by positivity))
      _ = C_sgn * W ^ (d - 1) * (log (2 * W)) ^ 2 := by dsimp [C_sgn, t]; rw [mul_pow]; ring
  refine ⟨hPt_int, fun u hu => (hPt_pt u hu).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hlogW_nn),
    hPt_L1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) hlogW_nn),
    hPt_sgn.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (sq_nonneg _))⟩

end Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ExtPotential
