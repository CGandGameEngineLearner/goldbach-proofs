import Mathlib
import Conjectures.Goldbach.Watt1995MultiplicativeExceptionalMaassLargeSieve.WattTrace
import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part032
import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part034
import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part037
import Functoriality.SmallRank.AutomorphicForms.MaassForms.ModerateGrowthDecay

/- Compare the two Laplacians and use the Selberg bound to exclude exceptional cuspidal indices. -/
set_option maxRecDepth 2000
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 450000

noncomputable section

-- CuspPeriod
section
open UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups

namespace WattLocal

theorem period_zero_transfer {f : ℝ → ℂ} (hf : Continuous f) {N h : ℕ}
    (hN : 0 < N) (pN : Function.Periodic f (N : ℝ)) (ph : Function.Periodic f (h : ℝ))
    {a : ℝ} (hz : ∫ x in a..a+N, f x = 0) (b : ℝ) :
    ∫ x in b..b+h, f x = 0 := by
  have h1 := pN.intervalIntegral_add_zsmul_eq (h : ℤ) b hf.intervalIntegrable
  have h2 := ph.intervalIntegral_add_zsmul_eq (N : ℤ) b hf.intervalIntegrable
  rw [pN.intervalIntegral_add_eq b a, hz, smul_zero] at h1
  rw [show (N : ℤ) • (h : ℝ) = (h : ℤ) • (N : ℝ) by simp [zsmul_eq_mul, mul_comm],
    h1, eq_comm, zsmul_eq_mul] at h2
  exact (mul_eq_zero.mp h2).resolve_left (by exact_mod_cast hN.ne')

theorem principal_le_level (N : ℕ) : Gamma N ≤ Gamma0 N := by
  intro γ hγ
  exact Gamma0_mem.mpr (Gamma_mem.mp hγ).2.2.1

theorem level_translation_mem (N : ℕ) (g : SL(2, ℤ)) :
    g * ModularGroup.T ^ N * g⁻¹ ∈ Gamma0 N := by
  have h : ModularGroup.T ^ N ∈ Gamma N := by
    simpa using ModularGroup_T_pow_mem_Gamma N N (dvd_refl _)
  exact principal_le_level N ((Gamma_normal N).conj_mem _ h g)

theorem horocycle_period {N : ℕ} {f : ℍ → ℂ}
    (hi : ∀ γ ∈ Gamma0 N, ∀ z, f (γ • z) = f z)
    (g : SL(2, ℤ)) (z : ℍ) {h : ℕ}
    (ht : g * ModularGroup.T ^ h * g⁻¹ ∈ Gamma0 N) :
    Function.Periodic (fun x : ℝ => f (g • (x +ᵥ z))) (h : ℝ) := by
  intro x
  have h1 := hi _ ht (g • (x +ᵥ z))
  have hpow : ModularGroup.T ^ h • (x +ᵥ z) = (h : ℝ) +ᵥ (x +ᵥ z) := by
    simpa using modular_T_zpow_smul (x +ᵥ z) (h : ℤ)
  rw [mul_smul, inv_smul_smul, mul_smul, hpow, ← add_vadd, add_comm] at h1
  exact h1

end WattLocal
end

-- Height
section
open UpperHalfPlane
open scoped MatrixGroups
noncomputable section

namespace WattLocal

def tileIndices (z : ℍ) (r : ℝ) : Finset ℤ :=
  Finset.Icc ⌊z.re - z.im * Real.sinh r - 1⌋ ⌈z.re + z.im * Real.sinh r + 1⌉

lemma tileIndices_card {z : ℍ} {r : ℝ} (hr : 0 ≤ r) (hz : 1 ≤ z.im) :
    ((tileIndices z r).card : ℝ) ≤ (2 * Real.sinh r + 5) * z.im := by
  have ht := Real.sinh_nonneg_iff.mpr hr
  have hp := mul_nonneg z.im_pos.le ht
  let a := z.re - z.im * Real.sinh r - 1
  let b := z.re + z.im * Real.sinh r + 1
  have hab : ⌊a⌋ ≤ ⌈b⌉ + 1 := by
    have h : (⌊a⌋ : ℝ) ≤ (⌈b⌉ : ℝ) := (Int.floor_le a).trans
      (le_trans (by dsimp [a,b]; linarith : a ≤ b) (Int.le_ceil b))
    exact (Int.cast_le.mp h).trans (by omega)
  have h := congrArg (fun t : ℤ => (t : ℝ)) (Int.card_Icc_of_le _ _ hab)
  push_cast at h
  change ((Finset.Icc ⌊a⌋ ⌈b⌉).card : ℝ) ≤ _
  rw [h]
  have ha := Int.lt_floor_add_one a
  have hb := Int.ceil_lt_add_one b
  unfold a b at *
  linarith

lemma tile_cover {z w : ℍ} {r : ℝ} (hz : Real.exp r < z.im)
    (hw : w ∈ Metric.closedBall z r) : ∃ j ∈ tileIndices z r, ∃ v : ℍ,
      -(1/2) < v.re ∧ v.re ≤ 1/2 ∧ 1 < v.im ∧ ModularGroup.T ^ j • v = w := by
  have hr : dist w z ≤ r := hw
  have hd := dist_le_iff_dist_coe_center_le.mp hr
  have hre : |w.re - z.re| ≤ z.im * Real.sinh r := by
    rw [Complex.dist_eq] at hd
    simpa only [Complex.sub_re, coe_re, center_re] using
      (Complex.abs_re_le_norm ((w : ℂ) - z.center r)).trans hd
  have hi : 1 < w.im := by
    by_contra! hv
    exact hz.not_ge ((im_le_im_mul_exp_dist z w).trans (by
      rw [dist_comm]
      exact (mul_le_of_le_one_left (Real.exp_pos _).le hv).trans (Real.exp_le_exp.mpr hr)))
  let j : ℤ := ⌈w.re - 1/2⌉
  have hj : w.re - 1/2 ≤ j := Int.le_ceil _
  have hj' : (j : ℝ) < w.re - 1/2 + 1 := Int.ceil_lt_add_one _
  obtain ⟨h1,h2⟩ := abs_le.mp hre
  refine ⟨j, ?_, ModularGroup.T ^ (-j) • w, ?_, ?_, ?_, ?_⟩
  · rw [tileIndices, Finset.mem_Icc]
    constructor
    · apply (Int.cast_le (R := ℝ)).mp
      exact (Int.floor_le _).trans (by linarith)
    · apply (Int.cast_le (R := ℝ)).mp
      exact le_trans (by linarith) (Int.le_ceil _)
  · rw [ModularGroup.re_T_zpow_smul, Int.cast_neg]; linarith
  · rw [ModularGroup.re_T_zpow_smul, Int.cast_neg]; linarith
  · rwa [ModularGroup.im_T_zpow_smul]
  · rw [zpow_neg, smul_inv_smul]

end WattLocal
end
end

-- BallMass
section
open UpperHalfPlane MeasureTheory Set
open scoped MatrixGroups Pointwise ENNReal
open Goldbach.Dyadic2k.HighModulus.R13Mass

namespace WattLocal

lemma modular_dist (g : SL(2, ℤ)) (u v : ℍ) : dist (g • u) (g • v) = dist u v :=
  dist_smul (Matrix.SpecialLinearGroup.map (algebraMap ℤ ℝ) g) u v

theorem ballMass_le (N : ℕ) [NeZero N] (g : SL(2, ℤ)) {z : ℍ} {r : ℝ}
    (hz : Real.exp r < z.im) (F : ℍ → ℝ≥0∞)
    (hF : ∀ (h : Gamma0Perm N) (w : ℍ), F (h • w) = F w) :
    (∫⁻ w in Metric.closedBall (g • z) r, F w) ≤
      ((tileIndices z r).card : ℝ≥0∞) *
        ((N : ℝ≥0∞) * ∫⁻ w in gamma0FundamentalDomain N, F w) := by
  let I := tileIndices z r
  let U := cuspBand (-(1/2)) (-(1/2)+N) 1
  let τ (j : I) := modularPerm (g * ModularGroup.T ^ (j : ℤ))
  have hN : (1:ℝ) ≤ N := by exact_mod_cast NeZero.pos N
  have hSub : Metric.closedBall (g • z) r ⊆ ⋃ j : I, τ j • U := by
    intro w hw
    have h : g⁻¹ • w ∈ Metric.closedBall z r := by
      change dist (g⁻¹ • w) z ≤ r
      rw [← modular_dist g, smul_inv_smul]
      exact hw
    obtain ⟨j, hj, u, hu, hu', hu'', he⟩ := tile_cover hz h
    refine mem_iUnion.mpr ⟨⟨j,hj⟩, u, ?_, ?_⟩
    · exact ⟨⟨hu, by change u.re ≤ -(1/2) + N; linarith⟩, hu''⟩
    · change (g * ModularGroup.T ^ j) • u = w
      rw [mul_smul, he, smul_inv_smul]
  calc
    _ ≤ ∫⁻ w in ⋃ j : I, τ j • U, F w :=
      lintegral_mono' (Measure.restrict_mono hSub le_rfl) le_rfl
    _ ≤ ∑' j : I, ∫⁻ w in τ j • U, F w := lintegral_iUnion_le _ _
    _ ≤ ∑' _j : I, ((N : ℝ≥0∞) * ∫⁻ w in gamma0FundamentalDomain N, F w) :=
      tsum_le_tsum (fun j => gamma0_cuspBand_translate_lintegral_le N le_rfl (τ j) F hF)
    _ = _ := by simp [tsum_fintype, nsmul_eq_mul, I]

end WattLocal
end

-- LocalMass
section
open UpperHalfPlane MeasureTheory Set
open scoped MatrixGroups ENNReal
open Goldbach.Dyadic2k.HighModulus.R13Mass

namespace WattLocal

theorem norm_local_formula {μ : Measure ℍ} {f : ℍ → ℂ} (hf : MemLp f 2 μ) :
    ENNReal.ofReal (‖hf.toLp f‖ ^ 2) = ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ 2) ∂μ := by
  rw [ofReal_lp_two_norm_sq_eq_lintegral]
  exact lintegral_congr_ae (hf.coeFn_toLp.mono fun z hz => congrArg
    (fun a : ℂ => ENNReal.ofReal (‖a‖ ^ 2)) hz)

theorem norm_local_mass (N : ℕ) [NeZero N] (g : SL(2, ℤ)) {z : ℍ} {r : ℝ}
    (hz : Real.exp r < z.im) (u : cuspMassSubmodule N) :
    ‖cuspMass_localLp N (isCompact_closedBall (g • z) r) u‖ ^ 2 ≤
      ((tileIndices z r).card : ℝ) * (N * ‖u‖ ^ 2) := by
  let K := Metric.closedBall (g • z) r
  let hK : IsCompact K := isCompact_closedBall _ _
  let L := cuspMass_localLp N hK
  let S := {v : cuspMassSubmodule N |
    ‖L v‖ ^ 2 ≤ ((tileIndices z r).card : ℝ) * (N * ‖v‖ ^ 2)}
  have hS : IsClosed S :=
    isClosed_le (L.continuous.norm.pow 2)
      (continuous_const.mul (continuous_const.mul (continuous_norm.pow 2)))
  have hcore : range (smoothCuspidalMass N) ⊆ S := by
    rintro _ ⟨f,rfl⟩
    change ‖cuspMass_localLp N hK (smoothCuspidalMass N f)‖ ^ 2 ≤
      ((tileIndices z r).card : ℝ) * (N * ‖smoothCuspidalMass N f‖ ^ 2)
    rw [cuspMass_localLp_apply_core]
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ ((tileIndices z r).card : ℝ)),
      ENNReal.ofReal_mul (by positivity : 0 ≤ (N : ℝ)), ENNReal.ofReal_natCast,
      ENNReal.ofReal_natCast, norm_local_formula]
    change _ ≤ _ * (_ * ENNReal.ofReal (‖f.property.memLp.toLp f.val‖ ^ 2))
    rw [norm_local_formula]
    exact ballMass_le N g hz (fun w => ENNReal.ofReal (‖f.val w‖ ^ 2))
      (fun h w => by simp only [f.property.invariant h w])
  exact hS.closure_subset (closure_mono hcore (smoothCuspidalMass_denseRange N u))

end WattLocal
end

-- RadialMass
section
open UpperHalfPlane MeasureTheory Set Filter
open scoped MatrixGroups ENNReal ContDiff
open Goldbach.Dyadic2k.HighModulus.R13Mass

namespace WattLocal

theorem local_integral_norm_sq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (u : Lp ℂ 2 μ) : (∫ x, ‖u x‖ ^ 2 ∂μ) = ‖u‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq u, MeasureTheory.L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun x => (real_inner_self_eq_norm_sq (u x)).symm)

lemma radial_upper {k : ℝ → ℝ} (hk : Continuous k) {r : ℝ}
    (hcut : ∀ t > Real.cosh r, k t = 0) :
    ∃ M : ℝ, 0 < M ∧ ∀ z w : ℍ, k (cuspRadialArgument z.re z.im w.re w.im) ≤ M := by
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := 1) (b := Real.cosh r)).image hk).bddAbove
  refine ⟨max 1 M, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun z w => ?_⟩
  rw [cuspRadialArgument_eq_cosh_dist]
  rcases le_or_gt (Real.cosh (dist z w)) (Real.cosh r) with h|h
  · exact (hM (mem_image_of_mem k ⟨Real.one_le_cosh _,h⟩)).trans (le_max_right _ _)
  · rw [hcut _ h]
    exact zero_le_one.trans (le_max_left _ _)

theorem radial_mass_norm (N : ℕ) [NeZero N] {k : ℝ → ℝ} (hk : Continuous k)
    (hk₀ : ∀ t, 0 ≤ k t) {r : ℝ} (hr : 0 ≤ r) (hcut : ∀ t > Real.cosh r, k t = 0)
    (hm : cuspRadialSmoothing (fun t => (k t : ℂ)) (fun _ => 1) UpperHalfPlane.I = 1)
    {M : ℝ} (hM : 0 < M) (hku : ∀ z w : ℍ, k (cuspRadialArgument z.re z.im w.re w.im) ≤ M)
    (u : cuspMassSubmodule N) (g : SL(2, ℤ)) {z : ℍ} (hz : Real.exp r < z.im) :
    ‖cuspMassRadialFunction N k r u (g • z)‖ ≤
      (1 + M * ((2*Real.sinh r+5) * (N * ‖u‖^2))) * z.im := by
  let w₀ := g • z
  let K := Metric.closedBall w₀ r
  let hK : IsCompact K := isCompact_closedBall _ _
  let f := cuspMass_localLp N hK u
  let A := fun w : ℍ => k (cuspRadialArgument w₀.re w₀.im w.re w.im)
  have ha : Integrable A := by
    simpa only [mul_one, A] using integrable_weighted_radial hk hk₀ (Real.one_le_cosh r) hcut
      (F := fun _ => 1) continuous_const (fun _ => zero_le_one) w₀
  have h1 : (∫ w in K, A w) ≤ 1 :=
    (setIntegral_le_integral ha (Eventually.of_forall fun _ => hk₀ _)).trans_eq
      (cuspRadialSmoothing_realMass k hm w₀)
  have hf : Integrable (fun w => ‖f w‖ ^ 2) ((volume : Measure ℍ).restrict K) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
  have hy : 1 ≤ z.im := (Real.one_le_exp_iff.mpr hr).trans hz.le
  have hg : ‖f‖ ^ 2 ≤ ((2*Real.sinh r+5)*z.im) * (N * ‖u‖^2) :=
    (norm_local_mass N g hz u).trans (mul_le_mul_of_nonneg_right (tileIndices_card hr hy)
      (by positivity))
  rw [cuspMassRadialFunction_local N k hk w₀ hr hcut hK Subset.rfl u]
  have hpt (w : ℍ) : ‖(A w : ℂ) * f w‖ ≤ A w + M * ‖f w‖ ^ 2 := by
    have h0 : 0 ≤ A w := hk₀ _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h0]
    calc
      _ ≤ A w * (1 + ‖f w‖ ^ 2) := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖f w‖-1)]) h0
      _ ≤ _ := by rw [mul_add, mul_one]; gcongr; exact hku _ _
  refine (norm_integral_le_of_norm_le (ha.integrableOn.add (hf.const_mul M))
    (Eventually.of_forall hpt)).trans ?_
  change (∫ w in K, A w + M * ‖f w‖ ^ 2) ≤ _
  rw [integral_add ha.integrableOn (hf.const_mul M), integral_const_mul,
    local_integral_norm_sq]
  calc
    _ ≤ z.im + M * (((2*Real.sinh r+5)*z.im) * (N * ‖u‖^2)) :=
      add_le_add (h1.trans hy) (mul_le_mul_of_nonneg_left hg hM.le)
    _ = _ := by ring

end WattLocal
end

-- SmoothIntegral
section
open MeasureTheory Set Filter UpperHalfPlane
open scoped ContDiff Topology
open Goldbach.Dyadic2k.HighModulus.R13Mass
noncomputable section

namespace WattLocal

def jointArea : Set (ℂ × ℂ) := {p | 0 < p.1.im ∧ 0 < p.2.im}

theorem jointArea_open : IsOpen jointArea :=
  (isOpen_lt (show Continuous (fun _ : ℂ × ℂ => (0:ℝ)) from continuous_const) (Complex.continuous_im.comp continuous_fst)).inter
    (isOpen_lt (show Continuous (fun _ : ℂ × ℂ => (0:ℝ)) from continuous_const) (Complex.continuous_im.comp continuous_snd))

theorem smooth_compact_integral {K : Set ℍ} (hK : IsCompact K) {f : ℍ → ℂ}
    (hf : IntegrableOn f K volume) {s : Set ℂ} (hs : IsCompact s)
    (hp : ∀ x ∈ s, 0 < x.im)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [SMulCommClass ℝ ℂ E] {F : ℂ × ℂ → E}
    (hF : ContDiffOn ℝ ∞ F jointArea) :
    ContDiffOn ℝ ∞ (fun x => ∫ w in K, f w • F (x, (w : ℂ))) (interior s) := by
  let L : ℂ × ℍ → ℂ × ℂ := fun p => (p.1, p.2)
  have hL : Continuous L := continuous_fst.prodMk (continuous_coe.comp continuous_snd)
  have hmap : MapsTo L (s ×ˢ K) jointArea :=
    fun p h => ⟨hp _ h.1, p.2.im_pos⟩
  rw [contDiffOn_infty]
  intro n
  induction n generalizing E with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact (cuspCompact_continuousOn_integral_smul hK hf hs
      (F := fun x w => F (x, w)) (hF.continuousOn.comp hL.continuousOn hmap)).mono interior_subset
  | succ n ih =>
    let i : ℂ →L[ℝ] (ℂ × ℂ) := ContinuousLinearMap.inl ℝ ℂ ℂ
    let D : ℂ × ℂ → (ℂ →L[ℝ] E) := fun p => (fderiv ℝ F p).comp i
    have hD : ContDiffOn ℝ ∞ D jointArea :=
      ((ContinuousLinearMap.compL ℝ ℂ (ℂ × ℂ) E).flip i).contDiff.comp_contDiffOn
        (hF.fderiv_of_isOpen jointArea_open (m := ∞) (by simp))
    have hdiff (x : ℂ) (hx : x ∈ interior s) :
        HasFDerivAt (fun t => ∫ w in K, f w • F (t, (w : ℂ)))
          (∫ w in K, f w • D (x, (w : ℂ))) x := by
      apply cuspCompact_hasFDerivAt_integral_smul hK hf hs
        (mem_interior_iff_mem_nhds.mp hx)
        (F := fun t w => F (t, w)) (D := fun t w => D (t, w))
        (hF.continuousOn.comp hL.continuousOn hmap) (hD.continuousOn.comp hL.continuousOn hmap)
      intro t ht w hw
      have ht' : (t, (w : ℂ)) ∈ jointArea := ⟨hp t ht, w.im_pos⟩
      have hinc : HasFDerivAt (fun u : ℂ => (u, (w : ℂ))) i t :=
        (hasFDerivAt_id t).prodMk (hasFDerivAt_const (x := t) (c := (w : ℂ)))
      exact ((hF.contDiffAt (jointArea_open.mem_nhds ht')).differentiableAt
        (by simp)).hasFDerivAt.comp t hinc
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen isOpen_interior]
    exact ⟨fun x hx => (hdiff x hx).differentiableAt.differentiableWithinAt,
      by simp, (ih hD).congr fun x hx => (hdiff x hx).fderiv⟩

end WattLocal
end
end

-- RadialSmooth
section
open MeasureTheory Set Filter UpperHalfPlane
open scoped ContDiff Topology
open Goldbach.Dyadic2k.HighModulus.R13Mass
noncomputable section
namespace WattLocal

def radialJoint (k : ℝ → ℝ) (p : ℂ × ℂ) : ℂ :=
  (k (cuspRadialArgument p.1.re p.1.im p.2.re p.2.im) : ℂ)

theorem radialJoint_smooth {k : ℝ → ℝ} (hk : ContDiff ℝ ∞ k) :
    ContDiffOn ℝ ∞ (radialJoint k) jointArea := by
  have hx : ContDiff ℝ ∞ (fun p : ℂ × ℂ => p.1.re) := Complex.reCLM.contDiff.comp contDiff_fst
  have hy : ContDiff ℝ ∞ (fun p : ℂ × ℂ => p.1.im) := Complex.imCLM.contDiff.comp contDiff_fst
  have hu : ContDiff ℝ ∞ (fun p : ℂ × ℂ => p.2.re) := Complex.reCLM.contDiff.comp contDiff_snd
  have hv : ContDiff ℝ ∞ (fun p : ℂ × ℂ => p.2.im) := Complex.imCLM.contDiff.comp contDiff_snd
  have hA : ContDiffOn ℝ ∞ (fun p : ℂ × ℂ =>
      cuspRadialArgument p.1.re p.1.im p.2.re p.2.im) jointArea := by
    unfold cuspRadialArgument
    exact ((((hx.sub hu).pow 2).add (hy.pow 2)).add (hv.pow 2)).contDiffOn.div
      (((contDiff_const.mul hy).mul hv).contDiffOn)
      (fun p hp => mul_ne_zero (mul_ne_zero (by norm_num) hp.1.ne') hp.2.ne')
  exact Complex.ofRealCLM.contDiff.comp_contDiffOn (hk.comp_contDiffOn hA)

theorem radial_smooth (N : ℕ) [NeZero N] {k : ℝ → ℝ} (hk : ContDiff ℝ ∞ k)
    {r : ℝ} (hr : 0 ≤ r) (hCut : ∀ t > Real.cosh r, k t = 0) (u : cuspMassSubmodule N) :
    ContDiffOn ℝ ∞ (cuspMassRadialFunction N k r u ∘ ofComplex) {x : ℂ | 0 < x.im} := by
  intro x hx
  let z : ℍ := ⟨x, hx⟩
  let K := Metric.closedBall z (r + 1)
  let hK : IsCompact K := isCompact_closedBall z (r + 1)
  let f := cuspMass_localLp N hK u
  have hOf : IsOpen {t : ℂ | 0 < t.im} := isOpen_lt continuous_const Complex.continuous_im
  obtain ⟨ε, hε, he⟩ := Metric.mem_nhds_iff.mp (hOf.mem_nhds hx)
  let s := Metric.closedBall x (ε / 2)
  have hs : s ∈ 𝓝 x := Metric.closedBall_mem_nhds _ (by positivity)
  have hPos (t : ℂ) (ht : t ∈ s) : 0 < t.im := by
    have hd : dist t x ≤ ε / 2 := ht
    exact he (hd.trans_lt (by linarith))
  have hInt : IntegrableOn f K volume := by
    let : IsFiniteMeasure ((volume : Measure ℍ).restrict K) := ⟨by simpa using hK.measure_lt_top⟩
    exact (Lp.memLp f).integrable (by norm_num)
  have hCD := smooth_compact_integral hK hInt (isCompact_closedBall x (ε / 2)) hPos
    (radialJoint_smooth hk)
  have hInterior : interior s ∈ 𝓝 x := isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hs)
  apply ContDiffAt.contDiffWithinAt
  apply (hCD.contDiffAt hInterior).congr_of_eventuallyEq
  have hSrc : ofComplex.source ∈ 𝓝 x := ofComplex.open_source.mem_nhds ⟨z, mem_univ _, rfl⟩
  have hAt : ContinuousAt ofComplex x := ofComplex.continuousOn.continuousAt hSrc
  have hn : ofComplex ⁻¹' Metric.ball z 1 ∈ 𝓝 x :=
    hAt (by change Metric.ball z 1 ∈ 𝓝 (ofComplex (z : ℂ))
            simpa only [ofComplex_apply] using Metric.ball_mem_nhds z zero_lt_one)
  filter_upwards [hn, hs] with t ht ht'
  have hBall : Metric.closedBall (ofComplex t) r ⊆ K := by
    intro w hw
    have hh : dist (ofComplex t) z < 1 := ht
    exact (dist_triangle w (ofComplex t) z).trans (add_le_add hw hh.le)
  change cuspMassRadialFunction N k r u (ofComplex t) = ∫ w in K, f w • radialJoint k (t, w)
  rw [cuspMassRadialFunction_local N k hk.continuous _ hr hCut hK hBall u]
  apply integral_congr_ae (Eventually.of_forall fun w => ?_)
  rw [ofComplex_apply_of_im_pos (hPos t ht'), smul_eq_mul, mul_comm]
  rfl

end WattLocal
end
end

-- Moderate
section
open UpperHalfPlane CongruenceSubgroup Filter Topology MaassForm
open scoped MatrixGroups ContDiff

namespace WattLocal

lemma dd_twice {f : ℍ → ℂ} (hf : IsSmoothOnUpperHalfPlane f) (u : ℂ) (z : ℍ) :
    dd u (dd u f) z = fderiv ℝ (fun x => fderiv ℝ (f ∘ ofComplex) x u) z u := by
  rw [directionalDeriv_eq_fderiv (hf.dd u)]
  have h : (dd u f ∘ ofComplex) =ᶠ[𝓝 (z : ℂ)] fun x => fderiv ℝ (f ∘ ofComplex) x u :=
    (isOpenU.eventually_mem z.im_pos).mono fun _ hw => dd_comp_ofComplex_eq_fderiv hf u hw
  rw [h.fderiv_eq]

theorem moderate_of_high {N : ℕ} [NeZero N] {f : ℍ → ℂ}
    (hf : IsSmoothOnUpperHalfPlane f) (hi : ∀ γ ∈ Gamma0 N, ∀ z, f (γ • z) = f z)
    (g : SL(2, ℤ)) {Y A : ℝ} (hh : ∀ z : ℍ, Y < z.im → ‖f (g • z)‖ ≤ A * z.im) :
    ∃ (C : ℝ) (a : ℕ), ∀ z : ℍ, 1 ≤ z.im → ‖f (g • z)‖ ≤ C * z.im ^ a := by
  let F : ℍ → ℂ := fun z => f (g • z)
  have hd : 0 < (Matrix.SpecialLinearGroup.mapGL ℝ g).val.det := by
    have h := (algebraMap ℤ ℝ).map_det g.val
    rw [g.det_coe, map_one] at h
    exact one_pos.trans_eq h
  have hF : IsSmoothOnUpperHalfPlane F := IsSmoothOnUpperHalfPlane.smul hd hf
  obtain ⟨B,hB⟩ := pt_bd hF 0 N (c := 1) (d := Y) zero_lt_one
  refine ⟨max A (max B 0), 1, fun z hz => ?_⟩
  rw [pow_one]
  rcases lt_or_ge Y z.im with h|h
  · exact (hh z h).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) z.im_pos.le)
  have hp : Function.Periodic (fun x => pt F x z.im) (N : ℝ) := by
    intro x
    dsimp only [pt]
    rw [ofComplex_add_eq_vadd x N z.im_pos]
    simpa only [zero_add, zero_vadd, F] using
      horocycle_period hi g (ofComplex (x + z.im * Complex.I)) (level_translation_mem N g) 0
  have hN : 0 < (N : ℝ) := by exact_mod_cast NeZero.pos N
  obtain ⟨y,hy,hxy⟩ := hp.exists_mem_Ico₀ hN z.re
  change ‖F z‖ ≤ _
  rw [← pt_self F z, show pt F z.re z.im = pt F y z.im from hxy]
  exact (hB y ⟨hy.1,hy.2.le⟩ _ ⟨hz,h⟩).trans
    (((le_max_left B 0).trans (le_max_right A _)).trans
      (le_mul_of_one_le_right ((le_max_right B 0).trans (le_max_right A _)) hz))

end WattLocal
end

-- CuspBridge
section
open UpperHalfPlane CongruenceSubgroup Filter MeasureTheory Topology MaassForm
open scoped MatrixGroups ContDiff
open Goldbach.Dyadic2k.HighModulus.R13Mass

namespace WattLocal

theorem smooth_inv {N : ℕ} {f : ℍ → ℂ} (h : SmoothCuspidal N f) :
    ∀ γ ∈ Gamma0 N, ∀ z, f (γ • z) = f z :=
  fun γ hγ z => h.invariant ⟨modularPerm γ, γ, hγ, rfl⟩ z

theorem smooth_cusp {N : ℕ} [NeZero N] {f : ℍ → ℂ} (hf : SmoothCuspidal N f)
    (g : SL(2, ℤ)) (h : ℕ) (ht : g * ModularGroup.T ^ h * g⁻¹ ∈ Gamma0 N) (z : ℍ) :
    ∫ x in (0:ℝ)..h, f (g • (x +ᵥ z)) = 0 := by
  let z₀ : ℍ := ⟨⟨0, z.im⟩, z.im_pos⟩
  let F := fun x : ℝ => f (g • (x +ᵥ z₀))
  have hF : Continuous F := by
    have hc : Continuous (fun x : ℝ => x +ᵥ z₀) := by
      apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
      simp only [Function.comp_def, coe_vadd]
      fun_prop
    exact hf.continuous.comp ((continuous_const_smul (modularPerm g)).comp
      hc)
  have hEq (x : ℝ) : upperFromCoordinates (x,z.im) = x +ᵥ z₀ := by
    have hx : 0 < (⟨x,z.im⟩ : ℂ).im := z.im_pos
    ext1
    rw [upperFromCoordinates, coe_ofComplex_of_im_pos hx, coe_vadd]
    apply Complex.ext <;> simp [z₀]
  have hbase : ∫ x in -(1/2)..(-(1/2)+ (N:ℝ)), F x = 0 := by
    simpa only [hEq, modularPerm_smul, F] using hf.cuspMean (modularPerm g) z.im z.im_pos
  have hv := period_zero_transfer hF (NeZero.pos N)
    (horocycle_period (smooth_inv hf) g z₀ (level_translation_mem N g))
    (horocycle_period (smooth_inv hf) g z₀ ht) hbase z.re
  have hpt : z.re +ᵥ z₀ = z := by
    ext1
    rw [coe_vadd]
    apply Complex.ext <;> simp [z₀]
  calc
    _ = ∫ x in (0:ℝ)..h, F (x + z.re) := by
      exact intervalIntegral.integral_congr fun x _ => by rw [show F (x+z.re) =
        f (g • ((x+z.re) +ᵥ z₀)) from rfl, add_vadd, hpt]
    _ = _ := by
      rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm (h:ℝ)]
      exact hv

theorem laplace_agreement {f : ℍ → ℂ} (hf : IsSmoothOnUpperHalfPlane f) (z : ℍ) :
    hyperbolicLaplacian f z = cuspPositiveLaplacianAt f z := by
  rw [hyperbolicLaplacian, dd_twice hf, dd_twice hf]
  simp only [cuspPositiveLaplacianAt, Complex.real_smul, Complex.ofReal_neg, Complex.ofReal_pow]

end WattLocal
end

-- NonzeroRadial
section
open UpperHalfPlane Filter MeasureTheory Topology
open scoped ContDiff
open Goldbach.Dyadic2k.HighModulus.R13Mass

namespace WattLocal

theorem nonzero_radial (N : ℕ) [NeZero N] (u : cuspMassSubmodule N) (hu : u ≠ 0) :
    ∃ (k : ℝ → ℝ) (r : ℝ), ContDiff ℝ ∞ k ∧ (∀ t, 0 ≤ k t) ∧ 0 ≤ r ∧
      (∀ t > Real.cosh r, k t = 0) ∧
      cuspRadialSmoothing (fun t => (k t : ℂ)) (fun _ => 1) UpperHalfPlane.I = 1 ∧
      cuspMassRadialFunction N k r u ≠ 0 := by
  let r (j : ℕ) : ℝ := 1 / (j + 1 : ℝ)
  have hr (j : ℕ) : 0 < r j := by unfold r; positivity
  have hLim : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose k hSmooth hPos hCut hMass using fun j => exists_normalized_cuspRadialKernel (hr j)
  have h₁ (j : ℕ) : ContDiff ℝ 1 (k j) := (hSmooth j).of_le (by simp)
  have h := smoothCuspidalRadialMass_tendsto N k h₁ hLim (fun j => (hr j).le) hCut hPos hMass u
  obtain ⟨j,hj⟩ := (h.eventually_ne hu).exists
  refine ⟨k j,r j,hSmooth j,hPos j,(hr j).le,hCut j,hMass j,fun h0 => hj ?_⟩
  apply Subtype.ext
  apply Lp.ext
  have ha := cuspMassRadialFunction_ae_eq_domain N (k j) (h₁ j) (hr j).le (hCut j) u
  rw [h0] at ha
  exact ha.trans (Lp.coeFn_zero ℂ 2 (cuspDomainMeasure N)).symm

end WattLocal
end

-- ExcBridge
section
open UpperHalfPlane CongruenceSubgroup Filter MeasureTheory Topology MaassForm
open scoped MatrixGroups ContDiff
open Goldbach.Dyadic2k.HighModulus.R13Mass

namespace WattLocal

theorem index_ordinary (sel : MaassForm.Selberg) {N : ℕ} [NeZero N] (j : CuspMaassIndex N) :
    ∃ t : ℝ, j.1.val⁻¹ - 1 = 1/4 + (t:ℂ)^2 := by
  obtain ⟨b,hb⟩ := exists_cuspMaassHilbertBasis N
  let u := b j
  have hu : u ≠ 0 := b.orthonormal.ne_zero j
  have he : cuspEnergyResolvent (cuspEnergyEmbedding N) u = j.1.val • u :=
    Module.End.mem_eigenspace_iff.mp (hb j)
  obtain ⟨k,r,hk,hp,hr,hCut,hm,hne⟩ := nonzero_radial N u hu
  have hk₃ : ContDiff ℝ 3 k := hk.of_le (by simp)
  let f := cuspMassRadialFunction N k r u
  have hf : IsSmoothOnUpperHalfPlane f := radial_smooth N hk hr hCut u
  have hcus := smoothCuspidal_cuspMassRadialFunction N k hk₃ hr hCut u
  have hMaass : IsMaassMod (Gamma0 N) (j.1.val⁻¹ - 1) f := by
    refine ⟨hf, smooth_inv hcus, fun z => ?_, fun g => ?_,
      fun g a _ ht z => smooth_cusp hcus g a ht z, hne⟩
    · rw [laplace_agreement hf]
      exact cuspMassRadialFunction_eigenLaplacian N k hk₃ hr hCut j.1.property he z
    · obtain ⟨M,hM,hku⟩ := radial_upper hk.continuous hCut
      exact moderate_of_high hf (smooth_inv hcus) g (Y := Real.exp r)
        (fun _ hz => radial_mass_norm N hk.continuous hp hr hCut hm hM hku u g hz)
  obtain ⟨x,hx,hLam⟩ := selbergMod sel _ _ _ ⟨N, NeZero.ne N, principal_le_level N⟩ hMaass
  refine ⟨Real.sqrt (x - 1/4), ?_⟩
  rw [hLam, ← Complex.ofReal_pow, Real.sq_sqrt (sub_nonneg.mpr hx)]
  push_cast
  ring

theorem exc_index_empty (sel : MaassForm.Selberg) (N : ℕ) [NeZero N] : IsEmpty (ExcIndex N) :=
  ⟨fun j => j.property (index_ordinary sel j.val)⟩

end WattLocal
end

-- SelbergFlat
section
namespace WattLocal

theorem selberg_flat (h : MaassForm.Selberg) :
    ∃ C : ℝ, 0 < C ∧ FlatTrace C :=
  flat_trace_of_empty (exc_index_empty h)

end WattLocal
end
