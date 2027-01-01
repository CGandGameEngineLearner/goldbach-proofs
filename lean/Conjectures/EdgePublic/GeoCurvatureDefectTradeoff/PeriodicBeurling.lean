import Mathlib

/-!
The weak correction on the plane via the isometry on test derivatives.
For a disk or a square the source may first be extended by zero.
-/

noncomputable section

open MeasureTheory
open Complex hiding polarCoord
open scoped ContDiff InnerProductSpace ComplexConjugate

namespace GeoCD

def dz (ψ : ℂ → ℂ) (z : ℂ) : ℂ :=
  (fderiv ℝ ψ z 1 - I * fderiv ℝ ψ z I) / 2

def dbar (ψ : ℂ → ℂ) (z : ℂ) : ℂ :=
  (fderiv ℝ ψ z 1 + I * fderiv ℝ ψ z I) / 2

private theorem transfer {E T : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [AddCommGroup T] [Module ℂ T] (A B : T →ₗ[ℂ] E)
    (hab : ∀ x, ‖A x‖ = ‖B x‖) (w : E) :
    ∃ u : E, ‖u‖ ≤ ‖w‖ ∧ ∀ x, ⟪u, B x⟫_ℂ = ⟪w, A x⟫_ℂ := by
  obtain ⟨s, hs⟩ := B.rangeRestrict.exists_rightInverse_of_surjective B.range_rangeRestrict
  have hsec (x : B.range) : B (s x) = x := by
    exact congrArg Subtype.val (LinearMap.congr_fun hs x)
  let g := (innerₛₗ ℂ w).comp (A.comp s)
  have hg (x : B.range) : ‖g x‖ ≤ ‖w‖ * ‖x‖ := by
    change ‖⟪w, A (s x)⟫_ℂ‖ ≤ _
    apply (norm_inner_le_norm _ _).trans
    rw [hab, hsec]
    exact le_rfl
  let G := g.mkContinuous ‖w‖ hg
  obtain ⟨L, hL, hn⟩ := exists_extension_norm_eq B.range G
  obtain ⟨u, rfl⟩ := (InnerProductSpace.toDual ℂ E).surjective L
  refine ⟨u, ?_, ?_⟩
  · rw [LinearIsometryEquiv.norm_map] at hn
    exact hn.le.trans (G.opNorm_le_bound (norm_nonneg _) hg)
  · intro x
    have he : A (s (B.rangeRestrict x)) = A x := by
      rw [← sub_eq_zero, ← map_sub, ← norm_eq_zero, hab, map_sub, hsec]
      simp
    change (InnerProductSpace.toDual ℂ E u) ((B.rangeRestrict x : B.range) : E) = _
    rw [hL]
    change ⟪w, A (s (B.rangeRestrict x))⟫_ℂ = _
    rw [he]

private def tests : Submodule ℂ (ℂ → ℂ) :=
  Submodule.ofLinearComb {ψ | ContDiff ℝ 2 ψ ∧ HasCompactSupport ψ}
    ⟨0, contDiff_const, by simp [HasCompactSupport]⟩ (by
      intro f hf g hg a b
      exact ⟨(contDiff_const.smul hf.1).add (contDiff_const.smul hg.1),
        (hf.2.smul_left (f := fun _ => a)).add (hg.2.smul_left (f := fun _ => b))⟩)

private abbrev Hilb := Lp ℂ 2 (volume : Measure ℂ)

private theorem dir_smooth (v : ℂ) (ψ : tests) :
    ContDiff ℝ 1 (fun z => fderiv ℝ ψ.val z v) := by
  have h : ContDiff ℝ 2 ψ.val := ψ.property.1
  exact (h.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

private theorem dir_mem (v : ℂ) (ψ : tests) :
    MemLp (fun z => fderiv ℝ ψ.val z v) 2 volume :=
  (dir_smooth v ψ).continuous.memLp_of_hasCompactSupport
    (ψ.property.2.fderiv_apply ℝ v)

private theorem test_diff (ψ : tests) : Differentiable ℝ ψ.val :=
  ψ.property.1.differentiable (by norm_num)

private def dir (v : ℂ) : tests →ₗ[ℂ] Hilb where
  toFun ψ := (dir_mem v ψ).toLp _
  map_add' := by
    intro ψ φ
    rw [← MemLp.toLp_add]
    apply Lp.ext
    apply (dir_mem v (ψ + φ)).coeFn_toLp.trans
    apply Filter.EventuallyEq.trans _ ((dir_mem v ψ).add (dir_mem v φ)).coeFn_toLp.symm
    exact Filter.Eventually.of_forall fun z => by
      change fderiv ℝ (ψ.val + φ.val) z v = _
      rw [fderiv_add (test_diff ψ z) (test_diff φ z)]
      rfl
  map_smul' := by
    intro c ψ
    simp only [RingHom.id_apply]
    rw [← MemLp.toLp_const_smul]
    apply Lp.ext
    apply (dir_mem v (c • ψ)).coeFn_toLp.trans
    apply Filter.EventuallyEq.trans _ ((dir_mem v ψ).const_smul c).coeFn_toLp.symm
    exact Filter.Eventually.of_forall fun z => by
      change fderiv ℝ (c • ψ.val) z v = _
      rw [fderiv_const_smul (test_diff ψ z)]
      rfl

private theorem dir_ae (v : ℂ) (ψ : tests) :
    (dir v ψ : ℂ → ℂ) =ᵐ[volume] fun z => fderiv ℝ ψ.val z v :=
  (dir_mem v ψ).coeFn_toLp

private theorem ibp (v w : ℂ) (ψ : tests) :
    ⟪dir v ψ, dir w ψ⟫_ℂ =
      -∫ z, conj (ψ.val z) * fderiv ℝ (fun y => fderiv ℝ ψ.val y w) z v := by
  let f := fun z => conj (ψ.val z)
  let g := fun z => fderiv ℝ ψ.val z w
  have hf : ContDiff ℝ 2 f := conjCLE.contDiff.comp ψ.property.1
  have hg : ContDiff ℝ 1 g := dir_smooth w ψ
  have hc : HasCompactSupport g := ψ.property.2.fderiv_apply ℝ w
  have hd : ∀ z, fderiv ℝ f z v = conj (fderiv ℝ ψ.val z v) := by
    intro z
    change fderiv ℝ (conjCLE ∘ ψ.val) z v = _
    rw [(conjCLE.hasFDerivAt.comp z (test_diff ψ z).hasFDerivAt).fderiv]
    rfl
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (f := f) (g := g) (v := v)
    ((((hf.continuous_fderiv (by norm_num)).clm_apply continuous_const).mul hg.continuous
      ).integrable_of_hasCompactSupport (hc.mul_left (f := fun z => fderiv ℝ f z v)))
    ((hf.continuous.mul ((hg.continuous_fderiv (by norm_num)).clm_apply continuous_const)
      ).integrable_of_hasCompactSupport ((hc.fderiv_apply ℝ v).mul_left (f := f)))
    ((hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport (hc.mul_left (f := f)))
    (fun z _ => hf.differentiable (by norm_num) z)
    (fun z _ => hg.differentiable (by norm_num) z)
  change _ = -∫ z, f z * fderiv ℝ g z v
  rw [h, neg_neg, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [dir_ae v ψ, dir_ae w ψ] with z hz hw
  rw [hz, hw, hd, RCLike.inner_apply, mul_comm]

private theorem mixed (v w : ℂ) (ψ : tests) :
    ⟪dir v ψ, dir w ψ⟫_ℂ = ⟪dir w ψ, dir v ψ⟫_ℂ := by
  rw [ibp, ibp]
  congr 1
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun z => ?_
  have h : ContDiff ℝ 2 ψ.val := ψ.property.1
  have hd := (h.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) z
  dsimp only
  rw [fderiv_clm_apply hd (differentiableAt_const w),
      fderiv_clm_apply hd (differentiableAt_const v)]
  simp [(h.contDiffAt.isSymmSndFDerivAt (by simp)).eq v w]

private def derivMap (c : ℂ) : tests →ₗ[ℂ] Hilb :=
  (2 : ℂ)⁻¹ • (dir 1 + c • dir I)

private theorem derivMap_ae (c : ℂ) (ψ : tests) :
    (derivMap c ψ : ℂ → ℂ) =ᵐ[volume]
      fun z => (fderiv ℝ ψ.val z 1 + c * fderiv ℝ ψ.val z I) / 2 := by
  change (((2 : ℂ)⁻¹ • (dir 1 ψ + c • dir I ψ) : Hilb) : ℂ → ℂ) =ᵐ[volume] _
  refine (Lp.coeFn_smul _ _).trans ?_
  filter_upwards [Lp.coeFn_add (dir 1 ψ) (c • dir I ψ), Lp.coeFn_smul c (dir I ψ),
      dir_ae 1 ψ, dir_ae I ψ] with z hadd hsm h1 hI
  simp only [Pi.smul_apply, hadd, Pi.add_apply, hsm, h1, hI, smul_eq_mul]
  ring

private theorem derivMap_iso (ψ : tests) :
    ‖derivMap (-I) ψ‖ = ‖derivMap I ψ‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),
    InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
  congr 1
  simp only [derivMap, LinearMap.smul_apply, LinearMap.add_apply, inner_smul_left,
    inner_smul_right, inner_add_left, inner_add_right, map_neg, conj_I, mixed 1 I ψ]
  ring

private theorem energy (u : Hilb) : (∫ z, ‖u z‖ ^ 2) = ‖u‖ ^ 2 := by
  have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) u
  rw [L2.inner_def] at h
  simp_rw [inner_self_eq_norm_sq_to_K] at h
  exact_mod_cast h

theorem beurling {f : ℂ → ℂ} (hf : MemLp f 2 volume) :
    ∃ u : ℂ → ℂ, MemLp u 2 volume ∧ (∫ z, ‖u z‖ ^ 2) ≤ (∫ z, ‖f z‖ ^ 2) ∧
    ∀ ψ : ℂ → ℂ, ContDiff ℝ 2 ψ → HasCompactSupport ψ →
      (∫ z, u z * dbar ψ z) = ∫ z, f z * dz ψ z := by
  let w : Hilb := hf.star.toLp _
  obtain ⟨u, hu, he⟩ := transfer (derivMap (-I)) (derivMap I) derivMap_iso w
  refine ⟨star (u : ℂ → ℂ), (Lp.memLp u).star, ?_, ?_⟩
  · have hw : (∫ z, ‖w z‖ ^ 2) = ∫ z, ‖f z‖ ^ 2 := by
      apply integral_congr_ae
      filter_upwards [hf.star.coeFn_toLp] with z hz
      simp [w, hz]
    simp only [Pi.star_apply, norm_star]
    rw [← hw, energy, energy]
    exact pow_le_pow_left₀ (norm_nonneg _) hu _
  · intro ψ hψ hc
    let φ : tests := ⟨ψ, hψ, hc⟩
    specialize he φ
    rw [L2.inner_def, L2.inner_def] at he
    refine Eq.trans ?_ (he.trans ?_)
    · apply integral_congr_ae
      filter_upwards [derivMap_ae I φ] with z hz
      rw [RCLike.inner_apply, hz, mul_comm]
      rfl
    · apply integral_congr_ae
      filter_upwards [hf.star.coeFn_toLp, derivMap_ae (-I) φ] with z hfz hz
      rw [RCLike.inner_apply, hz]
      change _ * conj (hf.star.toLp _ z) = _
      rw [hfz, Pi.star_apply, Complex.star_def, starRingEnd_self_apply]
      dsimp [dz, φ]
      ring

open scoped Convolution Topology
open ContinuousLinearMap Metric Filter

def weakHolomorphic (f : ℂ → ℂ) (U : Set ℂ) : Prop :=
  ∀ ψ : ℂ → ℂ, ContDiff ℝ 2 ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
    (∫ z, f z * dbar ψ z) = 0

/-- Any smooth compactly supported kernel can be used at interior points. -/
theorem weakHolomorphic.smoothed {U : Set ℂ} {f κ : ℂ → ℂ} (hw : weakHolomorphic f U)
    (hf : LocallyIntegrable f volume) (hk : ContDiff ℝ 2 κ) (hc : HasCompactSupport κ)
    (z : ℂ) (hz : ∀ w, z - w ∈ tsupport κ → w ∈ U) :
    DifferentiableAt ℂ (f ⋆[mul ℝ ℂ, volume] κ) z := by
  have hd := hc.hasFDerivAt_convolution_right (mul ℝ ℂ) hf
    (hk.of_le (show (1 : ℕ∞ω) ≤ 2 by norm_num)) z
  refine differentiableAt_complex_iff_differentiableAt_real.mpr ⟨hd.differentiableAt, ?_⟩
  let ψ := κ ∘ (fun w => z - w)
  have hp : ContDiff ℝ 2 ψ := hk.comp (contDiff_const.sub contDiff_id)
  have hcp : HasCompactSupport ψ := hc.comp_homeomorph (Homeomorph.subLeft z)
  have hs : tsupport ψ ⊆ U := fun w hw' =>
    hz w (tsupport_comp_subset_preimage (f := fun w => z - w) κ (by fun_prop) hw')
  have hzero := hw ψ hp hcp hs
  have hder (w v : ℂ) : fderiv ℝ ψ w v = -fderiv ℝ κ (z - w) v := by
    have hh : HasFDerivAt (fun t : ℂ => z - t) (-ContinuousLinearMap.id ℝ ℂ) w := by
      simpa [Pi.sub_def] using (hasFDerivAt_const z w (𝕜 := ℝ)).sub (hasFDerivAt_id w)
    rw [show ψ = κ ∘ (fun w => z - w) from rfl,
      (((hk.differentiable (by norm_num)) _).hasFDerivAt.comp w hh).fderiv]
    simp
  have hInt (v : ℂ) : Integrable (fun t => f t * fderiv ℝ κ (z - t) v) volume :=
    ((hc.fderiv_apply ℝ v).convolutionExists_right (mul ℝ ℂ) hf
      ((hk.continuous_fderiv (by norm_num)).clm_apply continuous_const) z).integrable
  rw [hd.fderiv, convolution_precompR_apply _ hf (hc.fderiv ℝ)
       (hk.continuous_fderiv (by norm_num)),
    convolution_precompR_apply _ hf (hc.fderiv ℝ) (hk.continuous_fderiv (by norm_num)),
    convolution_def, convolution_def]
  simp only [ContinuousLinearMap.mul_apply', smul_eq_mul]
  rw [← sub_eq_zero, ← integral_const_mul, ← integral_sub (hInt I) ((hInt 1).const_mul I)]
  refine Eq.trans ?_ (show (2 * I) * (∫ w, f w * dbar ψ w) = 0 by rw [hzero, mul_zero])
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with w
  simp only [dbar, hder]
  ring_nf
  simp [I_sq]

def regularize (f : ℂ → ℂ) (b : ContDiffBump (0 : ℂ)) : ℂ → ℂ :=
  b.normed volume ⋆[lsmul ℝ ℝ, volume] f

theorem weakHolomorphic.regularize_diff {U : Set ℂ} {f : ℂ → ℂ} (hw : weakHolomorphic f U)
    (hf : LocallyIntegrable f volume) (b : ContDiffBump (0 : ℂ))
    {z : ℂ} (hz : closedBall z b.rOut ⊆ U) : DifferentiableAt ℂ (regularize f b) z := by
  let κ := ofRealCLM ∘ b.normed volume
  have hκ : ContDiff ℝ 2 κ := ofRealCLM.contDiff.comp (b.contDiff_normed (n := 2))
  have hc : HasCompactSupport κ :=
    (b.hasCompactSupport_normed (μ := volume)).comp_left (map_zero ofRealCLM)
  have he : regularize f b = f ⋆[mul ℝ ℂ, volume] κ := by
    funext t
    rw [regularize, convolution_def, convolution_eq_swap]
    simp only [κ, Function.comp_apply, ofRealCLM_apply, lsmul_apply,
      ContinuousLinearMap.mul_apply', Complex.real_smul, mul_comm]
  rw [he]
  apply hw.smoothed hf hκ hc
  intro w hw'
  apply hz
  have ht := tsupport_comp_subset (g := ofRealCLM) (map_zero _) (b.normed volume) hw'
  rw [b.tsupport_normed_eq, mem_closedBall, dist_zero_right] at ht
  rw [mem_closedBall, dist_eq_norm_sub']
  exact ht

theorem integrable_mul_dbar {u : ℂ → ℂ} (hu : MemLp u 2 volume)
    {ψ : ℂ → ℂ} (hψ : ContDiff ℝ 2 ψ) (hc : HasCompactSupport ψ) :
    Integrable (fun z => u z * dbar ψ z) := by
  have hm : MemLp (dbar ψ) 2 volume :=
    (Lp.memLp _).ae_eq (derivMap_ae I ⟨ψ, hψ, hc⟩)
  exact hu.integrable_mul hm

theorem integrable_mul_dz {u : ℂ → ℂ} (hu : MemLp u 2 volume)
    {ψ : ℂ → ℂ} (hψ : ContDiff ℝ 2 ψ) (hc : HasCompactSupport ψ) :
    Integrable (fun z => u z * dz ψ z) := by
  have hm : MemLp (dz ψ) 2 volume := by
    apply (Lp.memLp (derivMap (-I) ⟨ψ, hψ, hc⟩)).ae_eq
    unfold dz
    simpa [sub_eq_add_neg] using derivMap_ae (-I) ⟨ψ, hψ, hc⟩
  exact hu.integrable_mul hm

private theorem continuous_shift_error {f : ℂ → ℂ} (hf : Integrable f volume) :
    Continuous (fun y : ℂ => ∫ z, ‖f (z - y) - f z‖) := by
  let τ : ℂ → C(ℂ, ℂ) := fun y => ⟨fun z => z - y, by fun_prop⟩
  have hτ : Continuous τ := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : ℂ × ℂ => p.2 - p.1)
    fun_prop
  have hp (y : ℂ) : MeasurePreserving (τ y) volume volume := measurePreserving_sub_right _ y
  let F := hf.toL1 f
  have hc : Continuous (fun y => Lp.compMeasurePreserving (τ y) (hp y) F) :=
    continuous_const.compMeasurePreservingLp hτ hp (by simp)
  refine (hc.sub (continuous_const (y := F))).norm.congr fun y => ?_
  rw [L1.norm_eq_integral_norm]
  apply integral_congr_ae
  have hx : (F : ℂ → ℂ) =ᵐ[volume] f := hf.coeFn_toL1
  have hy := (Lp.coeFn_compMeasurePreserving F (hp y)).trans
    (hx.comp_tendsto (hp y).quasiMeasurePreserving.tendsto_ae)
  filter_upwards [Lp.coeFn_sub (Lp.compMeasurePreserving (τ y) (hp y) F) F, hx, hy]
      with z hz h0 h1
  simpa only [Pi.sub_apply, hz, h0, h1] using (show ‖(f ∘ τ y) z - f z‖ = ‖f (z - y) - f z‖ from rfl)

private theorem regularize_bound {f : ℂ → ℂ} (hf : Integrable f volume)
    (b : ContDiffBump (0 : ℂ)) {δ : ℝ} (hδ : ∀ y ∈ ball (0 : ℂ) b.rOut,
      (∫ z, ‖f (z - y) - f z‖) ≤ δ) :
    (∫ z, ‖regularize f b z - f z‖) ≤ δ := by
  let k := b.normed volume
  have hk : Integrable k volume := b.integrable_normed
  let F := fun (z y : ℂ) => k y • f (z - y) - k y • f z
  have hi : Integrable (Function.uncurry F) (volume.prod volume) :=
    (hk.convolution_integrand (lsmul ℝ ℝ) hf).sub (hk.smul_prod hf).swap
  have hg : Integrable (regularize f b) volume := hk.integrable_convolution (lsmul ℝ ℝ) hf
  have hi' : Integrable (Function.uncurry fun z y => ‖F z y‖) (volume.prod volume) := hi.norm
  calc
    _ ≤ ∫ z, ∫ y, ‖F z y‖ := by
      refine integral_mono_ae (hg.sub hf).norm hi'.integral_prod_left ?_
      filter_upwards [hk.ae_convolution_exists (lsmul ℝ ℝ) hf] with z hz
      have he : regularize f b z - f z = ∫ y, F z y := by
        rw [regularize, convolution_def]
        unfold F
        have hzi : Integrable (fun y => k y • f (z - y)) volume := hz.integrable
        rw [integral_sub hzi (hk.smul_const (f z)), integral_smul_const]
        rw [show (∫ y, k y) = 1 from b.integral_normed, one_smul]
        rfl
      change ‖regularize f b z - f z‖ ≤ ∫ y, ‖F z y‖
      rw [he]
      exact norm_integral_le_integral_norm _
    _ = ∫ y, ∫ z, ‖F z y‖ := integral_integral_swap hi'
    _ ≤ ∫ y, k y * δ := by
      apply integral_mono hi'.integral_prod_right (hk.mul_const δ)
      intro y
      change (∫ z, ‖F z y‖) ≤ k y * δ
      simp only [F, ← smul_sub, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (show 0 ≤ k y from b.nonneg_normed y), integral_const_mul]
      by_cases hy : k y = 0
      · simp [hy]
      apply mul_le_mul_of_nonneg_left _ (show 0 ≤ k y from b.nonneg_normed y)
      exact hδ y (by rw [← b.support_normed_eq (μ := volume)]; exact hy)
    _ = δ := by rw [integral_mul_const, show (∫ y, k y) = 1 from b.integral_normed, one_mul]

theorem weakHolomorphic.approxL1 {U V : Set ℂ} {f : ℂ → ℂ}
    (hw : weakHolomorphic f U) (hf : Integrable f volume)
    {r ε : ℝ} (hr : 0 < r) (hs : ∀ z ∈ V, closedBall z r ⊆ U) (hε : 0 < ε) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g V ∧ Integrable g volume ∧ (∫ z, ‖g z - f z‖) < ε := by
  have h0 : (∫ z, ‖f (z - (0 : ℂ)) - f z‖) < ε / 2 := by simpa using half_pos hε
  obtain ⟨δ, hδ, he⟩ := Metric.mem_nhds_iff.mp ((continuous_shift_error hf).continuousAt
    (gt_mem_nhds h0))
  let b : ContDiffBump (0 : ℂ) := ⟨min r δ / 2, min r δ, by positivity, half_lt_self (by positivity)⟩
  refine ⟨regularize f b, ?_, b.integrable_normed.integrable_convolution (lsmul ℝ ℝ) hf, ?_⟩
  · intro z hz
    exact (hw.regularize_diff hf.locallyIntegrable b
      ((closedBall_subset_closedBall (min_le_left r δ)).trans (hs z hz))).differentiableWithinAt
  · refine lt_of_le_of_lt (regularize_bound hf b ?_) (half_lt_self hε)
    intro y hy
    exact le_of_lt (he (ball_subset_ball (min_le_right r δ) hy))

theorem weakHolomorphic.approxL1On {U V : Set ℂ} {f : ℂ → ℂ}
    (hw : weakHolomorphic f U) (hf : IntegrableOn f U)
    {r ε : ℝ} (hr : 0 < r) (hs : ∀ z ∈ V, closedBall z r ⊆ U) (hε : 0 < ε) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g V ∧ Integrable g volume ∧
      (∫ z in V, ‖g z - f z‖) < ε := by
  let f' := (interior U).indicator f
  have hi : Integrable f' volume := (integrable_indicator_iff isOpen_interior.measurableSet).mpr
    (hf.mono_set interior_subset)
  have hw' : weakHolomorphic f' (interior U) := by
    intro ψ hψ hc ht
    refine Eq.trans ?_ (hw ψ hψ hc (ht.trans interior_subset))
    apply integral_congr_ae
    filter_upwards with z
    by_cases hz : z ∈ interior U
    · rw [show f' z = f z from Set.indicator_of_mem hz _]
    · have hd : fderiv ℝ ψ z = 0 := image_eq_zero_of_notMem_tsupport
        (fun h => hz (ht (tsupport_fderiv_subset ℝ h)))
      simp [dbar, hd]
  have hs' : ∀ z ∈ V, closedBall z (r / 2) ⊆ interior U := fun z hz =>
    (closedBall_subset_ball (half_lt_self hr)).trans
      (interior_maximal (ball_subset_closedBall.trans (hs z hz)) isOpen_ball)
  obtain ⟨g, hg, hgi, he⟩ := hw'.approxL1 hi (half_pos hr) hs' hε
  refine ⟨g, hg, hgi, ?_⟩
  have hm : V ⊆ interior U := fun z hz => hs' z hz (mem_closedBall_self (half_pos hr).le)
  have eq : (∫ z in V, ‖g z - f z‖) = ∫ z in V, ‖g z - f' z‖ := by
    apply integral_congr_ae
    have hv : ∀ᵐ z ∂volume.restrict V, z ∈ interior U :=
      (ae_restrict_mem isOpen_interior.measurableSet).filter_mono
        (ae_mono (Measure.restrict_mono hm le_rfl))
    filter_upwards [hv] with z hz
    rw [show f' z = f z from Set.indicator_of_mem hz _]
  rw [eq]
  exact lt_of_le_of_lt (setIntegral_le_integral (hgi.sub hi).norm
    (Eventually.of_forall fun _ => norm_nonneg _)) he

open scoped Convolution Real
open ContinuousLinearMap Metric Filter Set

/- The polar form of the Cauchy kernel splits into a radial derivative
   and an angular derivative. Periodicity eliminates the latter. -/
private def direction (t : ℝ) : ℂ := exp (t * I)

private theorem direction_unit (t : ℝ) : ‖direction t‖ = 1 := by
  simp [direction, norm_exp]

private theorem direction_ne (t : ℝ) : direction t ≠ 0 := exp_ne_zero _

private theorem realLinear_polar (L : ℂ →L[ℝ] ℂ) (v : ℂ) :
    L v + I * L (v * I) = conj v * (L 1 + I * L I) := by
  have h (z : ℂ) : L z = (z.re : ℂ) * L 1 + (z.im : ℂ) * L I := by
    have he : z = z.re • (1 : ℂ) + z.im • I := by simp [Complex.real_smul]
    conv => lhs; rw [he, map_add, map_smul, map_smul]
    simp only [Complex.real_smul]
  rw [h v, h (v * I)]
  apply Complex.ext <;> simp <;> ring

private theorem polar_formula {ψ : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (t : ℝ) :
    let z := (r : ℂ) * direction t
    2 * ((direction t)⁻¹ * dbar ψ z) =
      fderiv ℝ ψ z (direction t) + I / r * fderiv ℝ ψ z (z * I) := by
  dsimp only [dbar]
  rw [Complex.inv_eq_conj (direction_unit t), mul_assoc (r : ℂ) (direction t) I,
    ← Complex.real_smul (x := r) (z := direction t * I), map_smul, Complex.real_smul]
  have hn : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [← mul_assoc (I / (r : ℂ)), div_mul_cancel₀ _ hn, realLinear_polar]
  ring

private theorem polar_angle {ψ : ℂ → ℂ} (hψ : ContDiff ℝ 2 ψ) {r : ℝ} (hr : 0 < r) :
    (∫ t in Ioo (-π) π, 2 * ((direction t)⁻¹ * dbar ψ (r * direction t))) =
      ∫ t in Ioo (-π) π, fderiv ℝ ψ (r * direction t) (direction t) := by
  let C := circleMap 0 r
  let R := fun t => fderiv ℝ ψ (C t) (direction t)
  let A := fun t => fderiv ℝ ψ (C t) (C t * I)
  have hC (t : ℝ) : C t = r * direction t := by simp [C, circleMap, direction]
  have hCc : Continuous C := by unfold C circleMap; fun_prop
  have hd : Continuous (fderiv ℝ ψ) := hψ.continuous_fderiv (by norm_num)
  have hR : Continuous R := (hd.comp hCc).clm_apply (by unfold direction; fun_prop)
  have hA : Continuous A := (hd.comp hCc).clm_apply (hCc.mul continuous_const)
  have ha : (∫ t in Ioo (-π) π, A t) = 0 := by
    rw [← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -π ≤ π)]
    have hD (t : ℝ) : HasDerivAt (ψ ∘ C) (A t) t :=
      ((hψ.differentiable (by norm_num) (C t)).hasFDerivAt).comp_hasDerivAt t
        (hasDerivAt_circleMap 0 r t)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hD t)
        (hA.intervalIntegrable _ _)]
    have hpi : C π = C (-π) := by
      simpa [C, show -π + 2 * π = π by ring] using periodic_circleMap 0 r (-π)
    simp [hpi]
  calc
    _ = ∫ t in Ioo (-π) π, R t + I / r * A t := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro t _
      simpa only [R, A, hC] using polar_formula (ψ := ψ) hr t
    _ = ∫ t in Ioo (-π) π, R t := by
      have hr' : IntegrableOn R (Ioo (-π) π) :=
        (hR.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
      have ha' : IntegrableOn A (Ioo (-π) π) :=
        (hA.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
      rw [integral_add hr' (ha'.const_mul _),
        integral_const_mul, ha, mul_zero, add_zero]
    _ = _ := by simp only [R, hC]

private theorem polar_radial {ψ : ℂ → ℂ} (hψ : ContDiff ℝ 2 ψ)
    (hs : tsupport ψ ⊆ ball 0 1) (t : ℝ) :
    (∫ r in Ioc (0 : ℝ) 1, fderiv ℝ ψ (r * direction t) (direction t)) = -ψ 0 := by
  let γ := fun r : ℝ => (r : ℂ) * direction t
  have hγ (r : ℝ) : HasDerivAt γ (direction t) r := by
    simpa [γ] using ((hasDerivAt_id r).ofReal_comp.mul_const (direction t))
  have hD (r : ℝ) : HasDerivAt (ψ ∘ γ) (fderiv ℝ ψ (γ r) (direction t)) r :=
    ((hψ.differentiable (by norm_num) (γ r)).hasFDerivAt).comp_hasDerivAt r (hγ r)
  have hc : Continuous (fun r => fderiv ℝ ψ (γ r) (direction t)) :=
    ((hψ.continuous_fderiv (by norm_num)).comp (by unfold γ; fun_prop)).clm_apply continuous_const
  rw [← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hD r)
      (hc.intervalIntegrable _ _)]
  have h1 : ψ (direction t) = 0 := image_eq_zero_of_notMem_tsupport (fun ht => by
    simpa [direction_unit] using hs ht)
  simp [γ, h1]

private theorem polar_total {ψ : ℂ → ℂ} (hψ : ContDiff ℝ 2 ψ)
    (hs : tsupport ψ ⊆ ball 0 1) :
    (∫ z, z⁻¹ * dbar ψ z) = -(π : ℂ) * ψ 0 := by
  let S := Ioc (0 : ℝ) 1
  let T := Ioo (-π) π
  let P := fun p : ℝ × ℝ => (2 : ℂ) * ((direction p.2)⁻¹ * dbar ψ (p.1 * direction p.2))
  let R := fun p : ℝ × ℝ => fderiv ℝ ψ (p.1 * direction p.2) (direction p.2)
  have hd : Continuous (fderiv ℝ ψ) := hψ.continuous_fderiv (by norm_num)
  have hθ : Continuous direction := by unfold direction; fun_prop
  have hθ' : Continuous (fun p : ℝ × ℝ => direction p.2) := hθ.comp continuous_snd
  have hγ : Continuous (fun p : ℝ × ℝ => (p.1 : ℂ) * direction p.2) := by fun_prop
  have hcP : Continuous P := by
    unfold P dbar
    have hθi := hθ'.inv₀ (fun p => direction_ne p.2)
    have hd' := hd.comp hγ
    exact continuous_const.mul (hθi.mul (((hd'.clm_apply continuous_const).add
      (continuous_const.mul (hd'.clm_apply continuous_const))).div_const _))
  have hcR : Continuous R := (hd.comp hγ).clm_apply hθ'
  have hst : S ×ˢ T ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (-π) π :=
    prod_mono Ioc_subset_Icc_self Ioo_subset_Icc_self
  have hiP : IntegrableOn P (S ×ˢ T) :=
    (hcP.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set hst
  have hiR : IntegrableOn R (S ×ˢ T) :=
    (hcR.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set hst
  have eq : (2 : ℂ) * (∫ z, z⁻¹ * dbar ψ z) = ∫ p in S ×ˢ T, P p := by
    rw [← Complex.integral_comp_polarCoord_symm, show polarCoord.target =
      Ioi (0 : ℝ) ×ˢ Ioo (-π) π from rfl, ← integral_const_mul]
    refine Eq.trans (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (measurableSet_Ioi.prod measurableSet_Ioo)
      (show S ×ˢ T ⊆ Ioi (0 : ℝ) ×ˢ T from prod_mono Ioc_subset_Ioi_self (Set.Subset.refl T)) ?_) ?_
    · rintro ⟨r,t⟩ ⟨ht, hn⟩
      have hr : 0 < r := ht.1
      have hr' : 1 < r := lt_of_not_ge (fun h => hn ⟨⟨hr,h⟩,ht.2⟩)
      have hh : fderiv ℝ ψ (Complex.polarCoord.symm (r,t)) = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        intro h
        have := hs (tsupport_fderiv_subset ℝ h)
        rw [mem_ball, dist_zero_right, Complex.norm_polarCoord_symm] at this
        exact (not_lt.mpr hr'.le) (by simpa [abs_of_pos hr] using this)
      simp only [dbar, hh, zero_apply, mul_zero, add_zero, zero_div, smul_zero]
    · apply setIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_Ioo)
      rintro ⟨r,t⟩ hp
      have hr : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (show 0 < r from hp.1.1).ne'
      have hpc : Complex.polarCoord.symm (r,t) = r * direction t := by
        simp [direction, exp_mul_I]
      dsimp only [P]
      rw [hpc, Complex.real_smul, mul_inv, ← mul_assoc (r : ℂ), ← mul_assoc (r : ℂ),
        mul_inv_cancel₀ hr, one_mul]
  have er : (∫ p in S ×ˢ T, P p) = ∫ p in S ×ˢ T, R p := by
    rw [Measure.volume_eq_prod, setIntegral_prod P hiP, setIntegral_prod R hiR]
    apply setIntegral_congr_fun measurableSet_Ioc
    exact fun r hr => polar_angle hψ hr.1
  have et : (∫ p in S ×ˢ T, R p) = 2 * (-(π : ℂ) * ψ 0) := by
    rw [Measure.volume_eq_prod, ← setIntegral_prod_swap S T R]
    change (∫ p in T ×ˢ S, (R ∘ Prod.swap) p ∂volume.prod volume) = _
    rw [setIntegral_prod _ hiR.swap]
    have he : (fun t => ∫ r in S, R (r,t)) = fun _ => -ψ 0 := funext (polar_radial hψ hs)
    change (∫ t in T, ∫ r in S, R (r,t)) = _
    rw [he]
    unfold T
    rw [setIntegral_const, Real.volume_real_Ioo, max_eq_left (by linarith [Real.pi_pos])]
    simp only [Complex.real_smul, ofReal_sub, ofReal_neg]
    ring
  exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) (eq.trans (er.trans et))

private def kernel : ℂ → ℂ :=
  fun z => (π : ℂ)⁻¹ * (ball (0 : ℂ) 1).indicator (fun w => w⁻¹) z

private theorem kernel_integrable : Integrable kernel volume := by
  have hk : IntegrableOn (fun z : ℂ => z⁻¹) (ball 0 1) volume := by
    refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := 1) ?_ ?_ ?_ ?_
    · norm_num
    · norm_num
    · filter_upwards with z
      simp [Real.rpow_neg_one]
    · exact (show Measurable (fun z : ℂ => z⁻¹) by fun_prop).aestronglyMeasurable
  exact ((integrable_indicator_iff measurableSet_ball).mpr hk).const_mul _

def cauchyMass : ℝ := ∫ z, ‖kernel z‖

theorem cauchyMass_nonneg : 0 ≤ cauchyMass :=
  integral_nonneg (fun _ => norm_nonneg _)

private theorem kernel_identity {ψ : ℂ → ℂ} (hψ : ContDiff ℝ 2 ψ)
    (hs : tsupport ψ ⊆ ball 0 (1/2)) {w : ℂ} (hw : w ∈ ball 0 (1/2)) :
    (∫ z, kernel (z - w) * dbar ψ z) = -ψ w := by
  let φ := fun z => ψ (z + w)
  have hφ : ContDiff ℝ 2 φ := hψ.comp (contDiff_id.add contDiff_const)
  have hφs : tsupport φ ⊆ ball 0 1 := by
    intro z hz
    have h₁ : z + w ∈ tsupport ψ :=
      tsupport_comp_subset_preimage (f := fun z => z + w) ψ (by fun_prop) hz
    have h₂ := hs h₁
    rw [mem_ball, dist_zero_right] at h₂ hw ⊢
    have h₃ : ‖z‖ ≤ ‖z + w‖ + ‖w‖ := by simpa using norm_sub_le (z + w) w
    linarith
  rw [← integral_add_right_eq_self _ w]
  calc
    _ = (π : ℂ)⁻¹ * ∫ z, z⁻¹ * dbar φ z := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with z
      simp only [add_sub_cancel_right, kernel, mul_assoc]
      by_cases hz : z ∈ ball (0 : ℂ) 1
      · simp only [indicator_of_mem hz, φ, dbar, fderiv_comp_add_right]
      · have hd : fderiv ℝ φ z = 0 :=
          image_eq_zero_of_notMem_tsupport (fun h => hz (hφs (tsupport_fderiv_subset ℝ h)))
        simp [dbar, hz, hd]
    _ = _ := by
      rw [polar_total hφ hφs, neg_mul, mul_neg, inv_mul_cancel_left₀]
      · simp [φ]
      · exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero

private theorem kernel_estimates {F : ℂ → ℂ} (hF : Integrable F volume)
    {L : ℝ} (hL : ∀ z, ‖F z‖ ≤ L) :
    let v := F ⋆[mul ℝ ℂ, volume] kernel
    MemLp v 2 volume ∧ (∫ z, ‖v z‖) ≤ cauchyMass * (∫ z, ‖F z‖) := by
  let v := F ⋆[mul ℝ ℂ, volume] kernel
  let H := fun z w => F w * kernel (z - w)
  have hi : Integrable (Function.uncurry H) (volume.prod volume) :=
    hF.convolution_integrand (mul ℝ ℂ) kernel_integrable
  have hv : Integrable v volume := hF.integrable_convolution (mul ℝ ℂ) kernel_integrable
  constructor
  · apply (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mpr
    have hb (z : ℂ) : ‖v z‖ ≤ cauchyMass * L := by
      rw [show v z = (∫ w, F (z - w) * kernel w) from convolution_eq_swap _]
      apply (norm_integral_le_integral_norm _).trans
      rw [cauchyMass, ← integral_mul_const]
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
        (kernel_integrable.norm.mul_const _) (Eventually.of_forall fun w => ?_)
      change ‖F (z - w) * kernel w‖ ≤ ‖kernel w‖ * L
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (hL _) (norm_nonneg _)
    simpa only [sq] using hv.norm.mul_bdd hv.norm.aestronglyMeasurable
      (c := cauchyMass * L) (Eventually.of_forall fun z => by simpa using hb z)
  · calc
      _ ≤ ∫ z, ∫ w, ‖H z w‖ := by
        apply integral_mono hv.norm hi.norm.integral_prod_left
        intro z
        exact norm_integral_le_integral_norm (H z)
      _ = ∫ w, ∫ z, ‖H z w‖ := integral_integral_swap hi.norm
      _ = _ := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards with w
        simp only [H, norm_mul, integral_const_mul]
        rw [integral_sub_right_eq_self (fun z => ‖kernel z‖) w, mul_comm]
        rfl

theorem cauchyCorrection {F : ℂ → ℂ} (hF : Integrable F volume)
    (hs : Function.support F ⊆ ball (0 : ℂ) (1/2)) {L : ℝ} (hL : ∀ z, ‖F z‖ ≤ L) :
    ∃ v : ℂ → ℂ, MemLp v 2 volume ∧ Integrable v volume ∧ (∫ z, ‖v z‖) ≤ cauchyMass * (∫ z, ‖F z‖) ∧
      ∀ ψ : ℂ → ℂ, ContDiff ℝ 2 ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ ball (0 : ℂ) (1/2) →
          (∫ z, v z * dbar ψ z) = - ∫ z, F z * ψ z := by
  obtain ⟨hm, hn⟩ := kernel_estimates hF hL
  refine ⟨_, hm, hF.integrable_convolution (mul ℝ ℂ) kernel_integrable, hn, ?_⟩
  intro ψ hψ _ hsψ
  have hc : Continuous (dbar ψ) := by
    have hd := hψ.continuous_fderiv (by norm_num)
    exact ((hd.clm_apply continuous_const).add
      (continuous_const.mul (hd.clm_apply continuous_const))).div_const _
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) (1/2)).exists_bound_of_continuousOn hc.continuousOn
  have hb (z : ℂ) : ‖dbar ψ z‖ ≤ max M 0 := by
    by_cases hz : z ∈ closedBall (0 : ℂ) (1/2)
    · exact (hM z hz).trans (le_max_left _ _)
    · have hd : fderiv ℝ ψ z = 0 := image_eq_zero_of_notMem_tsupport
        (fun h => hz (ball_subset_closedBall (hsψ (tsupport_fderiv_subset ℝ h))))
      simp [dbar, hd]
  let H := fun z w => F w * kernel (z - w) * dbar ψ z
  have hi : Integrable (Function.uncurry H) (volume.prod volume) :=
    (hF.convolution_integrand (mul ℝ ℂ) kernel_integrable).mul_bdd
      (hc.comp continuous_fst).aestronglyMeasurable (Eventually.of_forall fun p => hb p.1)
  calc
    _ = ∫ z, ∫ w, H z w := by
      apply integral_congr_ae
      filter_upwards with z
      rw [convolution_def]
      unfold H
      rw [integral_mul_const]
      rfl
    _ = ∫ w, ∫ z, H z w := integral_integral_swap hi
    _ = _ := by
      rw [← integral_neg]
      apply integral_congr_ae
      filter_upwards with w
      by_cases hw : F w = 0
      · simp [H, hw]
      · simp only [H, mul_assoc, integral_const_mul, kernel_identity hψ hsψ (hs hw), mul_neg]

theorem cauchyMass_eq_two : cauchyMass = 2 := by
  let T := Ioo (-π) π
  let S := Ioo (0 : ℝ) 1
  rw [cauchyMass, ← Complex.integral_comp_polarCoord_symm,
    show polarCoord.target = Ioi (0 : ℝ) ×ˢ T from rfl]
  calc
    _ = ∫ _p in S ×ˢ T, π⁻¹ := by
      refine Eq.trans (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
        (measurableSet_Ioi.prod measurableSet_Ioo)
        (show S ×ˢ T ⊆ Ioi (0 : ℝ) ×ˢ T from prod_mono Ioo_subset_Ioi_self (Set.Subset.refl T)) ?_) ?_
      · rintro ⟨r,t⟩ ⟨ht, hn⟩
        have hr : 0 < r := ht.1
        have hpc : Complex.polarCoord.symm (r,t) ∉ ball (0 : ℂ) 1 := by
          rw [mem_ball, dist_zero_right, Complex.norm_polarCoord_symm, abs_of_pos hr]
          exact fun h => hn ⟨⟨hr,h⟩,ht.2⟩
        simp only [kernel, indicator_of_notMem hpc, mul_zero, norm_zero, smul_zero]
      · apply setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo)
        rintro ⟨r,t⟩ hp
        have hr : 0 < r := hp.1.1
        have hpc : Complex.polarCoord.symm (r,t) ∈ ball (0 : ℂ) 1 := by
          rw [mem_ball, dist_zero_right, Complex.norm_polarCoord_symm, abs_of_pos hr]
          exact hp.1.2
        simp only [kernel, indicator_of_mem hpc, norm_mul, norm_inv, norm_real,
          Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_polarCoord_symm,
          abs_of_pos hr, smul_eq_mul]
        rw [mul_left_comm, mul_inv_cancel₀ hr.ne', mul_one]
    _ = 2 := by
      unfold S T
      rw [setIntegral_const, Measure.volume_eq_prod, measureReal_prod_prod,
        Real.volume_real_Ioo, Real.volume_real_Ioo, max_eq_left (by norm_num : (0 : ℝ) ≤ 1 - 0),
        max_eq_left (by linarith [Real.pi_pos] : (0 : ℝ) ≤ π - -π), smul_eq_mul]
      field_simp [Real.pi_ne_zero]
      ring

section Gluing

variable {ι : Type} [Fintype ι]

def glue (D : Set ℂ) (w A : ι → ℂ → ℂ) : ℂ → ℂ :=
  D.indicator fun z => ∑ i, w i z * A i z

def glueError (D : Set ℂ) (w A B : ι → ℂ → ℂ) : ℂ → ℂ :=
  D.indicator fun z => ∑ i, (dbar (w i) z * A i z - dz (w i) z * B i z)

private theorem weight_mem {a w : ℂ → ℂ} (ha : MemLp a 2 volume)
    (hw : ContDiff ℝ 2 w) (hc : HasCompactSupport w) :
    MemLp (fun z => w z * a z) 2 volume :=
  (hw.continuous.memLp_of_hasCompactSupport (p := ⊤) hc).mul ha

private theorem weight_error {a b w : ℂ → ℂ} (ha : MemLp a 2 volume)
    (hb : MemLp b 2 volume) (hw : ContDiff ℝ 2 w) (hc : HasCompactSupport w) :
    Integrable (fun z => dbar w z * a z - dz w z * b z) volume := by
  simpa only [Pi.sub_def, mul_comm] using
    (integrable_mul_dbar ha hw hc).sub (integrable_mul_dz hb hw hc)

private theorem weight_identity {a b w ψ : ℂ → ℂ}
    (hw : ContDiff ℝ 2 w) (hp : ContDiff ℝ 2 ψ) (z : ℂ) :
    a z * dbar (w * ψ) z - b z * dz (w * ψ) z =
      w z * a z * dbar ψ z - w z * b z * dz ψ z +
        (dbar w z * a z - dz w z * b z) * ψ z := by
  simp only [dbar, dz, fderiv_mul (hw.differentiable (by norm_num) z)
    (hp.differentiable (by norm_num) z), add_apply,
    smul_apply, smul_eq_mul]
  ring

private theorem weak_weight {a b w ψ : ℂ → ℂ} (ha : MemLp a 2 volume)
    (hb : MemLp b 2 volume) (hw : ContDiff ℝ 2 w) (hc : HasCompactSupport w)
    (hp : ContDiff ℝ 2 ψ) (ht : HasCompactSupport ψ)
    (he : (∫ z, a z * dbar (w * ψ) z) = ∫ z, b z * dz (w * ψ) z) :
    (∫ z, w z * a z * dbar ψ z) = (∫ z, w z * b z * dz ψ z) -
      ∫ z, (dbar w z * a z - dz w z * b z) * ψ z := by
  have ha' := integrable_mul_dbar (weight_mem ha hw hc) hp ht
  have hb' := integrable_mul_dz (weight_mem hb hw hc) hp ht
  have hf : Integrable (fun z => (dbar w z * a z - dz w z * b z) * ψ z) volume :=
    (weight_error ha hb hw hc).mul_of_top_left (hp.continuous.memLp_of_hasCompactSupport ht)
  have hi : (∫ z, a z * dbar (w * ψ) z - b z * dz (w * ψ) z) = 0 := by
    rw [integral_sub (integrable_mul_dbar (ψ := w * ψ) ha (hw.mul hp) hc.mul_right)
        (integrable_mul_dz (ψ := w * ψ) hb (hw.mul hp) hc.mul_right), he, sub_self]
  simp_rw [weight_identity (a := a) (b := b) hw hp] at hi
  have hsub : Integrable (fun z => w z * a z * dbar ψ z - w z * b z * dz ψ z) volume :=
    ha'.sub hb'
  rw [integral_add hsub hf, integral_sub ha' hb'] at hi
  linear_combination hi

private theorem sum_weight {D : Set ℂ} {f : ι → ℂ → ℂ} {u : ℂ → ℂ}
    (hu : Function.support u ⊆ D)
    (hi : ∀ i, Integrable (fun z => f i z * u z) volume) :
    (∫ z, D.indicator (fun z => ∑ i, f i z) z * u z) = ∑ i, ∫ z, f i z * u z := by
  rw [← integral_finsetSum Finset.univ (f := fun i z => f i z * u z) (fun i _ => hi i)]
  apply integral_congr_ae
  filter_upwards with z
  rw [← Finset.sum_mul]
  by_cases hz : z ∈ D
  · rw [Set.indicator_of_mem hz]
  · rw [show u z = 0 from Classical.byContradiction fun h => hz (hu h), mul_zero, mul_zero]

/-- Local weak equations can be summed after multiplying by cutoffs.
Only their weights get differentiated in the error term. -/
theorem weakGlue {D : Set ℂ} {U : ι → Set ℂ} {w A B : ι → ℂ → ℂ}
    (hD : MeasurableSet D) (hw : ∀ i, ContDiff ℝ 2 (w i))
    (hc : ∀ i, HasCompactSupport (w i)) (hs : ∀ i, tsupport (w i) ⊆ U i)
    (ha : ∀ i, MemLp (A i) 2 volume) (hb : ∀ i, MemLp (B i) 2 volume)
    (he : ∀ i, ∀ ψ : ℂ → ℂ, ContDiff ℝ 2 ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ U i → (∫ z, A i z * dbar ψ z) = ∫ z, B i z * dz ψ z) :
    MemLp (glue D w A) 2 volume ∧ MemLp (glue D w B) 2 volume ∧
    Integrable (glueError D w A B) volume ∧
    ∀ ψ : ℂ → ℂ, ContDiff ℝ 2 ψ → HasCompactSupport ψ → tsupport ψ ⊆ D →
      (∫ z, glue D w A z * dbar ψ z) = (∫ z, glue D w B z * dz ψ z) -
        ∫ z, glueError D w A B z * ψ z := by
  let a := fun i z => w i z * A i z
  let b := fun i z => w i z * B i z
  let e := fun i z => dbar (w i) z * A i z - dz (w i) z * B i z
  have ma (i) : MemLp (a i) 2 volume := weight_mem (ha i) (hw i) (hc i)
  have mb (i) : MemLp (b i) 2 volume := weight_mem (hb i) (hw i) (hc i)
  have me (i) : Integrable (e i) volume := weight_error (ha i) (hb i) (hw i) (hc i)
  refine ⟨(memLp_finsetSum Finset.univ (f := a) (fun i _ => ma i)).indicator hD.nullMeasurableSet,
    (memLp_finsetSum Finset.univ (f := b) (fun i _ => mb i)).indicator hD.nullMeasurableSet,
    (integrable_finsetSum Finset.univ (f := e) (fun i _ => me i)).indicator hD, ?_⟩
  intro ψ hp ht hsub
  have hd (z : ℂ) (hz : z ∉ D) : fderiv ℝ ψ z = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hz (hsub (tsupport_fderiv_subset ℝ h)))
  have h₁ : Function.support (dbar ψ) ⊆ D := by
    intro z hz
    by_contra hn
    exact hz (by simp [dbar, hd z hn])
  have h₂ : Function.support (dz ψ) ⊆ D := by
    intro z hz
    by_contra hn
    exact hz (by simp [dz, hd z hn])
  have h₃ : Function.support ψ ⊆ D := Set.Subset.trans subset_closure hsub
  unfold glue glueError
  rw [sum_weight (f := a) h₁ (fun i => integrable_mul_dbar (ma i) hp ht),
    sum_weight (f := b) h₂ (fun i => integrable_mul_dz (mb i) hp ht),
    sum_weight (f := e) h₃
      (fun i => (me i).mul_of_top_left (hp.continuous.memLp_of_hasCompactSupport ht)),
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  exact weak_weight (ha i) (hb i) (hw i) (hc i) hp ht
    (he i (w i * ψ) ((hw i).mul hp) (hc i).mul_right ((tsupport_mul_subset_left (f := w i) (g := ψ)).trans (hs i)))

theorem glueError_eq_sub {D : Set ℂ} {w : ι → ℂ → ℂ} (hD : IsOpen D)
    (hw : ∀ i, ContDiff ℝ 2 (w i)) (hp : ∀ z ∈ D, ∑ i, w i z = 1)
    (A B : ι → ℂ → ℂ) (a b : ℂ) {z : ℂ} (hz : z ∈ D) :
    glueError D w A B z = ∑ i, (dbar (w i) z * (A i z - a) - dz (w i) z * (B i z - b)) := by
  have h : (fun y => ∑ i, w i y) =ᶠ[𝓝 z] fun _ => (1 : ℂ) :=
    Filter.eventually_of_mem (hD.mem_nhds hz) hp
  have hL := h.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_fun_sum (fun i _ => (hw i).differentiable (by norm_num) z), fderiv_const_apply] at hL
  have hL' (v : ℂ) : (∑ i, fderiv ℝ (w i) z v) = 0 := by
    rw [← sum_apply, hL]
    rfl
  have h₁ : ∑ i, dbar (w i) z = 0 := by
    simp only [dbar, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, hL',
      mul_zero, add_zero, zero_div]
  have h₂ : ∑ i, dz (w i) z = 0 := by
    simp only [dz, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, hL',
      mul_zero, sub_zero, zero_div]
  rw [glueError, indicator_of_mem hz]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h₁, h₂, zero_mul, sub_zero]

end Gluing

section Transport

open Set Filter
open scoped Topology

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {G : Type} [Group G] {ι : Type} {g : ι → ι → G}

/- Pull a finite cover back to one segment. An interval with the latest
   left endpoint meets each of its neighbors at that endpoint. -/
private theorem label_intervals {J : ι → Set ℝ} (hc : ∀ i, IsCompact (J i))
    (hv : ∀ i, (J i).OrdConnected)
    (htri : ∀ t i j k, t ∈ J i → t ∈ J j → t ∈ J k → g i j * g j k = g i k)
    (s : Finset ι) (hn : ∀ i ∈ s, (J i).Nonempty) :
    ∃ m : ι → G, ∀ i ∈ s, ∀ j ∈ s, ∀ t, t ∈ J i → t ∈ J j → m i * g i j = m j := by
  classical
  revert hn
  refine Finset.strongInductionOn s ?_
  intro s ih hn
  by_cases hs : s.Nonempty
  swap
  · exact ⟨fun _ => 1, fun i hi => (hs ⟨i, hi⟩).elim⟩
  let L := fun i => sInf (J i)
  have hl (i) (hi : i ∈ s) : L i ∈ J i := (hc i).sInf_mem (hn i hi)
  obtain ⟨k, hk, hmax⟩ := s.exists_max_image L hs
  obtain ⟨m, hm⟩ := ih (s.erase k) (Finset.erase_ssubset hk)
      (fun i hi => hn i (Finset.mem_of_mem_erase hi))
  have hub : ∃ v : G, ∀ i ∈ s.erase k, L k ∈ J i → m i * g i k = v := by
    by_cases ha : ∃ a ∈ s.erase k, L k ∈ J a
    · obtain ⟨a, ha, hat⟩ := ha
      refine ⟨m a * g a k, ?_⟩
      intro i hi hit
      rw [← hm i hi a ha (L k) hit hat, mul_assoc,
        htri (L k) i a k hit hat (hl k hk)]
    · exact ⟨1, fun i hi hit => (ha ⟨i, hi, hit⟩).elim⟩
  obtain ⟨v, hv'⟩ := hub
  let m' := fun i => if i = k then v else m i
  have hub' (i) (hi : i ∈ s) (hit : L k ∈ J i) : m' i * g i k = v := by
    by_cases h : i = k
    · subst i
      have he := htri (L k) k k k hit hit hit
      have hg : g k k = 1 := mul_left_cancel (he.trans (mul_one _).symm)
      simp [m', hg]
    · simpa [m', h] using hv' i (Finset.mem_erase.mpr ⟨h, hi⟩) hit
  have meet (i) (hi : i ∈ s) (t : ℝ) (hit : t ∈ J i) (hkt : t ∈ J k) :
      L k ∈ J i :=
    (hv i).out (hl i hi) hit ⟨hmax i hi, csInf_le (hc k).bddBelow hkt⟩
  refine ⟨m', ?_⟩
  intro i hi j hj t hit hjt
  by_cases hkt : t ∈ J k
  · have h₁ := meet i hi t hit hkt
    have h₂ := meet j hj t hjt hkt
    apply mul_right_cancel (b := g j k)
    rw [mul_assoc, htri (L k) i j k h₁ h₂ (hl k hk), hub' i hi h₁, hub' j hj h₂]
  · have hik : i ≠ k := fun h => hkt (h ▸ hit)
    have hjk : j ≠ k := fun h => hkt (h ▸ hjt)
    simpa [m', hik, hjk] using hm i (Finset.mem_erase.mpr ⟨hik, hi⟩) j
      (Finset.mem_erase.mpr ⟨hjk, hj⟩) t hit hjt

variable [Fintype ι]

private theorem unique_labels {J : ι → Set ℝ} (hc : ∀ i, IsClosed (J i))
    (hcov : ∀ t ∈ Icc (0 : ℝ) 1, ∃ i, t ∈ J i)
    {m n : ι → G}
    (hm : ∀ i j t, t ∈ J i → t ∈ J j → m i * g i j = m j)
    (hn : ∀ i j t, t ∈ J i → t ∈ J j → n i * g i j = n j)
    {i j : ι} (hi : 0 ∈ J i) (hj : 1 ∈ J j) (he : m i = n i) : m j = n j := by
  classical
  let X := ⋃ a, ⋃ (_ : m a = n a), J a
  let Y := ⋃ a, ⋃ (_ : m a ≠ n a), J a
  have hX : IsClosed X := isClosed_iUnion_of_finite fun a =>
    isClosed_iUnion_of_finite fun _ => hc a
  have hY : IsClosed Y := isClosed_iUnion_of_finite fun a =>
    isClosed_iUnion_of_finite fun _ => hc a
  have hXY : Icc (0 : ℝ) 1 ⊆ X ∪ Y := by
    intro t ht
    obtain ⟨a, ha⟩ := hcov t ht
    by_cases h : m a = n a
    · exact Or.inl (mem_iUnion₂.mpr ⟨a, h, ha⟩)
    · exact Or.inr (mem_iUnion₂.mpr ⟨a, h, ha⟩)
  by_contra hne
  obtain ⟨t, _, htx, hty⟩ := isPreconnected_closed_iff.mp isPreconnected_Icc X Y hX hY hXY
    ⟨0, left_mem_Icc.mpr zero_le_one, mem_iUnion₂.mpr ⟨i, he, hi⟩⟩
    ⟨1, right_mem_Icc.mpr zero_le_one, mem_iUnion₂.mpr ⟨j, hne, hj⟩⟩
  obtain ⟨a, ha, hat⟩ := mem_iUnion₂.mp htx
  obtain ⟨b, hb, hbt⟩ := mem_iUnion₂.mp hty
  apply hb
  rw [← hm a b t hat hbt, ← hn a b t hat hbt, ha]

private def track (C : ι → Set V) (o x : V) (i : ι) : Set ℝ :=
  Icc 0 1 ∩ AffineMap.lineMap o x ⁻¹' C i

omit [Fintype ι] in
private theorem track_compact {C : ι → Set V} (hc : ∀ i, IsClosed (C i)) (o x : V) (i : ι) :
    IsCompact (track C o x i) := by
  have hh : Continuous (AffineMap.lineMap (k := ℝ) o x) := AffineMap.lineMap_continuous
  exact isCompact_Icc.inter_right ((hc i).preimage hh)

private theorem track_stable {C : ι → Set V} (hc : ∀ i, IsClosed (C i)) (o x : V) :
    ∀ᶠ y in 𝓝 x, ∀ i j, (track C o y i ∩ track C o y j).Nonempty →
      (track C o x i ∩ track C o x j).Nonempty := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  let f := fun p : Icc (0 : ℝ) 1 × V => AffineMap.lineMap o p.2 (p.1 : ℝ)
  have hf : Continuous f := by
    unfold f
    simp only [AffineMap.lineMap_apply_module]
    fun_prop
  have hs : IsClosed (Prod.snd '' (f ⁻¹' (C i ∩ C j))) :=
    isClosedMap_snd_of_compactSpace _ (((hc i).inter (hc j)).preimage hf)
  by_cases h : x ∈ Prod.snd '' (f ⁻¹' (C i ∩ C j))
  · obtain ⟨⟨⟨t,ht⟩, y⟩, ⟨hi,hj⟩, rfl⟩ := h
    exact Eventually.of_forall fun _ _ => ⟨t, ⟨ht,hi⟩, ht,hj⟩
  · filter_upwards [hs.isOpen_compl.mem_nhds h] with y hy
    rintro ⟨t, ⟨ht, hi⟩, _, hj⟩
    exact (hy ⟨(⟨t,ht⟩, y), ⟨hi,hj⟩, rfl⟩).elim

/-- Trivialize compatible transitions on a finite closed convex cover.
Normalize along each ray from a base point. The labels at the far
endpoint are locally constant on each member of the cover. -/
theorem trivialize {U : Set V} {C : ι → Set V}
    (hu : Convex ℝ U) (hc : ∀ i, IsClosed (C i)) (hv : ∀ i, Convex ℝ (C i))
    (hcov : ∀ x ∈ U, ∃ i, x ∈ C i)
    (htri : ∀ x ∈ U, ∀ i j k, x ∈ C i → x ∈ C j → x ∈ C k → g i j * g j k = g i k) :
    ∃ m : ι → G, ∀ x ∈ U, ∀ i j, x ∈ C i → x ∈ C j → m i * g i j = m j := by
  classical
  by_cases hne : U.Nonempty
  swap
  · exact ⟨fun _ => 1, fun x hx => (hne ⟨x,hx⟩).elim⟩
  obtain ⟨o, ho⟩ := hne
  obtain ⟨a, ha⟩ := hcov o ho
  have hex (x : V) : ∃ m : ι → G, m a = 1 ∧ (x ∈ U → ∀ i j t,
      t ∈ track C o x i → t ∈ track C o x j → m i * g i j = m j) := by
    by_cases hx : x ∈ U
    swap
    · exact ⟨fun _ => 1, rfl, fun h => (hx h).elim⟩
    have hct := track_compact hc o x
    have hvt (i) : (track C o x i).OrdConnected :=
      ((convex_Icc (0 : ℝ) 1).inter ((hv i).affine_preimage (AffineMap.lineMap o x))).ordConnected
    let s := Finset.univ.filter fun i => (track C o x i).Nonempty
    obtain ⟨m, hm⟩ := label_intervals (g := g) hct hvt
      (fun t i j k hi hj hk => htri _ (hu.lineMap_mem ho hx hi.1) i j k hi.2 hj.2 hk.2)
      s (fun _ hi => (Finset.mem_filter.mp hi).2)
    refine ⟨fun i => (m a)⁻¹ * m i, inv_mul_cancel _, ?_⟩
    intro _ i j t hi hj
    rw [mul_assoc, hm i (by simp [s, show (track C o x i).Nonempty from ⟨t,hi⟩])
      j (by simp [s, show (track C o x j).Nonempty from ⟨t,hj⟩]) t hi hj]
  choose M hM hrel using hex
  have hconst (i) {x y} (hx : x ∈ U ∩ C i) (hy : y ∈ U ∩ C i) : M x i = M y i := by
    refine (hu.inter (hv i)).isPreconnected.induction₂ (fun x y => M x i = M y i)
      ?_ (fun _ _ _ _ _ _ => Eq.trans) (fun _ _ _ _ => Eq.symm) hx hy
    intro u hu'
    filter_upwards [(track_stable hc o u).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with v hstab hv'
    refine unique_labels (g := g) (J := track C o v)
      (fun j => (track_compact hc o v j).isClosed) ?_ ?_ (hrel v hv'.1)
      (i := a) (j := i) ?_ ?_ ((hM u).trans (hM v).symm)
    · intro t ht
      obtain ⟨j, hj⟩ := hcov _ (hu.lineMap_mem ho hv'.1 ht)
      exact ⟨j,ht,hj⟩
    · intro j k t hj hk
      obtain ⟨s, hs, hs'⟩ := hstab j k ⟨t,hj,hk⟩
      exact hrel u hu'.1 j k s hs hs'
    · exact ⟨left_mem_Icc.mpr zero_le_one, by simpa using ha⟩
    · exact ⟨right_mem_Icc.mpr zero_le_one, by simpa using hv'.2⟩
  have hz (i) : ∃ v, ∀ x ∈ U ∩ C i, v = M x i := by
    by_cases h : (U ∩ C i).Nonempty
    · obtain ⟨x, hx⟩ := h
      exact ⟨M x i, fun _ hy => hconst i hx hy⟩
    · exact ⟨1, fun x hx => (h ⟨x,hx⟩).elim⟩
  choose m hm using hz
  refine ⟨m, ?_⟩
  intro x hx i j hi hj
  rw [hm i x ⟨hx,hi⟩, hm j x ⟨hx,hj⟩]
  exact hrel x hx i j 1 ⟨right_mem_Icc.mpr zero_le_one, by simpa using hi⟩
    ⟨right_mem_Icc.mpr zero_le_one, by simpa using hj⟩

end Transport

/-- Changes between two equilateral frames. -/
def Rigid : Subgroup (Equiv.Perm ℂ) where
  carrier := {g | ∃ u v : ℂ, u ^ 6 = 1 ∧ ∀ z, g z = u * z + v}
  one_mem' := by
    exact ⟨1, 0, by simp, fun z => by simp⟩
  mul_mem' := by
    rintro g h ⟨u, v, hu, hg⟩ ⟨s, t, hs, hh⟩
    refine ⟨u*s, u*t + v, by rw [mul_pow, hu, hs, one_mul], ?_⟩
    intro z
    rw [Equiv.Perm.mul_apply, hg, hh]
    ring
  inv_mem' := by
    rintro g ⟨u, v, hu, hg⟩
    have hn : u ≠ 0 := fun he => by simp [he] at hu
    refine ⟨u⁻¹, -(u⁻¹ * v), by rw [inv_pow, hu, inv_one], ?_⟩
    intro z
    have h : z = u * (g⁻¹ z) + v := (g.apply_symm_apply z).symm.trans (hg _)
    calc
      _ = u⁻¹ * (u * (g⁻¹ z) + v) + -(u⁻¹ * v) := by
        rw [mul_add, inv_mul_cancel_left₀ hn, add_neg_cancel_right]
      _ = _ := by rw [← h]

theorem rigid_spec (g : Rigid) :
    ∃ u v : ℂ, u^6 = 1 ∧ ‖u‖ = 1 ∧ ∀ z, g.val z = u*z+v := by
  obtain ⟨u, v, hu, hg⟩ := g.property
  refine ⟨u, v, hu, ?_, hg⟩
  apply (pow_left_inj₀ (norm_nonneg u) zero_le_one (by norm_num : (6 : ℕ) ≠ 0)).mp
  rw [← norm_pow, hu, norm_one, one_pow]

theorem rigid_exists {u : ℂ} (hu : u^6 = 1) (v : ℂ) :
    ∃ g : Rigid, ∀ z, g.val z = u*z+v := by
  have hn : u ≠ 0 := fun he => by simp [he] at hu
  let g : Equiv.Perm ℂ := {
    toFun := fun z => u * z + v
    invFun := fun z => u⁻¹ * (z - v)
    left_inv := fun z => by simp [inv_mul_cancel_left₀ hn]
    right_inv := fun z => by simp [mul_inv_cancel_left₀ hn] }
  exact ⟨⟨g, u, v, hu, fun _ => rfl⟩, fun _ => rfl⟩

theorem rigid_ext {g h : Rigid} {z w : ℂ} (hne : z ≠ w)
    (hz : g.val z = h.val z) (hw : g.val w = h.val w) : g = h := by
  obtain ⟨u, v, _, _, hg⟩ := rigid_spec g
  obtain ⟨s, t, _, _, hh⟩ := rigid_spec h
  rw [hg, hh] at hz hw
  have he : u = s := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hne)
    linear_combination hz - hw
  subst s
  have ev : v = t := add_left_cancel hz
  apply Subtype.ext
  apply Equiv.ext
  intro x
  rw [hg, hh, ev]

section MetricCoefficients

private theorem coeff_sum (x y : ℂ) :
    2 * (‖(x - I * y) / 2‖ ^ 2 + ‖(x + I * y) / 2‖ ^ 2) = ‖x‖^2 + ‖y‖^2 := by
  rw [norm_div, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num, div_pow, div_pow]
  simp [Complex.sq_norm, Complex.normSq_apply]
  ring

private theorem coeff_diff (x y : ℂ) :
    ‖(x - I * y) / 2‖ ^ 2 - ‖(x + I * y) / 2‖ ^ 2 = x.re * y.im - x.im * y.re := by
  rw [norm_div, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num, div_pow, div_pow]
  simp [Complex.sq_norm, Complex.normSq_apply]
  ring

private theorem coeff_product (x y : ℂ) :
    64 * (‖(x - I * y) / 2‖ ^ 2 * ‖(x + I * y) / 2‖ ^ 2) =
      4 * (‖x‖^2 - ‖y‖^2)^2 + (‖x+y‖^2 - ‖x-y‖^2)^2 := by
  rw [norm_div, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num, div_pow, div_pow]
  simp [Complex.sq_norm, Complex.normSq_apply]
  ring

private theorem coeff_estimate {P Q a δ : ℝ} (ha : 1 ≤ a) (hδ : 0 ≤ δ)
    (hp : 0 ≤ P) (ho : 0 ≤ P^2-Q^2)
    (hs : (P^2+Q^2-a^2)^2 ≤ δ) (hd : P^2*Q^2 ≤ δ/2) :
    (P-a)^2 + Q^2 ≤ 5 * δ := by
  have h₁ := le_mul_of_one_le_right (sq_nonneg (P-a))
    (one_le_pow₀ (show 1 ≤ P+a by linarith) (n := 2))
  have h₂ := le_mul_of_one_le_right (sq_nonneg Q) (one_le_pow₀ ha (n := 2))
  have h₃ := mul_nonneg ho (sq_nonneg Q)
  linarith only [hδ, h₁, h₂, h₃, hs, hd, sq_nonneg (P^2+Q^2-a^2 + Q^2)]

/-- Four directions control both coefficients of an orientation-preserving differential. -/
theorem wirtinger_metric (f : ℂ → ℂ) (z : ℂ) {a δ : ℝ}
    (ha : 1 ≤ a) (hδ : 0 ≤ δ)
    (ho : 0 ≤ (fderiv ℝ f z 1).re * (fderiv ℝ f z I).im -
      (fderiv ℝ f z 1).im * (fderiv ℝ f z I).re)
    (he : ∀ v : ℂ, |‖fderiv ℝ f z v‖^2 - a^2 * ‖v‖^2|^2 ≤ δ * (‖v‖^2)^2) :
    (‖dz f z‖-a)^2 + ‖dbar f z‖^2 ≤ 5*δ := by
  have h₁ := he 1
  have h₂ := he I
  have h₃ := he (1 + I)
  have h₄ := he (1 - I)
  simp only [sq_abs, norm_one, norm_I, one_pow, mul_one] at h₁ h₂
  rw [sq_abs, map_add, show ‖(1 : ℂ)+I‖^2 = 2 by norm_num [Complex.sq_norm, normSq_apply]] at h₃
  rw [sq_abs, map_sub, show ‖(1 : ℂ)-I‖^2 = 2 by norm_num [Complex.sq_norm, normSq_apply]] at h₄
  let x := fderiv ℝ f z 1
  let y := fderiv ℝ f z I
  unfold dz dbar
  apply coeff_estimate ha hδ (norm_nonneg _)
  · rw [coeff_diff]
    exact ho
  · rw [show ‖(x - I*y)/2‖^2 + ‖(x + I*y)/2‖^2 = (‖x‖^2 + ‖y‖^2)/2 by
      linarith only [coeff_sum x y]]
    linarith only [h₁, h₂, sq_nonneg (‖x‖^2 - ‖y‖^2)]
  · have hxy : (‖x‖^2 - ‖y‖^2)^2 ≤ 4*δ := by
      linarith only [h₁, h₂, sq_nonneg (‖x‖^2 + ‖y‖^2 - 2*a^2)]
    have hpm : (‖x+y‖^2 - ‖x-y‖^2)^2 ≤ 16*δ := by
      linarith only [h₃, h₄, sq_nonneg (‖x+y‖^2 + ‖x-y‖^2 - 4*a^2)]
    linarith only [coeff_product x y, hxy, hpm]

theorem wirtinger_bound (f : ℂ → ℂ) (z : ℂ) {K : ℝ}
    (he : ∀ v : ℂ, ‖fderiv ℝ f z v‖^2 ≤ K * ‖v‖^2) :
    ‖dz f z‖ ≤ K+1 ∧ ‖dbar f z‖ ≤ K+1 := by
  have h₁ := he 1
  have h₂ := he I
  simp only [norm_one, norm_I, one_pow, mul_one] at h₁ h₂
  have h : 2 * (‖dz f z‖^2 + ‖dbar f z‖^2) =
      ‖fderiv ℝ f z 1‖^2 + ‖fderiv ℝ f z I‖^2 := coeff_sum _ _
  constructor
  · linarith only [h, h₁, h₂, sq_nonneg (‖dz f z‖ - 1/2), sq_nonneg ‖dbar f z‖]
  · linarith only [h, h₁, h₂, sq_nonneg (‖dbar f z‖ - 1/2), sq_nonneg ‖dz f z‖]

end MetricCoefficients

end GeoCD
