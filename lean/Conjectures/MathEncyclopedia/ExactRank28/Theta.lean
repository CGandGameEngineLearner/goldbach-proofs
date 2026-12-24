import Mathlib
import Conjectures.MathEncyclopedia.ExactRank28.Mellin
import Conjectures.MathEncyclopedia.ExactRank28.Poisson
import Conjectures.MathEncyclopedia.ExactRank28.Foundations

/-
SPDX-License-Identifier: Apache-2.0
Port for Lean4 v4.36.0. Changes include module layout, explicit types and replacement proofs.
Copyright 2026 Touko Ursin and upstream contributors.
Source ToukoUrsin/elkies-rank-28 735c85d71cfe76cd33e8e3d6c03b0d310c110da8,
including MichaelStollBayreuth/EllipticCurves and the Bach class group library.
AxiomMath/DedekindZetaZeroFree 15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4.
Project reference lsernau/abc-lean 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
Distributed AS IS without warranties or conditions of any kind.
See the entry file for notices and license.
-/

-- DedekindZetaZeroFree.Theta.Unfolding.MixedConeMellin
section
noncomputable section

open NumberField NumberField.InfinitePlace MeasureTheory
open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
open DedekindZetaZeroFree.Theta
open scoped nonZeroDivisors

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

variable (K : Type*) [Field K] [NumberField K]

def mixedConeRadialKernel (x : K) (s : ℂ) (y : realSpace K) : ℂ :=
  (mixedRadialJacobian K y : ℂ) * mixedMellinGaussian K x s (expMapBasis y)

private theorem mixedCone_expMapBasis_image_univ :
    expMapBasis '' (Set.univ : Set (realSpace K)) =
      Set.univ.pi (fun _ : InfinitePlace K ↦ Set.Ioi (0 : ℝ)) := by
  ext q
  constructor
  · rintro ⟨x, -, rfl⟩
    exact Set.mem_univ_pi.mpr fun w ↦ expMapBasis_pos x w
  · intro hq
    have htarget : q ∈ expMapBasis.target := hq
    exact ⟨expMapBasis.symm q, Set.mem_univ _, expMapBasis.right_inv htarget⟩

private theorem mixedCone_pi_restrict :
    Measure.pi (fun _ : InfinitePlace K ↦ (volume : Measure ℝ).restrict (Set.Ioi 0)) =
      (volume : Measure (realSpace K)).restrict
        (Set.univ.pi (fun _ : InfinitePlace K ↦ Set.Ioi (0 : ℝ))) := by
  rw [← Measure.restrict_pi_pi, ← MeasureTheory.volume_pi]

theorem integral_mixedConeRadialKernel (x : K) (s : ℂ) :
    (∫ y : realSpace K, mixedConeRadialKernel K x s y) =
      ∫ q : realSpace K, mixedMellinGaussian K x s q
        ∂Measure.pi (fun _ : InfinitePlace K ↦
          (volume : Measure ℝ).restrict (Set.Ioi 0)) := by
  rw [mixedCone_pi_restrict, ← mixedCone_expMapBasis_image_univ]
  symm
  convert setIntegral_expMapBasis_image (K := K) MeasurableSet.univ
    (mixedMellinGaussian K x s) using 1
  simp only [MeasureTheory.setIntegral_univ, mixedConeRadialKernel,
    mixedRadialJacobian, smul_eq_mul, Complex.real_smul,
    mul_comm (b := (Module.finrank ℚ K : ℝ))]

theorem integrable_mixedConeRadialKernel {x : K} (hx : x ≠ 0)
    {s : ℂ} (hs : 0 < s.re) : Integrable (mixedConeRadialKernel K x s) := by
  have h := integrable_mixedMellinGaussian K x hx s hs
  rw [mixedCone_pi_restrict, ← mixedCone_expMapBasis_image_univ] at h
  have h' := (integrableOn_expMapBasis_image_iff (K := K) MeasurableSet.univ
    (mixedMellinGaussian K x s)).mp h
  change Integrable (fun y ↦ (mixedRadialJacobian K y : ℂ) *
    mixedMellinGaussian K x s (expMapBasis y))
  simpa only [integrableOn_univ, mixedConeRadialKernel, mixedRadialJacobian,
    smul_eq_mul, Complex.real_smul, mul_comm (b := (Module.finrank ℚ K : ℝ))] using h'

theorem integral_norm_mixedConeRadialKernel (x : K) (s : ℂ) :
    (∫ y : realSpace K, ‖mixedConeRadialKernel K x s y‖) =
      ∫ q : realSpace K, ‖mixedMellinGaussian K x s q‖
        ∂Measure.pi (fun _ : InfinitePlace K ↦
          (volume : Measure ℝ).restrict (Set.Ioi 0)) := by
  classical
  rw [mixedCone_pi_restrict, ← mixedCone_expMapBasis_image_univ]
  symm
  convert setIntegral_expMapBasis_image (K := K) MeasurableSet.univ
    (fun q ↦ ‖mixedMellinGaussian K x s q‖) using 1
  simp only [setIntegral_univ]
  apply integral_congr_ae
  filter_upwards with y
  have hprod : 0 < ∏ v : {v : InfinitePlace K // IsComplex v}, expMapBasis y v.1 :=
    Finset.prod_pos fun _ _ ↦ expMapBasis_pos _ _
  have hreg := Units.regulator_pos K
  have hpos : 0 ≤ mixedRadialJacobian K y := by
    unfold mixedRadialJacobian
    positivity
  rw [mixedConeRadialKernel, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hpos]
  simp only [smul_eq_mul, mixedRadialJacobian,
    mul_comm (b := (Module.finrank ℚ K : ℝ))]

theorem mixedConeRadialKernel_add_unitCoordinateShift
    (x : K) (s : ℂ) (y : realSpace K) (z : unitShiftIndex K) :
    mixedConeRadialKernel K x s (y + unitCoordinateShift z) =
      mixedConeRadialKernel K
        (((fundamentalUnitForShift z : (𝓞 K)ˣ) : K) * x) s y := by
  simp only [mixedConeRadialKernel, mixedRadialJacobian_mul_mixedMellinGaussian]
  have hrad : (y + unitCoordinateShift z) Units.dirichletUnitTheorem.w₀ =
      y Units.dirichletUnitTheorem.w₀ := by
    simp [unitCoordinateShift]
  rw [hrad, expMapBasis_add_unitCoordinateShift, mixedGaussian_mul_unit]
  rfl

theorem hasSum_integral_norm_mixedConeRadialKernel_unitSlab
    (J : (Ideal (𝓞 K))⁰) (a : idealSet K J)
    {s : ℂ} (hs : 0 < s.re) :
    HasSum (fun z : unitShiftIndex K ↦
      ∫ y in unitFundamentalParamSet K,
        ‖mixedConeRadialKernel K
          (((fundamentalUnitForShift z : (𝓞 K)ˣ) : K) * idealSetElement K J a) s y‖)
      (∫ y : realSpace K, ‖mixedConeRadialKernel K (idealSetElement K J a) s y‖) := by
  classical
  let f : realSpace K → ℝ := fun y ↦
    ‖mixedConeRadialKernel K (idealSetElement K J a) s y‖
  have hf : Integrable f :=
    (integrable_mixedConeRadialKernel K (idealSetElement_ne_zero K J a) hs).norm
  have hp := hasSum_integral_iUnion (f := f)
    (fun z : unitShiftIndex K ↦ measurableSet_unitFundamentalTranslate z)
    pairwise_disjoint_unitFundamentalTranslate (by
      rw [iUnion_unitFundamentalTranslate]
      simpa only [integrableOn_univ] using hf)
  have hp' : HasSum (fun z : unitShiftIndex K ↦
      ∫ y in unitFundamentalTranslate z, f y) (∫ y, f y) := by
    simpa only [iUnion_unitFundamentalTranslate, setIntegral_univ] using hp
  refine hp'.congr_fun fun z ↦ ?_
  rw [setIntegral_unitFundamentalTranslate f z]
  apply setIntegral_congr_fun measurableSet_unitFundamentalParamSet
  intro y _
  exact congrArg norm (mixedConeRadialKernel_add_unitCoordinateShift K
    (idealSetElement K J a) s y z).symm

theorem summable_prod_integral_norm_mixedConeRadialKernel_unitSlab
    (J : (Ideal (𝓞 K))⁰) {s : ℂ} (hs : 1 < s.re) :
    Summable (fun p : idealSet K J × unitShiftIndex K ↦
      ∫ y in unitFundamentalParamSet K,
        ‖mixedConeRadialKernel K
          (((fundamentalUnitForShift p.2 : (𝓞 K)ˣ) : K) * idealSetElement K J p.1) s y‖) := by
  classical
  apply (summable_prod_of_nonneg fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _).mpr
  constructor
  · intro a
    exact (hasSum_integral_norm_mixedConeRadialKernel_unitSlab K J a
      (lt_trans zero_lt_one hs)).summable
  · refine (summable_integral_norm_mixedMellinGaussian_idealSet K J hs).congr fun a ↦ ?_
    rw [(hasSum_integral_norm_mixedConeRadialKernel_unitSlab K J a
      (lt_trans zero_lt_one hs)).tsum_eq, integral_norm_mixedConeRadialKernel]

theorem integral_mixedConeRadialKernel_eq_tsum_unitSlab
    {x : K} (hx : x ≠ 0) {s : ℂ} (hs : 0 < s.re) :
    (∫ y : realSpace K, mixedConeRadialKernel K x s y) =
      ∑' z : unitShiftIndex K, ∫ y in unitFundamentalParamSet K,
        mixedConeRadialKernel K (((fundamentalUnitForShift z : (𝓞 K)ˣ) : K) * x) s y := by
  rw [integral_eq_tsum_setIntegral_add_unitCoordinateShift _
    (integrable_mixedConeRadialKernel K hx hs)]
  apply tsum_congr
  intro z
  apply setIntegral_congr_fun measurableSet_unitFundamentalParamSet
  intro y _
  exact mixedConeRadialKernel_add_unitCoordinateShift K x s y z

open Classical in
noncomputable def coneIdealElementShapeMap
    (J : (Ideal (𝓞 K))⁰)
    (q : InfinitePlace K → ℝ) (hq : ∀ w, q w ≠ 0)
    (x : ↥(J : Ideal (𝓞 K))) :
    shapeIdealLattice K (FractionalIdeal.mk0 K J) q hq :=
  ⟨traceRadialScale K q hq
      (traceEmbedding K (((x : 𝓞 K) : K))),
      (traceRadialScale_traceEmbedding_mem_shapeIdealLattice
        K (FractionalIdeal.mk0 K J) q hq _).2 (by
          rw [FractionalIdeal.coe_mk0, FractionalIdeal.mem_coeIdeal]
          exact ⟨x, x.prop, rfl⟩)⟩

theorem coneIdealElementShapeMap_bijective
    (J : (Ideal (𝓞 K))⁰)
    (q : InfinitePlace K → ℝ) (hq : ∀ w, q w ≠ 0) :
    Function.Bijective (coneIdealElementShapeMap K J q hq) := by
  constructor
  · intro x y hxy
    have htrace :
        traceEmbedding K (((x : 𝓞 K) : K)) =
          traceEmbedding K (((y : 𝓞 K) : K)) :=
      (traceRadialScale K q hq).injective (congrArg Subtype.val hxy)
    apply Subtype.ext
    apply RingOfIntegers.coe_injective
    apply mixedEmbedding_injective K
    simpa [traceEmbedding] using congrArg (traceToMixed K) htrace
  · intro v
    have hv :
        (traceRadialScale K q hq).symm (v : mixedEmbedding.euclidean.mixedSpace K) ∈
          traceIdealLattice K (FractionalIdeal.mk0 K J) :=
      v.prop
    obtain ⟨x, hx, hxv⟩ :=
      exists_traceEmbedding_eq_of_mem_traceIdealLattice
        K (FractionalIdeal.mk0 K J) hv
    rw [FractionalIdeal.coe_mk0, FractionalIdeal.mem_coeIdeal] at hx
    obtain ⟨y, hy, hyx⟩ := hx
    refine ⟨⟨y, hy⟩, Subtype.ext ?_⟩
    change traceRadialScale K q hq (traceEmbedding K ((y : 𝓞 K) : K)) = v
    simp_all

noncomputable def coneIdealElementShapeEquiv
    (J : (Ideal (𝓞 K))⁰)
    (q : InfinitePlace K → ℝ) (hq : ∀ w, q w ≠ 0) :
    ↥(J : Ideal (𝓞 K)) ≃
      shapeIdealLattice K (FractionalIdeal.mk0 K J) q hq :=
  Equiv.ofBijective (coneIdealElementShapeMap K J q hq)
    (coneIdealElementShapeMap_bijective K J q hq)

@[simp]
theorem coneIdealElementShapeEquiv_coe
    (J : (Ideal (𝓞 K))⁰)
    (q : InfinitePlace K → ℝ) (hq : ∀ w, q w ≠ 0)
    (x : ↥(J : Ideal (𝓞 K))) :
    ((coneIdealElementShapeEquiv K J q hq x :
        shapeIdealLattice K (FractionalIdeal.mk0 K J) q hq) :
      mixedEmbedding.euclidean.mixedSpace K) =
      traceRadialScale K q hq
        (traceEmbedding K (((x : 𝓞 K) : K))) :=
  by rfl

open Classical in
def coneNonzeroEquivSingletonCompl
    (J : (Ideal (𝓞 K))⁰) :
    nonzeroIdealElement K J ≃
      {x : ↥(J : Ideal (𝓞 K)) // x ∉ ({0} : Finset ↥(J : Ideal (𝓞 K)))} where
  toFun x :=
    ⟨⟨x.1, x.2.1⟩, by
      simp only [Finset.mem_singleton]
      intro hx
      exact x.2.2 (congrArg Subtype.val hx)⟩
  invFun x :=
    ⟨x.1.1, x.1.2, by
      intro hx
      apply x.2
      simp_all⟩
  left_inv x := by
    simp
  right_inv x := by
    apply Subtype.ext
    simp

private theorem coneTheta_eq_one_add_nonzero
    (J : (Ideal (𝓞 K))⁰) (q : InfinitePlace K → ℝ) (hq : ∀ w, q w ≠ 0) :
    fractionalShapeIdealTheta K (FractionalIdeal.mk0 K J) q hq =
      1 + ∑' x : nonzeroIdealElement K J, mixedGaussian K (((x : 𝓞 K) : K)) q := by
  classical
  let f : ↥(J : Ideal (𝓞 K)) → ℂ := fun x ↦ mixedGaussian K (((x : 𝓞 K) : K)) q
  have hsL := summable_latticeTheta
    (shapeIdealLattice K (FractionalIdeal.mk0 K J) q hq) Real.pi_pos
  have hs : Summable f := by
    have h := (Equiv.summable_iff (coneIdealElementShapeEquiv K J q hq)).mpr hsL
    exact h.congr fun x ↦ by
      dsimp only [Function.comp_apply, f]
      rw [coneIdealElementShapeEquiv_coe, ← mixedGaussian_eq_latticeGaussian]
  have heq : fractionalShapeIdealTheta K (FractionalIdeal.mk0 K J) q hq = ∑' x, f x := by
    rw [fractionalShapeIdealTheta, latticeTheta,
      ← (coneIdealElementShapeEquiv K J q hq).tsum_eq]
    apply tsum_congr
    intro x
    rw [coneIdealElementShapeEquiv_coe, ← mixedGaussian_eq_latticeGaussian]
  rw [heq, ← hs.sum_add_tsum_subtype_compl ({0} : Finset ↥(J : Ideal (𝓞 K)))]
  simp only [Finset.sum_singleton]
  have hz : f 0 = 1 := by simp [f, mixedGaussian]
  rw [hz, ← (coneNonzeroEquivSingletonCompl K J).tsum_eq]
  rfl

private theorem coneRadialConstant_ne_zero :
    ((((2 : ℝ)⁻¹ ^ nrComplexPlaces K * (Module.finrank ℚ K : ℝ) *
      Units.regulator K) : ℝ) : ℂ) ≠ 0 := by
  apply Complex.ofReal_ne_zero.mpr
  have hn : 0 < (Module.finrank ℚ K : ℝ) := by exact_mod_cast Module.finrank_pos
  exact (mul_pos (mul_pos (by positivity) hn) (Units.regulator_pos K)).ne'

private theorem cone_tsum_radialKernel
    (J : (Ideal (𝓞 K))⁰) (s : ℂ) (y : realSpace K) :
    (∑' x : nonzeroIdealElement K J, mixedConeRadialKernel K (((x : 𝓞 K) : K)) s y) =
      (((2 : ℝ)⁻¹ ^ nrComplexPlaces K * (Module.finrank ℚ K : ℝ) *
        Units.regulator K : ℝ) : ℂ) *
      (Complex.exp ((Module.finrank ℚ K : ℂ) * s *
        (y Units.dirichletUnitTheorem.w₀ : ℂ)) *
      (fractionalShapeIdealTheta K (FractionalIdeal.mk0 K J) (expMapBasis y)
        (fun w ↦ ne_of_gt (expMapBasis_pos _ w)) - 1)) := by
  rw [coneTheta_eq_one_add_nonzero]
  simp only [add_sub_cancel_left]
  rw [← mul_assoc, ← tsum_mul_left]
  apply tsum_congr
  intro x
  exact mixedRadialJacobian_mul_mixedMellinGaussian K y (((x : 𝓞 K) : K)) s

private theorem cone_summable_integral_norm
    (J : (Ideal (𝓞 K))⁰) {s : ℂ} (hs : 1 < s.re) :
    Summable (fun x : nonzeroIdealElement K J ↦ ∫ y in unitFundamentalParamSet K,
      ‖mixedConeRadialKernel K (((x : 𝓞 K) : K)) s y‖) := by
  rw [← (idealElementMulDecompositionEquiv K J).summable_iff]
  convert summable_prod_integral_norm_mixedConeRadialKernel_unitSlab K J hs using 1
  funext p
  apply setIntegral_congr_fun measurableSet_unitFundamentalParamSet
  intro y _
  rw [idealElementMulDecompositionEquiv_coe]

private theorem cone_integrable_tsum {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} [Countable ι] {F : ι → α → ℂ}
    (hF_int : ∀ i, Integrable (F i) μ)
    (hF_sum : Summable fun i ↦ ∫ a, ‖F i a‖ ∂μ) :
    Integrable (fun a ↦ ∑' i, F i a) μ := by
  let G : ι → α →₁[μ] ℂ := fun i ↦ (hF_int i).toL1 (F i)
  have hnorm (i : ι) : ‖G i‖ = ∫ a, ‖F i a‖ ∂μ := by
    rw [show G i = (hF_int i).toL1 (F i) by rfl,
      Integrable.norm_toL1, integral_norm_eq_lintegral_enorm
        (hF_int i).aestronglyMeasurable]
    simp only [edist_zero_right]
  have hG_norm : Summable fun i ↦ ‖G i‖ := hF_sum.congr fun i ↦ (hnorm i).symm
  have hG_enorm : ∑' i, ‖G i‖ₑ ≠ ⊤ := tsum_enorm_ne_top_iff_summable_norm.mpr hG_norm
  have hcoe : (⇑(∑' i, G i) : α → ℂ) =ᵐ[μ] fun a ↦ ∑' i, F i a := by
    filter_upwards [Lp.coeFn_tsum hG_enorm,
      ae_all_iff.mpr (fun i ↦ (hF_int i).coeFn_toL1)] with a hsum hterm
    exact hsum.trans (tsum_congr fun i ↦ hterm i)
  exact (L1.integrable_coeFn (∑' i, G i)).congr hcoe

theorem integrableOn_fractionalShapeIdealTheta_logMellin
    (J : (Ideal (𝓞 K))⁰) {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn
      (fun y : realSpace K ↦
        Complex.exp ((Module.finrank ℚ K : ℂ) * s *
          (y Units.dirichletUnitTheorem.w₀ : ℂ)) *
          (fractionalShapeIdealTheta K (FractionalIdeal.mk0 K J)
            (expMapBasis y) (fun w ↦ ne_of_gt (expMapBasis_pos _ w)) - 1))
      (unitFundamentalParamSet K) := by
  classical
  letI := countable_nonzeroIdealElement K J
  have hi (x : nonzeroIdealElement K J) : IntegrableOn
      (mixedConeRadialKernel K (((x : 𝓞 K) : K)) s) (unitFundamentalParamSet K) :=
    (integrable_mixedConeRadialKernel K (RingOfIntegers.coe_ne_zero_iff.mpr x.prop.2)
      (lt_trans zero_lt_one hs)).integrableOn
  have ht := cone_integrable_tsum hi (cone_summable_integral_norm K J hs)
  have hscaled := ht.const_mul (
    ((((2 : ℝ)⁻¹ ^ nrComplexPlaces K * (Module.finrank ℚ K : ℝ) *
      Units.regulator K) : ℝ) : ℂ)⁻¹)
  apply IntegrableOn.congr_fun hscaled _ measurableSet_unitFundamentalParamSet
  intro y _
  dsimp only
  rw [cone_tsum_radialKernel, ← mul_assoc, inv_mul_cancel₀ (coneRadialConstant_ne_zero K), one_mul]

private theorem cone_integral_tsum_radialKernel
    (J : (Ideal (𝓞 K))⁰) {s : ℂ} (hs : 1 < s.re) :
    (∫ y in unitFundamentalParamSet K,
      ∑' x : nonzeroIdealElement K J, mixedConeRadialKernel K (((x : 𝓞 K) : K)) s y) =
      ((1 / 2 : ℂ) ^ nrRealPlaces K * (1 / 4 : ℂ) ^ nrComplexPlaces K *
        Complex.Gammaℝ s ^ nrRealPlaces K * Complex.Gammaℂ s ^ nrComplexPlaces K) *
          fundamentalConeZeta K J s := by
  classical
  letI := countable_nonzeroIdealElement K J
  letI := countable_idealSet K J
  have hi (x : nonzeroIdealElement K J) : IntegrableOn
      (mixedConeRadialKernel K (((x : 𝓞 K) : K)) s) (unitFundamentalParamSet K) :=
    (integrable_mixedConeRadialKernel K (RingOfIntegers.coe_ne_zero_iff.mpr x.prop.2)
      (lt_trans zero_lt_one hs)).integrableOn
  rw [← integral_tsum_of_summable_integral_norm hi (cone_summable_integral_norm K J hs),
    ← (idealElementMulDecompositionEquiv K J).tsum_eq]
  have hp : Summable (fun p : idealSet K J × unitShiftIndex K ↦
      ∫ y in unitFundamentalParamSet K,
        mixedConeRadialKernel K
          (((fundamentalUnitForShift p.2 : (𝓞 K)ˣ) : K) * idealSetElement K J p.1) s y) := by
    apply Summable.of_norm_bounded
      (summable_prod_integral_norm_mixedConeRadialKernel_unitSlab K J hs)
    intro p
    exact norm_integral_le_integral_norm _
  have hrewrite : (fun p : idealSet K J × unitShiftIndex K ↦
    ∫ y in unitFundamentalParamSet K,
      mixedConeRadialKernel K (((idealElementMulDecompositionEquiv K J p : 𝓞 K) : K)) s y) =
    (fun p : idealSet K J × unitShiftIndex K ↦
    ∫ y in unitFundamentalParamSet K,
      mixedConeRadialKernel K
        (((fundamentalUnitForShift p.2 : (𝓞 K)ˣ) : K) * idealSetElement K J p.1) s y) := by
    funext p
    apply setIntegral_congr_fun measurableSet_unitFundamentalParamSet
    intro y _
    rw [idealElementMulDecompositionEquiv_coe]
  rw [hrewrite, hp.tsum_prod]
  have hin : (fun a : idealSet K J ↦ ∑' z : unitShiftIndex K,
      ∫ y in unitFundamentalParamSet K,
        mixedConeRadialKernel K
          (((fundamentalUnitForShift z : (𝓞 K)ˣ) : K) * idealSetElement K J a) s y) =
      (fun a : idealSet K J ↦ ∫ q : realSpace K,
        mixedMellinGaussian K (idealSetElement K J a) s q
        ∂Measure.pi (fun _ : InfinitePlace K ↦
          (volume : Measure ℝ).restrict (Set.Ioi 0))) := by
    funext a
    rw [← integral_mixedConeRadialKernel_eq_tsum_unitSlab K
      (idealSetElement_ne_zero K J a) (lt_trans zero_lt_one hs),
      integral_mixedConeRadialKernel]
  rw [hin]
  exact (hasSum_integral_mixedMellinGaussian_idealSet K J hs).tsum_eq

private theorem cone_normalizingCoefficient :
    ((((2 : ℝ)⁻¹ ^ nrComplexPlaces K * (Module.finrank ℚ K : ℝ) *
      Units.regulator K) : ℝ) : ℂ)⁻¹ *
      ((1 / 2 : ℂ) ^ nrRealPlaces K * (1 / 4 : ℂ) ^ nrComplexPlaces K) =
    (2 : ℂ) ^ (-(↑(nrRealPlaces K + nrComplexPlaces K) : ℤ)) /
      ((Module.finrank ℚ K : ℂ) * (Units.regulator K : ℂ)) := by
  push_cast
  rw [zpow_neg, zpow_add₀ (by norm_num : (2 : ℂ) ≠ 0)]
  simp only [zpow_natCast]
  have hfour : (1 / 4 : ℂ) = (2 : ℂ)⁻¹ ^ 2 := by norm_num
  rw [hfour, one_div, inv_pow, ← pow_mul, Nat.mul_comm 2, pow_mul]
  simp only [mul_inv_rev, inv_inv, inv_pow]
  field_simp
  <;> ring

theorem setIntegral_fractionalShapeIdealTheta_logMellin
    (J : (Ideal (𝓞 K))⁰) {s : ℂ} (hs : 1 < s.re) :
    (∫ y : realSpace K in unitFundamentalParamSet K,
      Complex.exp ((Module.finrank ℚ K : ℂ) * s *
        (y Units.dirichletUnitTheorem.w₀ : ℂ)) *
        (fractionalShapeIdealTheta K (FractionalIdeal.mk0 K J)
          (expMapBasis y) (fun w ↦ ne_of_gt (expMapBasis_pos _ w)) - 1)) =
      (2 : ℂ) ^ (-(↑(nrRealPlaces K + nrComplexPlaces K) : ℤ)) /
        ((Module.finrank ℚ K : ℂ) * (Units.regulator K : ℂ)) *
        Complex.Gammaℝ s ^ nrRealPlaces K *
        Complex.Gammaℂ s ^ nrComplexPlaces K *
        fundamentalConeZeta K J s := by
  have hi := cone_integral_tsum_radialKernel K J hs
  simp_rw [cone_tsum_radialKernel] at hi
  rw [integral_const_mul] at hi
  have hi' := congrArg
    (fun z : ℂ ↦
      ((((2 : ℝ)⁻¹ ^ nrComplexPlaces K * (Module.finrank ℚ K : ℝ) *
        Units.regulator K) : ℝ) : ℂ)⁻¹ * z) hi
  rw [← mul_assoc, inv_mul_cancel₀ (coneRadialConstant_ne_zero K), one_mul] at hi'
  calc
    _ = _ := hi'
    _ = _ := by
      rw [← mul_assoc, ← mul_assoc, ← mul_assoc,
        cone_normalizingCoefficient]

end DedekindZetaZeroFree.AbelianQuotient.Theta

end
end

-- DedekindZetaZeroFree.Theta.Profiles.MixedThetaDefinitions
section
noncomputable section

open Classical MeasureTheory NumberField NumberField.InfinitePlace
  NumberField.Units NumberField.Units.dirichletUnitTheorem
open NumberField.mixedEmbedding.fundamentalCone
open scoped nonZeroDivisors

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

variable (K : Type*) [Field K] [NumberField K]

abbrev Angular := {v : InfinitePlace K // v ≠ w₀} → ℝ

def angularLift (u : Angular K) : mixedEmbedding.realSpace K :=
  fun v ↦ if h : v = w₀ then 0 else u ⟨v, h⟩

def radialLift (a : ℝ) : mixedEmbedding.realSpace K :=
  fun v ↦ if v = w₀ then a else 0

def angularCube : Set (Angular K) :=
  Set.univ.pi (fun _ ↦ Set.Ico (0 : ℝ) 1)

def mixedThetaCovolume (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : ℝ :=
  (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) *
    Real.sqrt |(discr K : ℝ)|

def mixedThetaShape (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (t : ℝ) (u : Angular K) : InfinitePlace K → ℝ :=
  expMapBasis (angularLift K u +
    radialLift K ((Real.log t - Real.log (mixedThetaCovolume K I)) /
      (Module.finrank ℚ K : ℝ)))

def mixedRadialTheta (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (t : ℝ) (u : Angular K) : ℂ :=
  fractionalShapeIdealTheta K I (mixedThetaShape K I t u)
    (fun v ↦ ne_of_gt (expMapBasis_pos _ v))

def mixedAngularAverage (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (t : ℝ) : ℂ :=
  ∫ u in angularCube K, mixedRadialTheta K I t u

def mixedNegAngularAverage (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (t : ℝ) : ℂ :=
  ∫ u in angularCube K, mixedRadialTheta K I t (-u)

def alpha : ℝ :=
  (2 : ℝ) ^ (nrRealPlaces K + nrComplexPlaces K) * regulator K /
    (torsionOrder K : ℝ)

end DedekindZetaZeroFree.AbelianQuotient.Theta

end
end

-- DedekindZetaZeroFree.HarmonicAnalysis.Schwartz.UniformGaussianTail
section
namespace DedekindZetaZeroFree

theorem thetaUniformGaussianTail
    {ι : Type*} [Countable ι]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} (x : ι → E) (S : Set H) (F : ℝ → H → ι → ℂ)
    (P c p η : ℝ) (hP : 0 < P) (hc : 0 < c) (hp : 0 < p) (hη : 0 < η)
    (hgap : ∀ i, η ≤ ‖x i‖)
    (hsum : Summable (fun i => Real.exp (-(c / 2) * ‖x i‖ ^ 2)))
    (hbound : ∀ t : ℝ, 1 ≤ t → ∀ h ∈ S, ∀ i,
      ‖F t h i‖ ≤ P * Real.exp (-c * t ^ p * ‖x i‖ ^ 2)) :
    ∃ A : ℝ, 0 < A ∧ ∀ t : ℝ, 1 ≤ t → ∀ h ∈ S,
      Summable (F t h) ∧
        ‖∑' i, F t h i‖ ≤ A * Real.exp (-(c * η ^ 2 / 2) * t ^ p) := by
  set G : ι → ℝ := fun i => Real.exp (-(c / 2) * ‖x i‖ ^ 2) with hG
  have hGsum : Summable G := by simpa only [hG] using hsum
  have hGnonneg : ∀ i, 0 ≤ G i := fun i => by rw [hG]; exact Real.exp_nonneg _
  have hGtsum : 0 ≤ ∑' i, G i := tsum_nonneg hGnonneg
  have hc2 : 0 ≤ c / 2 := by positivity
  refine ⟨P * (1 + ∑' i, G i), mul_pos hP (by linarith), ?_⟩
  intro t ht h hh
  have htp : 1 ≤ t ^ p := Real.one_le_rpow ht hp.le
  set E' : ℝ := Real.exp (-(c * η ^ 2 / 2) * t ^ p) with hE'
  have hE'pos : 0 < E' := Real.exp_pos _
  have hpoint : ∀ i, ‖F t h i‖ ≤ (P * E') * G i := by
    intro i
    have hxnonneg : 0 ≤ ‖x i‖ := norm_nonneg _
    have hη2 : η ^ 2 ≤ ‖x i‖ ^ 2 := by nlinarith [hη.le, hgap i, hxnonneg]
    have hexp_eq : Real.exp (-c * t ^ p * ‖x i‖ ^ 2)
        = Real.exp (-(c / 2) * t ^ p * ‖x i‖ ^ 2)
          * Real.exp (-(c / 2) * t ^ p * ‖x i‖ ^ 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hle1 : Real.exp (-(c / 2) * t ^ p * ‖x i‖ ^ 2) ≤ E' := by
      rw [hE', Real.exp_le_exp]
      have hmul : (c / 2) * t ^ p * η ^ 2 ≤ (c / 2) * t ^ p * ‖x i‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hη2 (by positivity)
      have heq : (c * η ^ 2 / 2) * t ^ p = (c / 2) * t ^ p * η ^ 2 := by ring
      linarith [hmul, heq]
    have hle2 : Real.exp (-(c / 2) * t ^ p * ‖x i‖ ^ 2) ≤ G i := by
      rw [hG, Real.exp_le_exp]
      have hA : 0 ≤ (c / 2) * ‖x i‖ ^ 2 := mul_nonneg hc2 (sq_nonneg _)
      have h1 : (c / 2) * ‖x i‖ ^ 2 * (t ^ p - 1) ≥ 0 :=
        mul_nonneg hA (by linarith)
      nlinarith [h1]
    have hprod : Real.exp (-c * t ^ p * ‖x i‖ ^ 2) ≤ E' * G i := by
      rw [hexp_eq]
      exact mul_le_mul hle1 hle2 (Real.exp_nonneg _) hE'pos.le
    calc ‖F t h i‖ ≤ P * Real.exp (-c * t ^ p * ‖x i‖ ^ 2) := hbound t ht h hh i
      _ ≤ P * (E' * G i) := mul_le_mul_of_nonneg_left hprod hP.le
      _ = (P * E') * G i := by ring
  have hsumPE : Summable (fun i => (P * E') * G i) := hGsum.mul_left (P * E')
  have hnormsum : Summable (fun i => ‖F t h i‖) :=
    Summable.of_norm_bounded hsumPE fun i => by simpa using hpoint i
  have hFsum : Summable (F t h) := hnormsum.of_norm
  refine ⟨hFsum, ?_⟩
  have step1 : ‖∑' i, F t h i‖ ≤ ∑' i, ‖F t h i‖ := norm_tsum_le_tsum_norm hnormsum
  have step2 : ∑' i, ‖F t h i‖ ≤ ∑' i, (P * E') * G i :=
    hnormsum.tsum_le_tsum hpoint hsumPE
  have step3 : ∑' i, (P * E') * G i = (P * E') * ∑' i, G i := tsum_mul_left
  have step4 : (P * E') * ∑' i, G i ≤ (P * (1 + ∑' i, G i)) * E' := by
    have hPE : 0 ≤ P * E' := mul_nonneg hP.le hE'pos.le
    nlinarith [hPE]
  calc ‖∑' i, F t h i‖ ≤ ∑' i, ‖F t h i‖ := step1
    _ ≤ ∑' i, (P * E') * G i := step2
    _ = (P * E') * ∑' i, G i := step3
    _ ≤ (P * (1 + ∑' i, G i)) * E' := step4
    _ = (P * (1 + ∑' i, G i)) * Real.exp (-(c * η ^ 2 / 2) * t ^ p) := by rw [hE']

end DedekindZetaZeroFree
end

-- DedekindZetaZeroFree.Geometry.TranslatedLatticeGap
section
namespace DedekindZetaZeroFree

theorem thetaTranslateGap
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L] (z : E) :
    ∃ η : ℝ, 0 < η ∧ ∀ ℓ : L, z + (ℓ : E) ≠ 0 → η ≤ ‖z + (ℓ : E)‖ := by
  haveI : ProperSpace E := FiniteDimensional.proper ℝ E
  have hdisc : IsDiscrete ((L : Set E)) := DiscreteTopology.isDiscrete
  have hclosed : IsClosed ((L : Set E)) :=
    AddSubgroup.isClosed_of_discreteTopology (U := L.toAddSubgroup)

  have hbdd : Bornology.IsBounded (Metric.closedBall (0 : E) (1 + ‖z‖)) :=
    Metric.isBounded_closedBall
  have hSfin : Set.Finite ({x : E | x ∈ (L : Set E) ∧ ‖z + x‖ ≤ 1}) := by
    refine (Metric.finite_isBounded_inter_isClosed hdisc hbdd hclosed).subset ?_
    intro x hx
    refine ⟨?_, hx.1⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 : ‖x‖ ≤ ‖z + x‖ + ‖z‖ := by
      have := norm_sub_le (z + x) z
      simpa using this
    linarith [hx.2]
  have hfin : Set.Finite ({ℓ : L | ‖z + (ℓ : E)‖ ≤ 1} : Set L) :=
    (hSfin.preimage_embedding (Function.Embedding.subtype (· ∈ (L : Set E)))).subset
      (by intro ℓ hℓ; exact ⟨ℓ.2, hℓ⟩)
  rcases Set.eq_empty_or_nonempty
      ({ℓ : L | z + (ℓ : E) ≠ 0 ∧ ‖z + (ℓ : E)‖ ≤ 1} : Set L) with hempty | hne
  ·
    refine ⟨1, one_pos, fun ℓ hℓ => ?_⟩
    by_contra hcon
    have h2 : ‖z + (ℓ : E)‖ ≤ 1 := le_of_lt (not_le.mp hcon)
    have hmem : ℓ ∈ ({ℓ : L | z + (ℓ : E) ≠ 0 ∧ ‖z + (ℓ : E)‖ ≤ 1} : Set L) := ⟨hℓ, h2⟩
    rw [hempty] at hmem
    exact hmem
  · have hfin' : ({ℓ : L | z + (ℓ : E) ≠ 0 ∧ ‖z + (ℓ : E)‖ ≤ 1} : Set L).Finite :=
      hfin.subset (by intro ℓ hℓ; exact hℓ.2)
    obtain ⟨b, hb, hmin⟩ :=
      Set.exists_min_image _ (fun ℓ : L => ‖z + (ℓ : E)‖) hfin' hne
    refine ⟨min 1 ‖z + (b : E)‖, lt_min one_pos (norm_pos_iff.mpr hb.1), fun ℓ hℓ => ?_⟩
    by_cases h2 : ‖z + (ℓ : E)‖ ≤ 1
    · have hmem : ℓ ∈ ({ℓ : L | z + (ℓ : E) ≠ 0 ∧ ‖z + (ℓ : E)‖ ≤ 1} : Set L) :=
        ⟨hℓ, h2⟩
      exact (min_le_right _ _).trans (hmin ℓ hmem)
    · exact (min_le_left _ _).trans (le_of_lt (not_le.mp h2))

end DedekindZetaZeroFree
end

-- DedekindZetaZeroFree.Theta.Profiles.UniformMixedThetaTail
section
noncomputable section

open Classical NumberField NumberField.InfinitePlace
open NumberField.mixedEmbedding.fundamentalCone
open scoped nonZeroDivisors

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

variable (K : Type*) [Field K] [NumberField K]

private theorem continuous_angularLift : Continuous (angularLift K) := by
  apply continuous_pi
  intro v
  by_cases h : v = NumberField.Units.dirichletUnitTheorem.w₀
  · simpa [angularLift, h] using (continuous_const : Continuous (fun _ : Angular K => (0 : ℝ)))
  · simpa [angularLift, h] using (continuous_apply (⟨v,h⟩ : {v : InfinitePlace K // v ≠ NumberField.Units.dirichletUnitTheorem.w₀}))
private theorem continuous_radialLift : Continuous (radialLift K) := by
  apply continuous_pi
  intro v
  by_cases h : v = NumberField.Units.dirichletUnitTheorem.w₀
  · change Continuous (fun x : ℝ => if v = NumberField.Units.dirichletUnitTheorem.w₀ then x else 0)
    simp only [if_pos h]
    fun_prop
  · simpa [radialLift, h] using (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))
private theorem continuousOn_shape (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
  ContinuousOn (fun p : ℝ × Angular K => mixedThetaShape K I p.1 p.2)
    (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
  apply (continuous_expMapBasis K).comp_continuousOn
  apply ((continuous_angularLift K).comp continuous_snd).continuousOn.add
  apply (continuous_radialLift K).comp_continuousOn
  apply ContinuousOn.div_const
  apply ContinuousOn.sub _ continuousOn_const
  apply Real.continuousOn_log.comp continuous_fst.continuousOn
  intro p hp
  exact ne_of_gt hp.1
private theorem continuous_scale_family :
  Continuous (fun p : (InfinitePlace K → ℝ) × NumberField.mixedEmbedding.euclidean.mixedSpace K =>
    (traceToMixed K).symm (NumberField.mixedEmbedding.mixedSpaceOfRealSpace p.1 * traceToMixed K p.2)) := by
  apply (traceToMixed K).symm.continuous.comp
  apply Continuous.mul _ ((traceToMixed K).continuous.comp continuous_snd)
  exact (NumberField.mixedEmbedding.mixedSpaceOfRealSpace (K := K)).continuous.comp continuous_fst
private theorem uniform_lower_scale
    (T : Set (InfinitePlace K → ℝ)) (hT : IsCompact T)
    (hpos : ∀ q ∈ T, ∀ v, q v ≠ 0) :
    ∃ d : ℝ, 0 < d ∧ ∀ q, ∀ hq : q ∈ T, ∀ x : NumberField.mixedEmbedding.euclidean.mixedSpace K,
      d * ‖x‖ ≤ ‖traceRadialScale K q (hpos q hq) x‖ := by
  let E := NumberField.mixedEmbedding.euclidean.mixedSpace K
  let F : (InfinitePlace K → ℝ) × E → E := fun p =>
    (traceToMixed K).symm (NumberField.mixedEmbedding.mixedSpaceOfRealSpace p.1 * traceToMixed K p.2)
  have hc : IsCompact (T ×ˢ Metric.sphere (0 : E) 1) := hT.prod (isCompact_sphere _ _)
  obtain ⟨d, hd, hbound⟩ := hc.exists_forall_le' (continuous_scale_family K).norm.continuousOn (a := 0) (by
    intro p hp
    have heq : F p = traceRadialScale K p.1 (hpos _ hp.1) p.2 := by
      apply (traceToMixed K).injective
      simp [F, traceToMixed_traceRadialScale]
    change 0 < ‖F p‖
    rw [heq, norm_pos_iff]
    intro hz
    have : p.2 = 0 := (traceRadialScale K p.1 (hpos _ hp.1)).injective (by simpa using hz)
    have hs : dist p.2 0 = 1 := hp.2
    rw [this, dist_self] at hs
    norm_num at hs)
  refine ⟨d, hd, ?_⟩
  intro q hq x
  by_cases hx : x = 0
  · simp [hx]
  have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hy : ‖(‖x‖⁻¹ : ℝ) • x‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hnorm.ne']
  have hb := hbound (q, (‖x‖⁻¹ : ℝ) • x) ⟨hq, by simpa [Metric.mem_sphere, dist_eq_norm] using hy⟩
  have heq : F (q, (‖x‖⁻¹ : ℝ) • x) = traceRadialScale K q (hpos q hq) ((‖x‖⁻¹ : ℝ) • x) := by
    apply (traceToMixed K).injective
    simp [F, traceToMixed_traceRadialScale]
  change d ≤ ‖F (q, (‖x‖⁻¹ : ℝ) • x)‖ at hb
  rw [heq, map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))] at hb
  calc
    d * ‖x‖ ≤ (‖x‖⁻¹ * ‖traceRadialScale K q (hpos q hq) x‖) * ‖x‖ := mul_le_mul_of_nonneg_right hb (norm_nonneg _)
    _ = _ := by field_simp
private theorem theta_tsum_fixed (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (q : InfinitePlace K → ℝ) (hq : ∀ v, q v ≠ 0) :
    fractionalShapeIdealTheta K I q hq =
      ∑' x : traceIdealLattice K I, latticeGaussian Real.pi (traceRadialScale K q hq x) := by
  let e : traceIdealLattice K I ≃ shapeIdealLattice K I q hq := {
    toFun := fun x => ⟨traceRadialScale K q hq x, by
      change (traceRadialScale K q hq).symm (traceRadialScale K q hq x) ∈ traceIdealLattice K I
      simpa using x.prop⟩
    invFun := fun x => ⟨(traceRadialScale K q hq).symm x, x.prop⟩
    left_inv := fun x => by ext; simp
    right_inv := fun x => by ext; simp }
  exact (e.tsum_eq (fun x => latticeGaussian Real.pi (x : NumberField.mixedEmbedding.euclidean.mixedSpace K))).symm

private theorem shape_radial (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (t : ℝ) (ht : 0 < t) (u : Angular K) :
    mixedThetaShape K I t u = t ^ (1 / (Module.finrank ℚ K : ℝ)) • mixedThetaShape K I 1 u := by
  let n : ℝ := Module.finrank ℚ K
  have hshape (s : ℝ) : mixedThetaShape K I s u =
      Real.exp ((Real.log s - Real.log (mixedThetaCovolume K I)) / n) • expMapBasis (angularLift K u) := by
    rw [mixedThetaShape, expMapBasis_apply'']
    refine congrArg₂ (fun a : ℝ => fun b : InfinitePlace K → ℝ => a • b) ?_ ?_
    · simp [angularLift, radialLift, n]
    · apply congrArg (fun y : NumberField.mixedEmbedding.realSpace K => expMapBasis y)
      funext v
      by_cases hv : v = NumberField.Units.dirichletUnitTheorem.w₀
      · simp [angularLift, radialLift, hv]
      · simp [angularLift, radialLift, hv]
  rw [hshape t, hshape 1, smul_smul, Real.rpow_def_of_pos ht, ← Real.exp_add]
  refine congrArg (fun x : ℝ => Real.exp x • expMapBasis (angularLift K u)) ?_
  simp only [Real.log_one]
  ring
set_option maxHeartbeats 800000 in
private theorem scale_shape_radial (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (t : ℝ) (ht : 0 < t) (u : Angular K)
    (x : NumberField.mixedEmbedding.euclidean.mixedSpace K) :
    traceRadialScale K (mixedThetaShape K I t u) (fun v => ne_of_gt (expMapBasis_pos _ v)) x =
    t ^ (1 / (Module.finrank ℚ K : ℝ)) •
      traceRadialScale K (mixedThetaShape K I 1 u) (fun v => ne_of_gt (expMapBasis_pos _ v)) x := by
  apply (traceToMixed K).injective
  simp only [traceToMixed_traceRadialScale, map_smul]
  rw [shape_radial K I t ht u, map_smul, smul_mul_assoc]

set_option maxHeartbeats 3000000 in

theorem mixedRadialTheta_uniform_exponential_tail
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (S : Set (Angular K)) (hS : IsCompact S) :
    ∃ B b : ℝ, 0 < B ∧ 0 < b ∧
      ∀ t : ℝ, 1 ≤ t → ∀ u ∈ S,
        ‖mixedRadialTheta K I t u - 1‖ ≤
          B * Real.exp (-b * t ^ (2 / (Module.finrank ℚ K : ℝ))) := by
  let L := traceIdealLattice K I
  let E := NumberField.mixedEmbedding.euclidean.mixedSpace K
  let X := {x : L // x ≠ 0}
  let T := (mixedThetaShape K I 1) '' S
  have hT : IsCompact T := by
    apply hS.image_of_continuousOn
    change ContinuousOn (fun u => expMapBasis (angularLift K u + radialLift K ((Real.log 1 - Real.log (mixedThetaCovolume K I)) / (Module.finrank ℚ K : ℝ)))) S
    exact ((continuous_expMapBasis K).comp ((continuous_angularLift K).add continuous_const)).continuousOn
  have hn : ∀ q ∈ T, ∀ v, q v ≠ 0 := by
    intro q hq v
    obtain ⟨u, hu, rfl⟩ := hq
    exact ne_of_gt (expMapBasis_pos _ _)
  obtain ⟨d, hd, hb⟩ := uniform_lower_scale K T hT hn
  obtain ⟨η, hη, hgap⟩ := DedekindZetaZeroFree.thetaTranslateGap L (0 : E)
  let c := Real.pi * d ^ 2
  let p := 2 / (Module.finrank ℚ K : ℝ)
  have hc : 0 < c := mul_pos Real.pi_pos (sq_pos_of_pos hd)
  have hp : 0 < p := div_pos (by norm_num) (Nat.cast_pos.mpr (Module.finrank_pos (R := ℚ) (M := K)))
  let F : ℝ → Angular K → X → ℂ := fun t u x => latticeGaussian Real.pi
    (traceRadialScale K (mixedThetaShape K I t u) (fun v => ne_of_gt (expMapBasis_pos _ v)) (x.val : E))
  have hs : Summable (fun x : X => Real.exp (-(c / 2) * ‖(x.val : E)‖ ^ 2)) := by
    have hh := ((summable_latticeGaussian L (half_pos hc)).norm).subtype (fun x => x ≠ 0)
    change Summable (fun x : {x : L // x ≠ 0} => Real.exp (-(c / 2) * ‖(x.val : E)‖ ^ 2))
    simpa only [Function.comp_def, norm_latticeGaussian] using hh
  have hg : ∀ x : X, η ≤ ‖(x.val : E)‖ := by
    intro x
    have hxx : (x.val : E) ≠ 0 := fun hz => x.prop (Subtype.ext hz)
    have hgg := hgap x.val (by simpa only [zero_add] using hxx)
    simpa only [zero_add] using hgg
  have hbound : ∀ t : ℝ, 1 ≤ t → ∀ u ∈ S, ∀ x : X,
      ‖F t u x‖ ≤ 1 * Real.exp (-c * t ^ p * ‖(x.val : E)‖ ^ 2) := by
    intro t ht u hu x
    have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
    change ‖latticeGaussian Real.pi _‖ ≤ _
    rw [norm_latticeGaussian, scale_shape_radial K I t ht0 u, norm_smul,
      Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _), mul_pow, one_mul]
    have hpow : (t ^ (1 / (Module.finrank ℚ K : ℝ))) ^ 2 = t ^ p := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul ht0.le]
      congr 1
      dsimp [p]
      ring
    rw [hpow]
    apply Real.exp_le_exp.mpr
    have hh := hb _ ⟨u, hu, rfl⟩ (x.val : E)
    have hh2 : d ^ 2 * ‖(x.val : E)‖ ^ 2 ≤
        ‖traceRadialScale K (mixedThetaShape K I 1 u) (fun v => ne_of_gt (expMapBasis_pos _ v)) (x.val : E)‖ ^ 2 := by
      simpa only [mul_pow] using (sq_le_sq₀ (mul_nonneg hd.le (norm_nonneg _)) (norm_nonneg _)).mpr hh
    have hmm := mul_le_mul_of_nonneg_left hh2 (mul_nonneg Real.pi_pos.le (Real.rpow_nonneg ht0.le p))
    dsimp [c]
    nlinarith [hmm]
  obtain ⟨B, hB, hres⟩ := DedekindZetaZeroFree.thetaUniformGaussianTail
    (fun x : X => (x.val : E)) S F 1 c p η one_pos hc hp hη hg hs hbound
  refine ⟨B, c * η ^ 2 / 2, hB, div_pos (mul_pos hc (sq_pos_of_pos hη)) (by norm_num), ?_⟩
  intro t ht u hu
  have hres' := hres t ht u hu
  have hfull : Summable (fun x : L => latticeGaussian Real.pi
      (traceRadialScale K (mixedThetaShape K I t u) (fun v => ne_of_gt (expMapBasis_pos _ v)) (x : E))) := by
    let e : L ≃ shapeIdealLattice K I (mixedThetaShape K I t u) (fun v => ne_of_gt (expMapBasis_pos _ v)) := {
      toFun := fun x => ⟨traceRadialScale K (mixedThetaShape K I t u) (fun v => ne_of_gt (expMapBasis_pos _ v)) x, by
        change (traceRadialScale K (mixedThetaShape K I t u) (fun v => ne_of_gt (expMapBasis_pos _ v))).symm (traceRadialScale K (mixedThetaShape K I t u) (fun v => ne_of_gt (expMapBasis_pos _ v)) x) ∈ traceIdealLattice K I
        rw [ContinuousLinearEquiv.symm_apply_apply]
        exact x.prop⟩
      invFun := fun x => ⟨(traceRadialScale K (mixedThetaShape K I t u) (fun v => ne_of_gt (expMapBasis_pos _ v))).symm x, x.prop⟩
      left_inv := fun x => by ext; simp
      right_inv := fun x => by ext; simp }
    exact e.summable_iff.mpr (summable_latticeGaussian _ Real.pi_pos)
  have heq : mixedRadialTheta K I t u - 1 = ∑' x : X, F t u x := by
    rw [mixedRadialTheta, theta_tsum_fixed]
    have hh := hfull.tsum_subtype_add_tsum_subtype_compl ({0} : Set L)
    have hsingle : (∑' x : ↥({0} : Set L), latticeGaussian Real.pi (traceRadialScale K (mixedThetaShape K I t u) (fun v => ne_of_gt (expMapBasis_pos _ v)) (x.val : E))) = latticeGaussian Real.pi (traceRadialScale K (mixedThetaShape K I t u) (fun v => ne_of_gt (expMapBasis_pos _ v)) (0 : L)) :=
      tsum_singleton (0 : L) (fun x : L => latticeGaussian Real.pi (traceRadialScale K (mixedThetaShape K I t u) (fun v => ne_of_gt (expMapBasis_pos _ v)) (x : E)))
    rw [hsingle] at hh
    have hz : latticeGaussian Real.pi (traceRadialScale K (mixedThetaShape K I t u) (fun v => ne_of_gt (expMapBasis_pos _ v)) (0 : L)) = 1 := by
      simp [latticeGaussian]
    rw [hz] at hh
    have he : (∑' x : ↥({0} : Set L)ᶜ, latticeGaussian Real.pi (traceRadialScale K (mixedThetaShape K I t u) (fun v => ne_of_gt (expMapBasis_pos _ v)) (x.val : E))) = ∑' x : X, F t u x := by
      rfl
    rw [he] at hh
    exact sub_eq_iff_eq_add.mpr (by simpa [add_comm] using hh.symm)
  rw [heq]
  exact hres'.2

theorem mixedRadialTheta_hasSumUniformlyOn
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (a b' : ℝ) (ha : 0 < a) (hab : a ≤ b')
    (S : Set (Angular K)) (hS : IsCompact S) :
    HasSumUniformlyOn
      (fun (x : ↥(traceIdealLattice K I)) (p : ℝ × Angular K) ↦
        latticeGaussian Real.pi
          (traceRadialScale K (mixedThetaShape K I p.1 p.2)
            (fun v ↦ ne_of_gt (expMapBasis_pos _ v))
            (x : NumberField.mixedEmbedding.euclidean.mixedSpace K)))
      (fun p : ℝ × Angular K ↦ mixedRadialTheta K I p.1 p.2)
      (Set.Icc a b' ×ˢ S) := by
  let C := Set.Icc a b' ×ˢ S
  have hC : IsCompact C := isCompact_Icc.prod hS
  have hsub : C ⊆ Set.Ioi (0 : ℝ) ×ˢ Set.univ := fun p hp => ⟨lt_of_lt_of_le ha hp.1.1, Set.mem_univ _⟩
  have hc := (continuousOn_shape K I).mono hsub
  let T := (fun p : ℝ × Angular K => mixedThetaShape K I p.1 p.2) '' C
  have hT : IsCompact T := hC.image_of_continuousOn hc
  have hn : ∀ q ∈ T, ∀ v, q v ≠ 0 := by
    intro q hq v
    obtain ⟨p, hp, rfl⟩ := hq
    exact ne_of_gt (expMapBasis_pos _ _)
  obtain ⟨d, hd, hb⟩ := uniform_lower_scale K T hT hn
  have hs := (summable_latticeGaussian (traceIdealLattice K I) (mul_pos Real.pi_pos (sq_pos_of_pos hd))).norm
  have heq : (fun p : ℝ × Angular K => mixedRadialTheta K I p.1 p.2) =
    (fun p => ∑' x : traceIdealLattice K I, latticeGaussian Real.pi
      (traceRadialScale K (mixedThetaShape K I p.1 p.2) (fun v => ne_of_gt (expMapBasis_pos _ v)) x)) := by
    funext p
    exact theta_tsum_fixed K I _ _
  rw [heq]
  apply HasSumUniformlyOn.of_norm_le_summable hs
  intro x p hp
  rw [norm_latticeGaussian, norm_latticeGaussian]
  apply Real.exp_le_exp.mpr
  have hb' := hb _ ⟨p, hp, rfl⟩ x
  have hsquare : d ^ 2 * ‖(x : NumberField.mixedEmbedding.euclidean.mixedSpace K)‖ ^ 2 ≤
    ‖traceRadialScale K (mixedThetaShape K I p.1 p.2) (fun v => ne_of_gt (expMapBasis_pos _ v)) x‖ ^ 2 := by
    have hh := sq_le_sq₀ (mul_nonneg hd.le (norm_nonneg (x : NumberField.mixedEmbedding.euclidean.mixedSpace K))) (norm_nonneg (traceRadialScale K (mixedThetaShape K I p.1 p.2) (fun v => ne_of_gt (expMapBasis_pos _ v)) x))
    simpa only [mul_pow] using hh.mpr hb'
  nlinarith [Real.pi_pos]

private theorem continuousOn_summand (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (x : traceIdealLattice K I) : ContinuousOn
      (fun p : ℝ × Angular K => latticeGaussian Real.pi
        (traceRadialScale K (mixedThetaShape K I p.1 p.2) (fun v => ne_of_gt (expMapBasis_pos _ v)) x))
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
  have heq : (fun p : ℝ × Angular K => traceRadialScale K (mixedThetaShape K I p.1 p.2) (fun v => ne_of_gt (expMapBasis_pos _ v)) x) =
    (fun p => (traceToMixed K).symm (NumberField.mixedEmbedding.mixedSpaceOfRealSpace (mixedThetaShape K I p.1 p.2) * traceToMixed K x)) := by
    funext p
    apply (traceToMixed K).injective
    simp [traceToMixed_traceRadialScale]
  have hgauss : Continuous (latticeGaussian Real.pi (E := NumberField.mixedEmbedding.euclidean.mixedSpace K)) := by
    unfold latticeGaussian
    fun_prop
  apply hgauss.comp_continuousOn
  rw [heq]
  apply (traceToMixed K).symm.continuous.comp_continuousOn
  apply ContinuousOn.mul _ continuousOn_const
  exact NumberField.mixedEmbedding.mixedSpaceOfRealSpace.continuous.comp_continuousOn (continuousOn_shape K I)

theorem continuousOn_mixedRadialTheta
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ContinuousOn (fun p : ℝ × Angular K ↦ mixedRadialTheta K I p.1 p.2)
      (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (Angular K))) := by
  intro p hp
  have hpp : 0 < p.1 := hp.1
  let a := p.1 / 2
  let b := p.1 + 1
  let S := Metric.closedBall p.2 1
  have ha : 0 < a := half_pos hp.1
  have hab : a ≤ b := by dsimp [a, b]; linarith [hpp]
  have hc : ContinuousOn (fun p : ℝ × Angular K => mixedRadialTheta K I p.1 p.2) (Set.Icc a b ×ˢ S) := by
    apply (mixedRadialTheta_hasSumUniformlyOn K I a b ha hab S (isCompact_closedBall _ _)).tendstoUniformlyOn.continuousOn
    apply Filter.Eventually.frequently
    apply Filter.Eventually.of_forall
    intro n
    apply continuousOn_finsetSum
    intro x hx
    apply (continuousOn_summand K I x).mono
    intro q hq
    exact ⟨lt_of_lt_of_le ha hq.1.1, Set.mem_univ _⟩
  apply (hc.continuousAt ?_).continuousWithinAt
  rw [show p = (p.1, p.2) from rfl, nhds_prod_eq]
  exact Filter.Eventually.prod_mk (Icc_mem_nhds (by dsimp [a]; linarith [hpp]) (by dsimp [b]; linarith)) (Metric.closedBall_mem_nhds _ (by norm_num : (0 : ℝ) < 1))

end DedekindZetaZeroFree.AbelianQuotient.Theta

end
end

-- DedekindZetaZeroFree.Theta.Profiles.AngularAverageRegularityAndDecay
section
noncomputable section

open Classical MeasureTheory NumberField
open scoped nonZeroDivisors

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

variable (K : Type*) [Field K] [NumberField K]

def angularBox : Set (Angular K) :=
  Set.univ.pi (fun _ ↦ Set.Icc (0 : ℝ) 1)

private theorem compact_angularBox : IsCompact (angularBox K) :=
  isCompact_univ_pi (fun _ ↦ isCompact_Icc)

private theorem cube_subset_box : angularCube K ⊆ angularBox K := by
  intro u hu i hi
  exact ⟨(hu i hi).1, (hu i hi).2.le⟩

private theorem measurable_cube : MeasurableSet (angularCube K) :=
  MeasurableSet.univ_pi (fun _ ↦ measurableSet_Ico)

private theorem volume_cube : volume (angularCube K) = 1 := by
  simp [angularCube, Real.volume_pi_Ico]

private theorem continuous_slice (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (t : ℝ) (ht : 0 < t) : Continuous (mixedRadialTheta K I t) := by
  change Continuous ((fun p : ℝ × Angular K ↦ mixedRadialTheta K I p.1 p.2) ∘
    (fun u : Angular K ↦ (t, u)))
  exact (continuousOn_mixedRadialTheta K I).comp_continuous
    (show Continuous (fun u : Angular K ↦ (t, u)) from
      continuous_const.prodMk continuous_id) (fun _ ↦ ⟨ht, Set.mem_univ _⟩)

theorem integrableOn_mixedRadialTheta
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (t : ℝ) (ht : 0 < t) :
    IntegrableOn (fun u ↦ mixedRadialTheta K I t u) (angularCube K) := by
  exact ((continuous_slice K I t ht).continuousOn.integrableOn_compact
    (compact_angularBox K)).mono_set (cube_subset_box K)

theorem integrableOn_mixedRadialTheta_neg
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (t : ℝ) (ht : 0 < t) :
    IntegrableOn (fun u ↦ mixedRadialTheta K I t (-u)) (angularCube K) := by
  exact (((continuous_slice K I t ht).comp continuous_neg).continuousOn.integrableOn_compact
    (compact_angularBox K)).mono_set (cube_subset_box K)

theorem integral_one_angularCube :
    (∫ _u in angularCube K, (1 : ℂ)) = 1 := by
  simp [setIntegral_const, volume_cube K, Measure.real]

theorem mixedAngularAverage_sub_one
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (t : ℝ) (ht : 0 < t) :
    mixedAngularAverage K I t - 1 =
      ∫ u in angularCube K, (mixedRadialTheta K I t u - 1) := by
  rw [integral_sub (integrableOn_mixedRadialTheta K I t ht)
    (integrableOn_const (by simp [volume_cube K])), integral_one_angularCube]
  rfl

theorem mixedNegAngularAverage_sub_one
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (t : ℝ) (ht : 0 < t) :
    mixedNegAngularAverage K I t - 1 =
      ∫ u in angularCube K, (mixedRadialTheta K I t (-u) - 1) := by
  rw [integral_sub (integrableOn_mixedRadialTheta_neg K I t ht)
    (integrableOn_const (by simp [volume_cube K])), integral_one_angularCube]
  rfl

private theorem continuousOn_average
    (f : ℝ × Angular K → ℂ)
    (hf : ContinuousOn f (Set.Ioi (0 : ℝ) ×ˢ Set.univ)) :
    ContinuousOn (fun t ↦ ∫ u in angularCube K, f (t, u)) (Set.Ioi (0 : ℝ)) := by
  intro t ht
  change 0 < t at ht
  have hslice : ∀ x : ℝ, 0 < x → Continuous (fun u : Angular K ↦ f (x, u)) := by
    intro x hx
    change Continuous (f ∘ (fun u : Angular K ↦ (x, u)))
    exact hf.comp_continuous (continuous_const.prodMk continuous_id)
      (fun _ ↦ ⟨hx, Set.mem_univ _⟩)
  have hcp := (isCompact_Icc : IsCompact (Set.Icc (t / 2) (t + 1))).prod
    (compact_angularBox K)
  have hsub : Set.Icc (t / 2) (t + 1) ×ˢ angularBox K ⊆ Set.Ioi (0 : ℝ) ×ˢ Set.univ := by
    intro p hp
    exact ⟨lt_of_lt_of_le (half_pos ht) hp.1.1, Set.mem_univ _⟩
  obtain ⟨M, hM⟩ := hcp.bddAbove_image (hf.mono hsub).norm
  have hnb : Set.Ioo (t / 2) (t + 1) ∈ nhds t := Ioo_mem_nhds (by linarith) (by linarith)
  have hc : ContinuousAt (fun x ↦ ∫ u in angularCube K, f (x, u)) t := by
    apply continuousAt_of_dominated (bound := fun _ ↦ M)
    · filter_upwards [hnb] with x hx
      exact (hslice x (by have := hx.1; linarith)).aestronglyMeasurable
    · filter_upwards [hnb] with x hx
      filter_upwards [ae_restrict_mem (measurable_cube K)] with u hu
      exact hM (Set.mem_image_of_mem _ ⟨⟨hx.1.le, hx.2.le⟩, cube_subset_box K hu⟩)
    · exact integrableOn_const (by simp [volume_cube K])
    · filter_upwards with u
      have hrad : ContinuousOn (fun x ↦ f (x, u)) (Set.Ioi (0 : ℝ)) := by
        change ContinuousOn (f ∘ (fun x : ℝ ↦ (x, u))) _
        exact hf.comp (continuous_id.prodMk continuous_const).continuousOn
          (fun x hx ↦ ⟨hx, Set.mem_univ _⟩)
      exact hrad.continuousAt (isOpen_Ioi.mem_nhds ht)
  exact hc.continuousWithinAt

theorem locallyIntegrableOn_mixedAngularAverage
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    LocallyIntegrableOn (mixedAngularAverage K I) (Set.Ioi (0 : ℝ)) := by
  exact (continuousOn_average K _ (continuousOn_mixedRadialTheta K I)).locallyIntegrableOn
    measurableSet_Ioi

theorem locallyIntegrableOn_mixedNegAngularAverage
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    LocallyIntegrableOn (mixedNegAngularAverage K I) (Set.Ioi (0 : ℝ)) := by
  have hf : ContinuousOn (fun p : ℝ × Angular K ↦ mixedRadialTheta K I p.1 (-p.2))
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
    change ContinuousOn ((fun p : ℝ × Angular K ↦ mixedRadialTheta K I p.1 p.2) ∘
      (fun p : ℝ × Angular K ↦ (p.1, -p.2))) _
    exact (continuousOn_mixedRadialTheta K I).comp
      (continuous_fst.prodMk continuous_snd.neg).continuousOn (fun p hp ↦ ⟨hp.1, trivial⟩)
  exact (continuousOn_average K _ hf).locallyIntegrableOn measurableSet_Ioi

private theorem exp_rpow_isBigO (b p r : ℝ) (hb : 0 < b) (hp : 0 < p) :
    Asymptotics.IsBigO Filter.atTop (fun t : ℝ ↦ Real.exp (-b * t ^ p))
      (fun t : ℝ ↦ t ^ r) := by
  have h := ((isLittleO_exp_neg_mul_rpow_atTop hb (r / p)).comp_tendsto
    (tendsto_rpow_atTop hp)).isBigO
  apply h.congr' (Filter.Eventually.of_forall (fun _ ↦ rfl))
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
  change (t ^ p) ^ (r / p) = t ^ r
  rw [← Real.rpow_mul ht, mul_div_cancel₀ r hp.ne']

private theorem integral_centered_isBigO
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (q : Angular K → Angular K)
    (hq : Continuous q) (r : ℝ) :
    Asymptotics.IsBigO Filter.atTop
      (fun t : ℝ ↦ ∫ u in angularCube K, (mixedRadialTheta K I t (q u) - 1))
      (fun t : ℝ ↦ t ^ r) := by
  obtain ⟨B, b, hB, hb, htail⟩ := mixedRadialTheta_uniform_exponential_tail K I
    (q '' angularBox K) ((compact_angularBox K).image hq)
  have hbound : Asymptotics.IsBigO Filter.atTop
      (fun t : ℝ ↦ ∫ u in angularCube K, (mixedRadialTheta K I t (q u) - 1))
      (fun t : ℝ ↦ Real.exp (-b * t ^ (2 / (Module.finrank ℚ K : ℝ)))) := by
    apply Asymptotics.IsBigO.of_bound B
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with t ht
    have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (by simp [volume_cube K])
      (fun u hu ↦ htail t ht (q u) (Set.mem_image_of_mem q (cube_subset_box K hu)))
    simpa [Measure.real, volume_cube K, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using h
  exact hbound.trans (exp_rpow_isBigO b _ r hb
    (div_pos (by norm_num) (Nat.cast_pos.mpr (Module.finrank_pos (R := ℚ) (M := K)))))

theorem mixedAngularAverage_isBigO_rpow
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (r : ℝ) :
    Asymptotics.IsBigO Filter.atTop
      (fun t : ℝ ↦ mixedAngularAverage K I t - 1)
      (fun t : ℝ ↦ t ^ r) := by
  apply (integral_centered_isBigO K I id continuous_id r).congr'
    _ (Filter.Eventually.of_forall (fun _ ↦ rfl))
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
  exact (mixedAngularAverage_sub_one K I t ht).symm

theorem mixedNegAngularAverage_isBigO_rpow
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (r : ℝ) :
    Asymptotics.IsBigO Filter.atTop
      (fun t : ℝ ↦ mixedNegAngularAverage K I t - 1)
      (fun t : ℝ ↦ t ^ r) := by
  apply (integral_centered_isBigO K I (fun u ↦ -u) continuous_neg r).congr'
    _ (Filter.Eventually.of_forall (fun _ ↦ rfl))
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
  exact (mixedNegAngularAverage_sub_one K I t ht).symm

end DedekindZetaZeroFree.AbelianQuotient.Theta

end
end

-- DedekindZetaZeroFree.LFunctions.Dedekind.IdealClassThetaMellin
section
noncomputable section

open MeasureTheory NumberField NumberField.InfinitePlace
open NumberField.Units.dirichletUnitTheorem NumberField.mixedEmbedding
open scoped nonZeroDivisors

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

private theorem exp_weight (s : ℂ) (x : ℝ) :
    (Real.exp x : ℂ) * (Real.exp x : ℂ) ^ (s - 1) = Complex.exp (s * x) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos x).ne'),
    ← Complex.ofReal_log (Real.exp_pos x).le, Real.log_exp, Complex.ofReal_exp,
    ← Complex.exp_add]
  congr 1
  ring
private theorem log_mellin (f : ℝ → ℂ) (s : ℂ) {c n : ℝ} (hc : 0 < c) (hn : 0 < n)
    (hi : Integrable (fun a : ℝ ↦ Complex.exp ((n : ℂ) * s * a) * f (c * Real.exp (n * a)))) :
    HasMellin f s ((n : ℂ) * (c : ℂ) ^ s *
      ∫ a : ℝ, Complex.exp ((n : ℂ) * s * a) * f (c * Real.exp (n * a))) := by
  let h := fun a : ℝ ↦ Complex.exp ((n : ℂ) * s * a) * f (c * Real.exp (n * a))
  let g := fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * f t
  have heq (x : ℝ) : Real.exp x • g (Real.exp x) =
      (c : ℂ) ^ s * h ((x - Real.log c) / n) := by
    have ha : n * ((x - Real.log c) / n) = x - Real.log c := by field_simp
    have ht : c * Real.exp (n * ((x - Real.log c) / n)) = Real.exp x := by
      rw [ha, Real.exp_sub, Real.exp_log hc]
      field_simp
    dsimp [g, h]
    rw [ht, ← mul_assoc, exp_weight,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hc.ne'),
      ← Complex.ofReal_log hc.le, ← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hn.ne']
    <;> ring
  have hj : Integrable (fun x : ℝ ↦ h ((x - Real.log c) / n)) :=
    (hi.comp_div hn.ne').comp_sub_right (Real.log c)
  have hconv : MellinConvergent f s := by
    apply (integrable_comp_exp g).mp
    simpa only [heq] using hj.const_mul ((c : ℂ) ^ s)
  refine ⟨hconv, ?_⟩
  change (∫ t in Set.Ioi 0, g t) = _
  rw [← integral_comp_exp g]
  simp_rw [heq]
  rw [integral_const_mul, integral_sub_right_eq_self (fun x : ℝ ↦ h (x / n))]
  rw [Measure.integral_comp_div]
  simp only [abs_of_pos hn, Complex.real_smul]
  dsimp [h]
  ring
private theorem slab_coords (K : Type*) [Field K] [NumberField K]
    (a : ℝ) (u : Angular K) :
    unitSlabCoordinates (K := K) a u = angularLift K u + radialLift K a := by
  classical
  ext w
  by_cases hw : w = w₀ <;> simp [unitSlabCoordinates, unitRadialAngularEquiv,
    angularLift, radialLift, hw]

private theorem cov_pos (K : Type*) [Field K] [NumberField K]
    (J : (Ideal (𝓞 K))⁰) : 0 < mixedThetaCovolume K (FractionalIdeal.mk0 K J) := by
  unfold mixedThetaCovolume
  rw [FractionalIdeal.coe_mk0, FractionalIdeal.coeIdeal_absNorm]
  have hJ := Ideal.absNorm_ne_zero_of_nonZeroDivisors J
  have hd : (discr K : ℝ) ≠ 0 := by exact_mod_cast discr_ne_zero K
  positivity

private theorem class_centered_mellin (K : Type) [Field K] [NumberField K]
    (J : (Ideal (𝓞 K))⁰) {s : ℂ} (hs : 1 < s.re) :
    HasMellin (fun t : ℝ ↦ mixedAngularAverage K (FractionalIdeal.mk0 K J) t - 1) s
      ((Module.finrank ℚ K : ℂ) *
        (mixedThetaCovolume K (FractionalIdeal.mk0 K J) : ℂ) ^ s *
        ((2 : ℂ) ^ (-(↑(nrRealPlaces K + nrComplexPlaces K) : ℤ)) /
          ((Module.finrank ℚ K : ℂ) * (Units.regulator K : ℂ)) *
          Complex.Gammaℝ s ^ nrRealPlaces K * Complex.Gammaℂ s ^ nrComplexPlaces K *
          fundamentalConeZeta K J s)) := by
  classical
  let I := FractionalIdeal.mk0 K J
  let n : ℝ := Module.finrank ℚ K
  let c := mixedThetaCovolume K I
  let F := fun y : realSpace K ↦ Complex.exp ((n : ℂ) * s * (y w₀ : ℂ)) *
    (fractionalShapeIdealTheta K I (NumberField.mixedEmbedding.fundamentalCone.expMapBasis y)
      (fun w ↦ ne_of_gt (NumberField.mixedEmbedding.fundamentalCone.expMapBasis_pos _ w)) - 1)
  have hn : 0 < n := by dsimp [n]; exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K))
  have hc : 0 < c := cov_pos K J
  have hi : IntegrableOn F (DedekindZetaZeroFree.Theta.unitFundamentalParamSet K) :=
    integrableOn_fractionalShapeIdealTheta_logMellin K J hs
  have hip : Integrable (fun p : ℝ × Angular K ↦ F (unitSlabCoordinates p.1 p.2))
      ((volume : Measure ℝ).prod ((volume : Measure (Angular K)).restrict (angularCube K))) := by
    have h := (integrableOn_radialSlab_iff F Set.univ).mp (by simpa using hi)
    unfold IntegrableOn at h
    rw [← Measure.prod_restrict, Measure.restrict_univ] at h
    exact h
  have hcoord (a : ℝ) (u : Angular K) :
      fractionalShapeIdealTheta K I
        (NumberField.mixedEmbedding.fundamentalCone.expMapBasis (unitSlabCoordinates a u))
        (fun w ↦ ne_of_gt (NumberField.mixedEmbedding.fundamentalCone.expMapBasis_pos _ w)) =
        mixedRadialTheta K I (c * Real.exp (n * a)) u := by
    have ht : (Real.log (c * Real.exp (n * a)) - Real.log c) / n = a := by
      rw [Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp]
      field_simp
      ring
    unfold mixedRadialTheta
    have hcng {f g : InfinitePlace K → ℝ} {hf : ∀ v, f v ≠ 0} {hg : ∀ v, g v ≠ 0}
        (he : f = g) :
        fractionalShapeIdealTheta K I f hf = fractionalShapeIdealTheta K I g hg := by
      subst g
      rfl
    refine hcng ?_
    unfold mixedThetaShape
    change _ = NumberField.mixedEmbedding.fundamentalCone.expMapBasis
      (angularLift K u + radialLift K ((Real.log (c * Real.exp (n * a)) - Real.log c) / n))
    rw [ht, slab_coords]
  have hinner (a : ℝ) : (∫ u in angularCube K, F (unitSlabCoordinates a u)) =
      Complex.exp ((n : ℂ) * s * a) * (mixedAngularAverage K I (c * Real.exp (n * a)) - 1) := by
    have ht : 0 < c * Real.exp (n * a) := mul_pos hc (Real.exp_pos _)
    rw [mixedAngularAverage_sub_one K I _ ht, ← integral_const_mul]
    apply setIntegral_congr_fun (measurableSet_unitAngularParamSet (K := K))
    intro u hu
    dsimp [F]
    rw [unitSlabCoordinates_apply_w₀, hcoord]
  have havg := hip.integral_prod_left
  have hi' : Integrable (fun a : ℝ ↦ Complex.exp ((n : ℂ) * s * a) *
      (mixedAngularAverage K I (c * Real.exp (n * a)) - 1)) := by
    simpa only [hinner] using havg
  have hm := log_mellin (fun t ↦ mixedAngularAverage K I t - 1) s hc hn hi'
  have hint := setIntegral_unitFundamentalParamSet_eq_radialAngular F hi
  change (∫ y in DedekindZetaZeroFree.Theta.unitFundamentalParamSet K, F y) =
    ∫ a : ℝ, ∫ u in angularCube K, F (unitSlabCoordinates a u) at hint
  simp only [hinner] at hint
  rw [← hint] at hm
  have hcone := setIntegral_fractionalShapeIdealTheta_logMellin K J hs
  change (∫ y in DedekindZetaZeroFree.Theta.unitFundamentalParamSet K, F y) = _ at hcone
  rw [hcone] at hm
  exact hm
private theorem cov_cpow (K : Type) [Field K] [NumberField K]
    (J : (Ideal (𝓞 K))⁰) (s : ℂ) :
    (mixedThetaCovolume K (FractionalIdeal.mk0 K J) : ℂ) ^ s =
      (Ideal.absNorm (J : Ideal (𝓞 K)) : ℂ) ^ s *
        (((|discr K| : ℤ) : ℂ) ^ (s / 2)) := by
  have hN : 0 < (Ideal.absNorm (J : Ideal (𝓞 K)) : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_ne_zero_of_nonZeroDivisors J)
  have hD : 0 < |(discr K : ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero K)
  unfold mixedThetaCovolume
  rw [FractionalIdeal.coe_mk0, FractionalIdeal.coeIdeal_absNorm]
  rw [Complex.ofReal_mul, Rat.cast_natCast]
  change (((Ideal.absNorm (J : Ideal (𝓞 K)) : ℝ) : ℂ) *
    (Real.sqrt |(discr K : ℝ)| : ℂ)) ^ s = _
  rw [Complex.mul_cpow_ofReal_nonneg hN.le (Real.sqrt_nonneg _)]
  congr 1
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hD).ne'),
    ← Complex.ofReal_log (Real.sqrt_nonneg _), Real.log_sqrt hD.le]
  have hd : ((|discr K| : ℤ) : ℂ) = Complex.ofReal |(discr K : ℝ)| := by norm_cast
  rw [hd, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hD.ne'),
    ← Complex.ofReal_log hD.le]
  congr 1
  push_cast
  ring

private theorem normalized_calibration (K : Type) [Field K] [NumberField K]
    (C : ClassGroup (𝓞 K)) {s : ℂ} (hs : 1 < s.re) :
    (alpha K : ℂ) *
      ((Module.finrank ℚ K : ℂ) *
        (mixedThetaCovolume K (FractionalIdeal.mk0 K (inverseClassIdealRepresentative K C)) : ℂ) ^ s *
        ((2 : ℂ) ^ (-(↑(nrRealPlaces K + nrComplexPlaces K) : ℤ)) /
          ((Module.finrank ℚ K : ℂ) * (Units.regulator K : ℂ)) *
          Complex.Gammaℝ s ^ nrRealPlaces K * Complex.Gammaℂ s ^ nrComplexPlaces K *
          fundamentalConeZeta K (inverseClassIdealRepresentative K C) s)) =
        zetaGammaFactor K s * partialDedekindZeta K C s := by
  have hn : (Module.finrank ℚ K : ℂ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K)).ne'
  have hr : (Units.regulator K : ℂ) ≠ 0 := by
    exact_mod_cast (Units.regulator_pos K).ne'
  have hw : (Units.torsionOrder K : ℂ) ≠ 0 := by
    exact_mod_cast Units.torsionOrder_ne_zero K
  rw [partialDedekindZeta_eq_normalized_fundamentalConeZeta K C hs,
    cov_cpow K _ s]
  unfold alpha zetaGammaFactor
  push_cast
  rw [← Nat.cast_add (R := ℤ), zpow_neg, zpow_natCast]
  field_simp [hn, hr, hw]
  <;> ring

theorem hasMellin_classTheta (K : Type) [Field K] [NumberField K]
    (C : ClassGroup (𝓞 K)) {s : ℂ} (hs : 1 < s.re) :
    HasMellin
      (fun t : ℝ ↦ (alpha K : ℂ) *
        (mixedAngularAverage K
          (FractionalIdeal.mk0 K (inverseClassIdealRepresentative K C)) t - 1))
      s (zetaGammaFactor K s * partialDedekindZeta K C s) := by
  have hm := class_centered_mellin K (inverseClassIdealRepresentative K C) hs
  have hscalar := hasMellin_const_smul hm.1 (alpha K : ℂ)
  change HasMellin _ s ((alpha K : ℂ) * _) at hscalar
  rw [hm.2, normalized_calibration K C hs] at hscalar
  exact hscalar

end DedekindZetaZeroFree.AbelianQuotient.Theta

end
end

-- DedekindZetaZeroFree.Theta.Profiles.CenteredPoissonSummation
section
noncomputable section

open Classical MeasureTheory NumberField
open NumberField.mixedEmbedding.fundamentalCone
open scoped nonZeroDivisors

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

variable (K : Type*) [Field K] [NumberField K]

open NumberField.InfinitePlace NumberField.Units.dirichletUnitTheorem

private theorem centeredCovolume_pos (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    0 < mixedThetaCovolume K I := by
  have hI : 0 < FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) :=
    lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _) (Ne.symm
      (FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero I)))
  have hd : 0 < |(discr K : ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero K)
  exact mul_pos (by exact_mod_cast hI) (Real.sqrt_pos.mpr hd)

private theorem centeredShape_prod (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (t : ℝ) (ht : 0 < t) (u : Angular K) :
    (∏ w : {w : InfinitePlace K // IsReal w}, mixedThetaShape K I t u w.1) *
      ∏ w : {w : InfinitePlace K // IsComplex w}, (mixedThetaShape K I t u w.1)^2 =
        t / mixedThetaCovolume K I := by
  have hn : (Module.finrank ℚ K : ℝ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K)).ne'
  have hp := prod_expMapBasis_pow (angularLift K u +
    radialLift K ((Real.log t - Real.log (mixedThetaCovolume K I)) /
      (Module.finrank ℚ K : ℝ)))
  rw [prod_eq_prod_mul_prod] at hp
  simp only [mult_isReal, mult_isComplex, pow_one] at hp
  change _ = _ at hp
  rw [show (angularLift K u + radialLift K
      ((Real.log t - Real.log (mixedThetaCovolume K I)) /
        (Module.finrank ℚ K : ℝ))) w₀ =
      (Real.log t - Real.log (mixedThetaCovolume K I)) /
        (Module.finrank ℚ K : ℝ) by simp [angularLift, radialLift]] at hp
  rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hn, Real.exp_sub,
    Real.exp_log ht, Real.exp_log (centeredCovolume_pos K I)] at hp
  exact hp

theorem covolume_shapeIdealLattice_mixedThetaShape
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (t : ℝ) (ht : 0 < t) (u : Angular K) :
    ZLattice.covolume
      (shapeIdealLattice K I (mixedThetaShape K I t u)
        (fun v ↦ ne_of_gt (expMapBasis_pos _ v))) volume = t := by
  rw [covolume_shapeIdealLattice, centeredShape_prod K I t ht u,
    abs_of_pos (div_pos ht (centeredCovolume_pos K I))]
  exact div_mul_cancel₀ t (ne_of_gt (centeredCovolume_pos K I))

private theorem centeredCovolume_dual (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    mixedThetaCovolume K (traceDualIdealUnit K I) = (mixedThetaCovolume K I)⁻¹ := by
  have hI : (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) ≠ 0 := by
    exact_mod_cast (FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero I))
  have hd : |(discr K : ℝ)| ≠ 0 := abs_ne_zero.mpr (by exact_mod_cast discr_ne_zero K)
  have hs := Real.sq_sqrt (abs_nonneg (discr K : ℝ))
  have hs0 : Real.sqrt |(discr K : ℝ)| ≠ 0 := by
    exact ne_of_gt (Real.sqrt_pos.mpr (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hd)))
  unfold mixedThetaCovolume
  rw [absNorm_traceDualIdealUnit, absNorm_traceDual_one]
  push_cast
  rw [mul_inv_rev]
  field_simp
  nlinarith [hs]

private theorem centeredShape_inverse (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (t : ℝ) (u : Angular K) :
    (fun w ↦ (mixedThetaShape K I (1 / t) u w)⁻¹) =
      mixedThetaShape K (traceDualIdealUnit K I) t (-u) := by
  have hx : angularLift K (-u) + radialLift K
      ((Real.log t - Real.log (mixedThetaCovolume K (traceDualIdealUnit K I))) /
        (Module.finrank ℚ K : ℝ)) =
      -(angularLift K u + radialLift K
        ((Real.log (1 / t) - Real.log (mixedThetaCovolume K I)) /
          (Module.finrank ℚ K : ℝ))) := by
    rw [centeredCovolume_dual, one_div, Real.log_inv, Real.log_inv]
    ext w
    simp only [Pi.add_apply, Pi.neg_apply, angularLift, radialLift]
    split_ifs <;> simp <;> ring
  unfold mixedThetaShape
  rw [hx, expMapBasis_apply, expMapBasis_apply, map_neg]
  ext w
  simp [expMap_apply, Real.exp_neg]

theorem mixedRadialTheta_poisson
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (t : ℝ) (ht : 0 < t) (u : Angular K) :
    mixedRadialTheta K I (1 / t) u =
      (t : ℂ) * mixedRadialTheta K (traceDualIdealUnit K I) t (-u) := by
  unfold mixedRadialTheta
  rw [fractionalShapeIdealTheta_poissonSummation,
    covolume_shapeIdealLattice_mixedThetaShape K I (1 / t) (one_div_pos.mpr ht) u]
  have hq := centeredShape_inverse K I t u
  simp_rw [hq]
  simp [NNReal.smul_def, Real.toNNReal_of_nonneg (le_of_lt (one_div_pos.mpr ht)),
    max_eq_left (le_of_lt (inv_pos.mpr ht)), ht.ne']

theorem mixedAngularAverage_poisson
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (t : ℝ) (ht : 0 < t) :
    mixedAngularAverage K I (1 / t) =
      (t : ℂ) * mixedNegAngularAverage K (traceDualIdealUnit K I) t := by
  unfold mixedAngularAverage mixedNegAngularAverage
  simp_rw [mixedRadialTheta_poisson K I t ht]
  exact integral_const_mul _ _

end DedekindZetaZeroFree.AbelianQuotient.Theta

end
end

-- DedekindZetaZeroFree.Theta.Profiles.MixedThetaFunctionalEquationPair
section
noncomputable section

open Classical NumberField
open scoped nonZeroDivisors

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

theorem mixedThetaPair_primal_integrable (K : Type) [Field K] [NumberField K] :
    MeasureTheory.LocallyIntegrableOn (fun t ↦ (alpha K : ℂ) *
      ∑ C : ClassGroup (𝓞 K), mixedAngularAverage K
        (FractionalIdeal.mk0 K (inverseClassIdealRepresentative K C)) t) (Set.Ioi 0) := by
  apply (MeasureTheory.locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed).mpr
  intro s hs hsc
  apply MeasureTheory.Integrable.const_mul
  apply MeasureTheory.integrable_finsetSum
  intro C _
  exact (locallyIntegrableOn_mixedAngularAverage K
    (FractionalIdeal.mk0 K (inverseClassIdealRepresentative K C))).integrableOn_compact_subset
      hs hsc

theorem mixedThetaPair_dual_integrable (K : Type) [Field K] [NumberField K] :
    MeasureTheory.LocallyIntegrableOn (fun t ↦ (alpha K : ℂ) *
      ∑ C : ClassGroup (𝓞 K), mixedNegAngularAverage K
        (traceDualIdealUnit K
          (FractionalIdeal.mk0 K (inverseClassIdealRepresentative K C))) t) (Set.Ioi 0) := by
  apply (MeasureTheory.locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed).mpr
  intro s hs hsc
  apply MeasureTheory.Integrable.const_mul
  apply MeasureTheory.integrable_finsetSum
  intro C _
  exact (locallyIntegrableOn_mixedNegAngularAverage K
    (traceDualIdealUnit K
      (FractionalIdeal.mk0 K (inverseClassIdealRepresentative K C)))).integrableOn_compact_subset
        hs hsc

def mixedThetaPair (K : Type) [Field K] [NumberField K] : WeakFEPair ℂ where
  f := fun t ↦ (alpha K : ℂ) *
    ∑ C : ClassGroup (𝓞 K),
      mixedAngularAverage K
        (FractionalIdeal.mk0 K (inverseClassIdealRepresentative K C)) t
  g := fun t ↦ (alpha K : ℂ) *
    ∑ C : ClassGroup (𝓞 K),
      mixedNegAngularAverage K
        (traceDualIdealUnit K
          (FractionalIdeal.mk0 K (inverseClassIdealRepresentative K C))) t
  k := 1
  ε := 1
  f₀ := (alpha K : ℂ) * (Fintype.card (ClassGroup (𝓞 K)) : ℂ)
  g₀ := (alpha K : ℂ) * (Fintype.card (ClassGroup (𝓞 K)) : ℂ)
  hk := by norm_num
  hε := by norm_num
  hf_int := mixedThetaPair_primal_integrable K
  hg_int := mixedThetaPair_dual_integrable K
  h_feq := by
    intro x hx
    simp only [Real.rpow_one, one_mul, smul_eq_mul]
    simp_rw [mixedAngularAverage_poisson K _ x hx]
    rw [← Finset.mul_sum]
    ring
  hf_top := by
    intro r
    have h := (Asymptotics.IsBigO.sum (s := Finset.univ)
      (fun C _ ↦ mixedAngularAverage_isBigO_rpow K
        (FractionalIdeal.mk0 K (inverseClassIdealRepresentative K C)) r)).const_mul_left
          (alpha K : ℂ)
    simpa only [Finset.sum_apply, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one, mul_sub] using h
  hg_top := by
    intro r
    have h := (Asymptotics.IsBigO.sum (s := Finset.univ)
      (fun C _ ↦ mixedNegAngularAverage_isBigO_rpow K
        (traceDualIdealUnit K
          (FractionalIdeal.mk0 K (inverseClassIdealRepresentative K C))) r)).const_mul_left
            (alpha K : ℂ)
    simpa only [Finset.sum_apply, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one, mul_sub] using h

@[simp] theorem mixedThetaPair_k (K : Type) [Field K] [NumberField K] :
    (mixedThetaPair K).k = 1 := rfl

end DedekindZetaZeroFree.AbelianQuotient.Theta

end
end

-- DedekindZetaZeroFree.LFunctions.Dedekind.MixedThetaPairMellin
section
noncomputable section

open Classical NumberField
open scoped nonZeroDivisors

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

private lemma mixedThetaPair_f (K : Type) [Field K] [NumberField K] :
    (mixedThetaPair K).f = fun t => (alpha K : ℂ) *
      ∑ C : ClassGroup (𝓞 K),
        mixedAngularAverage K
          (FractionalIdeal.mk0 K (inverseClassIdealRepresentative K C)) t := rfl

private lemma mixedThetaPair_f0 (K : Type) [Field K] [NumberField K] :
    (mixedThetaPair K).f₀ = (alpha K : ℂ) * (Fintype.card (ClassGroup (𝓞 K)) : ℂ) := rfl

private lemma hasMellin_finset_sum {s : ℂ} {ι : Type*} (t : Finset ι)
    (f : ι → ℝ → ℂ) (m : ι → ℂ)
    (h : ∀ i ∈ t, HasMellin (f i) s (m i)) :
    HasMellin (fun x => ∑ i ∈ t, f i x) s (∑ i ∈ t, m i) := by
  classical
  induction t using Finset.induction with
  | empty =>
      constructor
      · show MeasureTheory.IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1) • (0 : ℂ)) (Set.Ioi 0)
        simpa using (MeasureTheory.integrableOn_zero
          (f := fun _ : ℝ => (0 : ℂ)) (s := Set.Ioi 0) (μ := volume))
      · simp [mellin]
  | insert a t ha ih =>
      have hfa := h a (Finset.mem_insert_self a t)
      have hft : ∀ i ∈ t, HasMellin (f i) s (m i) := fun i hi => h i (Finset.mem_insert_of_mem hi)
      have ih' := ih hft
      have hadd := hasMellin_add hfa.1 ih'.1
      rw [hfa.2, ih'.2] at hadd
      convert hadd using 2
      · exact Finset.sum_insert ha
      · exact Finset.sum_insert ha

theorem hasMellin_mixedThetaPair (K : Type) [Field K] [NumberField K]
    {s : ℂ} (hs : 1 < s.re) :
    HasMellin (fun t : ℝ ↦ (mixedThetaPair K).f t - (mixedThetaPair K).f₀)
      s (zetaGammaFactor K s * NumberField.dedekindZeta K s) := by

  have hfun : (fun t : ℝ ↦ (mixedThetaPair K).f t - (mixedThetaPair K).f₀) =
      (fun t => ∑ C : ClassGroup (𝓞 K), (alpha K : ℂ) *
        (mixedAngularAverage K
          (FractionalIdeal.mk0 K (inverseClassIdealRepresentative K C)) t - 1)) := by
    rw [mixedThetaPair_f, mixedThetaPair_f0]
    funext t
    conv_rhs => rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    ring
  rw [hfun]

  have h := hasMellin_finset_sum (Finset.univ : Finset (ClassGroup (𝓞 K)))
    (fun C t => (alpha K : ℂ) *
      (mixedAngularAverage K
        (FractionalIdeal.mk0 K (inverseClassIdealRepresentative K C)) t - 1))
    (fun C => zetaGammaFactor K s * partialDedekindZeta K C s)
    (fun C _ => hasMellin_classTheta K C hs)

  rw [show (∑ C : ClassGroup (𝓞 K), zetaGammaFactor K s * partialDedekindZeta K C s)
      = zetaGammaFactor K s * NumberField.dedekindZeta K s by
    rw [← Finset.mul_sum, sum_partialDedekindZeta K hs]] at h
  exact h

end DedekindZetaZeroFree.AbelianQuotient.Theta

end
end

-- DedekindZetaZeroFree.Arithmetic.Ideals.TraceDualClassInvolution
section
noncomputable section

open scoped NumberField nonZeroDivisors

namespace DedekindZetaZeroFree.Hecke

def principalTraceDualClass (F : Type) [Field F] [NumberField F] : ClassGroup (𝓞 F) :=
  ClassGroup.mk F (DedekindZetaZeroFree.AbelianQuotient.Theta.traceDualIdealUnit F 1)

theorem mk_traceDualIdealUnit (F : Type) [Field F] [NumberField F]
    (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    ClassGroup.mk F (DedekindZetaZeroFree.AbelianQuotient.Theta.traceDualIdealUnit F I) =
      principalTraceDualClass F * (ClassGroup.mk F I)⁻¹ := by
  have h : DedekindZetaZeroFree.AbelianQuotient.Theta.traceDualIdealUnit F I =
      DedekindZetaZeroFree.AbelianQuotient.Theta.traceDualIdealUnit F 1 * I⁻¹ := by
    apply Units.ext
    simpa using
      DedekindZetaZeroFree.AbelianQuotient.Theta.coe_traceDualIdealUnit_eq_dual_one_mul_inv F I
  rw [h, map_mul, map_inv]
  rfl

def principalTraceDualClassEquiv (F : Type) [Field F] [NumberField F] :
    ClassGroup (𝓞 F) ≃ ClassGroup (𝓞 F) where
  toFun C := (principalTraceDualClass F)⁻¹ * C⁻¹
  invFun C := (principalTraceDualClass F)⁻¹ * C⁻¹
  left_inv := by
    intro C
    simp [mul_inv_rev, mul_comm, mul_left_comm]
  right_inv := by
    intro C
    simp [mul_inv_rev, mul_comm, mul_left_comm]

@[simp] theorem principalTraceDualClassEquiv_apply (F : Type) [Field F] [NumberField F]
    (C : ClassGroup (𝓞 F)) :
    principalTraceDualClassEquiv F C = (principalTraceDualClass F)⁻¹ * C⁻¹ := rfl

@[simp] theorem principalTraceDualClassEquiv_symm_apply (F : Type)
    [Field F] [NumberField F] (C : ClassGroup (𝓞 F)) :
    (principalTraceDualClassEquiv F).symm C = (principalTraceDualClass F)⁻¹ * C⁻¹ := rfl

theorem mk_traceDual_inverseClassIdealRepresentative (F : Type) [Field F] [NumberField F]
    (C : ClassGroup (𝓞 F)) :
    ClassGroup.mk F
      (DedekindZetaZeroFree.AbelianQuotient.Theta.traceDualIdealUnit F
        (FractionalIdeal.mk0 F
          (DedekindZetaZeroFree.AbelianQuotient.Theta.inverseClassIdealRepresentative F C))) =
    ClassGroup.mk F
      (FractionalIdeal.mk0 F
        (DedekindZetaZeroFree.AbelianQuotient.Theta.inverseClassIdealRepresentative F
          (principalTraceDualClassEquiv F C))) := by
  rw [mk_traceDualIdealUnit, ClassGroup.mk_mk0, ClassGroup.mk_mk0]
  simp [DedekindZetaZeroFree.AbelianQuotient.Theta.mk0_inverseClassIdealRepresentative,
    mul_inv_rev, mul_comm]

end DedekindZetaZeroFree.Hecke

end
end

-- DedekindZetaZeroFree.HarmonicAnalysis.Haar.PeriodicCubeIntegration
section
open MeasureTheory

namespace DedekindZetaZeroFree.Hecke

theorem periodicCubeIntegral_translation {ι : Type*} [Fintype ι]
    (f : (ι → ℝ) → ℂ) (hf : Continuous f)
    (hperiodic : ∀ (z : ι → ℤ) (u : ι → ℝ),
      f (u + fun i => (z i : ℝ)) = f u) :
    ∀ d : ι → ℝ,
      (∫ u in Set.univ.pi (fun _ : ι => Set.Ico (0 : ℝ) 1), f (u + d)) =
        ∫ u in Set.univ.pi (fun _ : ι => Set.Ico (0 : ℝ) 1), f u := by
  intro d
  classical
  let L := Submodule.span ℤ (Set.range (Pi.basisFun ℝ ι))
  let Q := Set.univ.pi (fun _ : ι => Set.Ico (0 : ℝ) 1)
  have hQ : IsAddFundamentalDomain L Q volume := by
    simpa [L, Q, ZSpan.fundamentalDomain_pi_basisFun] using
      ZSpan.isAddFundamentalDomain (Pi.basisFun ℝ ι) (volume : Measure (ι → ℝ))
  letI : VAddInvariantMeasure L (ι → ℝ) volume := ⟨fun g s hs =>
    (measurePreserving_add_left volume (g : ι → ℝ)).measure_preimage hs.nullMeasurableSet⟩
  have hf : ∀ (g : L) u, f (g +ᵥ u) = f u := by
    intro g u
    have hg := ((Pi.basisFun ℝ ι).mem_span_iff_repr_mem ℤ g).mp g.prop
    choose z hz using hg
    have heq : (g : ι → ℝ) = fun i => (z i : ℝ) := by
      ext i
      simpa using (hz i).symm
    change f ((g : ι → ℝ) + u) = f u
    rw [heq, add_comm]
    exact hperiodic z u
  let e : (ι → ℝ) ≃ᵐ (ι → ℝ) := MeasurableEquiv.addRight d
  have he : MeasurePreserving e volume volume :=
    ⟨e.measurable, by simpa [e] using map_add_right_eq_self volume d⟩
  have hT : IsAddFundamentalDomain L (e '' Q) volume := by
    apply hQ.image_of_equiv e.toEquiv ?_ (Equiv.refl L) ?_
    · exact (measurePreserving_add_right volume (-d)).quasiMeasurePreserving
    · intro g x
      change ((g : ι → ℝ) + x) + d = (g : ι → ℝ) + (x + d)
      exact add_assoc _ _ _
  calc
    _ = ∫ u in e '' Q, f u := (he.setIntegral_image_emb e.measurableEmbedding f Q).symm
    _ = ∫ u in Q, f u := hT.setIntegral_eq hQ hf

theorem periodicCubeIntegral_negation {ι : Type*} [Fintype ι]
    (f : (ι → ℝ) → ℂ) (hf : Continuous f)
    (hperiodic : ∀ (z : ι → ℤ) (u : ι → ℝ),
      f (u + fun i => (z i : ℝ)) = f u) :
    (∫ u in Set.univ.pi (fun _ : ι => Set.Ico (0 : ℝ) 1), f (-u)) =
      ∫ u in Set.univ.pi (fun _ : ι => Set.Ico (0 : ℝ) 1), f u := by
  classical
  let L := Submodule.span ℤ (Set.range (Pi.basisFun ℝ ι))
  let Q := Set.univ.pi (fun _ : ι => Set.Ico (0 : ℝ) 1)
  have hQ : IsAddFundamentalDomain L Q volume := by
    simpa [L, Q, ZSpan.fundamentalDomain_pi_basisFun] using
      ZSpan.isAddFundamentalDomain (Pi.basisFun ℝ ι) (volume : Measure (ι → ℝ))
  letI : VAddInvariantMeasure L (ι → ℝ) volume := ⟨fun g s hs =>
    (measurePreserving_add_left volume (g : ι → ℝ)).measure_preimage hs.nullMeasurableSet⟩
  have hf : ∀ (g : L) u, f (g +ᵥ u) = f u := by
    intro g u
    have hg := ((Pi.basisFun ℝ ι).mem_span_iff_repr_mem ℤ g).mp g.prop
    choose z hz using hg
    have heq : (g : ι → ℝ) = fun i => (z i : ℝ) := by
      ext i
      simpa using (hz i).symm
    change f ((g : ι → ℝ) + u) = f u
    rw [heq, add_comm]
    exact hperiodic z u
  let e : (ι → ℝ) ≃ᵐ (ι → ℝ) := MeasurableEquiv.neg (ι → ℝ)
  have he : MeasurePreserving e volume volume := Measure.measurePreserving_neg volume
  have hT : IsAddFundamentalDomain L (e '' Q) volume := by
    apply hQ.image_of_equiv e.toEquiv ?_ (Equiv.neg L) ?_
    · exact (Measure.measurePreserving_neg volume).quasiMeasurePreserving
    · intro g x
      change -(-(g : ι → ℝ) + x) = (g : ι → ℝ) + -x
      simp [add_comm]
  calc
    _ = ∫ u in e '' Q, f u := (he.setIntegral_image_emb e.measurableEmbedding f Q).symm
    _ = ∫ u in Q, f u := hT.setIntegral_eq hQ hf

end DedekindZetaZeroFree.Hecke
end

-- DedekindZetaZeroFree.Theta.Profiles.PrincipalIdealCenteredShapeCovariance
section
open NumberField
open scoped nonZeroDivisors

namespace DedekindZetaZeroFree.Hecke

open Classical NumberField.InfinitePlace NumberField.Units.dirichletUnitTheorem
open NumberField.mixedEmbedding.fundamentalCone
open DedekindZetaZeroFree.AbelianQuotient.Theta

private theorem covariance_exp_add {F : Type} [Field F] [NumberField F]
    (x y : mixedEmbedding.realSpace F) :
    expMapBasis (x + y) = expMapBasis x * expMapBasis y := by
  simp only [expMapBasis_apply, map_add, expMap_add]

private theorem covariance_covolume_pos {F : Type} [Field F] [NumberField F]
    (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : 0 < mixedThetaCovolume F I := by
  apply mul_pos
  · exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _)
      (Ne.symm (fun h => Units.ne_zero I (FractionalIdeal.absNorm_eq_zero_iff.mp h)))
  · apply Real.sqrt_pos.mpr
    exact abs_pos.mpr (by exact_mod_cast discr_ne_zero F)

private theorem covariance_reindex {F : Type} [Field F] [NumberField F]
    (I J : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (a : Fˣ)
    (hJ : (J : FractionalIdeal (𝓞 F)⁰ F) =
      FractionalIdeal.spanSingleton (𝓞 F)⁰ (a : F) * (I : FractionalIdeal (𝓞 F)⁰ F))
    (f : F → ℂ) :
    (∑' x : ↥((J : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F), f (x : F)) =
    ∑' x : ↥((I : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F), f ((a : F) * x) := by
  have h := FractionalIdeal.eq_spanSingleton_mul.mp hJ
  let m : ↥((I : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) →
      ↥((J : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) :=
    fun x => ⟨(a : F) * x, h.2 x x.2⟩
  have hm : Function.Bijective m := by
    constructor
    · intro x y hxy
      apply Subtype.ext
      exact mul_left_cancel₀ (Units.ne_zero a) (congrArg Subtype.val hxy)
    · intro y
      obtain ⟨x, hx, he⟩ := h.1 y y.2
      exact ⟨⟨x, hx⟩, Subtype.ext he⟩
  exact ((Equiv.ofBijective m hm).tsum_eq (fun x => f (x : F))).symm

set_option maxHeartbeats 700000 in
theorem principalCenteredShapeCovariance (F : Type) [Field F] [NumberField F]
    (I J : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (a : Fˣ)
    (hJ : (J : FractionalIdeal (𝓞 F)⁰ F) =
      FractionalIdeal.spanSingleton (𝓞 F)⁰ (a : F) *
        (I : FractionalIdeal (𝓞 F)⁰ F)) :
    ∃ d : DedekindZetaZeroFree.AbelianQuotient.Theta.Angular F,
      ∀ t : ℝ, 0 < t →
        ∀ u : DedekindZetaZeroFree.AbelianQuotient.Theta.Angular F,
          DedekindZetaZeroFree.AbelianQuotient.Theta.mixedRadialTheta F J t u =
            DedekindZetaZeroFree.AbelianQuotient.Theta.mixedRadialTheta F I t (u + d) := by
  classical
  let A : mixedEmbedding.realSpace F := fun v => v (a : F)
  let L : mixedEmbedding.realSpace F := expMapBasis.symm A
  have hA : ∀ v, 0 < A v := by
    intro v
    exact InfinitePlace.pos_iff.mpr (Units.ne_zero a)
  have hL : expMapBasis L = A := by
    apply expMapBasis.right_inv
    change A ∈ expMap.target
    rw [expMap_target]
    exact Set.mem_univ_pi.mpr hA
  let N : ℝ := (|(Algebra.norm ℚ) (a : F)| : ℚ)
  have hN : 0 < N := by
    dsimp [N]
    exact_mod_cast (abs_pos.mpr
      (show (Algebra.norm ℚ) (a : F) ≠ 0 from Algebra.norm_ne_zero_iff.mpr (Units.ne_zero a)))
  have hrad : L w₀ = Real.log N / (Module.finrank ℚ F : ℝ) := by
    have hp := prod_expMapBasis_pow L
    rw [hL, prod_eq_abs_norm] at hp
    have hl := congrArg Real.log hp
    rw [Real.log_pow, Real.log_exp] at hl
    dsimp [N]
    exact (eq_div_iff (by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := F)).ne')).mpr
      (by linarith)
  have hc : mixedThetaCovolume F J = N * mixedThetaCovolume F I := by
    unfold mixedThetaCovolume
    rw [hJ, map_mul, FractionalIdeal.absNorm_span_singleton]
    dsimp [N]
    push_cast
    ring
  let d : Angular F := fun v => L v
  refine ⟨d, ?_⟩
  intro t ht u
  have hcoords :
      angularLift F (u + d) + radialLift F
          ((Real.log t - Real.log (mixedThetaCovolume F I)) / (Module.finrank ℚ F : ℝ)) =
      (angularLift F u + radialLift F
          ((Real.log t - Real.log (mixedThetaCovolume F J)) / (Module.finrank ℚ F : ℝ))) + L := by
    have hlog : Real.log (mixedThetaCovolume F J) =
        Real.log N + Real.log (mixedThetaCovolume F I) := by
      rw [hc, Real.log_mul hN.ne' (covariance_covolume_pos I).ne']
    funext v
    by_cases hv : v = w₀
    · subst v
      simp only [Pi.add_apply, angularLift, radialLift, dite_true, ite_true]
      rw [hlog, hrad]
      ring
    · simp only [Pi.add_apply, angularLift, radialLift, dif_neg hv, if_neg hv, add_zero, d]
  have hs : mixedThetaShape F I t (u + d) =
      (fun v => mixedThetaShape F J t u v * v (a : F)) := by
    unfold mixedThetaShape
    rw [hcoords, covariance_exp_add, hL]
    rfl
  unfold mixedRadialTheta
  rw [fractionalShapeIdealTheta_eq_tsum_mixedGaussian,
    fractionalShapeIdealTheta_eq_tsum_mixedGaussian]
  rw [covariance_reindex I J a hJ (fun x => mixedGaussian F x (mixedThetaShape F J t u))]
  apply tsum_congr
  intro x
  unfold mixedGaussian
  apply congrArg (fun y : ℝ => Complex.exp (-(Real.pi : ℂ) * (y : ℂ)))
  apply Finset.sum_congr rfl
  intro v _
  rw [map_mul, hs]
  ring

end DedekindZetaZeroFree.Hecke
end

-- DedekindZetaZeroFree.Theta.Periods.AngularAverageClassInvariance
section
open NumberField
open scoped nonZeroDivisors

namespace DedekindZetaZeroFree.Hecke

open DedekindZetaZeroFree.AbelianQuotient.Theta

private theorem continuous_slice (F : Type) [Field F] [NumberField F]
    (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (t : ℝ) (ht : 0 < t) :
    Continuous (mixedRadialTheta F I t) := by
  change Continuous ((fun p : ℝ × Angular F ↦ mixedRadialTheta F I p.1 p.2) ∘
    (fun u : Angular F ↦ (t, u)))
  exact (continuousOn_mixedRadialTheta F I).comp_continuous
    (continuous_const.prodMk continuous_id) (fun _ ↦ ⟨ht, Set.mem_univ _⟩)

private theorem periodic_slice (F : Type) [Field F] [NumberField F]
    (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (t : ℝ)
    (z : {v : InfinitePlace F // v ≠ Units.dirichletUnitTheorem.w₀} → ℤ)
    (u : Angular F) :
    mixedRadialTheta F I t (u + fun i => (z i : ℝ)) = mixedRadialTheta F I t u := by
  classical
  have h : angularLift F (u + fun i => (z i : ℝ)) =
      angularLift F u + DedekindZetaZeroFree.Theta.unitCoordinateShift z := by
    ext v
    by_cases hv : v = Units.dirichletUnitTheorem.w₀ <;>
      simp [angularLift, DedekindZetaZeroFree.Theta.unitCoordinateShift, hv]
  simpa only [mixedRadialTheta, mixedThetaShape, h, add_right_comm] using
    fractionalShapeIdealTheta_expMapBasis_add_unitCoordinateShift F I
      (angularLift F u + radialLift F ((Real.log t - Real.log (mixedThetaCovolume F I)) /
        (Module.finrank ℚ F : ℝ))) z

private theorem principal_of_class (F : Type) [Field F] [NumberField F]
    (I J : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (hclass : ClassGroup.mk F I = ClassGroup.mk F J) :
    ∃ a : Fˣ, (J : FractionalIdeal (𝓞 F)⁰ F) =
      FractionalIdeal.spanSingleton (𝓞 F)⁰ (a : F) * (I : FractionalIdeal (𝓞 F)⁰ F) := by
  have hq := congrArg (ClassGroup.equiv F) hclass
  simp only [ClassGroup.equiv_mk, FractionalIdeal.canonicalEquiv_self,
    RingEquiv.toMulEquiv_eq_coe, RingEquiv.coe_monoidHom_refl] at hq
  have hq' : QuotientGroup.mk' (toPrincipalIdeal (𝓞 F) F).range I =
      QuotientGroup.mk' (toPrincipalIdeal (𝓞 F) F).range J := hq
  rw [QuotientGroup.mk'_eq_mk'] at hq'
  rcases hq' with ⟨a, ⟨b, rfl⟩, ha⟩
  refine ⟨b, ?_⟩
  simpa only [Units.val_mul, coe_toPrincipalIdeal, mul_comm] using
    (congrArg (fun U : (FractionalIdeal (𝓞 F)⁰ F)ˣ => (U : FractionalIdeal (𝓞 F)⁰ F)) ha).symm

theorem mixedAngularAverage_class_invariant (F : Type) [Field F] [NumberField F]
    (I J : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (hclass : ClassGroup.mk F I = ClassGroup.mk F J)
    (t : ℝ) (ht : 0 < t) :
    DedekindZetaZeroFree.AbelianQuotient.Theta.mixedAngularAverage F I t =
      DedekindZetaZeroFree.AbelianQuotient.Theta.mixedAngularAverage F J t := by
  classical
  obtain ⟨a, ha⟩ := principal_of_class F I J hclass
  obtain ⟨d, hd⟩ := principalCenteredShapeCovariance F I J a ha
  unfold mixedAngularAverage
  simp_rw [hd t ht]
  exact (periodicCubeIntegral_translation (mixedRadialTheta F I t)
    (continuous_slice F I t ht) (periodic_slice F I t) d).symm

theorem mixedNegAngularAverage_eq_mixedAngularAverage
    (F : Type) [Field F] [NumberField F]
    (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (t : ℝ) (ht : 0 < t) :
    DedekindZetaZeroFree.AbelianQuotient.Theta.mixedNegAngularAverage F I t =
      DedekindZetaZeroFree.AbelianQuotient.Theta.mixedAngularAverage F I t := by
  classical
  exact periodicCubeIntegral_negation (mixedRadialTheta F I t)
    (continuous_slice F I t ht) (periodic_slice F I t)

end DedekindZetaZeroFree.Hecke
end

-- DedekindZetaZeroFree.Theta.Inversion.MixedPairConstantTermSelfDuality
section
namespace DedekindZetaZeroFree.Hecke

theorem mixedThetaPair_selfdual (F : Type) [Field F] [NumberField F] :
    ∀ t : ℝ, 0 < t →
      (DedekindZetaZeroFree.AbelianQuotient.Theta.mixedThetaPair F).f t =
        (DedekindZetaZeroFree.AbelianQuotient.Theta.mixedThetaPair F).g t := by
  intro t ht
  change (_ : ℂ) * ∑ C : ClassGroup (NumberField.RingOfIntegers F),
      DedekindZetaZeroFree.AbelianQuotient.Theta.mixedAngularAverage F
        (FractionalIdeal.mk0 F
          (DedekindZetaZeroFree.AbelianQuotient.Theta.inverseClassIdealRepresentative F C)) t =
    (_ : ℂ) * ∑ C : ClassGroup (NumberField.RingOfIntegers F),
      DedekindZetaZeroFree.AbelianQuotient.Theta.mixedNegAngularAverage F
        (DedekindZetaZeroFree.AbelianQuotient.Theta.traceDualIdealUnit F
          (FractionalIdeal.mk0 F
            (DedekindZetaZeroFree.AbelianQuotient.Theta.inverseClassIdealRepresentative F C))) t
  refine congrArg₂ (fun a b : ℂ => a * b) rfl ?_
  symm
  calc
    _ = ∑ C : ClassGroup (NumberField.RingOfIntegers F),
        DedekindZetaZeroFree.AbelianQuotient.Theta.mixedAngularAverage F
          (FractionalIdeal.mk0 F
            (DedekindZetaZeroFree.AbelianQuotient.Theta.inverseClassIdealRepresentative F
              (principalTraceDualClassEquiv F C))) t := by
      apply Finset.sum_congr rfl
      intro C _
      rw [mixedNegAngularAverage_eq_mixedAngularAverage F _ t ht]
      exact mixedAngularAverage_class_invariant F _ _
        (mk_traceDual_inverseClassIdealRepresentative F C) t ht
    _ = _ := (principalTraceDualClassEquiv F).sum_comp
      (fun C ↦ DedekindZetaZeroFree.AbelianQuotient.Theta.mixedAngularAverage F
        (FractionalIdeal.mk0 F
          (DedekindZetaZeroFree.AbelianQuotient.Theta.inverseClassIdealRepresentative F C)) t)

@[simp] theorem mixedThetaPair_k (F : Type) [Field F] [NumberField F] :
    (DedekindZetaZeroFree.AbelianQuotient.Theta.mixedThetaPair F).k = 1 := rfl

@[simp] theorem mixedThetaPair_ε (F : Type) [Field F] [NumberField F] :
    (DedekindZetaZeroFree.AbelianQuotient.Theta.mixedThetaPair F).ε = 1 := rfl

@[simp] theorem mixedThetaPair_f₀_eq_g₀ (F : Type) [Field F] [NumberField F] :
    (DedekindZetaZeroFree.AbelianQuotient.Theta.mixedThetaPair F).f₀ =
      (DedekindZetaZeroFree.AbelianQuotient.Theta.mixedThetaPair F).g₀ := rfl

end DedekindZetaZeroFree.Hecke
end

-- BachClassGroup.ThetaA.Pair
section
noncomputable section

open NumberField DedekindZetaZeroFree DedekindZetaZeroFree.AbelianQuotient
  DedekindZetaZeroFree.AbelianQuotient.Theta DedekindZetaZeroFree.Hecke
open scoped nonZeroDivisors ComplexConjugate Classical

namespace Bach.ThetaA

variable (K : Type) [Field K] [NumberField K]

abbrev thetaC (C : ClassGroup (𝓞 K)) (t : ℝ) : ℂ :=
  mixedAngularAverage K (FractionalIdeal.mk0 K (inverseClassIdealRepresentative K C)) t

abbrev thetaD (C : ClassGroup (𝓞 K)) (t : ℝ) : ℂ :=
  mixedNegAngularAverage K
    (traceDualIdealUnit K (FractionalIdeal.mk0 K (inverseClassIdealRepresentative K C))) t

theorem twisted_primal_integrable (a : ClassGroup (𝓞 K) → ℂ) :
    MeasureTheory.LocallyIntegrableOn (fun t ↦ (alpha K : ℂ) *
      ∑ C : ClassGroup (𝓞 K), a C * thetaC K C t) (Set.Ioi 0) := by
  apply (MeasureTheory.locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed).mpr
  intro s hs hsc
  apply MeasureTheory.Integrable.const_mul
  apply MeasureTheory.integrable_finsetSum
  intro C _
  exact ((locallyIntegrableOn_mixedAngularAverage K
    (FractionalIdeal.mk0 K (inverseClassIdealRepresentative K C))).integrableOn_compact_subset
      hs hsc).const_mul (a C)

theorem twisted_dual_integrable (a : ClassGroup (𝓞 K) → ℂ) :
    MeasureTheory.LocallyIntegrableOn (fun t ↦ (alpha K : ℂ) *
      ∑ C : ClassGroup (𝓞 K), a C * thetaD K C t) (Set.Ioi 0) := by
  apply (MeasureTheory.locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed).mpr
  intro s hs hsc
  apply MeasureTheory.Integrable.const_mul
  apply MeasureTheory.integrable_finsetSum
  intro C _
  exact ((locallyIntegrableOn_mixedNegAngularAverage K
    (traceDualIdealUnit K
      (FractionalIdeal.mk0 K (inverseClassIdealRepresentative K C)))).integrableOn_compact_subset
        hs hsc).const_mul (a C)

def twistedPair (a : ClassGroup (𝓞 K) → ℂ) : WeakFEPair ℂ where
  f := fun t ↦ (alpha K : ℂ) * ∑ C : ClassGroup (𝓞 K), a C * thetaC K C t
  g := fun t ↦ (alpha K : ℂ) * ∑ C : ClassGroup (𝓞 K), a C * thetaD K C t
  k := 1
  ε := 1
  f₀ := (alpha K : ℂ) * ∑ C : ClassGroup (𝓞 K), a C
  g₀ := (alpha K : ℂ) * ∑ C : ClassGroup (𝓞 K), a C
  hk := by norm_num
  hε := by norm_num
  hf_int := twisted_primal_integrable K a
  hg_int := twisted_dual_integrable K a
  h_feq := by
    intro x hx
    simp only [Real.rpow_one, one_mul, smul_eq_mul]
    simp_rw [thetaC, thetaD, mixedAngularAverage_poisson K _ x hx]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro C _
    ring
  hf_top := by
    intro r
    have h := (Asymptotics.IsBigO.sum (s := Finset.univ)
      (fun C _ ↦ (mixedAngularAverage_isBigO_rpow K
        (FractionalIdeal.mk0 K (inverseClassIdealRepresentative K C)) r).const_mul_left
          (a C))).const_mul_left (alpha K : ℂ)
    refine h.congr_left (fun t ↦ ?_)
    simp only [Finset.sum_apply, mul_sub, Finset.sum_sub_distrib, mul_one]
  hg_top := by
    intro r
    have h := (Asymptotics.IsBigO.sum (s := Finset.univ)
      (fun C _ ↦ (mixedNegAngularAverage_isBigO_rpow K
        (traceDualIdealUnit K
          (FractionalIdeal.mk0 K (inverseClassIdealRepresentative K C))) r).const_mul_left
            (a C))).const_mul_left (alpha K : ℂ)
    refine h.congr_left (fun t ↦ ?_)
    simp only [Finset.sum_apply, mul_sub, Finset.sum_sub_distrib, mul_one]

@[simp] theorem twistedPair_k (a : ClassGroup (𝓞 K) → ℂ) : (twistedPair K a).k = 1 := rfl
@[simp] theorem twistedPair_ε (a : ClassGroup (𝓞 K) → ℂ) : (twistedPair K a).ε = 1 := rfl
theorem twistedPair_f₀ (a : ClassGroup (𝓞 K) → ℂ) :
    (twistedPair K a).f₀ = (alpha K : ℂ) * ∑ C : ClassGroup (𝓞 K), a C := rfl
theorem twistedPair_g₀ (a : ClassGroup (𝓞 K) → ℂ) :
    (twistedPair K a).g₀ = (alpha K : ℂ) * ∑ C : ClassGroup (𝓞 K), a C := rfl

theorem hasMellin_finset_sum' {s : ℂ} {ι : Type*} (t : Finset ι)
    (f : ι → ℝ → ℂ) (m : ι → ℂ)
    (h : ∀ i ∈ t, HasMellin (f i) s (m i)) :
    HasMellin (fun x => ∑ i ∈ t, f i x) s (∑ i ∈ t, m i) := by
  induction t using Finset.induction with
  | empty =>
      constructor
      · show MeasureTheory.IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1) • (0 : ℂ)) (Set.Ioi 0)
        simp
      · simp [mellin]
  | insert a t ha ih =>
      have hfa := h a (Finset.mem_insert_self a t)
      have hft : ∀ i ∈ t, HasMellin (f i) s (m i) := fun i hi => h i (Finset.mem_insert_of_mem hi)
      have ih' := ih hft
      have hadd := hasMellin_add hfa.1 ih'.1
      rw [hfa.2, ih'.2] at hadd
      convert hadd using 2
      · exact Finset.sum_insert ha
      · exact Finset.sum_insert ha

theorem hasMellin_congr_Ioi {f g : ℝ → ℂ} {s m : ℂ} (h : Set.EqOn f g (Set.Ioi 0))
    (hf : HasMellin f s m) : HasMellin g s m := by
  have h' : Set.EqOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) • f t) (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) • g t)
      (Set.Ioi 0) := fun t ht ↦ by simp only [h ht]
  refine ⟨MeasureTheory.IntegrableOn.congr_fun hf.1 h' measurableSet_Ioi, ?_⟩
  rw [← hf.2]
  exact (MeasureTheory.setIntegral_congr_fun measurableSet_Ioi h').symm

theorem hasMellin_twisted_f (a : ClassGroup (𝓞 K) → ℂ) {s : ℂ} (hs : 1 < s.re) :
    HasMellin (fun t : ℝ ↦ (twistedPair K a).f t - (twistedPair K a).f₀) s
      (zetaGammaFactor K s * ∑ C : ClassGroup (𝓞 K), a C * partialDedekindZeta K C s) := by
  have hfun : (fun t : ℝ ↦ (twistedPair K a).f t - (twistedPair K a).f₀) =
      (fun t => ∑ C : ClassGroup (𝓞 K), a C • ((alpha K : ℂ) * (thetaC K C t - 1))) := by
    funext t
    change (alpha K : ℂ) * ∑ C : ClassGroup (𝓞 K), a C * thetaC K C t -
      (alpha K : ℂ) * ∑ C : ClassGroup (𝓞 K), a C = _
    simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro C _
    ring
  rw [hfun]
  have h := hasMellin_finset_sum' (Finset.univ : Finset (ClassGroup (𝓞 K)))
    (fun C t => a C • ((alpha K : ℂ) * (thetaC K C t - 1)))
    (fun C => a C • (zetaGammaFactor K s * partialDedekindZeta K C s))
    (fun C _ => by
      have h1 := hasMellin_classTheta K C hs
      have h2 := hasMellin_const_smul h1.1 (a C)
      rw [h1.2] at h2
      exact h2)
  convert h using 1
  simp only [smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro C _
  ring

theorem thetaD_eq (C : ClassGroup (𝓞 K)) {t : ℝ} (ht : 0 < t) :
    thetaD K C t = thetaC K (principalTraceDualClassEquiv K C) t := by
  unfold thetaD thetaC
  rw [mixedNegAngularAverage_eq_mixedAngularAverage K _ t ht]
  exact mixedAngularAverage_class_invariant K _ _
    (mk_traceDual_inverseClassIdealRepresentative K C) t ht

theorem twistedPair_f_apply (a : ClassGroup (𝓞 K) → ℂ) (t : ℝ) :
    (twistedPair K a).f t = (alpha K : ℂ) * ∑ C : ClassGroup (𝓞 K), a C * thetaC K C t := rfl
theorem twistedPair_g_apply (a : ClassGroup (𝓞 K) → ℂ) (t : ℝ) :
    (twistedPair K a).g t = (alpha K : ℂ) * ∑ C : ClassGroup (𝓞 K), a C * thetaD K C t := rfl

theorem traceDual_invol (C : ClassGroup (𝓞 K)) :
    (principalTraceDualClass K)⁻¹ * ((principalTraceDualClass K)⁻¹ * C⁻¹)⁻¹ = C := by
  rw [mul_inv_rev, inv_inv, inv_inv, mul_comm C, inv_mul_cancel_left]

theorem sum_thetaD (a : ClassGroup (𝓞 K) → ℂ) {t : ℝ} (ht : 0 < t) :
    ∑ C : ClassGroup (𝓞 K), a C * thetaD K C t =
      ∑ C : ClassGroup (𝓞 K), a ((principalTraceDualClass K)⁻¹ * C⁻¹) * thetaC K C t := by
  rw [← (principalTraceDualClassEquiv K).sum_comp
    (fun C ↦ a ((principalTraceDualClass K)⁻¹ * C⁻¹) * thetaC K C t)]
  apply Finset.sum_congr rfl
  intro C _
  rw [thetaD_eq K C ht]
  simp only [principalTraceDualClassEquiv_apply, traceDual_invol]

theorem sum_traceDual (a : ClassGroup (𝓞 K) → ℂ) :
    ∑ C : ClassGroup (𝓞 K), a C =
      ∑ C : ClassGroup (𝓞 K), a ((principalTraceDualClass K)⁻¹ * C⁻¹) := by
  rw [← (principalTraceDualClassEquiv K).sum_comp
    (fun C ↦ a ((principalTraceDualClass K)⁻¹ * C⁻¹))]
  apply Finset.sum_congr rfl
  intro C _
  simp only [principalTraceDualClassEquiv_apply, traceDual_invol]

theorem hasMellin_twisted_g (a : ClassGroup (𝓞 K) → ℂ) {s : ℂ} (hs : 1 < s.re) :
    HasMellin (fun t : ℝ ↦ (twistedPair K a).g t - (twistedPair K a).g₀) s
      (zetaGammaFactor K s * ∑ C : ClassGroup (𝓞 K),
        a ((principalTraceDualClass K)⁻¹ * C⁻¹) * partialDedekindZeta K C s) := by
  have h := hasMellin_twisted_f K (fun C ↦ a ((principalTraceDualClass K)⁻¹ * C⁻¹)) hs
  refine hasMellin_congr_Ioi ?_ h
  intro t ht
  have ht' : (0 : ℝ) < t := ht
  simp only [twistedPair_f_apply, twistedPair_g_apply, twistedPair_f₀, twistedPair_g₀]
  rw [sum_thetaD K a ht', ← sum_traceDual K a]

theorem twistedPair_Λ (a : ClassGroup (𝓞 K) → ℂ) {s : ℂ} (hs : 1 < s.re) :
    (twistedPair K a).Λ s =
      zetaGammaFactor K s * ∑ C : ClassGroup (𝓞 K), a C * partialDedekindZeta K C s := by
  have h1 := (twistedPair K a).hasMellin (s := s) (by simpa using hs)
  exact h1.2.symm.trans (hasMellin_twisted_f K a hs).2

theorem twistedPair_symm_Λ (a : ClassGroup (𝓞 K) → ℂ) {s : ℂ} (hs : 1 < s.re) :
    (twistedPair K a).symm.Λ s =
      zetaGammaFactor K s * ∑ C : ClassGroup (𝓞 K),
        a ((principalTraceDualClass K)⁻¹ * C⁻¹) * partialDedekindZeta K C s := by
  have h1 := (twistedPair K a).symm.hasMellin (s := s) (by simpa using hs)
  exact h1.2.symm.trans (hasMellin_twisted_g K a hs).2

end Bach.ThetaA
end
end

-- BachClassGroup.ThetaA.Series
section
noncomputable section

open NumberField DedekindZetaZeroFree DedekindZetaZeroFree.AbelianQuotient
  DedekindZetaZeroFree.AbelianQuotient.Theta
open scoped nonZeroDivisors ComplexConjugate Classical

namespace Bach.ThetaA

variable (K : Type) [Field K] [NumberField K]

theorem hasSum_class_twist (a : ClassGroup (𝓞 K) → ℂ) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun I : (Ideal (𝓞 K))⁰ ↦
        a (ClassGroup.mk0 I) * ((Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (-s)))
      (∑ C : ClassGroup (𝓞 K), a C * partialDedekindZeta K C s) := by
  have h : ∀ C ∈ (Finset.univ : Finset (ClassGroup (𝓞 K))),
      HasSum (fun I : (Ideal (𝓞 K))⁰ ↦ if ClassGroup.mk0 I = C then
        a C * ((Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (-s)) else 0)
        (a C * partialDedekindZeta K C s) := by
    intro C _
    have h1 := (hasSum_inverseIdealClass_inverseNormPower K C hs).mul_left (a C)
    have hz : ∀ I ∉ Set.range (Subtype.val : {I : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 I = C} → _),
        (fun I : (Ideal (𝓞 K))⁰ ↦ if ClassGroup.mk0 I = C then
          a C * ((Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (-s)) else 0) I = 0 := by
      intro I hI
      have hne : ¬ ClassGroup.mk0 I = C := fun hC ↦ hI ⟨⟨I, hC⟩, rfl⟩
      exact ite_eq_right hne
    refine (Function.Injective.hasSum_iff Subtype.val_injective hz).mp ?_
    convert h1 using 1
    funext I
    exact ite_eq_left I.2
  convert hasSum_sum h using 1
  funext I
  symm
  rw [Finset.sum_eq_single (ClassGroup.mk0 I)]
  · rw [ite_eq_left rfl]
  · intro C _ hC
    rw [ite_eq_right (Ne.symm hC)]
  · intro hI
    exact absurd (Finset.mem_univ _) hI

theorem hasSum_ideal_twist (a : ClassGroup (𝓞 K) → ℂ) (χ : Ideal (𝓞 K) → ℂ) (hχ0 : χ ⊥ = 0)
    (hχ : ∀ I : (Ideal (𝓞 K))⁰, χ (I : Ideal (𝓞 K)) = a (ClassGroup.mk0 I))
    {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun I : Ideal (𝓞 K) ↦ χ I * (I.absNorm : ℂ) ^ (-s))
      (∑ C : ClassGroup (𝓞 K), a C * partialDedekindZeta K C s) := by
  have h := hasSum_class_twist K a hs
  have hz : ∀ I ∉ Set.range (Subtype.val : (Ideal (𝓞 K))⁰ → Ideal (𝓞 K)),
      (fun I : Ideal (𝓞 K) ↦ χ I * (I.absNorm : ℂ) ^ (-s)) I = 0 := by
    intro I hI
    have hbot : I = ⊥ := by
      by_contra h0
      exact hI ⟨⟨I, mem_nonZeroDivisors_iff_ne_zero.mpr h0⟩, rfl⟩
    subst hbot
    show χ ⊥ * _ = 0
    rw [hχ0, zero_mul]
  refine (Function.Injective.hasSum_iff Subtype.val_injective hz).mp ?_
  convert h using 1
  funext I
  show χ (I : Ideal (𝓞 K)) * _ = _
  rw [hχ I]

theorem natCast_cpow_conj (n : ℕ) (s : ℂ) : conj ((n : ℂ) ^ (conj s)) = (n : ℂ) ^ s := by
  have h := Complex.cpow_conj (n : ℂ) (conj s)
    (by rw [Complex.natCast_arg]; exact Real.pi_ne_zero.symm)
  rw [Complex.conj_conj, Complex.conj_natCast] at h
  exact h.symm

theorem partialDedekindZeta_conj (C : ClassGroup (𝓞 K)) (s : ℂ) :
    conj (partialDedekindZeta K C (conj s)) = partialDedekindZeta K C s := by
  unfold partialDedekindZeta LSeries
  refine (Complex.conj_tsum _).trans (tsum_congr fun n ↦ ?_)
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, map_div₀, Complex.conj_natCast,
      natCast_cpow_conj]

theorem zetaGammaFactor_conj (s : ℂ) :
    conj (zetaGammaFactor K (conj s)) = zetaGammaFactor K s := by
  unfold zetaGammaFactor
  have hd : ((|NumberField.discr K| : ℤ) : ℂ) = ((|NumberField.discr K|.toNat : ℕ) : ℂ) := by
    have h : (|NumberField.discr K| : ℤ) = ((|NumberField.discr K|.toNat : ℕ) : ℤ) :=
      (Int.toNat_of_nonneg (abs_nonneg _)).symm
    calc ((|NumberField.discr K| : ℤ) : ℂ)
        = (((|NumberField.discr K|.toNat : ℕ) : ℤ) : ℂ) := congrArg _ h
      _ = _ := Int.cast_natCast _
  have h2 : conj s / 2 = conj (s / 2) := by rw [map_div₀, Complex.conj_ofNat]
  rw [hd, h2]
  simp only [map_mul, map_pow, Complex.Gammaℝ_conj, Complex.Gammaℂ_conj, Complex.conj_conj,
    natCast_cpow_conj]

end Bach.ThetaA
end
end

-- BachClassGroup.ThetaA
section
noncomputable section

open NumberField DedekindZetaZeroFree DedekindZetaZeroFree.AbelianQuotient
  DedekindZetaZeroFree.AbelianQuotient.Theta DedekindZetaZeroFree.Hecke
open scoped nonZeroDivisors ComplexConjugate Classical

namespace Bach

variable (K : Type) [Field K] [NumberField K]

theorem evenCharFactorsA : EvenCharFactors K := by
  intro χ hχ
  have hspan : ∀ α : 𝓞 K, α ≠ 0 → χ.toFun (Ideal.span {α}) = 1 :=
    fun α hα ↦ hχ α hα Submodule.mem_top
  have hne : ∀ I : (Ideal (𝓞 K))⁰, χ.toFun (I : Ideal (𝓞 K)) ≠ 0 := by
    intro I h
    rcases (χ.eq_zero_iff' _).mp h with h0 | h0
    · exact (mem_nonZeroDivisors_iff_ne_zero.mp I.2) h0
    · exact h0 (by simp)
  have hwd : ∀ I J : (Ideal (𝓞 K))⁰, ClassGroup.mk0 I = ClassGroup.mk0 J →
      χ.toFun (I : Ideal (𝓞 K)) = χ.toFun (J : Ideal (𝓞 K)) := by
    intro I J h
    obtain ⟨x, y, hx, hy, hxy⟩ := ClassGroup.mk0_eq_mk0_iff.mp h
    have h2 := congrArg χ.toFun hxy
    rw [χ.map_mul', χ.map_mul', hspan x hx, hspan y hy, one_mul, one_mul] at h2
    exact h2
  have hspec : ∀ C : ClassGroup (𝓞 K),
      ClassGroup.mk0 (Classical.choose (ClassGroup.mk0_surjective (R := 𝓞 K) C)) = C :=
    fun C ↦ Classical.choose_spec (ClassGroup.mk0_surjective (R := 𝓞 K) C)
  let ψ₀ : ClassGroup (𝓞 K) →* ℂ :=
    { toFun := fun C ↦ χ.toFun
        ((Classical.choose (ClassGroup.mk0_surjective (R := 𝓞 K) C) : (Ideal (𝓞 K))⁰) :
          Ideal (𝓞 K))
      map_one' := by
        have h1 := hwd (Classical.choose (ClassGroup.mk0_surjective (R := 𝓞 K) 1)) 1
          (by rw [hspec, map_one])
        rw [h1, Submonoid.coe_one, Ideal.one_eq_top]
        exact χ.map_top'
      map_mul' := by
        intro C D
        have h1 := hwd (Classical.choose (ClassGroup.mk0_surjective (R := 𝓞 K) (C * D)))
          (Classical.choose (ClassGroup.mk0_surjective (R := 𝓞 K) C) *
            Classical.choose (ClassGroup.mk0_surjective (R := 𝓞 K) D))
          (by rw [hspec, map_mul, hspec, hspec])
        rw [h1, Submonoid.coe_mul]
        exact χ.map_mul' _ _ }
  refine ⟨ψ₀.toHomUnits, fun I ↦ ?_⟩
  rw [MonoidHom.coe_toHomUnits]
  exact (hwd _ I (hspec _)).symm

namespace ThetaA

theorem conj_symm_of_core {M N : ℂ → ℂ} (hM : Differentiable ℂ M) (hN : Differentiable ℂ N)
    (hFE : ∀ s, M (1 - s) = N s) {c : ℂ}
    (hc : ∀ s : ℂ, 1 < s.re → conj (M (conj s)) = c * N s) :
    ∀ s, conj (M (1 - conj s)) = c * M s := by
  have hM' : Differentiable ℂ (conj ∘ M ∘ conj) := fun z ↦ by
    have h := (hM (conj z)).conj_conj
    rwa [Complex.conj_conj] at h
  have hcN : Differentiable ℂ (fun s ↦ c * N s) := hN.const_mul c
  have heq : (conj ∘ M ∘ conj) = fun s ↦ c * N s := by
    apply AnalyticOnNhd.eq_of_eventuallyEq (𝕜 := ℂ) (z₀ := (2 : ℂ))
      (Complex.analyticOnNhd_univ_iff_differentiable.mpr hM')
      (Complex.analyticOnNhd_univ_iff_differentiable.mpr hcN)
    have hopen : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    have h2 : (2 : ℂ) ∈ {s : ℂ | 1 < s.re} := by
      show (1 : ℝ) < (2 : ℂ).re
      norm_num
    filter_upwards [hopen.mem_nhds h2] with s hs
    exact hc s hs
  intro s
  have h1 := congrFun heq (1 - s)
  simp only [Function.comp_apply, map_sub, map_one] at h1
  rw [h1, ← hFE (1 - s), sub_sub_cancel]

theorem poleCleared_eq (P : WeakFEPair ℂ) (hk : P.k = 1) (hε : P.ε = 1) {s : ℂ}
    (h0 : s ≠ 0) (h1 : s ≠ 1) :
    s * (s - 1) * P.Λ₀ s - (s - 1) * P.f₀ + s * P.g₀ = s * (s - 1) * P.Λ s := by
  rw [P.Λ₀_eq s, hk, hε]
  have h1' : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  simp only [smul_eq_mul, Complex.ofReal_one]
  field_simp
  ring

theorem poleCleared_FE (P : WeakFEPair ℂ) (hk : P.k = 1) (hε : P.ε = 1) (s : ℂ) :
    (1 - s) * ((1 - s) - 1) * P.Λ₀ (1 - s) - ((1 - s) - 1) * P.f₀ + (1 - s) * P.g₀ =
      s * (s - 1) * P.symm.Λ₀ s - (s - 1) * P.g₀ + s * P.f₀ := by
  have h := P.functional_equation₀ s
  rw [hk, hε, one_smul, Complex.ofReal_one] at h
  rw [h]
  ring

theorem norm_char_eq_one (ψ : ClassGroup (𝓞 K) →* ℂˣ) (C : ClassGroup (𝓞 K)) :
    ‖(ψ C : ℂ)‖ = 1 := by
  have h : (ψ C) ^ Fintype.card (ClassGroup (𝓞 K)) = 1 := by
    rw [← map_pow, pow_card_eq_one, map_one]
  have h2 : (ψ C : ℂ) ^ Fintype.card (ClassGroup (𝓞 K)) = 1 := by
    rw [← Units.val_pow_eq_pow_val, h, Units.val_one]
  exact Complex.norm_eq_one_of_pow_eq_one h2 Fintype.card_ne_zero

theorem isCompletedL_of (χ : RayClassCharacter K ⊤) (ψ : ClassGroup (𝓞 K) →* ℂˣ)
    (hψ : ∀ I : (Ideal (𝓞 K))⁰, χ (I : Ideal (𝓞 K)) = (ψ (ClassGroup.mk0 I) : ℂ))
    (q : ℂ → ℂ) (hq : ∀ s, conj (q (conj s)) = q s)
    (hqχ : ∀ s, q s = if χ.IsPrincipal then s * (s - 1) else 1)
    {M N : ℂ → ℂ} (hM : Differentiable ℂ M) (hN : Differentiable ℂ N)
    (hFE : ∀ s, M (1 - s) = N s)
    (hMs : ∀ s : ℂ, 1 < s.re → M s = q s * (zetaGammaFactor K s *
      ∑ C : ClassGroup (𝓞 K), (ψ C : ℂ) * partialDedekindZeta K C s))
    (hNs : ∀ s : ℂ, 1 < s.re → N s = q s * (zetaGammaFactor K s *
      ∑ C : ClassGroup (𝓞 K), (ψ ((principalTraceDualClass K)⁻¹ * C⁻¹) : ℂ) *
        partialDedekindZeta K C s)) :
    IsCompletedL K χ M where
  differentiable := hM
  functional_equation := by
    refine ⟨(ψ (principalTraceDualClass K) : ℂ), norm_char_eq_one K ψ _, ?_⟩
    apply conj_symm_of_core hM hN hFE
    intro s hs
    have hs' : 1 < (conj s).re := by rwa [Complex.conj_re]
    have hterm : ∀ C : ClassGroup (𝓞 K), conj (ψ C : ℂ) =
        (ψ (principalTraceDualClass K) : ℂ) * (ψ ((principalTraceDualClass K)⁻¹ * C⁻¹) : ℂ) := by
      intro C
      rw [map_mul, map_inv, map_inv, Units.val_mul, Units.val_inv_eq_inv_val,
        Units.val_inv_eq_inv_val, ← Complex.inv_eq_conj (norm_char_eq_one K ψ C),
        mul_inv_cancel_left₀ (Units.ne_zero _)]
    rw [hMs (conj s) hs', hNs s hs]
    simp only [map_mul, map_sum, hq, zetaGammaFactor_conj, partialDedekindZeta_conj, hterm]
    simp only [mul_assoc, ← Finset.mul_sum]
    ring
  eq_series := by
    intro s hs
    have h0 : χ.toFun ⊥ = 0 := (χ.eq_zero_iff' ⊥).mpr (Or.inl rfl)
    have hsum := hasSum_ideal_twist K (fun C ↦ (ψ C : ℂ)) χ.toFun h0 hψ hs
    rw [hMs s hs, hqχ s]
    have ht : ∑' I : Ideal (𝓞 K), χ I * (I.absNorm : ℂ) ^ (-s) =
        ∑ C : ClassGroup (𝓞 K), (ψ C : ℂ) * partialDedekindZeta K C s := hsum.tsum_eq
    rw [ht]
    ring

end ThetaA

open ThetaA

theorem thetaPackageGrowthA (χ : RayClassCharacter K ⊤) (hχ : ERH.IsEvenRayChar χ) :
    ∃ Λ : ℂ → ℂ, IsCompletedL K χ Λ ∧ ThetaGrowth Λ := by
  obtain ⟨ψ, hψ⟩ := evenCharFactorsA K χ hχ
  obtain ⟨P, hP⟩ : ∃ P : WeakFEPair ℂ, P = twistedPair K (fun C ↦ (ψ C : ℂ)) := ⟨_, rfl⟩
  have hk : P.k = 1 := by rw [hP]; rfl
  have hε : P.ε = 1 := by rw [hP]; rfl
  have hk' : P.symm.k = 1 := hk
  have hε' : P.symm.ε = 1 := by rw [WeakFEPair.symm_ε, hε, inv_one]
  have hΛ : ∀ s : ℂ, 1 < s.re → P.Λ s = zetaGammaFactor K s *
      ∑ C : ClassGroup (𝓞 K), (ψ C : ℂ) * partialDedekindZeta K C s := by
    intro s hs
    rw [hP]
    exact twistedPair_Λ K _ hs
  have hΛ' : ∀ s : ℂ, 1 < s.re → P.symm.Λ s = zetaGammaFactor K s *
      ∑ C : ClassGroup (𝓞 K), (ψ ((principalTraceDualClass K)⁻¹ * C⁻¹) : ℂ) *
        partialDedekindZeta K C s := by
    intro s hs
    rw [hP]
    exact twistedPair_symm_Λ K _ hs
  have hne : ∀ s : ℂ, 1 < s.re → s ≠ 0 ∧ s ≠ 1 := by
    intro s hs
    constructor
    · rintro rfl
      simp at hs
      linarith
    · rintro rfl
      simp at hs
  by_cases hp : χ.IsPrincipal
  · refine ⟨fun s ↦ s * (s - 1) * P.Λ₀ s - (s - 1) * P.f₀ + s * P.g₀, ?_, thetaGrowth_cleared P⟩
    refine isCompletedL_of K χ ψ hψ (fun s ↦ s * (s - 1)) ?_ ?_
      (N := fun s ↦ s * (s - 1) * P.symm.Λ₀ s - (s - 1) * P.g₀ + s * P.f₀) ?_ ?_ ?_ ?_ ?_
    · intro s
      simp only [map_mul, map_sub, map_one, Complex.conj_conj]
    · intro s
      rw [ite_eq_left hp]
    · exact (((differentiable_id.mul (differentiable_id.sub_const 1)).mul
        P.differentiable_Λ₀).sub ((differentiable_id.sub_const 1).mul_const _)).add
          (differentiable_id.mul_const _)
    · exact (((differentiable_id.mul (differentiable_id.sub_const 1)).mul
        P.symm.differentiable_Λ₀).sub ((differentiable_id.sub_const 1).mul_const _)).add
          (differentiable_id.mul_const _)
    · intro s
      exact poleCleared_FE P hk hε s
    · intro s hs
      show s * (s - 1) * P.Λ₀ s - (s - 1) * P.f₀ + s * P.g₀ = s * (s - 1) * _
      rw [poleCleared_eq P hk hε (hne s hs).1 (hne s hs).2, hΛ s hs]
    · intro s hs
      have h := poleCleared_eq P.symm hk' hε' (hne s hs).1 (hne s hs).2
      rw [WeakFEPair.symm_f₀, WeakFEPair.symm_g₀] at h
      show s * (s - 1) * P.symm.Λ₀ s - (s - 1) * P.g₀ + s * P.f₀ = s * (s - 1) * _
      rw [h, hΛ' s hs]
  ·
    have hex : ∃ C₀ : ClassGroup (𝓞 K), (ψ C₀ : ℂ) ≠ 1 := by
      by_contra hall
      push Not at hall
      apply hp
      intro I hI _
      have h := hψ ⟨I, mem_nonZeroDivisors_iff_ne_zero.mpr hI⟩
      rw [hall] at h
      exact h
    obtain ⟨C₀, hC₀⟩ := hex
    have hsum : ∑ C : ClassGroup (𝓞 K), (ψ C : ℂ) = 0 := by
      have e := Equiv.sum_comp (Equiv.mulLeft C₀) (fun C ↦ (ψ C : ℂ))
      have h1 : (ψ C₀ : ℂ) * ∑ C : ClassGroup (𝓞 K), (ψ C : ℂ) =
          ∑ C : ClassGroup (𝓞 K), (ψ C : ℂ) := by
        rw [Finset.mul_sum, ← e]
        apply Finset.sum_congr rfl
        intro C _
        rw [Equiv.coe_mulLeft, map_mul, Units.val_mul]
      have h2 : ((ψ C₀ : ℂ) - 1) * ∑ C : ClassGroup (𝓞 K), (ψ C : ℂ) = 0 := by
        rw [sub_mul, one_mul, h1, sub_self]
      exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hC₀)
    have hf0 : P.f₀ = 0 := by
      rw [hP, twistedPair_f₀, hsum, mul_zero]
    have hg0 : P.g₀ = 0 := by
      rw [hP, twistedPair_g₀, hsum, mul_zero]
    have hΛ₀ : ∀ s, P.Λ₀ s = P.Λ s := by
      intro s
      rw [P.Λ₀_eq s, hf0, hg0, smul_zero, smul_zero, add_zero, add_zero]
    have hΛ₀' : ∀ s, P.symm.Λ₀ s = P.symm.Λ s := by
      intro s
      rw [P.symm.Λ₀_eq s, WeakFEPair.symm_f₀, WeakFEPair.symm_g₀, hf0, hg0, smul_zero, smul_zero, add_zero, add_zero]
    refine ⟨P.Λ₀, ?_, thetaGrowth_modif P⟩
    refine isCompletedL_of K χ ψ hψ (fun _ ↦ 1) ?_ ?_ (N := P.symm.Λ₀) ?_ ?_ ?_ ?_ ?_
    · intro s
      simp only [map_one]
    · intro s
      rw [ite_eq_right hp]
    · exact P.differentiable_Λ₀
    · exact P.symm.differentiable_Λ₀
    · intro s
      have h := P.functional_equation₀ s
      rw [hk, hε, one_smul, Complex.ofReal_one] at h
      exact h
    · intro s hs
      rw [hΛ₀ s, hΛ s hs, one_mul]
    · intro s hs
      rw [hΛ₀' s, hΛ' s hs, one_mul]


theorem thetaPackageA : ThetaPackage K := fun χ hχ =>
  (thetaPackageGrowthA K χ hχ).imp fun _ h => h.1

end Bach
end
end
