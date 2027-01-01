import Mathlib
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.Defs
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.BlockElim
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.WeightedX
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.WeightedXBasis
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.WeightedXTrunc
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.WeightedXRow
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.WeightedXRowSum

open MeasureTheory Filter Topology BigOperators
open scoped Classical

namespace GeoFreeBdy
namespace IntProj

open WeightedX BlockElim

/-! ### Component extraction and `μtot` inner product formula -/

lemma inner_HSpace_eq_sum {Ω : Set ℂ} {D : WeightData Ω} (f g : HSpace D) :
    @inner ℝ (HSpace D) _ f g =
      (∫ z, comp0 f z * comp0 g z ∂μχ D) +
      (∫ z, comp1 f z * comp1 g z ∂μw D) +
      (∫ z, comp2 f z * comp2 g z ∂μw D) := by
  rw [L2.inner_def]
  have hint : Integrable (fun p : Fin 3 × ℂ => f p * g p) (μtot D) :=
    (L2.integrable_inner f g).congr (Filter.Eventually.of_forall fun p => by
      change @inner ℝ ℝ _ (f p) (g p) = f p * g p; simp [mul_comm])
  have hrew : ∫ p, @inner ℝ ℝ _ (f p) (g p) ∂μtot D = ∫ p, f p * g p ∂μtot D :=
    integral_congr_ae (Filter.Eventually.of_forall fun p => by simp [mul_comm])
  rw [hrew]
  have hsplit : ∀ {ν₁ ν₂ : Measure (Fin 3 × ℂ)}, Integrable (fun p => f p * g p) (ν₁ + ν₂) →
      ∫ p, f p * g p ∂(ν₁ + ν₂) = (∫ p, f p * g p ∂ν₁) + ∫ p, f p * g p ∂ν₂ := fun hi =>
    integral_add_measure (hi.mono_measure (Measure.le_add_right le_rfl))
      (hi.mono_measure (Measure.le_add_left le_rfl))
  have hm_slice : ∀ (j : Fin 3) {ν : Measure ℂ},
      Integrable (fun p : Fin 3 × ℂ => f p * g p) (ν.map (Prod.mk j)) →
      ∫ p, f p * g p ∂(ν.map (Prod.mk j)) = ∫ z, f (j, z) * g (j, z) ∂ν := fun j {ν} hi =>
    integral_map (measurable_prodMk_left (x := j)).aemeasurable hi.aestronglyMeasurable
  have h_eq : ∫ p, f p * g p ∂μtot D =
      ∫ p, f p * g p ∂((μχ D).map (Prod.mk 0) + (μw D).map (Prod.mk 1) + (μw D).map (Prod.mk 2)) := rfl
  have hint' : Integrable (fun p : Fin 3 × ℂ => f p * g p)
      ((μχ D).map (Prod.mk 0) + (μw D).map (Prod.mk 1) + (μw D).map (Prod.mk 2)) := hint
  rw [h_eq, hsplit hint', hsplit (hint'.mono_measure (Measure.le_add_right le_rfl)),
    hm_slice 0 ((hint'.mono_measure (Measure.le_add_right le_rfl)).mono_measure (Measure.le_add_right le_rfl)),
    hm_slice 1 ((hint'.mono_measure (Measure.le_add_right le_rfl)).mono_measure (Measure.le_add_left le_rfl)),
    hm_slice 2 (hint'.mono_measure (Measure.le_add_left le_rfl))]
  rfl

lemma memLp_comp0 {Ω : Set ℂ} {D : WeightData Ω} (f : HSpace D) : MemLp (comp0 f) 2 (μχ D) := by
  have hm : Measurable (Prod.mk (0 : Fin 3) : ℂ → Fin 3 × ℂ) := measurable_prodMk_left
  have hq : QuasiMeasurePreserving (Prod.mk (0 : Fin 3)) (μχ D) (μtot D) :=
    ⟨hm.aemeasurable, by
      unfold μtot
      exact Measure.AbsolutelyContinuous.trans Measure.AbsolutelyContinuous.rfl
        ((Measure.le_add_right le_rfl).trans (Measure.le_add_right le_rfl)).absolutelyContinuous⟩
  have h1 : Integrable (fun p : Fin 3 × ℂ => ‖f p‖ ^ 2) (μtot D) :=
    (memLp_two_iff_integrable_sq (Lp.memLp f).aestronglyMeasurable.norm).mp (Lp.memLp f).norm
  have h2 : Integrable (fun z => ‖f (0, z)‖ ^ 2) (μχ D) := by
    have hmap : Integrable (fun p : Fin 3 × ℂ => ‖f p‖ ^ 2) ((μχ D).map (Prod.mk 0)) :=
      h1.mono_measure ((Measure.le_add_right le_rfl).trans (Measure.le_add_right le_rfl))
    exact hmap.comp_measurable hm
  have hasm : AEStronglyMeasurable (comp0 f) (μχ D) := (Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving hq
  exact (memLp_norm_iff hasm).mp ((memLp_two_iff_integrable_sq hasm.norm).mpr h2)

lemma norm_comp0_le {Ω : Set ℂ} {D : WeightData Ω} (f : HSpace D) :
    ∫ z, comp0 f z ^ 2 ∂μχ D ≤ ‖f‖ ^ 2 := by
  have h := inner_HSpace_eq_sum f f
  rw [real_inner_self_eq_norm_sq] at h
  have h1 : 0 ≤ ∫ z, comp1 f z * comp1 f z ∂μw D := integral_nonneg fun z => mul_self_nonneg _
  have h2 : 0 ≤ ∫ z, comp2 f z * comp2 f z ∂μw D := integral_nonneg fun z => mul_self_nonneg _
  have h0 : ∫ z, comp0 f z * comp0 f z ∂μχ D = ∫ z, comp0 f z ^ 2 ∂μχ D :=
    integral_congr_ae (Filter.Eventually.of_forall fun _ => by ring)
  linarith

lemma isFiniteMeasure_μχ {Ω : Set ℂ} (hΩ : SmoothDom Ω) (D : WeightData Ω) :
    IsFiniteMeasure (μχ D) := by
  constructor
  unfold μχ
  obtain ⟨M, hM⟩ := hΩ.2.2.1.exists_bound_of_continuousOn D.hχ_cd.continuous.continuousOn
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  calc ∫⁻ z in Ω, ENNReal.ofReal ((2 * Real.pi)⁻¹ * D.χ z)
      ≤ ∫⁻ _ in Ω, ENNReal.ofReal ((2 * Real.pi)⁻¹ * max M 0) :=
        setLIntegral_mono' hΩ.1.measurableSet fun z hz =>
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
            (((le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans (hM z (subset_closure hz)))).trans
              (le_max_left _ _)) (by positivity))
    _ = ENNReal.ofReal ((2 * Real.pi)⁻¹ * max M 0) * volume Ω := by rw [setLIntegral_const]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((measure_mono subset_closure).trans_lt hΩ.2.2.1.measure_lt_top)

lemma integral_chi_mul_eq_μχ {Ω : Set ℂ} (hΩ : SmoothDom Ω) (D : WeightData Ω)
    {g : ℂ → ℝ} :
    ∫ z, g z ∂μχ D = (2 * Real.pi)⁻¹ * ∫ z in Ω, D.χ z * g z := by
  change ∫ z, g z ∂(volume.restrict Ω).withDensity (fun z => ENNReal.ofReal ((2 * Real.pi)⁻¹ * D.χ z)) = _
  rw [integral_withDensity_eq_integral_toReal_smul
    (f := fun z => ENNReal.ofReal ((2 * Real.pi)⁻¹ * D.χ z))
    ((measurable_const.mul (measurable_χ D)).ennreal_ofReal)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  rw [← integral_const_mul]
  refine setIntegral_congr_fun hΩ.1.measurableSet fun z hz => ?_
  have hpos : 0 ≤ (2 * Real.pi)⁻¹ * D.χ z :=
    mul_nonneg (by positivity) (D.hχ_pos z (subset_closure hz)).le
  rw [ENNReal.toReal_ofReal hpos, smul_eq_mul]; ring

/-! ### Riesz representative of `V ↦ (2π)⁻¹ ∫_Ω χ Hε V` in `XSub hΩ D` -/

lemma exists_riesz_H {Ω : Set ℂ} (hΩ : SmoothDom Ω) (D : WeightData Ω)
    {Hε : ℂ → ℝ} (hHε : ContDiff ℝ smTop Hε) :
    ∃ uH : XSub hΩ D, ∀ V : XSub hΩ D,
      @inner ℝ (XSub hΩ D) _ uH V = ∫ z, Hε z * comp0 V.1 z ∂μχ D := by
  have : IsFiniteMeasure (μχ D) := isFiniteMeasure_μχ hΩ D
  obtain ⟨M, hM⟩ := hΩ.2.2.1.exists_bound_of_continuousOn hHε.continuous.continuousOn
  have hH_l2 : MemLp Hε 2 (μχ D) := by
    have hbd : ∀ᵐ z ∂μχ D, ‖Hε z‖ ≤ max M 0 := by
      have hae_Ω : ∀ᵐ z ∂μχ D, z ∈ Ω := by
        unfold μχ; exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem hΩ.1.measurableSet)
      exact hae_Ω.mono fun z hz => (hM z (subset_closure hz)).trans (le_max_left _ _)
    exact MemLp.of_bound hHε.continuous.aestronglyMeasurable (max M 0) hbd
  have hH_sq_nn : 0 ≤ ∫ z, Hε z ^ 2 ∂μχ D := integral_nonneg fun _ => sq_nonneg _
  let C_H : ℝ := Real.sqrt (∫ z, Hε z ^ 2 ∂μχ D)
  have hCS : ∀ V : XSub hΩ D, |∫ z, Hε z * comp0 V.1 z ∂μχ D| ≤ C_H * ‖V‖ := fun V => by
    have hV0 := memLp_comp0 V.1
    have hle := norm_integral_le_integral_norm (fun z => Hε z * comp0 V.1 z) (μ := μχ D)
    have hhold := integral_mul_norm_le_Lp_mul_Lq (p := 2) (q := 2) (μ := μχ D)
      (by constructor <;> norm_num) hH_l2 hV0
    have hr1 : (∫ z, ‖Hε z‖ ^ (2 : ℝ) ∂μχ D) ^ (1 / (2 : ℝ)) = C_H := by
      dsimp [C_H]; rw [Real.sqrt_eq_rpow]
      congr 1; exact integral_congr_ae (Filter.Eventually.of_forall fun z => by
        dsimp only; rw [Real.rpow_two, sq_abs])
    have hr2 : (∫ z, ‖comp0 V.1 z‖ ^ (2 : ℝ) ∂μχ D) ^ (1 / (2 : ℝ)) = Real.sqrt (∫ z, comp0 V.1 z ^ 2 ∂μχ D) := by
      rw [Real.sqrt_eq_rpow]
      congr 1; exact integral_congr_ae (Filter.Eventually.of_forall fun z => by
        dsimp only; rw [Real.rpow_two, Real.norm_eq_abs, sq_abs])
    rw [hr1, hr2] at hhold
    have hle1 : |∫ z, Hε z * comp0 V.1 z ∂μχ D| ≤ ∫ z, |Hε z| * |comp0 V.1 z| ∂μχ D := by
      simpa [Real.norm_eq_abs, abs_mul] using hle
    have hle2 : ∫ z, |Hε z| * |comp0 V.1 z| ∂μχ D ≤ C_H * Real.sqrt (∫ z, comp0 V.1 z ^ 2 ∂μχ D) := by
      simpa [Real.norm_eq_abs] using hhold
    have hV_bd : Real.sqrt (∫ z, comp0 V.1 z ^ 2 ∂μχ D) ≤ ‖V‖ := by
      calc Real.sqrt (∫ z, comp0 V.1 z ^ 2 ∂μχ D)
          ≤ Real.sqrt (‖V.1‖ ^ 2) := Real.sqrt_le_sqrt (norm_comp0_le V.1)
        _ = ‖V‖ := Real.sqrt_sq (norm_nonneg V.1)
    exact (hle1.trans hle2).trans (mul_le_mul_of_nonneg_left hV_bd (Real.sqrt_nonneg _))
  have hint_prod : ∀ V : XSub hΩ D, Integrable (fun z => Hε z * comp0 V.1 z) (μχ D) := fun V =>
    (hH_l2.integrable_mul (memLp_comp0 V.1))
  let Φ_lin : XSub hΩ D →ₗ[ℝ] ℝ :=
    { toFun := fun V => ∫ z, Hε z * comp0 V.1 z ∂μχ D
      map_add' := fun V W => by
        have hadd : comp0 (V + W).1 =ᵐ[μχ D] fun z => comp0 V.1 z + comp0 W.1 z := by
          unfold comp0
          have hq : QuasiMeasurePreserving (Prod.mk (0 : Fin 3)) (μχ D) (μtot D) :=
            ⟨measurable_prodMk_left.aemeasurable, by
              unfold μtot
              exact Measure.AbsolutelyContinuous.trans Measure.AbsolutelyContinuous.rfl
                ((Measure.le_add_right le_rfl).trans (Measure.le_add_right le_rfl)).absolutelyContinuous⟩
          exact hq.ae (Lp.coeFn_add V.1 W.1)
        have hrew : ∫ z, Hε z * comp0 (V + W).1 z ∂μχ D =
            ∫ z, (Hε z * comp0 V.1 z + Hε z * comp0 W.1 z) ∂μχ D :=
          integral_congr_ae (hadd.mono fun z hz => by
            have hz' : comp0 (V + W).1 z = comp0 V.1 z + comp0 W.1 z := hz
            dsimp only; rw [hz']; ring)
        rw [hrew, integral_add (hint_prod V) (hint_prod W)]
      map_smul' := fun c V => by
        have hsm : comp0 (c • V).1 =ᵐ[μχ D] fun z => c * comp0 V.1 z := by
          unfold comp0
          have hq : QuasiMeasurePreserving (Prod.mk (0 : Fin 3)) (μχ D) (μtot D) :=
            ⟨measurable_prodMk_left.aemeasurable, by
              unfold μtot
              exact Measure.AbsolutelyContinuous.trans Measure.AbsolutelyContinuous.rfl
                ((Measure.le_add_right le_rfl).trans (Measure.le_add_right le_rfl)).absolutelyContinuous⟩
          exact hq.ae (Lp.coeFn_smul c V.1)
        dsimp only [RingHom.id_apply, smul_eq_mul]
        rw [show (∫ z, Hε z * comp0 (c • V).1 z ∂μχ D) = ∫ z, c * (Hε z * comp0 V.1 z) ∂μχ D from
          integral_congr_ae (hsm.mono fun z hz => by
            have hz' : comp0 (c • V).1 z = c * comp0 V.1 z := hz
            dsimp only; rw [hz']; ring), integral_const_mul] }
  let Φ : XSub hΩ D →L[ℝ] ℝ := Φ_lin.mkContinuous C_H fun V => by
    change |∫ z, Hε z * comp0 V.1 z ∂μχ D| ≤ C_H * ‖V‖; exact hCS V
  refine ⟨(InnerProductSpace.toDual ℝ (XSub hΩ D)).symm Φ, fun V => ?_⟩
  exact congrArg (fun f : XSub hΩ D →L[ℝ] ℝ => f V)
    ((InnerProductSpace.toDual ℝ (XSub hΩ D)).apply_symm_apply Φ)

/-! ### Existence of a discrete minimizer of a positive-definite integer quadratic -/

lemma exists_discrete_minimizer {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ)
    (hG : G.PosDef) (b : Fin N → ℝ) :
    ∃ d : Fin N → ℤ, ∀ d' : Fin N → ℤ,
      (∑ i : Fin N, ∑ j : Fin N, (d i : ℝ) * G i j * (d j : ℝ) - 2 * ∑ i : Fin N, (d i : ℝ) * b i) ≤
      (∑ i : Fin N, ∑ j : Fin N, (d' i : ℝ) * G i j * (d' j : ℝ) - 2 * ∑ i : Fin N, (d' i : ℝ) * b i) := by
  by_cases hN : N = 0
  · subst hN; exact ⟨fun i => i.elim0, fun _ => by simp⟩
  let Q : (Fin N → ℝ) → ℝ := fun v =>
    ∑ i : Fin N, ∑ j : Fin N, v i * G i j * v j - 2 * ∑ i : Fin N, v i * b i
  let sph : Set (Fin N → ℝ) := {v | ∑ i : Fin N, v i ^ 2 = 1}
  have hsph_cpct : IsCompact sph := by
    refine IsCompact.of_isClosed_subset
      (isCompact_univ_pi fun _ : Fin N => isCompact_Icc (a := (-1 : ℝ)) (b := 1))
      (isClosed_eq (by fun_prop : Continuous fun v : Fin N → ℝ => ∑ i : Fin N, v i ^ 2) continuous_const)
      fun v hv i _ => ?_
    have hle : v i ^ 2 ≤ 1 := by
      have h1 : v i ^ 2 ≤ ∑ j : Fin N, v j ^ 2 :=
        Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)
      linarith [show ∑ j : Fin N, v j ^ 2 = 1 from hv]
    exact ⟨by nlinarith, by nlinarith⟩
  have hsph_ne : sph.Nonempty := by
    refine ⟨fun i => if i = ⟨0, Nat.pos_of_ne_zero hN⟩ then 1 else 0, ?_⟩
    simp [sph]
  let qform : (Fin N → ℝ) → ℝ := fun v => ∑ i : Fin N, ∑ j : Fin N, v i * G i j * v j
  have hq_cont : Continuous qform := by dsimp [qform]; fun_prop
  obtain ⟨v₀, hv₀, hmin_sph⟩ := hsph_cpct.exists_isMinOn hsph_ne hq_cont.continuousOn
  have hv₀_ne : v₀ ≠ 0 := fun h0 => by
    have : ∑ i : Fin N, v₀ i ^ 2 = 0 := by simp [h0]
    linarith [show ∑ i : Fin N, v₀ i ^ 2 = 1 from hv₀]
  have hlam_pos : 0 < qform v₀ := by
    have hpd := hG.dotProduct_mulVec_pos hv₀_ne
    have heq : qform v₀ = star v₀ ⬝ᵥ G.mulVec v₀ := by
      simp [qform, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc, mul_left_comm]
    linarith
  let lam : ℝ := qform v₀
  have hcoerc : ∀ v : Fin N → ℝ, lam * ∑ i : Fin N, v i ^ 2 ≤ qform v := fun v => by
    by_cases hv : ∑ i : Fin N, v i ^ 2 = 0
    · have hv0 : v = 0 := funext fun i => by
        have hle : v i ^ 2 ≤ ∑ j : Fin N, v j ^ 2 :=
          Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)
        have hsq0 : v i ^ 2 = 0 := le_antisymm (hle.trans_eq hv) (sq_nonneg _)
        exact sq_eq_zero_iff.mp hsq0
      subst hv0; simp [qform]
    · have hpos : 0 < ∑ i : Fin N, v i ^ 2 := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hv)
      let nr : ℝ := Real.sqrt (∑ i : Fin N, v i ^ 2)
      have hnr_pos : 0 < nr := Real.sqrt_pos.mpr hpos
      let u : Fin N → ℝ := fun i => v i / nr
      have hu_sph : u ∈ sph := by
        show ∑ i : Fin N, (v i / nr) ^ 2 = 1
        simp_rw [div_pow, ← Finset.sum_div, show nr ^ 2 = ∑ i : Fin N, v i ^ 2 from Real.sq_sqrt hpos.le]
        exact div_self hpos.ne'
      have hqu : lam ≤ qform u := hmin_sph hu_sph
      have hq_scale : qform u = qform v / nr ^ 2 := by
        dsimp [qform, u]; simp_rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hq_scale, show nr ^ 2 = ∑ i : Fin N, v i ^ 2 from Real.sq_sqrt hpos.le,
        le_div_iff₀ hpos] at hqu
      exact hqu
  let Mb : ℝ := ∑ i : Fin N, |b i|
  let R : ℕ := ⌈2 * Mb / lam⌉₊ + 1
  have hR_gt : 2 * Mb / lam < (R : ℝ) := by
    dsimp [R]; push_cast; linarith [Nat.le_ceil (2 * Mb / lam)]
  have hout : ∀ d' : Fin N → ℤ, (∃ i : Fin N, R < (d' i).natAbs) → 0 < Q (fun i => (d' i : ℝ)) := fun d' ⟨i₀, hi₀⟩ => by
    let v : Fin N → ℝ := fun i => (d' i : ℝ)
    have hsum_nn : 0 ≤ ∑ i : Fin N, v i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hnr_ge : (R : ℝ) < Real.sqrt (∑ i : Fin N, v i ^ 2) := by
      have h1 : (R : ℝ) < |v i₀| := by
        dsimp [v]; rw [← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast hi₀
      have h2 : v i₀ ^ 2 ≤ ∑ i : Fin N, v i ^ 2 :=
        Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i₀)
      calc (R : ℝ) < |v i₀| := h1
        _ = Real.sqrt (v i₀ ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt (∑ i : Fin N, v i ^ 2) := Real.sqrt_le_sqrt h2
    have hlin : ∑ i : Fin N, v i * b i ≤ Mb * Real.sqrt (∑ i : Fin N, v i ^ 2) := by
      calc ∑ i : Fin N, v i * b i
          ≤ ∑ i : Fin N, |v i| * |b i| := Finset.sum_le_sum fun i _ => (le_abs_self _).trans_eq (abs_mul _ _)
        _ ≤ ∑ i : Fin N, Real.sqrt (∑ j : Fin N, v j ^ 2) * |b i| := Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_right (by
              rw [← Real.sqrt_sq_eq_abs]
              exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)))
              (abs_nonneg _)
        _ = Mb * Real.sqrt (∑ j : Fin N, v j ^ 2) := by rw [← Finset.mul_sum, mul_comm]
    have hnr_pos : 0 < Real.sqrt (∑ i : Fin N, v i ^ 2) := lt_of_le_of_lt (Nat.cast_nonneg R) hnr_ge
    have hlam_nr : 2 * Mb < lam * Real.sqrt (∑ i : Fin N, v i ^ 2) := by
      have h1 : 2 * Mb < lam * (R : ℝ) := (div_lt_iff₀ hlam_pos).mp hR_gt |>.trans_eq (mul_comm _ _)
      linarith [mul_lt_mul_of_pos_left hnr_ge hlam_pos]
    calc 0 < (lam * Real.sqrt (∑ i : Fin N, v i ^ 2) - 2 * Mb) * Real.sqrt (∑ i : Fin N, v i ^ 2) :=
          mul_pos (by linarith) hnr_pos
      _ = lam * ∑ i : Fin N, v i ^ 2 - 2 * (Mb * Real.sqrt (∑ i : Fin N, v i ^ 2)) := by
          rw [sub_mul, mul_assoc, Real.mul_self_sqrt hsum_nn]; ring
      _ ≤ qform v - 2 * ∑ i : Fin N, v i * b i := by linarith [hcoerc v, hlin]
  let box : Finset (Fin N → ℤ) := Fintype.piFinset fun _ : Fin N => Finset.Icc (-(R : ℤ)) (R : ℤ)
  have h0_mem : (0 : Fin N → ℤ) ∈ box := by simp [box]
  obtain ⟨d, hd_mem, hd_min⟩ := box.exists_min_image (fun d' => Q (fun i => (d' i : ℝ))) ⟨0, h0_mem⟩
  have hd_le0 : Q (fun i => (d i : ℝ)) ≤ 0 := (hd_min 0 h0_mem).trans_eq (by simp [Q])
  refine ⟨d, fun d' => ?_⟩
  by_cases hmem : d' ∈ box
  · exact hd_min d' hmem
  · have hex : ∃ i : Fin N, R < (d' i).natAbs := by
      by_contra hall; push Not at hall; apply hmem
      simp only [box, Fintype.mem_piFinset, Finset.mem_Icc]
      intro i
      have hle : |d' i| ≤ (R : ℤ) := by
        have := hall i; rw [← Int.natCast_natAbs]; exact_mod_cast this
      exact ⟨by linarith [(abs_le.mp hle).1], (abs_le.mp hle).2⟩
    exact hd_le0.trans (hout d' hex).le

/-! ### Subset nodal basis `V_i^S` and Schur complement `L_S = (G_S)⁻¹` -/

noncomputable def GSmat {Ω : Set ℂ} (hΩ : SmoothDom Ω) (D : WeightData Ω)
    {n : ℕ} (e : Fin n ↪ Fin D.N) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => Gmat hΩ D (e i) (e j)

lemma GSmat_posDef {Ω : Set ℂ} (hΩ : SmoothDom Ω) (D : WeightData Ω)
    {n : ℕ} (e : Fin n ↪ Fin D.N) : (GSmat hΩ D e).PosDef := by
  have hG := Gmat_posDef hΩ D
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv => ?_
  · ext i j; dsimp [GSmat, Matrix.conjTranspose_apply]
    have := congrFun (congrFun hG.1.eq (e j)) (e i)
    simpa [Matrix.conjTranspose_apply] using this.symm
  · let w : Fin D.N → ℝ := fun k => if hk : ∃ i, e i = k then v hk.choose else 0
    have hw_ne : w ≠ 0 := by
      intro h0
      apply hv; ext i
      have hi : w (e i) = v i := by
        dsimp [w]; rw [dite_eq_left ⟨i, rfl⟩]
        exact congrArg v (e.injective (Exists.choose_spec (⟨i, rfl⟩ : ∃ j, e j = e i)))
      have h0i : w (e i) = 0 := congrFun h0 (e i)
      exact hi.symm.trans h0i
    have heq : star v ⬝ᵥ (GSmat hΩ D e).mulVec v = star w ⬝ᵥ (Gmat hΩ D).mulVec w := by
      change ∑ i : Fin n, v i * (∑ j : Fin n, Gmat hΩ D (e i) (e j) * v j) =
        ∑ k : Fin D.N, w k * (∑ l : Fin D.N, Gmat hΩ D k l * w l)
      simp_rw [Finset.mul_sum]
      calc ∑ i : Fin n, ∑ j : Fin n, v i * (Gmat hΩ D (e i) (e j) * v j)
          = ∑ i : Fin n, ∑ j : Fin n, w (e i) * (Gmat hΩ D (e i) (e j) * w (e j)) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            have hwi : w (e i) = v i := by
              dsimp [w]; rw [dite_eq_left ⟨i, rfl⟩]
              exact congrArg v (e.injective (Exists.choose_spec (⟨i, rfl⟩ : ∃ m, e m = e i)))
            have hwj : w (e j) = v j := by
              dsimp [w]; rw [dite_eq_left ⟨j, rfl⟩]
              exact congrArg v (e.injective (Exists.choose_spec (⟨j, rfl⟩ : ∃ m, e m = e j)))
            rw [hwi, hwj]
        _ = ∑ k : Fin D.N, ∑ l : Fin D.N, w k * (Gmat hΩ D k l * w l) := by
            have hstep1 : ∀ i : Fin n, ∑ j : Fin n, w (e i) * (Gmat hΩ D (e i) (e j) * w (e j)) =
                ∑ l : Fin D.N, w (e i) * (Gmat hΩ D (e i) l * w l) := fun i => by
              rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image e)) fun l _ hl => by
                have hno : ¬ ∃ j, e j = l := fun ⟨j, hj⟩ => hl (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩)
                have : w l = 0 := by dsimp [w]; rw [dite_eq_right hno]
                simp [this]]
              exact (Finset.sum_image (f := fun l => w (e i) * (Gmat hΩ D (e i) l * w l)) fun a _ b _ hab => e.injective hab).symm
            simp_rw [hstep1]
            rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image e)) fun k _ hk => by
              have hno : ¬ ∃ i, e i = k := fun ⟨i, hi⟩ => hk (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩)
              have : w k = 0 := by dsimp [w]; rw [dite_eq_right hno]
              simp [this]]
            exact (Finset.sum_image (f := fun k => ∑ l : Fin D.N, w k * (Gmat hΩ D k l * w l)) fun a _ b _ hab => e.injective hab).symm
    rw [heq]; exact hG.dotProduct_mulVec_pos hw_ne

noncomputable def LSmat {Ω : Set ℂ} (hΩ : SmoothDom Ω) (D : WeightData Ω)
    {n : ℕ} (e : Fin n ↪ Fin D.N) : Matrix (Fin n) (Fin n) ℝ :=
  (GSmat hΩ D e)⁻¹

lemma LSmat_mul_GSmat {Ω : Set ℂ} (hΩ : SmoothDom Ω) (D : WeightData Ω)
    {n : ℕ} (e : Fin n ↪ Fin D.N) : LSmat hΩ D e * GSmat hΩ D e = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (GSmat_posDef hΩ D e).det_pos.ne')

lemma GSmat_mul_LSmat {Ω : Set ℂ} (hΩ : SmoothDom Ω) (D : WeightData Ω)
    {n : ℕ} (e : Fin n ↪ Fin D.N) : GSmat hΩ D e * LSmat hΩ D e = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (GSmat_posDef hΩ D e).det_pos.ne')

lemma LSmat_posDef {Ω : Set ℂ} (hΩ : SmoothDom Ω) (D : WeightData Ω)
    {n : ℕ} (e : Fin n ↪ Fin D.N) : (LSmat hΩ D e).PosDef :=
  (GSmat_posDef hΩ D e).inv

noncomputable def VSvec {Ω : Set ℂ} (hΩ : SmoothDom Ω) (D : WeightData Ω)
    {n : ℕ} (e : Fin n ↪ Fin D.N) (i : Fin n) : XSub hΩ D :=
  ∑ j : Fin n, LSmat hΩ D e i j • Gvec hΩ D (e j)

lemma inner_VSvec {Ω : Set ℂ} (hΩ : SmoothDom Ω) (D : WeightData Ω)
    {n : ℕ} (e : Fin n ↪ Fin D.N) (i : Fin n) (W : XSub hΩ D) :
    @inner ℝ (XSub hΩ D) _ (VSvec hΩ D e i) W = ∑ j : Fin n, LSmat hΩ D e i j * evalCLM hΩ D (e j) W := by
  unfold VSvec; rw [sum_inner]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hc : @inner ℝ (XSub hΩ D) _ ((LSmat hΩ D e i j : ℝ) • Gvec hΩ D (e j)) W =
      LSmat hΩ D e i j * @inner ℝ (XSub hΩ D) _ (Gvec hΩ D (e j)) W := by
    change @inner ℝ (HSpace D) _ ((LSmat hΩ D e i j : ℝ) • (Gvec hΩ D (e j)).1) W.1 = _
    exact real_inner_smul_left _ _ _
  rw [hc, inner_Gvec]

lemma evalCLM_VSvec {Ω : Set ℂ} (hΩ : SmoothDom Ω) (D : WeightData Ω)
    {n : ℕ} (e : Fin n ↪ Fin D.N) (i k : Fin n) :
    evalCLM hΩ D (e k) (VSvec hΩ D e i) = if i = k then 1 else 0 := by
  rw [← inner_Gvec, real_inner_comm, inner_VSvec]
  have h := congrFun (congrFun (LSmat_mul_GSmat hΩ D e) i) k
  simp only [Matrix.mul_apply, Matrix.one_apply] at h
  rw [← h]; refine Finset.sum_congr rfl fun j _ => ?_
  congr 1; exact (inner_Gvec hΩ D (e j) (Gvec hΩ D (e k))).symm

lemma inner_VSvec_VSvec {Ω : Set ℂ} (hΩ : SmoothDom Ω) (D : WeightData Ω)
    {n : ℕ} (e : Fin n ↪ Fin D.N) (i j : Fin n) :
    @inner ℝ (XSub hΩ D) _ (VSvec hΩ D e i) (VSvec hΩ D e j) = LSmat hΩ D e i j := by
  rw [inner_VSvec]; simp [evalCLM_VSvec]

lemma VSvec_norm_le {Ω : Set ℂ} (hΩ : SmoothDom Ω) (D : WeightData Ω)
    {n : ℕ} (e : Fin n ↪ Fin D.N) (i : Fin n)
    {W : XSub hΩ D} (hW : ∀ k : Fin n, evalCLM hΩ D (e k) W = if i = k then 1 else 0) :
    ‖VSvec hΩ D e i‖ ≤ ‖W‖ ∧
      ‖W - VSvec hΩ D e i‖ ^ 2 = ‖W‖ ^ 2 - ‖VSvec hΩ D e i‖ ^ 2 := by
  have horth : @inner ℝ (XSub hΩ D) _ (VSvec hΩ D e i) (W - VSvec hΩ D e i) = 0 := by
    rw [inner_VSvec]; simp [map_sub, hW, evalCLM_VSvec]
  have hpyth : ‖W‖ ^ 2 = ‖VSvec hΩ D e i‖ ^ 2 + ‖W - VSvec hΩ D e i‖ ^ 2 := by
    have h1 : W = VSvec hΩ D e i + (W - VSvec hΩ D e i) := by abel
    conv_lhs => rw [h1]
    rw [norm_add_sq_real, horth]; ring
  exact ⟨by nlinarith [norm_nonneg (VSvec hΩ D e i), norm_nonneg W, sq_nonneg ‖W - VSvec hΩ D e i‖],
    by linarith⟩

lemma LSmat_offDiag_nonpos {Ω : Set ℂ} (hΩ : SmoothDom Ω) (D : WeightData Ω)
    {n : ℕ} (e : Fin n ↪ Fin D.N) {i j : Fin n} (hij : i ≠ j) :
    LSmat hΩ D e i j ≤ 0 := by
  have hbound : ∀ ε : ℝ, 0 < ε → 2 * LSmat hΩ D e i j ≤ ε * ‖VSvec hΩ D e j‖ ^ 2 := fun ε hε => by
    obtain ⟨U, hUn, _, hUev⟩ := exists_posPartX hΩ D (VSvec hΩ D e i - ε • VSvec hΩ D e j)
    have hU_ev : ∀ k : Fin n, evalCLM hΩ D (e k) U = if i = k then 1 else 0 := fun k => by
      rw [hUev (e k), map_sub, map_smul, smul_eq_mul, evalCLM_VSvec, evalCLM_VSvec]
      by_cases hik : i = k
      · subst hik; simp [hij.symm]
      · by_cases hjk : j = k
        · subst hjk; simp [hik, hε.le]
        · simp [hik, hjk]
    have hsq : ‖VSvec hΩ D e i‖ ^ 2 ≤ ‖VSvec hΩ D e i - ε • VSvec hΩ D e j‖ ^ 2 := by
      have h := (VSvec_norm_le hΩ D e i hU_ev).1.trans hUn
      nlinarith [norm_nonneg (VSvec hΩ D e i), norm_nonneg (VSvec hΩ D e i - ε • VSvec hΩ D e j)]
    have hsub : ‖VSvec hΩ D e i - ε • VSvec hΩ D e j‖ ^ 2 =
        ‖VSvec hΩ D e i‖ ^ 2 - 2 * ε * LSmat hΩ D e i j + ε ^ 2 * ‖VSvec hΩ D e j‖ ^ 2 := by
      change ‖(VSvec hΩ D e i).1 - ε • (VSvec hΩ D e j).1‖ ^ 2 = _
      rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hε.le]
      have hvv := inner_VSvec_VSvec hΩ D e i j
      change @inner ℝ (HSpace D) _ (VSvec hΩ D e i).1 (VSvec hΩ D e j).1 = LSmat hΩ D e i j at hvv
      rw [hvv]
      have hni : ‖(VSvec hΩ D e i).1‖ = ‖VSvec hΩ D e i‖ := rfl
      have hnj : ‖(VSvec hΩ D e j).1‖ = ‖VSvec hΩ D e j‖ := rfl
      rw [hni, hnj]; ring
    rw [hsub] at hsq; nlinarith
  by_contra hpos; push Not at hpos
  let ε : ℝ := LSmat hΩ D e i j / (‖VSvec hΩ D e j‖ ^ 2 + 1)
  have hε : 0 < ε := div_pos hpos (by positivity)
  have hb := hbound ε hε
  have : ε * ‖VSvec hΩ D e j‖ ^ 2 < LSmat hΩ D e i j := by
    dsimp [ε]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
  linarith

lemma VSvec_comp0_and_eval_bounds {Ω : Set ℂ} (hΩ : SmoothDom Ω) (D : WeightData Ω)
    {n : ℕ} (e : Fin n ↪ Fin D.N) (i : Fin n) :
    (∀ᵐ z ∂μχ D, 0 ≤ comp0 (VSvec hΩ D e i).1 z ∧ comp0 (VSvec hΩ D e i).1 z ≤ 1) ∧
    (∀ k : Fin D.N, 0 ≤ evalCLM hΩ D k (VSvec hΩ D e i) ∧ evalCLM hΩ D k (VSvec hΩ D e i) ≤ 1) := by
  obtain ⟨U, hUn, hU0, hUev⟩ := exists_posPartX hΩ D (VSvec hΩ D e i)
  have hU_ev : ∀ k : Fin n, evalCLM hΩ D (e k) U = if i = k then 1 else 0 := fun k => by
    rw [hUev (e k), evalCLM_VSvec]; split_ifs <;> simp
  have heqU : U = VSvec hΩ D e i := by
    have h0 : ‖U - VSvec hΩ D e i‖ ^ 2 = 0 := by
      nlinarith [(VSvec_norm_le hΩ D e i hU_ev).2, sq_nonneg ‖U - VSvec hΩ D e i‖,
        norm_nonneg U, norm_nonneg (VSvec hΩ D e i)]
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (U - VSvec hΩ D e i)]))
  obtain ⟨W, hWn, hW0, hWev⟩ := exists_minOneX hΩ D (VSvec hΩ D e i)
  have hW_ev : ∀ k : Fin n, evalCLM hΩ D (e k) W = if i = k then 1 else 0 := fun k => by
    rw [hWev (e k), evalCLM_VSvec]; split_ifs <;> simp
  have heqW : W = VSvec hΩ D e i := by
    have h0 : ‖W - VSvec hΩ D e i‖ ^ 2 = 0 := by
      nlinarith [(VSvec_norm_le hΩ D e i hW_ev).2, sq_nonneg ‖W - VSvec hΩ D e i‖,
        norm_nonneg W, norm_nonneg (VSvec hΩ D e i)]
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (W - VSvec hΩ D e i)]))
  rw [heqU] at hU0 hUev; rw [heqW] at hW0 hWev
  exact ⟨by filter_upwards [hU0, hW0] with z h1 h2; exact ⟨by rw [h1]; exact le_max_right _ _, by rw [h2]; exact min_le_right _ _⟩,
    fun k => ⟨by rw [hUev k]; exact le_max_right _ _, by rw [hWev k]; exact min_le_right _ _⟩⟩

lemma VSvec_eq_sum_Vvec {Ω : Set ℂ} (hΩ : SmoothDom Ω) (D : WeightData Ω)
    {n : ℕ} (e : Fin n ↪ Fin D.N) (i : Fin n) :
    VSvec hΩ D e i = ∑ k : Fin D.N, evalCLM hΩ D k (VSvec hΩ D e i) • Vvec hΩ D k := by
  let c : Fin D.N → ℝ := fun k => evalCLM hΩ D k (VSvec hΩ D e i)
  have hdiff_mem : ∀ W : XSub hΩ D,
      (∀ k : Fin D.N, evalCLM hΩ D k W = 0) →
      @inner ℝ (XSub hΩ D) _ (VSvec hΩ D e i - ∑ k : Fin D.N, c k • Vvec hΩ D k) W = 0 := fun W hW => by
    rw [inner_sub_left, inner_VSvec, sum_inner]
    have h1 : ∑ j : Fin n, LSmat hΩ D e i j * evalCLM hΩ D (e j) W = 0 := by simp [hW]
    have h2 : ∑ k : Fin D.N, @inner ℝ (XSub hΩ D) _ (c k • Vvec hΩ D k) W = 0 :=
      Finset.sum_eq_zero fun k _ => by
        have hc : @inner ℝ (XSub hΩ D) _ (c k • Vvec hΩ D k) W =
            c k * @inner ℝ (XSub hΩ D) _ (Vvec hΩ D k) W := by
          change @inner ℝ (HSpace D) _ (c k • (Vvec hΩ D k).1) W.1 = _; exact real_inner_smul_left _ _ _
        rw [hc, inner_Vvec]; simp [hW]
    rw [h1, h2, sub_self]
  let Z : XSub hΩ D := VSvec hΩ D e i - ∑ k : Fin D.N, c k • Vvec hΩ D k
  have hZ_span : Z ∈ Submodule.span ℝ (Set.range (Gvec hΩ D)) := by
    refine Submodule.sub_mem _ ?_ ?_
    · unfold VSvec; exact Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨e j, rfl⟩)
    · refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ?_
      unfold Vvec; exact Submodule.sum_mem _ fun l _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  have hZ_ev : ∀ m : Fin D.N, evalCLM hΩ D m Z = 0 := fun m => by
    dsimp [Z]; rw [map_sub, map_sum]; simp [c, evalCLM_Vvec]
  have hZ_orth : ∀ W ∈ Submodule.span ℝ (Set.range (Gvec hΩ D)), @inner ℝ (XSub hΩ D) _ W Z = 0 := fun W hW => by
    induction hW using Submodule.span_induction with
    | mem x hx => obtain ⟨m, rfl⟩ := hx; rw [inner_Gvec, hZ_ev m]
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul a x _ hx =>
      change @inner ℝ (HSpace D) _ (a • x.1) Z.1 = 0
      rw [real_inner_smul_left]; change a * @inner ℝ (XSub hΩ D) _ x Z = 0; rw [hx, mul_zero]
  have h0 : ‖Z‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, hZ_orth Z hZ_span]
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg Z]))

lemma rowSum_LSmat_ge_integral {Ω : Set ℂ} (hΩ : SmoothDom Ω) (D : WeightData Ω)
    {n : ℕ} (e : Fin n ↪ Fin D.N) (i : Fin n) :
    (2 * Real.pi)⁻¹ * ∫ z in Ω, D.χ z * comp0 (VSvec hΩ D e i).1 z ≤ ∑ j : Fin n, LSmat hΩ D e i j := by
  let c : Fin D.N → ℝ := fun k => evalCLM hΩ D k (VSvec hΩ D e i)
  have hc_nn : ∀ k : Fin D.N, 0 ≤ c k := fun k => ((VSvec_comp0_and_eval_bounds hΩ D e i).2 k).1
  let Tall : XSub hΩ D := ∑ m : Fin D.N, Vvec hΩ D m
  have hTall_ev : ∀ k : Fin D.N, evalCLM hΩ D k Tall = 1 := fun k => by
    dsimp [Tall]; rw [map_sum]; simp [evalCLM_Vvec]
  have hrow_eq : ∑ j : Fin n, LSmat hΩ D e i j = ∑ k : Fin D.N, c k * ∑ m : Fin D.N, Lmat hΩ D k m := by
    have h1 : @inner ℝ (XSub hΩ D) _ (VSvec hΩ D e i) Tall = ∑ j : Fin n, LSmat hΩ D e i j := by
      rw [inner_VSvec]; simp [hTall_ev]
    rw [← h1, VSvec_eq_sum_Vvec hΩ D e i, sum_inner]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hc : @inner ℝ (XSub hΩ D) _ (c k • Vvec hΩ D k) Tall =
        c k * @inner ℝ (XSub hΩ D) _ (Vvec hΩ D k) Tall := by
      change @inner ℝ (HSpace D) _ (c k • (Vvec hΩ D k).1) Tall.1 = _; exact real_inner_smul_left _ _ _
    rw [hc, inner_Vvec]; simp [hTall_ev]
  have hcomp_eq : comp0 (VSvec hΩ D e i).1 =ᵐ[μχ D] fun z => ∑ k : Fin D.N, c k * comp0 (Vvec hΩ D k).1 z := by
    have heq := VSvec_eq_sum_Vvec hΩ D e i
    have hq : QuasiMeasurePreserving (Prod.mk (0 : Fin 3)) (μχ D) (μtot D) :=
      ⟨measurable_prodMk_left.aemeasurable, by
        unfold μtot
        exact Measure.AbsolutelyContinuous.trans Measure.AbsolutelyContinuous.rfl
          ((Measure.le_add_right le_rfl).trans (Measure.le_add_right le_rfl)).absolutelyContinuous⟩
    have hsub_ae : ∀ (s : Finset (Fin D.N)),
        comp0 (∑ k ∈ s, c k • Vvec hΩ D k).1 =ᵐ[μχ D] fun z => ∑ k ∈ s, c k * comp0 (Vvec hΩ D k).1 z := fun s => by
      induction s using Finset.induction with
      | empty =>
        simp only [Finset.sum_empty]
        exact (hq.ae (Lp.coeFn_zero ℝ 2 (μtot D))).mono fun _ hz => hz
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        have hadd := hq.ae (Lp.coeFn_add (c a • (Vvec hΩ D a).1) (∑ k ∈ s, c k • Vvec hΩ D k).1)
        have hsm := hq.ae (Lp.coeFn_smul (c a) (Vvec hΩ D a).1)
        filter_upwards [hadd, hsm, ih] with z h1 h2 h3
        change (c a • (Vvec hΩ D a).1 + (∑ k ∈ s, c k • Vvec hΩ D k).1) (0, z) = _
        rw [h1]; change (c a • (Vvec hΩ D a).1) (0, z) + comp0 (∑ k ∈ s, c k • Vvec hΩ D k).1 z = _
        rw [h2, h3, Finset.sum_insert ha]; rfl
    rw [heq]; exact hsub_ae Finset.univ
  have : IsFiniteMeasure (μχ D) := isFiniteMeasure_μχ hΩ D
  have hsum_int_fin : ∀ (s : Finset (Fin D.N)),
      Integrable (fun z => ∑ k ∈ s, c k * comp0 (Vvec hΩ D k).1 z) (μχ D) ∧
      ∫ z, (∑ k ∈ s, c k * comp0 (Vvec hΩ D k).1 z) ∂μχ D =
      ∑ k ∈ s, ∫ z, c k * comp0 (Vvec hΩ D k).1 z ∂μχ D := fun s => by
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      have h1 : Integrable (fun z => c a * comp0 (Vvec hΩ D a).1 z) (μχ D) :=
        ((memLp_comp0 (Vvec hΩ D a).1).integrable one_le_two).const_mul (c a)
      exact ⟨h1.add ih.1, by rw [integral_add h1 ih.1, ih.2]⟩
  have hsum_int : (2 * Real.pi)⁻¹ * ∫ z in Ω, D.χ z * comp0 (VSvec hΩ D e i).1 z =
      ∑ k : Fin D.N, c k * ((2 * Real.pi)⁻¹ * ∫ z in Ω, D.χ z * comp0 (Vvec hΩ D k).1 z) := by
    rw [← integral_chi_mul_eq_μχ hΩ D, integral_congr_ae hcomp_eq, (hsum_int_fin Finset.univ).2]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul, integral_chi_mul_eq_μχ hΩ D]
  rw [hrow_eq, hsum_int]
  exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (rowSum_Lmat_ge_integral hΩ D k) (hc_nn k)

lemma integral_chi_VSvec_pos {Ω : Set ℂ} (hΩ : SmoothDom Ω) (D : WeightData Ω)
    {n : ℕ} (e : Fin n ↪ Fin D.N) (i : Fin n) :
    0 < ∫ z in Ω, D.χ z * comp0 (VSvec hΩ D e i).1 z := by
  let c : Fin D.N → ℝ := fun k => evalCLM hΩ D k (VSvec hΩ D e i)
  have hc_nn : ∀ k : Fin D.N, 0 ≤ c k := fun k => ((VSvec_comp0_and_eval_bounds hΩ D e i).2 k).1
  have hci : c (e i) = 1 := by dsimp [c]; simp [evalCLM_VSvec]
  have : IsFiniteMeasure (μχ D) := isFiniteMeasure_μχ hΩ D
  have hq : QuasiMeasurePreserving (Prod.mk (0 : Fin 3)) (μχ D) (μtot D) :=
    ⟨measurable_prodMk_left.aemeasurable, by
      unfold μtot
      exact Measure.AbsolutelyContinuous.trans Measure.AbsolutelyContinuous.rfl
        ((Measure.le_add_right le_rfl).trans (Measure.le_add_right le_rfl)).absolutelyContinuous⟩
  have hsub_ae : ∀ (s : Finset (Fin D.N)),
      comp0 (∑ k ∈ s, c k • Vvec hΩ D k).1 =ᵐ[μχ D] fun z => ∑ k ∈ s, c k * comp0 (Vvec hΩ D k).1 z := fun s => by
    induction s using Finset.induction with
    | empty =>
      simp only [Finset.sum_empty]
      exact (hq.ae (Lp.coeFn_zero ℝ 2 (μtot D))).mono fun _ hz => hz
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      have hadd := hq.ae (Lp.coeFn_add (c a • (Vvec hΩ D a).1) (∑ k ∈ s, c k • Vvec hΩ D k).1)
      have hsm := hq.ae (Lp.coeFn_smul (c a) (Vvec hΩ D a).1)
      filter_upwards [hadd, hsm, ih] with z h1 h2 h3
      change (c a • (Vvec hΩ D a).1 + (∑ k ∈ s, c k • Vvec hΩ D k).1) (0, z) = _
      rw [h1]; change (c a • (Vvec hΩ D a).1) (0, z) + comp0 (∑ k ∈ s, c k • Vvec hΩ D k).1 z = _
      rw [h2, h3, Finset.sum_insert ha]; rfl
  have hsum_int_fin : ∀ (s : Finset (Fin D.N)),
      Integrable (fun z => ∑ k ∈ s, c k * comp0 (Vvec hΩ D k).1 z) (μχ D) ∧
      ∫ z, (∑ k ∈ s, c k * comp0 (Vvec hΩ D k).1 z) ∂μχ D =
      ∑ k ∈ s, ∫ z, c k * comp0 (Vvec hΩ D k).1 z ∂μχ D := fun s => by
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      have h1 : Integrable (fun z => c a * comp0 (Vvec hΩ D a).1 z) (μχ D) :=
        ((memLp_comp0 (Vvec hΩ D a).1).integrable one_le_two).const_mul (c a)
      exact ⟨h1.add ih.1, by rw [integral_add h1 ih.1, ih.2]⟩
  have hsum_int : (2 * Real.pi)⁻¹ * ∫ z in Ω, D.χ z * comp0 (VSvec hΩ D e i).1 z =
      ∑ k : Fin D.N, c k * ((2 * Real.pi)⁻¹ * ∫ z in Ω, D.χ z * comp0 (Vvec hΩ D k).1 z) := by
    rw [← integral_chi_mul_eq_μχ hΩ D, VSvec_eq_sum_Vvec hΩ D e i,
      integral_congr_ae (hsub_ae Finset.univ), (hsum_int_fin Finset.univ).2]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul, integral_chi_mul_eq_μχ hΩ D]
  have hpos_term : ∀ k : Fin D.N, 0 ≤ c k * ((2 * Real.pi)⁻¹ * ∫ z in Ω, D.χ z * comp0 (Vvec hΩ D k).1 z) := fun k =>
    mul_nonneg (hc_nn k) (mul_nonneg (by positivity) (integral_chi_Vvec_pos hΩ D k).le)
  have hpos_ei : 0 < (2 * Real.pi)⁻¹ * ∫ z in Ω, D.χ z * comp0 (VSvec hΩ D e i).1 z := by
    rw [hsum_int]
    calc 0 < c (e i) * ((2 * Real.pi)⁻¹ * ∫ z in Ω, D.χ z * comp0 (Vvec hΩ D (e i)).1 z) := by
          rw [hci, one_mul]; exact mul_pos (by positivity) (integral_chi_Vvec_pos hΩ D (e i))
      _ ≤ ∑ k : Fin D.N, c k * ((2 * Real.pi)⁻¹ * ∫ z in Ω, D.χ z * comp0 (Vvec hΩ D k).1 z) :=
          Finset.single_le_sum (fun k _ => hpos_term k) (Finset.mem_univ (e i))
  have h2pi_pos : 0 < (2 * Real.pi)⁻¹ := by positivity
  nlinarith

/-! ### Truncation of `Yε` above `M_y` when `evalCLM i Yε ≤ M_y` on active sites and `Hε ≥ -M_y` -/

lemma Y_upper_trunc_ae {Ω : Set ℂ} (hΩ : SmoothDom Ω) (D : WeightData Ω)
    {Hε : ℂ → ℝ} (hHε : ContDiff ℝ smTop Hε)
    (d : Fin D.N → ℤ) (uH : XSub hΩ D)
    (huH : ∀ V : XSub hΩ D, @inner ℝ (XSub hΩ D) _ uH V = ∫ z, Hε z * comp0 V.1 z ∂μχ D)
    {M : ℝ} (hM_nn : 0 ≤ M)
    (hH_lb : ∀ z ∈ closure Ω, -M ≤ Hε z)
    (hd_le : ∀ i : Fin D.N, d i ≠ 0 → evalCLM hΩ D i ((∑ j, (d j : ℝ) • Gvec hΩ D j) - uH) ≤ M) :
    let Y : XSub hΩ D := (∑ j, (d j : ℝ) • Gvec hΩ D j) - uH
    ∀ᵐ z ∂μχ D, comp0 Y.1 z ≤ M := by
  intro Y
  have : IsFiniteMeasure (μχ D) := isFiniteMeasure_μχ hΩ D
  have hinner_Y : ∀ V : XSub hΩ D, @inner ℝ (XSub hΩ D) _ Y V =
      (∑ i : Fin D.N, (d i : ℝ) * evalCLM hΩ D i V) - ∫ z, Hε z * comp0 V.1 z ∂μχ D := fun V => by
    have hsub : @inner ℝ (XSub hΩ D) _ Y V =
        @inner ℝ (XSub hΩ D) _ (∑ i : Fin D.N, (d i : ℝ) • Gvec hΩ D i) V - @inner ℝ (XSub hΩ D) _ uH V :=
      inner_sub_left _ _ _
    rw [hsub, huH V]; congr 1
    change @inner ℝ (HSpace D) _ ((∑ i : Fin D.N, (d i : ℝ) • Gvec hΩ D i).1) V.1 = _
    rw [show (∑ i : Fin D.N, (d i : ℝ) • Gvec hΩ D i).1 = ∑ i : Fin D.N, (d i : ℝ) • (Gvec hΩ D i).1 from
      by rw [show ∀ f : XSub hΩ D, f.1 = (XSub hΩ D).subtype f from fun _ => rfl, map_sum]; rfl, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_left]; exact congrArg ((d i : ℝ) * ·) (inner_Gvec hΩ D i V)
  have hq0 : QuasiMeasurePreserving (Prod.mk (0 : Fin 3)) (μχ D) (μtot D) :=
    ⟨measurable_prodMk_left.aemeasurable, by
      unfold μtot
      exact Measure.AbsolutelyContinuous.trans Measure.AbsolutelyContinuous.rfl
        ((Measure.le_add_right le_rfl).trans (Measure.le_add_right le_rfl)).absolutelyContinuous⟩
  have hq1 : QuasiMeasurePreserving (Prod.mk (1 : Fin 3)) (μw D) (μtot D) :=
    ⟨measurable_prodMk_left.aemeasurable, by
      unfold μtot
      exact Measure.AbsolutelyContinuous.trans Measure.AbsolutelyContinuous.rfl
        ((Measure.le_add_left le_rfl).trans (Measure.le_add_right le_rfl)).absolutelyContinuous⟩
  have hq2 : QuasiMeasurePreserving (Prod.mk (2 : Fin 3)) (μw D) (μtot D) :=
    ⟨measurable_prodMk_left.aemeasurable, by
      unfold μtot; exact Measure.AbsolutelyContinuous.trans Measure.AbsolutelyContinuous.rfl
        (Measure.le_add_left le_rfl).absolutelyContinuous⟩
  have hm1 : Measurable (fun t : ℝ => min t 1) := measurable_id.min measurable_const
  have hm2 : Measurable (fun t : ℝ => 1 - posInd (t - 1)) :=
    measurable_const.sub ((Measurable.ite measurableSet_Ioi measurable_const
      (Measurable.ite (measurableSet_singleton 0) measurable_const measurable_const)).comp
      (measurable_id.sub measurable_const))
  by_cases hM0 : M = 0
  · subst hM0
    have hm_p1 : Measurable (fun t : ℝ => max t 0) := measurable_id.max measurable_const
    have hm_p2 : Measurable posInd :=
      Measurable.ite measurableSet_Ioi measurable_const
        (Measurable.ite (measurableSet_singleton 0) measurable_const measurable_const)
    obtain ⟨V, _, hV0, hV1, hV2, hVev⟩ := compSeqX hΩ D
      (σ := fun m => smoothPos (1 / ((m : ℝ) + 1))) (σ_lim := fun t => max t 0) (σ'_lim := posInd)
      (fun m => smoothPos_contDiff (by positivity))
      (fun m => smoothPos_zero (by positivity))
      (fun m t => smoothPos_deriv_mem (by positivity) t)
      smoothPos_tendsto smoothPos_deriv_tendsto hm_p1 hm_p2 Y
    have hV_d0 : ∀ i : Fin D.N, d i ≠ 0 → evalCLM hΩ D i V = 0 := fun i hi => by
      rw [hVev i]; exact max_eq_right (hd_le i hi)
    have hmem_l2_comp1 : ∀ f : HSpace D, MemLp (comp1 f) 2 (μw D) := fun f => by
      have hm : Measurable (Prod.mk (1 : Fin 3) : ℂ → Fin 3 × ℂ) := measurable_prodMk_left
      have hq : QuasiMeasurePreserving (Prod.mk (1 : Fin 3)) (μw D) (μtot D) :=
        ⟨hm.aemeasurable, by
          unfold μtot
          exact Measure.AbsolutelyContinuous.trans Measure.AbsolutelyContinuous.rfl
            ((Measure.le_add_left le_rfl).trans (Measure.le_add_right le_rfl)).absolutelyContinuous⟩
      have h1 : Integrable (fun p : Fin 3 × ℂ => ‖f p‖ ^ 2) (μtot D) :=
        (memLp_two_iff_integrable_sq (Lp.memLp f).aestronglyMeasurable.norm).mp (Lp.memLp f).norm
      have h2 := (h1.mono_measure ((Measure.le_add_left le_rfl).trans (Measure.le_add_right le_rfl))).comp_measurable hm
      have hasm := (Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving hq
      exact (memLp_norm_iff hasm).mp ((memLp_two_iff_integrable_sq hasm.norm).mpr h2)
    have hmem_l2_comp2 : ∀ f : HSpace D, MemLp (comp2 f) 2 (μw D) := fun f => by
      have hm : Measurable (Prod.mk (2 : Fin 3) : ℂ → Fin 3 × ℂ) := measurable_prodMk_left
      have hq : QuasiMeasurePreserving (Prod.mk (2 : Fin 3)) (μw D) (μtot D) :=
        ⟨hm.aemeasurable, by
          unfold μtot
          exact Measure.AbsolutelyContinuous.trans Measure.AbsolutelyContinuous.rfl
            (Measure.le_add_left le_rfl).absolutelyContinuous⟩
      have h1 : Integrable (fun p : Fin 3 × ℂ => ‖f p‖ ^ 2) (μtot D) :=
        (memLp_two_iff_integrable_sq (Lp.memLp f).aestronglyMeasurable.norm).mp (Lp.memLp f).norm
      have h2 := (h1.mono_measure (Measure.le_add_left le_rfl)).comp_measurable hm
      have hasm := (Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving hq
      exact (memLp_norm_iff hasm).mp ((memLp_two_iff_integrable_sq hasm.norm).mpr h2)
    have hnorm_le : ‖V‖ ^ 2 ≤ @inner ℝ (XSub hΩ D) _ Y V := by
      rw [← real_inner_self_eq_norm_sq]
      change @inner ℝ (HSpace D) _ V.1 V.1 ≤ @inner ℝ (HSpace D) _ Y.1 V.1
      rw [inner_HSpace_eq_sum V.1 V.1, inner_HSpace_eq_sum Y.1 V.1]
      have hae0 : ∫ z, comp0 V.1 z * comp0 V.1 z ∂μχ D = ∫ z, comp0 Y.1 z * comp0 V.1 z ∂μχ D :=
        integral_congr_ae (hV0.mono fun z hz => by
          have hz' : comp0 V.1 z = max (comp0 Y.1 z) 0 := hz
          dsimp only; rw [hz']; by_cases h : 0 ≤ comp0 Y.1 z
          · rw [max_eq_left h]
          · rw [max_eq_right (le_of_not_ge h), mul_zero, mul_zero])
      have hposInd_le : ∀ t g : ℝ, (posInd t * g) * (posInd t * g) ≤ g * (posInd t * g) := fun t g => by
        unfold posInd; split_ifs <;> nlinarith [sq_nonneg g]
      have hae1 : ∫ z, comp1 V.1 z * comp1 V.1 z ∂μw D ≤ ∫ z, comp1 Y.1 z * comp1 V.1 z ∂μw D :=
        integral_mono_ae ((hmem_l2_comp1 V.1).integrable_mul (hmem_l2_comp1 V.1))
          ((hmem_l2_comp1 Y.1).integrable_mul (hmem_l2_comp1 V.1))
          (hV1.mono fun z hz => by
            have hz' : comp1 V.1 z = posInd (comp0 Y.1 z) * comp1 Y.1 z := hz
            dsimp only; rw [hz']; exact hposInd_le _ _)
      have hae2 : ∫ z, comp2 V.1 z * comp2 V.1 z ∂μw D ≤ ∫ z, comp2 Y.1 z * comp2 V.1 z ∂μw D :=
        integral_mono_ae ((hmem_l2_comp2 V.1).integrable_mul (hmem_l2_comp2 V.1))
          ((hmem_l2_comp2 Y.1).integrable_mul (hmem_l2_comp2 V.1))
          (hV2.mono fun z hz => by
            have hz' : comp2 V.1 z = posInd (comp0 Y.1 z) * comp2 Y.1 z := hz
            dsimp only; rw [hz']; exact hposInd_le _ _)
      linarith
    have hle0 : ‖V‖ ^ 2 ≤ 0 := by
      have hY_neg : @inner ℝ (XSub hΩ D) _ Y V = -(∫ z, Hε z * comp0 V.1 z ∂μχ D) := by
        rw [hinner_Y V, Finset.sum_eq_zero fun i _ => by
          by_cases hi : d i = 0 <;> simp [hi, hV_d0], zero_sub]
      have hnn : 0 ≤ ∫ z, Hε z * comp0 V.1 z ∂μχ D := by
        have hae_Ω : ∀ᵐ z ∂μχ D, z ∈ Ω := by
          unfold μχ; exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem hΩ.1.measurableSet)
        exact integral_nonneg_of_ae (by
          filter_upwards [hae_Ω, hV0] with z hz h0
          exact mul_nonneg (by linarith [hH_lb z (subset_closure hz)]) (by rw [h0]; exact le_max_right _ _))
      linarith
    have hV_eq0 : V = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg V])
    have hcomp_zero : comp0 V.1 =ᵐ[μχ D] 0 := by rw [hV_eq0]; exact hq0.ae (Lp.coeFn_zero ℝ 2 (μtot D))
    filter_upwards [hV0, hcomp_zero] with z h1 h2
    have hmx : max (comp0 Y.1 z) 0 = 0 := h1.symm.trans h2
    exact (le_max_left _ _).trans_eq hmx
  · have hM_pos : 0 < M := lt_of_le_of_ne hM_nn (Ne.symm hM0)
    obtain ⟨U, _, hU0, hU1, hU2, hUev⟩ := compSeqX hΩ D
      (σ := fun m => smoothMinOne (1 / ((m : ℝ) + 1))) (σ_lim := fun t => min t 1)
      (σ'_lim := fun t => 1 - posInd (t - 1))
      (fun m => smoothMinOne_contDiff (by positivity))
      (fun m => smoothMinOne_zero _)
      (fun m t => smoothMinOne_deriv_mem (by positivity) t)
      smoothMinOne_tendsto smoothMinOne_deriv_tendsto hm1 hm2 (M⁻¹ • Y)
    let W : XSub hΩ D := M • U
    let V : XSub hΩ D := Y - W
    have hV_d0 : ∀ i : Fin D.N, d i ≠ 0 → evalCLM hΩ D i V = 0 := fun i hi => by
      dsimp [V, W]; rw [map_sub, map_smul, smul_eq_mul, hUev i, map_smul, smul_eq_mul]
      have h1 : M⁻¹ * evalCLM hΩ D i Y ≤ 1 := by
        calc M⁻¹ * evalCLM hΩ D i Y ≤ M⁻¹ * M := mul_le_mul_of_nonneg_left (hd_le i hi) (inv_pos.mpr hM_pos).le
          _ = 1 := inv_mul_cancel₀ hM_pos.ne'
      rw [min_eq_left h1, ← mul_assoc, mul_inv_cancel₀ hM_pos.ne', one_mul, sub_self]
    have hW0' : comp0 W.1 =ᵐ[μχ D] fun z => min (comp0 Y.1 z) M := by
      have h1 := hq0.ae (Lp.coeFn_smul M U.1)
      have h2 := hq0.ae (Lp.coeFn_smul M⁻¹ Y.1)
      filter_upwards [h1, hU0, h2] with z ha hb hc
      dsimp [W]; change (M • U.1) (0, z) = _
      rw [ha]; change M * comp0 U.1 z = _
      rw [hb]; change M * min ((M⁻¹ • Y.1) (0, z)) 1 = _
      rw [hc]; change M * min (M⁻¹ * comp0 Y.1 z) 1 = _
      rw [mul_min_of_nonneg _ _ hM_pos.le, ← mul_assoc, mul_inv_cancel₀ hM_pos.ne', one_mul, mul_one]
    have hV0' : comp0 V.1 =ᵐ[μχ D] fun z => max (comp0 Y.1 z - M) 0 := by
      have hsub := hq0.ae (Lp.coeFn_sub Y.1 W.1)
      filter_upwards [hsub, hW0'] with z ha hb
      dsimp [V]; change (Y.1 - W.1) (0, z) = _
      rw [ha]; change comp0 Y.1 z - comp0 W.1 z = _; rw [hb]
      by_cases h : comp0 Y.1 z ≤ M
      · rw [min_eq_left h, sub_self, max_eq_right (by linarith)]
      · rw [min_eq_right (le_of_not_ge h), max_eq_left (by linarith)]
    have hnorm_le : ‖V‖ ^ 2 ≤ -(∫ z, (Hε z + M) * comp0 V.1 z ∂μχ D) := by
      have hpyth : ‖V‖ ^ 2 = @inner ℝ (XSub hΩ D) _ Y V - @inner ℝ (XSub hΩ D) _ W V := by
        rw [← real_inner_self_eq_norm_sq, show V = Y - W from rfl, inner_sub_left]
      rw [hpyth, hinner_Y V, Finset.sum_eq_zero fun i _ => by
        by_cases hi : d i = 0 <;> simp [hi, hV_d0], zero_sub]
      have hWV : ∫ z, M * comp0 V.1 z ∂μχ D ≤ @inner ℝ (XSub hΩ D) _ W V := by
        change _ ≤ @inner ℝ (HSpace D) _ W.1 V.1
        rw [inner_HSpace_eq_sum W.1 V.1]
        have h0_eq : ∫ z, comp0 W.1 z * comp0 V.1 z ∂μχ D = ∫ z, M * comp0 V.1 z ∂μχ D :=
          integral_congr_ae (by
            filter_upwards [hW0', hV0'] with z hw hv
            rw [hw, hv]; by_cases h : comp0 Y.1 z ≤ M
            · rw [max_eq_right (by linarith), mul_zero, mul_zero]
            · rw [min_eq_right (le_of_not_ge h)])
        have horth_ind_nn : ∀ (t g : ℝ), 0 ≤ ((1 - posInd (t - 1)) * g) * (g - (1 - posInd (t - 1)) * g) := fun t g => by
          unfold posInd; split_ifs <;> nlinarith [sq_nonneg g]
        have h1_sm := hq1.ae (Lp.coeFn_smul M U.1)
        have h1_sm' := hq1.ae (Lp.coeFn_smul M⁻¹ Y.1)
        have h1_sub := hq1.ae (Lp.coeFn_sub Y.1 W.1)
        have h0_w : (fun z => comp0 (M⁻¹ • Y).1 z) =ᵐ[μw D] fun z => M⁻¹ * comp0 Y.1 z :=
          (muw_ac_much hΩ D).ae_le (hq0.ae (Lp.coeFn_smul M⁻¹ Y.1))
        have h1_nn : 0 ≤ ∫ z, comp1 W.1 z * comp1 V.1 z ∂μw D :=
          integral_nonneg_of_ae (by
            filter_upwards [h1_sm, hU1, h1_sm', h1_sub, h0_w] with z h1 h2 h3 h4 h5
            have hw1 : comp1 W.1 z = (1 - posInd (M⁻¹ * comp0 Y.1 z - 1)) * comp1 Y.1 z := by
              change (M • U.1) (1, z) = _; rw [h1]; change M * comp1 U.1 z = _
              rw [h2, h5]; change M * ((1 - posInd (M⁻¹ * comp0 Y.1 z - 1)) * (M⁻¹ • Y.1) (1, z)) = _
              rw [h3]; change M * ((1 - posInd (M⁻¹ * comp0 Y.1 z - 1)) * (M⁻¹ * comp1 Y.1 z)) = _
              field_simp [hM_pos.ne']
            have hv1 : comp1 V.1 z = comp1 Y.1 z - comp1 W.1 z := h4
            rw [hv1, hw1]; exact horth_ind_nn _ _)
        have h2_sm := hq2.ae (Lp.coeFn_smul M U.1)
        have h2_sm' := hq2.ae (Lp.coeFn_smul M⁻¹ Y.1)
        have h2_sub := hq2.ae (Lp.coeFn_sub Y.1 W.1)
        have h2_nn : 0 ≤ ∫ z, comp2 W.1 z * comp2 V.1 z ∂μw D :=
          integral_nonneg_of_ae (by
            filter_upwards [h2_sm, hU2, h2_sm', h2_sub, h0_w] with z h1 h2 h3 h4 h5
            have hw2 : comp2 W.1 z = (1 - posInd (M⁻¹ * comp0 Y.1 z - 1)) * comp2 Y.1 z := by
              change (M • U.1) (2, z) = _; rw [h1]; change M * comp2 U.1 z = _
              rw [h2, h5]; change M * ((1 - posInd (M⁻¹ * comp0 Y.1 z - 1)) * (M⁻¹ • Y.1) (2, z)) = _
              rw [h3]; change M * ((1 - posInd (M⁻¹ * comp0 Y.1 z - 1)) * (M⁻¹ * comp2 Y.1 z)) = _
              field_simp [hM_pos.ne']
            have hv2 : comp2 V.1 z = comp2 Y.1 z - comp2 W.1 z := h4
            rw [hv2, hw2]; exact horth_ind_nn _ _)
        linarith
      obtain ⟨MH, hMH⟩ := hΩ.2.2.1.exists_bound_of_continuousOn hHε.continuous.continuousOn
      have hae_Ω : ∀ᵐ z ∂μχ D, z ∈ Ω := by
        unfold μχ; exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem hΩ.1.measurableSet)
      have hi1 : Integrable (fun z => Hε z * comp0 V.1 z) (μχ D) :=
        ((MemLp.of_bound hHε.continuous.aestronglyMeasurable (max MH 0)
          (hae_Ω.mono fun z hz => (hMH z (subset_closure hz)).trans (le_max_left _ _)) : MemLp Hε 2 (μχ D))).integrable_mul
          (memLp_comp0 V.1)
      have hi2 : Integrable (fun z => M * comp0 V.1 z) (μχ D) :=
        ((memLp_comp0 V.1).integrable one_le_two).const_mul M
      rw [show (∫ z, (Hε z + M) * comp0 V.1 z ∂μχ D) =
        (∫ z, Hε z * comp0 V.1 z ∂μχ D) + ∫ z, M * comp0 V.1 z ∂μχ D by
          rw [← integral_add hi1 hi2]; exact integral_congr_ae (Filter.Eventually.of_forall fun _ => by ring)]
      linarith
    have hnn : 0 ≤ ∫ z, (Hε z + M) * comp0 V.1 z ∂μχ D := by
      have hae_Ω : ∀ᵐ z ∂μχ D, z ∈ Ω := by
        unfold μχ; exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem hΩ.1.measurableSet)
      exact integral_nonneg_of_ae (by
        filter_upwards [hae_Ω, hV0'] with z hz h0
        exact mul_nonneg (by linarith [hH_lb z (subset_closure hz)]) (by rw [h0]; exact le_max_right _ _))
    have hV_eq0 : V = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg V, hnorm_le, hnn])
    have hcomp_zero : comp0 V.1 =ᵐ[μχ D] 0 := by rw [hV_eq0]; exact hq0.ae (Lp.coeFn_zero ℝ 2 (μtot D))
    filter_upwards [hV0', hcomp_zero] with z h1 h2
    have hmx : max (comp0 Y.1 z - M) 0 = 0 := h1.symm.trans h2
    linarith [le_max_left (comp0 Y.1 z - M) 0]

/-! ### Complete discrete optimality bounds (`MB2` + `MB3` inputs) -/

lemma discrete_opt_bounds {Ω : Set ℂ} (hΩ : SmoothDom Ω) (D : WeightData Ω)
    {Hε : ℂ → ℝ} (hHε : ContDiff ℝ smTop Hε)
    {hε : ℝ} (hhε : 0 ≤ hε) (hH_bd : ∀ z ∈ closure Ω, |Hε z| ≤ hε)
    (uH : XSub hΩ D)
    (huH : ∀ V : XSub hΩ D, @inner ℝ (XSub hΩ D) _ uH V = ∫ z, Hε z * comp0 V.1 z ∂μχ D)
    (d : Fin D.N → ℤ)
    (hopt : ∀ d' : Fin D.N → ℤ,
      ‖(∑ i, (d i : ℝ) • Gvec hΩ D i) - uH‖ ^ 2 ≤ ‖(∑ i, (d' i : ℝ) • Gvec hΩ D i) - uH‖ ^ 2) :
    let Y : XSub hΩ D := (∑ i, (d i : ℝ) • Gvec hΩ D i) - uH
    let y : Fin D.N → ℝ := fun i => evalCLM hΩ D i Y
    (∀ i : Fin D.N, -(Gmat hΩ D i i) / 2 ≤ y i ∧ y i ≤ Gmat hΩ D i i / 2) ∧
    (∀ i j : Fin D.N, 2 * (y i - y j) + Gmat hΩ D i i + Gmat hΩ D j j - 2 * Gmat hΩ D i j ≥ 0) ∧
    (∀ i : Fin D.N, d i ≠ 0 → Gmat hΩ D i i ≤ 2 * hε ∧ |y i| ≤ hε) ∧
    (∀ᵐ z ∂μχ D, |comp0 Y.1 z| ≤ hε) ∧
    ((∀ z ∈ closure Ω, 0 ≤ Hε z) →
      ∀ᵐ z ∂μχ D, ∀ M : ℝ, 0 ≤ M → (∀ i : Fin D.N, d i ≠ 0 → y i ≤ M) → comp0 Y.1 z ≤ M) := by
  intro Y y
  have hpert : ∀ u : Fin D.N → ℤ,
      0 ≤ 2 * (∑ i : Fin D.N, (u i : ℝ) * y i) +
          ∑ i : Fin D.N, ∑ j : Fin D.N, (u i : ℝ) * Gmat hΩ D i j * (u j : ℝ) := fun u => by
    let U : XSub hΩ D := ∑ i : Fin D.N, (u i : ℝ) • Gvec hΩ D i
    have hY' : (∑ i, ((d i + u i : ℤ) : ℝ) • Gvec hΩ D i) - uH = Y + U := by
      dsimp [Y, U]; push_cast
      have hsum : ∑ i : Fin D.N, ((d i : ℝ) + (u i : ℝ)) • Gvec hΩ D i =
          (∑ i : Fin D.N, (d i : ℝ) • Gvec hΩ D i) + ∑ i : Fin D.N, (u i : ℝ) • Gvec hΩ D i := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => add_smul _ _ _
      rw [hsum]; abel
    have hle := hopt (fun i => d i + u i)
    rw [hY'] at hle
    have hexp : ‖Y + U‖ ^ 2 = ‖Y‖ ^ 2 + 2 * @inner ℝ (XSub hΩ D) _ U Y + ‖U‖ ^ 2 := by
      change ‖Y.1 + U.1‖ ^ 2 = ‖Y.1‖ ^ 2 + 2 * @inner ℝ (HSpace D) _ U.1 Y.1 + ‖U.1‖ ^ 2
      rw [norm_add_sq_real, real_inner_comm]
    have hU_val : U.1 = ∑ i : Fin D.N, (u i : ℝ) • (Gvec hΩ D i).1 := by
      have h1 : U.1 = (XSub hΩ D).subtype (∑ i : Fin D.N, (u i : ℝ) • Gvec hΩ D i) := rfl
      rw [h1, map_sum]; rfl
    have hUY : @inner ℝ (XSub hΩ D) _ U Y = ∑ i : Fin D.N, (u i : ℝ) * y i := by
      change @inner ℝ (HSpace D) _ U.1 Y.1 = _
      rw [hU_val, sum_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [real_inner_smul_left]; exact congrArg ((u i : ℝ) * ·) (inner_Gvec hΩ D i Y)
    have hUU : ‖U‖ ^ 2 = ∑ i : Fin D.N, ∑ j : Fin D.N, (u i : ℝ) * Gmat hΩ D i j * (u j : ℝ) := by
      rw [← real_inner_self_eq_norm_sq]
      change @inner ℝ (HSpace D) _ U.1 U.1 = _
      rw [hU_val, sum_inner]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [real_inner_smul_left, real_inner_smul_right]
      have hgg : @inner ℝ (HSpace D) _ (Gvec hΩ D i).1 (Gvec hΩ D j).1 = Gmat hΩ D i j := rfl
      rw [hgg]; ring
    rw [hexp, hUY, hUU] at hle; linarith
  have hsingle : ∀ i : Fin D.N, -(Gmat hΩ D i i) / 2 ≤ y i ∧ y i ≤ Gmat hΩ D i i / 2 := fun i => by
    have h1 := hpert (fun k => if k = i then 1 else 0)
    have h2 := hpert (fun k => if k = i then -1 else 0)
    simp at h1 h2; exact ⟨by linarith, by linarith⟩
  have hpair : ∀ i j : Fin D.N, 2 * (y i - y j) + Gmat hΩ D i i + Gmat hΩ D j j - 2 * Gmat hΩ D i j ≥ 0 := fun i j => by
    by_cases hij : i = j
    · subst hij; linarith
    · have h := hpert (fun k => if k = i then 1 else if k = j then -1 else 0)
      have hGsym : Gmat hΩ D j i = Gmat hΩ D i j := by
        have := congrFun (congrFun (Gmat_posDef hΩ D).1.eq i) j; simpa [Matrix.conjTranspose_apply] using this
      have hpair_sum : ∀ f : Fin D.N → ℝ, (∀ k, k ≠ i → k ≠ j → f k = 0) →
          ∑ k : Fin D.N, f k = f i + f j := fun f hf => by
        rw [← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset (Fin D.N))) fun k _ hk => by
          have : k ≠ i ∧ k ≠ j := by simpa [Finset.mem_insert, Finset.mem_singleton] using hk
          exact hf k this.1 this.2, Finset.sum_pair hij]
      have hs1 : ∑ k : Fin D.N, ((if k = i then (1 : ℤ) else if k = j then -1 else 0 : ℤ) : ℝ) * y k = y i - y j := by
        rw [hpair_sum _ fun k hki hkj => by simp [hki, hkj]]; simp [Ne.symm hij]; ring
      have hs2 : ∑ k : Fin D.N, ∑ l : Fin D.N,
          ((if k = i then (1 : ℤ) else if k = j then -1 else 0 : ℤ) : ℝ) * Gmat hΩ D k l *
          ((if l = i then (1 : ℤ) else if l = j then -1 else 0 : ℤ) : ℝ) =
          Gmat hΩ D i i + Gmat hΩ D j j - 2 * Gmat hΩ D i j := by
        have hin : ∀ k : Fin D.N, ∑ l : Fin D.N,
            ((if k = i then (1 : ℤ) else if k = j then -1 else 0 : ℤ) : ℝ) * Gmat hΩ D k l *
            ((if l = i then (1 : ℤ) else if l = j then -1 else 0 : ℤ) : ℝ) =
            ((if k = i then (1 : ℤ) else if k = j then -1 else 0 : ℤ) : ℝ) * (Gmat hΩ D k i - Gmat hΩ D k j) := fun k => by
          rw [hpair_sum _ fun l hli hlj => by simp [hli, hlj]]; simp [Ne.symm hij]
          by_cases hki : k = i <;> by_cases hkj : k = j <;> simp [hki, hkj, Ne.symm hij] <;> ring
        simp_rw [hin]
        rw [hpair_sum _ fun k hki hkj => by simp [hki, hkj]]; simp [Ne.symm hij, hGsym]; ring
      rw [hs1, hs2] at h; linarith
  have hact : ∀ i : Fin D.N, d i ≠ 0 → Gmat hΩ D i i ≤ 2 * hε ∧ |y i| ≤ hε := by
    let S : Finset (Fin D.N) := Finset.univ.filter fun i => d i ≠ 0
    let n : ℕ := S.card
    let equiv := S.equivFin
    let e : Fin n ↪ Fin D.N := ⟨fun k => (equiv.symm k).1, fun a b hab => equiv.symm.injective (Subtype.ext hab)⟩
    let LS := LSmat hΩ D e
    let GS := GSmat hΩ D e
    let g : Fin n → ℝ := fun k => ∑ l : Fin n, LS k l
    let r : Fin n → ℝ := fun k => hε * g k - ∫ z, Hε z * comp0 (VSvec hΩ D e k).1 z ∂μχ D
    let x : Fin n → ℝ := fun k => y (e k) + hε
    let dS : Fin n → ℤ := fun k => d (e k)
    have hLS_sym : LS.IsSymm := (LSmat_posDef hΩ D e).1
    have hGS_sym : GS.IsSymm := (GSmat_posDef hΩ D e).1
    have hg_ge : ∀ k : Fin n, ∫ z, comp0 (VSvec hΩ D e k).1 z ∂μχ D ≤ g k := fun k => by
      rw [integral_chi_mul_eq_μχ hΩ D]; exact rowSum_LSmat_ge_integral hΩ D e k
    have hg_pos : ∀ k : Fin n, 0 < g k := fun k => by
      have hp := integral_chi_VSvec_pos hΩ D e k
      have h1 : 0 < (2 * Real.pi)⁻¹ * ∫ z in Ω, D.χ z * comp0 (VSvec hΩ D e k).1 z := mul_pos (by positivity) hp
      exact lt_of_lt_of_le h1 (rowSum_LSmat_ge_integral hΩ D e k)
    have hae_Ω : ∀ᵐ z ∂μχ D, z ∈ Ω := by
      unfold μχ; exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem hΩ.1.measurableSet)
    have hV_nn : ∀ k : Fin n, ∀ᵐ z ∂μχ D, 0 ≤ comp0 (VSvec hΩ D e k).1 z := fun k =>
      (VSvec_comp0_and_eval_bounds hΩ D e k).1.mono fun _ h => h.1
    have hr_nn : ∀ k : Fin n, 0 ≤ r k := fun k => by
      dsimp [r]
      have hle : ∫ z, Hε z * comp0 (VSvec hΩ D e k).1 z ∂μχ D ≤ hε * ∫ z, comp0 (VSvec hΩ D e k).1 z ∂μχ D := by
        have : IsFiniteMeasure (μχ D) := isFiniteMeasure_μχ hΩ D
        obtain ⟨MH, hMH⟩ := hΩ.2.2.1.exists_bound_of_continuousOn hHε.continuous.continuousOn
        have hi1 : Integrable (fun z => Hε z * comp0 (VSvec hΩ D e k).1 z) (μχ D) :=
          ((MemLp.of_bound hHε.continuous.aestronglyMeasurable (max MH 0)
            (hae_Ω.mono fun z hz => (hMH z (subset_closure hz)).trans (le_max_left _ _)) : MemLp Hε 2 (μχ D))).integrable_mul
            (memLp_comp0 (VSvec hΩ D e k).1)
        have hi2 : Integrable (fun z => hε * comp0 (VSvec hΩ D e k).1 z) (μχ D) :=
          ((memLp_comp0 (VSvec hΩ D e k).1).integrable one_le_two).const_mul hε
        rw [← integral_const_mul]
        exact integral_mono_ae hi1 hi2 (by
          filter_upwards [hae_Ω, hV_nn k] with z hz hv
          exact mul_le_mul_of_nonneg_right (abs_le.mp (hH_bd z (subset_closure hz))).2 hv)
      linarith [mul_le_mul_of_nonneg_left (hg_ge k) hhε]
    have hr_hi : ∀ k : Fin n, r k ≤ 2 * hε * g k := fun k => by
      dsimp [r]
      have hge : -(hε * ∫ z, comp0 (VSvec hΩ D e k).1 z ∂μχ D) ≤ ∫ z, Hε z * comp0 (VSvec hΩ D e k).1 z ∂μχ D := by
        have : IsFiniteMeasure (μχ D) := isFiniteMeasure_μχ hΩ D
        obtain ⟨MH, hMH⟩ := hΩ.2.2.1.exists_bound_of_continuousOn hHε.continuous.continuousOn
        have hi1 : Integrable (fun z => Hε z * comp0 (VSvec hΩ D e k).1 z) (μχ D) :=
          ((MemLp.of_bound hHε.continuous.aestronglyMeasurable (max MH 0)
            (hae_Ω.mono fun z hz => (hMH z (subset_closure hz)).trans (le_max_left _ _)) : MemLp Hε 2 (μχ D))).integrable_mul
            (memLp_comp0 (VSvec hΩ D e k).1)
        have hi2 : Integrable (fun z => (-hε) * comp0 (VSvec hΩ D e k).1 z) (μχ D) :=
          ((memLp_comp0 (VSvec hΩ D e k).1).integrable one_le_two).const_mul (-hε)
        have h := integral_mono_ae hi2 hi1 (by
          filter_upwards [hae_Ω, hV_nn k] with z hz hv
          exact mul_le_mul_of_nonneg_right (abs_le.mp (hH_bd z (subset_closure hz))).1 hv)
        rw [integral_const_mul, neg_mul] at h; exact h
      linarith [mul_le_mul_of_nonneg_left (hg_ge k) hhε]
    have heq_Lx : ∀ k : Fin n, ∑ l : Fin n, LS k l * x l = (dS k : ℝ) + r k := fun k => by
      dsimp [x, g, r, y]
      have hsum1 : ∑ l : Fin n, LS k l * (evalCLM hΩ D (e l) Y + hε) =
          @inner ℝ (XSub hΩ D) _ (VSvec hΩ D e k) Y + hε * ∑ l : Fin n, LS k l := by
        rw [inner_VSvec, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun l _ => by ring
      rw [hsum1]
      have hVY : @inner ℝ (XSub hΩ D) _ (VSvec hΩ D e k) Y =
          (dS k : ℝ) - ∫ z, Hε z * comp0 (VSvec hΩ D e k).1 z ∂μχ D := by
        have hsub : @inner ℝ (XSub hΩ D) _ (VSvec hΩ D e k) Y =
            @inner ℝ (XSub hΩ D) _ (VSvec hΩ D e k) (∑ m : Fin D.N, (d m : ℝ) • Gvec hΩ D m) -
            @inner ℝ (XSub hΩ D) _ (VSvec hΩ D e k) uH := inner_sub_right _ _ _
        rw [hsub, real_inner_comm uH (VSvec hΩ D e k), huH]
        congr 1
        have hsum_d : @inner ℝ (XSub hΩ D) _ (VSvec hΩ D e k) (∑ m : Fin D.N, (d m : ℝ) • Gvec hΩ D m) =
            ∑ m : Fin D.N, (d m : ℝ) * evalCLM hΩ D m (VSvec hΩ D e k) := by
          change @inner ℝ (HSpace D) _ (VSvec hΩ D e k).1 ((∑ m : Fin D.N, (d m : ℝ) • Gvec hΩ D m).1) = _
          rw [show (∑ m : Fin D.N, (d m : ℝ) • Gvec hΩ D m).1 = ∑ m : Fin D.N, (d m : ℝ) • (Gvec hΩ D m).1 from
            by change (XSub hΩ D).subtype _ = _; rw [map_sum]; rfl, inner_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [real_inner_smul_right, real_inner_comm]
          exact congrArg ((d m : ℝ) * ·) (inner_Gvec hΩ D m (VSvec hΩ D e k))
        rw [hsum_d]
        have hred : ∑ m : Fin D.N, (d m : ℝ) * evalCLM hΩ D m (VSvec hΩ D e k) =
            ∑ l : Fin n, (d (e l) : ℝ) * evalCLM hΩ D (e l) (VSvec hΩ D e k) := by
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image e)) fun m _ hm => by
            have h0 : d m = 0 := by
              by_contra hne; exact hm (Finset.mem_image.mpr ⟨equiv ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, hne⟩⟩,
                Finset.mem_univ _, by dsimp [e]; exact congrArg Subtype.val (equiv.symm_apply_apply _)⟩)
            simp [h0]]
          exact Finset.sum_image fun a _ b _ hab => e.injective hab
        rw [hred]; simp [evalCLM_VSvec, dS]
      rw [hVY]; ring
    have hopt_S : ∀ u : Fin n → ℤ,
        0 ≤ 2 * (∑ k : Fin n, (u k : ℝ) * (x k - hε)) +
            ∑ k : Fin n, ∑ l : Fin n, (u k : ℝ) * GS k l * (u l : ℝ) := fun u => by
      let uF : Fin D.N → ℤ := fun m => if hm : m ∈ S then u (equiv ⟨m, hm⟩) else 0
      have huF_e : ∀ k : Fin n, uF (e k) = u k := fun k => by
        have hm : e k ∈ S := (equiv.symm k).2
        dsimp [uF]; rw [dite_eq_left hm]
        have : (⟨e k, hm⟩ : S) = equiv.symm k := Subtype.ext rfl
        rw [this, equiv.apply_symm_apply]
      have h := hpert uF
      have he_eq : ∀ (m : Fin D.N) (hms : m ∈ S), e (equiv ⟨m, hms⟩) = m := fun m hms => by
        dsimp [e]; exact congrArg Subtype.val (equiv.symm_apply_apply ⟨m, hms⟩)
      have hs1 : ∑ m : Fin D.N, (uF m : ℝ) * y m = ∑ k : Fin n, (u k : ℝ) * (x k - hε) := by
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image e)) fun m _ hm => by
          have hn : m ∉ S := fun hms => hm (Finset.mem_image.mpr ⟨equiv ⟨m, hms⟩, Finset.mem_univ _, he_eq m hms⟩)
          simp [uF, hn]]
        rw [Finset.sum_image fun a _ b _ hab => e.injective hab]
        exact Finset.sum_congr rfl fun k _ => by rw [huF_e k]; dsimp [x]; ring
      have hs2 : ∑ m : Fin D.N, ∑ l : Fin D.N, (uF m : ℝ) * Gmat hΩ D m l * (uF l : ℝ) =
          ∑ k : Fin n, ∑ l : Fin n, (u k : ℝ) * GS k l * (u l : ℝ) := by
        have hin : ∀ m : Fin D.N, ∑ l : Fin D.N, (uF m : ℝ) * Gmat hΩ D m l * (uF l : ℝ) =
            ∑ l : Fin n, (uF m : ℝ) * Gmat hΩ D m (e l) * (u l : ℝ) := fun m => by
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image e)) fun l _ hl => by
            have hn : l ∉ S := fun hls => hl (Finset.mem_image.mpr ⟨equiv ⟨l, hls⟩, Finset.mem_univ _, he_eq l hls⟩)
            simp [uF, hn]]
          rw [Finset.sum_image fun a _ b _ hab => e.injective hab]
          exact Finset.sum_congr rfl fun l _ => by rw [huF_e l]
        simp_rw [hin]
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image e)) fun m _ hm => by
          have hn : m ∉ S := fun hms => hm (Finset.mem_image.mpr ⟨equiv ⟨m, hms⟩, Finset.mem_univ _, he_eq m hms⟩)
          simp [uF, hn]]
        rw [Finset.sum_image fun a _ b _ hab => e.injective hab]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [huF_e k]; rfl
      rw [hs1, hs2] at h; exact h
    obtain ⟨hG_bd, hx_bd⟩ := mb2_pointwise_bound LS GS (LSmat_posDef hΩ D e)
      (LSmat_mul_GSmat hΩ D e) (GSmat_mul_LSmat hΩ D e) hGS_sym
      (fun a b hab => LSmat_offDiag_nonpos hΩ D e hab) g r x dS
      (fun k => (Finset.mem_filter.mp (equiv.symm k).2).2) hg_pos (fun _ => rfl)
      hε hhε hr_nn hr_hi heq_Lx hopt_S
    intro i hi
    have hmem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    let k : Fin n := equiv ⟨i, hmem⟩
    have hek : e k = i := by dsimp [e, k]; exact congrArg Subtype.val (equiv.symm_apply_apply ⟨i, hmem⟩)
    exact ⟨by have := hG_bd k; simpa [GS, GSmat, hek] using this,
           by have := hx_bd k; simpa [x, hek] using this⟩
  have hY_upper : ∀ᵐ z ∂μχ D, comp0 Y.1 z ≤ hε :=
    Y_upper_trunc_ae hΩ D hHε d uH huH hhε (fun z hz => (abs_le.mp (hH_bd z hz)).1)
      (fun i hi => (abs_le.mp (hact i hi).2).2)
  have hY_lower : ∀ᵐ z ∂μχ D, -hε ≤ comp0 Y.1 z := by
    have hneg_uH : ∀ V : XSub hΩ D, @inner ℝ (XSub hΩ D) _ (-uH) V = ∫ z, (-Hε z) * comp0 V.1 z ∂μχ D := fun V => by
      rw [inner_neg_left, huH V, ← integral_neg]; exact integral_congr_ae (Filter.Eventually.of_forall fun _ => by ring)
    have hneg_eq : (∑ j : Fin D.N, ((-d j : ℤ) : ℝ) • Gvec hΩ D j) - (-uH) = -Y := by
      have hs : (∑ j : Fin D.N, ((-d j : ℤ) : ℝ) • Gvec hΩ D j) = -(∑ j : Fin D.N, (d j : ℝ) • Gvec hΩ D j) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ => by rw [Int.cast_neg]; exact neg_smul (d j : ℝ) (Gvec hΩ D j)
      rw [hs]; dsimp [Y]; abel
    have h := Y_upper_trunc_ae hΩ D hHε.neg (fun j => -d j) (-uH) hneg_uH hhε
      (fun z hz => by linarith [(abs_le.mp (hH_bd z hz)).2])
      (fun i hi => by
        rw [hneg_eq, map_neg]; have hdi : d i ≠ 0 := fun h0 => hi (by simp [h0])
        linarith [(abs_le.mp (hact i hdi).2).1])
    have hq0 : QuasiMeasurePreserving (Prod.mk (0 : Fin 3)) (μχ D) (μtot D) :=
      ⟨measurable_prodMk_left.aemeasurable, by
        unfold μtot
        exact Measure.AbsolutelyContinuous.trans Measure.AbsolutelyContinuous.rfl
          ((Measure.le_add_right le_rfl).trans (Measure.le_add_right le_rfl)).absolutelyContinuous⟩
    rw [hneg_eq] at h
    filter_upwards [h, hq0.ae (Lp.coeFn_neg Y.1)] with z hz hng
    have hng' : comp0 (-Y).1 z = -comp0 Y.1 z := hng
    linarith
  have hpos_cap : (∀ z ∈ closure Ω, 0 ≤ Hε z) →
      ∀ᵐ z ∂μχ D, ∀ M : ℝ, 0 ≤ M → (∀ i : Fin D.N, d i ≠ 0 → y i ≤ M) → comp0 Y.1 z ≤ M := fun hHnn => by
    by_cases hS : ∃ i : Fin D.N, d i ≠ 0
    · let S : Finset (Fin D.N) := Finset.univ.filter fun i => d i ≠ 0
      have hSne : S.Nonempty := let ⟨i, hi⟩ := hS; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
      let M₀ : ℝ := max 0 (S.sup' hSne y)
      have h0 : ∀ᵐ z ∂μχ D, comp0 Y.1 z ≤ M₀ :=
        Y_upper_trunc_ae hΩ D hHε d uH huH (le_max_left _ _)
          (fun z hz => by linarith [hHnn z hz, le_max_left (0 : ℝ) (S.sup' hSne y)])
          (fun i hi => (Finset.le_sup' y (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)).trans (le_max_right _ _))
      exact h0.mono fun z hz M hM hMy => hz.trans (max_le hM (Finset.sup'_le hSne _ fun i hi =>
        hMy i (Finset.mem_filter.mp hi).2))
    · have h0 : ∀ᵐ z ∂μχ D, comp0 Y.1 z ≤ 0 :=
        Y_upper_trunc_ae hΩ D hHε d uH huH le_rfl (fun z hz => by simpa using hHnn z hz)
          (fun i hi => absurd ⟨i, hi⟩ hS)
      exact h0.mono fun z hz M hM _ => hz.trans hM
  exact ⟨hsingle, hpair, hact,
    by filter_upwards [hY_lower, hY_upper] with z h1 h2; exact abs_le.mpr ⟨h1, h2⟩, hpos_cap⟩

end IntProj
end GeoFreeBdy
