module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.MapDegreeDefects.ScalarColumnImage
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.MapDegreeDefects.RedBound
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.MapDegreeDefects.InfLeOfRightLeInfLeOfLeftLe
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.MapDegreeDefects.MulLeLog
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.MapDegreeDefects.WordSupInfLeAssocOfLe
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaloisGaussianGeometry.RelativeSizeBounds.FoundationsLemmas2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0

theorem supportMonomialIff {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {y : M.F} {R : ℕ} :
    StepLogCondition y 1 R ↔ BinaryForms.IsIntegerStepWithin y R := by
  simp only [StepLogCondition, BinaryForms.IsIntegerStepWithin, div_one, one_mul]
  refine and_congr_right fun h => and_congr_right fun _ => ⟨fun h' => h' _ (lt_add_one _), fun h' a ha => ?_⟩
  have : (R : ℤ) + 1 ≤ ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
  exact le_bot_iff.1 ((h a).le.trans ((y.anti (by exact_mod_cast this)).trans h'.le))
theorem StepLogCondition.box {L : Type} [CompleteRankLattice L] {y z : L2Filtration L} {δ R R' : ℝ} (hδ : 0 < δ) (hy : StepLogCondition y δ R) (hz : StepLogCondition z δ R') :
    StepLogCondition (y ⊞₂ z) δ (R + R') := by
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · rw [hy.stepEqConv hδ hz, hy.stepEqConv hδ hz, mul_div_cancel_left₀ _ hδ.ne', Int.ceil_intCast]
  · rw [L2Filtration.stepEqIcc]
    refine top_le_iff.1 (le_iInf₂ fun c hc => le_iSup_of_le (-R) (le_inf hy.2.1.ge (hz.2.1.ge.trans (z.anti ?_))))
    linarith [Set.mem_Iio.1 hc]
  · obtain ⟨c, h₁, h₂⟩ := exists_between ha
    rw [L2Filtration.stepEqIcc]
    refine le_bot_iff.1 (iInf₂_le_of_le c h₂ (iSup_le fun b => ?_))
    rcases lt_or_ge R b with h | h
    · exact inf_le_of_left_le (hy.2.2 b h).le
    · exact inf_le_of_right_le (hz.2.2 _ (by linarith)).le
theorem StepLogCondition.stepEqIcc {L : Type} [CompleteRankLattice L] {y z : L2Filtration L} {δ R : ℝ} (hδ : 0 < δ) (hy : StepLogCondition y δ R) (hz : StepLogCondition z δ R)
    (i : ℤ) : (y ⊞₂ z).step (i * δ) =
      (Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊).sup fun j => y.step (j * δ) ⊓ z.step ((i - j : ℤ) * δ) := by
  rw [hy.stepEqConv hδ hz, mul_div_cancel_right₀ _ hδ.ne', Int.ceil_intCast, NumberFieldFinrankCondition_10.conv]
theorem StepLogCondition.stepEqIoc {L : Type} [CompleteRankLattice L] {y : L2Filtration L} {δ R : ℝ} (hδ : 0 < δ) (hy : StepLogCondition y δ R) (χ : L → ℝ)
    (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) {r : ℕ} (hr : R ≤ r * δ) :
    ∫ a, χ (y.step a) = δ * ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, χ (y.step (i * δ)) := by
  obtain ⟨hY, htop⟩ := hy.stepEqTop_3 hδ (Nat.floor_le_of_le ((div_le_iff₀ hδ).2 hr))
  rw [← integralEqSum_2 hδ (fun i => χ (y.step (i * δ))) _ fun i hi => ?_]
  · simp only [← hy.coneIdentity_11]
  · rcases not_and_or.1 (mt Finset.mem_Ioc.2 hi) with h | h
    · rw [top_le_iff.1 (htop.ge.trans (hY.anti (not_lt.1 h))), h₁]
    · rw [hY.bot i (not_le.1 h), h₀]

namespace ArithmeticGaussianGeometry
variable {A : ArithmeticGaussianGeometry} (ℓ : Nat.Primes) {y z : A.M.F} {δ R : ℝ}
theorem scalarColumnImageNonneg (y z : A.M.F) : 0 ≤ A.scalarColumnImage ℓ y z := integral_nonneg fun _ => ENNReal.toReal_nonneg

private def relGrpOver_9 (y z : A.M.F) (c : ℝ) : ℝ≥0∞ :=
  ⨅ s : Finset ℝ, (A.pl ℓ).T.rel (A.realize ℓ ((y ⊞₂ z).step c)) (s.sup fun a => A.realize ℓ (y.step a ⊓ z.step (c - a)))

private theorem scalarColumnImageEqToReal (y z : A.M.F) : A.scalarColumnImage ℓ y z = ∫ c, (relGrpOver_9 ℓ y z c).toReal := rfl

private theorem stepIdentitySupIdentityEq {y' z' : A.M.F} {φ ψ : ℝ → ℝ} (θ : ℝ ≃o ℝ) (hφ : Function.Surjective φ)
    (hy : ∀ a, y'.step a = y.step (φ a)) (hz : ∀ b, z'.step b = z.step (ψ b))
    (h : ∀ c a, ψ (c - a) = θ c - φ a) (c : ℝ) : relGrpOver_9 ℓ y' z' c = relGrpOver_9 ℓ y z (θ c) := by
  simp only [relGrpOver_9, L2Filtration.stepIdentity_34 θ hφ hy hz h, hy, hz, h]
  exact supIdentity_10 _ (fun a => A.realize ℓ (y.step a ⊓ z.step (θ c - a))) hφ

private theorem convIdentity_2 (hδ : 0 < δ) (hy : StepLogCondition y δ R) (hz : StepLogCondition z δ R) (c : ℝ) : relGrpOver_9 ℓ y z c =
    (convInProof ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) ⌈c / δ⌉).adjoinEqTop ℓ := by
  classical
  rw [relGrpOver_9, InrInlCondition_3.adjoinEqTop, convIdentity, ← hy.stepEqConv hδ hz]
  refine le_antisymm (iInf_le_of_le ((Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊).image fun j : ℤ => j * δ) ?_)
    (le_iInf fun s => (A.pl ℓ).T.relBound _ (Finset.sup_le fun a _ => ?_))
  · simp only [convEqIcc, Finset.sup_image, Function.comp_def, hz.stepIdentity_27 hδ, le_refl]
  · refine ((A.realize ℓ).mono (hy.stepBoundInProof_11 hδ c a)).trans ?_
    rw [hz.stepIdentity_27 hδ, comapMatrixEq]
    exact (NumberFieldFinrankCondition_10.subLeConv (monotoneSubCompAntitoneGt (hy.stepEqTop_3 hδ le_rfl).1) (monotoneSubCompAntitoneGt (hz.stepEqTop_3 hδ le_rfl).1).anti _ _).2 ℓ

private theorem scalarColumnImageEqIoc_2 (hδ : 0 < δ) (hy : StepLogCondition y δ R) (hz : StepLogCondition z δ R) :
    A.scalarColumnImage ℓ y z = δ * ∑ i ∈ Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊),
      ((convInProof ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) i).adjoinEqTop ℓ).toReal := by
  obtain ⟨hY, hy'⟩ := hy.stepEqTop_3 hδ le_rfl
  obtain ⟨hZImpl, hz'⟩ := hz.stepEqTop_3 hδ le_rfl
  simp only [scalarColumnImageEqToReal, convIdentity_2 ℓ hδ hy hz]
  refine integralEqSum_2 hδ (fun i => ((convInProof _ _ _ i).adjoinEqTop ℓ).toReal) _ fun i hi => ?_
  refine (congrArg _ ((A.pl ℓ).T.rel_eq_zero_of_le ?_)).trans ENNReal.toReal_zero
  rcases not_and_or.1 (mt Finset.mem_Ioc.2 hi) with h | h
  · refine le_trans ?_ ((NumberFieldFinrankCondition_10.subLeConv (monotoneSubCompAntitoneGt hY) (monotoneSubCompAntitoneGt hZImpl).anti i (-⌊R / δ⌋₊)).2 ℓ)
    exact le_inf ((A.realize ℓ).mono (le_top.trans hy'.ge))
      ((A.realize ℓ).mono (le_top.trans (hz'.ge.trans (hZImpl.anti (by omega)))))
  · rw [convIdentity, NumberFieldFinrankCondition_10.convEqBot hZImpl (not_le.1 h), subEqBot]
    exact bot_le

private theorem convEqRel (hδ : 0 < δ) (hy : StepLogCondition y δ R) (hz : StepLogCondition z δ R) (i : ℤ) :
    (convInProof ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) i).adjoinEqTop ℓ =
      (A.pl ℓ).T.rel (A.realize ℓ ((y ⊞₂ z).step (i * δ))) ((Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊).sup fun j =>
        A.realize ℓ (y.step (j * δ) ⊓ z.step ((i - j : ℤ) * δ))) := by
  rw [InrInlCondition_3.adjoinEqTop, convIdentity, convEqIcc, hy.stepEqIcc hδ hz, NumberFieldFinrankCondition_10.conv]

theorem scalarColumnImageIdentity_6 (y z : A.M.F) (c c' : ℝ) : A.scalarColumnImage ℓ (y.shift c) (z.shift c') = A.scalarColumnImage ℓ y z := by
  have h := stepIdentitySupIdentityEq ℓ (y := y) (z := z) (OrderIso.subRight (c + c')) (Equiv.subRight c).surjective
    (y.natAbsEqStep c) (z.natAbsEqStep c') fun a b => by simp; ring
  simp only [scalarColumnImageEqToReal, h]
  exact integral_sub_right_eq_self (fun a => (relGrpOver_9 ℓ y z a).toReal) (c + c')

theorem scalarColumnImageIdentity_5 (ξ : ℝ≥0) (y z : A.M.F) : A.scalarColumnImage ℓ (ξ • y) (ξ • z) = ξ * A.scalarColumnImage ℓ y z := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [RadialMetricAction.zero_smul', RadialMetricAction.zero_smul', scalarColumnImageEqIoc_2 ℓ one_pos StepLogCondition.aevalIff StepLogCondition.aevalIff]
    simp
  have hpos : (0 : ℝ) < ξ := NNReal.coe_pos.2 hξ.pos
  have h := stepIdentitySupIdentityEq ℓ (y := y) (z := z) (OrderIso.divRight₀ (ξ : ℝ) hpos)
    (OrderIso.divRight₀ (ξ : ℝ) hpos).surjective (L2Filtration.stepBoundInProof hξ y) (L2Filtration.stepBoundInProof hξ z) fun a b => sub_div a b _
  simp only [scalarColumnImageEqToReal, h]
  exact (Measure.integral_comp_div (fun a => (relGrpOver_9 ℓ y z a).toReal) ξ).trans (by rw [abs_of_pos hpos, smul_eq_mul])

theorem scalarColumnImageEqIoc (hδ : 0 < δ) (hy : StepLogCondition y δ R) (hz : StepLogCondition z δ R) :
    A.scalarColumnImage ℓ y z = δ * ∑ i ∈ Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊),
      ((A.pl ℓ).T.rel (A.realize ℓ ((y ⊞₂ z).step (i * δ)))
        ((Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊).sup fun j =>
          A.realize ℓ (y.step (j * δ) ⊓ z.step ((i - j : ℤ) * δ)))).toReal := by
  simp only [scalarColumnImageEqIoc_2 ℓ hδ hy hz, convEqRel ℓ hδ hy hz]
end ArithmeticGaussianGeometry

namespace ArakelovDegree
variable {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) {y z : A.M.F} {δ R : ℝ}
include d
open ArithmeticGaussianGeometry

private theorem convGtStep (xEqZero : A.IsFiniteStepGenerated y) (subringInProof_8 : A.IsFiniteStepGenerated z) (i : ℤ) :
    (convInProof ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) i).ValuationCondition :=
  convValuationCondition d (fun _ => ⟨xEqZero.2 _, subringInProof_8.2 _⟩) i

private theorem hasSumGtScalarColumnImage (hδ : 0 < δ) (xEqZero : A.IsFiniteStepGenerated y) (subringInProof_8 : A.IsFiniteStepGenerated z) (hy : StepLogCondition y δ R) (hz : StepLogCondition z δ R)
    {w : Nat.Primes → ℝ} {c : ℝ} (hw : ∀ ℓ, |w ℓ| ≤ c * Real.log ℓ) :
    HasSum (fun ℓ => w ℓ * A.scalarColumnImage ℓ y z) (δ * ∑ i ∈ Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊), ∑' ℓ, w ℓ *
      ((convInProof ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) i).adjoinEqTop ℓ).toReal) := by
  refine ((hasSum_sum fun i _ => ((d.convGtStep xEqZero subringInProof_8 i).fin.summableGtToReal hw).hasSum).mul_left δ).congr_fun
    fun ℓ => ?_
  rw [scalarColumnImageEqIoc_2 ℓ hδ hy hz, mul_left_comm, Finset.mul_sum _ _ (w ℓ)]

theorem relDistinct_13 (hδ : 0 < δ) (xEqZero : A.IsFiniteStepGenerated y) (subringInProof_8 : A.IsFiniteStepGenerated z) (hy : StepLogCondition y δ R) (hz : StepLogCondition z δ R)
    (ℓ : Nat.Primes) (i : ℤ) : (A.pl ℓ).T.rel (A.realize ℓ ((y ⊞₂ z).step (i * δ)))
      ((Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊).sup fun j =>
        A.realize ℓ (y.step (j * δ) ⊓ z.step ((i - j : ℤ) * δ))) ≠ ∞ :=
  convEqRel ℓ hδ hy hz i ▸ (d.convGtStep xEqZero subringInProof_8 i).fin.comapAtTop ℓ
theorem summableGtLog_2 (hδ : 0 < δ) (xEqZero : A.IsFiniteStepGenerated y) (subringInProof_8 : A.IsFiniteStepGenerated z) (hy : StepLogCondition y δ R) (hz : StepLogCondition z δ R) :
    Summable fun ℓ : Nat.Primes => Real.log ℓ * A.scalarColumnImage ℓ y z :=
  (d.hasSumGtScalarColumnImage hδ xEqZero subringInProof_8 hy hz (c := 1) fun ℓ => by
    rw [one_mul, abs_of_nonneg (Real.log_natCast_nonneg _)]).summable

theorem toRingHomEqFinrank (hδ : 0 < δ) (hR : δ ≤ R) (xEqZero : A.IsFiniteStepGenerated y) (subringInProof_8 : A.IsFiniteStepGenerated z) (hy : StepLogCondition y δ R) (hz : StepLogCondition z δ R)
    (χ : A.M.Sub Unit → ℝ) (h₀ : χ ⊥ = 0) (w : Nat.Primes → ℝ) (c : ℝ) (hw : ∀ ℓ, |w ℓ| ≤ c * Real.log ℓ)
    (e : ℝ) (he : 0 ≤ e) (hχ : ∀ S S', A.IsStepGenerated S → A.IsStepGenerated S' →
      χ S + χ S' + ∑' ℓ, w ℓ * A.localJoinDefect ℓ S S' - e ≤ χ (S ⊔ S') + χ (S ⊓ S')) :
    δ * ∑ i ∈ Finset.Ioc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊, (χ (y.step (i * δ)) + χ (z.step (i * δ))) +
        ∑' ℓ, w ℓ * A.scalarColumnImage ℓ y z - 24 * R * Real.log (2 * R / δ) * e ≤
      δ * ∑ i ∈ Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊), χ ((y ⊞₂ z).step (i * δ)) := by
  obtain ⟨hY, hy'⟩ := hy.stepEqTop_3 hδ le_rfl
  obtain ⟨hZImpl, hz'⟩ := hz.stepEqTop_3 hδ le_rfl
  obtain ⟨q, hq, hcountImpl⟩ := mulLeLog ((one_le_div hδ).2 hR)
  have hDistEqHcover := iocBound_2 d hY hZImpl hq (hy'.trans hz'.symm) (fun _ => ⟨xEqZero.2 _, subringInProof_8.2 _⟩) χ h₀ hw hχ
  have hmgImpl : δ * (2 ^ q * (q + 1) * e) ≤ 24 * R * Real.log (2 * R / δ) * e := by
    calc δ * (2 ^ q * (q + 1) * e) ≤ δ * (24 * (R / δ) * Real.log (2 * (R / δ)) * e) := by gcongr
      _ = _ := by rw [mul_div_assoc 2]; field_simp
  have := mul_le_mul_of_nonneg_left hDistEqHcover hδ.le
  simp only [(d.hasSumGtScalarColumnImage hδ xEqZero subringInProof_8 hy hz hw).tsum_eq, hy.stepEqIcc hδ hz]
  simp only [NumberFieldFinrankCondition_10.conv, mul_sub, mul_add] at this
  linarith

end ArakelovDegree
end ArithmeticProofFramework
