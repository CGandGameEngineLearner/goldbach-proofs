module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.MeasuredSystems.Ultralimit
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.CAT0Geometry.IsClosedConvexNonempty

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

structure UltrafilterMetricSpaceBddData {I : Type*} (𝒰 : Ultrafilter I) (X : I → Type*) [∀ i, MetricSpace (X i)]
    (o : ∀ i, X i) (s : I → ℝ) where
  val : ∀ i, X i
  bdd : ∃ C, ∀ᶠ i in (𝒰 : Filter I), |s i| * dist (val i) (o i) ≤ C
namespace UltrafilterMetricSpaceBddData
variable {I : Type*} {𝒰 : Ultrafilter I} {X : I → Type*} [∀ i, MetricSpace (X i)] {o : ∀ i, X i} {s : I → ℝ}
def distTendsto (x y : UltrafilterMetricSpaceBddData 𝒰 X o s) : ℝ := ultralimit 𝒰 fun i => |s i| * dist (x.val i) (y.val i)
private theorem tendstoGtDist_11 (x y : UltrafilterMetricSpaceBddData 𝒰 X o s) :
    Tendsto (fun i => |s i| * dist (x.val i) (y.val i)) 𝒰 (𝓝 (distTendsto x y)) := by
  obtain ⟨C, hC⟩ := x.bdd
  obtain ⟨D, hD⟩ := y.bdd
  refine tendstoTendstoGt 𝒰 (C := C + D) ((hC.and hD).mono fun i hi => ?_)
  rw [abs_of_nonneg (by positivity)]
  calc |s i| * dist (x.val i) (y.val i) ≤ |s i| * (dist (x.val i) (o i) + dist (y.val i) (o i)) := by
        gcongr; exact dist_triangle_right _ _ _
    _ ≤ C + D := by rw [mul_add]; exact add_le_add hi.1 hi.2
theorem distTendstoEqZero (x : UltrafilterMetricSpaceBddData 𝒰 X o s) : distTendsto x x = 0 := by simp [distTendsto]
theorem distTendstoIdentity (x y : UltrafilterMetricSpaceBddData 𝒰 X o s) : distTendsto x y = distTendsto y x := by simp only [distTendsto, dist_comm]
theorem distTendstoBound (x y z : UltrafilterMetricSpaceBddData 𝒰 X o s) : distTendsto x z ≤ distTendsto x y + distTendsto y z := by
  refine le_of_tendsto_of_tendsto' (tendstoGtDist_11 x z) ((tendstoGtDist_11 x y).add (tendstoGtDist_11 y z)) fun i => ?_
  rw [← mul_add]
  gcongr
  exact dist_triangle _ _ _
end UltrafilterMetricSpaceBddData
instance {I : Type*} (𝒰 : Ultrafilter I) (X : I → Type*) [∀ i, MetricSpace (X i)]
    (o : ∀ i, X i) (s : I → ℝ) : PseudoMetricSpace (UltrafilterMetricSpaceBddData 𝒰 X o s) where
  dist x y := ultralimit 𝒰 fun i => |s i| * dist (x.val i) (y.val i)
  dist_self := UltrafilterMetricSpaceBddData.distTendstoEqZero
  dist_comm := UltrafilterMetricSpaceBddData.distTendstoIdentity
  dist_triangle := UltrafilterMetricSpaceBddData.distTendstoBound
abbrev separationQuotientUltrafilter {I : Type*} (𝒰 : Ultrafilter I) (X : I → Type*) [∀ i, MetricSpace (X i)]
    (o : ∀ i, X i) (s : I → ℝ) := SeparationQuotient (UltrafilterMetricSpaceBddData 𝒰 X o s)
namespace separationQuotientUltrafilter
variable {I : Type*} {𝒰 : Ultrafilter I} {X Y : I → Type*} [∀ i, MetricSpace (X i)] [∀ i, MetricSpace (Y i)]
  {o : ∀ i, X i} {o' : ∀ i, Y i} {s : I → ℝ}
abbrev mk (x : UltrafilterMetricSpaceBddData 𝒰 X o s) : separationQuotientUltrafilter 𝒰 X o s := SeparationQuotient.mk x
theorem distIdentity_35 (x y : UltrafilterMetricSpaceBddData 𝒰 X o s) :
    dist (mk x) (mk y) = ultralimit 𝒰 fun i => |s i| * dist (x.val i) (y.val i) := SeparationQuotient.dist_mk x y
end separationQuotientUltrafilter

end ArithmeticProofFramework
