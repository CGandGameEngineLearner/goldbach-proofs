module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PlanarTensorFamilies.ResidualByPow
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PlanarTensorFamilies.Telescope
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PlanarTensorFamilies.LogHeightLeLog
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PlanarTensorFamilies.PolynomialIdentity

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.IsPretransitiveSegmentTheory
variable {V X : Type} [Fintype V] [DecidableEq V] [Fintype X]

private theorem continuousGtPolynomial (F : Flat) {Y : Type} [Fintype Y] (S : (Option V → Y) → ℚ) (y : V → EuclideanPlane) :
    Continuous fun q => F.val (labelledTensor S (elimInProof_20 q y)) :=
  continuousOn_univ.1 ((convexOnGtPolynomial F S y).continuousOn isOpen_univ)

private theorem affineMapMemSegment (o b : EuclideanPlane) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : 0 < t) :
    AffineMap.lineMap o b s ∈ segment ℝ o (AffineMap.lineMap o b t) := by
  rw [segment_eq_image_lineMap]
  refine ⟨s / t, ⟨by positivity, (div_le_one ht).2 hst⟩, ?_⟩
  rw [AffineMap.lineMap_lineMap_right]
  congr 1
  field_simp

theorem polynomialBound_11 (F : Flat) {G I : Type} [Group G] [Fintype I] [DecidableEq I] [Nonempty I] [MulAction G I]
    [MulAction.IsPretransitive G I] {T : (V → X) → ℚ} (h0 : T ≠ 0) {u : V} {c : X → I} (hG : MatrixAlgCondition G T u c)
    (y : V → EuclideanPlane) (b : EuclideanPlane) :
    F.val (labelledTensor T y) + (F.g (elimInProof_20 b y) - F.g y) * Real.log (Fintype.card I) ≤
      F.val (labelledTensor (sMul T u c) (elimInProof_20 b y)) := by
  let pt : ℝ → EuclideanPlane := AffineMap.lineMap (y u) b
  have hptImpl : Continuous pt := AffineMap.lineMap_continuous
  have total := subBound_6 (𝔲 := fun t => F.val (labelledTensor (sMul T u c) (elimInProof_20 (pt t) y)))
    (h := fun t => F.g (elimInProof_20 (pt t) y) * Real.log (Fintype.card I)) ((continuousGtPolynomial F _ y).comp hptImpl)
    ((((continuousGtPolynomial F _ y).comp hptImpl).div_const _).mul_const _) fun η r hη hr h1 => by
      rw [← sub_mul]
      refine polynomialIdentity_2 F hG h0 (affineMapMemSegment _ _ (by linarith) (by linarith) (by linarith))
        (affineMapMemSegment _ _ (by linarith) (by linarith) (by linarith)) ?_
      simp only [pt, AffineMap.lineMap_apply_module]
      module
  have start : F.g (elimInProof_20 (y u) y) = F.g y := F.leAntisymmLogEq <| by
    ext q
    simpa [Option.exists] using fun h => ⟨u, h⟩
  have setoidInProof := polynomialBound_9 T u c F.toTensorValuation y
  simp only [pt, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one, start] at total
  rw [sub_mul]
  linarith

end ArithmeticProofFramework.FlatRealization.IsPretransitiveSegmentTheory
