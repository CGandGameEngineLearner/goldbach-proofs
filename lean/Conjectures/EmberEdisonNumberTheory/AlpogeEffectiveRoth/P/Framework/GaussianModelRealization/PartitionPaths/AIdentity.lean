module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.MetricUltralimits.UltraproductsAndIdempotents.FoundationsLemmas
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PartitionPaths.RenamingGroup
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PartitionPaths.MvPolynomialIffMatrix

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0 SdiffDisjointDisjointSdiffTheory
set_option warn.classDefReducibility false
universe u

variable {X : Type} [MetricSpace X] [IsCompleteCAT0 X] [MulAction (renamingGroup MixedAlphabetIndex) X] [IsIsometricSMul (renamingGroup MixedAlphabetIndex) X]

abbrev aIdentity_16 (X : Type) [MulAction (renamingGroup MixedAlphabetIndex) X] (Z : SamplePartition MixedAlphabetIndex) : Set X := MulAction.fixedPoints (adjoinLeSubmodule Z) X

omit [MetricSpace X] [IsCompleteCAT0 X] [IsIsometricSMul (renamingGroup MixedAlphabetIndex) X] in
private theorem mulActionIff {H : Subgroup (renamingGroup MixedAlphabetIndex)} {p : X} :
    p ∈ MulAction.fixedPoints H X ↔ ∀ g ∈ H, g • p = p := ⟨fun h g hg => h ⟨g, hg⟩, fun h g => h g.1 g.2⟩

omit [MetricSpace X] [IsCompleteCAT0 X] [IsIsometricSMul (renamingGroup MixedAlphabetIndex) X] in
private theorem mulActionInclusion {H H' : Subgroup (renamingGroup MixedAlphabetIndex)} (h : H ≤ H') :
    MulAction.fixedPoints H' X ⊆ MulAction.fixedPoints H X :=
  fun _ hp => mulActionIff.2 fun g hg => mulActionIff.1 hp g (h hg)

private theorem mulActionFixedPoints_2 (h : (MulAction.fixedPoints (renamingGroup MixedAlphabetIndex) X).Nonempty) (H : Subgroup (renamingGroup MixedAlphabetIndex)) :
    IsClosedConvexNonempty (MulAction.fixedPoints H X) :=
  have : IsIsometricSMul H X := ⟨fun g => isometry_smul X g.1⟩
  mulActionFixedPoints (h.imp fun _ hp g => hp g.1)

private theorem projIdentity_14 {K K' : Set X} (hK : IsClosedConvexNonempty K) (g : renamingGroup MixedAlphabetIndex) (e : ∀ y, g • y ∈ K' ↔ y ∈ K)
    (p : X) : proj K' (g • p) = g • proj K p := by
  have image : (g • ·) '' K = K' := by
    ext y
    exact ⟨fun ⟨z, hz, hy⟩ => hy ▸ (e z).2 hz, fun hy => ⟨g⁻¹ • y, (e _).1 (by simpa using hy), by simp⟩⟩
  rw [← image]
  exact (projIdentity_5 (isometry_smul X g) hK p).symm

private theorem projIdentity_11 (h : (MulAction.fixedPoints (renamingGroup MixedAlphabetIndex) X).Nonempty) {H : Subgroup (renamingGroup MixedAlphabetIndex)}
    {s : renamingGroup MixedAlphabetIndex} (comm : ∀ g ∈ H, s * g = g * s) {p : X} (hp : s • p = p) :
    s • proj (MulAction.fixedPoints H X) p = proj (MulAction.fixedPoints H X) p := by
  rw [← projIdentity_14 (K' := MulAction.fixedPoints H X) (mulActionFixedPoints_2 h H) s, hp]
  intro y
  refine mulActionIff.trans (.trans (forall₂_congr fun g hg => ?_) mulActionIff.symm)
  rw [← mul_smul, ← comm g hg, mul_smul, smul_left_cancel_iff]

omit [IsCompleteCAT0 X] in
private theorem distBound_54 {g s : renamingGroup MixedAlphabetIndex} {q q'' : X} (hq : (s * g * s⁻¹) • q = q) (hs : s • q'' = q'') :
    dist (g • q) q ≤ 4 * dist q'' q := by
  have isOpenMemTarget : dist (s • q) q ≤ 2 * dist q'' q := by
    have triImpl := dist_triangle (s • q) (s • q'') q
    rw [_root_.dist_smul, dist_comm q q'', hs] at triImpl
    linarith
  have first : dist (s • g • q) q = dist (s • q) q :=
    calc dist (s • g • q) q = dist ((s * g * s⁻¹) • s • q) ((s * g * s⁻¹) • q) := by
          rw [hq]; simp [mul_smul]
      _ = dist (s • q) q := _root_.dist_smul _ _ _
  have triImpl := dist_triangle (s • g • q) q (s • q)
  rw [_root_.dist_smul, first, dist_comm q] at triImpl
  linarith

private theorem projMemAIdentity_2 (h : (MulAction.fixedPoints (renamingGroup MixedAlphabetIndex) X).Nonempty) {I I' : Finset MixedAlphabetIndex} {p : X}
    (hp : p ∈ aIdentity_16 X (coordinatePartition I')) :
    proj (⋂ S, MulAction.fixedPoints (mvPolynomialIffMatrix I I' S) X) p ∈ aIdentity_16 X (coordinatePartition (I ∩ I')) := by
  have ne : (⋂ S, MulAction.fixedPoints (mvPolynomialIffMatrix I I' S) X).Nonempty :=
    h.imp fun _ hy => Set.mem_iInter.2 fun _ g => hy g.1
  have cc := fun S => mulActionFixedPoints_2 h (mvPolynomialIffMatrix I I' S)
  have lim := tendstoGtProj cc (fun _ _ le => mulActionInclusion (monotoneInProof_23 le)) ne p
  have mem := Set.mem_iInter.1 (projMembership (IsClosedConvexNonempty.memIInter cc ne) p)
  refine mulActionIff.2 fun g hg => dist_le_zero.1 ?_
  have zero := (tendsto_iff_dist_tendsto_zero.1 lim).const_mul 4
  rw [mul_zero] at zero
  refine ge_of_tendsto' zero fun S => ?_
  obtain ⟨s, comapBound, comm, S', conj⟩ := sMemValuationBound S hg
  exact distBound_54 (mulActionIff.1 (mem S') _ conj) (projIdentity_11 h comm (mulActionIff.1 hp s comapBound))

theorem projIdentity_13 (h : (MulAction.fixedPoints (renamingGroup MixedAlphabetIndex) X).Nonempty)
    (I I' : Finset MixedAlphabetIndex) (p : X) (hp : p ∈ MulAction.fixedPoints (adjoinLeSubmodule (coordinatePartition I')) X) :
    proj (MulAction.fixedPoints (adjoinLeSubmodule (coordinatePartition I)) X) p =
      proj (MulAction.fixedPoints (adjoinLeSubmodule (coordinatePartition (I ∩ I'))) X) p := by
  have small : aIdentity_16 X (coordinatePartition (I ∩ I')) ⊆ aIdentity_16 X (coordinatePartition I) :=
    mulActionInclusion (renamingLe (valuationBoundBound Finset.inter_subset_left))
  have largeImpl : aIdentity_16 X (coordinatePartition I) ⊆ ⋂ S, MulAction.fixedPoints (mvPolynomialIffMatrix I I' S) X :=
    Set.subset_iInter fun S => mulActionInclusion (valuationBoundBound_6 S)
  have cc := IsClosedConvexNonempty.memIInter (fun S => mulActionFixedPoints_2 h (mvPolynomialIffMatrix I I' S)) ((mulActionFixedPoints_2 h _).ne.mono largeImpl)
  have mem := projMemAIdentity_2 (I := I) h hp
  rw [projIdentity_4 (mulActionFixedPoints_2 h _) cc largeImpl (small mem),
    projIdentity_4 (mulActionFixedPoints_2 h _) cc (small.trans largeImpl) mem]
theorem aIdentity_37 (h : (MulAction.fixedPoints (renamingGroup MixedAlphabetIndex) X).Nonempty) (Z : SamplePartition MixedAlphabetIndex) : IsClosedConvexNonempty (aIdentity_16 X Z) :=
  mulActionFixedPoints_2 h _
omit [MetricSpace X] [IsCompleteCAT0 X] [IsIsometricSMul (renamingGroup MixedAlphabetIndex) X] in
theorem aIdentityInclusion {Z Z' : SamplePartition MixedAlphabetIndex} (h : Z ≤ Z') : aIdentity_16 X Z' ⊆ aIdentity_16 X Z := mulActionInclusion (renamingLe h)
omit [MetricSpace X] [IsCompleteCAT0 X] [IsIsometricSMul (renamingGroup MixedAlphabetIndex) X] in
theorem aIdentityEqMulAction : aIdentity_16 X (coordinatePartition ∅) = MulAction.fixedPoints (renamingGroup MixedAlphabetIndex) X :=
  Set.ext fun _ => ⟨fun H g => H ⟨g, fun _ => funext fun n => absurd n.2 (Finset.notMem_empty _)⟩, fun H g => H g.1⟩
theorem aIdentityIdentity_4 (h : (MulAction.fixedPoints (renamingGroup MixedAlphabetIndex) X).Nonempty) (I I' : Finset MixedAlphabetIndex) :
    aIdentity_16 X (coordinatePartition I) ∩ aIdentity_16 X (coordinatePartition I') = aIdentity_16 X (coordinatePartition (I ∩ I')) := by
  refine Set.Subset.antisymm (fun p hp => ?_) (Set.subset_inter
    (aIdentityInclusion (valuationBoundBound Finset.inter_subset_left)) (aIdentityInclusion (valuationBoundBound Finset.inter_subset_right)))
  rw [← projEqX (aIdentity_37 h _) hp.1, projIdentity_13 h I I' p hp.2]
  exact projMembership (aIdentity_37 h _) p
theorem distBound_114 (h : (MulAction.fixedPoints (renamingGroup MixedAlphabetIndex) X).Nonempty) (I I' : Finset MixedAlphabetIndex) (p : X) :
    dist p (proj (aIdentity_16 X (coordinatePartition (I ∩ I'))) p) ^ 2 ≤
      dist p (proj (aIdentity_16 X (coordinatePartition I)) p) ^ 2 + dist p (proj (aIdentity_16 X (coordinatePartition I')) p) ^ 2 :=
  distBound_178 (K := fun I => aIdentity_16 X (coordinatePartition I))
    ⟨fun _ => aIdentity_37 h _, aIdentityIdentity_4 h,
      fun S T y hy => (projIdentity_13 h S T y hy).symm ▸ projMembership (aIdentity_37 h _) y⟩ p I I'
theorem distLeR_5 (h : (MulAction.fixedPoints (renamingGroup MixedAlphabetIndex) X).Nonempty) (Z : SamplePartition MixedAlphabetIndex) (p : X) (r : ℝ)
    (hr : ∀ g ∈ adjoinLeSubmodule Z, dist (g • p) p ≤ r) : dist p (proj (aIdentity_16 X Z) p) ≤ r := by
  have : IsIsometricSMul (adjoinLeSubmodule Z) X := ⟨fun g => isometry_smul X g.1⟩
  obtain ⟨y, hy, hd⟩ := distLeR (G := adjoinLeSubmodule Z) p r fun g => hr g.1 g.2
  exact (distBound_14 (aIdentity_37 h Z) p hy).trans (dist_comm y p ▸ hd)

end ArithmeticProofFramework
