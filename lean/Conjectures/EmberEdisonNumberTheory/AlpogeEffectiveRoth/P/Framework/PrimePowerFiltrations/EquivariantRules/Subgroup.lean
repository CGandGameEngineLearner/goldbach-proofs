module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.EquivariantRules.Right

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.DependsOnIndATheory
open RadialMetricAction IsCompleteCAT0

section Cone
variable {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {𝒦 : Set X}

theorem projBound (h : SmulBoxSpanDisjointUnionRightData 𝒦) (hc : IsClosed 𝒦) {z z' : X} (e : ∀ u ∈ 𝒦, conePairing z u ≤ conePairing z' u) :
    radius (proj 𝒦 z) ≤ radius (proj 𝒦 z') := by
  obtain ⟨mem, sq, -⟩ := projIdentity h hc z
  have h₁ := (projIdentity h hc z').2.2.1 _ mem
  have h₂ := (le_abs_self _).trans (matrixLeMul (proj 𝒦 z') (proj 𝒦 z))
  have h₃ := e _ mem
  refine le_of_not_gt fun lt => ?_
  nlinarith [valueNonneg (proj 𝒦 z')]

theorem projEqU (h : SmulBoxSpanDisjointUnionRightData 𝒦) (hc : IsClosed 𝒦) {z u : X} (hu : u ∈ 𝒦) (e : ∀ v ∈ 𝒦, conePairing z v ≤ conePairing u v)
    (e' : radius u ^ 2 ≤ conePairing z u) : proj 𝒦 z = u := by
  have short := projBound h hc e
  rw [projEqX (h.projIdentitySmul hc) hu] at short
  have isOpenMemTarget := (projIdentity h hc z).2.2.2.2 u hu
  have sq := pow_le_pow_left₀ (valueNonneg _) short 2
  exact (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _)))).symm

theorem powEqProj (h : SmulBoxSpanDisjointUnionRightData 𝒦) (hc : IsClosed 𝒦) (z : X) :
    radius z ^ 2 = radius (proj 𝒦 z) ^ 2 + dist z (proj 𝒦 z) ^ 2 := by
  rw [integrableOnEqIoi, (projIdentity h hc z).2.1]
  ring
end Cone

section Hull
variable {X : Type} [MulAction mixedRenamingGroup X] [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] [IsIsometricSMul mixedRenamingGroup X]
  [SMulCommClass mixedRenamingGroup ℝ≥0 X] {Δ : Type}

def subgroupInProof_23 (Z : MixedSampleSpace → Δ) (J : Finset MixedAlphabetIndex) : Subgroup mixedRenamingGroup :=
  adjoinLeSubmodule (Setoid.ker Z) ⊓ (subgroupEquiv_7 J).subgroupOf (renamingGroup MixedAlphabetIndex)

theorem subgroupIffLoc {Z : MixedSampleSpace → Δ} {J : Finset MixedAlphabetIndex} {g : mixedRenamingGroup} : g ∈ subgroupInProof_23 Z J ↔ moveVar g Z = Z ∧ Renaming g.1 J :=
  and_congr setoidIff_2.symm Iff.rfl

theorem subgroupInProof_26 (Z : MixedSampleSpace → Δ) (J : Finset MixedAlphabetIndex) : Finite (subgroupInProof_23 Z J) :=
  haveI := subgroupEquiv_11 J
  Finite.of_injective (fun g : subgroupInProof_23 Z J => (⟨g.1.1, g.2.2⟩ : subgroupEquiv_7 J)) fun _ _ e =>
    Subtype.ext (Subtype.ext (congrArg (fun s : subgroupEquiv_7 J => s.1) e))

theorem aMembership_9 {I I₀ : Finset MixedAlphabetIndex} (hd : Disjoint I I₀) {Z : MixedSampleSpace → Δ} (hZImpl : DependsOn Z (I : Set MixedAlphabetIndex))
    {y : X} (hy : RenamingDisjointCondition I y) {A : Set X} (hA : IsClosedConvexNonempty A)
    (h : ∀ (g : mixedRenamingGroup) (J : Finset MixedAlphabetIndex), moveVar g Z = Z → Renaming g.1 J → Disjoint J I₀ → g • y ∈ A) :
    projFixedByStabilizer Z y ∈ A := by
  let F : Finset MixedAlphabetIndex → Set X := fun J => {v | ∀ g ∈ subgroupInProof_23 Z (J \ I₀), g • v = v}
  have cc : ∀ J, IsClosedConvexNonempty (F J) := fun J => (isClosedIdentity_2 _).1.projIdentitySmul (isClosedIdentity_2 _).2
  have anti : Antitone F := fun J J' hJImpl v hvImpl g hg =>
    hvImpl g (subgroupIffLoc.2 ((subgroupIffLoc.1 hg).imp_right fun r => r.mono (Finset.sdiff_subset_sdiff hJImpl le_rfl)))
  have inter : ⋂ J, F J = {v : X | ∀ (g : mixedRenamingGroup) (J : Finset MixedAlphabetIndex), moveVar g Z = Z → Renaming g.1 J →
      Disjoint J I₀ → g • v = v} := by
    refine Set.ext fun v => ⟨fun hvImpl g J hg r hJImpl => Set.mem_iInter.1 hvImpl J g (subgroupIffLoc.2 ⟨hg, ?_⟩),
      fun hvImpl => Set.mem_iInter.2 fun J g hg =>
        hvImpl g _ (subgroupIffLoc.1 hg).1 (subgroupIffLoc.1 hg).2 Finset.sdiff_disjoint⟩
    rwa [Finset.sdiff_eq_self_of_disjoint hJImpl]
  have lim := tendstoGtProj cc anti ⟨0, Set.mem_iInter.2 fun J g _ => valueEqZero_4 g⟩ y
  rw [inter, projLoc hd hZImpl hy] at lim
  refine hA.closed.mem_of_tendsto lim (.of_forall fun J => ?_)
  have := subgroupInProof_26 Z (J \ I₀)
  let _ := Fintype.ofFinite (subgroupInProof_23 Z (J \ I₀))
  have : IsIsometricSMul (subgroupInProof_23 Z (J \ I₀)) X := ⟨fun g => isometry_smul X g.1⟩
  have fixed : F J = MulAction.fixedPoints (subgroupInProof_23 Z (J \ I₀)) X :=
    Set.ext fun v => ⟨fun hvImpl g => hvImpl g.1 g.2, fun hvImpl g hg => hvImpl ⟨g, hg⟩⟩
  rw [fixed, ← univEqProj]
  refine kMembership_3 _ _ _ (fun _ _ => by positivity) (by simp) hA fun g _ => ?_
  exact h g.1 _ (subgroupIffLoc.1 g.2).1 (subgroupIffLoc.1 g.2).2 Finset.sdiff_disjoint
end Hull

variable {K : Type} [Field K] {W : GaussianGeometry K} [W.IsDense] {Γ Δ : Type} {I I' : Finset MixedAlphabetIndex}

theorem distIdentity_112 {x y y' : W.M.F} (hN : IsPolarToInvariants x) (hx : RenamingDisjointCondition I x) (hy : StepIntegrableCondition W I y)
    (hy' : StepIntegrableCondition W I y') : dist (x ⊞₂ y) (x ⊞₂ y') = dist y y' := by
  have one : ∀ v : W.M.F, (FamElimInrDepNilData.cardLeMul I).g⁻¹ • v = v := fun v => by rw [FamElimInrDepNilData.cardLeMul, inv_one, one_smul]
  exact (distIdentity_21 (B := FamElimInrDepNilData.cardLeMul I) hN ((one x).symm ▸ hx :) ((one y).symm ▸ hy :) ((one y').symm ▸ hy' :)).1

theorem matrixBound_166 {x y : W.M.F} (hN : IsPolarToInvariants x) (hx : RenamingDisjointCondition I x) (hy : StepIntegrableCondition W I y) (u : W.M.F) :
    IsClosedConvexNonempty {w | StepIntegrableCondition W I w ∧ conePairing (x ⊞₂ y) u ≤ conePairing (x ⊞₂ w) u} := by
  obtain ⟨cone, closed⟩ := isClosedInProof_5 (W := W) I
  have cont : Continuous fun w : W.M.F => conePairing (x ⊞₂ w) u :=
    continuousGtMatrix.comp ((continuousGt.comp (continuous_const.prodMk continuous_id)).prodMk continuous_const)
  refine ⟨closed.inter (isClosed_le continuous_const cont), ?_, y, hy, le_rfl⟩
  intro w hw w' hw' t ht
  have mem := (cone.projIdentitySmul closed).convex w hw.1 w' hw'.1 t ht
  have aMemIntermediateField : x ⊞₂ geodesicPoint w w' t = geodesicPoint (x ⊞₂ w) (x ⊞₂ w') t := by
    refine pIdentity ht ?_ ?_
    · rw [distIdentity_112 hN hx hw.1 mem, distIdentity_112 hN hx hw.1 hw'.1, distIdentity_13 w w' ht]
    · rw [distIdentity_112 hN hx mem hw'.1, distIdentity_112 hN hx hw.1 hw'.1, distIdentity_16 w w' ht]
  have matrixInProof_170 := matrixInProof_147 u (x ⊞₂ w) (x ⊞₂ w') t ht
  refine ⟨mem, ?_⟩
  rw [aMemIntermediateField, matrixIdentity _ u, matrixIdentity _ u]
  have h₁ := hw.2
  have h₂ := hw'.2
  rw [matrixIdentity _ u, matrixIdentity _ u] at h₁ h₂
  nlinarith [ht.1, ht.2]

theorem matrixBound_100 (hd : Disjoint I I') {Z' : MixedSampleSpace → Δ} (hZ' : DependsOn Z' (I' : Set MixedAlphabetIndex)) {x y u : W.M.F}
    (hN : IsPolarToInvariants x) (hx : RenamingDisjointCondition I x) (hy : RenamingDisjointCondition I' y)
    (hu : ∀ (g : mixedRenamingGroup) (J : Finset MixedAlphabetIndex), moveVar g Z' = Z' → Renaming g.1 J → Disjoint J I → g • u = u) :
    conePairing (x ⊞₂ y) u ≤ conePairing (x ⊞₂ projFixedByStabilizer Z' y) u := by
  refine (aMembership_9 hd.symm hZ' hy (matrixBound_166 hN hx (hy.existsMvPolynomialAeval hd) u) fun g J hg r hJImpl => ?_).2
  refine ⟨(hy.existsMvPolynomialAeval hd).g r hJImpl.symm, le_of_eq ?_⟩
  rw [← matrixIdentity_11 g, isometrySmulLipschitzWithEq, hx g J r hJImpl.symm, hu g J hg r hJImpl]

theorem projMatrixEqPolynomialIff_2 (hd : Disjoint I I') {x y : W.M.F} (hN : IsPolarToInvariants x) (hx : RenamingDisjointCondition I x) (hy : RenamingDisjointCondition I' y) :
    projMatrix I (x ⊞₂ y) = x ⊞₂ polynomialIff y := by
  obtain ⟨cone, closed⟩ := isClosedInProof (X := W.M.F) I
  obtain ⟨inv, sq, -⟩ := projIdentity isClosedInProof_2.1 isClosedInProof_2.2 y
  have supportIdentity : conePairing x (polynomialIff y) = 0 := hN.matrixEqZero_10 ⟨I, hx⟩ inv
  refine projEqU cone closed (cone.box _ hx _ fun g _ _ _ => inv g) (fun v hvImpl => ?_) ?_
  · rw [← polynomialIffIdentity_2 ()]
    exact matrixBound_100 hd (fun _ _ _ => rfl) hN hx hy fun g J _ r hJImpl => hvImpl g J r hJImpl.symm
  · have h₁ := matrixBound (x ⊞₂ y) x (polynomialIff y)
    have h₂ := matrixBound x x y
    have h₃ := matrixBound (polynomialIff y) x y
    rw [matrixEqPow, matrixEqZero_6 hd hN hx hy, matrixIdentity] at h₂
    rw [matrixIdentity _ x, supportIdentity, matrixIdentity _ y, matrixIdentity (polynomialIff y)] at h₃
    rw [powEqMatrix, supportIdentity]
    change conePairing y (polynomialIff y) = radius (polynomialIff y) ^ 2 at sq
    linarith

end ArithmeticProofFramework.ResidueGeometry.DependsOnIndATheory
