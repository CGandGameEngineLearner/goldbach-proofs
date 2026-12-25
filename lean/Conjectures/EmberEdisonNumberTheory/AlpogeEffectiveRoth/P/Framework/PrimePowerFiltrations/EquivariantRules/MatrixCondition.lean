module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.EquivariantRules.MoveMulUnionComm
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.AsymptoticGeometry.AsymptoticDist
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.EquivariantRules.NatAbs

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0
variable {K : Type} [Field K] {W : GaussianGeometry K} {Γ Δ Θ : Type}

theorem IsPolarToInvariants.eNNRealLeBall {x : W.M.F} (h : IsPolarToInvariants x) : x.firstMoment = 0 := valueEqZero_92 h
theorem matrixCondition_6 {x : PartitionPath MixedAlphabetIndex} (h : x.IsFinitelySupportedFiltration) : IsPolarToInvariants (W.F x) := matrixCondition_32 h
theorem matrixCondition {Z : MixedSampleSpace → Γ} (h : Loc Z) : IsPolarToInvariants (entropyFiltration W Z) := matrixCondition_6 (setoidKer h)
theorem FamElimInrDepNilData.topInProof_2 (B : FamElimInrDepNilData) : IsPolarToInvariants (B.top W) ∧ IsPolarToInvariants (B.existsCharZeroIsAlgClosed W) := by
  refine ⟨matrixCondition_6 ?_, (matrixCondition_6 ⟨B.I, PartitionPath.submoduleCondition_2 le_top⟩).g B.g⟩
  rw [FamElimInrDepNilData.existsArithmeticAbelianHeights, ← PartitionPath.moveIdentity_6]
  exact PartitionPath.IsFinitelySupportedFiltration.move ⟨B.I, PartitionPath.zeroLeOneMove le_rfl⟩ B.g.2
set_option linter.unusedVariables false in
theorem isClosedMatrixCondition {x x' : W.M.F} (h : IsPolarToInvariants x) (h' : IsPolarToInvariants x') (h'' : IsPolarToInvariants (x ⊞₂ x'))
    (h0 : ∀ p : W.M.F, IsRenamingInvariant p → conePairing x p = 0 ∧ conePairing x' p = 0) (a b : ℝ≥0) : IsPolarToInvariants (a • x ⊞₂ b • x') := fun p hp => by
  have := h'' p hp
  rw [matrixIdentity] at this ⊢
  exact (matrixEqZero_58 ((matrixIdentity _ _).trans (h0 p hp).1) ((matrixIdentity _ _).trans (h0 p hp).2) this a b).le

private theorem evalIffSmul_2 {a a' x : W.M.F} (h : L2Filtration.IsOpposite a a') (hx : L2Filtration.PairingsCancelOnSteps a a' x) : IdealIndRenameBindData a a' x :=
  (h.sEqStep x).1 hx
private theorem matrixIdentity_1050 {a a' x p : W.M.F} (h : L2Filtration.IsOpposite a a') (hx : IdealIndRenameBindData a a' x) (hp : IdealIndRenameBindData a a' p) (c : ℝ≥0) :
    conePairing (x ⊞₂ c • a) p = conePairing x p + c * conePairing a p := by
  rw [matrixIdentity, IdealIndRenameBindData.matrixBound (valueEqZero_12 h c) (hx.stepCondition c) (hp.stepCondition c), matrixIdentity_2, matrixIdentity p, matrixIdentity p]
theorem IsAsymptotic.topInProof_2 {Ξ hyInProof_2 x y : W.M.F} (powerSeriesCoeff_13 : L2Filtration.IsOpposite Ξ hyInProof_2) (hy : L2Filtration.PairingsCancelOnSteps Ξ hyInProof_2 y) (h : IsAsymptotic Ξ x y) (hN : IsPolarToInvariants y)
    (hk : ∀ p : W.M.F, IsRenamingInvariant p → L2Filtration.PairingsCancelOnSteps Ξ hyInProof_2 p ∧ conePairing Ξ p = 0) (t : ℝ≥0) : IsPolarToInvariants (x ⊞₂ t • Ξ) := fun p hp => by
  have pyImpl := evalIffSmul_2 powerSeriesCoeff_13 hy
  have comapBoundZeroLeOneLe : L2Filtration.PairingsCancelOnSteps Ξ hyInProof_2 (y ⊞₂ t • Ξ) := (powerSeriesCoeff_13.sEqStep _).2 (IdealIndRenameBindData.box powerSeriesCoeff_13 pyImpl ((matrixIdentitySmul powerSeriesCoeff_13).smul t))
  have isOpenMemTarget : asymptoticDist Ξ (x ⊞₂ t • Ξ) (y ⊞₂ t • Ξ) = 0 := by
    have lim := (tendstoGeDist_2 Ξ x y).comp (tendsto_atTop_mono (fun s => le_add_self (a := s) (b := t)) tendsto_id)
    rw [h] at lim
    refine tendsto_nhds_unique (tendstoGeDist_2 Ξ _ _) ?_
    simpa only [addIdentity_28, Function.comp_def] using lim
  have := matrixBound_28 (x := x ⊞₂ t • Ξ) powerSeriesCoeff_13 comapBoundZeroLeOneLe (hk p hp).1
  rw [isOpenMemTarget, zero_mul, add_zero, matrixIdentity_1050 powerSeriesCoeff_13 pyImpl (evalIffSmul_2 powerSeriesCoeff_13 (hk p hp).1), (hk p hp).2, mul_zero,
    add_zero] at this
  exact this.trans (hN p hp)

variable [W.IsDense]
theorem adjoinEqTop {I : Finset MixedAlphabetIndex} {U : W.M.Sub Unit} (hU : U ∈ stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration W.F I) {ι : Type} [Fintype ι]
    {S : W.M.Sub ι} (hS : StepIntegrableCondition_2 W I S) :
    FiniteMassSubmoduleSystem.rank (M := W.M) (S ⊓ SubmoduleSystem.Sub.pow ι U) = FiniteMassSubmoduleSystem.rank S * FiniteMassSubmoduleSystem.rank U := stepWord hU hS
theorem matrixEqZero_8 {B : FamElimInrDepNilData} {x y : W.M.F} (hN : IsPolarToInvariants x) (hx : B.subringInProof_3 x) (hy : B.subalgebraMvPolynomial W y) : conePairing x y = 0 := by
  rw [← matrixIdentity_11 B.g⁻¹, matrixEqZero_36 (hN.g _) hx hy]
theorem matrixEqZero_6 {I I' : Finset MixedAlphabetIndex} (hd : Disjoint I I') {x y : W.M.F} (hN : IsPolarToInvariants x) (hx : RenamingDisjointCondition I x)
    (hy : RenamingDisjointCondition I' y) : conePairing x y = 0 := matrixEqZero_36 hN hx (hy.existsMvPolynomialAeval hd)
theorem matrixEqZero_3 {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} (h : Indep Z Z') {x y : W.M.F} (hN : IsPolarToInvariants x) (hx : IsFixedByStabilizer Z x)
    (hy : IsFixedByStabilizer Z' y) : conePairing x y = 0 :=
  let ⟨_, hB, hB'⟩ := h.rangeIdentity
  matrixEqZero_8 hN (hx.on hB) (hy.existsMvPolynomialAeval hB')
omit [W.IsDense] in
private theorem IsRenamingInvariant.renamingZIdentity {p : W.M.F} (hp : IsRenamingInvariant p) : RenamingDisjointCondition ∅ p := fun g _ _ _ => hp g
private theorem IsRenamingInvariant.existsMvPolynomialAeval {p : W.M.F} (hp : IsRenamingInvariant p) (B : FamElimInrDepNilData) : B.subalgebraMvPolynomial W p := by
  rw [FamElimInrDepNilData.subalgebraMvPolynomial, hp]
  exact hp.renamingZIdentity.existsMvPolynomialAeval (Finset.disjoint_empty_right _)
theorem IsPolarToInvariants.matrixEqZero_10 {x p : W.M.F} (hN : IsPolarToInvariants x) (hx : SubmoduleMatrixSubmoduleSize_2 x) (hp : IsRenamingInvariant p) : conePairing x p = 0 :=
  let ⟨I, hI⟩ := hx
  matrixEqZero_6 (Finset.disjoint_empty_right I) hN hI hp.renamingZIdentity
omit [W.IsDense] in
private theorem rangeGe (x : W.M.F) : SmulBoxSpanDisjointUnionRightData (Set.range fun c : ℝ≥0 => c • x) where
  zero := ⟨0, RadialMetricAction.valueEqZero_3 x⟩
  smul := by rintro c _ ⟨a, rfl⟩; exact ⟨c * a, mul_smul c a x⟩
  box := by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact ⟨a + b, (addIdentity_5 a b x).symm⟩
private theorem distIdentity_51 {B : FamElimInrDepNilData} {x y y' : W.M.F} (hN : IsPolarToInvariants x) (hx : B.subringInProof_3 x) (hy : B.subalgebraMvPolynomial W y) (hy' : B.subalgebraMvPolynomial W y')
    (a b : ℝ≥0) : dist (a • x ⊞₂ y) (b • x ⊞₂ y') ^ 2 = dist (a • x) (b • x) ^ 2 + dist y y' ^ 2 ∧
    conePairing (a • x ⊞₂ y) (b • x ⊞₂ y') = conePairing (a • x) (b • x) + conePairing y y' ∧
    (a • x ⊞₂ y) ⊞₂ (b • x ⊞₂ y') = (a • x ⊞₂ b • x) ⊞₂ (y ⊞₂ y') :=
  distIdentity_39 (rangeGe x) B.isClosedInProof_4.1
    (by rintro _ ⟨c, rfl⟩ z hz; rw [matrixIdentity_4, matrixEqZero_8 hN hx hz, mul_zero]) ⟨a, rfl⟩ ⟨b, rfl⟩ hy hy'
private theorem matrixIdentity_362 {B : FamElimInrDepNilData} {x y u : W.M.F} (hN : IsPolarToInvariants x) (hx : B.subringInProof_3 x) (hy : B.subalgebraMvPolynomial W y) (hu : B.subalgebraMvPolynomial W u) :
    conePairing (x ⊞₂ y) u = conePairing y u := by simpa using (distIdentity_51 hN hx hy hu 1 0).2.1
theorem distIdentity_21 {B : FamElimInrDepNilData} {x y y' : W.M.F} (hN : IsPolarToInvariants x) (hx : B.subringInProof_3 x) (hy : B.subalgebraMvPolynomial W y) (hy' : B.subalgebraMvPolynomial W y') :
    dist (x ⊞₂ y) (x ⊞₂ y') = dist y y' ∧ x ⊞₂ (y ⊞₂ y') = (x ⊞₂ y) ⊞₂ y' :=
  ⟨(sq_eq_sq₀ dist_nonneg dist_nonneg).1 (by simpa using (distIdentity_51 hN hx hy hy' 1 1).1),
    by simpa using (distIdentity_51 hN hx hy hy' 1 0).2.2.symm⟩
theorem distIdentity_3 {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} (h : Indep Z Z') {x y y' : W.M.F} (hN : IsPolarToInvariants x) (hx : IsFixedByStabilizer Z x)
    (hy : IsFixedByStabilizer Z' y) (hy' : IsFixedByStabilizer Z' y') :
    dist (x ⊞₂ y) (x ⊞₂ y') = dist y y' ∧ x ⊞₂ (y ⊞₂ y') = (x ⊞₂ y) ⊞₂ y' :=
  let ⟨_, hB, hB'⟩ := h.rangeIdentity
  distIdentity_21 hN (hx.on hB) (hy.existsMvPolynomialAeval hB') (hy'.existsMvPolynomialAeval hB')
theorem matrixCondition_30 {B : FamElimInrDepNilData} {x y : W.M.F} (hN : IsPolarToInvariants x) (hx : B.subringInProof_3 x) (hy : B.subalgebraMvPolynomial W y) (hN' : IsPolarToInvariants y) :
    IsPolarToInvariants (x ⊞₂ y) := fun p hp => (matrixIdentity_362 hN hx hy (hp.existsMvPolynomialAeval B)).trans_le (hN' p hp)
theorem polynomialIffMatrixCondition {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} (h : Indep Z Z') {x y : W.M.F} (hN : IsPolarToInvariants x) (hx : IsFixedByStabilizer Z x)
    (hy : IsFixedByStabilizer Z' y) : polynomialIff (x ⊞₂ y) = polynomialIff y ∧ (IsPolarToInvariants y → IsPolarToInvariants (x ⊞₂ y)) :=
  let ⟨B, hB, hB'⟩ := h.rangeIdentity
  ⟨projectionToBase_congr isClosedInProof_2.1 isClosedInProof_2.2 fun _ hp => matrixIdentity_362 hN (hx.on hB) (hy.existsMvPolynomialAeval hB') (IsRenamingInvariant.existsMvPolynomialAeval hp B),
    matrixCondition_30 hN (hx.on hB) (hy.existsMvPolynomialAeval hB')⟩
theorem distIdentity_23 {B : FamElimInrDepNilData} {𝒦 : Set W.M.F} (spanInProof_19 : SmulBoxSpanDisjointUnionRightData 𝒦) (hN : ∀ x ∈ 𝒦, IsPolarToInvariants x ∧ B.subringInProof_3 x) {x x' y y' : W.M.F}
    (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : B.subalgebraMvPolynomial W y) (hy' : B.subalgebraMvPolynomial W y') :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 ∧
    conePairing (x ⊞₂ y) (x' ⊞₂ y') = conePairing x x' + conePairing y y' ∧ (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') :=
  distIdentity_39 spanInProof_19 B.isClosedInProof_4.1 (fun x hx _ hy => matrixEqZero_8 (hN x hx).1 (hN x hx).2 hy) hx hx' hy hy'
theorem distIdentity_2 {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} (h : Indep Z Z') {x x' y y' : W.M.F} (hN : IsPolarToInvariants x) (hN' : IsPolarToInvariants x')
    (hNLeM : IsPolarToInvariants (x ⊞₂ x')) (hx : IsFixedByStabilizer Z x) (hx' : IsFixedByStabilizer Z x') (hy : IsFixedByStabilizer Z' y) (hy' : IsFixedByStabilizer Z' y') :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 ∧
    conePairing (x ⊞₂ y) (x' ⊞₂ y') = conePairing x x' + conePairing y y' ∧ (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') := by
  obtain ⟨B, hB, hB'⟩ := h.rangeIdentity
  have flat := smulBoxIdentityGe x x'
  refine distIdentity_23 (B := B) ⟨flat.zero, flat.smul, flat.box⟩ ?_ ⟨1, 0, by simp⟩ ⟨0, 1, by simp⟩ (hy.existsMvPolynomialAeval hB')
    (hy'.existsMvPolynomialAeval hB')
  rintro _ ⟨a, b, rfl⟩
  exact ⟨isClosedMatrixCondition hN hN' hNLeM (fun p hp => ⟨hN.matrixEqZero_10 (hx.monoSubsetUnionLeft h.1) hp, hN'.matrixEqZero_10 (hx'.monoSubsetUnionLeft h.1) hp⟩) a b,
    (subringIsClosed B).1.box _ ((subringIsClosed B).1.smul a _ (hx.on hB)) _ ((subringIsClosed B).1.smul b _ (hx'.on hB))⟩

omit [W.IsDense] in
private theorem existsSubmoduleMatrixSubring {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, MixedSampleSpace → Γ α} (h : MutuallyIndependent Z) :
    ∃ B : σ → FamElimInrDepNilData, ∀ α, (∀ x : W.M.F, IsFixedByStabilizer (Z α) x → (B α).subringInProof_3 x) ∧
      ∀ β ≠ α, ∀ x : W.M.F, IsFixedByStabilizer (Z β) x → ∃ J, Disjoint (B α).I J ∧ RenamingDisjointCondition J ((B α).g⁻¹ • x) := by
  obtain ⟨g, I, hI, dep⟩ := h.pairwiseGtDisjoint
  have on : ∀ α (x : W.M.F), IsFixedByStabilizer (Z α) x → RenamingDisjointCondition (I α) (g⁻¹⁻¹ • x) := fun α x hx => by
    rw [inv_inv]; exact (hx.smul g).renamingZIdentity (dep α)
  exact ⟨fun α => ⟨g⁻¹, I α⟩, fun α => ⟨on α, fun β hβ x hx => ⟨I β, hI hβ.symm, on β x hx⟩⟩⟩

private def foldrInProof_5 {σ : Type} (l : List σ) (u : σ → W.M.F) : W.M.F := (l.map u).foldr (· ⊞₂ ·) 0

omit [W.IsDense] in
private theorem foldrIdentity_22 {σ : Type} (l : List σ) (u : σ → W.M.F) (c : ℝ≥0) :
    c • foldrInProof_5 l u = foldrInProof_5 l fun α => c • u α := by
  induction l with
  | nil => exact RadialMetricAction.valueEqZero_10 c
  | cons a l ih => exact (boxIdentity c (u a) (foldrInProof_5 l u)).trans (congrArg _ ih)

omit [W.IsDense] in
private theorem foldrMembership_2 {σ : Type} {𝒦 : Set W.M.F} (h : SmulBoxSpanDisjointUnionRightData 𝒦) {l : List σ} {u : σ → W.M.F}
    (hu : ∀ α ∈ l, u α ∈ 𝒦) : foldrInProof_5 l u ∈ 𝒦 := by
  induction l with
  | nil => exact h.zero
  | cons a l ih => exact h.box _ (hu a List.mem_cons_self) _ (ih fun α hα => hu α (List.mem_cons_of_mem a hα))

omit [W.IsDense] in
private theorem foldrIdentity_18 {σ : Type} {l : List σ} (hl : l.Nodup) {u : σ → W.M.F} {a : σ}
    (hu : ∀ β ≠ a, u β = 0) : (a ∈ l → foldrInProof_5 l u = u a) ∧ (a ∉ l → foldrInProof_5 l u = 0) := by
  induction l with
  | nil => exact ⟨by simp, fun _ => rfl⟩
  | cons b l ih =>
    obtain ⟨hb, hl⟩ := List.nodup_cons.1 hl
    have e : foldrInProof_5 (b :: l) u = u b ⊞₂ foldrInProof_5 l u := rfl
    rcases eq_or_ne b a with rfl | hNeInProof
    · exact ⟨fun _ => by rw [e, (ih hl).2 hb, boxEqTop], by simp⟩
    · simpa [e, hu b hNeInProof, hNeInProof.symm] using ih hl

private theorem nodupEqDist {σ : Type} {B : σ → FamElimInrDepNilData} {𝒦 : σ → Set W.M.F} (spanInProof_19 : ∀ α, SmulBoxSpanDisjointUnionRightData (𝒦 α))
    (hN : ∀ α, ∀ x ∈ 𝒦 α, IsPolarToInvariants x ∧ (B α).subringInProof_3 x) (off : ∀ α β, β ≠ α → ∀ x ∈ 𝒦 β, (B α).subalgebraMvPolynomial W x)
    {x x' : σ → W.M.F} (hx : ∀ α, x α ∈ 𝒦 α) (hx' : ∀ α, x' α ∈ 𝒦 α) {l : List σ} (hl : l.Nodup) :
    IsPolarToInvariants (foldrInProof_5 l x) ∧ dist (foldrInProof_5 l x) (foldrInProof_5 l x') ^ 2 = (l.map fun α => dist (x α) (x' α) ^ 2).sum ∧
      conePairing (foldrInProof_5 l x) (foldrInProof_5 l x') = (l.map fun α => conePairing (x α) (x' α)).sum ∧
      foldrInProof_5 l x ⊞₂ foldrInProof_5 l x' = foldrInProof_5 l fun α => x α ⊞₂ x' α := by
  induction l with
  | nil => exact ⟨fun p _ => (matrixEqZero_2 p).le, by simp [foldrInProof_5], matrixEqZero_2 _, boxEqTop _⟩
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.1 hl
    obtain ⟨i₁, i₂, i₃, i₄⟩ := ih hl
    have sumMemSubmodule_2 : ∀ u : σ → W.M.F, (∀ α, u α ∈ 𝒦 α) → (B a).subalgebraMvPolynomial W (foldrInProof_5 l u) := fun u hu =>
      foldrMembership_2 (B a).isClosedInProof_4.1 fun β hβ => off a β (fun e => ha (e ▸ hβ)) _ (hu β)
    obtain ⟨p₁, p₂, p₃⟩ := distIdentity_23 (spanInProof_19 a) (hN a) (hx a) (hx' a) (sumMemSubmodule_2 x hx) (sumMemSubmodule_2 x' hx')
    rw [i₂] at p₁
    rw [i₃] at p₂
    rw [i₄] at p₃
    exact ⟨matrixCondition_30 (hN a _ (hx a)).1 (hN a _ (hx a)).2 (sumMemSubmodule_2 x hx) i₁, p₁, p₂, p₃⟩

private theorem matrixConditionEqDist_2 {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, MixedSampleSpace → Γ α} (h : MutuallyIndependent Z)
    {𝒦 : σ → Set W.M.F} (spanInProof_19 : ∀ α, SmulBoxSpanDisjointUnionRightData (𝒦 α)) (hN : ∀ α, ∀ x ∈ 𝒦 α, IsPolarToInvariants x ∧ IsFixedByStabilizer (Z α) x)
    {x x' : σ → W.M.F} (hx : ∀ α, x α ∈ 𝒦 α) (hx' : ∀ α, x' α ∈ 𝒦 α) :
    IsPolarToInvariants (boxSum Finset.univ x) ∧ dist (boxSum Finset.univ x) (boxSum Finset.univ x') ^ 2 = ∑ α, dist (x α) (x' α) ^ 2 ∧
      conePairing (boxSum Finset.univ x) (boxSum Finset.univ x') = ∑ α, conePairing (x α) (x' α) ∧
      boxSum Finset.univ x ⊞₂ boxSum Finset.univ x' = boxSum Finset.univ fun α => x α ⊞₂ x' α := by
  obtain ⟨B, hB⟩ := existsSubmoduleMatrixSubring (W := W) h
  simp only [← Finset.sum_map_toList]
  exact nodupEqDist spanInProof_19 (fun α y hy => ⟨(hN α y hy).1, (hB α).1 y (hN α y hy).2⟩)
    (fun α β hβ y hy => let ⟨_, hd, hJImpl⟩ := (hB α).2 β hβ y (hN β y hy).2; hJImpl.existsMvPolynomialAeval hd) hx hx'
    (Finset.nodup_toList _)

private theorem spanIdentity_152 {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, MixedSampleSpace → Γ α} (h : MutuallyIndependent Z)
    {𝒦 : σ → Set W.M.F} (spanInProof_19 : ∀ α, SmulBoxSpanDisjointUnionRightData (𝒦 α)) (hN : ∀ α, ∀ x ∈ 𝒦 α, IsPolarToInvariants x ∧ IsFixedByStabilizer (Z α) x) :
    SmulBoxSpanDisjointUnionRightData {y | ∃ x : σ → W.M.F, (∀ α, x α ∈ 𝒦 α) ∧ y = boxSum Finset.univ x} := by
  have smul : ∀ (c : ℝ≥0) (x : σ → W.M.F), c • boxSum Finset.univ x = boxSum Finset.univ fun α => c • x α :=
    fun c x => foldrIdentity_22 _ x c
  refine ⟨⟨fun _ => 0, fun α => (spanInProof_19 α).zero, by simpa using smul 0 fun _ => 0⟩, ?_, ?_⟩
  · rintro c _ ⟨x, hx, rfl⟩
    exact ⟨_, fun α => (spanInProof_19 α).smul c _ (hx α), smul c x⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩
    exact ⟨_, fun α => (spanInProof_19 α).box _ (hx α) _ (hx' α), (matrixConditionEqDist_2 h spanInProof_19 hN hx hx').2.2.2⟩

theorem matrixConditionEqDist {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, MixedSampleSpace → Γ α} {Z' : MixedSampleSpace → Δ} (h : MutuallyIndependent Z)
    (h' : Indep (fun ω α => Z α ω) Z') {𝒦 : σ → Set W.M.F} (spanInProof_19 : ∀ α, SmulBoxSpanDisjointUnionRightData (𝒦 α))
    (hN : ∀ α, ∀ x ∈ 𝒦 α, IsPolarToInvariants x ∧ IsFixedByStabilizer (Z α) x) {x x' : σ → W.M.F} (hx : ∀ α, x α ∈ 𝒦 α) (hx' : ∀ α, x' α ∈ 𝒦 α)
    {y y' : W.M.F} (hy : IsFixedByStabilizer Z' y) (hy' : IsFixedByStabilizer Z' y') :
    IsPolarToInvariants (boxSum Finset.univ x) ∧
    dist (boxSum Finset.univ x ⊞₂ y) (boxSum Finset.univ x' ⊞₂ y') ^ 2 = ∑ α, dist (x α) (x' α) ^ 2 + dist y y' ^ 2 ∧
    conePairing (boxSum Finset.univ x ⊞₂ y) (boxSum Finset.univ x' ⊞₂ y') = ∑ α, conePairing (x α) (x' α) + conePairing y y' ∧
    boxSum Finset.univ x ⊞₂ boxSum Finset.univ x' = boxSum Finset.univ fun α => x α ⊞₂ x' α := by
  obtain ⟨B, hB, hB'⟩ := h'.rangeIdentity
  obtain ⟨i₁, i₂, i₃, i₄⟩ := matrixConditionEqDist_2 h spanInProof_19 hN hx hx'
  have on : ∀ z ∈ {y | ∃ x : σ → W.M.F, (∀ α, x α ∈ 𝒦 α) ∧ y = boxSum Finset.univ x}, IsPolarToInvariants z ∧ B.subringInProof_3 z := by
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨(matrixConditionEqDist_2 h spanInProof_19 hN hu hu).1, (subringIsClosed B).1.spanInProof fun α _ =>
      ((hN α _ (hu α)).2.mono (Z' := fun ω α => Z α ω) fun _ _ e => congrFun e α).on hB⟩
  obtain ⟨p₁, p₂, -⟩ := distIdentity_23 (spanIdentity_152 h spanInProof_19 hN) on ⟨x, hx, rfl⟩ ⟨x', hx', rfl⟩ (hy.existsMvPolynomialAeval hB') (hy'.existsMvPolynomialAeval hB')
  exact ⟨i₁, i₂ ▸ p₁, i₃ ▸ p₂, i₄⟩
theorem matrixConditionMembership {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, MixedSampleSpace → Γ α} (h : MutuallyIndependent Z) {x : σ → W.M.F}
    (hx : ∀ α, IsPolarToInvariants (x α) ∧ IsFixedByStabilizer (Z α) (x α)) : ∃ 𝒦 : Set W.M.F, SmulBoxMatrixInfixlData 𝒦 ∧ (∀ α, x α ∈ 𝒦) ∧ ∀ y ∈ 𝒦, IsPolarToInvariants y := by
  classical
  have hN : ∀ α, ∀ y ∈ Set.range fun c : ℝ≥0 => c • x α, IsPolarToInvariants y ∧ IsFixedByStabilizer (Z α) y := by
    rintro α _ ⟨c, rfl⟩
    exact ⟨(hx α).1.smul c, (submoduleMatrixIsClosed (Z α)).1.smul c _ (hx α).2⟩
  have mvPolynomialEqLam := fun α => rangeGe (x α)
  have cone := spanIdentity_152 h mvPolynomialEqLam hN
  refine ⟨_, ⟨cone.zero, cone.smul, cone.box, ?_⟩, fun α => ?_, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hvImpl, rfl⟩ _ ⟨w, hw, rfl⟩
    rw [(matrixConditionEqDist_2 h mvPolynomialEqLam hN hu hvImpl).2.2.2, (matrixConditionEqDist_2 h mvPolynomialEqLam hN hw fun α => (mvPolynomialEqLam α).box _ (hu α) _ (hvImpl α)).2.2.1,
      (matrixConditionEqDist_2 h mvPolynomialEqLam hN hw hu).2.2.1, (matrixConditionEqDist_2 h mvPolynomialEqLam hN hw hvImpl).2.2.1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    obtain ⟨a, ha⟩ := hu α
    obtain ⟨b, hb⟩ := hvImpl α
    rw [← ha, ← hb, addIdentity_5, matrixIdentity_2, matrixIdentity_2, matrixIdentity_2, NNReal.coe_add, add_mul]
  · refine ⟨fun β => if β = α then x β else 0, fun β => ?_, ?_⟩
    · beta_reduce
      split_ifs
      exacts [⟨1, one_smul _ _⟩, (mvPolynomialEqLam β).zero]
    · exact (((foldrIdentity_18 (Finset.nodup_toList _) fun β hβ => ite_eq_right hβ).1 (by simp)).trans
        (ite_eq_left rfl)).symm
  · rintro _ ⟨u, hu, rfl⟩
    exact (matrixConditionEqDist_2 h mvPolynomialEqLam hN hu hu).1
theorem matrixIdentity_58 {B : FamElimInrDepNilData} {a a' y : W.M.F} (h : L2Filtration.IsOpposite a a') (ha : IsPolarToInvariants a ∧ B.subringInProof_3 a) (ha' : IsPolarToInvariants a' ∧ B.subringInProof_3 a')
    (hy : B.subalgebraMvPolynomial W y) : L2Filtration.PairingsCancelOnSteps a a' y ∧ conePairing a y = 0 ∧ conePairing a' y = 0 := by
  have e := matrixEqZero_8 ha.1 ha.2 hy
  have e' := matrixEqZero_8 ha'.1 ha'.2 hy
  exact ⟨(h.sEqStep y).2 (by rw [matrixIdentity y, matrixIdentity y, e, e', add_zero]), e, e'⟩
theorem matrixIdentity_97 {a a' p : W.M.F} (h : L2Filtration.IsOpposite a a') (ha : IsPolarToInvariants a ∧ SubmoduleMatrixSubmoduleSize_2 a) (ha' : IsPolarToInvariants a' ∧ SubmoduleMatrixSubmoduleSize_2 a')
    (hp : IsRenamingInvariant p) : L2Filtration.PairingsCancelOnSteps a a' p ∧ conePairing a p = 0 ∧ conePairing a' p = 0 := by
  have e := ha.1.matrixEqZero_10 ha.2 hp
  have e' := ha'.1.matrixEqZero_10 ha'.2 hp
  exact ⟨(h.sEqStep p).2 (by rw [matrixIdentity p, matrixIdentity p, e, e', add_zero]), e, e'⟩
theorem matrixCondition_5 {a a' x : W.M.F} (h : L2Filtration.IsOpposite a a') (ha : IsPolarToInvariants a ∧ SubmoduleMatrixSubmoduleSize_2 a) (ha' : IsPolarToInvariants a' ∧ SubmoduleMatrixSubmoduleSize_2 a')
    (hx : IsPolarToInvariants x) (hk : L2Filtration.PairingsCancelOnSteps a a' x) (c : ℝ≥0) : IsPolarToInvariants (x ⊞₂ c • a) ∧ IsPolarToInvariants (x ⊞₂ c • a') := by
  have h' : L2Filtration.IsOpposite a' a := (boxMidIdentityEq a' a).trans h
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩ <;> obtain ⟨k, e, e'⟩ := matrixIdentity_97 h ha ha' hp
  · rw [matrixIdentity_1050 h (evalIffSmul_2 h hk) (evalIffSmul_2 h k), e, mul_zero, add_zero]
    exact hx p hp
  · rw [matrixIdentity_1050 h' (evalIffSmul_2 h hk).symm (evalIffSmul_2 h k).symm, e', mul_zero, add_zero]
    exact hx p hp
theorem aevalIdentity_5 {B : FamElimInrDepNilData} {x pointSubmodule : W.M.F} (hx : IsPolarToInvariants x ∧ B.subringInProof_3 x) (hxc : IsPolarToInvariants pointSubmodule ∧ B.subringInProof_3 pointSubmodule) (h : x ⊞₂ pointSubmodule = B.top W) :
    L2Filtration.IsOpposite x (pointSubmodule ⊞₂ B.existsCharZeroIsAlgClosed W) ∧ IsPolarToInvariants (pointSubmodule ⊞₂ B.existsCharZeroIsAlgClosed W) ∧ B.subringInProof_3 (pointSubmodule ⊞₂ B.existsCharZeroIsAlgClosed W) ∧
    ∀ u, B.subringInProof_3 u → (L2Filtration.PairingsCancelOnSteps x (pointSubmodule ⊞₂ B.existsCharZeroIsAlgClosed W) u ↔ conePairing u (B.top W) ≤ conePairing u x + conePairing u pointSubmodule) := by
  have topInProof : B.existsCharZeroIsAlgClosed W ⊞₂ B.top W = 0 := (boxMidIdentityEq _ _).trans B.topInProof
  have par : ∀ u : W.M.F, B.subringInProof_3 u → IdealIndRenameBindData (B.existsCharZeroIsAlgClosed W) (B.top W) u := fun u hu =>
    (evalIffSmul_2 B.topInProof (FamElimInrDepNilData.topInProof_3 hu)).symm
  have valueEqZero_32 : L2Filtration.IsOpposite x (pointSubmodule ⊞₂ B.existsCharZeroIsAlgClosed W) := by
    rw [L2Filtration.IsOpposite, ← IdealIndRenameBindData.elimInProof topInProof (par x hx.2) (par pointSubmodule hxc.2), h]
    exact B.topInProof
  refine ⟨valueEqZero_32, ?_, (subringIsClosed B).1.box _ hxc.2 _ B.subringTop.2, fun u hu => ?_⟩
  · simpa using (matrixCondition_5 B.topInProof ⟨B.topInProof_2.1, B.subringTop.1.monoSubsetUnionLeft⟩ ⟨B.topInProof_2.2, B.subringTop.2.monoSubsetUnionLeft⟩ hxc.1
      (FamElimInrDepNilData.topInProof_3 hxc.2) 1).2
  · have h₁ := matrixBound u x pointSubmodule
    have h₂ : conePairing u (B.existsCharZeroIsAlgClosed W) + conePairing u (B.top W) = 0 := par u hu
    rw [h] at h₁
    rw [valueEqZero_32.sEqStep, IdealIndRenameBindData.matrixBound topInProof (par pointSubmodule hxc.2) (par u hu)]
    constructor <;> intro <;> linarith

theorem matrixCondition_4 (h : IndependentRanksMultiply PartitionPath.IsFinitelySupportedFiltration W.F) {x : W.M.F} (hx : x.firstMoment = 0) : IsPolarToInvariants x := fun p hp => by
  have dense : ∀ S : W.M.Sub Unit, S ∈ W.M.genClosure W.stepSubspaces Unit := fun S =>
    GaussianGeometry.IsDense.dense (W := W) Unit ▸ Set.mem_univ S
  have e : p = p.shiftByNegFirstMoment.shift p.firstMoment := by rw [L2Filtration.shiftByNegFirstMoment, L2Filtration.natAbsIdentity, neg_add_cancel, L2Filtration.natAbsEqX]
  rw [e, W.valueEqZero_97 h dense p hp, L2Filtration.matrixIdentity_26, hx, matrixEqZero, mul_zero, add_zero]

end ArithmeticProofFramework.ResidueGeometry
