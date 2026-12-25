module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.EquivariantRules.IsCenteredEquivariant
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.EquivariantRules.Right
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.EquivariantRules.DistBound

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0
variable {K : Type} [Field K] (W : GaussianGeometry K) {Γ Δ Θ : Type}

open Classical in
def aevalEqRange (θ : ℝ≥0) (u : W.M.F) : W.M.F :=
  if h : SubmoduleMatrixSubmoduleSize u then projFixedByStabilizer (submoduleSize h.choose) (u ⊞₂ θ • negCoordinateFiltration W h.choose) else u
open Classical in
def shiftProj [Fintype Γ] [AddCommGroup Γ] (l : ℝ≥0) (y : (MixedSampleSpace → Γ) → W.M.F) (E : MixedSampleSpace → Γ) : W.M.F :=
  if h : ∃ E' : MixedSampleSpace → Γ, IsUniformLocal (pairVariables E E') then projFixedByStabilizer E (y h.choose ⊞₂ l • entropyFiltration W fun ω => E ω + h.choose ω) else 0

variable {W} [W.IsDense]
private theorem submoduleSizeIdentity_18 {I : Finset MixedAlphabetIndex} {u : W.M.F} (hu : SubmoduleMatrixSubmoduleSize u) (hI : RenamingDisjointCondition I u) (θ : ℝ≥0) :
    aevalEqRange W θ u = projFixedByStabilizer (submoduleSize I) (u ⊞₂ θ • negCoordinateFiltration W I) := by
  rw [aevalEqRange, dite_eq_left hu]
  exact UnionSdiffOfSubsetDisjointSdiffTheory.submoduleSizeIdentity_8 (hu.choose_spec.renamingZIdentity (UnionSdiffOfSubsetDisjointSdiffTheory.dependsOnSubmoduleSize _)) hI θ
omit [W.IsDense] in
private theorem SubmoduleMatrixSubmoduleSize.g {u : W.M.F} (hu : SubmoduleMatrixSubmoduleSize u) (g : mixedRenamingGroup) : SubmoduleMatrixSubmoduleSize (g • u) :=
  let ⟨I, hI⟩ := hu
  (hI.smul g).impMono ((submoduleSize_4 I).1.locInProof g)
omit [W.IsDense] in
private theorem eqvInProof_49 {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} (h : Setoid.ker Z = Setoid.ker Z') :
    IsDeterminedBy Z Z' ∧ IsDeterminedBy Z' Z := ⟨fun _ _ e => h.ge e, fun _ _ e => h.le e⟩

theorem monoSubsetUnionRightEq (g : mixedRenamingGroup) {u : W.M.F} (hu : SubmoduleMatrixSubmoduleSize u) (θ : ℝ≥0) : g • aevalEqRange W θ u = aevalEqRange W θ (g • u) := by
  obtain ⟨J, hJImpl⟩ := g.2
  obtain ⟨I, hI⟩ := id hu
  have hg := hJImpl.mono (Finset.subset_union_right (s₁ := I))
  have on := (hI.renamingZIdentity (UnionSdiffOfSubsetDisjointSdiffTheory.dependsOnSubmoduleSize I)).mono (Finset.subset_union_left (s₂ := J))
  have statement_eq_proof_type := eqvInProof_49 ((setoidEqElimInr g (submoduleSize (I ∪ J))).trans (hg.valuationBoundIdentity.1.trans (setoidIdentity _).symm))
  rw [submoduleSizeIdentity_18 hu on, submoduleSizeIdentity_18 (hu.g g) (on.renaming hg), locIdentity_3, isometrySmulLipschitzWithEq, smul_comm, UnionSdiffOfSubsetDisjointSdiffTheory.oneSmulEq_3 hg,
    projMonoEq statement_eq_proof_type.1 statement_eq_proof_type.2]
theorem iocIdentity {B : FamElimInrDepNilData} {T : MixedSampleSpace → Γ} (hB : B.Is T) {u : W.M.F} (hu : IsFixedByStabilizer T u) (θ : ℝ≥0) :
    aevalEqRange W θ u = projFixedByStabilizer T (u ⊞₂ θ • B.existsCharZeroIsAlgClosed W) := by
  have plus := (hu.impMono hB.detLog).g B.g⁻¹
  have statement_eq_proof_type := eqvInProof_49 ((setoidEqElimInr B.g (submoduleSize B.I)).trans hB.symm)
  rw [← smul_inv_smul B.g (aevalEqRange W θ u), monoSubsetUnionRightEq _ (hu.impMono hB.detLog), submoduleSizeIdentity_18 plus (hu.on hB.ge), locIdentity_3, isometrySmulLipschitzWithEq,
    smul_inv_smul, smul_comm, projMonoEq statement_eq_proof_type.1 statement_eq_proof_type.2, FamElimInrDepNilData.existsCharZeroIsAlgClosed]
theorem distBound_25 {u u' : W.M.F} (hu : SubmoduleMatrixSubmoduleSize u) (hu' : SubmoduleMatrixSubmoduleSize u') (θ : ℝ≥0) :
    dist (aevalEqRange W θ u) (aevalEqRange W θ u') ≤ dist u u' := by
  obtain ⟨I, hI⟩ := id hu
  obtain ⟨J, hJImpl⟩ := id hu'
  rw [submoduleSizeIdentity_18 hu ((hI.renamingZIdentity (UnionSdiffOfSubsetDisjointSdiffTheory.dependsOnSubmoduleSize I)).mono (Finset.subset_union_left (s₂ := J))),
    submoduleSizeIdentity_18 hu' ((hJImpl.renamingZIdentity (UnionSdiffOfSubsetDisjointSdiffTheory.dependsOnSubmoduleSize J)).mono (Finset.subset_union_right (s₁ := I)))]
  refine ((lipschitzWithProj ((submoduleMatrixIsClosed _).1.projIdentitySmul (submoduleMatrixIsClosed _).2)).dist_le_mul _ _).trans ?_
  simpa using distBound u (θ • negCoordinateFiltration W (I ∪ J)) u' (θ • negCoordinateFiltration W (I ∪ J))
theorem submoduleMatrix_35 {Z : MixedSampleSpace → Γ} (hZImpl : Loc Z) {u : W.M.F} (hu : IsFixedByStabilizer Z u) (θ : ℝ≥0) : IsFixedByStabilizer Z (aevalEqRange W θ u) :=
  fun g hg => by rw [monoSubsetUnionRightEq g (hu.impMono hZImpl), hu g hg]

private theorem distBound_307 {B : FamElimInrDepNilData} {T₁ : MixedSampleSpace → Γ} {Z : MixedSampleSpace → Δ} (hB : B.Is T₁) (hZImpl : B.LocSetoidCondition Z) {u₁ lamSubmodule : W.M.F}
    (h₁ : IsFixedByStabilizer T₁ u₁) (h₂ : IsFixedByStabilizer Z lamSubmodule) (θ : ℝ≥0) (n₁ : IsPolarToInvariants u₁) (n₁' : IsPolarToInvariants (aevalEqRange W θ u₁)) :
    dist (aevalEqRange W θ (u₁ ⊞₂ lamSubmodule)) (aevalEqRange W θ u₁ ⊞₂ aevalEqRange W θ lamSubmodule) ^ 2 ≤
      2 * dist (u₁ ⊞₂ θ • B.existsCharZeroIsAlgClosed W) (aevalEqRange W θ u₁) * radius (polynomialIff (aevalEqRange W θ lamSubmodule)) := by
  obtain ⟨A, hA⟩ := (hZImpl.1.locInProof B.g⁻¹).existsElimInrSubring
  have evalEqFderiv : outsidePartition B.I ≤ Setoid.ker (moveVar B.g⁻¹ Z) := by
    rw [← SamplePartition.moveIff B.g.1, setoidEqElimInr, ← SamplePartition.move_mul, ← Subgroup.coe_mul, mul_inv_cancel]
    exact hZImpl.2
  have hBoxIdentity : RenamingDisjointCondition B.I (B.g⁻¹ • u₁) := h₁.on hB.ge
  have hLamIdentity_9 : RenamingDisjointCondition (A \ B.I) (B.g⁻¹ • lamSubmodule) :=
    (h₂.smul B.g⁻¹).renamingZIdentity (dependsOnIffElimInr.2 ((valuationBoundIdentity_8 A B.I).le.trans (sup_le hA evalEqFderiv)))
  have p₁ := h₁.impMono hB.detLog
  have p₂ := h₂.impMono hZImpl.1
  have p : SubmoduleMatrixSubmoduleSize (u₁ ⊞₂ lamSubmodule) := IsFixedByStabilizer.impMono ((submoduleMatrixIsClosed _).1.box _ (h₁.mono (DependsOnIndATheory.submoduleInjective T₁ Z)) _
    (h₂.mono (DependsOnIndATheory.submoduleInjective_2 T₁ Z))) (hB.detLog.evalEqZero hZImpl.1)
  have on : RenamingDisjointCondition (B.I ∪ A \ B.I) (B.g⁻¹ • u₁ ⊞₂ B.g⁻¹ • lamSubmodule) := (isClosedInProof _).1.box
    _ (hBoxIdentity.mono Finset.subset_union_left) _ (hLamIdentity_9.mono Finset.subset_union_right)
  have key := UnionSdiffOfSubsetDisjointSdiffTheory.distBound_130 Finset.disjoint_sdiff hBoxIdentity hLamIdentity_9 θ (n₁.g _)
    (by rw [← submoduleSizeIdentity_18 (p₁.g _) hBoxIdentity, ← monoSubsetUnionRightEq _ p₁]; exact n₁'.g _)
  have neg : θ • negCoordinateFiltration W B.I = B.g⁻¹ • θ • B.existsCharZeroIsAlgClosed W := by rw [smul_comm, FamElimInrDepNilData.existsCharZeroIsAlgClosed, inv_smul_smul]
  rwa [← submoduleSizeIdentity_18 (isometrySmulLipschitzWithEq B.g⁻¹ u₁ lamSubmodule ▸ p.g B.g⁻¹) on, ← submoduleSizeIdentity_18 (p₁.g _) hBoxIdentity, ← submoduleSizeIdentity_18 (p₂.g _) hLamIdentity_9, ← isometrySmulLipschitzWithEq,
    ← monoSubsetUnionRightEq _ p, ← monoSubsetUnionRightEq _ p₁, ← monoSubsetUnionRightEq _ p₂, neg, ← isometrySmulLipschitzWithEq, ← isometrySmulLipschitzWithEq, _root_.dist_smul, _root_.dist_smul,
    (polynomialIffIdentity _ _).1] at key
theorem distLeLamSubmodule [Fintype Γ] {T₁ : MixedSampleSpace → Γ} {Z : MixedSampleSpace → Δ} (hT : IsUniformLocal T₁) (h : Indep T₁ Z) {u₁ lamSubmodule : W.M.F}
    (h₁ : IsFixedByStabilizer T₁ u₁) (h₂ : IsFixedByStabilizer Z lamSubmodule) (θ : ℝ≥0) (n₁ : IsPolarToInvariants u₁) (n₁' : IsPolarToInvariants (aevalEqRange W θ u₁)) :
    dist (aevalEqRange W θ (u₁ ⊞₂ lamSubmodule)) (aevalEqRange W θ u₁ ⊞₂ aevalEqRange W θ lamSubmodule) ^ 2 ≤
      2 * (radius u₁ + θ * √(H T₁)) * radius (polynomialIff (aevalEqRange W θ lamSubmodule)) := by
  obtain ⟨B, hB, hZImpl⟩ := hT.rangeIdentity h
  refine (distBound_307 hB hZImpl h₁ h₂ θ n₁ n₁').trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ zero_le_two) (valueNonneg _))
  have neg : radius (B.existsCharZeroIsAlgClosed W) = √(H T₁) := by
    rw [(matrixIdentity_21 B.topInProof).1, hB.top, ← radius_sq_entropyFiltration_eq_entropy (W := W) hT.1, Real.sqrt_sq (valueNonneg _)]
  have triImpl := dist_triangle_left (u₁ ⊞₂ θ • B.existsCharZeroIsAlgClosed W) 0 u₁
  rw [distIdentity_4, valuationIdentity_3, neg, add_comm] at triImpl
  rw [iocIdentity hB h₁]
  exact (distBound_14 ((submoduleMatrixIsClosed T₁).1.projIdentitySmul (submoduleMatrixIsClosed T₁).2) _ (submoduleMatrixIsClosed T₁).1.zero).trans triImpl
theorem lamSubmoduleIdentity [Fintype Γ] {T₁ : MixedSampleSpace → Γ} {Z : MixedSampleSpace → Δ} (hT : IsUniformLocal T₁) (h : Indep T₁ Z) {lamSubmodule : W.M.F} (h₂ : IsFixedByStabilizer Z lamSubmodule)
    {θ ϱ : ℝ≥0} (hθ : θ ≤ ϱ) : aevalEqRange W θ (ϱ • entropyFiltration W T₁ ⊞₂ lamSubmodule) = (ϱ - θ) • entropyFiltration W T₁ ⊞₂ aevalEqRange W θ lamSubmodule := by
  obtain ⟨B, hB, hZImpl⟩ := hT.rangeIdentity h
  have fix : ∀ c : ℝ≥0, IsFixedByStabilizer T₁ (c • entropyFiltration W T₁) := fun c => (submoduleMatrixIsClosed T₁).1.smul c _ (submoduleMatrix_3 hT.1)
  have level : ϱ • entropyFiltration W T₁ ⊞₂ θ • B.existsCharZeroIsAlgClosed W = (ϱ - θ) • entropyFiltration W T₁ := by
    have := ((evalIff_2 _ _).addIdentity_25 (B.topInProof (W := W)) (ϱ - θ) θ).2
    rwa [tsub_add_cancel_of_le hθ, xIdentity, xIdentity, hB.top] at this
  have univCard : aevalEqRange W θ (ϱ • entropyFiltration W T₁) = (ϱ - θ) • entropyFiltration W T₁ := by
    rw [iocIdentity hB (fix ϱ), level]
    exact projEqX ((submoduleMatrixIsClosed T₁).1.projIdentitySmul (submoduleMatrixIsClosed T₁).2) (fix _)
  have key := distBound_307 hB hZImpl (fix ϱ) h₂ θ ((matrixCondition hT.1).smul ϱ) (univCard ▸ (matrixCondition hT.1).smul _)
  rw [level, univCard, dist_self, mul_zero, zero_mul] at key
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm key (sq_nonneg _)))

variable [Fintype Γ] [AddCommGroup Γ]
omit [W.IsDense] in
private theorem addEqLoc {y : (MixedSampleSpace → Γ) → W.M.F} (hy : Eqv y) (l : ℝ≥0) {E E' : MixedSampleSpace → Γ} (h : IsUniformLocal (pairVariables E E'))
    (g : mixedRenamingGroup) : g • projFixedByStabilizer E (y E' ⊞₂ l • entropyFiltration W fun ω => E ω + E' ω) =
      projFixedByStabilizer (moveVar g E) (y (moveVar g E') ⊞₂ l • entropyFiltration W fun ω => moveVar g E ω + moveVar g E' ω) := by
  rw [locIdentity_3, isometrySmulLipschitzWithEq, hy g E' (indepIff.1 h).2.1, smul_comm,
    locIdentity g (show Loc fun ω => E ω + E' ω from h.1.comp fun p => p.1 + p.2)]
  rfl
omit [W.IsDense] in
theorem addIdentity_17 {y : (MixedSampleSpace → Γ) → W.M.F} (hy : Eqv y) (l : ℝ≥0) {E E' : MixedSampleSpace → Γ} (h : IsUniformLocal (pairVariables E E')) :
    shiftProj W l y E = projFixedByStabilizer E (y E' ⊞₂ l • entropyFiltration W fun ω => E ω + E' ω) := by
  have ex : ∃ E' : MixedSampleSpace → Γ, IsUniformLocal (pairVariables E E') := ⟨E', h⟩
  obtain ⟨-, u₀, i₀⟩ := indepIff.1 ex.choose_spec
  obtain ⟨-, u, i⟩ := indepIff.1 h
  obtain ⟨g, move, keep⟩ := DependsOnIndATheory.algebraicNumbersEqConj u₀ u i₀.symm i.symm
  have := addEqLoc hy l ex.choose_spec g
  rw [move, keep] at this
  rw [shiftProj, dite_eq_left ex, ← this]
  exact ((projIdentity (submoduleMatrixIsClosed E).1 (submoduleMatrixIsClosed E).2 _).1 g keep).symm
omit [W.IsDense] in
theorem eqvInProof_6 {y : (MixedSampleSpace → Γ) → W.M.F} (hy : Eqv y) (l : ℝ≥0) : Eqv (shiftProj W l y) := fun g E hE => by
  obtain ⟨E', hEImpl, ind⟩ := isRatLeSqrt Γ hE.1
  have h := indepIff.2 ⟨hE, hEImpl, ind.symm⟩
  rw [addIdentity_17 hy l h, addEqLoc hy l h, addIdentity_17 hy l (E := moveVar g E) (E' := moveVar g E') (h.locInProof g)]

private theorem eIdentity_19 {y : (MixedSampleSpace → Γ) → W.M.F} (hy : Eqv y) (l : ℝ≥0) {A D E' : MixedSampleSpace → Γ} (t : DependsOnIndATheory.LeadInlCarrier A D E')
    (hEImpl : IsUniformLocal E') : l • entropyFiltration W D ⊞₂ shiftProj W l y A =
      projFixedByStabilizer (pairVariables D A) (y E' ⊞₂ l • entropyFiltration W (pairVariables D fun ω => A ω + E' ω)) := by
  have sum : IsDeterminedBy (fun ω => A ω + E' ω) (pairVariables A E') := DependsOnIndATheory.dependsOnGt (fun p : Γ × Γ => p.1 + p.2) (pairVariables A E')
  have n := (matrixCondition (W := W) t.indAInProof_2.1).smul l
  have mvPolynomialLam : IsFixedByStabilizer D (l • entropyFiltration W D) := (submoduleMatrixIsClosed D).1.smul l _ (submoduleMatrix_3 t.indAInProof_2.1)
  have xEqZero : IsFixedByStabilizer (pairVariables A E') (y E') := (hy.aevalEqU hEImpl).mono (DependsOnIndATheory.submoduleInjective_2 A E')
  have submoduleZMod_2 : IsFixedByStabilizer (pairVariables A E') (l • entropyFiltration W fun ω => A ω + E' ω) :=
    (submoduleMatrixIsClosed _).1.smul l _ ((submoduleMatrix_3 (t.indepInProof_8.2.1.rootSharpMordellConjecture sum)).mono sum)
  rw [addIdentity_17 hy l (indepIff.2 ⟨t.indAInProof, hEImpl, t.indepInProof_21⟩),
    ← distBoundUIdentityEq t.indepInProof_8 (DependsOnIndATheory.submoduleInjective A E') n mvPolynomialLam ((submoduleMatrixIsClosed _).1.box _ xEqZero _ submoduleZMod_2), boxMidIdentityEq (y E'),
    (distIdentity_3 t.indepInProof_8 n mvPolynomialLam submoduleZMod_2 xEqZero).2, ← boxIdentity, ← (entropyFiltration_pair_and_orthogonal_of_indep (t.indepInProof_8.mono (DependsOnIndATheory.submoduleInjectiveSubmodule D) sum)).1, boxMidIdentityEq]
theorem liftLeCard {y : (MixedSampleSpace → Γ) → W.M.F} (hy : Eqv y) (l : ℝ≥0) : Le (shiftProj W l y) fun E => l • entropyFiltration W E := by
  intro E D h
  obtain ⟨hE, hD, ind⟩ := indepIff.1 h
  obtain ⟨E', hEImpl, algebraicIndependentNeZero⟩ := isRatLeSqrt Γ h.1
  have t : DependsOnIndATheory.LeadInlCarrier E D E' := ⟨hE, hD, (algebraicIndependentNeZero.elimInProof ind).2.mono (DependsOnIndATheory.submoduleInjectiveSubmodule E)
    (DependsOnIndATheory.dependsOnGt Prod.swap (pairVariables E' D)), (DependsOnIndATheory.indepInProof_13 algebraicIndependentNeZero).symm⟩
  have mvPolynomialDvdAeval : ∀ A : MixedSampleSpace → Γ, IsDeterminedBy (pairVariables D fun ω => A ω + D ω) (pairVariables D A) ∧
      IsDeterminedBy (pairVariables D A) (pairVariables D fun ω => A ω + D ω) := fun A =>
    ⟨DependsOnIndATheory.dependsOnGt (fun p : Γ × Γ => (p.1, p.2 + p.1)) (pairVariables D A), fun ω ω' e => by
      obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
      exact Prod.ext e₁ (add_right_cancel (e₂.trans (congrArg _ e₁.symm)))⟩
  have sum : (fun ω => E ω + D ω + E' ω) = fun ω => E ω + E' ω + D ω := funext fun _ => add_right_comm _ _ _
  rw [boxMidIdentityEq, boxMidIdentityEq (shiftProj W l y E), eIdentity_19 hy l t hEImpl, eIdentity_19 hy l (t.left Prod.fst) hEImpl, sum,
    projMonoEq (mvPolynomialDvdAeval E).1 (mvPolynomialDvdAeval E).2, leAntisymmSetoidBoundEq (mvPolynomialDvdAeval fun ω => E ω + E' ω).1 (mvPolynomialDvdAeval _).2]

end ArithmeticProofFramework.ResidueGeometry
