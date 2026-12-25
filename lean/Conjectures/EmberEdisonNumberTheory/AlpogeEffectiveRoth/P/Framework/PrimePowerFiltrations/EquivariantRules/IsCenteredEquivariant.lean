module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.EquivariantRules.Subgroup

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0 DependsOnIndATheory
variable {K : Type} [Field K] {W : GaussianGeometry K} {Γ Δ Θ Γ' Δ' : Type}

def IndepDistCondition [Fintype Γ] [AddCommGroup Γ] (δ : ℝ) (x : (MixedSampleSpace → Γ) → W.M.F) (Z : MixedSampleSpace → Δ) (f : Δ → Γ)
    (y : W.M.F) : Prop :=
  ∀ E, IsUniformLocal E → Indep E Z → dist (x (fun ω => E ω + f (Z ω)) ⊞₂ y) (x E ⊞₂ y) ≤ δ
def DistSubmoduleCondition [Fintype Γ] [AddCommGroup Γ] (δ : ℝ) (x y : (MixedSampleSpace → Γ) → W.M.F) : Prop :=
  ∀ E E', IsUniformLocal (pairVariables E E') → dist (x (fun ω => E ω + E' ω) ⊞₂ y E') (x E ⊞₂ y E') ≤ δ
def Le [Fintype Γ] [AddCommGroup Γ] (x y : (MixedSampleSpace → Γ) → W.M.F) : Prop :=
  ∀ E E', IsUniformLocal (pairVariables E E') → x (fun ω => E ω + E' ω) ⊞₂ y E' = x E ⊞₂ y E'
structure IsCenteredEquivariant [Fintype Γ] (x : (MixedSampleSpace → Γ) → W.M.F) : Prop where
  eqv : Eqv x
  isCentered : ∀ E, IsUniformLocal E → IsPolarToInvariants (x E)

variable [W.IsDense]
private theorem matrixIdentity_167 {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} (h : Indep Z Z') {x y u : W.M.F} (hN : IsPolarToInvariants x) (hx : IsFixedByStabilizer Z x)
    (hy : IsFixedByStabilizer Z' y) (hu : IsFixedByStabilizer Z' u) : conePairing (x ⊞₂ y) u = conePairing y u := by
  have zero : IsPolarToInvariants (0 : W.M.F) := fun p _ => (matrixEqZero_2 p).le
  simpa using (distIdentity_2 h hN zero ((boxEqTop x).symm ▸ hN) hx (submoduleMatrixIsClosed Z).1.zero hy hu).2.1

private theorem distBound_273 {I I' : Finset MixedAlphabetIndex} (hd : Disjoint I I') {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ}
    (hZImpl : DependsOn Z (I : Set MixedAlphabetIndex)) (hZ' : DependsOn Z' (I' : Set MixedAlphabetIndex)) {x y u : W.M.F} (hx : RenamingDisjointCondition I x)
    (hy : RenamingDisjointCondition I' y) (hN : IsPolarToInvariants x) (hu : IsFixedByStabilizer (pairVariables Z Z') u) :
    dist x (projFixedByStabilizer Z x) - radius (polynomialIff y) ≤ dist (x ⊞₂ y) u := by
  have cc := (submoduleMatrixIsClosed (X := W.M.F) Z).1.projIdentitySmul (submoduleMatrixIsClosed Z).2
  have evalBoundInProof := (lipschitzWithProj ((isClosedInProof (X := W.M.F) I).1.projIdentitySmul (isClosedInProof I).2)).dist_le_mul (x ⊞₂ y) u
  change dist (projMatrix I _) (projMatrix I _) ≤ _ at evalBoundInProof
  rw [projMatrixEqPolynomialIff_2 hd hN hx hy, projMatrixIdentity hd hZImpl hZ' hu, NNReal.coe_one, one_mul] at evalBoundInProof
  have isOpenMemTarget : dist x (projFixedByStabilizer Z x) ≤ dist x (projFixedByStabilizer Z u) := distBound_14 cc x (projMembership cc u)
  have triImpl := dist_triangle x (x ⊞₂ polynomialIff y) (projFixedByStabilizer Z u)
  rw [distIdentity_4] at triImpl
  linarith

theorem distBound_140 {I I' : Finset MixedAlphabetIndex} (hd : Disjoint I I') {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} (hZImpl : DependsOn Z (I : Set MixedAlphabetIndex))
    (hZ' : DependsOn Z' (I' : Set MixedAlphabetIndex)) {x y : W.M.F} (hx : RenamingDisjointCondition I x) (hy : RenamingDisjointCondition I' y) (hN : IsPolarToInvariants x)
    (hN₀ : IsPolarToInvariants (projFixedByStabilizer Z x)) : dist (projFixedByStabilizer (pairVariables Z Z') (x ⊞₂ y)) (projFixedByStabilizer Z x ⊞₂ projFixedByStabilizer Z' y) ^ 2 ≤
      2 * dist x (projFixedByStabilizer Z x) * radius (polynomialIff (projFixedByStabilizer Z' y)) := by
  obtain ⟨cone, closed⟩ := submoduleMatrixIsClosed (X := W.M.F) (pairVariables Z Z')
  obtain ⟨fx, mvPolynomialBound_2, -⟩ := projIdentity (submoduleMatrixIsClosed Z).1 (submoduleMatrixIsClosed Z).2 x
  obtain ⟨xEqZero, subIsSymm, -⟩ := projIdentity (submoduleMatrixIsClosed Z').1 (submoduleMatrixIsClosed Z').2 y
  have pxImpl := powEqProj (submoduleMatrixIsClosed Z).1 (submoduleMatrixIsClosed Z).2 x
  change IsFixedByStabilizer Z (projFixedByStabilizer Z x) at fx
  change IsFixedByStabilizer Z' (projFixedByStabilizer Z' y) at xEqZero
  change conePairing x (projFixedByStabilizer Z x) = radius (projFixedByStabilizer Z x) ^ 2 at mvPolynomialBound_2
  change conePairing y (projFixedByStabilizer Z' y) = radius (projFixedByStabilizer Z' y) ^ 2 at subIsSymm
  change _ = radius (projFixedByStabilizer Z x) ^ 2 + dist x (projFixedByStabilizer Z x) ^ 2 at pxImpl
  generalize hx₀ : projFixedByStabilizer Z x = x₀ at *
  generalize hy₀ : projFixedByStabilizer Z' y = y₀ at *
  have hRenamingZIdentityIdentity := fx.renamingZIdentity hZImpl
  have subringInProof_81 := xEqZero.renamingZIdentity hZ'
  have step₁ : radius (projFixedByStabilizer (pairVariables Z Z') (x ⊞₂ y)) ≤ radius (projFixedByStabilizer (pairVariables Z Z') (x ⊞₂ y₀)) :=
    projBound cone closed fun u hu => hy₀ ▸ matrixBound_100 hd hZ' hN hx hy fun g J hg r hJImpl =>
      hu g (funext fun ω => Prod.ext (congrFun (Renaming.zIdentity_2 r hJImpl hZImpl) ω) (congrFun hg ω))
  have signIdentity := distBound_273 hd hZImpl hZ' hx subringInProof_81 hN (projMembership (cone.projIdentitySmul closed) (x ⊞₂ y₀))
  have pyImpl := powEqProj cone closed (x ⊞₂ y₀)
  rw [hx₀] at signIdentity
  rw [powEqMatrix, matrixEqZero_6 hd hN hx subringInProof_81] at pyImpl
  have step₂ : radius (projFixedByStabilizer (pairVariables Z Z') (x ⊞₂ y₀)) ^ 2 ≤
      radius x₀ ^ 2 + radius y₀ ^ 2 + 2 * dist x x₀ * radius (polynomialIff y₀) := by
    have a₀ : 0 ≤ dist x x₀ := dist_nonneg
    have b₀ := valueNonneg (polynomialIff y₀)
    have d₀ : 0 ≤ dist (x ⊞₂ y₀) (proj {y | IsFixedByStabilizer (pairVariables Z Z') y} (x ⊞₂ y₀)) := dist_nonneg
    rw [projFixedByStabilizer]
    rcases le_total (dist x x₀) (radius (polynomialIff y₀)) with h | h <;> nlinarith
  have hMatrixTop : radius x₀ ^ 2 + radius y₀ ^ 2 ≤ conePairing (x ⊞₂ y) (x₀ ⊞₂ y₀) := by
    have h₁ := matrixBound (x ⊞₂ y) x₀ y₀
    have h₂ := matrixBound x₀ x y
    have h₃ := matrixBound y₀ x y
    rw [matrixEqZero_6 hd hN₀ hRenamingZIdentityIdentity hy, matrixIdentity x₀, matrixIdentity x₀] at h₂
    rw [matrixIdentity y₀, matrixIdentity y₀, matrixIdentity y₀, matrixEqZero_6 hd hN hx subringInProof_81] at h₃
    linarith
  have mem : x₀ ⊞₂ y₀ ∈ {v : W.M.F | IsFixedByStabilizer (pairVariables Z Z') v} :=
    cone.box _ (fx.mono (submoduleInjective Z Z')) _ (xEqZero.mono (submoduleInjective_2 Z Z'))
  have isOpenMemTarget := (projIdentity cone closed (x ⊞₂ y)).2.2.2.2 _ mem
  rw [powEqMatrix, matrixEqZero_6 hd hN₀ hRenamingZIdentityIdentity subringInProof_81, dist_comm] at isOpenMemTarget
  have sq := pow_le_pow_left₀ (valueNonneg _) step₁ 2
  rw [projFixedByStabilizer] at sq ⊢
  linarith
theorem distBound_55 {Z₁ : MixedSampleSpace → Γ'} {Z₂ : MixedSampleSpace → Δ'} (h : Indep Z₁ Z₂) {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} (hZImpl : IsDeterminedBy Z Z₁)
    (hZ' : IsDeterminedBy Z' Z₂) {x y : W.M.F} (hx : IsFixedByStabilizer Z₁ x) (hy : IsFixedByStabilizer Z₂ y) (hN : IsPolarToInvariants x) (hN₀ : IsPolarToInvariants (projFixedByStabilizer Z x)) :
    dist (projFixedByStabilizer (pairVariables Z Z') (x ⊞₂ y)) (projFixedByStabilizer Z x ⊞₂ projFixedByStabilizer Z' y) ^ 2 ≤
      2 * dist x (projFixedByStabilizer Z x) * radius (polynomialIff (projFixedByStabilizer Z' y)) := by
  obtain ⟨g, I, I', hd, h₁, h₂⟩ := pairwiseGtDisjoint h
  have := distBound_140 hd (dependsOnInProof_6 h₁ (locInProof_14 hZImpl g)) (dependsOnInProof_6 h₂ (locInProof_14 hZ' g))
    ((hx.smul g).renamingZIdentity h₁) ((hy.smul g).renamingZIdentity h₂) (hN.g g) (locIdentity_3 g Z x ▸ hN₀.g g)
  rwa [← isometrySmulLipschitzWithEq, ← locIdentity_3, ← locIdentity_3, ← isometrySmulLipschitzWithEq, (polynomialIffIdentity g _).1, _root_.dist_smul g,
    show pairVariables (moveVar g Z) (moveVar g Z') = moveVar g (pairVariables Z Z') from rfl, ← locIdentity_3, _root_.dist_smul g] at this
omit [W.IsDense] in
private theorem uIdentity_4 {Z : MixedSampleSpace → Γ} {x : W.M.F} (h : IsFixedByStabilizer Z x) : projFixedByStabilizer Z x = x :=
  projEqX ((submoduleMatrixIsClosed Z).1.projIdentitySmul (submoduleMatrixIsClosed Z).2) h
theorem distBoundUIdentityEq {Z₁ : MixedSampleSpace → Γ} {Z₃ : MixedSampleSpace → Θ} {Z : MixedSampleSpace → Γ'} (h : Indep Z₁ Z₃) (hZImpl : IsDeterminedBy Z Z₃) {x₁ u : W.M.F}
    (n₁ : IsPolarToInvariants x₁) (f₁ : IsFixedByStabilizer Z₁ x₁) (hu : IsFixedByStabilizer Z₃ u) : projFixedByStabilizer (pairVariables Z₁ Z) (x₁ ⊞₂ u) = x₁ ⊞₂ projFixedByStabilizer Z u := by
  have := distBound_55 h (submoduleInjectiveSubmodule Z₁) hZImpl f₁ hu n₁ ((uIdentity_4 f₁).symm ▸ n₁)
  rw [uIdentity_4 f₁, dist_self, mul_zero, zero_mul] at this
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _)))
theorem projectionToBaseCongrMatrixEq {Z₂ : MixedSampleSpace → Δ} {Z₃ : MixedSampleSpace → Θ} {Z : MixedSampleSpace → Γ'} (h : Indep Z₂ Z₃) (hZImpl : IsDeterminedBy Z Z₃) {x₂ u : W.M.F}
    (n₂ : IsPolarToInvariants x₂) (f₂ : IsFixedByStabilizer Z₂ x₂) (hu : IsFixedByStabilizer Z₃ u) : projFixedByStabilizer Z (x₂ ⊞₂ u) = projFixedByStabilizer Z u :=
  projectionToBase_congr (submoduleMatrixIsClosed Z).1 (submoduleMatrixIsClosed Z).2 fun _ hvImpl => matrixIdentity_167 h n₂ f₂ hu (IsFixedByStabilizer.mono hvImpl hZImpl)
theorem boxMonoEq {Z₁ : MixedSampleSpace → Γ} {Z₂ : MixedSampleSpace → Δ} {Z₃ : MixedSampleSpace → Θ} {Z : MixedSampleSpace → Γ'} (h₁ : Indep Z₁ (pairVariables Z₂ Z₃)) (h₂ : Indep Z₂ Z₃)
    (hZImpl : IsDeterminedBy Z Z₃) {x₁ x₂ u : W.M.F} (n₁ : IsPolarToInvariants x₁) (f₁ : IsFixedByStabilizer Z₁ x₁) (n₂ : IsPolarToInvariants x₂) (f₂ : IsFixedByStabilizer Z₂ x₂)
    (hu : IsFixedByStabilizer Z₃ u) : projFixedByStabilizer (pairVariables Z₁ Z) (x₁ ⊞₂ (x₂ ⊞₂ u)) = x₁ ⊞₂ projFixedByStabilizer Z u := by
  rw [distBoundUIdentityEq h₁ (fun _ _ e => hZImpl _ _ (congrArg Prod.snd e)) n₁ f₁
    ((submoduleMatrixIsClosed _).1.box _ (f₂.mono (submoduleInjective Z₂ Z₃)) _ (hu.mono (submoduleInjective_2 Z₂ Z₃))), projectionToBaseCongrMatrixEq h₂ hZImpl n₂ f₂ hu]

variable [Fintype Γ] [AddCommGroup Γ]
omit [W.IsDense] in
theorem valuationIffComap {x y : (MixedSampleSpace → Γ) → W.M.F} : Le x y ↔ DistSubmoduleCondition 0 x y := by simp only [Le, DistSubmoduleCondition, dist_le_zero]
omit [W.IsDense] in
theorem iffHEIndepIff {δ : ℝ} {x y : (MixedSampleSpace → Γ) → W.M.F} : DistSubmoduleCondition δ x y ↔ ∀ E', IsUniformLocal E' → IndepDistCondition δ x E' id (y E') :=
  ⟨fun h E' hEImpl E hE hi => h E E' (indepIff.2 ⟨hE, hEImpl, hi⟩),
    fun h E E' hE => let ⟨a, b, c⟩ := indepIff.1 hE; h E' b E a c⟩
omit [W.IsDense] in
theorem hEHi {δ : ℝ} {x : (MixedSampleSpace → Γ) → W.M.F} (hx : Eqv x) {Z : MixedSampleSpace → Δ} {f : Δ → Γ} {y : W.M.F}
    (hy : IsFixedByStabilizer Z y) {E : MixedSampleSpace → Γ} (hE : IsUniformLocal E) (hi : Indep E Z)
    (h : dist (x (fun ω => E ω + f (Z ω)) ⊞₂ y) (x E ⊞₂ y) ≤ δ) : IndepDistCondition δ x Z f y := by
  intro E' hEImpl hi'
  obtain ⟨g, rfl, keep⟩ := DependsOnIndATheory.algebraicNumbersEqConj hE hEImpl hi hi'
  rw [← _root_.dist_smul g, isometrySmulLipschitzWithEq, isometrySmulLipschitzWithEq, hy g keep, hx g E hE, hx g _ (shift hE hi f).1] at h
  have existsMatrixFull : moveVar g (fun ω => E ω + f (Z ω)) = fun ω => moveVar g E ω + f (moveVar g Z ω) := rfl
  rwa [existsMatrixFull, keep] at h
omit [W.IsDense] in
theorem Le.smul {x y : (MixedSampleSpace → Γ) → W.M.F} (h : Le x y) (c : ℝ≥0) : Le (fun E => c • x E) fun E => c • y E :=
  fun E E' hE => by rw [← boxIdentity, ← boxIdentity, h E E' hE]
omit [W.IsDense] in
theorem submoduleInProof_68 : Le (entropyFiltration W : (MixedSampleSpace → Γ) → W.M.F) (entropyFiltration W) := fun E E' hE => by
  obtain ⟨u, -, ind⟩ := indepIff.1 hE
  rw [← (entropyFiltration_pair_and_orthogonal_of_indep ind).1, ← (entropyFiltration_pair_and_orthogonal_of_indep (shift u ind fun c => c).2).1]
  exact leAntisymmSetoidBoundEq (dependsOnGt (fun p : Γ × Γ => (p.1 + p.2, p.2)) (pairVariables E E')) fun ω ω' e => by
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    exact Prod.ext (add_right_cancel (e₁.trans (congrArg _ e₂.symm))) e₂
set_option linter.unusedSectionVars false in
omit [W.IsDense] in
theorem submoduleInProof_64 : IsCenteredEquivariant (entropyFiltration W : (MixedSampleSpace → Γ) → W.M.F) := ⟨eqvSubmodule, fun _ hE => matrixCondition hE.1⟩
set_option linter.unusedVariables false in
set_option linter.unusedSectionVars false in
theorem Le.valuationLeSize {x y : (MixedSampleSpace → Γ) → W.M.F} (hx : Eqv x) (hy : Eqv y) (h : Le x y) (m : ℕ) {E E' : MixedSampleSpace → Γ}
    (hE : IsUniformLocal (pairVariables E E')) : x (fun ω => E ω + m • E' ω) ⊞₂ y E' = x E ⊞₂ y E' := by
  obtain ⟨u, u', ind⟩ := indepIff.1 hE
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨v, algebraicIndependentNeZero⟩ := shift u ind (m • ·)
    simp only [succ_nsmul, ← add_assoc]
    exact (h _ E' (indepIff.2 ⟨v, u', algebraicIndependentNeZero⟩)).trans ih
theorem IndepDistCondition.box {δ : ℝ} {x : (MixedSampleSpace → Γ) → W.M.F} (hx : IsCenteredEquivariant x) {Z : MixedSampleSpace → Δ} {f : Δ → Γ} {y y' : W.M.F}
    (hy : IsFixedByStabilizer Z y) (hy' : IsFixedByStabilizer Z y') (h : IndepDistCondition δ x Z f y) : IndepDistCondition δ x Z f (y ⊞₂ y') := by
  intro E hE hi
  obtain ⟨v, ind⟩ := shift hE hi f
  rw [(distIdentity_3 hi (hx.isCentered E hE) (hx.eqv.aevalEqU hE) hy hy').2,
    (distIdentity_3 ind (hx.isCentered _ v) (hx.eqv.aevalEqU v) hy hy').2]
  exact (distBound _ _ _ _).trans (by rw [dist_self, add_zero]; exact h E hE hi)
set_option linter.unusedVariables false in
set_option linter.unusedSectionVars false in
theorem Le.existsAddOfLeAddIdentityGt {x : (MixedSampleSpace → Γ) → W.M.F} (hx : Eqv x) {ϱ realInProof_38 : ℝ≥0} (h : Le x fun E => ϱ • entropyFiltration W E) (hLamBound_3 : ϱ ≤ realInProof_38) :
    Le x fun E => realInProof_38 • entropyFiltration W E := fun E E' hE => by
  obtain ⟨c, rfl⟩ := exists_add_of_le hLamBound_3
  rw [← addIdentity_28, ← addIdentity_28, h E E' hE]
theorem matrixNonneg {x : (MixedSampleSpace → Γ) → W.M.F} (hx : IsCenteredEquivariant x) (hf : Le x x) {E : MixedSampleSpace → Γ} (hE : IsUniformLocal E) {u : W.M.F}
    (hu : SubmoduleMatrixSubmoduleSize u) : 0 ≤ conePairing (x E) u := by
  obtain ⟨I, hI⟩ := hu
  obtain ⟨D, hD, ind⟩ := isRatLeSqrt Γ (hE.1.evalEqZero (submoduleSize_4 I).1)
  obtain ⟨v, algebraicIndependentNeZero⟩ := shift hD ind Prod.fst
  have primeInProof := hI.mono (submoduleInjective_2 E (submoduleSize I))
  have sum : (fun ω => D ω + E ω) = fun ω => E ω + D ω := funext fun _ => add_comm _ _
  have flat := hf E D (indepIff.2 ⟨hE, hD, (indepInProof_14 ind).symm⟩)
  have low := matrixBound u (x fun ω => D ω + E ω) (x D)
  rw [matrixIdentity u, matrixIdentity u, matrixIdentity u, matrixEqZero_3 algebraicIndependentNeZero (hx.isCentered _ v) (hx.eqv.aevalEqU v) primeInProof,
    matrixEqZero_3 ind (hx.isCentered _ hD) (hx.eqv.aevalEqU hD) primeInProof, sum, flat, boxMidIdentityEq,
    matrixIdentity_167 ind (hx.isCentered _ hD) (hx.eqv.aevalEqU hD) ((hx.eqv.aevalEqU hE).mono (submoduleInjective E _)) primeInProof] at low
  simpa using low

omit [W.IsDense] [Fintype Γ] [AddCommGroup Γ] in
private theorem submoduleMatrix_122 {Z : MixedSampleSpace → Δ} (hZImpl : Loc Z) (ϱ : ℝ≥0) : IsFixedByStabilizer Z (ϱ • entropyFiltration W Z) :=
  (submoduleMatrixIsClosed Z).1.smul ϱ _ (submoduleMatrix_3 hZImpl)
omit [Fintype Γ] [AddCommGroup Γ] in
private theorem matrixConditionSmulEq {D : MixedSampleSpace → Γ} {T : MixedSampleSpace → Θ} {Z : MixedSampleSpace → Δ} (h : Indep D T) (hZImpl : IsDeterminedBy Z T) {a : W.M.F}
    (ha : IsFixedByStabilizer T a) (ϱ : ℝ≥0) : a ⊞₂ ϱ • entropyFiltration W (pairVariables D Z) = (a ⊞₂ ϱ • entropyFiltration W D) ⊞₂ ϱ • entropyFiltration W Z ∧
      a ⊞₂ ϱ • entropyFiltration W (pairVariables D Z) = ϱ • entropyFiltration W D ⊞₂ (a ⊞₂ ϱ • entropyFiltration W Z) := by
  have n := (matrixCondition (W := W) h.1).smul ϱ
  have subringInProof_8 := (submoduleMatrix_122 (W := W) (h.2.1.rootSharpMordellConjecture hZImpl) ϱ).mono hZImpl
  have e₁ := (distIdentity_3 h n (submoduleMatrix_122 h.1 ϱ) ha subringInProof_8).2
  have e₂ := (distIdentity_3 h n (submoduleMatrix_122 h.1 ϱ) subringInProof_8 ha).2
  rw [← boxIdentity, ← (entropyFiltration_pair_and_orthogonal_of_indep (h.mono (submoduleInjectiveSubmodule D) hZImpl)).1, boxMidIdentityEq _ a, boxMidIdentityEq _ a] at e₂
  exact ⟨by rw [← e₂, e₁, boxMidIdentityEq _ a], e₂.symm⟩
private theorem distBound_263 {δ : ℝ} {x : (MixedSampleSpace → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0}
    (h : DistSubmoduleCondition δ x fun E => ϱ • entropyFiltration W E) {A D : MixedSampleSpace → Γ} {Z : MixedSampleSpace → Δ} (t : LeadInlCarrier A D Z) :
    dist (x (fun ω => A ω + D ω) ⊞₂ ϱ • entropyFiltration W (pairVariables D Z)) (x A ⊞₂ ϱ • entropyFiltration W (pairVariables D Z)) ≤ δ := by
  have t' := t.left Prod.fst
  rw [(matrixConditionSmulEq t.indepInProof_8 (submoduleInjective_2 _ Z) ((hx.aevalEqU t.indAInProof).mono (submoduleInjective _ Z)) ϱ).1,
    (matrixConditionSmulEq t'.indepInProof_8 (submoduleInjective_2 _ Z) ((hx.aevalEqU t'.indAInProof).mono (submoduleInjective _ Z)) ϱ).1]
  exact (distBound _ _ _ _).trans (by rw [dist_self, add_zero]; exact h A D t.valuationIdentity_2)
theorem distBoundMove {δ : ℝ} {x : (MixedSampleSpace → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0} (h : DistSubmoduleCondition δ x fun E => ϱ • entropyFiltration W E)
    {Z : MixedSampleSpace → Δ} (hZImpl : Loc Z) (κ : Δ → Γ) : IndepDistCondition (2 * δ) x Z κ (ϱ • entropyFiltration W Z) := by
  intro E hE hi
  obtain ⟨D, t⟩ := qEqZero hE hi
  have hIndepIdentity_93 := distBound_263 hx h t
  have move₂ := distBound_263 hx h ((t.left fun p => κ p.2).right fun z => -κ z)
  have statement_eq_proof_type : entropyFiltration W (pairVariables (fun ω => D ω + -κ (Z ω)) Z) = entropyFiltration W (pairVariables D Z) :=
    leAntisymmSetoidBoundEq (dependsOnGt (fun p : Γ × Δ => (p.1 + -κ p.2, p.2)) (pairVariables D Z)) fun ω ω' e => by
      obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
      exact Prod.ext (add_right_cancel (e₁.trans (congrArg (fun z => D ω' + -κ z) e₂.symm))) e₂
  have sum : (fun ω => E ω + κ (Z ω) + (D ω + -κ (Z ω))) = fun ω => E ω + D ω := funext fun _ => by abel
  rw [statement_eq_proof_type, sum] at move₂
  have f₁ : IsFixedByStabilizer (pairVariables E Z) (x fun ω => E ω + κ (Z ω)) :=
    (hx.aevalEqU (shift hE hi κ).1).mono (dependsOnGt (fun p : Γ × Δ => p.1 + κ p.2) (pairVariables E Z))
  have f₂ : IsFixedByStabilizer (pairVariables E Z) (x E) := (hx.aevalEqU hE).mono (submoduleInjective E Z)
  have subringInProof_8 := (submoduleMatrix_122 (W := W) hZImpl ϱ).mono (submoduleInjective_2 E Z)
  rw [← (distIdentity_3 t.indepInProof_8 ((matrixCondition t.indAInProof_2.1).smul ϱ) (submoduleMatrix_122 t.indAInProof_2.1 ϱ)
      ((submoduleMatrixIsClosed _).1.box _ f₁ _ subringInProof_8) ((submoduleMatrixIsClosed _).1.box _ f₂ _ subringInProof_8)).1,
    ← (matrixConditionSmulEq t.indepInProof_8 (submoduleInjective_2 E Z) f₁ ϱ).2, ← (matrixConditionSmulEq t.indepInProof_8 (submoduleInjective_2 E Z) f₂ ϱ).2]
  exact (dist_triangle_left _ _ _).trans (by linarith)
theorem addIdentity_10 {x : (MixedSampleSpace → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0} (h : Le x fun E => ϱ • entropyFiltration W E) {E : MixedSampleSpace → Γ}
    {Z : MixedSampleSpace → Δ} (hE : IsUniformLocal E) (hi : Indep E Z) (κ : Δ → Γ) :
    x (fun ω => E ω + κ (Z ω)) ⊞₂ ϱ • entropyFiltration W Z = x E ⊞₂ ϱ • entropyFiltration W Z :=
  dist_le_zero.1 ((distBoundMove hx (valuationIffComap.1 h) hi.2.1 κ E hE hi).trans_eq (mul_zero 2))

omit [AddCommGroup Γ] in
private theorem monoSubmoduleInjectiveEq {x y : (MixedSampleSpace → Γ) → W.M.F} (hx : Eqv x) (hy : IsCenteredEquivariant y) {A D : MixedSampleSpace → Γ} {Z : MixedSampleSpace → Δ}
    {z : W.M.F} (hz : IsFixedByStabilizer Z z) (t : LeadInlCarrier A D Z) :
    y D ⊞₂ (x A ⊞₂ z) = (x A ⊞₂ y D) ⊞₂ z ∧ y D ⊞₂ (x A ⊞₂ z) = (y D ⊞₂ z) ⊞₂ x A := by
  have fx := (hx.aevalEqU t.indAInProof).mono (submoduleInjective A Z)
  have subringInProof_8 := hz.mono (submoduleInjective_2 A Z)
  have n := hy.isCentered D t.indAInProof_2
  have xEqZero := hy.eqv.aevalEqU t.indAInProof_2
  exact ⟨by rw [(distIdentity_3 t.indepInProof_8 n xEqZero fx subringInProof_8).2, boxMidIdentityEq (y D)],
    by rw [boxMidIdentityEq (x A), (distIdentity_3 t.indepInProof_8 n xEqZero subringInProof_8 fx).2]⟩
set_option linter.unusedVariables false in
theorem subringInProof_7 {x y : (MixedSampleSpace → Γ) → W.M.F} (hx : Eqv x) (hy : IsCenteredEquivariant y) (h : Le x y) {Z : MixedSampleSpace → Δ} (hZImpl : Loc Z) {f : Δ → Γ}
    {z : W.M.F} (hz : IsFixedByStabilizer Z z) (h' : IndepDistCondition 0 y Z f z) : IndepDistCondition 0 x Z f z := by
  have hIndepIdentity_93 : ∀ {A D : MixedSampleSpace → Γ}, LeadInlCarrier A D Z →
      y D ⊞₂ (x (fun ω => A ω + D ω) ⊞₂ z) = y D ⊞₂ (x A ⊞₂ z) := fun t => by
    rw [(monoSubmoduleInjectiveEq hx hy hz t).1, (monoSubmoduleInjectiveEq hx hy hz (t.left Prod.fst)).1, h _ _ t.valuationIdentity_2]
  have move₂ : ∀ {A D : MixedSampleSpace → Γ}, LeadInlCarrier A D Z →
      y (fun ω => D ω + f (Z ω)) ⊞₂ (x A ⊞₂ z) = y D ⊞₂ (x A ⊞₂ z) := fun t => by
    rw [(monoSubmoduleInjectiveEq hx hy hz t).2, (monoSubmoduleInjectiveEq hx hy hz (t.right f)).2, dist_le_zero.1 (h' _ t.indAInProof_2 t.valueEqZero_69)]
  intro E hE hi
  obtain ⟨D, t⟩ := qEqZero hE hi
  have sum : (fun ω => E ω + f (Z ω) + D ω) = fun ω => E ω + (D ω + f (Z ω)) := funext fun _ => by abel
  have comm : y D ⊞₂ (x (fun ω => E ω + f (Z ω)) ⊞₂ z) = y D ⊞₂ (x E ⊞₂ z) := by
    rw [← hIndepIdentity_93 (t.left fun p => f p.2), ← move₂ ((t.left fun p => f p.2).left Prod.fst), sum,
      hIndepIdentity_93 (t.right f), move₂ t]
  have f₁ : IsFixedByStabilizer (pairVariables E Z) (x fun ω => E ω + f (Z ω)) :=
    (hx.aevalEqU (shift hE hi f).1).mono (dependsOnGt (fun p : Γ × Δ => p.1 + f p.2) (pairVariables E Z))
  have subringInProof_8 := hz.mono (submoduleInjective_2 E Z)
  rw [← (distIdentity_3 t.indepInProof_8 (hy.isCentered D t.indAInProof_2) (hy.eqv.aevalEqU t.indAInProof_2) ((submoduleMatrixIsClosed _).1.box _ f₁ _ subringInProof_8)
    ((submoduleMatrixIsClosed _).1.box _ ((hx.aevalEqU hE).mono (submoduleInjective E Z)) _ subringInProof_8)).1, comm, dist_self]
theorem Le.trans {x y z : (MixedSampleSpace → Γ) → W.M.F} (hx : Eqv x) (hy : IsCenteredEquivariant y) (hz : Eqv z) (h : Le x y) (h' : Le y z) :
    Le x z := valuationIffComap.2 (iffHEIndepIff.2 fun E hE => subringInProof_7 hx hy h hE.1 (hz.aevalEqU hE) (iffHEIndepIff.1 (valuationIffComap.1 h') E hE))

omit [W.IsDense] in
private theorem distLeMul_100 {D V : MixedSampleSpace → Γ} (hD : IsUniformLocal D) (hV : Loc V) (hD' : IsUniformLocal fun ω => D ω + V ω) :
    dist (entropyFiltration W fun ω => D ω + V ω) (entropyFiltration W D) ≤ 2 * √(H V) := by
  have valuationLtOne_7 : H (pairVariables (fun ω => D ω + V ω) D) ≤ H D + H V :=
    (logIdentityCardBoundLe (hD.1.evalEqZero hV) (dependsOnGt (fun p : Γ × Γ => (p.1 + p.2, p.1)) (pairVariables D V))).trans (addBound_24 hD.1 hV)
  have statement_eq_proof_type : H (fun ω => D ω + V ω) = H D := hD'.H.trans hD.H.symm
  have root : √(H (pairVariables (fun ω => D ω + V ω) D) - H D) ≤ √(H V) := Real.sqrt_le_sqrt (by linarith)
  have := dist_entropyFiltration_le_sqrt_condEntropy_add (W := W) hD'.1 hD.1
  rw [statement_eq_proof_type] at this
  linarith
theorem distLeAdd {δ : ℝ} {x : (MixedSampleSpace → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0} (h : DistSubmoduleCondition δ x fun E => ϱ • entropyFiltration W E)
    {E₁ E₂ : MixedSampleSpace → Γ} (h₁ : IsUniformLocal E₁) (h₂ : IsUniformLocal E₂) :
    dist (x E₁) (x E₂) ≤ 2 * δ + 4 * ϱ * √(H fun ω => E₁ ω - E₂ ω) := by
  obtain ⟨D, hD, ind⟩ := isRatLeSqrt Γ (h₁.1.evalEqZero h₂.1)
  obtain ⟨hD', algebraicIndependentNeZero⟩ := shift hD ind fun p => p.1 - p.2
  have isOpenMemTarget := distLeMul_100 (W := W) hD ((h₁.1.evalEqZero h₂.1).comp fun p => p.1 - p.2) hD'
  have hIndepIdentity_93 := h E₁ D (indepIff.2 ⟨h₁, hD, (indepInProof_14 ind).symm⟩)
  have move₂ := h E₂ _ (indepIff.2 ⟨h₂, hD', (indepInProof_13 algebraicIndependentNeZero).symm⟩)
  have sum : (fun ω => E₂ ω + (D ω + (E₁ ω - E₂ ω))) = fun ω => E₁ ω + D ω := funext fun _ => by abel
  have swap : ∀ a : W.M.F, dist (a ⊞₂ ϱ • entropyFiltration W fun ω => D ω + (E₁ ω - E₂ ω)) (a ⊞₂ ϱ • entropyFiltration W D) ≤
      ϱ * (2 * √(H fun ω => E₁ ω - E₂ ω)) := fun a =>
    (distBound _ _ _ _).trans (by
      rw [dist_self, zero_add, RadialMetricAction.distIdentity]
      exact mul_le_mul_of_nonneg_left isOpenMemTarget ϱ.2)
  have cancel := (distIdentity_3 ind ((matrixCondition (W := W) hD.1).smul ϱ) (submoduleMatrix_122 hD.1 ϱ)
    ((hx.aevalEqU h₁).mono (submoduleInjective E₁ E₂)) ((hx.aevalEqU h₂).mono (submoduleInjective_2 E₁ E₂))).1
  rw [sum] at move₂
  rw [← cancel, boxMidIdentityEq _ (x E₁), boxMidIdentityEq _ (x E₂)]
  have hDistTriangleLeftIdentity := dist_triangle_left (x E₁ ⊞₂ ϱ • entropyFiltration W D) (x E₂ ⊞₂ ϱ • entropyFiltration W D)
    (x (fun ω => E₁ ω + D ω) ⊞₂ ϱ • entropyFiltration W D)
  have hAddIdentity_207 := dist_triangle4 (x (fun ω => E₁ ω + D ω) ⊞₂ ϱ • entropyFiltration W D)
    (x (fun ω => E₁ ω + D ω) ⊞₂ ϱ • entropyFiltration W fun ω => D ω + (E₁ ω - E₂ ω))
    (x E₂ ⊞₂ ϱ • entropyFiltration W fun ω => D ω + (E₁ ω - E₂ ω)) (x E₂ ⊞₂ ϱ • entropyFiltration W D)
  have hDistCommIdentity_2 := (dist_comm _ _).trans_le (swap (x fun ω => E₁ ω + D ω))
  have swap₂ := swap (x E₂)
  linarith
theorem powLeMatrix {δ : ℝ} {q : (MixedSampleSpace → Γ) → W.M.F} (hq : IsCenteredEquivariant q) {ϱ : ℝ≥0} (h : Le q fun E => ϱ • entropyFiltration W E) {Z : MixedSampleSpace → Δ}
    (hZImpl : Loc Z) {f : Δ → Γ} (hf : IsUniformLocal (f ∘ Z)) {y : W.M.F} (hy : IsFixedByStabilizer Z y) (h' : IndepDistCondition δ q Z f y) :
    radius (q (f ∘ Z)) ^ 2 - δ * radius (q (f ∘ Z)) ≤ conePairing (q (f ∘ Z)) y := by
  obtain ⟨E, hE, ind⟩ := isRatLeSqrt Γ hZImpl
  obtain ⟨hS, algebraicIndependentNeZero⟩ := shift hE ind f
  obtain ⟨B, hB, hB'⟩ := hE.rangeIdentity ind
  have algebraMapIdentity_5 : IsFixedByStabilizer Z (q (f ∘ Z)) := (hq.eqv.aevalEqU hf).mono (dependsOnGt f Z)
  have flat := h (f ∘ Z) E (indepIff.2 ⟨hf, hE, (ind.mono (submoduleInjectiveSubmodule E) (dependsOnGt f Z)).symm⟩)
  have sum : (fun ω => (f ∘ Z) ω + E ω) = fun ω => E ω + f (Z ω) := funext fun _ => add_comm _ _
  rw [sum] at flat
  beta_reduce at flat
  generalize hs : q (fun ω => E ω + f (Z ω)) = s at flat
  have norm : radius s = radius (q (f ∘ Z)) := hs ▸ conjHEEq hq.eqv hS hf
  have low := matrixBound s s y
  have supportIdentity : conePairing s y = 0 := hs ▸ matrixEqZero_3 algebraicIndependentNeZero (hq.isCentered _ hS) (hq.eqv.aevalEqU hS) hy
  have evalBoundInProof := (matrixLeDist s (s ⊞₂ y) (q E ⊞₂ y)).trans
    (mul_le_mul_of_nonneg_left (hs ▸ h' E hE ind) (valueNonneg s))
  rw [matrixEqPow, supportIdentity, norm] at low
  rw [norm] at evalBoundInProof
  have up := matrixBound (q E ⊞₂ y) s (ϱ • entropyFiltration W E)
  have off : ∀ v : W.M.F, IsFixedByStabilizer Z v → IdealIndRenameBindData (B.top W) (B.existsCharZeroIsAlgClosed W) v := fun v hvImpl =>
    (B.topInProof.sEqStep v).1 (FamElimInrDepNilData.lamInProof_4 (hvImpl.existsMvPolynomialAeval hB'))
  have comapBoundZeroLeOneLe : IdealIndRenameBindData (B.top W) (B.existsCharZeroIsAlgClosed W) (q E ⊞₂ y) :=
    IdealIndRenameBindData.box B.topInProof ((B.topInProof.sEqStep _).1 (FamElimInrDepNilData.topInProof_3 ((hq.eqv.aevalEqU hE).on hB.ge))) (off y hy)
  rw [flat, ← hB.top, IdealIndRenameBindData.matrixBound (valueEqZero_12 B.topInProof ϱ) ((off _ algebraMapIdentity_5).stepCondition ϱ) (comapBoundZeroLeOneLe.stepCondition ϱ),
    matrixIdentity_167 ind (hq.isCentered E hE) (hq.eqv.aevalEqU hE) hy algebraMapIdentity_5, matrixIdentity _ s, matrixIdentity y] at up
  linarith
theorem polynomialIffBound {δ : ℝ} {y q : (MixedSampleSpace → Γ) → W.M.F} (hy : Eqv y) (hq : IsCenteredEquivariant q) (h : DistSubmoduleCondition δ y q) {E : MixedSampleSpace → Γ} (hE : IsUniformLocal E) :
    radius (y E) ≤ radius (q E) + radius (polynomialIff (y E)) + δ := by
  obtain ⟨E', hEImpl, ind⟩ := isRatLeSqrt Γ hE.1
  obtain ⟨hS, algebraicIndependentGt_7⟩ := shift hE ind.symm fun c => c
  have hIndepEqBy_8 : Indep E fun ω => E ω + E' ω := by
    simpa only [add_comm] using (shift hEImpl ind fun c => c).2.symm
  have n := hq.isCentered E' hEImpl
  have algebraMapIdentity_5 := hq.eqv.aevalEqU hEImpl
  have mvPolynomialNeAeval : ∀ v : W.M.F, IsFixedByStabilizer (fun ω => E ω + E' ω) v → IsRenamingInvariant (projFixedByStabilizer E v) := fun v hvImpl => by
    rw [polynomialIffIdentity_4 hIndepEqBy_8 hvImpl]
    exact fun g => (polynomialIffIdentity g v).2
  have key := starIdentity isClosedInProof_2.1 isClosedInProof_2.2 (submoduleMatrixIsClosed E).1 (submoduleMatrixIsClosed E).2 (submoduleMatrixIsClosed fun ω => E ω + E' ω).1
    (submoduleMatrixIsClosed _).2 mvPolynomialNeAeval (q E' ⊞₂ y E)
  change radius (projFixedByStabilizer E _) ^ 2 + radius (projFixedByStabilizer _ _) ^ 2 ≤ _ + radius (polynomialIff _) ^ 2 at key
  rw [projectionToBaseCongrMatrixEq ind (submoduleInjectiveSubmodule E) n algebraMapIdentity_5 (hy.aevalEqU hE), uIdentity_4 (hy.aevalEqU hE), (polynomialIffMatrixCondition ind n algebraMapIdentity_5 (hy.aevalEqU hE)).1,
    powEqMatrix, matrixEqZero_3 ind n algebraMapIdentity_5 (hy.aevalEqU hE), conjHEEq hq.eqv hEImpl hE] at key
  have evalBoundInProof := (lipschitzWithProj ((submoduleMatrixIsClosed (X := W.M.F) fun ω => E ω + E' ω).1.projIdentitySmul (submoduleMatrixIsClosed _).2)).dist_le_mul
    (q E' ⊞₂ y fun ω => E ω + E' ω) (q E' ⊞₂ y E)
  change dist (projFixedByStabilizer _ _) (projFixedByStabilizer _ _) ≤ _ at evalBoundInProof
  have isOpenMemTarget := h E E' (indepIff.2 ⟨hE, hEImpl, ind.symm⟩)
  rw [boxMidIdentityEq _ (q E'), boxMidIdentityEq _ (q E')] at isOpenMemTarget
  rw [projectionToBaseCongrMatrixEq algebraicIndependentGt_7.symm (submoduleInjectiveSubmodule _) n algebraMapIdentity_5 (hy.aevalEqU hS), uIdentity_4 (hy.aevalEqU hS), NNReal.coe_one, one_mul] at evalBoundInProof
  have triImpl := dist_triangle (y fun ω => E ω + E' ω) (projFixedByStabilizer (fun ω => E ω + E' ω) (q E' ⊞₂ y E)) 0
  have statement_eq_proof_type := conjHEEq hy hS hE
  have short : radius (projFixedByStabilizer (fun ω => E ω + E' ω) (q E' ⊞₂ y E)) ≤ radius (q E) + radius (polynomialIff (y E)) :=
    abs_le_of_sq_le_sq' (by nlinarith [mul_nonneg (valueNonneg (q E)) (valueNonneg (polynomialIff (y E)))])
      (add_nonneg (valueNonneg _) (valueNonneg _)) |>.2
  change radius _ ≤ _ + radius _ at triImpl
  linarith

end ArithmeticProofFramework.ResidueGeometry
