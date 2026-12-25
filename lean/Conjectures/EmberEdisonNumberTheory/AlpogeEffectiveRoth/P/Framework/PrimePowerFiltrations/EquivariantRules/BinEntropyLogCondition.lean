module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.EquivariantRules.ShiftProj
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.EquivariantRules.TacticTraceDivisibilityY

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0 ENNRealIsDenseTheory

variable {Γ Δ Θ Λ : Type}
theorem distBound_30 {K : Type} [Field K] {W : GaussianGeometry K} (Z : MixedSampleSpace → Γ) (x : W.M.F) {δ : ℝ}
    (h : ∀ g : mixedRenamingGroup, moveVar g Z = Z → dist (g • x) x ≤ δ) :
    dist x (projFixedByStabilizer Z x) ≤ δ := by
  have : IsIsometricSMul (adjoinLeSubmodule (Setoid.ker Z)) W.M.F := ⟨fun g => isometry_smul W.M.F g.1⟩
  obtain ⟨y, hy, hd⟩ := distLeR (G := adjoinLeSubmodule (Setoid.ker Z)) x δ fun g => h g.1 (setoidIff_2.2 g.2)
  have fix : IsFixedByStabilizer Z y := fun g hg => hy ⟨g, setoidIff_2.1 hg⟩
  exact (distBound_14 ((submoduleMatrixIsClosed Z).1.projIdentitySmul (submoduleMatrixIsClosed Z).2) x fix).trans (dist_comm x y ▸ hd)

namespace ShareDistSmulTheory
theorem vIdentity {g : mixedRenamingGroup} {Z : MixedSampleSpace → Γ} {V : MixedSampleSpace → Δ} (h : moveVar g Z = Z) (hV : IsDeterminedBy V Z) : moveVar g V = V :=
  funext fun ω => hV _ _ (congrFun h ω)
theorem zIdentity_7 (g : mixedRenamingGroup) (Z : MixedSampleSpace → Γ) : moveVar g (moveVar g⁻¹ Z) = Z :=
  funext fun ω => congrArg Z (g.1.apply_symm_apply ω)
theorem zIdentity_8 (g : mixedRenamingGroup) (Z : MixedSampleSpace → Γ) : moveVar g⁻¹ (moveVar g Z) = Z := zIdentity_7 g⁻¹ Z
theorem addIdentity_34 [Fintype Γ] [AddCommGroup Γ] {E f : MixedSampleSpace → Γ} {Z : MixedSampleSpace → Δ} (hE : IsUniformLocal E) (h : Indep E Z)
    (hf : IsDeterminedBy f Z) : ∃ g : mixedRenamingGroup, moveVar g E = (fun ω => E ω + f ω) ∧ moveVar g Z = Z := by
  obtain ⟨κ, hκ⟩ := detLogLeToSubring hf
  simpa only [Equiv.coe_addRight, ← hκ] using locIdentity_5 hE h fun z => Equiv.addRight (κ z)
theorem addIdentity_70 [Fintype Γ] [AddCommGroup Γ] {E₁ E₂ f₁ f₂ : MixedSampleSpace → Γ} {Z : MixedSampleSpace → Δ} (hE : IsUniformLocal (pairVariables E₁ E₂))
    (h : Indep (pairVariables E₁ E₂) Z) (h₁ : IsDeterminedBy f₁ Z) (h₂ : IsDeterminedBy f₂ Z) : ∃ g : mixedRenamingGroup,
      moveVar g E₁ = (fun ω => E₁ ω + f₁ ω) ∧ moveVar g E₂ = (fun ω => E₂ ω + f₂ ω) ∧ moveVar g Z = Z := by
  obtain ⟨g, hg, hZImpl⟩ := addIdentity_34 hE h (zInProof h₁ h₂)
  exact ⟨g, funext fun ω => congrArg Prod.fst (congrFun hg ω), funext fun ω => congrArg Prod.snd (congrFun hg ω), hZImpl⟩
theorem algebraicNumbersEqConj [Fintype Γ] {E E' : MixedSampleSpace → Γ} (h : IsUniformLocal E) (h' : IsUniformLocal E') : ∃ g : mixedRenamingGroup, moveVar g E = E' :=
  conj' h.1 h'.1 (bothInProof h h')
theorem addGt_2 [Fintype Γ] [AddCommGroup Γ] {E E' : MixedSampleSpace → Γ} (h : IsUniformLocal (pairVariables E E')) :
    IsUniformLocal fun ω => E ω + E' ω :=
  (shift (indepIff.1 h).1 (indepIff.1 h).2.2 (submoduleInjectiveSubmodule _)).1
theorem indepGt_2 {A : MixedSampleSpace → Γ} {B : MixedSampleSpace → Δ} {Z : MixedSampleSpace → Θ} (hAB : Indep A B) (h : Indep (pairVariables A B) Z) :
    Indep A (pairVariables B Z) :=
  indepInProof_2 (h.symm.elimInProof hAB).2 (zInProof (submoduleInjective_2 _ _) (submoduleInjective _ _))

variable {K : Type} [Field K] {W : GaussianGeometry K}
theorem eqvSmul [Fintype Γ] {x : (MixedSampleSpace → Γ) → W.M.F} (h : Eqv x) (c : ℝ≥0) : Eqv fun E => c • x E :=
  fun g E hE => by rw [smul_comm, h g E hE]
theorem submoduleMatrixGt {Z : MixedSampleSpace → Γ} {x y : W.M.F} (hx : IsFixedByStabilizer Z x) (hy : IsFixedByStabilizer Z y) : IsFixedByStabilizer Z (x ⊞₂ y) :=
  (submoduleMatrixIsClosed Z).1.box _ hx _ hy
theorem submoduleMatrix_7 {Z : MixedSampleSpace → Γ} {x : W.M.F} (hx : IsFixedByStabilizer Z x) (c : ℝ≥0) : IsFixedByStabilizer Z (c • x) := (submoduleMatrixIsClosed Z).1.smul c _ hx
theorem submoduleMatrix_11 (Z : MixedSampleSpace → Γ) (u : W.M.F) : IsFixedByStabilizer Z (projFixedByStabilizer Z u) := projMembership ((submoduleMatrixIsClosed Z).1.projIdentitySmul (submoduleMatrixIsClosed Z).2) u
theorem distBound_12 (Z : MixedSampleSpace → Γ) (u u' : W.M.F) : dist (projFixedByStabilizer Z u) (projFixedByStabilizer Z u') ≤ dist u u' := by
  simpa [projFixedByStabilizer] using (lipschitzWithProj ((submoduleMatrixIsClosed Z).1.projIdentitySmul (submoduleMatrixIsClosed Z).2)).dist_le_mul u u'
theorem distBound_16 (u u' : W.M.F) : radius (polynomialIff u) ≤ radius (polynomialIff u') + dist u u' := by
  have evalBoundInProof : dist (polynomialIff u) (polynomialIff u') ≤ dist u u' := by
    simpa [polynomialIff] using (lipschitzWithProj (isClosedInProof_2.1.projIdentitySmul isClosedInProof_2.2)).dist_le_mul u u'
  rw [radius, radius]
  linarith [dist_triangle (polynomialIff u) (polynomialIff u') 0]
theorem distBound_17 (x x' y : W.M.F) : dist (x ⊞₂ y) (x' ⊞₂ y) ≤ dist x x' := by simpa using distBound x y x' y
theorem distBound_18 (x y y' : W.M.F) : dist (x ⊞₂ y) (x ⊞₂ y') ≤ dist y y' := by simpa using distBound x y x y'
theorem spanLeCard (x y : W.M.F) : radius (x ⊞₂ y) ≤ radius x + radius y := by simpa [radius] using distBound x y 0 0
theorem distBound_57 {g : mixedRenamingGroup} {Z : MixedSampleSpace → Γ} (h : IsDeterminedBy (moveVar g Z) Z) (h' : IsDeterminedBy Z (moveVar g Z)) (u : W.M.F) :
    dist (g • projFixedByStabilizer Z u) (projFixedByStabilizer Z u) ≤ dist (g • u) u := by
  rw [locIdentity_3, projMonoEq h h']
  exact distBound_12 Z _ _
theorem eqvEq {Z : MixedSampleSpace → Γ} {V : MixedSampleSpace → Δ} {E : MixedSampleSpace → Θ} (h : Indep V Z) (hE : IsDeterminedBy E Z) {u : W.M.F}
    (hu : IsFixedByStabilizer (pairVariables V E) u) : projFixedByStabilizer Z u = projFixedByStabilizer E u := mvPolynomialNeAeval (eqOrNeIndep h hE) hE hu

section Order
variable [Fintype Γ]
theorem distIdentity_64 {x y : (MixedSampleSpace → Γ) → W.M.F} (hx : Eqv x) (hy : Eqv y) {E E' : MixedSampleSpace → Γ} (hE : IsUniformLocal E) (hEImpl : IsUniformLocal E') :
    dist (x E') (y E') = dist (x E) (y E) := by
  obtain ⟨g, rfl⟩ := algebraicNumbersEqConj hE hEImpl
  rw [← hx g E hE, ← hy g E hE, _root_.dist_smul]
variable [AddCommGroup Γ]
theorem sumInProof_3 {δ : ℝ} {x y : (MixedSampleSpace → Γ) → W.M.F} (hx : Eqv x) (hy : Eqv y) {E E' : MixedSampleSpace → Γ}
    (hE : IsUniformLocal (pairVariables E E')) (h : dist (x (fun ω => E ω + E' ω) ⊞₂ y E') (x E ⊞₂ y E') ≤ δ) : DistSubmoduleCondition δ x y := by
  intro E₁ E₁' hCoeffMemExpBound
  obtain ⟨g, hg⟩ := algebraicNumbersEqConj hE hCoeffMemExpBound
  obtain rfl : moveVar g E = E₁ := funext fun ω => congrArg Prod.fst (congrFun hg ω)
  obtain rfl : moveVar g E' = E₁' := funext fun ω => congrArg Prod.snd (congrFun hg ω)
  obtain ⟨u, u', -⟩ := indepIff.1 hE
  have sum : g • x (fun ω => E ω + E' ω) = x fun ω => moveVar g E ω + moveVar g E' ω := hx g _ (addGt_2 hE)
  rwa [← sum, ← hx g E u, ← hy g E' u', ← isometrySmulLipschitzWithEq, ← isometrySmulLipschitzWithEq, _root_.dist_smul]
theorem hEHi_2 {δ : ℝ} {x : (MixedSampleSpace → Γ) → W.M.F} (hx : Eqv x) {Z : MixedSampleSpace → Δ} {f : Δ → Γ} {y : W.M.F}
    (h : IndepDistCondition δ x Z f y) (g : mixedRenamingGroup) : IndepDistCondition δ x (moveVar g Z) f (g • y) := by
  intro E hE hi
  have hEImpl := hE.locInProof g⁻¹
  have hi' : Indep (moveVar g⁻¹ E) Z := zIdentity_8 g Z ▸ hi.locInProof g⁻¹
  have sum : g • x (fun ω => moveVar g⁻¹ E ω + f (Z ω)) = x fun ω => moveVar g (moveVar g⁻¹ E) ω + f (moveVar g Z ω) :=
    hx g _ (shift (f := f ∘ Z) hEImpl hi' fun _ _ e => congrArg f e).1
  have := h _ hEImpl hi'
  rwa [← _root_.dist_smul g, isometrySmulLipschitzWithEq, isometrySmulLipschitzWithEq, sum, hx g _ hEImpl, zIdentity_7] at this

variable [W.IsDense]
theorem distLeBinEntropy_2 {δ τ : ℝ} {x : (MixedSampleSpace → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0}
    (h : DistSubmoduleCondition δ x fun E => ϱ • entropyFiltration W E) {E E' : MixedSampleSpace → Γ} (hE : IsUniformLocal E) (hEImpl : IsUniformLocal E')
    (hτ : eventProbability (fun ω => E ω ≠ E' ω) ≤ τ) (h2 : τ ≤ 1 / 2) :
    dist (x E) (x E') ≤ 2 * δ + 4 * ϱ * √(Real.binEntropy τ + τ * Real.log (Fintype.card Γ)) := by
  have loc : Loc fun ω => E ω - E' ω := (hE.1.evalEqZero hEImpl.1).rootSharpMordellConjecture (by traceDivisibilityY)
  have binEntropyBound := binEntropyBound_2 loc 0
  simp only [sub_ne_zero] at binEntropyBound
  have h0 := valueNonneg_6 fun ω => E ω ≠ E' ω
  have mono : Real.binEntropy (eventProbability fun ω => E ω ≠ E' ω) ≤ Real.binEntropy τ :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨h0, by linarith⟩ ⟨h0.trans hτ, by linarith⟩ hτ
  refine (distLeAdd hx h hE hEImpl).trans ?_
  have := Real.log_natCast_nonneg (Fintype.card Γ)
  gcongr
  refine binEntropyBound.trans ?_
  gcongr
theorem logBound_37 {x : (MixedSampleSpace → Γ) → W.M.F} (hx : IsCenteredEquivariant x) (h : Le x (entropyFiltration W)) {E : MixedSampleSpace → Γ} (hE : IsUniformLocal E) :
    radius (x E) ≤ √(Real.log (Fintype.card Γ)) := by
  have := polynomialIffBound hx.eqv submoduleInProof_64 (valuationIffComap.1 h) hE
  rw [(matrixConditionIffPolynomialIff _).1 (hx.isCentered E hE), valueEqZero_8, add_zero, add_zero] at this
  rwa [← hE.H, ← radius_sq_entropyFiltration_eq_entropy (W := W) hE.1, Real.sqrt_sq (valueNonneg _)]
end Order

def BinEntropyLogCondition (Γ : Type) [Fintype Γ] (τ κ : ℝ) : Prop :=
  τ ≤ 1 / 2 ∧ 4 * √(Real.binEntropy τ + τ * Real.log (Fintype.card Γ)) ≤ κ

variable [W.IsDense]
theorem BinEntropyLogCondition.isOpenMemTarget [Fintype Γ] [AddCommGroup Γ] {τ κ δ : ℝ} (hF : BinEntropyLogCondition Γ τ κ) {x : (MixedSampleSpace → Γ) → W.M.F} (hx : Eqv x)
    {ϱ : ℝ≥0} (h : DistSubmoduleCondition δ x fun E => ϱ • entropyFiltration W E) {E E' : MixedSampleSpace → Γ} (hE : IsUniformLocal E) (hEImpl : IsUniformLocal E')
    (hτ : eventProbability (fun ω => E ω ≠ E' ω) ≤ τ) : dist (x E) (x E') ≤ 2 * δ + ϱ * κ := by
  refine (distLeBinEntropy_2 hx h hE hEImpl hτ hF.1).trans ?_
  rw [mul_comm 4, mul_assoc]
  gcongr
  exact hF.2
theorem BinEntropyLogCondition.distLeMul_2 [Fintype Γ] [AddCommGroup Γ] {τ κ : ℝ} (hF : BinEntropyLogCondition Γ τ κ) {x : (MixedSampleSpace → Γ) → W.M.F} (hx : Eqv x)
    {ϱ : ℝ≥0} (h : Le x fun E => ϱ • entropyFiltration W E) {E E' : MixedSampleSpace → Γ} (hE : IsUniformLocal E) (hEImpl : IsUniformLocal E')
    (hτ : eventProbability (fun ω => E ω ≠ E' ω) ≤ τ) : dist (x E) (x E') ≤ ϱ * κ := by
  simpa using hF.isOpenMemTarget hx (valuationIffComap.1 h) hE hEImpl hτ

theorem indepIndepGtEq {A : MixedSampleSpace → Γ} {B : MixedSampleSpace → Δ} {Z : MixedSampleSpace → Θ} (hAB : Indep A B) (h : Indep (pairVariables A B) Z)
    {a b c d : W.M.F} (sumLeMul : IsPolarToInvariants a) (fa : IsFixedByStabilizer A a) (nb : IsPolarToInvariants b) (fb : IsFixedByStabilizer B b) (traceEqZero : IsFixedByStabilizer Z c) (fd : IsFixedByStabilizer Z d) :
    (a ⊞₂ b) ⊞₂ (c ⊞₂ d) = (b ⊞₂ d) ⊞₂ (a ⊞₂ c) := by
  have iMemRules : Indep B (pairVariables A Z) := indepGt_2 hAB.symm (indepInProof_3 h (zInProof (submoduleInjective_2 _ _) (submoduleInjective _ _)))
  have specInProof : IsFixedByStabilizer (pairVariables A Z) a := fa.mono (submoduleInjective _ _)
  have up : ∀ {u : W.M.F}, IsFixedByStabilizer Z u → IsFixedByStabilizer (pairVariables A Z) u := fun hu => hu.mono (submoduleInjective_2 _ _)
  calc (a ⊞₂ b) ⊞₂ (c ⊞₂ d) = b ⊞₂ (a ⊞₂ (c ⊞₂ d)) := by
        rw [boxMidIdentityEq a b, (distIdentity_3 iMemRules nb fb specInProof (up (submoduleMatrixGt traceEqZero fd))).2]
    _ = b ⊞₂ (d ⊞₂ (a ⊞₂ c)) := by
        rw [(distIdentity_3 (indepInProof_3 h (submoduleInjective _ _)) sumLeMul fa traceEqZero fd).2, boxMidIdentityEq _ d]
    _ = (b ⊞₂ d) ⊞₂ (a ⊞₂ c) := (distIdentity_3 iMemRules nb fb (up fd) (submoduleMatrixGt specInProof (up traceEqZero))).2
theorem indepGtMonoEq {A : MixedSampleSpace → Γ} {B : MixedSampleSpace → Δ} {Z : MixedSampleSpace → Θ} {C : MixedSampleSpace → Λ} (hAB : Indep A B) (h : Indep (pairVariables A B) Z)
    (hC : IsDeterminedBy C Z) {a b u : W.M.F} (sumLeMul : IsPolarToInvariants a) (fa : IsFixedByStabilizer A a) (nb : IsPolarToInvariants b) (fb : IsFixedByStabilizer B b) (hu : IsFixedByStabilizer Z u) :
    projFixedByStabilizer (pairVariables A C) ((a ⊞₂ b) ⊞₂ u) = a ⊞₂ projFixedByStabilizer C u := by
  have iA := indepGt_2 hAB h
  rw [← (distIdentity_3 iA sumLeMul fa (fb.mono (submoduleInjective _ _)) (hu.mono (submoduleInjective_2 _ _))).2]
  exact boxMonoEq iA (indepInProof_3 h (submoduleInjective_2 _ _)) hC sumLeMul fa nb fb hu

end ShareDistSmulTheory
end ArithmeticProofFramework.ResidueGeometry
