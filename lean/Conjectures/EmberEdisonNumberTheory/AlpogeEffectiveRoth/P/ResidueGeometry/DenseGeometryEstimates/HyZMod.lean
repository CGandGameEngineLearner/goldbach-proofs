import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.DenseGeometryEstimates.PrimeNeZeroCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.DropMaps

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.DenseGeometryEstimates
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ShareDistSmulTheory RadialMetricAction ENNRealIsDenseTheory

namespace PrimeNeZeroCondition_42

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} {j : ℕ} {l θ R : ℝ≥0} {t π : ℝ}
  {x q y y₄ : PrimePowerFiltrationRule W (j + 1)} {x' y' : PrimePowerFiltrationRule W j}

omit [NeZero p] in
theorem eqvEqAdd (θ : ℝ≥0) (y : PrimePowerFiltrationRule W (j + 1)) (y' : PrimePowerFiltrationRule W j) (E₁ E₂ : MixedSampleSpace → ZMod (p ^ (j + 1))) :
    eqvInProof_7 θ y y' (isHomogeneousMemAlgebraMap E₁ E₂ 6) E₂ = isDenseSubmodule θ fun v => y (isHomogeneousMemAlgebraMap E₁ E₂ (toNNRealSubmodule v)) ⊞₂ y'.up (j + 1) E₂ := by
  unfold eqvInProof_7
  apply congrArg (isDenseSubmodule θ)
  funext v
  have he : isHomogeneousMemAlgebraMap (isHomogeneousMemAlgebraMap E₁ E₂ 6)
      E₂ ((toNNRealSubmodule v : ℤ) - 6) =
        isHomogeneousMemAlgebraMap E₁ E₂ (toNNRealSubmodule v) := by
    funext ω
    simp only [isHomogeneousMemAlgebraMap]
    push_cast
    ring
  rw [he]

theorem eqvInProof_11 {z : PrimePowerFiltrationRule W j} (hz : Eqv z) : Eqv (z.up (j + 1)) := hz.comp (polynomialIdentityZMod (Nat.le_succ j))

theorem submoduleMatrix_89 (hy : Eqv y) (hy' : Eqv y') {E₁ E₂ : MixedSampleSpace → ZMod (p ^ (j + 1))} (hE : IsUniformLocal (pairVariables E₁ E₂)) (v : ℤ) :
    IsFixedByStabilizer (pairVariables E₁ E₂) (y (isHomogeneousMemAlgebraMap E₁ E₂ v) ⊞₂ y'.up (j + 1) E₂) :=
  submoduleMatrixGt ((hy.aevalEqU (indepIff.1 (shiftZMod hE v)).1).mono (shiftZMod_2 (submoduleInjective _ _) (submoduleInjective_2 _ _) v))
    (((eqvInProof_11 hy').aevalEqU (indepIff.1 hE).2.1).mono (submoduleInjective_2 _ _))

variable [W.IsDense]

theorem supportMonomialLeDist_4 (hd : EqvReflSubmoduleIndepSourceData l θ R t x x' q) (hy : Eqv y) (hy' : Eqv y')
    {A₁ A₂ E₁ E₂ : MixedSampleSpace → ZMod (p ^ (j + 1))} (hA : IsUniformLocal (pairVariables A₁ A₂)) (hE : IsUniformLocal (pairVariables E₁ E₂))
    (hi : Indep (pairVariables A₁ A₂) (pairVariables E₁ E₂)) (v : ℤ) :
    (l • x (isHomogeneousMemAlgebraMap A₁ A₂ v) ⊞₂ l • x'.up (j + 1) A₂) ⊞₂ (y (isHomogeneousMemAlgebraMap E₁ E₂ v) ⊞₂ y'.up (j + 1) E₂) =
      (l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂ (l • x (isHomogeneousMemAlgebraMap A₁ A₂ v) ⊞₂ y (isHomogeneousMemAlgebraMap E₁ E₂ v)) := by
  obtain ⟨affineInProof, hIndepIffIdentity_3, iL⟩ := indepIff.1 (shiftZMod hA v)
  have hx' := PrimeCharPCondition_3.eqvTop (Nat.le_succ j) hd.eqvRefl.2.1
  refine indepIndepGtEq iL (indepInProof_11 hi v) ((hd.eqvRefl.1.isCentered _ affineInProof).smul _) (submoduleMatrix_7 (hd.eqvRefl.1.eqv.aevalEqU affineInProof) _)
    ((hx'.isCentered _ hIndepIffIdentity_3).smul _) (submoduleMatrix_7 (hx'.eqv.aevalEqU hIndepIffIdentity_3) _)
    ((hy.aevalEqU (indepIff.1 (shiftZMod hE v)).1).mono (shiftZMod_2 (submoduleInjective _ _) (submoduleInjective_2 _ _) v))
    (((eqvInProof_11 hy').aevalEqU (indepIff.1 hE).2.1).mono (submoduleInjective_2 _ _))

theorem distBound_48 (hp : 7 ≤ p) (hd : EqvReflSubmoduleIndepSourceData l θ R t x x' q) (hy : Eqv y) (hy' : Eqv y') (ht : 0 ≤ t)
    (hπ : ∀ E E₂, IsUniformLocal (pairVariables E E₂) → radius (polynomialIff (eqvInProof_7 θ y y' E E₂)) ≤ π)
    {A₁ A₂ E₁ E₂ : MixedSampleSpace → ZMod (p ^ (j + 1))} (hA : IsUniformLocal (pairVariables A₁ A₂)) (hE : IsUniformLocal (pairVariables E₁ E₂))
    (hi : Indep (pairVariables A₁ A₂) (pairVariables E₁ E₂)) (σ : mixedRenamingGroup) {δ : ℝ}
    (hσ : ∀ v : Fin 3,
      dist (σ • ((l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂ (l • x (isHomogeneousMemAlgebraMap A₁ A₂ (toNNRealSubmodule v)) ⊞₂ y (isHomogeneousMemAlgebraMap E₁ E₂ (toNNRealSubmodule v)))))
        ((l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂ (l • x (isHomogeneousMemAlgebraMap A₁ A₂ (toNNRealSubmodule v)) ⊞₂ y (isHomogeneousMemAlgebraMap E₁ E₂ (toNNRealSubmodule v)))) ≤ δ) :
    dist (σ • ((q (isHomogeneousMemAlgebraMap A₁ A₂ 6) ⊞₂ R • x'.up (j + 1) A₂) ⊞₂ eqvInProof_7 θ y y' (isHomogeneousMemAlgebraMap E₁ E₂ 6) E₂))
      ((q (isHomogeneousMemAlgebraMap A₁ A₂ 6) ⊞₂ R • x'.up (j + 1) A₂) ⊞₂ eqvInProof_7 θ y y' (isHomogeneousMemAlgebraMap E₁ E₂ 6) E₂) ≤
        3 * δ + 2 * √(20 * l * t * π) := by
  have hx' := PrimeCharPCondition_3.eqvTop (Nat.le_succ j) hd.eqvRefl.2.1
  have split := hd.split A₁ A₂ (pairVariables E₁ E₂) (fun v => y (isHomogeneousMemAlgebraMap E₁ E₂ (toNNRealSubmodule v)) ⊞₂ y'.up (j + 1) E₂) hA hi
    fun v => submoduleMatrix_89 hy hy' hE _
  have hπ' := hπ _ _ (shiftZMod hE 6)
  rw [eqvEqAdd] at hπ' ⊢
  set u := (q (isHomogeneousMemAlgebraMap A₁ A₂ 6) ⊞₂ R • x'.up (j + 1) A₂) ⊞₂
    isDenseSubmodule θ fun v => y (isHomogeneousMemAlgebraMap E₁ E₂ (toNNRealSubmodule v)) ⊞₂ y'.up (j + 1) E₂
  set w := isDenseSubmodule θ fun v => (l • x (isHomogeneousMemAlgebraMap A₁ A₂ (toNNRealSubmodule v)) ⊞₂ l • x'.up (j + 1) A₂) ⊞₂ (y (isHomogeneousMemAlgebraMap E₁ E₂ (toNNRealSubmodule v)) ⊞₂ y'.up (j + 1) E₂)
  have isOpenMemTarget : dist w u ≤ √(20 * l * t * π) := by
    refine Real.le_sqrt_of_sq_le (split.trans ?_)
    have : (0 : ℝ) ≤ 20 * l * t := by positivity
    exact mul_le_mul_of_nonneg_left hπ' this
  have hZImpl : Loc (pairVariables (pairVariables A₁ A₂) (pairVariables E₁ E₂)) := hA.1.evalEqZero hE.1
  have fl : ∀ v : Fin 3, IsFixedByStabilizer (pairVariables (pairVariables A₁ A₂) (pairVariables E₁ E₂))
      ((l • x (isHomogeneousMemAlgebraMap A₁ A₂ (toNNRealSubmodule v)) ⊞₂ l • x'.up (j + 1) A₂) ⊞₂ (y (isHomogeneousMemAlgebraMap E₁ E₂ (toNNRealSubmodule v)) ⊞₂ y'.up (j + 1) E₂)) := fun v => by
    obtain ⟨affineInProof, hIndepIffIdentity_3, -⟩ := indepIff.1 (shiftZMod hA (toNNRealSubmodule v))
    refine submoduleMatrixGt (submoduleMatrixGt ?_ ?_) ((submoduleMatrix_89 hy hy' hE _).mono (submoduleInjective_2 _ _))
    · exact ((submoduleMatrix_7 (hd.eqvRefl.1.eqv.aevalEqU affineInProof) _).mono (shiftZMod_2 (submoduleInjective _ _) (submoduleInjective_2 _ _) _)).mono
        (submoduleInjective _ _)
    · exact ((submoduleMatrix_7 (hx'.eqv.aevalEqU hIndepIffIdentity_3) _).mono (submoduleInjective_2 _ _)).mono (submoduleInjective _ _)
  have move : dist (σ • w) w ≤ 3 * δ := by
    refine (distBound_92 hp hZImpl fl θ σ).trans ((Finset.sum_le_card_nsmul _ _ δ fun v _ => ?_).trans_eq (by simp))
    rw [supportMonomialLeDist_4 hd hy hy' hA hE hi]
    exact hσ v
  have triImpl := dist_triangle4 (σ • u) (σ • w) w u
  rw [_root_.dist_smul, dist_comm u w] at triImpl
  linarith

theorem eqvIdentity_4 (hp : 7 ≤ p) (hd : EqvReflSubmoduleIndepSourceData l θ R t x x' q) (hy : Eqv y) (hy' : Eqv y') (hr : EqvEqvCondition θ y y' y₄)
    {A₁ A₂ E₁ E₂ : MixedSampleSpace → ZMod (p ^ (j + 1))} (hA : IsUniformLocal (pairVariables A₁ A₂)) (hE : IsUniformLocal (pairVariables E₁ E₂))
    (hi : Indep (pairVariables A₁ A₂) (pairVariables E₁ E₂)) :
    projFixedByStabilizer (pairVariables (isHomogeneousMemAlgebraMap A₁ A₂ 6) (isHomogeneousMemAlgebraMap E₁ E₂ 6)) ((q (isHomogeneousMemAlgebraMap A₁ A₂ 6) ⊞₂ R • x'.up (j + 1) A₂) ⊞₂ eqvInProof_7 θ y y' (isHomogeneousMemAlgebraMap E₁ E₂ 6) E₂) =
      q (isHomogeneousMemAlgebraMap A₁ A₂ 6) ⊞₂ y₄ (isHomogeneousMemAlgebraMap E₁ E₂ 6) := by
  obtain ⟨affineInProof, hIndepIffIdentity_3, iL⟩ := indepIff.1 (shiftZMod hA 6)
  have hx' := PrimeCharPCondition_3.eqvTop (Nat.le_succ j) hd.eqvRefl.2.1
  rw [hr.2 _ _ (shiftZMod hE 6)]
  refine indepGtMonoEq iL (indepInProof_11 hi 6) (shiftZMod_2 (submoduleInjective _ _) (submoduleInjective_2 _ _) 6) (hd.eqvRefl.2.2.isCentered _ affineInProof)
    (hd.eqvRefl.2.2.eqv.aevalEqU affineInProof) ((hx'.isCentered _ hIndepIffIdentity_3).smul _) (submoduleMatrix_7 (hx'.eqv.aevalEqU hIndepIffIdentity_3) _) ?_
  rw [eqvEqAdd]
  exact submoduleLoc hp hE.1 (fun v => submoduleMatrix_89 hy hy' hE _) θ

theorem distLeAdd_41 (hp : 7 ≤ p) (hd : EqvReflSubmoduleIndepSourceData l θ R t x x' q) (hy : Eqv y) (hy' : Eqv y')
    (hr : EqvEqvCondition θ y y' y₄) (ht : 0 ≤ t) (hπ : ∀ E E₂, IsUniformLocal (pairVariables E E₂) → radius (polynomialIff (eqvInProof_7 θ y y' E E₂)) ≤ π)
    {A₁ A₂ E₁ E₂ : MixedSampleSpace → ZMod (p ^ (j + 1))} (hA : IsUniformLocal (pairVariables A₁ A₂)) (hE : IsUniformLocal (pairVariables E₁ E₂))
    (hi : Indep (pairVariables A₁ A₂) (pairVariables E₁ E₂)) (σ : mixedRenamingGroup) {δ : ℝ}
    (keep : IsDeterminedBy (moveVar σ (pairVariables (isHomogeneousMemAlgebraMap A₁ A₂ 6) (isHomogeneousMemAlgebraMap E₁ E₂ 6))) (pairVariables (isHomogeneousMemAlgebraMap A₁ A₂ 6) (isHomogeneousMemAlgebraMap E₁ E₂ 6)))
    (keep' : IsDeterminedBy (pairVariables (isHomogeneousMemAlgebraMap A₁ A₂ 6) (isHomogeneousMemAlgebraMap E₁ E₂ 6)) (moveVar σ (pairVariables (isHomogeneousMemAlgebraMap A₁ A₂ 6) (isHomogeneousMemAlgebraMap E₁ E₂ 6))))
    (hσ : ∀ v : Fin 3,
      dist (σ • ((l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂ (l • x (isHomogeneousMemAlgebraMap A₁ A₂ (toNNRealSubmodule v)) ⊞₂ y (isHomogeneousMemAlgebraMap E₁ E₂ (toNNRealSubmodule v)))))
        ((l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂ (l • x (isHomogeneousMemAlgebraMap A₁ A₂ (toNNRealSubmodule v)) ⊞₂ y (isHomogeneousMemAlgebraMap E₁ E₂ (toNNRealSubmodule v)))) ≤ δ) :
    dist (σ • (q (isHomogeneousMemAlgebraMap A₁ A₂ 6) ⊞₂ y₄ (isHomogeneousMemAlgebraMap E₁ E₂ 6))) (q (isHomogeneousMemAlgebraMap A₁ A₂ 6) ⊞₂ y₄ (isHomogeneousMemAlgebraMap E₁ E₂ 6)) ≤
      3 * δ + 2 * √(20 * l * t * π) := by
  rw [← eqvIdentity_4 hp hd hy hy' hr hA hE hi]
  exact (distBound_57 keep keep' _).trans (distBound_48 hp hd hy hy' ht hπ hA hE hi σ hσ)

end PrimeNeZeroCondition_42

open PrimeNeZeroCondition_42 in
theorem hyZMod_2 : PrimeNeZeroCondition_42 := by
  intro p _ _ W _ j l θ R t d π x y q y₄ x' y' hp hd hy hy' hr ht hπ
  obtain ⟨E, hE, -⟩ := isRatLeSqrt (ZMod (p ^ (j + 1)) × ZMod (p ^ (j + 1))) (⟨∅, fun _ _ _ => rfl⟩ : Loc fun _ : MixedSampleSpace => ())
  set E₁ : MixedSampleSpace → ZMod (p ^ (j + 1)) := fun ω => (E ω).1
  set E₂ : MixedSampleSpace → ZMod (p ^ (j + 1)) := fun ω => (E ω).2
  replace hE : IsUniformLocal (pairVariables E₁ E₂) := hE
  obtain ⟨A, hA, hi⟩ := isRatLeSqrt (ZMod (p ^ (j + 1)) × ZMod (p ^ (j + 1))) hE.1
  set A₁ : MixedSampleSpace → ZMod (p ^ (j + 1)) := fun ω => (A ω).1
  set A₂ : MixedSampleSpace → ZMod (p ^ (j + 1)) := fun ω => (A ω).2
  replace hA : IsUniformLocal (pairVariables A₁ A₂) := hA
  replace hi : Indep (pairVariables A₁ A₂) (pairVariables E₁ E₂) := hi
  have hx := hd.eqvRefl.1
  have hx' := PrimeCharPCondition_3.eqvTop (Nat.le_succ j) hd.eqvRefl.2.1
  have hq := hd.eqvRefl.2.2
  have hIndepIffIdentity_3 := (indepIff.1 hA).2.1
  have hIndepIffIdentity_4 := (indepIff.1 hE).2.1
  have affineInProof : ∀ s, IsUniformLocal (isHomogeneousMemAlgebraMap A₁ A₂ s) := fun s => (indepIff.1 (shiftZMod hA s)).1
  have hIndepIffIdentity_5 : ∀ s, IsUniformLocal (isHomogeneousMemAlgebraMap E₁ E₂ s) := fun s => (indepIff.1 (shiftZMod hE s)).1
  have fL : ∀ s, IsDeterminedBy (isHomogeneousMemAlgebraMap A₁ A₂ s) (pairVariables A₁ A₂) := shiftZMod_2 (submoduleInjective _ _) (submoduleInjective_2 _ _)
  have fL' : ∀ s, IsDeterminedBy (isHomogeneousMemAlgebraMap E₁ E₂ s) (pairVariables E₁ E₂) := shiftZMod_2 (submoduleInjective _ _) (submoduleInjective_2 _ _)
  have hMonoIdentity_10 : ∀ s, IsUniformLocal (pairVariables (isHomogeneousMemAlgebraMap A₁ A₂ s) (isHomogeneousMemAlgebraMap E₁ E₂ s)) := fun s => finTwoArrowEquivLinearIndependent (affineInProof s) (hIndepIffIdentity_5 s) (hi.mono (fL s) (fL' s))
  have hFLInProof : ∀ s, IsUniformLocal (pairVariables (isHomogeneousMemAlgebraMap E₁ E₂ s) (isHomogeneousMemAlgebraMap A₁ A₂ s)) := fun s =>
    finTwoArrowEquivLinearIndependent (hIndepIffIdentity_5 s) (affineInProof s) (hi.symm.mono (fL' s) (fL s))
  have lamSubmodule : IsUniformLocal (pairVariables (lowDigits p j ∘ A₂) (lowDigits p j ∘ E₂)) := PrimeCharPCondition_3.polynomialIdentity_8 (Nat.le_succ j) (Nat.le_succ j)
    (finTwoArrowEquivLinearIndependent hIndepIffIdentity_3 hIndepIffIdentity_4 (hi.mono (submoduleInjective_2 _ _) (submoduleInjective_2 _ _)))
  have u₂' : IsUniformLocal (pairVariables (lowDigits p j ∘ E₂) (lowDigits p j ∘ A₂)) := PrimeCharPCondition_3.polynomialIdentity_8 (Nat.le_succ j) (Nat.le_succ j)
    (finTwoArrowEquivLinearIndependent hIndepIffIdentity_4 hIndepIffIdentity_3 (hi.symm.mono (submoduleInjective_2 _ _) (submoduleInjective_2 _ _)))
  have hZModIdentity : ∀ z : PrimePowerFiltrationRule W j, z.up (j + 1) (fun ω => A₂ ω + E₂ ω) = z fun ω => (lowDigits p j ∘ A₂) ω + (lowDigits p j ∘ E₂) ω :=
    fun z => congrArg z (PrimeCharPCondition_3.polynomialIdentityIdentity_12 (Nat.le_succ j) _ _)
  have hAddEqPolynomialIdentity : ∀ z : PrimePowerFiltrationRule W j, z.up (j + 1) (fun ω => E₂ ω + A₂ ω) = z fun ω => (lowDigits p j ∘ E₂) ω + (lowDigits p j ∘ A₂) ω :=
    fun z => congrArg z (PrimeCharPCondition_3.polynomialIdentityIdentity_12 (Nat.le_succ j) _ _)
  refine ⟨fun h₁ h₂ => ?_, fun h₁ h₂ => ?_⟩
  ·
    obtain ⟨σ, σ₁, σ₂, intermediateFieldEquivOfEq⟩ := addIdentity_70 hA hi (submoduleInjective E₁ E₂) (submoduleInjective_2 E₁ E₂)
    have trivSqZeroExtToRingHom : ∀ s, moveVar σ (isHomogeneousMemAlgebraMap A₁ A₂ s) = fun ω => isHomogeneousMemAlgebraMap A₁ A₂ s ω + isHomogeneousMemAlgebraMap E₁ E₂ s ω := fun s => by
      rw [locIdentity_7, σ₁, σ₂, addIdentity_87]
    have hLocEqVIdentity_2 : ∀ s, moveVar σ (isHomogeneousMemAlgebraMap E₁ E₂ s) = isHomogeneousMemAlgebraMap E₁ E₂ s := fun s => vIdentity intermediateFieldEquivOfEq (fL' s)
    have hLocEqVIdentity_4 : moveVar σ E₂ = E₂ := vIdentity intermediateFieldEquivOfEq (submoduleInjective_2 _ _)
    have part : moveVar σ (pairVariables (isHomogeneousMemAlgebraMap A₁ A₂ 6) (isHomogeneousMemAlgebraMap E₁ E₂ 6)) =
        pairVariables (fun ω => isHomogeneousMemAlgebraMap A₁ A₂ 6 ω + isHomogeneousMemAlgebraMap E₁ E₂ 6 ω) (isHomogeneousMemAlgebraMap E₁ E₂ 6) := by
      funext ω
      exact Prod.ext (congrFun (trivSqZeroExtToRingHom 6) ω) (congrFun (hLocEqVIdentity_2 6) ω)
    have keep : IsDeterminedBy (moveVar σ (pairVariables (isHomogeneousMemAlgebraMap A₁ A₂ 6) (isHomogeneousMemAlgebraMap E₁ E₂ 6))) (pairVariables (isHomogeneousMemAlgebraMap A₁ A₂ 6) (isHomogeneousMemAlgebraMap E₁ E₂ 6)) := by
      rw [part]
      intro ω ω' e
      simp only [pairVariables, Prod.mk.injEq] at e ⊢
      exact ⟨by rw [e.1, e.2], e.2⟩
    have keep' : IsDeterminedBy (pairVariables (isHomogeneousMemAlgebraMap A₁ A₂ 6) (isHomogeneousMemAlgebraMap E₁ E₂ 6)) (moveVar σ (pairVariables (isHomogeneousMemAlgebraMap A₁ A₂ 6) (isHomogeneousMemAlgebraMap E₁ E₂ 6))) := by
      rw [part]
      intro ω ω' e
      simp only [pairVariables, Prod.mk.injEq] at e ⊢
      exact ⟨add_right_cancel (e.1.trans (by rw [e.2])), e.2⟩
    have hσ : ∀ v : Fin 3,
        dist (σ • ((l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂ (l • x (isHomogeneousMemAlgebraMap A₁ A₂ (toNNRealSubmodule v)) ⊞₂ y (isHomogeneousMemAlgebraMap E₁ E₂ (toNNRealSubmodule v)))))
          ((l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂ (l • x (isHomogeneousMemAlgebraMap A₁ A₂ (toNNRealSubmodule v)) ⊞₂ y (isHomogeneousMemAlgebraMap E₁ E₂ (toNNRealSubmodule v)))) ≤ 2 * d := by
      intro v
      rw [isometrySmulLipschitzWithEq, isometrySmulLipschitzWithEq, isometrySmulLipschitzWithEq, smul_comm σ l, smul_comm σ l, (eqvInProof_11 hd.eqvRefl.2.1.eqv) σ _ hIndepIffIdentity_3, hx.eqv σ _ (affineInProof _),
        trivSqZeroExtToRingHom, σ₂, (eqvInProof_11 hy').aevalEqU hIndepIffIdentity_4 σ hLocEqVIdentity_4, hy.aevalEqU (hIndepIffIdentity_5 _) σ (hLocEqVIdentity_2 _), hZModIdentity]
      exact (distBound _ _ _ _).trans ((add_le_add (h₂ _ _ lamSubmodule) (h₁ _ _ (hMonoIdentity_10 _))).trans_eq (by ring))
    have main := distLeAdd_41 hp hd hy hy' hr ht hπ hA hE hi σ keep keep' hσ
    rw [isometrySmulLipschitzWithEq, hq.eqv σ _ (affineInProof 6), trivSqZeroExtToRingHom, hr.1.aevalEqU (hIndepIffIdentity_5 6) σ (hLocEqVIdentity_2 6)] at main
    exact sumInProof_3 hq.eqv hr.1 (hMonoIdentity_10 6) (main.trans_eq (by ring))
  ·
    obtain ⟨σ, σ₁, σ₂, σA⟩ := addIdentity_70 hE hi.symm (submoduleInjective A₁ A₂) (submoduleInjective_2 A₁ A₂)
    have hLocEqVIdentity_2 : ∀ s, moveVar σ (isHomogeneousMemAlgebraMap E₁ E₂ s) = fun ω => isHomogeneousMemAlgebraMap E₁ E₂ s ω + isHomogeneousMemAlgebraMap A₁ A₂ s ω := fun s => by
      rw [locIdentity_7, σ₁, σ₂, addIdentity_87]
    have trivSqZeroExtToRingHom : ∀ s, moveVar σ (isHomogeneousMemAlgebraMap A₁ A₂ s) = isHomogeneousMemAlgebraMap A₁ A₂ s := fun s => vIdentity σA (fL s)
    have hLocEqVIdentity_3 : moveVar σ A₂ = A₂ := vIdentity σA (submoduleInjective_2 _ _)
    have part : moveVar σ (pairVariables (isHomogeneousMemAlgebraMap A₁ A₂ 6) (isHomogeneousMemAlgebraMap E₁ E₂ 6)) =
        pairVariables (isHomogeneousMemAlgebraMap A₁ A₂ 6) (fun ω => isHomogeneousMemAlgebraMap E₁ E₂ 6 ω + isHomogeneousMemAlgebraMap A₁ A₂ 6 ω) := by
      funext ω
      exact Prod.ext (congrFun (trivSqZeroExtToRingHom 6) ω) (congrFun (hLocEqVIdentity_2 6) ω)
    have keep : IsDeterminedBy (moveVar σ (pairVariables (isHomogeneousMemAlgebraMap A₁ A₂ 6) (isHomogeneousMemAlgebraMap E₁ E₂ 6))) (pairVariables (isHomogeneousMemAlgebraMap A₁ A₂ 6) (isHomogeneousMemAlgebraMap E₁ E₂ 6)) := by
      rw [part]
      intro ω ω' e
      simp only [pairVariables, Prod.mk.injEq] at e ⊢
      exact ⟨e.1, by rw [e.1, e.2]⟩
    have keep' : IsDeterminedBy (pairVariables (isHomogeneousMemAlgebraMap A₁ A₂ 6) (isHomogeneousMemAlgebraMap E₁ E₂ 6)) (moveVar σ (pairVariables (isHomogeneousMemAlgebraMap A₁ A₂ 6) (isHomogeneousMemAlgebraMap E₁ E₂ 6))) := by
      rw [part]
      intro ω ω' e
      simp only [pairVariables, Prod.mk.injEq] at e ⊢
      exact ⟨e.1, add_right_cancel (e.2.trans (by rw [e.1]))⟩
    have hσ : ∀ v : Fin 3,
        dist (σ • ((l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂ (l • x (isHomogeneousMemAlgebraMap A₁ A₂ (toNNRealSubmodule v)) ⊞₂ y (isHomogeneousMemAlgebraMap E₁ E₂ (toNNRealSubmodule v)))))
          ((l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂ (l • x (isHomogeneousMemAlgebraMap A₁ A₂ (toNNRealSubmodule v)) ⊞₂ y (isHomogeneousMemAlgebraMap E₁ E₂ (toNNRealSubmodule v)))) ≤ 2 * d := by
      intro v
      rw [isometrySmulLipschitzWithEq, isometrySmulLipschitzWithEq, isometrySmulLipschitzWithEq, smul_comm σ l, smul_comm σ l, (eqvInProof_11 hd.eqvRefl.2.1.eqv).aevalEqU hIndepIffIdentity_3 σ hLocEqVIdentity_3,
        hx.eqv.aevalEqU (affineInProof _) σ (trivSqZeroExtToRingHom _), (eqvInProof_11 hy') σ _ hIndepIffIdentity_4, hy σ _ (hIndepIffIdentity_5 _), σ₂, hLocEqVIdentity_2, hAddEqPolynomialIdentity]
      refine (distBound _ _ _ _).trans ((add_le_add ?_ ?_).trans_eq (two_mul d).symm)
      · rw [boxMidIdentityEq (l • _), boxMidIdentityEq (l • _)]
        exact h₂ _ _ u₂'
      · rw [boxMidIdentityEq (l • _), boxMidIdentityEq (l • _)]
        exact h₁ _ _ (hFLInProof _)
    have main := distLeAdd_41 hp hd hy hy' hr ht hπ hA hE hi σ keep keep' hσ
    rw [isometrySmulLipschitzWithEq, hq.eqv.aevalEqU (affineInProof 6) σ (trivSqZeroExtToRingHom 6), hr.1 σ _ (hIndepIffIdentity_5 6), hLocEqVIdentity_2, boxMidIdentityEq (q _), boxMidIdentityEq (q _)] at main
    exact sumInProof_3 hr.1 hq.eqv (hFLInProof 6) (main.trans_eq (by ring))


end Arithmetic.E.DenseGeometryEstimates
