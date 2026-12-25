import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.DenseGeometryEstimates.PrimeNeZeroCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.VarInsertSubsetIff

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.DenseGeometryEstimates
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ShareDistSmulTheory ArithmeticProofFramework.ResidueGeometry.IndepIsDenseTheory RadialMetricAction

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {j : ℕ}

private theorem zModIndep {L L' : MixedSampleSpace → ZMod (p ^ (j + 1))} (hL : IsUniformLocal (pairVariables L L')) :
    IsUniformLocal (pairVariables (digitAt p 0 ∘ L) (digitAt p 0 ∘ L')) ∧ IsUniformLocal (pairVariables (down p j ∘ L) (down p j ∘ L')) ∧
      Indep (pairVariables (digitAt p 0 ∘ L) (digitAt p 0 ∘ L')) (pairVariables (down p j ∘ L) (down p j ∘ L')) :=
  indepIff.1 ((equivOfBijective hL ((bijectiveGtZMod_2 j).prodMap (bijectiveGtZMod_2 j))).comp
    (uniqueApplySymmApply (Equiv.prodProdProdComm _ _ _ _)))

private theorem zModIdentity_94 [W.IsDense] (c : ℝ≥0) {L L' : MixedSampleSpace → ZMod (p ^ (j + 1))} (hL : IsUniformLocal (pairVariables L L'))
    {x y : W.M.F} (hx : IsFixedByStabilizer (down p j ∘ L) x) (hy : IsFixedByStabilizer (down p j ∘ L') y) :
    (c • entropyFiltration W (digitAt p 0 ∘ L) ⊞₂ x) ⊞₂ (c • entropyFiltration W (digitAt p 0 ∘ L') ⊞₂ y) =
      c • entropyFiltration W (pairVariables (digitAt p 0 ∘ L) (digitAt p 0 ∘ L')) ⊞₂ (x ⊞₂ y) ∧
    c • entropyFiltration W (pairVariables (digitAt p 0 ∘ L) (digitAt p 0 ∘ L')) ⊞₂ (x ⊞₂ y) =
      (c • entropyFiltration W (pairVariables (digitAt p 0 ∘ L) (digitAt p 0 ∘ L')) ⊞₂ x) ⊞₂ y := by
  obtain ⟨low, -, ind⟩ := zModIndep hL
  obtain ⟨e, e', algebraicIndependentNeZero⟩ := indepIff.1 low
  have hx := hx.mono (submoduleInjective _ (down p j ∘ L'))
  have hy := hy.mono (submoduleInjective_2 (down p j ∘ L) _)
  have smImpl : c • entropyFiltration W (pairVariables (digitAt p 0 ∘ L) (digitAt p 0 ∘ L')) =
      c • entropyFiltration W (digitAt p 0 ∘ L) ⊞₂ c • entropyFiltration W (digitAt p 0 ∘ L') := by
    rw [(entropyFiltration_pair_and_orthogonal_of_indep algebraicIndependentNeZero).1, boxIdentity]
  refine ⟨?_, (distIdentity_3 ind ((matrixCondition low.1).smul c) (submoduleMatrix_7 (submoduleMatrix_3 low.1) c) hx hy).2⟩
  rw [smImpl]
  exact (distIdentity_2 ind ((matrixCondition e.1).smul c) ((matrixCondition e'.1).smul c) (smImpl ▸ (matrixCondition low.1).smul c)
    (submoduleMatrix_7 ((submoduleMatrix_3 e.1).mono (submoduleInjective _ _)) c) (submoduleMatrix_7 ((submoduleMatrix_3 e'.1).mono (submoduleInjective_2 _ _)) c) hx hy).2.2

private theorem zModIdentity_108 (s : ℤ) : ∃ κ : ZMod p × ZMod p → ZMod (p ^ j), ∀ x y : ZMod (p ^ (j + 1)),
    down p j (x + (s : ZMod (p ^ (j + 1))) * y) = down p j x + (s : ZMod (p ^ j)) * down p j y + κ (digitAt p 0 x, digitAt p 0 y) := by
  obtain ⟨κ₁, h₁⟩ := zModIdentity_20 (p := p) j
  obtain ⟨κ₂, h₂⟩ := zModEqPolynomialIdentity (p := p) j (s : ZMod (p ^ (j + 1)))
  refine ⟨fun a => κ₁ a.1 (digitAt p 0 (s : ZMod (p ^ (j + 1))) * a.2) + κ₂ a.2, fun x y => ?_⟩
  rw [h₁, h₂, zModIdentity_6, polynomialIdentityEqZMod (Nat.le_succ j), map_intCast]
  ring

private theorem zModIdentity_112 (A₁ A₂ : MixedSampleSpace → ZMod (p ^ (j + 1))) (s : ℤ) :
    entropyFiltration W (pairVariables (digitAt p 0 ∘ isHomogeneousMemAlgebraMap A₁ A₂ s) (digitAt p 0 ∘ A₂)) = entropyFiltration W (pairVariables (digitAt p 0 ∘ A₁) (digitAt p 0 ∘ A₂)) := by
  refine leAntisymmSetoidBoundEq (fun _ _ e => ?_) fun _ _ e => ?_ <;>
    simp only [pairVariables, isHomogeneousMemAlgebraMap, Prod.mk.injEq, Function.comp, zModIdentity_5, zModIdentity_6] at e ⊢
  · exact ⟨by rw [e.1, e.2], e.2⟩
  · exact ⟨by simpa [e.2] using e.1, e.2⟩

theorem hxShiftZMod : PrimeNeZeroCondition_15 := by
  intro p _ _ W _ j c x x' hx hxF hx' A₁ A₂ hA s
  have hL := shiftZMod hA s
  obtain ⟨-, hIndInProof, -⟩ := zModIndep hL
  obtain ⟨affineInProof, lamSubmodule, -⟩ := indepIff.1 hIndInProof
  obtain ⟨low, high, ind⟩ := zModIndep hA
  obtain ⟨-, hIndepIffIdentity_3, -⟩ := indepIff.1 high
  obtain ⟨s₁, s₂⟩ := zModIdentity_94 c hL (hx.eqv.aevalEqU affineInProof) (hx'.eqv.aevalEqU lamSubmodule)
  obtain ⟨κ, hκ⟩ := zModIdentity_108 (p := p) (j := j) s
  set subringInProof_37 := pairVariables (digitAt p 0 ∘ A₁) (digitAt p 0 ∘ A₂)
  set H := isHomogeneousMemAlgebraMap (down p j ∘ A₁) (down p j ∘ A₂) s
  have uH : IsUniformLocal H := (indepIff.1 (shiftZMod high s)).1
  have frameIsForm : IsDeterminedBy H (pairVariables (down p j ∘ A₁) (down p j ∘ A₂)) := shiftZMod_2 (submoduleInjective _ _) (submoduleInjective_2 _ _) s
  have logInProof_5 : down p j ∘ isHomogeneousMemAlgebraMap A₁ A₂ s = fun ω => H ω + κ (subringInProof_37 ω) := funext fun ω => hκ (A₁ ω) (A₂ ω)
  have carry : c • entropyFiltration W subringInProof_37 ⊞₂ x (fun ω => H ω + κ (subringInProof_37 ω)) = c • entropyFiltration W subringInProof_37 ⊞₂ x H := by
    rw [boxMidIdentityEq, addIdentity_10 hx.eqv hxF uH (ind.symm.mono frameIsForm fun _ _ e => e) κ, boxMidIdentityEq]
  show (c • entropyFiltration W (digitAt p 0 ∘ isHomogeneousMemAlgebraMap A₁ A₂ s) ⊞₂ x (down p j ∘ isHomogeneousMemAlgebraMap A₁ A₂ s)) ⊞₂
      (c • entropyFiltration W (digitAt p 0 ∘ A₂) ⊞₂ x' (down p j ∘ A₂)) = _
  rw [s₁, s₂, zModIdentity_112, logInProof_5, carry]
  exact (distIdentity_3 ind ((matrixCondition low.1).smul c) (submoduleMatrix_7 (submoduleMatrix_3 low.1) c) ((hx.eqv.aevalEqU uH).mono frameIsForm)
    ((hx'.eqv.aevalEqU hIndepIffIdentity_3).mono (submoduleInjective_2 _ _))).2.symm

end Arithmetic.E.DenseGeometryEstimates
