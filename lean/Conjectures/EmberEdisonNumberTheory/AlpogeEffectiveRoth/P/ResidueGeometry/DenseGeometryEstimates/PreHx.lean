import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.DenseGeometryEstimates.PrimeNeZeroCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.VarInsertSubsetIff

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.DenseGeometryEstimates
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ShareDistSmulTheory RadialMetricAction ArithmeticProofFramework.ResidueGeometry.IndepIsDenseTheory

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense] {j : ℕ}

private theorem addIdentity_339 {m : ℕ} (E₁ E₂ : MixedSampleSpace → ZMod m) : isHomogeneousMemAlgebraMap E₁ E₂ 1 = fun ω => E₁ ω + E₂ ω :=
  funext fun _ => by simp [isHomogeneousMemAlgebraMap]

private theorem arithmeticEq_8 {m : ℕ} (E₁ E₂ : MixedSampleSpace → ZMod m) : isHomogeneousMemAlgebraMap E₁ E₂ 0 = E₁ :=
  funext fun _ => by simp [isHomogeneousMemAlgebraMap]

private theorem indepInProof_10 {L : MixedSampleSpace → ZMod (p ^ (j + 1))} (hL : IsUniformLocal L) :
    IsUniformLocal (digitAt p 0 ∘ L) ∧ IsUniformLocal (down p j ∘ L) ∧ Indep (digitAt p 0 ∘ L) (down p j ∘ L) :=
  indepIff.1 (equivOfBijective hL (bijectiveGtZMod_2 j))

private theorem preInProof_3 {c : ℝ≥0} {x : PrimePowerFiltrationRule W j} (hx : IsCenteredEquivariant x) : IsCenteredEquivariant (pre c x) := by
  refine ⟨fun g L hL => ?_, fun L hL => ?_⟩ <;> obtain ⟨e, L₁, ind⟩ := indepInProof_10 hL
  · simp only [pre]
    rw [isometrySmulLipschitzWithEq, smul_comm, locIdentity g e.1, hx.eqv g _ L₁]
    rfl
  · exact (polynomialIffMatrixCondition ind ((matrixCondition e.1).smul c) ((submoduleMatrixIsClosed _).1.smul c _ (submoduleMatrix_3 e.1)) (hx.eqv.aevalEqU L₁)).2
      (hx.isCentered _ L₁)

omit [W.IsDense] in
private theorem zModGt_29 (c : ℝ≥0) : IsCenteredEquivariant fun E : MixedSampleSpace → ZMod (p ^ j) => c • entropyFiltration W E :=
  ⟨fun g E hE => by rw [smul_comm, locIdentity g hE.1], fun _ hE => (matrixCondition hE.1).smul c⟩

omit [W.IsDense] in
private theorem zModIdentity_98 (c : ℝ≥0) {L : MixedSampleSpace → ZMod (p ^ (j + 1))} (hL : IsUniformLocal L) :
    pre c (fun E : MixedSampleSpace → ZMod (p ^ j) => c • entropyFiltration W E) L = c • entropyFiltration W L := by
  have split : entropyFiltration W L = entropyFiltration W (digitAt p 0 ∘ L) ⊞₂ entropyFiltration W (down p j ∘ L) :=
    (leAntisymmSetoidBoundEq (fun _ _ e => (bijectiveGtZMod_2 j).1 e) (dependsOnGt (fun y => (digitAt p 0 y, down p j y)) L)).trans
      (entropyFiltration_pair_and_orthogonal_of_indep (indepInProof_10 hL).2.2).1
  simp only [pre]
  rw [split, boxIdentity]

private theorem preInProof_2 (shiftInProof_6 : PrimeNeZeroCondition_15) {c : ℝ≥0} {x x' : PrimePowerFiltrationRule W j} (hx : IsCenteredEquivariant x) (hF : Le x fun E => c • entropyFiltration W E)
    (hx' : IsCenteredEquivariant x') (h : Le x x') : Le (pre c x) (pre c x') := by
  intro L L' hL
  have one := shiftInProof_6 hx hF hx' L L' hL 1
  have zero := shiftInProof_6 hx hF hx' L L' hL 0
  rw [addIdentity_339, addIdentity_339, h _ _ (indHf hL (addMonoidHomZMod j) (addMonoidHomZMod j))] at one
  rw [arithmeticEq_8, arithmeticEq_8] at zero
  rw [one, zero]

theorem preHx (preInProof_6 : PrimeNeZeroCondition_15) : PrimeNeZeroCondition_8 := by
  intro p _ _ W _ j c x hx hF
  refine ⟨preInProof_3 hx, fun L L' hL => ?_, fun x' hx' h => preInProof_2 preInProof_6 hx hF hx' h⟩
  have := preInProof_2 preInProof_6 hx hF (zModGt_29 c) hF L L' hL
  rwa [zModIdentity_98 c (indepIff.1 hL).2.1] at this

end Arithmetic.E.DenseGeometryEstimates
