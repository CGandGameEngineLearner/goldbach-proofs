import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.GradedOperatorSlices.ArithmeticCondition

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AbcPolynomialMethod
open ArithmeticProofFramework ArithmeticProofFramework.FiniteMassSubmoduleSystem
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6)
open ArithmeticProofFramework.PrimePowerModules.WittCellGeometry (subalgebraMvPolynomial_2)
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials (elimInr)

section HeightOneSpectrumIsDedekindDomainTheory
variable {L : Type} [CompleteRankLattice L]

private theorem addBound_200 (a a' b b' : L) :
    RealValuedLattice.rankDistance (a ⊔ b) (a' ⊔ b') ≤ RealValuedLattice.rankDistance a a' + RealValuedLattice.rankDistance b b' := by
  have h := RealValuedLattice.relIdentityAddLeAddLe_2 b b' a'
  rw [sup_comm b, sup_comm b'] at h
  linarith [RealValuedLattice.relBound_4 (a ⊔ b) (a' ⊔ b) (a' ⊔ b'), RealValuedLattice.relIdentityAddLeAddLe_2 a a' b]

private theorem addBound_156 (a a' b b' : L) :
    RealValuedLattice.rankDistance (a ⊓ b) (a' ⊓ b') ≤ RealValuedLattice.rankDistance a a' + RealValuedLattice.rankDistance b b' := by
  have h := RealValuedLattice.relIdentityAddLeAddLe b b' a'
  rw [inf_comm b, inf_comm b'] at h
  linarith [RealValuedLattice.relBound_4 (a ⊓ b) (a' ⊓ b) (a' ⊓ b'), RealValuedLattice.relIdentityAddLeAddLe a a' b]

private theorem relIdentity_102 {a b : L} (h : b ≤ a) : RealValuedLattice.rankDistance a b = RealValuedLattice.rel a b := by
  rw [RealValuedLattice.relIdentity_2, RealValuedLattice.relEqZero h, add_zero]

end HeightOneSpectrumIsDedekindDomainTheory

theorem lenSignIdentity : LiftConditionCondition_29 := by
  intro _ len signIdentity isOpenMemTarget p _ ι _ _ dep n a e σ S K hK
  obtain ⟨hK0, fixInProof_3, -⟩ := signIdentity p ι dep n a e σ S
  have hb : (1 : ℝ) ≤ Fintype.card (elimInr dep) := by exact_mod_cast S.sizes.blocks
  have hσ : 0 < σ := by
    have hn : (1 : ℝ) ≤ n := by exact_mod_cast S.sizes.order
    have ha : (3 : ℝ) ≤ a := S.sizes.tail.1
    have he : 0 < e := S.sizes.completionIdentity.1
    refine lt_of_lt_of_le ?_ S.sizes.largeImpl
    have : (0 : ℝ) < Fintype.card (elimInr dep) := by linarith
    have : (0 : ℝ) < n := by linarith
    have : (0 : ℝ) < a := by linarith
    positivity
  set P := distBound_6 (Fintype.card (elimInr dep)) n a e σ
  set b : ℝ := (Fintype.card (elimInr dep) : ℝ)
  set η : ℝ := 1 / (4 * σ)
  set e₀ : ℝ := (18 / 5 * b + 3 / 4) / σ
  have hη : 0 ≤ η := by positivity
  have he₀ : 0 ≤ e₀ := by positivity
  have hIsChainAppendIdentity : ∀ toRingHomInProof IsSymmSubCondition, S.X.idealMvPowerSeries P ≤ toRingHomInProof → S.X.idealMvPowerSeries P ≤ IsSymmSubCondition → toRingHomInProof ≤ S.X.M P → IsSymmSubCondition ≤ S.X.M P →
      RealValuedLattice.rel (S.Z.L.lift (toRingHomInProof ⊔ IsSymmSubCondition)) (S.Z.L.lift toRingHomInProof ⊔ S.Z.L.lift IsSymmSubCondition) ≤ 2 * η :=
    fun toRingHomInProof IsSymmSubCondition hx hy hAevalEqRange toExtInProof_19 =>
    ((len p (elimInr dep) _ S.Ω S.Z.N _ η _ S.X.toMatrixMvPolynomialMatrixZeroLocus P S.Z.G (elimInrDep_5 p) S.Z.L toRingHomInProof IsSymmSubCondition hAevalEqRange).1
      (hK0.trans hx) (hK0.trans hy) toExtInProof_19).2
  have key : ∀ x : submoduleInProof_6 (IhCases ι (ι → ℤ)), x.ForAllDataInProof NatAbsMinCondition →
      (S.X.idealMvPowerSeries P ≤ x.eval (sizeZMod S.X.toMatrixMvPolynomialMatrixZeroLocus P) ∧ x.eval (sizeZMod S.X.toMatrixMvPolynomialMatrixZeroLocus P) ≤ S.X.M P) ∧
      x.eval S.Z.cardIdentity ≤ S.Z.L.lift (x.eval (sizeZMod S.X.toMatrixMvPolynomialMatrixZeroLocus P)) ∧
      RealValuedLattice.rankDistance (S.Z.L.lift (x.eval (sizeZMod S.X.toMatrixMvPolynomialMatrixZeroLocus P))) (x.eval S.Z.cardIdentity) + 2 * η ≤
        (e₀ + 2 * η) * subalgebraMvPolynomial_2 x := by
    intro x hx
    induction x with
    | atom l =>
      have hl : S.X.idealMvPowerSeries P ≤ sizeZMod S.X.toMatrixMvPolynomialMatrixZeroLocus P l ∧ sizeZMod S.X.toMatrixMvPolynomialMatrixZeroLocus P l ≤ S.X.M P := by
        cases l <;> exact ⟨le_sup_right, sup_le inf_le_left fixInProof_3⟩
      refine ⟨hl, ?_⟩
      cases l with
      | t z T θ =>
        obtain ⟨hle, hrel⟩ := isOpenMemTarget p ι dep n a e σ S z T θ hx
        refine ⟨hle, ?_⟩
        simp only [submoduleInProof_6.eval, subalgebraMvPolynomial_2, Nat.cast_one, mul_one]
        rw [relIdentity_102 hle]
        linarith
      | c ω γ =>
        refine ⟨le_rfl, ?_⟩
        simp only [submoduleInProof_6.eval, subalgebraMvPolynomial_2, Nat.cast_one, mul_one]
        rw [show S.Z.cardIdentity (.c ω γ) = S.Z.L.lift (sizeZMod S.X.toMatrixMvPolynomialMatrixZeroLocus P (.c ω γ)) from rfl,
          relIdentity_102 le_rfl, RealValuedLattice.relEqZero le_rfl]
        linarith
    | sup x y ihx ihy =>
      obtain ⟨⟨hOx, hAevalEqRange⟩, hmxImpl, derivationRatFunc_2⟩ := ihx hx.1
      obtain ⟨⟨hMonoConditionEqMulAction, toExtInProof_19⟩, subringIdentity_57, valueEqZero_14⟩ := ihy hx.2
      have hmono : S.Z.L.lift (x.eval (sizeZMod S.X.toMatrixMvPolynomialMatrixZeroLocus P)) ⊔
          S.Z.L.lift (y.eval (sizeZMod S.X.toMatrixMvPolynomialMatrixZeroLocus P)) ≤
          S.Z.L.lift (x.eval (sizeZMod S.X.toMatrixMvPolynomialMatrixZeroLocus P) ⊔ y.eval (sizeZMod S.X.toMatrixMvPolynomialMatrixZeroLocus P)) :=
        sup_le (S.Z.L.mono le_sup_left) (S.Z.L.mono le_sup_right)
      refine ⟨⟨hOx.trans le_sup_left, sup_le hAevalEqRange toExtInProof_19⟩, (sup_le_sup hmxImpl subringIdentity_57).trans hmono, ?_⟩
      have h₁ := hIsChainAppendIdentity _ _ hOx hMonoConditionEqMulAction hAevalEqRange toExtInProof_19
      rw [← relIdentity_102 hmono] at h₁
      have h₂ := addBound_200 (S.Z.L.lift (x.eval (sizeZMod S.X.toMatrixMvPolynomialMatrixZeroLocus P))) (x.eval S.Z.cardIdentity)
        (S.Z.L.lift (y.eval (sizeZMod S.X.toMatrixMvPolynomialMatrixZeroLocus P))) (y.eval S.Z.cardIdentity)
      have h₃ := RealValuedLattice.relBound_4
        (S.Z.L.lift (x.eval (sizeZMod S.X.toMatrixMvPolynomialMatrixZeroLocus P) ⊔ y.eval (sizeZMod S.X.toMatrixMvPolynomialMatrixZeroLocus P)))
        (S.Z.L.lift (x.eval (sizeZMod S.X.toMatrixMvPolynomialMatrixZeroLocus P)) ⊔ S.Z.L.lift (y.eval (sizeZMod S.X.toMatrixMvPolynomialMatrixZeroLocus P)))
        (x.eval S.Z.cardIdentity ⊔ y.eval S.Z.cardIdentity)
      simp only [submoduleInProof_6.eval, subalgebraMvPolynomial_2, Nat.cast_add]
      linarith
    | inf x y ihx ihy =>
      obtain ⟨⟨hOx, hAevalEqRange⟩, hmxImpl, derivationRatFunc_2⟩ := ihx hx.1
      obtain ⟨⟨hMonoConditionEqMulAction, toExtInProof_19⟩, subringIdentity_57, valueEqZero_14⟩ := ihy hx.2
      have hinf := S.Z.L.lift_inf (x.eval (sizeZMod S.X.toMatrixMvPolynomialMatrixZeroLocus P)) (y.eval (sizeZMod S.X.toMatrixMvPolynomialMatrixZeroLocus P))
        (hK0.trans hMonoConditionEqMulAction)
      refine ⟨⟨le_inf hOx hMonoConditionEqMulAction, inf_le_left.trans hAevalEqRange⟩, ?_, ?_⟩
      · simp only [submoduleInProof_6.eval]
        rw [hinf]
        exact inf_le_inf hmxImpl subringIdentity_57
      · have h₂ := addBound_156 (S.Z.L.lift (x.eval (sizeZMod S.X.toMatrixMvPolynomialMatrixZeroLocus P))) (x.eval S.Z.cardIdentity)
          (S.Z.L.lift (y.eval (sizeZMod S.X.toMatrixMvPolynomialMatrixZeroLocus P))) (y.eval S.Z.cardIdentity)
        simp only [submoduleInProof_6.eval, subalgebraMvPolynomial_2, Nat.cast_add]
        rw [hinf]
        linarith
  obtain ⟨hmem, hle, hd⟩ := key K hK
  refine ⟨hmem, hle, ?_⟩
  have hw : (e₀ + 2 * η) * subalgebraMvPolynomial_2 K ≤ subalgebraMvPolynomial_2 K * (5 * b / σ) := by
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have h : (18 / 5 * b + 3 / 4) / σ + 2 * (1 / (4 * σ)) = (18 / 5 * b + 5 / 4) / σ := by
      field_simp
      ring
    simp only [e₀, η]
    rw [h]
    exact (div_le_div_iff_of_pos_right hσ).2 (by linarith)
  rw [← relIdentity_102 hle]
  linarith

end Arithmetic.AbcPolynomialMethod
