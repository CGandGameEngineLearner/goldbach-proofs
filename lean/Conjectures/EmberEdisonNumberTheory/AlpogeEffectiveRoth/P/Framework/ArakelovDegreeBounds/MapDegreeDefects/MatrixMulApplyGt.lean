module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.MapDegreeDefects.Count

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace NestShrinkNestData
universe u
variable {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

section Action
variable {R : Type} [CommRing R]

theorem arithmeticActionEqSum {W : Type u} [AddCommGroup W] [Module R W] {κ : Type} (t : Matrix κ ι R) (x : ι → W) (k : κ) :
    arithmeticAction W t x k = ∑ i, t k i • x i := rfl

theorem arithmeticActionIdentity {W : Type u} [AddCommGroup W] [Module R W] {μ : Type} (s : Matrix μ κ R) (t : Matrix κ ι R)
    (x : ι → W) : arithmeticAction W (s * t) x = arithmeticAction W s (arithmeticAction W t x) := by
  funext m
  simp only [arithmeticActionEqSum, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm

theorem arithmeticActionEqEval {W : Type u} [AddCommGroup W] [Module R W] [DecidableEq ι] (x : ι → W) :
    arithmeticAction W (1 : Matrix ι ι R) x = x := by
  funext i
  simp [arithmeticActionEqSum, Matrix.one_apply]

variable {M : SubmoduleSystem.{u} R}

theorem specIffTop {t : Matrix κ ι R} {S : M.Sub ι} {y : κ → M.W} :
    y ∈ (S.map t).1 ↔ ∃ x ∈ S.1, arithmeticAction M.W t x = y := Submodule.mem_map

theorem submoduleSystemIffArithmeticAction {t : Matrix κ ι R} {S : M.Sub κ} {x : ι → M.W} :
    x ∈ (S.comap t).1 ↔ arithmeticAction M.W t x ∈ S.1 := Submodule.mem_comap

theorem iffIff {S S' : M.Sub ι} {x : ι → M.W} : x ∈ (S ⊓ S').1 ↔ x ∈ S.1 ∧ x ∈ S'.1 := Submodule.mem_inf

theorem subIff_3 {x : ι → M.W} : x ∈ (⊥ : M.Sub ι).1 ↔ x = 0 := Submodule.mem_bot R

theorem directSumSubmodulesIffInl {S : M.Sub ι} {S' : M.Sub κ} {x : ι ⊕ κ → M.W} :
    x ∈ (S.directSum S').1 ↔ (fun i => x (.inl i)) ∈ S.1 ∧ (fun k => x (.inr k)) ∈ S'.1 := Iff.rfl

omit [Fintype ι] in
theorem sIdentity_6 {S S' : M.Sub ι} (h : ∀ x, x ∈ S.1 ↔ x ∈ S'.1) : S = S' := Subtype.ext (Submodule.ext h)

theorem hIdentity (s : Matrix μ κ R) (t : Matrix κ ι R) (S : M.Sub ι) : (S.map t).map s = S.map (s * t) := by
  refine sIdentity_6 fun z => ?_
  simp only [specIffTop, arithmeticActionIdentity]
  exact ⟨fun ⟨_, ⟨x, hx, e⟩, e'⟩ => ⟨x, hx, e ▸ e'⟩, fun ⟨x, hx, e⟩ => ⟨_, ⟨x, hx, rfl⟩, e⟩⟩

theorem matrixEqS [DecidableEq ι] (S : M.Sub ι) : S.map (1 : Matrix ι ι R) = S := by
  refine sIdentity_6 fun z => ?_
  simp only [specIffTop, arithmeticActionEqEval]
  exact ⟨fun ⟨_, hx, e⟩ => e ▸ hx, fun h => ⟨z, h, rfl⟩⟩

theorem submoduleSystemEqBot_6 [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1)
    (S : M.Sub ι) : S ⊓ SubmoduleSystem.Sub.comap t ⊥ = ⊥ := by
  refine sIdentity_6 fun x => ?_
  rw [iffIff, submoduleSystemIffArithmeticAction, subIff_3, subIff_3]
  refine ⟨fun ⟨_, hx⟩ => ?_, fun hx => ?_⟩
  · rw [← arithmeticActionEqEval (R := R) x, ← h, arithmeticActionIdentity, hx, map_zero]
  · rw [hx, map_zero]
    exact ⟨S.1.zero_mem, rfl⟩

theorem sEqBot [IsEmpty ι] (S : M.Sub ι) : S = ⊥ :=
  sIdentity_6 fun x => by
    rw [Subsingleton.elim x 0]
    exact ⟨fun _ => subIff_3.2 rfl, fun _ => S.1.zero_mem⟩

theorem relBound_54 (N : MeasuredSubmoduleSystem.{u} R) [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1)
    (X Y : N.toSubmoduleSystem.Sub ι) : N.rel X Y ≤ N.rel (X.map t) (Y.map t) := by
  have := N.relBound_5 s (X.map t) (Y.map t)
  rwa [hIdentity, hIdentity, h, matrixEqS, matrixEqS] at this

theorem valueNonneg_5 {N : FiniteMassSubmoduleSystem.{u} R} (S : N.Sub ι) : 0 ≤ FiniteMassSubmoduleSystem.rank S := ENNReal.toReal_nonneg

theorem subBound_3 {N : FiniteMassSubmoduleSystem.{u} R} (t : Matrix κ ι R) (S : N.Sub ι) : FiniteMassSubmoduleSystem.rank (M := N) (S.map t) ≤ FiniteMassSubmoduleSystem.rank S := by
  rw [FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker t S]
  exact le_add_of_nonneg_right (valueNonneg_5 _)

theorem addZero {N : FiniteMassSubmoduleSystem.{u} R} [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1)
    (S : N.Sub ι) : FiniteMassSubmoduleSystem.rank (M := N) (S.map t) = FiniteMassSubmoduleSystem.rank S := by
  rw [FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker t S, submoduleSystemEqBot_6 h, FiniteMassSubmoduleSystem.rank_bot, add_zero]

end Action

omit [Fintype ι] [Fintype μ] in
theorem mulIdentity_45 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) : intMatrixCast ℚ (s * t) = intMatrixCast ℚ s * intMatrixCast ℚ t :=
  Matrix.map_mul (f := Int.castRingHom ℚ)

omit [Fintype ι] in
theorem matrixEqOne_10 [DecidableEq ι] : intMatrixCast ℚ (1 : Matrix ι ι ℤ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one

theorem matrixEqOne_24 [DecidableEq ι] {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) :
    ∃ s : Matrix ι κ ℚ, s * intMatrixCast ℚ g = 1 := by
  have hdetImpl : (g.transpose * g).det ≠ 0 := by
    intro h0
    obtain ⟨v, hvImpl, h⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have hsq : g.mulVec v ⬝ᵥ g.mulVec v = 0 := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, h, zero_dotProduct]
    exact hvImpl (hg (by rw [dotProduct_self_eq_zero.1 hsq, Matrix.mulVec_zero]))
  have hunit : IsUnit (intMatrixCast ℚ (g.transpose * g)).det := by
    rw [isUnit_iff_ne_zero, ← Int.cast_det]
    exact_mod_cast hdetImpl
  refine ⟨(intMatrixCast ℚ (g.transpose * g))⁻¹ * intMatrixCast ℚ g.transpose, ?_⟩
  rw [Matrix.mul_assoc, ← mulIdentity_45, Matrix.nonsing_inv_mul _ hunit]

variable {A : ArithmeticGaussianGeometry}
open ArithmeticGaussianGeometry

theorem mulIdentity_204 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : rationalImage s (rationalImage t S) = rationalImage (s * t) S := by
  rw [rationalImage, rationalImage, rationalImage, hIdentity, mulIdentity_45]

theorem addZeroEq {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) (S : A.M.Sub ι) :
    FiniteMassSubmoduleSystem.rank (rationalImage g S) = FiniteMassSubmoduleSystem.rank S := by
  classical
  obtain ⟨s, hs⟩ := matrixEqOne_24 hg
  exact addZero hs S

theorem primesENNRealEqZero [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (S : A.M.Sub ι) :
    A.globalImageDefectENNReal t S = 0 := by
  simp [globalImageDefectENNReal, localImageDefectENNReal_eq_zero_of_leftInverse _ h]

theorem primesBound {f₁ f₂ g₁ g₂ : Nat.Primes → ℝ≥0∞} (h : ∀ ℓ, f₁ ℓ + f₂ ℓ ≤ g₁ ℓ + g₂ ℓ) :
    ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f₁ ℓ + ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f₂ ℓ ≤
    ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * g₁ ℓ + ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * g₂ ℓ := by
  rw [← ENNReal.tsum_add, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun ℓ => ?_
  rw [← mul_add, ← mul_add]
  exact mul_le_mul_right (h ℓ) _

theorem mulLeAdd_21 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.globalImageDefectENNReal (s * t) S ≤ A.globalImageDefectENNReal s (rationalImage t S) + A.globalImageDefectENNReal t S := by
  rw [globalImageDefectENNReal, globalImageDefectENNReal, globalImageDefectENNReal, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun ℓ => ?_
  rw [← mul_add]
  exact mul_le_mul_right (localImageDefectENNReal_mul_le ℓ s t S) _

theorem matrixMulApplyGt (e : κ ≃ ι) {t : Matrix κ ι ℤ} (ht : t = reindexMatrix ℤ e.symm) {S : A.M.Sub ι}
    {a : κ → ℝ} {c : κ → ℕ} {X y} (h : A.SubNilIsEmptyNilCases κ (rationalImage t S) a c X y) :
    A.globalImageDefectENNReal t S = 0 ∧ A.SubNilIsEmptyNilCases ι S (fun i => a (e.symm i)) (fun i => c (e.symm i)) X y := by
  classical
  have hinv : reindexMatrix ℤ e * t = 1 := by
    ext i j
    simp [ht, reindexMatrix, Matrix.mul_apply, Matrix.one_apply, eq_comm]
  have hcast : reindexMatrix ℚ e = intMatrixCast ℚ (reindexMatrix ℤ e) := by
    ext i j
    simp [reindexMatrix]
  have hS : reindexSubspace e (rationalImage t S) = S := by
    rw [reindexSubspace, hcast, ← rationalImage, mulIdentity_204, hinv, rationalImage, matrixEqOne_10, matrixEqS]
  refine ⟨primesENNRealEqZero hinv S, ?_⟩
  have := h.cardLeFactorial e
  rwa [hS] at this

end NestShrinkNestData
end ArithmeticProofFramework
