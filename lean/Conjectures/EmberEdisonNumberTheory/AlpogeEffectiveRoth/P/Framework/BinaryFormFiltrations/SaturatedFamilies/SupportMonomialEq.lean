module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.Frobenius
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.CountEqProd
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.SubEqTop

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace BinaryForms
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

section Ring
variable {A : Type} [CommRing A] {B : Type} [CommRing B]
theorem matrixIdentity_35 (φ : A →+* B) (g : Matrix (Fin 2) (Fin 2) A) (e : ℕ) :
    (symPowMatrix g e).map φ = symPowMatrix (g.map φ) e := ValInjValAddNatTheory.matrixIdentity_35 φ g e
theorem matrixIdentity_69 (φ : A →+* B) (p : A × A) (e : ℕ) : (monomialRow p e).map φ = monomialRow (φ p.1, φ p.2) e := by
  ext u i
  simp [monomialRow]
theorem matrixIdentity_66 (φ : A →+* B) (q : A[X]) (e e' : ℕ) : (polyMulMatrix q e e').map φ = polyMulMatrix (q.map φ) e e' := by
  ext r i
  rw [Matrix.map_apply, polyMulMatrix, polyMulMatrix, ← coeff_map, Polynomial.map_mul, Polynomial.map_pow, map_X]
theorem matrixIdentity_130 (φ : A →+* B) (α β : A) (e : ℕ) : (linearMulMatrix α β e).map φ = linearMulMatrix (φ α) (φ β) e := by
  ext i j
  simp [linearMulMatrix, apply_ite φ]
theorem matrixIdentity_30 (α β : A) (e : ℕ) : linearMulMatrix α β e = polyMulMatrix (C α * X + C β) e (e + 1) := by
  ext i j
  rw [polyMulMatrix, add_mul, mul_assoc, ← pow_succ', coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X_pow, linearMulMatrix]
theorem matrixEqOne_3 (e : ℕ) : symPowMatrix (1 : Matrix (Fin 2) (Fin 2) A) e = 1 := ValInjValAddNatTheory.matrixEqOne_3 e
theorem matrixIdentity_16 (g γ : Matrix (Fin 2) (Fin 2) A) (e : ℕ) :
    symPowMatrix (g * γ) e = symPowMatrix γ e * symPowMatrix g e := ValInjValAddNatTheory.matrixIdentity_16 g γ e
theorem matrixIdentity_38 (γ : Matrix (Fin 2) (Fin 2) A) (p : A × A) (e : ℕ) : monomialRow p e * symPowMatrix γ e =
    monomialRow (γ 0 0 * p.1 + γ 0 1 * p.2, γ 1 0 * p.1 + γ 1 1 * p.2) e := ValInjValAddNatTheory.matrixIdentity_38 γ p e
end Ring
theorem matrixNeZero_2 {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (e : ℕ) : (symPowMatrix g e).det ≠ 0 :=
  ValInjValAddNatTheory.matrixNeZero_2 hg e
theorem matrixEqOne_2 (s : OnePoint K) : (toZeroMatrix s).det = 1 := by
  cases s <;> simp [toZeroMatrix]
theorem valueNeZero_4 (s : OnePoint K) : homogeneousCoords s ≠ 0 := by
  cases s <;> simp [homogeneousCoords]
theorem onePointAddNegEqZeroEq (s : OnePoint K) : onePointMatrix (toZeroMatrix s) = homogeneousCoords s ∨ onePointMatrix (toZeroMatrix s) = -homogeneousCoords s := by
  cases s <;> simp [toZeroMatrix, onePointMatrix, homogeneousCoords]
theorem matrixIff_5 (v s : OnePoint K) :
    toZeroMatrix v 0 0 * (homogeneousCoords s).1 + toZeroMatrix v 0 1 * (homogeneousCoords s).2 = 0 ↔ v = s := by
  cases v <;> cases s <;> simp [toZeroMatrix, homogeneousCoords, add_neg_eq_zero, eq_comm]
theorem cDistinct {p : K × K} (hp : p ≠ 0) : ∃ (s : OnePoint K) (c : K), c ≠ 0 ∧ p = c • homogeneousCoords s := by
  obtain ⟨a, b⟩ := p
  rcases eq_or_ne b 0 with rfl | hb
  · exact ⟨OnePoint.infty, a, fun h => hp (by simp [h]), by simp [homogeneousCoords]⟩
  · exact ⟨(a / b : K), b, hb, by simp [homogeneousCoords, mul_div_cancel₀ a hb]⟩
theorem depIdentityEq [DecidableEq K] (γ : GL (Fin 2) K) (s : OnePoint K) : ∃ c : K, c ≠ 0 ∧
    (γ 0 0 * (homogeneousCoords s).1 + γ 0 1 * (homogeneousCoords s).2, γ 1 0 * (homogeneousCoords s).1 + γ 1 1 * (homogeneousCoords s).2) = c • homogeneousCoords (γ • s) := by
  have hdetImpl : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 ≠ 0 := by simpa [Matrix.det_fin_two] using γ.det_ne_zero
  cases s with
  | infty =>
    rw [OnePoint.smul_infty_eq_ite]
    split_ifs with h
    · exact ⟨γ 0 0, fun h' => hdetImpl (by simp [h, h']), by simp [homogeneousCoords, h]⟩
    · exact ⟨γ 1 0, h, by simp [homogeneousCoords, mul_div_cancel₀ _ h]⟩
  | coe a =>
    rw [OnePoint.smul_some_eq_ite]
    split_ifs with h
    · refine ⟨γ 0 0 * a + γ 0 1, fun h' => hdetImpl ?_, by simp [homogeneousCoords, h]⟩
      linear_combination γ 0 0 * h - γ 1 0 * h'
    · exact ⟨γ 1 0 * a + γ 1 1, h, by simp [homogeneousCoords, mul_div_cancel₀ _ h]⟩
private theorem xEqZero_34 {q : K[X]} (hq : q ≠ 0) {e m : ℕ} (hm : q.natDegree ≤ m) (x : Fin e → K)
    (hx : (polyMulMatrix q e (e + m)).mulVec x = 0) : x = 0 := by
  obtain ⟨f, hf, rfl⟩ := ValInjValAddNatTheory.degreeEqProdGt x
  rw [ValInjValAddNatTheory.matrixEqProdGt q hf] at hx
  rw [(mul_eq_zero.1 (ValInjValAddNatTheory.fIdentity_4 (f' := 0) (ValInjValAddNatTheory.degreeLtAdd hm hf) (by simp) hx)).resolve_left hq]
  rfl
theorem submoduleSystemSub_5 {q : K[X]} (hq : q ≠ 0) (e m : ℕ) (hm : q.natDegree ≤ m) :
    SubmoduleSystem.Sub.comap (M := M.toSubmoduleSystem) (polyMulMatrix q e (e + m)) ⊥ = ⊥ :=
  SubmoduleSystem.Sub.comapSubmoduleEqBot_4 (xEqZero_34 hq hm)
theorem submoduleSystemSub_2 {p : K × K} (hp : p ≠ 0) (e : ℕ) :
    SubmoduleSystem.Sub.comap (M := M.toSubmoduleSystem) (monomialRow p (e + 1)) ⊥ = SubmoduleSystem.Sub.map (linearMulMatrix p.2 (-p.1) e) ⊤ := by
  have h₀ : monomialRow p (e + 1) * linearMulMatrix p.2 (-p.1) e = 0 := by
    ext u j
    have h := ValInjValAddNatTheory.algebraMapInProof_2 p (natDegree_linear_le (a := p.2) (b := -p.1)) ((natDegree_X_pow_le j).trans
      (Nat.le_sub_one_of_lt j.2))
    rw [show 1 + (e - 1) = e by have := j.2; omega, ValInjValAddNatTheory.rangeIdentity_11 p 1, ValInjValAddNatTheory.rangeIdentity_11 p e] at h
    rw [matrixIdentity_30]
    refine h.trans (mul_eq_zero_of_left ?_ _)
    simp [coeff_X, coeff_C]
    ring
  refine SubmoduleSystem.Sub.comapSubmoduleEqTop_2 h₀ (ValInjValAddNatTheory.xIdentity_61 h₀ ?_ ?_ (by simp))
  · rw [matrixIdentity_30]
    refine xEqZero_34 (fun h => hp ?_) natDegree_linear_le
    have h₀ := congrArg (fun p : K[X] => p.coeff 0) h
    have h₁ := congrArg (fun p : K[X] => p.coeff 1) h
    exact Prod.ext (by simpa using h₀) (by simpa [coeff_C] using h₁)
  · have : ∃ i, monomialRow p (e + 1) () i ≠ 0 := by
      rcases eq_or_ne p.2 0 with h | h
      · exact ⟨Fin.last e, by simpa [monomialRow] using fun h' => absurd (Prod.ext h' h) hp⟩
      · exact ⟨0, by simp [monomialRow, h]⟩
    obtain ⟨i, hi⟩ := this
    refine fun y => ⟨Pi.single i (y () / monomialRow p (e + 1) () i), funext fun u => ?_⟩
    simpa [div_eq_mul_inv] using mul_div_cancel₀ (y u) hi
theorem matrixInProof_160 {k : ℕ} (g : Fin k → Matrix (Fin 2) (Fin 2) K) (hg : ∀ v, (g v).det ≠ 0)
    (matrixInProof_15 : Pairwise fun v w => g v 0 0 * g w 0 1 ≠ g v 0 1 * g w 0 0) (q : Fin k → ℕ) (e : ℕ) :
    let J : Matrix (Σ v, Fin (q v)) (Fin (e + ∑ v, q v)) K := fun i j => matrixInProof_66 (g i.1) (q i.1) _ i.2 j
    SubmoduleSystem.Sub.map (M := M.toSubmoduleSystem) J ⊤ = ⊤ ∧
      SubmoduleSystem.Sub.comap (M := M.toSubmoduleSystem) J ⊥ = SubmoduleSystem.Sub.map (polyMulMatrix (∏ v, rowPolynomial (g v) 0 ^ q v) e _) ⊤ := by
  intro J
  have hJImpl : ∀ x, J.mulVec x = 0 ↔ ∀ v, (matrixInProof_66 (g v) (q v) _).mulVec x = 0 := fun x =>
    ⟨fun h v => funext fun i => congrFun h ⟨v, i⟩, fun h => funext fun i => congrFun (h i.1) i.2⟩
  have hkerImpl : ∀ x, J.mulVec x = 0 → ∃ y, (polyMulMatrix (∏ v, rowPolynomial (g v) 0 ^ q v) e _).mulVec y = x := fun x hx => by
    obtain ⟨f, hf, rfl⟩ := ValInjValAddNatTheory.degreeEqProdGt x
    obtain ⟨u, hu, rfl⟩ := ValInjValAddNatTheory.countEqProd hg q matrixInProof_15 hf ((hJImpl _).1 hx)
    exact ⟨_, ValInjValAddNatTheory.matrixEqProdGt _ hu _⟩
  refine ⟨SubmoduleSystem.Sub.subEqTop_10 (ValInjValAddNatTheory.surjectiveMulVec_2 hkerImpl (by simp)),
    SubmoduleSystem.Sub.comapSubmoduleEqTop_2 ?_ hkerImpl⟩
  ext i j
  exact congrFun ((hJImpl _).2 (ValInjValAddNatTheory.matrixEqZero_52 hg q (ValInjValAddNatTheory.degreeLtE_3 j))) i

namespace Frobenius
variable (Λ : Frobenius K)
theorem sIdentity_5 (f : ℕ) (s : OnePoint K) : Λ.up f (Λ.down f s) = s := by
  cases s with
  | infty => rfl
  | coe a => exact congrArg _ (Function.LeftInverse.iterate Λ.φ.apply_symm_apply f a)
theorem sIdentity_7 (f : ℕ) (s : OnePoint K) : Λ.down f (Λ.up f s) = s := by
  cases s with
  | infty => rfl
  | coe a => exact congrArg _ (Function.LeftInverse.iterate Λ.φ.symm_apply_apply f a)
@[simp] theorem sIdentity_9 (s : OnePoint K) : Λ.down 0 s = s := by
  cases s <;> rfl
@[simp] theorem ackMembershipEqS (f : ℕ) (s : OnePoint K) : (ackMembership K).down f s = s := by
  cases s with
  | infty => rfl
  | coe a => exact congrArg _ (Function.iterate_fixed rfl f)
theorem addIdentity_84 (f : ℕ) (s : OnePoint K) : Λ.up 1 (Λ.down (f + 1) s) = Λ.down f s := by
  cases s with
  | infty => rfl
  | coe a => exact congrArg _ ((congrArg Λ.φ (Function.iterate_succ_apply' _ f a)).trans (Λ.φ.apply_symm_apply _))
theorem inftyCommuteEq (f e : ℕ) (s : OnePoint K) : Λ.down f (Λ.up e s) = Λ.up e (Λ.down f s) := by
  cases s with
  | infty => rfl
  | coe a =>
    have h : Function.Commute Λ.φ.symm Λ.φ := fun x => (Λ.φ.symm_apply_apply x).trans (Λ.φ.apply_symm_apply x).symm
    exact congrArg _ (h.iterate_iterate f e a)
theorem supportMonomialEq_2 (s : OnePoint K) : homogeneousCoords (Λ.up 1 s) = (Λ.φ (homogeneousCoords s).1, Λ.φ (homogeneousCoords s).2) := by
  cases s <;> simp [homogeneousCoords, up]
end Frobenius
end BinaryForms
end ArithmeticProofFramework
