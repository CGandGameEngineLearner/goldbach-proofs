module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.AppSub

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace BinaryForms
namespace ComapEqTruncTheory
open SubmoduleSystem.Sub FiniteMassSubmoduleSystem
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {ι : Type}

def detNeZero_2 (f : ι → K[X]) (n : ℕ) : Matrix (Fin n) ι K := fun i j => (f j).coeff i

theorem mulIdentity_126 (p : K[X]) {f : ι → K[X]} {n : ℕ} (hf : ∀ j, (f j).natDegree < n) (n' : ℕ) :
    polyMulMatrix p n n' * detNeZero_2 f n = detNeZero_2 (fun j => p * f j) n' := by
  ext i j
  simp only [Matrix.mul_apply, polyMulMatrix, detNeZero_2]
  conv_rhs => rw [(f j).as_sum_range_C_mul_X_pow' (hf j), Finset.mul_sum, finsetSum_coeff]
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_left_comm, coeff_C_mul, mul_comm]

theorem natDegreeBound_11 (p : K[X]) (j : ℕ) : (p * X ^ j).natDegree ≤ p.natDegree + j :=
  natDegree_mul_le.trans (by simp)

theorem eIdentity_2 (p' : K[X]) {p : K[X]} {e e' : ℕ} (hp : p.natDegree + e ≤ e') (e'' : ℕ) :
    polyMulMatrix p' e' e'' * polyMulMatrix p e e' = polyMulMatrix (p' * p) e e'' := by
  refine (mulIdentity_126 p' (f := fun j : Fin e => p * X ^ (j : ℕ)) (fun j => ?_) e'').trans ?_
  · have := natDegreeBound_11 p j
    omega
  · simp only [← mul_assoc]
    rfl

theorem powerSeriesIdentity_4 (q e : ℕ) : trunc K q e = polyMulMatrix 1 e q := by
  ext i j
  simp [trunc, polyMulMatrix, coeff_X_pow]

theorem oneIdentity_11 (e : ℕ) : polyMulMatrix (1 : K[X]) e e = 1 := by
  ext i j
  simp [polyMulMatrix, coeff_X_pow, Matrix.one_apply, Fin.ext_iff]

theorem truncIdentity_11 {f : ι → K[X]} {n : ℕ} (hf : ∀ j, (f j).natDegree < n) (q : ℕ) :
    trunc K q n * detNeZero_2 f n = detNeZero_2 f q := by
  simp only [powerSeriesIdentity_4, mulIdentity_126 1 hf, one_mul]

theorem truncIdentity_4 {p : K[X]} {e e' : ℕ} (hp : p.natDegree + e ≤ e') (q : ℕ) :
    trunc K q e' * polyMulMatrix p e e' = polyMulMatrix p e q := by
  rw [powerSeriesIdentity_4, eIdentity_2 1 hp, one_mul]

theorem truncEqPow (r : K[X]) {i q n : ℕ} (hn : n ≤ q + i) (e : ℕ) :
    polyMulMatrix (r * X ^ i) q n * trunc K q e = polyMulMatrix (r * X ^ i) e n := by
  ext m j
  simp only [Matrix.mul_apply, trunc, mul_ite, mul_one, mul_zero]
  by_cases hj : (j : ℕ) < q
  · rw [Finset.sum_eq_single ⟨j, hj⟩ (fun k _ hk => ite_eq_right fun h => hk (Fin.ext h)) (by simp), ite_eq_left rfl]
    rfl
  · rw [Finset.sum_eq_zero fun k _ => ite_eq_right (by omega), polyMulMatrix, mul_assoc, ← pow_add, coeff_mul_X_pow',
      ite_eq_right]
    omega

theorem truncIdentity_3 {q q' : ℕ} (h : q ≤ q') (e : ℕ) : trunc K q q' * trunc K q' e = trunc K q e := by
  simpa [← powerSeriesIdentity_4] using truncEqPow (1 : K[X]) (i := 0) h e

theorem comapSubmoduleEqSub_3 (i q : ℕ) :
    comap (trunc K i (q + i)) (⊥ : M.Sub _) = (⊤ : M.Sub _).map (polyMulMatrix (X ^ i) q (q + i)) := by
  apply le_antisymm
  · intro x hx
    refine ⟨fun k => x ⟨k + i, by omega⟩, xMemSub _, funext fun r => ?_⟩
    simp only [arithmeticActionEqSum, polyMulMatrix, ← pow_add, coeff_X_pow, ite_smul, one_smul, zero_smul]
    by_cases hr : (r : ℕ) < i
    · have h := congrFun (subIff_3.1 (submoduleSystemIffArithmeticAction.1 hx)) ⟨r, hr⟩
      rw [arithmeticActionEqSum, Finset.sum_eq_single r (fun k _ hk => by simp [trunc, Fin.ext_iff.not.1 hk.symm])
        (by simp)] at h
      rw [Finset.sum_eq_zero fun k _ => ite_eq_right (by omega)]
      simpa [trunc] using h.symm
    · rw [Finset.sum_eq_single ⟨r - i, by omega⟩ (fun k _ hk => ite_eq_right fun h => hk (Fin.ext (by simp; omega)))
        (by simp), ite_eq_left (by simp; omega)]
      congr 1
      exact Fin.ext (by simp; omega)
  · rw [← comapSubmoduleIff, SubmoduleSystem.Sub.hIdentity, truncIdentity_4 (by simp [add_comm])]
    have : polyMulMatrix (X ^ i : K[X]) q i = 0 := by
      ext r k
      rw [polyMulMatrix, ← pow_add, coeff_X_pow, ite_eq_right (by omega), Matrix.zero_apply]
    rw [this, matrixEqBot]

theorem comapSubmoduleEqBot_5 (i q : ℕ) : comap (polyMulMatrix (X ^ i : K[X]) q (q + i)) (⊥ : M.Sub _) = ⊥ :=
  submoduleSystemSub_5 (pow_ne_zero i X_ne_zero) q i (by simp)

theorem natDegreeLeOne (α β : K) : (C α * X + C β).natDegree ≤ 1 := natDegree_linear_le

theorem natDegreeLtE (g : Matrix (Fin 2) (Fin 2) K) {e : ℕ} (j : Fin e) :
    (rowPolynomial g 0 ^ (j : ℕ) * rowPolynomial g 1 ^ (e - 1 - j)).natDegree < e := by
  have h : ∀ i n, (rowPolynomial g i ^ n).natDegree ≤ n := fun i n =>
    natDegree_pow_le.trans ((Nat.mul_le_mul_left n (natDegreeLeOne (g i 0) (g i 1))).trans_eq (mul_one n))
  have := natDegree_mul_le.trans (add_le_add (h 0 j) (h 1 (e - 1 - j)))
  omega

theorem truncEqDistBound (g : Matrix (Fin 2) (Fin 2) K) (n e : ℕ) : trunc K n e * symPowMatrix g e =
    detNeZero_2 (fun j : Fin e => rowPolynomial g 0 ^ (j : ℕ) * rowPolynomial g 1 ^ (e - 1 - j)) n :=
  truncIdentity_11 (natDegreeLtE g) n

variable {a : GradedFamily M}

theorem mkEqZeroBotLe (h : a.IsSaturated) : a.FamIsSaturatedCondition := fun α β e => by
  by_cases h₀ : (α, β) = 0
  · obtain ⟨rfl, rfl⟩ := Prod.mk_eq_zero.1 h₀
    have : linearMulMatrix (0 : K) 0 e = 0 := by
      ext i j
      simp [linearMulMatrix]
    rw [this, matrixEqBot]
    exact bot_le
  · exact comapSubmoduleIff.2 (h α β e h₀).ge

theorem powLeAdd_10 (h : a.FamIsSaturatedCondition) (e d : ℕ) : ∀ k ≤ d, (a e).map (polyMulMatrix (X ^ k) e (e + d)) ≤ a (e + d) := by
  induction d with
  | zero =>
    intro k hk
    rw [Nat.le_zero.1 hk, pow_zero]
    exact le_of_eq (by rw [show polyMulMatrix (1 : K[X]) e (e + 0) = 1 from oneIdentity_11 e, SubmoduleSystem.Sub.matrixEqS]; rfl)
  | succ d ih =>
    have step : ∀ (α β : K) (k : ℕ), k ≤ d →
        (a e).map (polyMulMatrix ((C α * X + C β) * X ^ k) e (e + d + 1)) ≤ a (e + d + 1) := fun α β k hk => by
      rw [← eIdentity_2 _ (e' := e + d) (by simp; omega), ← SubmoduleSystem.Sub.hIdentity, ← matrixIdentity_30]
      exact (monoIdentity _ (ih k hk)).trans (h α β _)
    intro k hk
    rw [← add_assoc]
    rcases hk.eq_or_lt with rfl | hk
    · simpa [pow_succ'] using step 1 0 d le_rfl
    · simpa using step 0 1 k (by omega)

theorem eqZeroOrPosSubsingletonLe (h : a.FamIsSaturatedCondition) {p : K[X]} {e e' : ℕ} (hp : ∀ j < e, p.natDegree + j < e') :
    (a e).map (polyMulMatrix p e e') ≤ a e' := by
  rcases e.eq_zero_or_pos with rfl | he
  · rw [Subsingleton.elim (polyMulMatrix p 0 e') 0, matrixEqBot]
    exact bot_le
  obtain ⟨d, rfl⟩ : ∃ d, e' = e + d := ⟨e' - e, by have := hp (e - 1) (by omega); omega⟩
  have hd : p.natDegree ≤ d := by
    have := hp (e - 1) (by omega)
    omega
  have : polyMulMatrix p e (e + d) = ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k • polyMulMatrix (X ^ k) e (e + d) := by
    ext i j
    conv_lhs => rw [polyMulMatrix, p.as_sum_range_C_mul_X_pow, Finset.sum_mul, finsetSum_coeff]
    simp only [Matrix.sum_apply, Matrix.smul_apply, polyMulMatrix, mul_assoc, coeff_C_mul, smul_eq_mul]
  rw [this]
  exact sumLeB_2 _ _ fun k hk => (matrixLeS _ _ _).trans
    (powLeAdd_10 h e d k (by have := Finset.mem_range.1 hk; omega))

structure FamDegNatDegreeTruncData (a : GradedFamily M) (p : K[X]) (d : ℕ) : Prop where
  deg : p.natDegree ≤ d
  comap_eq : ∀ e e', e' = e + d → (a e').comap (polyMulMatrix p e e') = a e

theorem FamDegNatDegreeTruncData.ackMembership : FamDegNatDegreeTruncData a 1 0 :=
  ⟨by simp, fun e e' h => by rw [h.trans (add_zero e), oneIdentity_11, SubmoduleSystem.Sub.comapIffValuation_4]⟩

theorem FamDegNatDegreeTruncData.natDegreeNeEval (h : a.IsSaturated) {α β : K} (h₀ : (α, β) ≠ 0) : FamDegNatDegreeTruncData a (C α * X + C β) 1 :=
  ⟨natDegreeLeOne α β, by rintro e _ rfl; rw [← matrixIdentity_30]; exact h α β e h₀⟩

theorem FamDegNatDegreeTruncData.mul {p p' : K[X]} {d d' : ℕ} (h : FamDegNatDegreeTruncData a p d) (h' : FamDegNatDegreeTruncData a p' d') : FamDegNatDegreeTruncData a (p * p') (d + d') where
  deg := natDegree_mul_le.trans (add_le_add h.deg h'.deg)
  comap_eq e e' he := by
    rw [← eIdentity_2 p (e' := e + d') (by have := h'.deg; omega), ← comapEqV,
      h.comap_eq _ _ (by omega), h'.comap_eq _ _ rfl]

theorem FamDegNatDegreeTruncData.pow {p : K[X]} (h : FamDegNatDegreeTruncData a p 1) (n : ℕ) : FamDegNatDegreeTruncData a (p ^ n) n := by
  induction n with
  | zero => simpa using FamDegNatDegreeTruncData.ackMembership
  | succ n ih => exact pow_succ p n ▸ ih.mul h

theorem FamDegNatDegreeTruncData.inlMemInr {J : Type} (s : Finset J) {p : J → K[X]} {d : J → ℕ} (h : ∀ j, FamDegNatDegreeTruncData a (p j) (d j)) :
    FamDegNatDegreeTruncData a (∏ j ∈ s, p j) (∑ j ∈ s, d j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using FamDegNatDegreeTruncData.ackMembership
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact (h j).mul ih

theorem FamDegNatDegreeTruncData.polynomialMvPolynomial_16 (h : a.IsSaturated) (n : ℕ) : FamDegNatDegreeTruncData a (X ^ n) n := by
  simpa using (FamDegNatDegreeTruncData.natDegreeNeEval h (α := 1) (β := 0) (by simp)).pow n

end ComapEqTruncTheory
end BinaryForms
end ArithmeticProofFramework
