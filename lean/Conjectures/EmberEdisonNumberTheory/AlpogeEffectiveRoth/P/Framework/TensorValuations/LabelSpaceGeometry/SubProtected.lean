module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.TensorValuations.LabelSpaceGeometry.ComapSubmodule
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.Q.WittVectorsAndTensors.TensorValuationMetrics.Module

@[expose] public section

open Finset Filter Topology

namespace ArithmeticProofFramework.SpaceAnalyticAtCondition

variable {V : Type} {X Y X' Y' : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (X' v)] [∀ v, Fintype (Y' v)]

def MvPolynomialSubmoduleSubgroupData (J : ℕ) (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop :=
  IsRationalTensorRestriction S (tensorKroneckerProduct (equalityTensor (A := Fin J) univ) T)

omit [∀ v, Fintype (X v)] in
theorem univSub_2 {A : Type} [Fintype A] [DecidableEq A] {J : ℕ} (h : Fintype.card A = J) :
    IsRationalTensorRestriction (equalityTensor (A := A) (univ : Finset V)) (equalityTensor (A := Fin J) univ) :=
  IsRationalTensorRestriction.sub' (fun _ => Fintype.equivFinOfCardEq h) fun x => by simp [equalityTensor]

theorem MvPolynomialSubmoduleSubgroupData.univUnivSub {A : Type} [Fintype A] [DecidableEq A] {J : ℕ} (hA : Fintype.card A = J)
    {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : IsRationalTensorRestriction S (tensorKroneckerProduct (equalityTensor (A := A) univ) T)) : MvPolynomialSubmoduleSubgroupData J S T :=
  h.trans ((univSub_2 hA).kroneckerMapEqTrace (IsRationalTensorRestriction.reflImpl T))

theorem MvPolynomialSubmoduleSubgroupData.left {J : ℕ} {S' : (∀ v, X' v) → ℚ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h' : IsRationalTensorRestriction S' S)
    (h : MvPolynomialSubmoduleSubgroupData J S T) : MvPolynomialSubmoduleSubgroupData J S' T := h'.trans h

theorem MvPolynomialSubmoduleSubgroupData.right {J : ℕ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {T' : (∀ v, Y' v) → ℚ} (h : MvPolynomialSubmoduleSubgroupData J S T)
    (h' : IsRationalTensorRestriction T T') : MvPolynomialSubmoduleSubgroupData J S T' := h.trans ((IsRationalTensorRestriction.reflImpl _).kroneckerMapEqTrace h')

protected theorem MvPolynomialSubmoduleSubgroupData.kroneckerMapEqTrace {J J' : ℕ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {S' : (∀ v, X' v) → ℚ}
    {T' : (∀ v, Y' v) → ℚ} (h : MvPolynomialSubmoduleSubgroupData J S T) (h' : MvPolynomialSubmoduleSubgroupData J' S' T') : MvPolynomialSubmoduleSubgroupData (J * J') (tensorKroneckerProduct S S') (tensorKroneckerProduct T T') := by
  refine MvPolynomialSubmoduleSubgroupData.univUnivSub (A := Fin J × Fin J') (by simp) ((IsRationalTensorRestriction.kroneckerMapEqTrace h h').trans ?_)
  refine IsRationalTensorRestriction.trans (T := tensorKroneckerProduct (tensorKroneckerProduct (equalityTensor (A := Fin J) univ) (equalityTensor (A := Fin J') univ)) (tensorKroneckerProduct T T')) ?_
    ((ofIsomorphicEquiv_6 univ).1.finrankBound.kroneckerMapEqTrace (IsRationalTensorRestriction.reflImpl _))
  exact IsRationalTensorRestriction.sub' (fun _ z => ((z.1.1, z.2.1), z.1.2, z.2.2)) fun x => by simp only [tensorKroneckerProduct]; ring

protected theorem MvPolynomialSubmoduleSubgroupData.finrankEqSubmodule {J : ℕ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : MvPolynomialSubmoduleSubgroupData J S T) (n : ℕ) :
    MvPolynomialSubmoduleSubgroupData (J ^ n) (tensorPower n S) (tensorPower n T) :=
  MvPolynomialSubmoduleSubgroupData.univUnivSub (A := Fin n → Fin J) (by simp) <| (IsRationalTensorRestriction.finrankEqSubmodule h n).trans <| (ofIsomorphicEquiv_2 _ _ n).1.finrankBound.trans <|
    (ofIsomorphicEquiv_3 univ n).1.finrankBound.kroneckerMapEqTrace (IsRationalTensorRestriction.reflImpl _)

theorem MvPolynomialSubmoduleSubgroupData.card [Nonempty V] (S : (∀ v, X v) → ℚ) {T : (∀ v, Y v) → ℚ} (hT : T ≠ 0) :
    MvPolynomialSubmoduleSubgroupData (Fintype.card (∀ v, X v)) S T := by
  classical
  refine MvPolynomialSubmoduleSubgroupData.univUnivSub (A := ∀ v, X v) rfl ((IsRationalTensorRestriction.mvPolynomialIdentity S id fun x _ => ⟨x, rfl⟩).trans ?_)
  have one : IsRationalTensorRestriction (fun _ : V → Unit => ∏ _v : V, (1 : ℚ)) T := IsRationalTensorRestriction.prodGt_7 (fun _ _ => 1) hT
  refine IsRationalTensorRestriction.trans (T := tensorKroneckerProduct (equalityTensor (A := ∀ v, X v) univ) fun _ : V → Unit => ∏ _v : V, (1 : ℚ)) ?_
    ((IsRationalTensorRestriction.reflImpl _).kroneckerMapEqTrace one)
  exact IsRationalTensorRestriction.sub' (fun _ a => (a, ())) fun x => by simp [tensorKroneckerProduct]

theorem pushInProof_6 (S : (∀ v, X v) → ℚ) : IsRationalTensorRestriction S (push id S) := by
  rcases isEmpty_or_nonempty (∀ v, X v) with hX | ⟨⟨x₀⟩⟩
  · exact ⟨fun _ _ _ => 0, fun x => isEmptyElim x⟩
  · exact IsRationalTensorRestriction.sub' (fun v a => Function.update x₀ v a) fun x => by simp [push]

theorem pushInProof_9 (S : (∀ v, X v) → ℚ) : IsRationalTensorRestriction (push id S) S := IsRationalTensorRestriction.sub' (fun v z => z v) fun _ => rfl

theorem matrixBound_171 [Inhabited V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h0 : T ≠ 0)
    (h : ∀ F : TensorValuation V, F.val (labelledTensor S id) ≤ F.val (labelledTensor T id)) {φ : MulUnusedSectionVarsTheory.DerivationConstLinOrdCases ℚ V → ℝ} (hφ : MulUnusedSectionVarsTheory.submoduleAddSubmonoid φ) :
    φ (MulUnusedSectionVarsTheory.matrixInProof_26 (push id S)) ≤ φ (MulUnusedSectionVarsTheory.matrixInProof_26 (push id T)) := by
  obtain ⟨F, hF⟩ := TensorValuation.logIdentity_8 hφ
  have differentiableOnEqExp := h F
  rw [hF, hF] at differentiableOnEqExp
  obtain ⟨t, ht⟩ := Function.ne_iff.1 (pushNeZero h0 (id : V → V))
  have hT := hφ.logBound_2 _ t ht
  rcases (hφ.valueNonneg_3 (MulUnusedSectionVarsTheory.matrixInProof_26 (push id S))).eq_or_lt with hS | hS
  · linarith
  · exact (Real.log_le_log_iff hS (by linarith)).1 differentiableOnEqExp

theorem subLeRexp [Nonempty V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h0 : T ≠ 0)
    (h : ∀ F : TensorValuation V, F.val (labelledTensor S id) ≤ F.val (labelledTensor T id)) (k : ℕ) :
    ∃ m J : ℕ, 0 < m ∧ J ≤ 2 ^ m ∧ MvPolynomialSubmoduleSubgroupData J (tensorPower (m * k) S) (tensorPower (m * k) T) := by
  inhabit V
  obtain ⟨t, ht⟩ := Function.ne_iff.1 (valueNeZero_8 (pushNeZero h0 (id : V → V)) k)
  obtain ⟨m, J, hm, hJImpl, R, hR, hsum⟩ := MulUnusedSectionVarsTheory.evalIdentity_3 (MulUnusedSectionVarsTheory.finrankEqSubmodule k (push id S)) (MulUnusedSectionVarsTheory.finrankEqSubmodule k (push id T)) ht
    fun φ hφ => by
      rw [hφ.pow, hφ.pow]
      exact pow_le_pow_left₀ (hφ.valueNonneg_3 _) (matrixBound_171 h0 h hφ) k
  refine ⟨m, J, hm, hJImpl, ?_⟩
  have evalEqFderiv : MvPolynomialSubmoduleSubgroupData J (tensorPower m (tensorPower k (push id S))) (tensorPower m (tensorPower k (push id T))) := by
    have := IsRationalTensorRestriction.mprInProof (S := R) (T := tensorPower m (tensorPower k (push id T))) hR
    rw [← hsum] at this
    exact this
  exact (evalEqFderiv.left ((ofIsomorphicEquiv S m k).1.finrankBound.trans (((pushInProof_6 S).finrankEqSubmodule k).finrankEqSubmodule m))).right
    ((((pushInProof_9 T).finrankEqSubmodule k).finrankEqSubmodule m).trans (ofIsomorphicEquiv T m k).2.finrankBound)

theorem MvPolynomialSubmoduleSubgroupData.detGtFromBlocks [Nonempty V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h0 : T ≠ 0) {N J : ℕ}
    (h : MvPolynomialSubmoduleSubgroupData J (tensorPower N S) (tensorPower N T)) (l r : ℕ) :
    MvPolynomialSubmoduleSubgroupData (J ^ l * Fintype.card (∀ v, X v) ^ r) (tensorPower (l * N + r) S) (tensorPower (l * N + r) T) :=
  ((((h.finrankEqSubmodule l).left (ofIsomorphicEquiv S l N).1.finrankBound).right (ofIsomorphicEquiv T l N).2.finrankBound).kroneckerMapEqTrace ((MvPolynomialSubmoduleSubgroupData.card S h0).finrankEqSubmodule r)).left
    (singleEqMul S _ r).1.finrankBound |>.right (singleEqMul T _ r).2.finrankBound

theorem powLeExp_2 {η : ℝ} {k m J l n : ℕ} (hk : 1 ≤ η * k) (hJImpl : J ≤ 2 ^ m) (hn : l * (m * k) ≤ n) :
    ((J ^ l : ℕ) : ℝ) ≤ Real.exp (η * n) := by
  have hη : 0 ≤ η := by
    by_contra hη
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have two : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hn' : (l : ℝ) * (m * k) ≤ n := by exact_mod_cast hn
  calc ((J ^ l : ℕ) : ℝ) ≤ ((2 : ℝ) ^ m) ^ l := by exact_mod_cast Nat.pow_le_pow_left hJImpl l
    _ ≤ (Real.exp 1 ^ m) ^ l := by gcongr
    _ = Real.exp (l * m) := by rw [← pow_mul, ← Real.exp_nat_mul, mul_one, Nat.cast_mul, mul_comm]
    _ ≤ Real.exp (η * n) := by
      refine Real.exp_le_exp.2 (le_trans ?_ (mul_le_mul_of_nonneg_left hn' hη))
      nlinarith [mul_le_mul_of_nonneg_left hk (mul_nonneg (Nat.cast_nonneg (α := ℝ) l) (Nat.cast_nonneg m))]

theorem expBound_57 [Nonempty V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h0 : T ≠ 0)
    (h : ∀ F : TensorValuation V, F.val (labelledTensor S id) ≤ F.val (labelledTensor T id)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∃ J : ℕ, (J : ℝ) ≤ Real.exp (η * n) ∧ MvPolynomialSubmoduleSubgroupData J (tensorPower n S) (tensorPower n T) := by
  obtain ⟨k, hk⟩ := exists_nat_ge (1 / (η / 2))
  rw [div_le_iff₀' (by positivity)] at hk
  have mvPolynomialInProof : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; norm_num at hk)
  obtain ⟨m, J, m0, hJImpl, hcov⟩ := subLeRexp h0 h k
  set c := Fintype.card (∀ v, X v)
  have hrestImpl : ∀ᶠ n : ℕ in atTop, ((c + 1 : ℝ) ^ (m * k)) ≤ Real.exp (η / 2 * n) :=
    (Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (half_pos hη))).eventually_ge_atTop _
  filter_upwards [hrestImpl] with n hn
  have hdivImpl : n / (m * k) * (m * k) + n % (m * k) = n := Nat.div_add_mod' n (m * k)
  refine ⟨_, ?_, hdivImpl ▸ hcov.detGtFromBlocks h0 (n / (m * k)) (n % (m * k))⟩
  have h1 := powLeExp_2 (l := n / (m * k)) hk hJImpl (Nat.div_mul_le_self n (m * k))
  have h2 : ((c ^ (n % (m * k)) : ℕ) : ℝ) ≤ (c + 1 : ℝ) ^ (m * k) := by
    have := (Nat.pow_le_pow_left (Nat.le_succ c) (n % (m * k))).trans
      (Nat.pow_le_pow_right c.succ_pos (Nat.mod_lt n (Nat.mul_pos m0 mvPolynomialInProof)).le)
    exact_mod_cast this
  rw [Nat.cast_mul, show η * n = η / 2 * n + η / 2 * n by ring, Real.exp_add]
  exact mul_le_mul h1 (h2.trans hn) (by positivity) (by positivity)

end ArithmeticProofFramework.SpaceAnalyticAtCondition
