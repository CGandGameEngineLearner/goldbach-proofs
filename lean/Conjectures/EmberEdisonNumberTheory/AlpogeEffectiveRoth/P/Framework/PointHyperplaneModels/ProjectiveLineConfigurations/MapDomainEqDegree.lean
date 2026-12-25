module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.OnePointInfty
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.AppSub
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.MaximalIdealMembership

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework.BinaryForms
namespace FinRotateCeilSubNatCastTheory
open SubmoduleSystem.Sub FiniteMassSubmoduleSystem
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem arithmeticActionMembership_10 (t : Matrix κ ι K) {S : M.Sub Unit} {x : ι → M.W} (hx : x ∈ (piSubspace fun _ : ι => S).1) :
    arithmeticAction M.W t x ∈ (piSubspace fun _ : κ => S).1 := by
  refine (iffEquivIdentity _ _).2 fun k => ?_
  have e : (fun _ : Unit => arithmeticAction M.W t x k) = ∑ i, t k i • fun _ : Unit => x i := by
    funext; simp [arithmeticActionEqSum]
  rw [e]
  exact S.1.sum_mem fun i _ => S.1.smul_mem _ ((iffEquivIdentity _ _).1 hx i)

theorem xMembership_23 [DecidableEq ι] {t : Matrix ι ι K} (ht : t.det ≠ 0) {S : M.Sub Unit} {x : ι → M.W}
    (hx : arithmeticAction M.W t x ∈ (piSubspace fun _ : ι => S).1) : x ∈ (piSubspace fun _ : ι => S).1 := by
  have := arithmeticActionMembership_10 t⁻¹ hx
  rwa [arithmeticActionIdentity_4, Matrix.nonsing_inv_mul t ht.isUnit, arithmeticActionEqEval] at this

theorem subBound_3 (t : Matrix κ ι K) (A : M.Sub ι) : rank (M := M) (A.map t) ≤ rank A := by
  rw [rank_eq_rank_map_add_rank_inf_ker t A]
  exact le_add_of_nonneg_right (valueNonneg_5 _)

theorem comapSubmoduleSupLeLe (t : Matrix κ ι K) {A : M.Sub ι} {B Z : M.Sub κ} (h : A.map t ≤ B ⊔ Z) :
    rank A ≤ rank (M := M) (A ⊓ Z.comap t) + rank B := by
  have h₁ := rank_eq_rank_map_add_rank_inf_ker t A
  have h₂ := rank_eq_rank_map_add_rank_inf_ker t (A ⊓ Z.comap t)
  have h₃ := rank_sup_add_rank_inf (M := M) (A.map t) Z
  have h₄ := rank_sup_add_rank_inf B Z
  have h₅ := powLePowLeftSuccLeSuccLe (M := M) (sup_le h le_sup_right)
  have h₆ := valueNonneg_5 (B ⊓ Z)
  rw [comapSubmoduleIdentity_2, inf_assoc, inf_eq_right.2 (monotoneSetoid t (bot_le : ⊥ ≤ Z))] at h₂
  linarith

theorem mulAddMulAssocLe {g g' : Matrix (Fin 2) (Fin 2) K} (hg' : g'.det ≠ 0) {c : K} (h : g 0 = c • g' 0)
    {A : ℕ → M.Sub Unit} (hA : Monotone A) (e : ℕ) : submoduleInProof_28.maximalIdealMembership g A e ≤ submoduleInProof_28.maximalIdealMembership g' A e := by
  have hl : rowPolynomial g 0 = C c * rowPolynomial g' 0 := by simp [rowPolynomial, h, mul_add, mul_assoc]
  have := submoduleInProof_28.matrixBound_27 g hg' LinearMap.id (e := e) (e' := e) id (fun _ _ hr => hA hr) fun i hi =>
    ⟨C c ^ i * rowPolynomial g 1 ^ (e - 1 - i), submoduleInProof_28.degreeStrictBound (m := 0) (by rw [← C_pow, natDegree_C]) (submoduleInProof_28.degreeLtSub g hi) le_rfl, by
      simp only [submoduleInProof_28.linearIndependentMemSubmodule, hl, mul_pow, LinearMap.id_apply, id]; ring⟩
  rwa [submoduleInProof_28.matrixEqOne_23, SubmoduleSystem.Sub.matrixEqS] at this

theorem rangeBound_14 {a : GradedFamily M} {p : K × K} (hp : p ≠ 0)
    (h : ∀ e, (a (e + 1)).comap (linearMulMatrix p.2 (-p.1) e) ≤ a e) (e : ℕ) :
    rank (a e) ≤ ∑ r ∈ Finset.range e, rank (M := M) ((a (r + 1)).map (monomialRow p (r + 1))) := by
  induction e with
  | zero => rw [sIdentity_2 (a 0) ⊥, FiniteMassSubmoduleSystem.rank_bot, Finset.sum_range_zero]
  | succ e ih =>
    rw [Finset.sum_range_succ, rank_eq_rank_map_add_rank_inf_ker (monomialRow p (e + 1)), submoduleSystemSub_2 hp, inf_comm, ← comapSubmoduleEqSub]
    linarith [subBound_3 (linearMulMatrix p.2 (-p.1) e) ((a (e + 1)).comap (linearMulMatrix p.2 (-p.1) e)), powLePowLeftSuccLeSuccLe (h e)]

theorem mulEqEval_2 (s : K) {q : K[X]} {e e' : ℕ} (h : e + q.natDegree ≤ e') :
    monomialRow (s, 1) e' * polyMulMatrix q e e' = q.eval s • monomialRow (s, 1) e := by
  ext _ i
  have hd : (q * X ^ (i : ℕ)).natDegree < e' :=
    (natDegree_mul_le.trans (add_le_add le_rfl (natDegree_X_pow_le i))).trans_lt (by omega)
  have := eval_eq_sum_range' hd s
  rw [eval_mul, eval_pow, eval_X, Finset.sum_range] at this
  simp [Matrix.mul_apply, monomialRow, polyMulMatrix, this, mul_comm]

variable {k : ℕ} (D : Data M k)

def matrixMatrix_14 (i : ℕ) : K[X] := ∏ v, rowPolynomial (D.g v) 0 ^ i

theorem natDegreeLeCard (s : Finset (Fin k)) (i : ℕ) : (∏ v ∈ s, rowPolynomial (D.g v) 0 ^ i).natDegree ≤ s.card * i :=
  (Polynomial.natDegree_prod_le _ _).trans
    ((Finset.sum_le_card_nsmul _ _ i fun _ _ => submoduleInProof_28.natDegreeLeN _ 0 i).trans_eq (smul_eq_mul ..))

theorem natDegreeLeMul (i : ℕ) : (matrixMatrix_14 D i).natDegree ≤ k * i := by
  simpa [matrixMatrix_14] using natDegreeLeCard D Finset.univ i

def mapDomainEqDegree (S : M.Sub Unit) (i : ℕ) : GradedFamily M := fun e =>
  (D.sections (k * i + e) ⊓ piSubspace fun _ => S).comap (polyMulMatrix (matrixMatrix_14 D i) e (k * i + e))

theorem xMembership_17 {S : M.Sub Unit} {i e : ℕ} {x : Fin e → M.W} (hS : x ∈ (piSubspace fun _ => S).1)
    (hx : ∀ v, x ∈ (submoduleInProof_28.maximalIdealMembership (D.g v) (fun r => (D.z v).step (D.R v - (i + r : ℕ))) e).1) : x ∈ (mapDomainEqDegree D S i e).1 := by
  refine submoduleSystemIffArithmeticAction.2 ⟨ComapEqTruncTheory.iffKeyInf.2 fun v => ?_, arithmeticActionMembership_10 _ hS⟩
  refine submoduleInProof_28.matrixBound_27 (D.g v) (D.det v) (A' := fun r => (D.z v).step (D.R v - r))
    (LinearMap.mulLeft K (matrixMatrix_14 D i)) (fun r => i + r) (fun r r' hr => (D.z v).anti ?_) (fun r hr => ?_)
    ⟨x, hx v, rfl⟩
  · exact sub_le_sub_left (by exact_mod_cast hr) _
  · have hd := natDegreeLeCard D (Finset.univ.erase v) i
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin] at hd
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by have := v.2; omega⟩
    refine ⟨_, submoduleInProof_28.degreeStrictBound hd (submoduleInProof_28.degreeLtSub (D.g v) hr) (by simp only [add_mul, add_tsub_cancel_right]; omega), ?_⟩
    rw [LinearMap.mulLeft_apply, matrixMatrix_14, ← Finset.mul_prod_erase _ _ (Finset.mem_univ v), submoduleInProof_28.linearIndependentMemSubmodule]
    ring

variable [Infinite K]

theorem evalNeZero_10 : ∃ s : K, ∀ v, (rowPolynomial (D.g v) 0).eval s ≠ 0 := by
  have h : ∏ v, rowPolynomial (D.g v) 0 ≠ 0 := Finset.prod_ne_zero_iff.2 fun v _ h => D.det v (by
    have h₀ := congrArg (fun p : Polynomial K => p.coeff 0) h
    have h₁ := congrArg (fun p : Polynomial K => p.coeff 1) h
    simp only [rowPolynomial, coeff_add, coeff_C_mul, coeff_X_zero, coeff_X_one, coeff_C_zero, coeff_zero, coeff_C_succ,
      mul_zero, zero_add, mul_one, add_zero] at h₀ h₁
    simp [Matrix.det_fin_two, h₀, h₁])
  obtain ⟨s, hs⟩ := (finite_setOfPred_isRoot h).exists_notMem
  rw [Set.mem_ofPred_eq, IsRoot, eval_prod] at hs
  exact ⟨s, fun v => Finset.prod_ne_zero_iff.1 hs v (Finset.mem_univ v)⟩

theorem rangeBound_17 (S : M.Sub Unit) (i : ℕ) {p : K × K} (hp : p ≠ 0) (e : ℕ) :
    rank (mapDomainEqDegree D S i e) ≤ ∑ r ∈ Finset.range e, rank (M := M) (S ⊓ (D.saturatedFiltration.fiber p).step (D.sumR - (k * i + r : ℕ))) := by
  obtain ⟨s, hs⟩ := evalNeZero_10 D
  have hs₀ : ((s, 1) : K × K) ≠ 0 := by simp
  have hoff : D.subalgebraMvPolynomial (-s, -1) := ⟨by simp, fun v h => hs v (by
    simp only [Data.natDegreeNeEval] at h
    simp only [rowPolynomial, eval_add, eval_mul, eval_C, eval_X]
    linear_combination -h)⟩
  have hd := natDegreeLeMul D i
  refine (rangeBound_14 hs₀ (fun e => ?_) e).trans (Finset.sum_le_sum fun r _ => ?_)
  · have comm : polyMulMatrix (matrixMatrix_14 D i) (e + 1) (k * i + e + 1) * linearMulMatrix 1 (-s) e =
        linearMulMatrix 1 (-s) (k * i + e) * polyMulMatrix (matrixMatrix_14 D i) e (k * i + e) := by
      have h₁ : (C (1 : K) * X + C (-s)).natDegree ≤ 1 := natDegree_linear_le
      simp only [matrixIdentity_30, submoduleInProof_28.matrixIdentity_180]
      rw [submoduleInProof_28.matrixIdentity_164 _ _ _ fun j hj => submoduleInProof_28.degreeStrictBound h₁ (submoduleInProof_28.degreeLtE_2 hj) le_rfl,
        submoduleInProof_28.matrixIdentity_164 _ _ _ fun j hj => submoduleInProof_28.degreeStrictBound hd (submoduleInProof_28.degreeLtE_2 hj) (by omega),
        ← LinearMap.mulLeft_mul, ← LinearMap.mulLeft_mul, mul_comm (matrixMatrix_14 D i)]
    intro x hx
    have hx' : arithmeticAction M.W (linearMulMatrix 1 (-s) (k * i + e)) (arithmeticAction M.W (polyMulMatrix (matrixMatrix_14 D i) e (k * i + e)) x) ∈
        (D.sections (k * i + e + 1) ⊓ piSubspace fun _ => S).1 := by
      rw [arithmeticActionIdentity_4, ← comm, ← arithmeticActionIdentity_4]
      exact hx
    exact ⟨(D.comapSubmoduleIdentity_5 (α := 1) (β := -s) hoff _).le hx'.1, (GradedFamily.famGt_2 S 1 (-s) _ (by simp)).le hx'.2⟩
  · let 𝔟 := (D.saturatedHull (k * i + r + 1)).degreeOfLeN (SaturatedFamily.const S)
    have h₁ : (mapDomainEqDegree D S i (r + 1)).map (monomialRow (s, 1) (r + 1)) ≤ 𝔟.fiber (s, 1) := by
      have hc : (matrixMatrix_14 D i).eval s ≠ 0 := by
        rw [matrixMatrix_14, eval_prod]
        exact Finset.prod_ne_zero_iff.2 fun v _ => by rw [eval_pow]; exact pow_ne_zero _ (hs v)
      rw [← smulMemMapSmulEq hc.isUnit, ← mulEqEval_2 s (e' := k * i + (r + 1)) (by omega), ← SubmoduleSystem.Sub.hIdentity]
      refine le_iSup_of_le (k * i + r + 1) (monoIdentity _ ((comapSubmoduleLeB _ _).trans ?_))
      exact inf_le_inf_right _ (D.leRflMonotoneLe le_rfl)
    have h₂ : 𝔟.fiber p ≤ S ⊓ (D.saturatedFiltration.fiber p).step (D.sumR - (k * i + r : ℕ)) := by
      refine le_inf ((SaturatedFamily.iSupMonoSubmoduleSystemLe (fun _ => inf_le_right) p).trans_eq (SaturatedFamily.constEqS S p)) ?_
      have : D.sectionCoeffCountAt (D.sumR - (k * i + r : ℕ)) = k * i + r + 1 := by
        rw [Data.sectionCoeffCountAt, Int.ceil_sub_natCast, Int.ceil_natCast]
        omega
      rw [Data.stepIdentity_4, this]
      exact SaturatedFamily.iSupMonoSubmoduleSystemLe (fun _ => inf_le_left) p
    exact (powLePowLeftSuccLeSuccLe h₁).trans (((𝔟.tendstoNhdsUniqueEq hs₀).trans (𝔟.tendstoNhdsUniqueEq hp).symm).trans_le (powLePowLeftSuccLeSuccLe h₂))

end FinRotateCeilSubNatCastTheory
end ArithmeticProofFramework.BinaryForms
