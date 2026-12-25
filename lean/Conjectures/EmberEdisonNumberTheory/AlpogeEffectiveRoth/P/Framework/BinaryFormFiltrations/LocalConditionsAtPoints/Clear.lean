module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.BaseChange
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.SatTendstoAtTopCiSup
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.MaximalIdealMembership

@[expose] public section

open Polynomial TensorProduct
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.RatFuncOnePointTheory
open BinaryForms
variable {K : Type} [Field K]

section Module
variable {W : Type} [AddCommGroup W] [Module K W]
variable (K) in
def supIdentity (e : ℕ) : (Fin e → W) →ₗ[K] RatFunc K ⊗[K] W :=
  ∑ i : Fin e, TensorProduct.mk K (RatFunc K) W (mNePolynomial (X ^ (i : ℕ))) ∘ₗ LinearMap.proj i
theorem supIdentityEqAlgebraMap (e : ℕ) (x : Fin e → W) : supIdentity K e x = ∑ i : Fin e, mNePolynomial (X ^ (i : ℕ) : K[X]) ⊗ₜ x i := by
  simp only [supIdentity, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, mk_apply]

theorem supIdentityEqSum_2 {J : Type} [Fintype J] {e : ℕ} (f : J → K[X]) (t : Matrix (Fin e) J K)
    (ht : ∀ r j, t r j = (f j).coeff r) (x : J → W) (h : ∀ j, (f j).degree < e ∨ x j = 0) :
    supIdentity K e (arithmeticAction W t x) = ∑ j, mNePolynomial (f j) ⊗ₜ x j := by
  simp only [supIdentityEqAlgebraMap, arithmeticActionEqSum, tmul_sum, ← smul_tmul, ht]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases h j with hj | hj
  · rw [← sum_tmul]
    congr 1
    conv_rhs => rw [← (f j).sum_C_mul_X_pow_eq, ← sum_fin _ (by simp) hj, map_sum]
    exact Finset.sum_congr rfl fun r _ => by rw [map_mul, RatFunc.algebraMap_C, RatFunc.smul_eq_C_mul]
  · simp [hj]

theorem supIdentityIdentity_7 {q : K[X]} {e e' : ℕ} (h : e + q.natDegree ≤ e') (x : Fin e → W) :
    supIdentity K e' (arithmeticAction W (polyMulMatrix q e e') x) = mNePolynomial q • supIdentity K e x := by
  rw [supIdentityEqSum_2 (fun i : Fin e => q * X ^ (i : ℕ)) (polyMulMatrix q e e') (fun _ _ => rfl) x
    fun j => .inl (submoduleInProof_28.degreeStrictBound le_rfl (submoduleInProof_28.degreeLtE_2 j.2) h), supIdentityEqAlgebraMap, Finset.smul_sum]
  simp only [map_mul, smul_tmul', smul_eq_mul]

theorem supIdentityEqSum (c : K) (e : ℕ) (u : Fin e → W) :
    supIdentity K e (arithmeticAction W (symPowMatrix (toZeroMatrix (c : OnePoint K)) e) u) = ∑ j : Fin e, mNePolynomial ((X - C c) ^ (j : ℕ)) ⊗ₜ u j := by
  refine supIdentityEqSum_2 _ _ (fun r j => ?_) u fun j => .inl (submoduleInProof_28.degreeLtE (by simp [natDegree_pow]))
  simp [symPowMatrix, rowPolynomial, toZeroMatrix, sub_eq_add_neg]

theorem supIdentityArithmeticAction (c : K) (e : ℕ) (x : Fin e → W) : OnePointSubmoduleCondition c (supIdentity K e x) (arithmeticAction W (monomialRow (c, 1) e) x ()) := by
  rw [supIdentityEqAlgebraMap, arithmeticActionEqSum]
  exact sumMembership_15 _ fun i _ => by simpa [monomialRow] using evalInProof_12 c (X ^ (i : ℕ)) (x i)

theorem supIdentityIdentity_8 {e' : ℕ} (y : Fin e' → W) {q : K[X]} (hq : q ≠ 0) {c : ℤ} {e : ℕ}
    (he : (q.natDegree : ℤ) < c + e)
    (h : (RatFunc.X ^ c * (mNePolynomial q)⁻¹) • supIdentity K e' y ∈ submoduleRatFunc_2 OnePoint.infty (⊤ : Submodule K W)) :
    ∃ x : Fin e → W, supIdentity K e x = supIdentity K e' y := by
  refine ⟨arithmeticAction W (polyMulMatrix (1 : K[X]) e' e) y, ?_⟩
  rw [supIdentityEqSum_2 (fun j : Fin e' => (X : K[X]) ^ (j : ℕ)) (polyMulMatrix 1 e' e) (fun _ _ => by simp [polyMulMatrix]) y, supIdentityEqAlgebraMap]
  intro j
  refine (lt_or_ge (j : ℕ) e).imp submoduleInProof_28.degreeLtE_2 fun hj => (Module.forall_dual_apply_eq_zero_iff K _).1 fun φ => ?_
  have hφ := coneLam φ h
  rw [map_smul, supIdentityEqAlgebraMap, monomialIdentity, smul_eq_mul, mul_assoc, mul_comm _⁻¹, ← div_eq_mul_inv] at hφ
  set p := ∑ i : Fin e', φ (y i) • (X ^ (i : ℕ) : K[X]) with hp
  have hc : p.coeff j = φ (y j) := by simp [hp, finsetSum_coeff, coeff_X_pow, Fin.val_inj]
  rw [← hc]
  rcases eq_or_ne p 0 with h₀ | h₀
  · simp [h₀]
  · have := (ratFuncIffNatDegree c h₀ hq).1 hφ
    exact coeff_eq_zero_of_natDegree_lt (by omega)
end Module

variable {M : FiniteMassSubmoduleSystem.{0} K} {a : GradedFamily M}

def SupIdentityCondition_2 (a : GradedFamily M) (w : RatFunc K ⊗[K] M.W) : Prop := ∃ e, ∃ y ∈ (a e).1, w = supIdentity K e y

theorem SupIdentityCondition_2.hyHw (h : a.FamIsSaturatedCondition) {w w'} (hw : SupIdentityCondition_2 a w) (hw' : SupIdentityCondition_2 a w') (q q' : K[X]) :
    SupIdentityCondition_2 a (mNePolynomial q • w + mNePolynomial q' • w') := by
  obtain ⟨e, y, hy, rfl⟩ := hw
  obtain ⟨e', y', hy', rfl⟩ := hw'
  have he : e + q.natDegree ≤ e + q.natDegree + (e' + q'.natDegree) := by omega
  have heImpl : e' + q'.natDegree ≤ e + q.natDegree + (e' + q'.natDegree) := by omega
  exact ⟨_, _, add_mem (submoduleInProof_28.rangeNatDegreeLe h he ⟨y, hy, rfl⟩) (submoduleInProof_28.rangeNatDegreeLe h heImpl ⟨y', hy', rfl⟩),
    by rw [map_add, supIdentityIdentity_7 he, supIdentityIdentity_7 heImpl]⟩

theorem SupIdentityCondition_2.injRatFunc (h : a.IsSaturated) {c : K} {w} (hw : w ∈ submoduleRatFunc_2 (c : OnePoint K) (⊤ : Submodule K M.W))
    (h' : SupIdentityCondition_2 a (aevalIdentity c • w)) : SupIdentityCondition_2 a w := by
  obtain ⟨e, y, hy, he⟩ := h'
  have inj : ∀ {u u' : RatFunc K ⊗[K] M.W}, aevalIdentity c • u = aevalIdentity c • u' → u = u' := fun h =>
    smul_right_injective _ (aevalIdentityNeZero c) h
  cases e with
  | zero => exact ⟨0, y, hy, inj (by simp [he, supIdentityEqAlgebraMap])⟩
  | succ e =>
    have h₀ : arithmeticAction M.W (monomialRow (c, 1) (e + 1)) y () = 0 := (he ▸ supIdentityArithmeticAction c _ y).isomorphicImpl (aevalIdentity_142 hw)
    have hk : y ∈ (SubmoduleSystem.Sub.comap (M := M.toSubmoduleSystem) (monomialRow (c, 1) (e + 1)) ⊥).1 := funext fun _ => h₀
    rw [submoduleSystemSub_2 (by simp)] at hk
    obtain ⟨y', -, rfl⟩ := hk
    refine ⟨e, y', by rw [← h 1 (-c) e (by simp)]; exact hy, inj ?_⟩
    rw [he, matrixIdentity_30, supIdentityIdentity_7 (Nat.add_le_add_left natDegree_linear_le e), ← subEqAevalIdentity]
    simp [sub_eq_add_neg]

theorem SupIdentityCondition_2.squareAlt [IsAlgClosed K] (h : a.IsSaturated) {q : K[X]} (hq : q ≠ 0) {w}
    (hw : ∀ c, q.eval c = 0 → w ∈ submoduleRatFunc_2 (c : OnePoint K) (⊤ : Submodule K M.W)) (h' : SupIdentityCondition_2 a (mNePolynomial q • w)) :
    SupIdentityCondition_2 a w := by
  induction hn : q.natDegree generalizing q with
  | zero =>
    obtain ⟨r, rfl⟩ := natDegree_eq_zero.1 hn
    have := h'.hyHw h.mul h' (C r⁻¹) 0
    rwa [map_zero, zero_smul, add_zero, smul_smul, ← map_mul, ← C_mul, inv_mul_cancel₀ (C_ne_zero.1 hq), C_1, map_one,
      one_smul] at this
  | succ n ih =>
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_root q (degree_ne_of_natDegree_ne (n := 0) (by omega))
    obtain ⟨q', rfl⟩ := dvd_iff_isRoot.2 hc
    have hq' : q' ≠ 0 := right_ne_zero_of_mul hq
    rw [map_mul, subEqAevalIdentity, mul_smul] at h'
    refine ih hq' (fun c' hc' => hw c' (by simp [hc'])) (h'.injRatFunc h (nMembershipLinearMapMem (onePointMembership c q') (hw c hc))) ?_
    rw [natDegree_mul (X_sub_C_ne_zero c) hq', natDegree_X_sub_C] at hn
    omega

def clear (h : a.FamIsSaturatedCondition) : Submodule (RatFunc K) (RatFunc K ⊗[K] M.W) where
  carrier := {w | ∃ q : K[X], q ≠ 0 ∧ SupIdentityCondition_2 a (mNePolynomial q • w)}
  zero_mem' := ⟨1, one_ne_zero, 0, 0, zero_mem _, by rw [smul_zero, map_zero]⟩
  add_mem' := by
    rintro w w' ⟨q, hq, hw⟩ ⟨q', hq', hw'⟩
    refine ⟨q * q', mul_ne_zero hq hq', ?_⟩
    convert hw.hyHw h hw' q' q using 1
    simp only [smul_add, smul_smul, map_mul, mul_comm]
  smul_mem' := by
    rintro r w ⟨q, hq, hw⟩
    refine ⟨q * r.denom, mul_ne_zero hq r.denom_ne_zero, ?_⟩
    convert hw.hyHw h hw r.num 0 using 1
    simp only [smul_smul, map_mul, map_zero, zero_mul, zero_smul, add_zero, ← denomEqNum r]
    congr 1; ring

theorem strictMonoEqValuation [IsAlgClosed K] {w : RatFunc K ⊗[K] M.W}
    (hw : ∀ c : K, w ∈ submoduleRatFunc_2 (c : OnePoint K) (⊤ : Submodule K M.W)) : ∃ e y, w = supIdentity K e y := by
  have hs : GradedFamily.IsSaturated (M := M) fun _ => ⊤ := fun _ _ _ _ => SubmoduleSystem.Sub.subEqTop_2 _
  have : w ∈ clear hs.mul := by
    clear hw
    induction w with
    | add _ _ h h' => exact add_mem h h'
    | tmul r x =>
      have : (1 : RatFunc K) ⊗ₜ[K] x ∈ clear hs.mul := ⟨1, one_ne_zero, 1, fun _ => x, trivial, by simp [supIdentityEqAlgebraMap]⟩
      simpa [smul_tmul'] using Submodule.smul_mem _ r this
  obtain ⟨q, hq, h⟩ := this
  obtain ⟨e, y, -, h⟩ := h.squareAlt hs hq fun c _ => hw c
  exact ⟨e, y, h⟩

def analyticAtIdentity (A : M.Sub Unit) : Submodule K M.W := A.1.comap (LinearMap.pi fun _ => LinearMap.id)
theorem iffIffSub_4 {A : M.Sub Unit} {x : M.W} : x ∈ analyticAtIdentity A ↔ (fun _ => x) ∈ A.1 := Iff.rfl
theorem hALe {A B : M.Sub Unit} (h : A ≤ B) : analyticAtIdentity A ≤ analyticAtIdentity B := Submodule.comap_mono h
theorem uLeV {A B : M.Sub Unit} (h : ∀ x ∈ analyticAtIdentity A, x ∈ analyticAtIdentity B) : A ≤ B := fun x hx => h (x ()) hx

theorem iffOrderEmbOfFin [IsAlgClosed K] (𝔟 : SaturatedFamily M) {s : K} {w} (hw : w ∈ clear 𝔟.sat.mul) {x : M.W} (hx : OnePointSubmoduleCondition s w x) :
    x ∈ analyticAtIdentity (𝔟.fiber (s, 1)) := by
  obtain ⟨q, hq, h⟩ := hw
  obtain ⟨q', e', hq'⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd q hq s
  rw [e', map_mul, mul_smul] at h
  have hvImpl := evalInProof_8 q' hx
  obtain ⟨e, y, hy, he⟩ := h.squareAlt 𝔟.sat (pow_ne_zero _ (X_sub_C_ne_zero s)) fun c hc => by
    obtain rfl : c = s := by
      rw [eval_pow] at hc
      simpa [sub_eq_zero] using pow_eq_zero_iff'.1 hc |>.1
    exact wMemOnePoint hvImpl
  have hy' : arithmeticAction M.W (monomialRow (s, 1) e) y () ∈ analyticAtIdentity (𝔟.fiber (s, 1)) :=
    hALe (le_iSup (fun e => (𝔟.b e).map (monomialRow (s, 1) e)) e) ⟨y, hy, rfl⟩
  rw [he] at hvImpl
  rw [← hvImpl.isomorphicImpl (supIdentityArithmeticAction s e y)] at hy'
  exact (Submodule.smul_mem_iff _ fun h₀ => hq' (dvd_iff_isRoot.2 h₀)).1 hy'

end ArithmeticProofFramework.ResidueGeometry.RatFuncOnePointTheory
