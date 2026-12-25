module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.MaximalIdealMembership

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace BinaryForms
namespace submoduleInProof_28
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {q : ℕ}

def basisMonomialsConstr (K : Type) [Field K] (q r : ℕ) : K[X] →ₗ[K] K[X] :=
  (basisMonomials K).constr K fun i => if i % q = r then X ^ (i / q) else 0
def linearMapMulLeft_2 (K : Type) [Field K] (q r : ℕ) : K[X] →ₗ[K] K[X] :=
  LinearMap.mulLeft K (X ^ r) ∘ₗ (expand K q).toLinearMap

theorem expandIdentity_3 (r : ℕ) (f : K[X]) : linearMapMulLeft_2 K q r f = X ^ r * expand K q f := rfl

theorem powIdentity_387 (r i : ℕ) : basisMonomialsConstr K q r (X ^ i) = if i % q = r then X ^ (i / q) else 0 := by
  have := (basisMonomials K).constr_basis K (fun i => if i % q = r then (X : K[X]) ^ (i / q) else 0) i
  simpa only [basisMonomialsConstr, coe_basisMonomials, monomial_one_right_eq_X_pow] using this

theorem sEqT_4 {S T : K[X] →ₗ[K] K[X]} (h : ∀ i, S (X ^ i) = T (X ^ i)) : S = T :=
  (basisMonomials K).ext fun i => by simpa only [coe_basisMonomials, monomial_one_right_eq_X_pow] using h i

theorem addIff_30 {r : ℕ} (hr : r < q) (i j : ℕ) : i = q * j + r ↔ i % q = r ∧ j = i / q := by
  constructor
  · rintro rfl
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr]
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact (Nat.div_add_mod i q).symm

theorem coeffIdentity_120 {r : ℕ} (hr : r < q) (f : K[X]) (j : ℕ) : (basisMonomialsConstr K q r f).coeff j = f.coeff (q * j + r) := by
  have : lcoeff K j ∘ₗ basisMonomialsConstr K q r = lcoeff K (q * j + r) := (basisMonomials K).ext fun i => by
    simp only [coe_basisMonomials, monomial_one_right_eq_X_pow, LinearMap.comp_apply, lcoeff_apply, powIdentity_387,
      coeff_X_pow, eq_comm (a := q * j + r), addIff_30 hr]
    split_ifs with h <;> simp_all [coeff_X_pow]
  exact LinearMap.congr_fun this f

theorem getIdentity {r : ℕ} (hr : r < q) (e : ℕ) : comapEqValuation K q r e = matrixInProof_279 (basisMonomialsConstr K q r) e _ := by
  ext j i
  simp [comapEqValuation, matrixInProof_279, coeffIdentity_120 hr, coeff_X_pow, eq_comm]

theorem addIff_16 {r : ℕ} (hr : r < q) (e j : ℕ) : j < (e + q - 1 - r) / q ↔ q * j + r < e := by
  rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le (by omega), add_mul, mul_comm j q]
  omega

theorem degreeStrictBound_2 {r : ℕ} (hr : r < q) {f : K[X]} {e e' : ℕ} (hf : f.degree < e) (h : ∀ j, q * j + r < e → j < e') :
    (basisMonomialsConstr K q r f).degree < e' :=
  (degree_lt_iff_coeff_zero _ _).2 fun j hj => by
    rw [coeffIdentity_120 hr]
    exact (degree_lt_iff_coeff_zero _ _).1 hf _ (not_lt.1 fun h' => (h j h').not_ge hj)

theorem expandEqMul_3 (hq : 0 < q) (r : ℕ) (a f : K[X]) : basisMonomialsConstr K q r (expand K q a * f) = a * basisMonomialsConstr K q r f := by
  induction a using Polynomial.induction_on' with
  | add a b ha hb => simp only [map_add, add_mul, ha, hb]
  | monomial n c =>
    have : basisMonomialsConstr K q r ∘ₗ LinearMap.mulLeft K (X ^ (q * n)) = LinearMap.mulLeft K (X ^ n) ∘ₗ basisMonomialsConstr K q r :=
      sEqT_4 fun i => by
        simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, ← pow_add, powIdentity_387, Nat.mul_add_mod,
          Nat.mul_add_div hq, mul_ite, mul_zero]
    have := LinearMap.congr_fun this f
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply] at this
    rw [← C_mul_X_pow_eq_monomial, map_mul (expand K q), map_pow (expand K q), expand_C, expand_X,
      ← pow_mul, mul_assoc, mul_assoc, ← smul_eq_C_mul, ← smul_eq_C_mul, map_smul, this]

theorem sumEqLinearMap (hq : 0 < q) : ∑ r : Fin q, linearMapMulLeft_2 K q r ∘ₗ basisMonomialsConstr K q r = LinearMap.id :=
  sEqT_4 fun i => by
    rw [LinearMap.sum_apply, Finset.sum_eq_single ⟨i % q, Nat.mod_lt i hq⟩ (fun r _ h => ?_) (by simp)]
    · simp [powIdentity_387, expandIdentity_3, ← pow_mul, ← pow_add, Nat.mod_add_div]
    · rw [LinearMap.comp_apply, powIdentity_387, ite_eq_right fun h' => h (Fin.ext h'.symm), map_zero]

theorem frameIff {a : GradedFamily M} {e : ℕ} {x : Fin e → M.W} :
    x ∈ (a.pull q e).1 ↔ ∀ r : Fin q, arithmeticAction M.W (comapEqValuation K q r e) x ∈ (a _).1 := by
  refine ⟨fun h r => (iInf_le (fun r : Fin q => (a _).comap (comapEqValuation K q r e)) r :) h, fun h => ?_⟩
  rw [GradedFamily.pull, ← Finset.inf_univ_eq_iInf]
  exact (SubmoduleSystem.Sub.infIdentity _ _).ge (Submodule.mem_finsetInf.2 fun r _ => h r)

theorem sumIdentity_238 (hq : 0 < q) (T : K[X] →ₗ[K] K[X]) (e e' : ℕ) :
    matrixInProof_279 T e e' = ∑ r : Fin q, matrixInProof_279 (T ∘ₗ linearMapMulLeft_2 K q r) ((e + q - 1 - r) / q) e' * comapEqValuation K q r e := by
  have : T = ∑ r : Fin q, (T ∘ₗ linearMapMulLeft_2 K q r) ∘ₗ basisMonomialsConstr K q r := LinearMap.ext fun f => by
    conv_lhs => rw [← LinearMap.id_apply (R := K) f, ← sumEqLinearMap hq, LinearMap.sum_apply, map_sum]
    rw [LinearMap.sum_apply]; rfl
  conv_lhs => rw [this, matrixIdentity_343]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [getIdentity r.2, matrixIdentity_164 _ _ _ fun i hi => degreeStrictBound_2 r.2 (degreeLtE_2 hi) fun j => (addIff_16 r.2 e j).2]

theorem pullBound (hq : 0 < q) {a : GradedFamily M} (T : K[X] →ₗ[K] K[X]) {e e' : ℕ} {B : M.Sub (Fin e')}
    (h : ∀ r < q, (a ((e + q - 1 - r) / q)).map (matrixInProof_279 (T ∘ₗ linearMapMulLeft_2 K q r) _ e') ≤ B) :
    (a.pull q e).map (matrixInProof_279 T e e') ≤ B := by
  rintro _ ⟨x, hx, rfl⟩
  rw [sumIdentity_238 hq, arithmeticActionIdentity_44]
  refine Submodule.sum_mem _ fun r _ => ?_
  rw [arithmeticActionIdentity]
  exact h r r.2 ⟨_, frameIff.1 hx r, rfl⟩

theorem pullInProof_4 {a : GradedFamily M} {e : ℕ} {B : M.Sub (Fin e)}
    (h : ∀ r < q, B.map (matrixInProof_279 (basisMonomialsConstr K q r) e _) ≤ a ((e + q - 1 - r) / q)) : B ≤ a.pull q e :=
  le_iInf fun r => by rw [getIdentity r.2]; exact SubmoduleSystem.Sub.comapSubmoduleIff.1 (h r r.2)

theorem pullBound_2 {a b : GradedFamily M} {e : ℕ} (h : ∀ r < q, a ((e + q - 1 - r) / q) ≤ b _) : a.pull q e ≤ b.pull q e :=
  iInf_mono fun r => SubmoduleSystem.Sub.monotoneSetoid _ (h r r.2)

theorem pullBound_3 (hq : 0 < q) {a : GradedFamily M} (h : a.FamIsSaturatedCondition) {u : K[X]} {e e' : ℕ} (he : e + u.natDegree ≤ e') :
    (a.pull q e).map (polyMulMatrix u e e') ≤ a.pull q e' := by
  refine pullInProof_4 fun r hr => ?_
  rw [matrixIdentity_180, matrixIdentity_367 _ _ _ fun i hi => degreeStrictBound le_rfl (degreeLtE_2 hi) he]
  refine pullBound hq _ fun s hs => ?_
  have op : (basisMonomialsConstr K q r ∘ₗ LinearMap.mulLeft K u) ∘ₗ linearMapMulLeft_2 K q s =
      LinearMap.mulLeft K (basisMonomialsConstr K q r (u * X ^ s)) := LinearMap.ext fun f => by
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, expandIdentity_3]
    rw [← mul_assoc, mul_comm, expandEqMul_3 hq, mul_comm]
  rw [op, ← matrixIdentity_180]
  rcases eq_or_ne (basisMonomialsConstr K q r (u * X ^ s)) 0 with h0 | h0
  · rintro _ ⟨x, -, rfl⟩
    rw [h0, show polyMulMatrix (0 : K[X]) _ _ = 0 by ext; simp [polyMulMatrix], arithmeticActionEqZero]
    exact zero_mem _
  obtain ⟨n, hn⟩ : ∃ n, n = (e + q - 1 - s) / q := ⟨_, rfl⟩
  rcases n with _ | n
  · rw [← hn]
    rintro _ ⟨x, -, rfl⟩
    rw [Subsingleton.elim x 0, map_zero]
    exact zero_mem _
  refine rangeNatDegreeLe h ?_
  have h₁ : q * n + s < e := (addIff_16 hs e n).1 (by omega)
  have h₂ : q * (basisMonomialsConstr K q r (u * X ^ s)).natDegree + r ≤ u.natDegree + s := by
    have := leadingCoeff_ne_zero.2 h0
    rw [leadingCoeff, coeffIdentity_120 hr] at this
    exact (le_natDegree_of_ne_zero this).trans (natDegree_mul_le.trans (by simp))
  have := (addIff_16 hr e' (n + (basisMonomialsConstr K q r (u * X ^ s)).natDegree)).2 (by rw [mul_add]; omega)
  omega

def ExpandCondition (K : Type) [Field K] (q : ℕ) : Prop :=
  0 < q ∧ ∀ α β : K, (C α * X + C β) ^ q = expand K q (C (α ^ q) * X + C (β ^ q))

theorem pullIsSaturated (hq : ExpandCondition K q) {a : GradedFamily M} (h : a.IsSaturated) (hm : a.FamIsSaturatedCondition) : (a.pull q).IsSaturated := by
  intro α β e hNeInProof
  rw [matrixIdentity_30]
  refine le_antisymm (pullInProof_4 fun r hr => ?_)
    (SubmoduleSystem.Sub.comapSubmoduleIff.1 (pullBound_3 hq.1 hm (Nat.add_le_add_left natDegree_linear_le e)))
  have hne' : (α ^ q, β ^ q) ≠ 0 := fun h0 => hNeInProof (by
    rw [Prod.ext_iff] at h0 ⊢
    exact ⟨pow_eq_zero_iff hq.1.ne' |>.1 h0.1, pow_eq_zero_iff hq.1.ne' |>.1 h0.2⟩)
  have idx : (e + q - 1 - r) / q + 1 = (e + q + q - 1 - r) / q := by
    rw [show e + q + q - 1 - r = e + q - 1 - r + q by omega, Nat.add_div_right _ hq.1]
  have lin : (C α * X + C β).natDegree ≤ 1 := natDegree_linear_le
  rw [← h _ _ _ hne', ← SubmoduleSystem.Sub.comapSubmoduleIff, matrixIdentity_30, matrixIdentity_180 (C (α ^ q) * X + C (β ^ q)), idx,
    matrixIdentity_367 _ _ _ fun i hi => degreeStrictBound_2 hr (degreeLtE_2 hi) fun j => (addIff_16 hr e j).2]
  have op : LinearMap.mulLeft K (C (α ^ q) * X + C (β ^ q)) ∘ₗ basisMonomialsConstr K q r =
      basisMonomialsConstr K q r ∘ₗ LinearMap.mulLeft K ((C α * X + C β) ^ (q - 1) * (C α * X + C β)) := LinearMap.ext fun f => by
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
    rw [← pow_succ, Nat.sub_add_cancel hq.1, hq.2, expandEqMul_3 hq.1]
  have deg : ((C α * X + C β) ^ (q - 1)).natDegree ≤ q - 1 := by simpa using natDegree_pow_le_of_le (q - 1) lin
  have totalDegreeLeMul := natDegree_mul_le (p := (C α * X + C β) ^ (q - 1)) (q := C α * X + C β)
  rw [op, ← matrixIdentity_367 _ _ _ fun i hi => degreeStrictBound le_rfl (degreeLtE_2 hi) (show _ ≤ e + q by omega), ← matrixIdentity_180,
    ← eIdentity_13 _ _ (e' := e + 1) _ (by omega), ← getIdentity hr, SubmoduleSystem.Sub.comapSubmoduleIff]
  refine le_trans ?_ (iInf_le (fun r : Fin q => (a _).comap (comapEqValuation K q r (e + q))) ⟨r, hr⟩)
  exact (SubmoduleSystem.Sub.monoIdentity _ (SubmoduleSystem.Sub.comapSubmoduleIff.2 le_rfl)).trans (pullBound_3 hq.1 hm (by omega))

theorem pullLeS (hq : 0 < q) {a : GradedFamily M} (p : K × K) (e : ℕ) {S : M.Sub Unit}
    (h : ∀ n, (a n).map (monomialRow (p.1 ^ q, p.2 ^ q) n) ≤ S) : (a.pull q e).map (monomialRow p e) ≤ S := by
  have : monomialRow p e = ∑ r : Fin q, (p.1 ^ (r : ℕ) * p.2 ^ (e - 1 - r - q * ((e + q - 1 - r) / q - 1))) •
      (monomialRow (p.1 ^ q, p.2 ^ q) ((e + q - 1 - r) / q) * comapEqValuation K q r e) := by
    ext _ i
    have hr := Nat.mod_lt i hq
    have hi := (Nat.div_add_mod i q).symm
    have hj := (addIff_16 hr e (i / q)).2 (hi ▸ i.2)
    rw [Matrix.sum_apply, Finset.sum_eq_single ⟨i % q, hr⟩ (fun r _ h => ?_) (by simp), Matrix.smul_apply,
      Matrix.mul_apply, Finset.sum_eq_single ⟨i / q, hj⟩ (fun j _ h => ?_) (by simp)]
    · obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_lt hj
      have := (addIff_16 hr e (i / q + n)).1 (by omega)
      simp only [monomialRow, comapEqValuation, ← hi, ite_true, mul_one, smul_eq_mul, ← pow_mul, hn]
      rw [mul_mul_mul_comm, ← pow_add, ← pow_add]
      rw [mul_add] at this
      congr 2
      · omega
      · rw [show (i : ℕ) / q + n + 1 - 1 - i / q = n by omega, Nat.add_sub_cancel, mul_add]; omega
    · rw [comapEqValuation, ite_eq_right fun h' => h (Fin.ext ((addIff_30 hr _ _).1 h').2), mul_zero]
    · rw [Matrix.smul_apply, Matrix.mul_apply, Finset.sum_eq_zero fun j _ => ?_, smul_zero]
      rw [comapEqValuation, ite_eq_right fun h' => h (Fin.ext ((addIff_30 r.2 _ _).1 h').1.symm), mul_zero]
  rintro _ ⟨x, hx, rfl⟩
  rw [this, arithmeticActionIdentity_44]
  refine Submodule.sum_mem _ fun r _ => ?_
  rw [actIdentity, arithmeticActionIdentity]
  exact Submodule.smul_mem _ _ (h _ ⟨_, frameIff.1 hx r, rfl⟩)

theorem famIdentity_3 (hq : 0 < q) {g g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (hg' : g'.det ≠ 0)
    (hl : rowPolynomial g' 0 ^ q = expand K q (rowPolynomial g 0)) {A : ℕ → M.Sub Unit} (hA : Monotone A) (e : ℕ) :
    maximalIdealMembership g' (fun j => A (j / q)) e = GradedFamily.pull q (maximalIdealMembership g A) e := by
  refine le_antisymm (pullInProof_4 fun r hr => ?_) ?_
  · refine matrixBound_27 g' hg _ (· / q) (fun i s h => hA h) fun i hi => ?_
    have hi' := Nat.div_add_mod i q
    refine ⟨basisMonomialsConstr K q r (rowPolynomial g' 0 ^ (i % q) * rowPolynomial g' 1 ^ (e - 1 - i)),
      degreeStrictBound_2 hr (degreeStrictBound (natDegreeLeN g' 0 _) (degreeLtSub g' hi) le_rfl) fun j hj => ?_, ?_⟩
    · have := (addIff_16 hr e (j + i / q)).2 (by rw [mul_add]; omega)
      omega
    · rw [← expandEqMul_3 hq, map_pow, ← hl, ← pow_mul, ← mul_assoc, ← pow_add, hi', linearIndependentMemSubmodule]
  · rw [← SubmoduleSystem.Sub.matrixEqS (GradedFamily.pull q (maximalIdealMembership g A) e), ← matrixEqOne_23]
    refine pullBound hq _ fun r hr => ?_
    refine matrixBound_27 g hg' _ (q * ·) (fun i s h => hA ((Nat.le_div_iff_mul_le hq).2 (by rwa [mul_comm])))
      fun i hi => ⟨X ^ r * expand K q (rowPolynomial g 1 ^ ((e + q - 1 - r) / q - 1 - i)), degreeLtE ?_, ?_⟩
    · obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_lt hi
      have h₁ := (addIff_16 hr e (i + n)).1 (by omega)
      have h₂ := Nat.mul_le_mul_right q (natDegreeLeN g 1 n)
      rw [show (e + q - 1 - r) / q - 1 - i = n by omega]
      refine natDegree_mul_le.trans_lt ?_
      rw [natDegree_X_pow, natDegree_expand, mul_add] at *
      rw [mul_comm n q] at h₂
      omega
    · rw [LinearMap.id_comp, expandIdentity_3, linearIndependentMemSubmodule, map_mul, map_pow, ← hl, pow_mul]
      ring

end submoduleInProof_28
end BinaryForms
end ArithmeticProofFramework
