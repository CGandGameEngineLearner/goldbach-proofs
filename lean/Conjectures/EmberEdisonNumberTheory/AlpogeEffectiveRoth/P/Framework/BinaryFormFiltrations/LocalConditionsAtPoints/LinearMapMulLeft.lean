module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.SumIdentity
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.MaximalIdealMembership
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.PowIdentity

@[expose] public section

open Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace BinaryForms
namespace submoduleInProof_28
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {k : ℕ}

theorem hasseDerivIdentity_2 (j : ℕ) (f : K[X]) :
    hasseDeriv (j + 1) (X * f) = X * hasseDeriv (j + 1) f + hasseDeriv j f := by
  ext n
  rcases n with _ | n
  · simp [hasseDeriv_coeff]
  · rw [coeff_add, coeff_X_mul, hasseDeriv_coeff, hasseDeriv_coeff, hasseDeriv_coeff, ← add_assoc, coeff_X_mul,
      Nat.choose_succ_succ' (n + 1 + j) j, show n + (j + 1) = n + 1 + j by ring, Nat.cast_add]
    ring

theorem hasseDerivIdentity (α β : K) (j : ℕ) (f : K[X]) : hasseDeriv (j + 1) ((C α * X + C β) * f) =
    (C α * X + C β) * hasseDeriv (j + 1) f + C α * hasseDeriv j f := by
  rw [add_mul, mul_assoc, map_add, ← smul_eq_C_mul, ← smul_eq_C_mul, map_smul, map_smul, hasseDerivIdentity_2,
    smul_eq_C_mul, smul_eq_C_mul]
  ring

theorem powDvdHasseDeriv (α β : K) (i j : ℕ) (f : K[X]) :
    (C α * X + C β) ^ i ∣ (C α * X + C β) ^ j * hasseDeriv j ((C α * X + C β) ^ i * f) := by
  induction i generalizing j with
  | zero => simp
  | succ i ih =>
    rcases j with _ | j
    · simp
    rw [pow_succ' _ i, mul_assoc, hasseDerivIdentity, mul_add]
    refine dvd_add ?_ ?_
    · rw [mul_left_comm]
      exact mul_dvd_mul_left _ (ih (j + 1))
    · rw [pow_succ' _ j, mul_assoc, mul_left_comm _ (C α)]
      exact mul_dvd_mul_left _ (dvd_mul_of_dvd_right (ih j) _)

def linearMapMulLeft (D : Data M k) (v₀ : Fin k) (j : ℕ) : K[X] →ₗ[K] K[X] :=
  LinearMap.mulLeft K ((∏ v ∈ Finset.univ.erase v₀, rowPolynomial (D.g v) 0) ^ j) ∘ₗ hasseDeriv j

theorem univIdentity_51 (D : Data M k) (v₀ : Fin k) (j : ℕ) (f : K[X]) :
    linearMapMulLeft D v₀ j f = (∏ v ∈ Finset.univ.erase v₀, rowPolynomial (D.g v) 0) ^ j * hasseDeriv j f := rfl

theorem degreeLtAdd_2 (D : Data M k) (hk : 2 ≤ k) (v₀ : Fin k) (j : ℕ) {f : K[X]} {e : ℕ} (hf : f.degree < e) :
    (linearMapMulLeft D v₀ j f).degree < (e + j * (k - 2) : ℕ) := degreeLtE_5 fun hNeInProof => by
  have h₀ : hasseDeriv j f ≠ 0 := right_ne_zero_of_mul hNeInProof
  have h₁ : j ≤ f.natDegree := not_lt.1 fun h => h₀ (hasseDeriv_eq_zero_of_lt_natDegree f j h)
  have h₂ : f.natDegree < e := (natDegree_lt_iff_degree_lt (by rintro rfl; simp at h₀)).2 hf
  have h₃ : (∏ v ∈ Finset.univ.erase v₀, rowPolynomial (D.g v) 0).natDegree ≤ k - 2 + 1 := by
    refine (natDegree_prod_le _ _).trans ((Finset.sum_le_card_nsmul _ _ 1 fun v _ => natDegreeLeOne_2 _ 0).trans ?_)
    simp only [Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  have h₄ := natDegree_pow_le_of_le j h₃
  have h₅ := natDegree_hasseDeriv_le f j
  refine natDegree_mul_le.trans_lt ?_
  rw [mul_add] at h₄
  omega

section Normal
variable (D : Data M k) (hk : 2 ≤ k) {v₀ : Fin k} (h₀ : D.g v₀ 0 0 = 0)
include hk h₀

theorem matrixLeAdd_3 (j e : ℕ) :
    (D.sections e).map (matrixInProof_279 (linearMapMulLeft D v₀ j) e (e + j * (k - 2))) ≤ D.sections (e + j * (k - 2)) := by
  rw [stepIdentity_42, stepIdentity_42]
  refine le_iInf fun v => (SubmoduleSystem.Sub.monoIdentity _ (iInf_le _ v)).trans (matrixBound_27 _ (D.det v) _ id
    (fun i r h => (D.z v).anti (sub_le_sub_left (Nat.cast_le.2 h) _)) fun i hi => ?_)
  rcases eq_or_ne v v₀ with rfl | hvImpl
  · refine ⟨linearMapMulLeft D v j (rowPolynomial (D.g v) 1 ^ (e - 1 - i)),
      (degreeLtAdd_2 D hk v j (degreeLtSub _ hi)).trans_le (Nat.cast_le.2 (by simp only [id]; omega)), ?_⟩
    rw [linearIndependentMemSubmodule, rowPolynomial, h₀, C_0, zero_mul, zero_add, ← C_pow, id, ← smul_eq_C_mul, map_smul, smul_eq_C_mul, C_pow]
  · have ha : D.g v 0 0 ≠ 0 := fun h => D.pairwise_point_ne hvImpl (by rw [h, h₀, zero_mul, mul_zero])
    obtain ⟨f, hf⟩ : rowPolynomial (D.g v) 0 ^ i ∣ linearMapMulLeft D v₀ j (linearIndependentMemSubmodule (D.g v) e i) :=
      (powDvdHasseDeriv _ _ i j _).trans (mul_dvd_mul_right
        (pow_dvd_pow_of_dvd (Finset.dvd_prod_of_mem _ (Finset.mem_erase.2 ⟨hvImpl, Finset.mem_univ v⟩)) j) _)
    refine ⟨f, degreeLtE_5 fun hNeInProof => ?_, hf⟩
    have deg : (rowPolynomial (D.g v) 0).natDegree = 1 := natDegree_linear ha
    have hl : rowPolynomial (D.g v) 0 ^ i ≠ 0 := pow_ne_zero i (by rintro h; simp [h] at deg)
    have := (natDegree_lt_iff_degree_lt (hf ▸ mul_ne_zero hl hNeInProof)).2 (degreeLtAdd_2 D hk v₀ j (degreeLtE_4 (D.g v) hi))
    rw [hf, natDegree_mul hl hNeInProof, natDegree_pow, deg] at this
    simp only [id]
    omega

theorem stepBoundInProof_13 (hoff : D.subalgebraMvPolynomial (0, 1)) (e : ℕ) :
    D.sections e ≤ piSubspace fun j : Fin e => (D.sections (e + j * (k - 2))).map (monomialRow (0, 1) _) := by
  intro x hx
  refine (iffEquivIdentity _ _).2 fun j => ?_
  have hc : (∏ v ∈ Finset.univ.erase v₀, D.g v 0 1) ^ (j : ℕ) ≠ 0 :=
    pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun v _ => by simpa [Data.natDegreeNeEval] using hoff.2 v)
  have hpos : 0 < e + j * (k - 2) := by have := j.2; omega
  refine (Submodule.smul_mem_iff _ hc).1 ⟨_, matrixLeAdd_3 D hk h₀ j e ⟨x, hx, rfl⟩, funext fun _ => ?_⟩
  rw [arithmeticActionEqSum, Finset.sum_eq_single ⟨0, hpos⟩ (fun r _ h => ?_) (by simp), arithmeticActionEqSum,
    Finset.sum_eq_single j (fun i _ h => ?_) (by simp)]
  · rw [matrixInProof_279, univIdentity_51, mul_coeff_zero, hasseDeriv_coeff, coeff_zero_eq_eval_zero]
    simp [monomialRow, eval_prod, rowPolynomial]
  · simp [matrixInProof_279, univIdentity_51, hasseDeriv_coeff, coeff_X_pow, Fin.val_inj, h.symm]
  · have : (r : ℕ) ≠ 0 := fun h' => h (Fin.ext h')
    simp [monomialRow, this]
end Normal

theorem matrixDetFinTwoLe (D : Data M k) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (h₁ : g 0 1 = 0)
    {A : ℕ → M.Sub Unit} (hA : Monotone A) {e e' : ℕ} (he : e ≤ e') (h : D.sections e ≤ piSubspace fun j : Fin e => A j) :
    D.generatedSections e e' ≤ maximalIdealMembership g A e' := by
  have hc : g 0 0 ≠ 0 := fun h0 => hg (by simp [Matrix.det_fin_two, h0, h₁])
  refine iSup_le fun i => (SubmoduleSystem.Sub.monoIdentity _ (h.trans_eq (submoduleSystemSubGt_2 A e).symm)).trans ?_
  refine matrixBound_27 1 hg (LinearMap.mulLeft K (X ^ (i : ℕ))) id (fun _ _ h => hA h) fun r hr =>
    ⟨((g 0 0)⁻¹ ^ r) • X ^ (i : ℕ), (degree_smul_le _ _).trans_lt (degreeLtE_2 ?_), ?_⟩
  · have := i.2
    simp only [id]
    omega
  · have : (C (g 0 0) : K[X]) ^ r * C (g 0 0)⁻¹ ^ r = 1 := by rw [← mul_pow, ← C_mul, mul_inv_cancel₀ hc, C_1, one_pow]
    simp only [LinearMap.mulLeft_apply, linearIndependentMemSubmodule, rowPolynomial, h₁, id, smul_eq_C_mul, C_pow]
    simp only [Matrix.one_apply_eq, C_1, one_mul, ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne, C_0,
      add_zero, one_ne_zero, zero_mul, zero_add, one_pow, mul_one, mul_pow]
    linear_combination (-X ^ r * X ^ (i : ℕ)) * this

theorem matrixBound_201 {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (A : ℕ → M.Sub Unit) {q e : ℕ} (h : q ≤ e) :
    (maximalIdealMembership g A e).map (matrixInProof_66 g q e) ≤ piSubspace fun j : Fin q => A j := by
  have : matrixInProof_66 g q e * symPowMatrix g e = trunc K q e :=
    Matrix.nonsing_inv_mul_cancel_right _ _ (matrixNeZero_2 hg e).isUnit
  rw [maximalIdealMembership, SubmoduleSystem.Sub.hIdentity, this]
  rintro _ ⟨x, hx, rfl⟩
  refine (iffEquivIdentity _ _).2 fun j => ?_
  rw [arithmeticActionEqSum, Finset.sum_eq_single (j.castLE h) (fun i _ h => ?_) (by simp)]
  · simpa [trunc] using (iffEquivIdentity _ _).1 hx (j.castLE h)
  · rw [trunc, ite_eq_right fun h' => h (Fin.ext h'.symm), zero_smul]

theorem comapDistinctEqAdd (D : Data M k) {β : ℝ} (h : D.sectionCoeffCountAt β ≠ 0) (n : ℕ) : D.sectionCoeffCountAt (β - n) = D.sectionCoeffCountAt β + n := by
  simp only [Data.sectionCoeffCountAt, Int.ceil_sub_natCast] at h ⊢
  omega

variable [Infinite K]
theorem stepBoundInProof_48 (D : Data M k) (hk : 2 ≤ k) {v₀ : Fin k} (h₀ : D.g v₀ 0 0 = 0) (hoff : D.subalgebraMvPolynomial (0, 1))
    {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (h₁ : g 0 1 = 0) (β : ℝ) (q : ℕ) : (D.saturatedFiltration.step β).supportMemIdeal g q ≤
      piSubspace fun j : Fin q => (D.saturatedFiltration.fiber (0, 1)).step (β - (j : ℕ) * (k - 2 : ℝ)) := by
  have hc : g 0 0 ≠ 0 := fun h0 => hg (by simp [Matrix.det_fin_two, h0, h₁])
  have hoff' : D.subalgebraMvPolynomial (onePointMatrix g) :=
    ⟨by simp [onePointMatrix, hc], fun v => by simpa [Data.natDegreeNeEval, onePointMatrix, h₁, hc] using hoff.2 v⟩
  refine (D.addEqIsSaturated hg hoff' (D.sectionCoeffCountAt β) q q le_rfl).ge.trans ?_
  rcases eq_or_ne (D.sectionCoeffCountAt β) 0 with h | h
  · rw [h, SubmoduleSystem.Sub.comapSubmoduleIff]
    refine iSup_le fun i => ?_
    rintro _ ⟨x, -, rfl⟩
    rw [Subsingleton.elim x 0, map_zero]
    exact zero_mem _
  have mono : Monotone fun j : ℕ => (D.sections (D.sectionCoeffCountAt β + j * (k - 2))).map (monomialRow (0, 1) _) := fun i j h =>
    D.monotoneGt_2 hoff.1 (Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _)
  refine (SubmoduleSystem.Sub.monoIdentity _ (matrixDetFinTwoLe D hg h₁ mono (Nat.le_add_right _ q) (stepBoundInProof_13 D hk h₀ hoff _))).trans
    ((matrixBound_201 hg _ (Nat.le_add_left q _)).trans (subTopUniqueLe fun j => ?_))
  rw [Data.stepIdentity_4, D.isSaturatedIdentity_2 _ hoff, ← comapDistinctEqAdd D h, Nat.cast_mul, Nat.cast_sub hk, Nat.cast_ofNat]

theorem stepBoundInProof_8 (D : Data M k) (hk : 2 ≤ k) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    (hoff : D.subalgebraMvPolynomial (onePointMatrix g)) (β : ℝ) (q : ℕ) : (D.saturatedFiltration.step β).supportMemIdeal g q ≤
      piSubspace fun j : Fin q => (D.saturatedFiltration.fiber (onePointMatrix g)).step (β - (j : ℕ) * (k - 2 : ℝ)) := by
  let v₀ : Fin k := ⟨0, by omega⟩
  let γ : Matrix (Fin 2) (Fin 2) K := !![D.g v₀ 0 1, -g 0 1; -D.g v₀ 0 0, g 0 0]
  have row : ∀ (a : Matrix (Fin 2) (Fin 2) K) j, (a * γ) 0 j = a 0 0 * γ 0 j + a 0 1 * γ 1 j := fun a j => by
    rw [Matrix.mul_apply, Fin.sum_univ_two]
  have hγ : γ.det ≠ 0 := fun h => hoff.2 v₀ (by
    simp only [γ, Matrix.det_fin_two_of] at h
    simp only [Data.natDegreeNeEval, onePointMatrix]
    linear_combination h)
  have matrixInProof_15 : Pairwise fun v w => (D.g v * γ) 0 0 * (D.g w * γ) 0 1 ≠ (D.g v * γ) 0 1 * (D.g w * γ) 0 0 :=
    fun v w h e => D.pairwise_point_ne h (mul_right_cancel₀ hγ (by
      simp only [row] at e
      rw [Matrix.det_fin_two]
      linear_combination e))
  let E : Data M k := ⟨fun v => D.g v * γ, fun v => by rw [Matrix.det_mul]; exact mul_ne_zero (D.det v) hγ, matrixInProof_15,
    D.z, D.R, D.int⟩
  have fib : E.saturatedFiltration.fiber (0, 1) = D.saturatedFiltration.fiber (onePointMatrix g) := by
    rw [addIdentity_63 D E γ hγ (fun _ => rfl) rfl]
    simp [γ, onePointMatrix]
  have supportMemIdeal : (E.saturatedFiltration.step β).supportMemIdeal (g * γ) q = (D.saturatedFiltration.step β).supportMemIdeal g q := by
    rw [stepIdentity_52 D E (Matrix.GeneralLinearGroup.mkOfDetNeZero γ hγ) (fun _ => rfl) rfl]
    exact SaturatedFamily.algebraMapIdentity_41 _ _ g q
  rw [← fib, ← supportMemIdeal]
  refine stepBoundInProof_48 E hk (v₀ := v₀) ?_ ⟨by simp, fun v => ?_⟩
    (by rw [Matrix.det_mul]; exact mul_ne_zero hg hγ) ?_ β q
  · simp [E, row, γ, mul_comm]
  · simpa [E, row, γ, Data.natDegreeNeEval, onePointMatrix] using hoff.2 v
  · simp [row, γ, mul_comm]

end submoduleInProof_28
end BinaryForms
end ArithmeticProofFramework
