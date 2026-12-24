import Conjectures.QuantumProblems.BmvWordLower.Defs

/-!
Matrix functional calculus helpers, word-average pinching extraction, split divergence `psi`,
exact `LNeg + LPos` identity, and elementary FTC / Beta-kernel integrals for `BmvWordLower`.

Mathematical proof follows Sections 2--5 of Saturnboots (2026),
*The lower bound in the refined Bessis--Moussa--Villani conjecture* (M14).
-/

open scoped ComplexOrder Topology Polynomial
open MeasureTheory Set Filter

noncomputable section
namespace Conjectures.QuantumProblems.BmvWordLower.ThresholdInternal


/-! ### Part 0: Small utility lemmas -/

lemma ae_not_mem_of_measure_zero {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {S : Set α} (hS : μ S = 0) : ∀ᵐ x ∂μ, x ∉ S := by
  rw [ae_iff]
  simpa using hS

lemma ae_mem_of_compl_zero {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {S : Set α} (hS : μ Sᶜ = 0) : ∀ᵐ x ∂μ, x ∈ S := by
  rwa [ae_iff]

lemma integrable_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have hfa : Integrable (f a) μ := hf a (Finset.mem_insert_self a t)
    have hft : Integrable (fun x => ∑ i ∈ t, f i x) μ :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hEq : (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hEq]
    exact hfa.add hft

lemma continuousAt_sum' {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} {x : α} (hf : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun y => ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuousAt_const (y := (0 : ℝ)))
  | insert a t ha ih =>
    have hfa : ContinuousAt (f a) x := hf a (Finset.mem_insert_self a t)
    have hft : ContinuousAt (fun y => ∑ i ∈ t, f i y) x :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hEq : (fun y => ∑ i ∈ insert a t, f i y) = fun y => f a y + ∑ i ∈ t, f i y := by
      ext y; exact Finset.sum_insert ha
    rw [hEq]
    exact hfa.add hft

lemma unitary_mul_star {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ) :
    U.val * star U.val = 1 :=
  Unitary.mul_star_self_of_mem U.2

lemma unitary_star_mul {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ) :
    star U.val * U.val = 1 :=
  Unitary.star_mul_self_of_mem U.2

/-! ### Part 1: Matrix functional calculus, powers, and determinant/log helpers -/

lemma isHermitian_smul_real {d : ℕ} {M : Mat d} (hM : M.IsHermitian) (r : ℝ) :
    (r • M).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hM.eq]

lemma cfc_herm_eq {d : ℕ} {M : Mat d} (hM : M.IsHermitian) (f : ℝ → ℝ) :
    cfc f M = (hM.eigenvectorUnitary : Mat d) *
      Matrix.diagonal (fun i : Fin d => (f (hM.eigenvalues i) : ℂ)) *
      star (hM.eigenvectorUnitary : Mat d) := by
  rw [hM.cfc_eq f, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  rfl

lemma cfc_isHermitian {d : ℕ} {M : Mat d} (hM : M.IsHermitian) (f : ℝ → ℝ) :
    (cfc f M).IsHermitian := by
  rw [cfc_herm_eq hM f]
  have hd : Matrix.conjTranspose (Matrix.diagonal (fun i : Fin d => (f (hM.eigenvalues i) : ℂ))) =
      Matrix.diagonal (fun i : Fin d => (f (hM.eigenvalues i) : ℂ)) := by
    ext i j
    by_cases h : i = j
    · subst h; simp [Matrix.diagonal]
    · simp [Matrix.diagonal, h, Ne.symm h]
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hd,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose, ← Matrix.mul_assoc]

lemma cfc_posDef_of_pos {d : ℕ} {M : Mat d} (hM : M.IsHermitian) (f : ℝ → ℝ)
    (hf : ∀ i : Fin d, 0 < f (hM.eigenvalues i)) : (cfc f M).PosDef := by
  rw [cfc_herm_eq hM f]
  have hdiag : (Matrix.diagonal (fun i : Fin d => (f (hM.eigenvalues i) : ℂ))).PosDef := by
    rw [Matrix.posDef_diagonal_iff]
    intro i
    exact_mod_cast hf i
  exact (Matrix.IsUnit.posDef_star_right_conjugate_iff Unitary.isUnit_coe).mpr hdiag

lemma cfc_sub_posSemidef_of_le {d : ℕ} {M : Mat d} (hM : M.IsHermitian) (f g : ℝ → ℝ)
    (hfg : ∀ i : Fin d, f (hM.eigenvalues i) ≤ g (hM.eigenvalues i)) :
    (cfc g M - cfc f M).PosSemidef := by
  have hsub : cfc g M - cfc f M = cfc (fun x => g x - f x) M := by
    rw [cfc_herm_eq hM g, cfc_herm_eq hM f, cfc_herm_eq hM (fun x => g x - f x)]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [hsub, cfc_herm_eq hM]
  have hdiag : (Matrix.diagonal (fun i : Fin d => (((g (hM.eigenvalues i) - f (hM.eigenvalues i)) : ℝ) : ℂ))).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    exact_mod_cast sub_nonneg.mpr (hfg i)
  exact (Matrix.IsUnit.posSemidef_star_right_conjugate_iff Unitary.isUnit_coe).mpr hdiag

lemma cfc_id_eq {d : ℕ} {M : Mat d} (hM : M.IsHermitian) : cfc (fun x : ℝ => x) M = M := by
  rw [cfc_herm_eq hM]
  conv_rhs => rw [hM.spectral_theorem]
  rfl

lemma cfc_conj_diagonal {d : ℕ} {A : Mat d} (hA : A.IsHermitian)
    (U : Matrix.unitaryGroup (Fin d) ℂ) (a_vec : Fin d → ℝ)
    (hdiag : A = U.val * Matrix.diagonal (fun i => (a_vec i : ℂ)) * star U.val) (f : ℝ → ℝ) :
    cfc f A = U.val * Matrix.diagonal (fun i => (f (a_vec i) : ℂ)) * star U.val := by
  have hspec : ∀ i : Fin d, a_vec i ∈ spectrum ℝ A := by
    intro i
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
    intro hu
    have hdet0 : (a_vec i • (1 : Mat d) - A).det = 0 := by
      have h1U : (a_vec i : ℝ) • (1 : Mat d) =
          U.val * Matrix.diagonal (fun _ : Fin d => (a_vec i : ℂ)) * star U.val := by
        have hd1 : Matrix.diagonal (fun _ : Fin d => (a_vec i : ℂ)) = (a_vec i : ℝ) • (1 : Mat d) := by
          ext r c
          by_cases hrc : r = c
          · subst hrc; simp [Complex.real_smul]
          · simp [hrc]
        rw [hd1, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, unitary_mul_star U]
      rw [h1U, hdiag, ← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.det_mul, Matrix.det_mul]
      have hd0 : (Matrix.diagonal (fun _ : Fin d => (a_vec i : ℂ)) -
          Matrix.diagonal (fun j => (a_vec j : ℂ))).det = 0 := by
        have heq : Matrix.diagonal (fun _ : Fin d => (a_vec i : ℂ)) -
            Matrix.diagonal (fun j => (a_vec j : ℂ)) =
            Matrix.diagonal (fun j => ((a_vec i - a_vec j : ℝ) : ℂ)) := by
          ext r c
          by_cases hrc : r = c
          · subst hrc; simp
          · simp [hrc]
        rw [heq, Matrix.det_diagonal]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
      rw [hd0, mul_zero, zero_mul]
    exact ((a_vec i • (1 : Mat d) - A).isUnit_iff_isUnit_det.mp hu).ne_zero hdet0
  let ψ : C(spectrum ℝ A, ℝ) →⋆ₐ[ℝ] Mat d := {
    toFun := fun h => Unitary.conjStarAlgAut ℂ _ U
      (Matrix.diagonal (fun i => ((h ⟨a_vec i, hspec i⟩ : ℝ) : ℂ)))
    map_one' := by simp [Unitary.conjStarAlgAut_apply]
    map_mul' := fun h₁ h₂ => by
      simp only [ContinuousMap.coe_mul, Pi.mul_apply, Complex.ofReal_mul, ← map_mul,
        Matrix.diagonal_mul_diagonal]
    map_zero' := by simp [Unitary.conjStarAlgAut_apply]
    map_add' := fun h₁ h₂ => by
      simp only [ContinuousMap.coe_add, Pi.add_apply, Complex.ofReal_add, ← map_add,
        Matrix.diagonal_add]
    commutes' := fun r => by
      simp only [Algebra.algebraMap_eq_smul_one, ContinuousMap.smul_apply, ContinuousMap.one_apply,
        smul_eq_mul, mul_one, Unitary.conjStarAlgAut_apply]
      have hd1 : Matrix.diagonal (fun _ : Fin d => (r : ℂ)) = (r : ℝ) • (1 : Mat d) := by
        ext r' c'
        by_cases hrc : r' = c'
        · subst hrc; simp [Complex.real_smul]
        · simp [hrc]
      rw [hd1, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, unitary_mul_star U]
    map_star' := fun h => by
      simp only [star_trivial, ← map_star, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
      rfl
  }
  have hψ_cont : Continuous ψ := by
    have hlin : Continuous (fun h : C(spectrum ℝ A, ℝ) =>
        Matrix.diagonal (fun i : Fin d => ((h ⟨a_vec i, hspec i⟩ : ℝ) : ℂ))) := by
      refine continuous_pi fun i => continuous_pi fun j => ?_
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.diagonal_apply_eq]
        exact Complex.continuous_ofReal.comp (continuous_eval_const _)
      · simp only [Matrix.diagonal_apply_ne _ hij]
        exact continuous_const
    exact (continuous_mul_const _).comp ((continuous_const_mul _).comp hlin)
  have hψ_id : ψ (.restrict (spectrum ℝ A) (.id ℝ)) = A := by
    simpa [ψ, Unitary.conjStarAlgAut_apply] using hdiag.symm
  have hhom : cfcHom hA.isSelfAdjoint = ψ :=
    cfcHom_eq_of_continuous_of_map_id hA.isSelfAdjoint ψ hψ_cont hψ_id
  rw [cfc_apply f A hA.isSelfAdjoint (by rw [continuousOn_iff_continuous_domRestrict]; fun_prop), hhom]
  rfl

lemma cfc_comp_herm {d : ℕ} {M : Mat d} (hM : M.IsHermitian) (g f : ℝ → ℝ) :
    cfc g (cfc f M) = cfc (fun x => g (f x)) M := by
  have h1 : (cfc f M).IsHermitian := cfc_isHermitian hM f
  have hdiag : cfc f M = hM.eigenvectorUnitary.val *
      Matrix.diagonal (fun i => (f (hM.eigenvalues i) : ℂ)) * star hM.eigenvectorUnitary.val :=
    cfc_herm_eq hM f
  rw [cfc_conj_diagonal h1 hM.eigenvectorUnitary (fun i => f (hM.eigenvalues i)) hdiag g,
    cfc_herm_eq hM (fun x => g (f x))]

lemma matPow_isHermitian {d : ℕ} {A : Mat d} (hA : A.PosDef) (p : ℝ) :
    (matPow A p).IsHermitian :=
  cfc_isHermitian hA.isHermitian _

lemma matPow_posDef {d : ℕ} {A : Mat d} (hA : A.PosDef) (p : ℝ) :
    (matPow A p).PosDef :=
  cfc_posDef_of_pos hA.isHermitian _ (fun i => Real.rpow_pos_of_pos (hA.eigenvalues_pos i) p)

lemma matPow_mul_matPow {d : ℕ} {A : Mat d} (hA : A.PosDef) (p q : ℝ) :
    matPow A p * matPow A q = matPow A (p + q) := by
  unfold matPow
  rw [cfc_herm_eq hA.isHermitian, cfc_herm_eq hA.isHermitian, cfc_herm_eq hA.isHermitian]
  set U := hA.isHermitian.eigenvectorUnitary
  calc U.val * Matrix.diagonal (fun i => ((hA.isHermitian.eigenvalues i ^ p : ℝ) : ℂ)) * star U.val *
        (U.val * Matrix.diagonal (fun i => ((hA.isHermitian.eigenvalues i ^ q : ℝ) : ℂ)) * star U.val)
      = U.val * Matrix.diagonal (fun i => ((hA.isHermitian.eigenvalues i ^ p : ℝ) : ℂ)) *
        (star U.val * U.val) *
        Matrix.diagonal (fun i => ((hA.isHermitian.eigenvalues i ^ q : ℝ) : ℂ)) * star U.val := by
          simp only [Matrix.mul_assoc]
    _ = U.val * (Matrix.diagonal (fun i => ((hA.isHermitian.eigenvalues i ^ p : ℝ) : ℂ)) *
        Matrix.diagonal (fun i => ((hA.isHermitian.eigenvalues i ^ q : ℝ) : ℂ))) * star U.val := by
          rw [unitary_star_mul U]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = U.val * Matrix.diagonal (fun i => ((hA.isHermitian.eigenvalues i ^ (p + q) : ℝ) : ℂ)) * star U.val := by
          congr 2
          rw [Matrix.diagonal_mul_diagonal]
          congr 1
          ext i
          rw [← Complex.ofReal_mul, ← Real.rpow_add (hA.eigenvalues_pos i)]

lemma matPow_zero {d : ℕ} {A : Mat d} (hA : A.PosDef) : matPow A 0 = 1 := by
  unfold matPow
  rw [cfc_herm_eq hA.isHermitian]
  simp only [Real.rpow_zero, Complex.ofReal_one, Matrix.diagonal_one, Matrix.mul_one]
  exact unitary_mul_star hA.isHermitian.eigenvectorUnitary

lemma conjugate_posDef {d : ℕ} {B X : Mat d} (hB : B.PosDef) (hX : X.PosDef) :
    (X * B * X).PosDef := by
  have h := hB.conjTranspose_mul_mul_same hX.mulVec_injective
  rwa [hX.isHermitian.eq] at h

lemma conjugate_posSemidef {d : ℕ} {M X : Mat d} (hM : M.PosSemidef) (hX : X.IsHermitian) :
    (X * M * X).PosSemidef := by
  have h := hM.conjTranspose_mul_mul_same X
  rwa [hX.eq] at h

lemma cfc_pow_eq_pow {d : ℕ} {M : Mat d} (hM : M.IsHermitian) (k : ℕ) :
    cfc (fun x : ℝ => x ^ k) M = M ^ k := by
  rw [cfc_herm_eq hM]
  set U := hM.eigenvectorUnitary
  have hbase : M = U.val * Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ)) * star U.val := by
    conv_lhs => rw [hM.spectral_theorem]
    rfl
  induction k with
  | zero =>
    simp only [pow_zero, Complex.ofReal_one, Matrix.diagonal_one, Matrix.mul_one]
    exact unitary_mul_star U
  | succ k ih =>
    rw [pow_succ, ← ih]
    conv_rhs => arg 2; rw [hbase]
    calc U.val * Matrix.diagonal (fun i => ((hM.eigenvalues i ^ (k + 1) : ℝ) : ℂ)) * star U.val
        = U.val * (Matrix.diagonal (fun i => ((hM.eigenvalues i ^ k : ℝ) : ℂ)) *
          Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ))) * star U.val := by
            congr 2
            rw [Matrix.diagonal_mul_diagonal]
            congr 1; ext i; simp [pow_succ]
      _ = U.val * Matrix.diagonal (fun i => ((hM.eigenvalues i ^ k : ℝ) : ℂ)) * (star U.val * U.val) *
          Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ)) * star U.val := by
            rw [unitary_star_mul U]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc]

lemma trace_pow_re {d : ℕ} {M : Mat d} (hM : M.IsHermitian) (k : ℕ) :
    (M ^ k).trace.re = ∑ i : Fin d, (hM.eigenvalues i) ^ k := by
  rw [← cfc_pow_eq_pow hM k, trace_cfc_re hM]

lemma det_eq_prod_eigenvalues {d : ℕ} {M : Mat d} (hM : M.IsHermitian) :
    M.det = ((∏ i : Fin d, hM.eigenvalues i : ℝ) : ℂ) := by
  set U := hM.eigenvectorUnitary
  have hspec : M = U.val * Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ)) * star U.val := by
    conv_lhs => rw [hM.spectral_theorem]
    rfl
  conv_lhs => rw [hspec]
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
  have hunit : U.val.det * (star U.val).det = 1 := by
    rw [← Matrix.det_mul, unitary_mul_star U, Matrix.det_one]
  calc U.val.det * (∏ i : Fin d, (hM.eigenvalues i : ℂ)) * (star U.val).det
      = (U.val.det * (star U.val).det) * (∏ i : Fin d, (hM.eigenvalues i : ℂ)) := by ring
    _ = ∏ i : Fin d, (hM.eigenvalues i : ℂ) := by rw [hunit, one_mul]
    _ = ((∏ i : Fin d, hM.eigenvalues i : ℝ) : ℂ) := by simp

lemma trace_log_conj {d : ℕ} {A B : Mat d} (hA : A.PosDef) (hB : B.PosDef) (p : ℝ) :
    (cfc Real.log (matPow A (p / 2) * B * matPow A (p / 2))).trace.re =
      p * (cfc Real.log A).trace.re + (cfc Real.log B).trace.re := by
  set X : Mat d := matPow A (p / 2)
  have hX : X.PosDef := matPow_posDef hA (p / 2)
  set C : Mat d := X * B * X
  have hC : C.PosDef := conjugate_posDef hB hX
  have hdetC : C.det = ((∏ i : Fin d, hC.isHermitian.eigenvalues i : ℝ) : ℂ) :=
    det_eq_prod_eigenvalues hC.isHermitian
  have hdetB : B.det = ((∏ i : Fin d, hB.isHermitian.eigenvalues i : ℝ) : ℂ) :=
    det_eq_prod_eigenvalues hB.isHermitian
  have hdetX : X.det = ((∏ i : Fin d, (hA.isHermitian.eigenvalues i) ^ (p / 2) : ℝ) : ℂ) := by
    set U := hA.isHermitian.eigenvectorUnitary
    have hspec : X = U.val * Matrix.diagonal (fun i => (((hA.isHermitian.eigenvalues i) ^ (p / 2) : ℝ) : ℂ)) *
        star U.val := cfc_herm_eq hA.isHermitian _
    rw [hspec, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
    have hunit : U.val.det * (star U.val).det = 1 := by
      rw [← Matrix.det_mul, unitary_mul_star U, Matrix.det_one]
    calc _ = (U.val.det * (star U.val).det) *
            ∏ i : Fin d, (((hA.isHermitian.eigenvalues i) ^ (p / 2) : ℝ) : ℂ) := by ring
      _ = ((∏ i : Fin d, (hA.isHermitian.eigenvalues i) ^ (p / 2) : ℝ) : ℂ) := by
            rw [hunit, one_mul]; simp
  have hprod_eq : (∏ i : Fin d, hC.isHermitian.eigenvalues i) =
      (∏ i : Fin d, (hA.isHermitian.eigenvalues i) ^ p) * (∏ i : Fin d, hB.isHermitian.eigenvalues i) := by
    have hc : C.det = X.det * B.det * X.det := by simp only [C, Matrix.det_mul]
    rw [hdetC, hdetX, hdetB] at hc
    have hc_re := congrArg Complex.re hc
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hc_re
    rw [hc_re]
    have hsq : (∏ i : Fin d, (hA.isHermitian.eigenvalues i) ^ (p / 2)) *
        (∏ i : Fin d, (hA.isHermitian.eigenvalues i) ^ (p / 2)) =
        ∏ i : Fin d, (hA.isHermitian.eigenvalues i) ^ p := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← Real.rpow_add (hA.eigenvalues_pos i), add_halves]
    calc (∏ i : Fin d, (hA.isHermitian.eigenvalues i) ^ (p / 2)) *
          (∏ i : Fin d, hB.isHermitian.eigenvalues i) *
          (∏ i : Fin d, (hA.isHermitian.eigenvalues i) ^ (p / 2))
        = ((∏ i : Fin d, (hA.isHermitian.eigenvalues i) ^ (p / 2)) *
           (∏ i : Fin d, (hA.isHermitian.eigenvalues i) ^ (p / 2))) *
          (∏ i : Fin d, hB.isHermitian.eigenvalues i) := by ring
      _ = (∏ i : Fin d, (hA.isHermitian.eigenvalues i) ^ p) *
          (∏ i : Fin d, hB.isHermitian.eigenvalues i) := by rw [hsq]
  rw [trace_cfc_re hC.isHermitian, trace_cfc_re hA.isHermitian, trace_cfc_re hB.isHermitian]
  have hlogC : Real.log (∏ i : Fin d, hC.isHermitian.eigenvalues i) =
      ∑ i : Fin d, Real.log (hC.isHermitian.eigenvalues i) :=
    Real.log_prod fun i _ => (hC.eigenvalues_pos i).ne'
  have hlogA : Real.log (∏ i : Fin d, (hA.isHermitian.eigenvalues i) ^ p) =
      p * ∑ i : Fin d, Real.log (hA.isHermitian.eigenvalues i) := by
    rw [Real.log_prod fun i _ => (Real.rpow_pos_of_pos (hA.eigenvalues_pos i) p).ne']
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.log_rpow (hA.eigenvalues_pos i)]
  have hlogB : Real.log (∏ i : Fin d, hB.isHermitian.eigenvalues i) =
      ∑ i : Fin d, Real.log (hB.isHermitian.eigenvalues i) :=
    Real.log_prod fun i _ => (hB.eigenvalues_pos i).ne'
  have hposA : (∏ i : Fin d, (hA.isHermitian.eigenvalues i) ^ p) ≠ 0 :=
    (Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hA.eigenvalues_pos i) p).ne'
  have hposB : (∏ i : Fin d, hB.isHermitian.eigenvalues i) ≠ 0 :=
    (Finset.prod_pos fun i _ => hB.eigenvalues_pos i).ne'
  rw [← hlogC, hprod_eq, Real.log_mul hposA hposB, hlogA, hlogB]

lemma trace_conj_eq_pinch_sum {d : ℕ} {A B : Mat d} (hA : A.PosDef)
    {a_min a_max b_min b_max : ℝ} (pd : PinchingData A B a_min a_max b_min b_max) (p : ℝ) :
    (matPow A (p / 2) * B * matPow A (p / 2)).trace.re =
      ∑ i : Fin d, (pd.a_vec i) ^ p * pd.d_vec i := by
  have hcyc : (matPow A (p / 2) * B * matPow A (p / 2)).trace = (matPow A p * B).trace := by
    rw [Matrix.trace_mul_cycle, matPow_mul_matPow hA, add_halves]
  rw [hcyc]
  have hAp : matPow A p = pd.U.val * Matrix.diagonal (fun i => (((pd.a_vec i) ^ p : ℝ) : ℂ)) * star pd.U.val :=
    cfc_conj_diagonal hA.isHermitian pd.U pd.a_vec pd.hA_diag (fun x => x ^ p)
  rw [hAp]
  have htr : (pd.U.val * Matrix.diagonal (fun i => (((pd.a_vec i) ^ p : ℝ) : ℂ)) * star pd.U.val * B).trace =
      (Matrix.diagonal (fun i => (((pd.a_vec i) ^ p : ℝ) : ℂ)) * (star pd.U.val * B * pd.U.val)).trace := by
    calc (pd.U.val * Matrix.diagonal (fun i => (((pd.a_vec i) ^ p : ℝ) : ℂ)) * star pd.U.val * B).trace
        = (pd.U.val * (Matrix.diagonal (fun i => (((pd.a_vec i) ^ p : ℝ) : ℂ)) * (star pd.U.val * B))).trace := by
            simp only [Matrix.mul_assoc]
      _ = (Matrix.diagonal (fun i => (((pd.a_vec i) ^ p : ℝ) : ℂ)) * (star pd.U.val * B) * pd.U.val).trace :=
            Matrix.trace_mul_comm _ _
      _ = (Matrix.diagonal (fun i => (((pd.a_vec i) ^ p : ℝ) : ℂ)) * (star pd.U.val * B * pd.U.val)).trace := by
            simp only [Matrix.mul_assoc]
  rw [htr, Matrix.trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  rw [Finset.sum_eq_single i]
  · rw [Matrix.diagonal_apply_eq, pd.hd_diag i, ← Complex.ofReal_mul, Complex.ofReal_re]
  · intro j _ hji
    simp [Matrix.diagonal_apply_ne _ (Ne.symm hji)]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

lemma posDef_smul_real {d : ℕ} {A : Mat d} (hA : A.PosDef) {t : ℝ} (ht : 0 < t) :
    (t • A).PosDef := by
  have heq : t • A = cfc (fun x : ℝ => t * x) A := by
    rw [cfc_herm_eq hA.isHermitian]
    have hdiag : Matrix.diagonal (fun i : Fin d => (((t * hA.isHermitian.eigenvalues i) : ℝ) : ℂ)) =
        t • Matrix.diagonal (fun i : Fin d => (hA.isHermitian.eigenvalues i : ℂ)) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [Complex.real_smul]
      · simp [hij]
    rw [hdiag, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    conv_lhs => rw [hA.isHermitian.spectral_theorem]
    rfl
  rw [heq]
  exact cfc_posDef_of_pos hA.isHermitian (fun x => t * x) (fun i => mul_pos ht (hA.eigenvalues_pos i))

lemma posSemidef_smul_real {d : ℕ} {A : Mat d} (hA : A.PosDef) {t : ℝ} (ht : 0 ≤ t) :
    (t • A).PosSemidef := by
  have heq : t • A = cfc (fun x : ℝ => t * x) A - cfc (fun _ : ℝ => (0 : ℝ)) A := by
    have h0 : cfc (fun _ : ℝ => (0 : ℝ)) A = 0 := by
      rw [cfc_herm_eq hA.isHermitian]
      simp
    rw [h0, sub_zero, cfc_herm_eq hA.isHermitian]
    have hdiag : Matrix.diagonal (fun i : Fin d => (((t * hA.isHermitian.eigenvalues i) : ℝ) : ℂ)) =
        t • Matrix.diagonal (fun i : Fin d => (hA.isHermitian.eigenvalues i : ℂ)) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [Complex.real_smul]
      · simp [hij]
    rw [hdiag, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    conv_lhs => rw [hA.isHermitian.spectral_theorem]
    rfl
  rw [heq]
  exact cfc_sub_posSemidef_of_le hA.isHermitian (fun _ => 0) (fun x => t * x)
    (fun i => mul_nonneg ht (hA.eigenvalues_pos i).le)

lemma rayleigh_lower_bound {d : ℕ} (hd : 0 < d) {M : Mat d} (hM : M.IsHermitian)
    (x : Fin d → ℂ) :
    ((specMin hd hM : ℝ) : ℂ) * (star x ⬝ᵥ x) ≤ star x ⬝ᵥ M.mulVec x := by
  have hpsd : (M - (specMin hd hM : ℝ) • (1 : Mat d)).PosSemidef := by
    have heq : M - (specMin hd hM : ℝ) • (1 : Mat d) =
        cfc (fun t : ℝ => t) M - cfc (fun _ : ℝ => specMin hd hM) M := by
      rw [cfc_id_eq hM]
      congr 1
      rw [cfc_herm_eq hM]
      have hd1 : Matrix.diagonal (fun _ : Fin d => (specMin hd hM : ℂ)) =
          (specMin hd hM : ℝ) • (1 : Mat d) := by
        ext i j
        by_cases hij : i = j
        · subst hij; simp [Complex.real_smul]
        · simp [hij]
      rw [hd1, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, unitary_mul_star hM.eigenvectorUnitary]
    rw [heq]
    exact cfc_sub_posSemidef_of_le hM (fun _ => specMin hd hM) (fun t => t)
      (fun i => specMin_le_eigenvalues hd hM i)
  have h0 := hpsd.dotProduct_mulVec_nonneg x
  have hsub : star x ⬝ᵥ (M - (specMin hd hM : ℝ) • (1 : Mat d)).mulVec x =
      star x ⬝ᵥ M.mulVec x - ((specMin hd hM : ℝ) : ℂ) * (star x ⬝ᵥ x) := by
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, Complex.real_smul]
  rw [hsub] at h0
  exact sub_nonneg.mp h0

lemma linear_comb_posDef {d : ℕ} {A B : Mat d} (hA : A.PosDef) (hB : B.PosDef)
    {t : ℝ} (ht : 0 < t) : (t • A + B).PosDef :=
  (posDef_smul_real hA ht).add hB

lemma pencil_eigenvalue_lower {d : ℕ} (hd : 0 < d) {A B : Mat d}
    (hA : A.PosDef) (hB : B.PosDef) {t : ℝ} (ht : 0 < t) (j : Fin d) :
    t * specMin hd hA.isHermitian + specMin hd hB.isHermitian ≤
      sortedEigenvalues (linear_comb_posDef hA hB ht).isHermitian j := by
  set M : Mat d := t • A + B
  have hM : M.IsHermitian := (linear_comb_posDef hA hB ht).isHermitian
  set i : Fin d := Tuple.sort hM.eigenvalues j
  set v : Fin d → ℂ := ⇑(hM.eigenvectorBasis i)
  have hv_norm : star v ⬝ᵥ v = 1 := by
    have h1 := (hM.eigenvectorBasis.orthonormal.1 i)
    rw [EuclideanSpace.norm_eq] at h1
    have hsq : ∑ k : Fin d, ‖v k‖ ^ 2 = 1 := by
      have h0 : 0 ≤ ∑ k : Fin d, ‖v k‖ ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg (‖v k‖)
      have := Real.sq_sqrt h0
      rw [h1, one_pow] at this
      exact this.symm
    have hdot : star v ⬝ᵥ v = ∑ k : Fin d, ((‖v k‖ ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, Pi.star_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [RCLike.star_def, Complex.conj_mul', Complex.ofReal_pow]
    rw [hdot, ← Complex.ofReal_sum, hsq, Complex.ofReal_one]
  have hMv : M.mulVec v = ((hM.eigenvalues i : ℝ) : ℂ) • v := by
    simpa [v] using hM.mulVec_eigenvectorBasis i
  have hquadM : star v ⬝ᵥ M.mulVec v = ((hM.eigenvalues i : ℝ) : ℂ) := by
    rw [hMv, dotProduct_smul, hv_norm, smul_eq_mul, mul_one]
  have hA_le := rayleigh_lower_bound hd hA.isHermitian v
  have hB_le := rayleigh_lower_bound hd hB.isHermitian v
  rw [hv_norm, mul_one] at hA_le hB_le
  have hsplit : star v ⬝ᵥ M.mulVec v =
      ((t : ℝ) : ℂ) * (star v ⬝ᵥ A.mulVec v) + star v ⬝ᵥ B.mulVec v := by
    simp only [M, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul,
      Complex.real_smul]
  rw [hquadM] at hsplit
  have hA_re : specMin hd hA.isHermitian ≤ (star v ⬝ᵥ A.mulVec v).re := (Complex.le_def.mp hA_le).1
  have hB_re : specMin hd hB.isHermitian ≤ (star v ⬝ᵥ B.mulVec v).re := (Complex.le_def.mp hB_le).1
  have hre := congrArg Complex.re hsplit
  simp only [Complex.ofReal_re, Complex.add_re, Complex.mul_re, Complex.ofReal_im,
    zero_mul, sub_zero] at hre
  change t * specMin hd hA.isHermitian + specMin hd hB.isHermitian ≤ hM.eigenvalues i
  rw [hre]
  nlinarith

/-! ### Part 2: Word average identity from the pinching formula -/

lemma pow_add_eq_sum_words {R : Type*} [Ring R] (X Y : R) (N : ℕ) :
    (X + Y) ^ N = ∑ w : Fin N → Bool, (List.ofFn (fun i => if w i then X else Y)).prod := by
  induction N with
  | zero =>
    simp
  | succ N ih =>
    rw [pow_succ', ih, add_mul, Finset.mul_sum, Finset.mul_sum]
    have hsplit : (∑ w : Fin (N + 1) → Bool,
        (List.ofFn (fun i => if w i then X else Y)).prod) =
      ∑ p : Bool × (Fin N → Bool),
        (if p.1 then X else Y) * (List.ofFn (fun i => if p.2 i then X else Y)).prod := by
      refine (Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (N + 1) => Bool)).symm _ _ ?_)
      intro w
      have hw : Fin.consEquiv (fun _ : Fin (N + 1) => Bool)
          ((Fin.consEquiv (fun _ : Fin (N + 1) => Bool)).symm w) = w :=
        (Fin.consEquiv _).apply_symm_apply w
      set p := (Fin.consEquiv (fun _ : Fin (N + 1) => Bool)).symm w
      have hp : w = Fin.cons p.1 p.2 := hw.symm
      rw [hp, List.ofFn_succ, List.prod_cons]
      simp [Fin.cons_zero, Fin.cons_succ]
    rw [hsplit, Fintype.sum_prod_type]
    simp

lemma list_prod_smul_false {d : ℕ} (A B : Mat d) (t : ℂ) {N : ℕ} (w : Fin N → Bool) :
    (List.ofFn (fun i => if w i then A else t • B)).prod =
      t ^ (Finset.univ.filter (fun i => w i = false)).card •
      (List.ofFn (fun i => if w i then A else B)).prod := by
  induction N with
  | zero =>
    simp
  | succ N ih =>
    rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons]
    have hih := ih (fun i => w (Fin.succ i))
    rw [hih]
    have hcard : (Finset.univ.filter (fun i : Fin (N + 1) => w i = false)).card =
        (if w 0 = false then 1 else 0) +
        (Finset.univ.filter (fun i : Fin N => w (Fin.succ i) = false)).card := by
      rw [Fin.card_filter_univ_succ]
      by_cases hw : w 0 = false <;> simp [hw, add_comm]
    rw [hcard, pow_add]
    cases hw0 : w 0 with
    | true =>
      simp
    | false =>
      simp [smul_smul, mul_comm]

lemma choose_mul_second_deriv (n m : ℕ) (hm : 2 ≤ m) :
    (n + m) * (n + m - 1) * Nat.choose (n + m - 2) (m - 2) =
      Nat.choose (n + m) n * m * (m - 1) := by
  have h1 : Nat.choose (n + m) m * m = (n + m) * Nat.choose (n + m - 1) (m - 1) := by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have hN : n + (m' + 1) = (n + m') + 1 := by omega
    rw [hN, Nat.add_one_sub_one, Nat.add_one_sub_one]
    have hstep := Nat.add_one_mul_choose_eq (n + m') m'
    linarith [mul_comm (m' + 1) (Nat.choose (n + m' + 1) (m' + 1))]
  have h2 : Nat.choose (n + m - 1) (m - 1) * (m - 1) =
      (n + m - 1) * Nat.choose (n + m - 2) (m - 2) := by
    obtain ⟨m'', rfl⟩ : ∃ m'', m = m'' + 2 := ⟨m - 2, by omega⟩
    have hN1 : n + (m'' + 2) - 1 = (n + m'') + 1 := by omega
    have hN2 : n + (m'' + 2) - 2 = n + m'' := by omega
    have hm1 : m'' + 2 - 1 = m'' + 1 := by omega
    have hm2 : m'' + 2 - 2 = m'' := by omega
    rw [hN1, hN2, hm1, hm2]
    have hstep := Nat.add_one_mul_choose_eq (n + m'') m''
    linarith [mul_comm (m'' + 1) (Nat.choose (n + m'' + 1) (m'' + 1))]
  have hsymm : Nat.choose (n + m) n = Nat.choose (n + m) m := by
    rw [← Nat.choose_symm (Nat.le_add_right n m)]
    congr 1
    omega
  rw [hsymm]
  calc (n + m) * (n + m - 1) * Nat.choose (n + m - 2) (m - 2)
      = (n + m) * ((n + m - 1) * Nat.choose (n + m - 2) (m - 2)) := by ring
    _ = (n + m) * (Nat.choose (n + m - 1) (m - 1) * (m - 1)) := by rw [← h2]
    _ = ((n + m) * Nat.choose (n + m - 1) (m - 1)) * (m - 1) := by ring
    _ = (Nat.choose (n + m) m * m) * (m - 1) := by rw [← h1]
    _ = Nat.choose (n + m) m * m * (m - 1) := by ring

lemma integrable_mul_k_of_continuous {d : ℕ} {A B : Mat d}
    {a_min a_max b_min b_max : ℝ} (pd : PinchingData A B a_min a_max b_min b_max)
    {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f (Icc a_min a_max ×ˢ Icc b_min b_max)) :
    Integrable (fun q : ℝ × ℝ => f q * pd.k q) volume := by
  set K : Set (ℝ × ℝ) := Icc a_min a_max ×ˢ Icc b_min b_max
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_meas : MeasurableSet K := (isClosed_Icc.prod isClosed_Icc).measurableSet
  have hbdd : ∃ C : ℝ, ∀ q ∈ K, ‖f q‖ ≤ C := by
    rcases K.eq_empty_or_nonempty with hE | hNE
    · exact ⟨0, fun q hq => by rw [hE] at hq; exact False.elim hq⟩
    · obtain ⟨q0, -, hmax⟩ := hK_comp.exists_isMaxOn hNE hf.norm
      exact ⟨‖f q0‖, fun q hq => hmax hq⟩
  obtain ⟨C, hC⟩ := hbdd
  have haes : AEStronglyMeasurable (fun q : ℝ × ℝ => f q * pd.k q) volume := by
    have hEq : (fun q : ℝ × ℝ => f q * pd.k q) =
        (fun q : ℝ × ℝ => K.indicator f q * pd.k q) := by
      ext q
      by_cases hq : q ∈ K
      · simp [Set.indicator_of_mem hq]
      · simp [Set.indicator_of_notMem hq, pd.hk_support q hq]
    rw [hEq]
    have hf_meas : AEStronglyMeasurable (K.indicator f) volume :=
      (aestronglyMeasurable_indicator_iff hK_meas).mpr (hf.aestronglyMeasurable hK_meas)
    exact hf_meas.mul pd.hk_integrable.aestronglyMeasurable
  refine (pd.hk_integrable.const_mul (max C 0)).mono' haes (Filter.Eventually.of_forall fun q => ?_)
  by_cases hq : q ∈ K
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pd.hk_nonneg q)]
    have h1 : |f q| ≤ max C 0 := le_trans (hC q hq) (le_max_left C 0)
    exact mul_le_mul_of_nonneg_right h1 (pd.hk_nonneg q)
  · simp [pd.hk_support q hq]

lemma deriv_deriv_pow_nat (N : ℕ) (hN : 2 ≤ N) (v : ℝ) :
    deriv (deriv (fun x : ℝ => x ^ N)) v = (N : ℝ) * ((N : ℝ) - 1) * v ^ (N - 2) := by
  have hd1 : deriv (fun x : ℝ => x ^ N) = fun x : ℝ => (N : ℝ) * x ^ (N - 1) := by
    ext x
    exact (hasDerivAt_pow N x).deriv
  rw [hd1]
  have hd2 : HasDerivAt (fun x : ℝ => (N : ℝ) * x ^ (N - 1))
      ((N : ℝ) * (((N - 1 : ℕ) : ℝ) * v ^ (N - 1 - 1))) v :=
    (hasDerivAt_pow (N - 1) v).const_mul (N : ℝ)
  rw [hd2.deriv, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  have hsub : N - 1 - 1 = N - 2 := by omega
  rw [hsub]
  ring

lemma coeff_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (m : ℕ) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m :=
  map_sum (Polynomial.lcoeff ℝ m) f s

lemma eval_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (t : ℝ) :
    (∑ i ∈ s, f i).eval t = ∑ i ∈ s, (f i).eval t :=
  map_sum (Polynomial.evalRingHom t) f s

lemma wordAvg_re_eq_pinch {d : ℕ} {A B : Mat d} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {a_min a_max b_min b_max : ℝ} (pd : PinchingData A B a_min a_max b_min b_max)
    (n m : ℕ) (hm : 2 ≤ m) :
    (wordAvg n m A B).re =
      (∑ i : Fin d, (pd.a_vec i) ^ n * (pd.d_vec i) ^ m) +
      (m : ℝ) * ((m : ℝ) - 1) * ∫ q : ℝ × ℝ, q.1 ^ n * q.2 ^ (m - 2) * pd.k q := by
  set N : ℕ := n + m
  have hN : 2 ≤ N := by omega
  let P : ℝ[X] := ∑ w : Fin N → Bool,
    Polynomial.C ((List.ofFn (fun i => if w i then A else B)).prod.trace.re) *
    Polynomial.X ^ (Finset.univ.filter (fun i => w i = false)).card
  let Q : ℝ[X] :=
    (∑ i : Fin d, (Polynomial.C (pd.a_vec i) + Polynomial.C (pd.d_vec i) * Polynomial.X) ^ N) +
    Polynomial.X ^ 2 * Polynomial.C ((N : ℝ) * ((N : ℝ) - 1)) *
      (∑ j ∈ Finset.range (N - 1),
        Polynomial.C (((Nat.choose (N - 2) j : ℕ) : ℝ) *
          ∫ q : ℝ × ℝ, q.1 ^ (N - 2 - j) * q.2 ^ j * pd.k q) * Polynomial.X ^ j)
  have heval : ∀ t : ℝ, P.eval t = Q.eval t := by
    intro t
    have hHerm : (A + t • B).IsHermitian := hA.add (isHermitian_smul_real hB t)
    have hpinch := pd.hpinch 1 t Set.univ (fun v : ℝ => v ^ N) isOpen_univ
      (fun _ _ _ _ => Set.mem_univ _) (contDiff_id.pow N).contDiffOn
    rw [one_smul, cfc_pow_eq_pow hHerm N] at hpinch
    have hP : P.eval t = ((A + t • B) ^ N).trace.re := by
      have htB : t • B = (t : ℂ) • B := by ext i j; simp [Complex.real_smul]
      rw [htB, pow_add_eq_sum_words A ((t : ℂ) • B) N, Matrix.trace_sum, Complex.re_sum]
      simp only [P]
      rw [eval_finset_sum_real]
      simp_rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [list_prod_smul_false A B (t : ℂ) w, Matrix.trace_smul, smul_eq_mul]
      have hpow : ((t : ℂ) ^ (Finset.univ.filter (fun i => w i = false)).card) =
          (((t ^ (Finset.univ.filter (fun i => w i = false)).card : ℝ)) : ℂ) := by
        simp
      rw [hpow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_comm]
    have hQ : Q.eval t =
        (∑ i : Fin d, (1 * pd.a_vec i + t * pd.d_vec i) ^ N) +
        t ^ 2 * ∫ q : ℝ × ℝ, deriv (deriv (fun v : ℝ => v ^ N)) (1 * q.1 + t * q.2) * pd.k q := by
      have hderiv_eq : ∀ q : ℝ × ℝ,
          deriv (deriv (fun v : ℝ => v ^ N)) (1 * q.1 + t * q.2) * pd.k q =
          (N : ℝ) * ((N : ℝ) - 1) *
            ∑ j ∈ Finset.range (N - 1),
              ((Nat.choose (N - 2) j : ℕ) : ℝ) * t ^ j * (q.1 ^ (N - 2 - j) * q.2 ^ j * pd.k q) := by
        intro q
        rw [deriv_deriv_pow_nat N hN, one_mul]
        have hbin : (q.1 + t * q.2) ^ (N - 2) =
            ∑ j ∈ Finset.range (N - 1),
              (t * q.2) ^ j * q.1 ^ (N - 2 - j) * ((Nat.choose (N - 2) j : ℕ) : ℝ) := by
          have hr : N - 1 = (N - 2) + 1 := by omega
          rw [hr, add_comm (q.1) (t * q.2), add_pow]
        rw [hbin, mul_assoc, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_pow]
        ring
      simp_rw [hderiv_eq]
      rw [MeasureTheory.integral_const_mul]
      have hint : ∀ j ∈ Finset.range (N - 1),
          Integrable (fun q : ℝ × ℝ =>
            ((Nat.choose (N - 2) j : ℕ) : ℝ) * t ^ j * (q.1 ^ (N - 2 - j) * q.2 ^ j * pd.k q)) volume := by
        intro j _
        exact (integrable_mul_k_of_continuous pd (by fun_prop)).const_mul _
      rw [MeasureTheory.integral_finsetSum _ hint]
      simp_rw [MeasureTheory.integral_const_mul]
      simp only [Q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
        Polynomial.eval_X, one_mul]
      rw [eval_finset_sum_real, eval_finset_sum_real]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X]
        ring
      · rw [mul_assoc, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        ring
    rw [hP, hQ]
    exact hpinch
  have hPQ : P = Q := Polynomial.funext heval
  have hcoeff := congrArg (fun r : ℝ[X] => r.coeff m) hPQ
  have hPcoeff : P.coeff m = ((Nat.choose N n : ℕ) : ℝ) * (wordAvg n m A B).re := by
    simp only [P]
    rw [coeff_finset_sum_real]
    simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    have hsum : (∑ w : Fin N → Bool,
        ((List.ofFn (fun i => if w i then A else B)).prod.trace.re) *
          if m = (Finset.univ.filter (fun i => w i = false)).card then 1 else 0) =
        ∑ w ∈ (Finset.univ : Finset (Fin N → Bool)).filter
          (fun w => (Finset.univ.filter (fun i => w i = true)).card = n),
          (List.ofFn (fun i => if w i then A else B)).prod.trace.re := by
      have hite : ∀ w : Fin N → Bool,
          ((List.ofFn (fun i => if w i then A else B)).prod.trace.re) *
            (if m = (Finset.univ.filter (fun i => w i = false)).card then 1 else 0) =
          if m = (Finset.univ.filter (fun i => w i = false)).card then
            (List.ofFn (fun i => if w i then A else B)).prod.trace.re else 0 := by
        intro w; split_ifs <;> simp
      simp_rw [hite]
      rw [← Finset.sum_filter]
      have hfilt : (Finset.univ : Finset (Fin N → Bool)).filter
          (fun w => m = (Finset.univ.filter (fun i => w i = false)).card) =
          (Finset.univ : Finset (Fin N → Bool)).filter
          (fun w => (Finset.univ.filter (fun i => w i = true)).card = n) := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have htot : (Finset.univ.filter (fun i : Fin N => w i = true)).card +
            (Finset.univ.filter (fun i : Fin N => w i = false)).card = N := by
          have hdisj : Disjoint (Finset.univ.filter (fun i : Fin N => w i = true))
              (Finset.univ.filter (fun i : Fin N => w i = false)) := by
            rw [Finset.disjoint_filter]
            intro i _ h1 h2
            rw [h1] at h2
            cases h2
          rw [← Finset.card_union_of_disjoint hdisj]
          have hunion : Finset.univ.filter (fun i : Fin N => w i = true) ∪
              Finset.univ.filter (fun i : Fin N => w i = false) = Finset.univ := by
            ext i
            cases hi : w i <;> simp
          rw [hunion, Finset.card_univ, Fintype.card_fin]
        omega
      rw [hfilt]
    rw [hsum]
    unfold wordAvg
    have hch_ne : ((Nat.choose N n : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (Nat.le_add_right n m)).ne'
    have hdiv : ((∑ w ∈ (Finset.univ : Finset (Fin N → Bool)).filter
          (fun w => (Finset.univ.filter (fun i => w i = true)).card = n),
          (List.ofFn (fun i => if w i then A else B)).prod.trace) /
        ((Nat.choose N n : ℕ) : ℂ)).re =
        (∑ w ∈ (Finset.univ : Finset (Fin N → Bool)).filter
          (fun w => (Finset.univ.filter (fun i => w i = true)).card = n),
          (List.ofFn (fun i => if w i then A else B)).prod.trace.re) /
        ((Nat.choose N n : ℕ) : ℝ) := by
      rw [← Complex.ofReal_natCast, Complex.div_ofReal_re, Complex.re_sum]
    change _ = ((Nat.choose N n : ℕ) : ℝ) * _
    rw [hdiv]
    field_simp [hch_ne]
  have hQcoeff : Q.coeff m =
      ((Nat.choose N n : ℕ) : ℝ) *
        ((∑ i : Fin d, (pd.a_vec i) ^ n * (pd.d_vec i) ^ m) +
        (m : ℝ) * ((m : ℝ) - 1) * ∫ q : ℝ × ℝ, q.1 ^ n * q.2 ^ (m - 2) * pd.k q) := by
    simp only [Q, Polynomial.coeff_add]
    rw [coeff_finset_sum_real]
    have hpart1 : ∀ i : Fin d,
        ((Polynomial.C (pd.a_vec i) + Polynomial.C (pd.d_vec i) * Polynomial.X) ^ N).coeff m =
        ((Nat.choose N n : ℕ) : ℝ) * ((pd.a_vec i) ^ n * (pd.d_vec i) ^ m) := by
      intro i
      rw [add_comm (Polynomial.C (pd.a_vec i)), add_pow, coeff_finset_sum_real]
      have hsingle : ∀ j ∈ Finset.range (N + 1),
          ((Polynomial.C (pd.d_vec i) * Polynomial.X) ^ j * Polynomial.C (pd.a_vec i) ^ (N - j) *
            ((Nat.choose N j : ℕ) : ℝ[X])).coeff m =
          if j = m then ((Nat.choose N m : ℕ) : ℝ) * ((pd.a_vec i) ^ (N - m) * (pd.d_vec i) ^ m) else 0 := by
        intro j _
        rw [mul_pow, ← Polynomial.C_pow, ← Polynomial.C_pow, ← Polynomial.C_eq_natCast]
        have hrearr : Polynomial.C (pd.d_vec i ^ j) * Polynomial.X ^ j *
            Polynomial.C (pd.a_vec i ^ (N - j)) * Polynomial.C ((Nat.choose N j : ℕ) : ℝ) =
            Polynomial.C (((Nat.choose N j : ℕ) : ℝ) * (pd.a_vec i ^ (N - j) * pd.d_vec i ^ j)) *
            Polynomial.X ^ j := by
          simp only [map_mul]
          ring
        rw [hrearr, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        by_cases hjm : j = m
        · subst hjm; simp
        · simp [hjm, Ne.symm hjm]
      rw [Finset.sum_congr rfl hsingle, Finset.sum_ite_eq' (Finset.range (N + 1)) m]
      have hm_mem : m ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
      simp only [hm_mem, ite_true]
      have hsymm : Nat.choose N n = Nat.choose N m := by
        rw [← Nat.choose_symm (Nat.le_add_right n m)]
        congr 1; omega
      have hNm : N - m = n := by omega
      rw [hsymm, hNm]
    have hpart2 : (Polynomial.X ^ 2 * Polynomial.C ((N : ℝ) * ((N : ℝ) - 1)) *
        (∑ j ∈ Finset.range (N - 1),
          Polynomial.C (((Nat.choose (N - 2) j : ℕ) : ℝ) *
            ∫ q : ℝ × ℝ, q.1 ^ (N - 2 - j) * q.2 ^ j * pd.k q) * Polynomial.X ^ j)).coeff m =
        ((Nat.choose N n : ℕ) : ℝ) * ((m : ℝ) * ((m : ℝ) - 1) *
          ∫ q : ℝ × ℝ, q.1 ^ n * q.2 ^ (m - 2) * pd.k q) := by
      have hrearr : Polynomial.X ^ 2 * Polynomial.C ((N : ℝ) * ((N : ℝ) - 1)) *
          (∑ j ∈ Finset.range (N - 1),
            Polynomial.C (((Nat.choose (N - 2) j : ℕ) : ℝ) *
              ∫ q : ℝ × ℝ, q.1 ^ (N - 2 - j) * q.2 ^ j * pd.k q) * Polynomial.X ^ j) =
          Polynomial.C ((N : ℝ) * ((N : ℝ) - 1)) *
            (Polynomial.X ^ 2 * ∑ j ∈ Finset.range (N - 1),
              Polynomial.C (((Nat.choose (N - 2) j : ℕ) : ℝ) *
                ∫ q : ℝ × ℝ, q.1 ^ (N - 2 - j) * q.2 ^ j * pd.k q) * Polynomial.X ^ j) := by
        ring
      rw [hrearr, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
      have h2m : 2 ≤ m := hm
      simp only [h2m, ite_true]
      rw [coeff_finset_sum_real]
      simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      have hsingle : ∀ j ∈ Finset.range (N - 1),
          (((Nat.choose (N - 2) j : ℕ) : ℝ) *
            ∫ q : ℝ × ℝ, q.1 ^ (N - 2 - j) * q.2 ^ j * pd.k q) *
            (if m - 2 = j then 1 else 0) =
          if j = m - 2 then ((Nat.choose (N - 2) (m - 2) : ℕ) : ℝ) *
            ∫ q : ℝ × ℝ, q.1 ^ n * q.2 ^ (m - 2) * pd.k q else 0 := by
        intro j _
        by_cases hj : j = m - 2
        · subst hj
          have hsub : N - 2 - (m - 2) = n := by omega
          simp [hsub]
        · simp [hj, Ne.symm hj]
      rw [Finset.sum_congr rfl hsingle, Finset.sum_ite_eq' (Finset.range (N - 1)) (m - 2)]
      have hm2_mem : m - 2 ∈ Finset.range (N - 1) := Finset.mem_range.mpr (by omega)
      simp only [hm2_mem, ite_true]
      have hcomb : ((N : ℝ) * ((N : ℝ) - 1)) * ((Nat.choose (N - 2) (m - 2) : ℕ) : ℝ) =
          ((Nat.choose N n : ℕ) : ℝ) * ((m : ℝ) * ((m : ℝ) - 1)) := by
        have hnat := choose_mul_second_deriv n m hm
        have hcast : (((n + m) * (n + m - 1) * Nat.choose (n + m - 2) (m - 2) : ℕ) : ℝ) =
            ((Nat.choose (n + m) n * m * (m - 1) : ℕ) : ℝ) := by
          exact_mod_cast hnat
        simp only [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n + m),
          Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one] at hcast
        linarith
      calc ((N : ℝ) * ((N : ℝ) - 1)) * (((Nat.choose (N - 2) (m - 2) : ℕ) : ℝ) *
            ∫ q : ℝ × ℝ, q.1 ^ n * q.2 ^ (m - 2) * pd.k q)
          = (((N : ℝ) * ((N : ℝ) - 1)) * ((Nat.choose (N - 2) (m - 2) : ℕ) : ℝ)) *
            ∫ q : ℝ × ℝ, q.1 ^ n * q.2 ^ (m - 2) * pd.k q := by ring
        _ = ((Nat.choose N n : ℕ) : ℝ) * ((m : ℝ) * ((m : ℝ) - 1) *
            ∫ q : ℝ × ℝ, q.1 ^ n * q.2 ^ (m - 2) * pd.k q) := by rw [hcomb]; ring
    rw [Finset.sum_congr rfl fun i _ => hpart1 i, hpart2, ← Finset.mul_sum, ← mul_add]
  rw [hPcoeff, hQcoeff] at hcoeff
  have hch_pos : (0 : ℝ) < ((Nat.choose N n : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_add_right n m)
  exact mul_left_cancel₀ hch_pos.ne' hcoeff

/-! ### Part 3: Split divergence `psi`, functionals `LNeg` / `LPos`, and exact sum identity -/

def psi (x : ℝ) : ℝ := x - 1 - Real.log x

def psiNeg (x : ℝ) : ℝ := if x < 1 then psi x else 0

def psiPos (x : ℝ) : ℝ := if 1 < x then psi x else 0

lemma psi_one : psi 1 = 0 := by simp [psi]

lemma psi_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ psi x := by
  unfold psi
  linarith [Real.log_le_sub_one_of_pos hx]

lemma psiNeg_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ psiNeg x := by
  unfold psiNeg
  split_ifs
  · exact psi_nonneg hx
  · exact le_rfl

lemma psiPos_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ psiPos x := by
  unfold psiPos
  split_ifs
  · exact psi_nonneg hx
  · exact le_rfl

lemma psiNeg_add_psiPos (x : ℝ) : psiNeg x + psiPos x = psi x := by
  unfold psiNeg psiPos
  rcases lt_trichotomy x 1 with h | rfl | h
  · simp [h, not_lt.mpr h.le]
  · simp [psi_one]
  · simp [h, not_lt.mpr h.le]

lemma psiNeg_eq_zero_of_one_le {x : ℝ} (hx : 1 ≤ x) : psiNeg x = 0 := by
  unfold psiNeg
  split_ifs with h
  · linarith
  · rfl

lemma psiPos_eq_zero_of_le_one {x : ℝ} (hx : x ≤ 1) : psiPos x = 0 := by
  unfold psiPos
  split_ifs with h
  · linarith
  · rfl

lemma psi_min_div_eq_psiNeg {c r : ℝ} (hr : 0 < r) :
    psi (min c r / r) = psiNeg (c / r) := by
  unfold psiNeg
  by_cases hcr : c < r
  · have h1 : c / r < 1 := (div_lt_one hr).mpr hcr
    rw [min_eq_left hcr.le]
    simp only [h1, ite_true]
  · push Not at hcr
    have h1 : ¬ c / r < 1 := not_lt.mpr ((one_le_div hr).mpr hcr)
    rw [min_eq_right hcr, div_self hr.ne', psi_one]
    simp only [h1, ite_false]

lemma continuousOn_psiNeg : ContinuousOn psiNeg (Ioi 0) := by
  intro x hx
  have hx0 : 0 < x := hx
  rcases lt_trichotomy x 1 with hlt | rfl | hgt
  · have hev : psiNeg =ᶠ[𝓝 x] psi := by
      filter_upwards [Iio_mem_nhds hlt] with y hy
      have hy1 : y < 1 := hy
      simp only [psiNeg, hy1, ite_true]
    have hcont : ContinuousAt psi x := by
      unfold psi
      exact ((continuousAt_id.sub continuousAt_const).sub (Real.continuousAt_log hx0.ne'))
    exact (hcont.congr hev.symm).continuousWithinAt
  · rw [ContinuousWithinAt, psiNeg_eq_zero_of_one_le le_rfl]
    have hcont_psi : Tendsto psi (𝓝 (1 : ℝ)) (𝓝 0) := by
      rw [← psi_one]
      unfold psi
      exact ((continuousAt_id.sub continuousAt_const).sub (Real.continuousAt_log one_ne_zero))
    rw [Metric.tendsto_nhds] at hcont_psi ⊢
    intro ε hε
    filter_upwards [(hcont_psi ε hε).filter_mono nhdsWithin_le_nhds] with y hy
    unfold psiNeg
    split_ifs
    · exact hy
    · simpa [Real.dist_eq] using hε
  · have hev : psiNeg =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hgt] with y hy
      have hy1 : 1 < y := hy
      exact psiNeg_eq_zero_of_one_le hy1.le
    exact (continuousAt_const.congr hev.symm).continuousWithinAt

lemma measure_curve_zero {a_min a_max b_min b_max p r : ℝ} (ha : 0 < a_min) :
    volume {q : ℝ × ℝ | q ∈ Icc a_min a_max ×ˢ Icc b_min b_max ∧ q.1 ^ p * q.2 = r} = 0 := by
  set S : Set (ℝ × ℝ) := {q : ℝ × ℝ | q ∈ Icc a_min a_max ×ˢ Icc b_min b_max ∧ q.1 ^ p * q.2 = r}
  have hS_closed : IsClosed S := by
    have hK : IsClosed (Icc a_min a_max ×ˢ Icc b_min b_max) := isClosed_Icc.prod isClosed_Icc
    have hcont : ContinuousOn (fun q : ℝ × ℝ => q.1 ^ p * q.2)
        (Icc a_min a_max ×ˢ Icc b_min b_max) := by
      refine ContinuousOn.mul ?_ continuous_snd.continuousOn
      refine ContinuousOn.rpow_const continuous_fst.continuousOn fun q hq => Or.inl ?_
      exact (lt_of_lt_of_le ha hq.1.1).ne'
    have hpre : S = (Icc a_min a_max ×ˢ Icc b_min b_max) ∩ (fun q : ℝ × ℝ => q.1 ^ p * q.2) ⁻¹' {r} := rfl
    rw [hpre]
    exact hcont.preimage_isClosed_of_isClosed hK isClosed_singleton
  rw [Measure.volume_eq_prod, Measure.prod_apply hS_closed.measurableSet]
  have hslice : ∀ a : ℝ, volume (Prod.mk a ⁻¹' S) = 0 := by
    intro a
    by_cases ha_mem : a ∈ Icc a_min a_max
    · have ha_pos : 0 < a := lt_of_lt_of_le ha ha_mem.1
      have hap_ne : a ^ p ≠ 0 := (Real.rpow_pos_of_pos ha_pos p).ne'
      have hsub : Prod.mk a ⁻¹' S ⊆ {r / a ^ p} := by
        intro b hb
        change (a, b) ∈ S at hb
        simp only [Set.mem_singleton_iff]
        exact eq_div_of_mul_eq hap_ne (by linarith [hb.2])
      exact measure_mono_null hsub (Real.volume_singleton)
    · have hemp : Prod.mk a ⁻¹' S = ∅ := by
        ext b
        simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
        intro hb
        exact ha_mem hb.1.1
      rw [hemp, measure_empty]
  simp [hslice]

def LNeg {d : ℕ} {A B : Mat d} {a_min a_max b_min b_max : ℝ}
    (pd : PinchingData A B a_min a_max b_min b_max) (p r : ℝ) : ℝ :=
  (∑ i : Fin d, psiNeg ((pd.a_vec i) ^ p * pd.d_vec i / r)) +
  ∫ q : ℝ × ℝ, (if q.1 ^ p * q.2 < r then q.2 ^ (-2 : ℤ) * pd.k q else 0)

def LPos {d : ℕ} {A B : Mat d} {a_min a_max b_min b_max : ℝ}
    (pd : PinchingData A B a_min a_max b_min b_max) (p r : ℝ) : ℝ :=
  (∑ i : Fin d, psiPos ((pd.a_vec i) ^ p * pd.d_vec i / r)) +
  ∫ q : ℝ × ℝ, (if r < q.1 ^ p * q.2 then q.2 ^ (-2 : ℤ) * pd.k q else 0)

lemma LNeg_nonneg {d : ℕ} {A B : Mat d} {a_min a_max b_min b_max : ℝ}
    (ha : 0 < a_min) (hb : 0 < b_min)
    (pd : PinchingData A B a_min a_max b_min b_max) (p : ℝ) {r : ℝ} (hr : 0 < r) :
    0 ≤ LNeg pd p r := by
  refine add_nonneg ?_ ?_
  · refine Finset.sum_nonneg fun i _ => psiNeg_nonneg ?_
    have hai : 0 < pd.a_vec i := lt_of_lt_of_le ha (pd.ha_bounds i).1
    have hdi : 0 < pd.d_vec i := lt_of_lt_of_le hb (pd.hd_bounds i).1
    exact div_pos (mul_pos (Real.rpow_pos_of_pos hai p) hdi) hr
  · refine MeasureTheory.integral_nonneg fun q => ?_
    split_ifs
    · by_cases hq : q ∈ Icc a_min a_max ×ˢ Icc b_min b_max
      · have hq2 : 0 < q.2 := lt_of_lt_of_le hb hq.2.1
        exact mul_nonneg (zpow_nonneg hq2.le _) (pd.hk_nonneg q)
      · simp [pd.hk_support q hq]
    · exact le_rfl

lemma LPos_nonneg {d : ℕ} {A B : Mat d} {a_min a_max b_min b_max : ℝ}
    (ha : 0 < a_min) (hb : 0 < b_min)
    (pd : PinchingData A B a_min a_max b_min b_max) (p : ℝ) {r : ℝ} (hr : 0 < r) :
    0 ≤ LPos pd p r := by
  refine add_nonneg ?_ ?_
  · refine Finset.sum_nonneg fun i _ => psiPos_nonneg ?_
    have hai : 0 < pd.a_vec i := lt_of_lt_of_le ha (pd.ha_bounds i).1
    have hdi : 0 < pd.d_vec i := lt_of_lt_of_le hb (pd.hd_bounds i).1
    exact div_pos (mul_pos (Real.rpow_pos_of_pos hai p) hdi) hr
  · refine MeasureTheory.integral_nonneg fun q => ?_
    split_ifs
    · by_cases hq : q ∈ Icc a_min a_max ×ˢ Icc b_min b_max
      · have hq2 : 0 < q.2 := lt_of_lt_of_le hb hq.2.1
        exact mul_nonneg (zpow_nonneg hq2.le _) (pd.hk_nonneg q)
      · simp [pd.hk_support q hq]
    · exact le_rfl

lemma integrable_b_inv_sq_k {d : ℕ} {A B : Mat d} {a_min a_max b_min b_max : ℝ}
    (hb : 0 < b_min) (pd : PinchingData A B a_min a_max b_min b_max) :
    Integrable (fun q : ℝ × ℝ => q.2 ^ (-2 : ℤ) * pd.k q) volume := by
  refine integrable_mul_k_of_continuous pd ?_
  refine ContinuousOn.zpow₀ continuous_snd.continuousOn (-2) fun q hq => Or.inl ?_
  exact (lt_of_lt_of_le hb hq.2.1).ne'

lemma measurableSet_rpow_mul_lt (p r : ℝ) :
    MeasurableSet {q : ℝ × ℝ | q.1 ^ p * q.2 < r} := by
  have hm : Measurable (fun q : ℝ × ℝ => q.1 ^ p * q.2) :=
    (measurable_fst.pow_const p).mul measurable_snd
  exact measurableSet_lt hm measurable_const

lemma measurableSet_rpow_mul_gt (p r : ℝ) :
    MeasurableSet {q : ℝ × ℝ | r < q.1 ^ p * q.2} := by
  have hm : Measurable (fun q : ℝ × ℝ => q.1 ^ p * q.2) :=
    (measurable_fst.pow_const p).mul measurable_snd
  exact measurableSet_lt measurable_const hm

lemma LNeg_add_LPos_eq {d : ℕ} {A B : Mat d} (hA : A.PosDef) (hB : B.PosDef)
    {a_min a_max b_min b_max : ℝ} (ha : 0 < a_min) (hb : 0 < b_min)
    (pd : PinchingData A B a_min a_max b_min b_max) (p : ℝ) {r : ℝ} (hr : 0 < r) :
    let C : Mat d := matPow A (p / 2) * B * matPow A (p / 2)
    let hC : C.PosDef := conjugate_posDef hB (matPow_posDef hA (p / 2))
    LNeg pd p r + LPos pd p r = ∑ i : Fin d, psi (hC.isHermitian.eigenvalues i / r) := by
  intro C hC
  have hint_full := integrable_b_inv_sq_k hb pd
  have hint_lt : Integrable (fun q : ℝ × ℝ => if q.1 ^ p * q.2 < r then q.2 ^ (-2 : ℤ) * pd.k q else 0) volume := by
    have hEq : (fun q : ℝ × ℝ => if q.1 ^ p * q.2 < r then q.2 ^ (-2 : ℤ) * pd.k q else 0) =
        ({q : ℝ × ℝ | q.1 ^ p * q.2 < r}).indicator (fun q => q.2 ^ (-2 : ℤ) * pd.k q) := by
      ext q; simp [Set.indicator]
    rw [hEq]
    exact hint_full.indicator (measurableSet_rpow_mul_lt p r)
  have hint_gt : Integrable (fun q : ℝ × ℝ => if r < q.1 ^ p * q.2 then q.2 ^ (-2 : ℤ) * pd.k q else 0) volume := by
    have hEq : (fun q : ℝ × ℝ => if r < q.1 ^ p * q.2 then q.2 ^ (-2 : ℤ) * pd.k q else 0) =
        ({q : ℝ × ℝ | r < q.1 ^ p * q.2}).indicator (fun q => q.2 ^ (-2 : ℤ) * pd.k q) := by
      ext q; simp [Set.indicator]
    rw [hEq]
    exact hint_full.indicator (measurableSet_rpow_mul_gt p r)
  have hae : (fun q : ℝ × ℝ =>
      (if q.1 ^ p * q.2 < r then q.2 ^ (-2 : ℤ) * pd.k q else 0) +
      (if r < q.1 ^ p * q.2 then q.2 ^ (-2 : ℤ) * pd.k q else 0)) =ᵐ[volume]
      (fun q : ℝ × ℝ => q.2 ^ (-2 : ℤ) * pd.k q) := by
    have hnull : volume {q : ℝ × ℝ | q ∈ Icc a_min a_max ×ˢ Icc b_min b_max ∧ q.1 ^ p * q.2 = r} = 0 :=
      measure_curve_zero ha
    filter_upwards [ae_not_mem_of_measure_zero hnull] with q hq
    by_cases hK : q ∈ Icc a_min a_max ×ˢ Icc b_min b_max
    · have hne : q.1 ^ p * q.2 ≠ r := fun heq => hq ⟨hK, heq⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · simp [hlt, not_lt.mpr hlt.le]
      · simp [hgt, not_lt.mpr hgt.le]
    · simp [pd.hk_support q hK]
  have hsum_L : LNeg pd p r + LPos pd p r =
      (∑ i : Fin d, psi ((pd.a_vec i) ^ p * pd.d_vec i / r)) +
      ∫ q : ℝ × ℝ, q.2 ^ (-2 : ℤ) * pd.k q := by
    unfold LNeg LPos
    rw [← MeasureTheory.integral_congr_ae hae, MeasureTheory.integral_add hint_lt hint_gt]
    have hs : (∑ i : Fin d, psiNeg ((pd.a_vec i) ^ p * pd.d_vec i / r)) +
        (∑ i : Fin d, psiPos ((pd.a_vec i) ^ p * pd.d_vec i / r)) =
        ∑ i : Fin d, psi ((pd.a_vec i) ^ p * pd.d_vec i / r) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => psiNeg_add_psiPos _
    linarith
  rw [hsum_L]
  have hlog_cd : ContDiffOn ℝ 2 Real.log (Ioi 0) :=
    (Real.contDiffOn_log.mono (fun x hx => Set.mem_compl_singleton_iff.mpr (Set.mem_Ioi.mp hx).ne')).of_le le_top
  have hlogA : (cfc Real.log A).trace.re = ∑ i : Fin d, Real.log (pd.a_vec i) := by
    have hpA := pd.hpinch 1 0 (Ioi 0) Real.log isOpen_Ioi
      (fun a ha' _ _ => by simp only [one_mul, zero_mul, add_zero]; exact lt_of_lt_of_le ha ha'.1)
      hlog_cd
    simpa using hpA
  have hlogB : (cfc Real.log B).trace.re =
      (∑ i : Fin d, Real.log (pd.d_vec i)) - ∫ q : ℝ × ℝ, q.2 ^ (-2 : ℤ) * pd.k q := by
    have hpB := pd.hpinch 0 1 (Ioi 0) Real.log isOpen_Ioi
      (fun _ _ b hb' => by simp only [zero_mul, one_mul, zero_add]; exact lt_of_lt_of_le hb hb'.1)
      hlog_cd
    simp only [zero_smul, one_smul, zero_add, zero_mul, one_mul, one_pow] at hpB
    have hderiv_log : ∀ q : ℝ × ℝ,
        deriv (deriv Real.log) q.2 * pd.k q = -(q.2 ^ (-2 : ℤ) * pd.k q) := by
      intro q
      by_cases hK : q ∈ Icc a_min a_max ×ˢ Icc b_min b_max
      · have hq2 : 0 < q.2 := lt_of_lt_of_le hb hK.2.1
        rw [Real.deriv_log']
        have hd2 : HasDerivAt (fun x : ℝ => x⁻¹) (-(q.2 ^ 2)⁻¹) q.2 := hasDerivAt_inv hq2.ne'
        rw [hd2.deriv]
        have hz : (q.2 ^ 2)⁻¹ = q.2 ^ (-2 : ℤ) := by rw [zpow_neg, zpow_two, ← sq]
        rw [hz]
        ring
      · simp [pd.hk_support q hK]
    simp_rw [hderiv_log] at hpB
    rw [MeasureTheory.integral_neg] at hpB
    linarith
  have htrC : C.trace.re = ∑ i : Fin d, (pd.a_vec i) ^ p * pd.d_vec i :=
    trace_conj_eq_pinch_sum hA pd p
  have htrC_eig : C.trace.re = ∑ i : Fin d, hC.isHermitian.eigenvalues i := by
    have h1 := trace_cfc_re hC.isHermitian (fun x : ℝ => x)
    rwa [cfc_id_eq hC.isHermitian] at h1
  have hlogC : ∑ i : Fin d, Real.log (hC.isHermitian.eigenvalues i) =
      p * (∑ i : Fin d, Real.log (pd.a_vec i)) +
      (∑ i : Fin d, Real.log (pd.d_vec i)) - ∫ q : ℝ × ℝ, q.2 ^ (-2 : ℤ) * pd.k q := by
    rw [← trace_cfc_re hC.isHermitian Real.log, trace_log_conj hA hB p, hlogA, hlogB]
    ring
  have hLHS_exp : ∑ i : Fin d, psi ((pd.a_vec i) ^ p * pd.d_vec i / r) =
      (∑ i : Fin d, (pd.a_vec i) ^ p * pd.d_vec i) / r - (d : ℝ) -
      (p * ∑ i : Fin d, Real.log (pd.a_vec i)) -
      (∑ i : Fin d, Real.log (pd.d_vec i)) + (d : ℝ) * Real.log r := by
    have hterm : ∀ i : Fin d, psi ((pd.a_vec i) ^ p * pd.d_vec i / r) =
        ((pd.a_vec i) ^ p * pd.d_vec i) / r - 1 - p * Real.log (pd.a_vec i) -
        Real.log (pd.d_vec i) + Real.log r := by
      intro i
      have hai : 0 < pd.a_vec i := lt_of_lt_of_le ha (pd.ha_bounds i).1
      have hdi : 0 < pd.d_vec i := lt_of_lt_of_le hb (pd.hd_bounds i).1
      unfold psi
      rw [Real.log_div (mul_pos (Real.rpow_pos_of_pos hai p) hdi).ne' hr.ne',
        Real.log_mul (Real.rpow_pos_of_pos hai p).ne' hdi.ne',
        Real.log_rpow hai]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hRHS_exp : ∑ i : Fin d, psi (hC.isHermitian.eigenvalues i / r) =
      (∑ i : Fin d, hC.isHermitian.eigenvalues i) / r - (d : ℝ) -
      (∑ i : Fin d, Real.log (hC.isHermitian.eigenvalues i)) + (d : ℝ) * Real.log r := by
    have hterm : ∀ i : Fin d, psi (hC.isHermitian.eigenvalues i / r) =
        hC.isHermitian.eigenvalues i / r - 1 - Real.log (hC.isHermitian.eigenvalues i) + Real.log r := by
      intro i
      unfold psi
      rw [Real.log_div (hC.eigenvalues_pos i).ne' hr.ne']
      ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [hLHS_exp, hRHS_exp, ← htrC_eig, htrC, hlogC]
  ring

/-! ### Part 4: Elementary 1D FTC integrals (psi moments and Beta kernel) -/

lemma integral_psiNeg_moment {c : ℝ} (hc : 0 < c) {m k : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k) :
    IntegrableOn (fun z : ℝ => z ^ (k - 1) * psiNeg ((z * c) ^ ((1 : ℝ) / (m : ℝ)))) (Ioi 0) ∧
    ∫ z in Ioi (0 : ℝ), z ^ (k - 1) * psiNeg ((z * c) ^ ((1 : ℝ) / (m : ℝ))) =
      c ^ (-(k : ℤ)) / ((m : ℝ) * (k : ℝ) ^ 2 * ((m : ℝ) * (k : ℝ) + 1)) := by
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hcinv : 0 < c⁻¹ := inv_pos.mpr hc
  have hzero_hi : ∀ z : ℝ, c⁻¹ ≤ z →
      z ^ (k - 1) * psiNeg ((z * c) ^ ((1 : ℝ) / (m : ℝ))) = 0 := by
    intro z hz
    have hzc : 1 ≤ z * c := by
      calc (1 : ℝ) = c⁻¹ * c := (inv_mul_cancel₀ hc.ne').symm
        _ ≤ z * c := mul_le_mul_of_nonneg_right hz hc.le
    have hpow : 1 ≤ (z * c) ^ ((1 : ℝ) / (m : ℝ)) := Real.one_le_rpow hzc (by positivity)
    rw [psiNeg_eq_zero_of_one_le hpow, mul_zero]
  set f : ℝ → ℝ := fun z =>
    z ^ (k - 1) * ((z * c) ^ ((1 : ℝ) / (m : ℝ)) - 1 - ((1 : ℝ) / (m : ℝ)) * (Real.log z + Real.log c))
  have hf_eq : ∀ z ∈ Ioo (0 : ℝ) c⁻¹,
      z ^ (k - 1) * psiNeg ((z * c) ^ ((1 : ℝ) / (m : ℝ))) = f z := by
    intro z hz
    have hzc_pos : 0 < z * c := mul_pos hz.1 hc
    have hzc_lt : z * c < 1 := by
      calc z * c < c⁻¹ * c := mul_lt_mul_of_pos_right hz.2 hc
        _ = 1 := inv_mul_cancel₀ hc.ne'
    have hpow_lt : (z * c) ^ ((1 : ℝ) / (m : ℝ)) < 1 :=
      Real.rpow_lt_one hzc_pos.le hzc_lt (by positivity)
    simp only [psiNeg, hpow_lt, ite_true, psi, f]
    rw [Real.log_rpow hzc_pos, Real.log_mul hz.1.ne' hc.ne']
  have hf_int : IntervalIntegrable f volume 0 c⁻¹ := by
    have h1 : IntervalIntegrable (fun z : ℝ => z ^ (k - 1) * (z * c) ^ ((1 : ℝ) / (m : ℝ))) volume 0 c⁻¹ := by
      refine ContinuousOn.intervalIntegrable ?_
      refine ContinuousOn.mul (continuous_pow (k - 1)).continuousOn ?_
      refine ContinuousOn.rpow_const (continuous_id.mul continuous_const).continuousOn ?_
      intro z _
      exact Or.inr (by positivity)
    have h2 : IntervalIntegrable (fun z : ℝ => z ^ (k - 1)) volume 0 c⁻¹ :=
      (continuous_pow (k - 1)).intervalIntegrable 0 c⁻¹
    have h3 : IntervalIntegrable (fun z : ℝ => z ^ (k - 1) * Real.log z) volume 0 c⁻¹ := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hcinv.le]
      have hlog : IntegrableOn Real.log (Ioc 0 c⁻¹) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hcinv.le).mp intervalIntegral.intervalIntegrable_log'
      refine (hlog.norm.const_mul (c⁻¹ ^ (k - 1))).mono' ?_ ?_
      · exact ((continuous_pow (k - 1)).measurable.mul Real.measurable_log).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hz.1.le _), Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hz.1.le hz.2 _) (abs_nonneg _)
    have h4 : IntervalIntegrable (fun z : ℝ => z ^ (k - 1) * Real.log c) volume 0 c⁻¹ :=
      h2.mul_const (Real.log c)
    have h5 : IntervalIntegrable (fun z : ℝ =>
        z ^ (k - 1) * (z * c) ^ ((1 : ℝ) / (m : ℝ)) - z ^ (k - 1) -
        ((1 : ℝ) / (m : ℝ)) * (z ^ (k - 1) * Real.log z + z ^ (k - 1) * Real.log c)) volume 0 c⁻¹ :=
      (h1.sub h2).sub ((h3.add h4).const_mul _)
    exact h5.congr (fun z _ => by simp only [f]; ring)
  set H : ℝ → ℝ := fun z =>
    c ^ ((1 : ℝ) / (m : ℝ)) * z ^ ((k : ℝ) + (1 : ℝ) / (m : ℝ)) / ((k : ℝ) + (1 : ℝ) / (m : ℝ)) -
    z ^ k / (k : ℝ) -
    z ^ k * (Real.log z + Real.log c) / ((m : ℝ) * (k : ℝ)) +
    z ^ k / ((m : ℝ) * (k : ℝ) ^ 2)
  have hderiv : ∀ z ∈ Ioo (0 : ℝ) c⁻¹, HasDerivAt H (f z) z := by
    intro z hz
    have hz0 : 0 < z := hz.1
    have hmk_pos : (0 : ℝ) < (k : ℝ) + (1 : ℝ) / (m : ℝ) := by positivity
    have hd1 : HasDerivAt (fun x : ℝ => c ^ ((1 : ℝ) / (m : ℝ)) * x ^ ((k : ℝ) + (1 : ℝ) / (m : ℝ)) /
        ((k : ℝ) + (1 : ℝ) / (m : ℝ)))
        (c ^ ((1 : ℝ) / (m : ℝ)) * (((k : ℝ) + (1 : ℝ) / (m : ℝ)) * z ^ ((k : ℝ) + (1 : ℝ) / (m : ℝ) - 1)) /
          ((k : ℝ) + (1 : ℝ) / (m : ℝ))) z :=
      (((Real.hasDerivAt_rpow_const (Or.inl hz0.ne')).const_mul _).div_const _)
    have hd2 : HasDerivAt (fun x : ℝ => x ^ k / (k : ℝ))
        (((k : ℝ) * z ^ (k - 1)) / (k : ℝ)) z :=
      (hasDerivAt_pow k z).div_const _
    have hd3 : HasDerivAt (fun x : ℝ => x ^ k * (Real.log x + Real.log c) / ((m : ℝ) * (k : ℝ)))
        ((((k : ℝ) * z ^ (k - 1)) * (Real.log z + Real.log c) + z ^ k * (z⁻¹ + 0)) / ((m : ℝ) * (k : ℝ))) z :=
      (((hasDerivAt_pow k z).mul ((Real.hasDerivAt_log hz0.ne').add (hasDerivAt_const z (Real.log c)))).div_const _)
    have hd4 : HasDerivAt (fun x : ℝ => x ^ k / ((m : ℝ) * (k : ℝ) ^ 2))
        (((k : ℝ) * z ^ (k - 1)) / ((m : ℝ) * (k : ℝ) ^ 2)) z :=
      (hasDerivAt_pow k z).div_const _
    refine (((hd1.sub hd2).sub hd3).add hd4).congr_deriv ?_
    have hz_pow : z ^ k * z⁻¹ = z ^ (k - 1) := by
      have hk1 : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hk1, pow_succ]
      field_simp [hz0.ne']
    have hrpow : c ^ ((1 : ℝ) / (m : ℝ)) * z ^ ((k : ℝ) + (1 : ℝ) / (m : ℝ) - 1) =
        z ^ (k - 1) * (z * c) ^ ((1 : ℝ) / (m : ℝ)) := by
      rw [Real.mul_rpow hz0.le hc.le]
      have hexp : (k : ℝ) + (1 : ℝ) / (m : ℝ) - 1 = ((k - 1 : ℕ) : ℝ) + (1 : ℝ) / (m : ℝ) := by
        rw [Nat.cast_sub hk, Nat.cast_one]; ring
      rw [hexp, Real.rpow_add hz0, Real.rpow_natCast]
      ring
    have hd1_simp : c ^ ((1 : ℝ) / (m : ℝ)) *
        (((k : ℝ) + (1 : ℝ) / (m : ℝ)) * z ^ ((k : ℝ) + (1 : ℝ) / (m : ℝ) - 1)) /
        ((k : ℝ) + (1 : ℝ) / (m : ℝ)) =
        z ^ (k - 1) * (z * c) ^ ((1 : ℝ) / (m : ℝ)) := by
      rw [← hrpow]
      field_simp [hmk_pos.ne']
    rw [hd1_simp, add_zero, hz_pow]
    simp only [f]
    field_simp [hm0.ne', hk0.ne']
    ring
  have hlim0 : Tendsto H (𝓝[>] 0) (𝓝 0) := by
    have hpow_k : Tendsto (fun z : ℝ => z ^ k) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hc0 : ContinuousAt (fun z : ℝ => z ^ k) (0 : ℝ) := (continuous_pow k).continuousAt
      have ht0 : Tendsto (fun z : ℝ => z ^ k) (𝓝 (0 : ℝ)) (𝓝 ((0 : ℝ) ^ k)) := hc0.tendsto
      rw [zero_pow (by omega : k ≠ 0)] at ht0
      exact ht0.mono_left nhdsWithin_le_nhds
    have h1 : Tendsto (fun z : ℝ => c ^ ((1 : ℝ) / (m : ℝ)) * z ^ ((k : ℝ) + (1 : ℝ) / (m : ℝ)) /
        ((k : ℝ) + (1 : ℝ) / (m : ℝ))) (𝓝[>] 0) (𝓝 0) := by
      have hc0 : ContinuousAt (fun z : ℝ => z ^ ((k : ℝ) + (1 : ℝ) / (m : ℝ))) (0 : ℝ) :=
        (Real.continuous_rpow_const (by positivity : 0 ≤ (k : ℝ) + (1 : ℝ) / (m : ℝ))).continuousAt
      have ht0 : Tendsto (fun z : ℝ => z ^ ((k : ℝ) + (1 : ℝ) / (m : ℝ))) (𝓝 (0 : ℝ))
          (𝓝 ((0 : ℝ) ^ ((k : ℝ) + (1 : ℝ) / (m : ℝ)))) := hc0.tendsto
      rw [Real.zero_rpow (by positivity : (k : ℝ) + (1 : ℝ) / (m : ℝ) ≠ 0)] at ht0
      simpa using ((ht0.mono_left nhdsWithin_le_nhds).const_mul (c ^ ((1 : ℝ) / (m : ℝ)))).div_const
        ((k : ℝ) + (1 : ℝ) / (m : ℝ))
    have h2 : Tendsto (fun z : ℝ => z ^ k / (k : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      simpa using hpow_k.div_const (k : ℝ)
    have h3 : Tendsto (fun z : ℝ => z ^ k * (Real.log z + Real.log c) / ((m : ℝ) * (k : ℝ))) (𝓝[>] 0) (𝓝 0) := by
      have hlog : Tendsto (fun z : ℝ => z ^ k * Real.log z) (𝓝[>] 0) (𝓝 0) := by
        refine (tendsto_log_mul_rpow_nhdsGT_zero hk0).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with z _
        rw [Real.rpow_natCast, mul_comm]
      have hconst : Tendsto (fun z : ℝ => z ^ k * Real.log c) (𝓝[>] 0) (𝓝 0) := by
        simpa using hpow_k.mul_const (Real.log c)
      have hadd := hlog.add hconst
      simp only [add_zero] at hadd
      have heq : (fun z : ℝ => z ^ k * (Real.log z + Real.log c) / ((m : ℝ) * (k : ℝ))) =
          fun z : ℝ => (z ^ k * Real.log z + z ^ k * Real.log c) / ((m : ℝ) * (k : ℝ)) := by
        ext z; ring
      rw [heq]
      simpa using hadd.div_const ((m : ℝ) * (k : ℝ))
    have h4 : Tendsto (fun z : ℝ => z ^ k / ((m : ℝ) * (k : ℝ) ^ 2)) (𝓝[>] 0) (𝓝 0) := by
      simpa using hpow_k.div_const ((m : ℝ) * (k : ℝ) ^ 2)
    simpa [H] using ((h1.sub h2).sub h3).add h4
  have hlim1 : Tendsto H (𝓝[<] c⁻¹) (𝓝 (H c⁻¹)) := by
    have hcont : ContinuousAt H c⁻¹ := by
      unfold H
      refine (((ContinuousAt.div_const (ContinuousAt.mul continuousAt_const
          (Real.continuousAt_rpow_const _ _ (Or.inl hcinv.ne'))) _).sub
        ((continuous_pow k).continuousAt.div_const _)).sub
        ((((continuous_pow k).continuousAt.mul
          ((Real.continuousAt_log hcinv.ne').add continuousAt_const))).div_const _)).add
        ((continuous_pow k).continuousAt.div_const _)
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hcinv hderiv hf_int hlim0 hlim1
  have hHc : H c⁻¹ = c ^ (-(k : ℤ)) / ((m : ℝ) * (k : ℝ) ^ 2 * ((m : ℝ) * (k : ℝ) + 1)) := by
    simp only [H, Real.log_inv, neg_add_cancel, mul_zero, zero_div, sub_zero]
    have hrpow : c ^ ((1 : ℝ) / (m : ℝ)) * (c⁻¹) ^ ((k : ℝ) + (1 : ℝ) / (m : ℝ)) = c ^ (-(k : ℤ)) := by
      rw [Real.rpow_add hcinv, Real.rpow_natCast]
      calc c ^ ((1 : ℝ) / (m : ℝ)) * ((c⁻¹) ^ k * (c⁻¹) ^ ((1 : ℝ) / (m : ℝ)))
          = (c ^ ((1 : ℝ) / (m : ℝ)) * (c⁻¹) ^ ((1 : ℝ) / (m : ℝ))) * (c⁻¹) ^ k := by ring
        _ = (c * c⁻¹) ^ ((1 : ℝ) / (m : ℝ)) * (c⁻¹) ^ k := by rw [Real.mul_rpow hc.le hcinv.le]
        _ = c ^ (-(k : ℤ)) := by
            rw [mul_inv_cancel₀ hc.ne', Real.one_rpow, one_mul, inv_pow, zpow_neg, zpow_natCast]
    have hpow : (c⁻¹) ^ k = c ^ (-(k : ℤ)) := by rw [inv_pow, zpow_neg, zpow_natCast]
    rw [hrpow, hpow]
    have hmk1 : (m : ℝ) * (k : ℝ) + 1 ≠ 0 := by positivity
    have hkm1 : (k : ℝ) + 1 / (m : ℝ) ≠ 0 := by positivity
    field_simp [hm0.ne', hk0.ne', hmk1, hkm1]
    ring
  have hint_Ioc : IntegrableOn (fun z : ℝ => z ^ (k - 1) * psiNeg ((z * c) ^ ((1 : ℝ) / (m : ℝ)))) (Ioc 0 c⁻¹) := by
    have hf_Ioc : IntegrableOn f (Ioc 0 c⁻¹) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hcinv.le).mp hf_int
    refine hf_Ioc.congr_fun_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae (ae_not_mem_of_measure_zero (Real.volume_singleton (a := c⁻¹)))] with z hz hne
    exact (hf_eq z ⟨hz.1, lt_of_le_of_ne hz.2 hne⟩).symm
  have hint_Ioi : IntegrableOn (fun z : ℝ => z ^ (k - 1) * psiNeg ((z * c) ^ ((1 : ℝ) / (m : ℝ)))) (Ioi 0) := by
    have hunion : Ioi (0 : ℝ) = Ioc 0 c⁻¹ ∪ Ioi c⁻¹ := (Set.Ioc_union_Ioi_eq_Ioi hcinv.le).symm
    rw [hunion]
    refine hint_Ioc.union ?_
    have hzero_ae : Set.EqOn (fun z : ℝ => z ^ (k - 1) * psiNeg ((z * c) ^ ((1 : ℝ) / (m : ℝ))))
        (fun _ => 0) (Ioi c⁻¹) := fun z hz => hzero_hi z hz.le
    exact (integrableOn_zero).congr_fun hzero_ae.symm measurableSet_Ioi
  refine ⟨hint_Ioi, ?_⟩
  have hunion : Ioi (0 : ℝ) = Ioc 0 c⁻¹ ∪ Ioi c⁻¹ := (Set.Ioc_union_Ioi_eq_Ioi hcinv.le).symm
  rw [hunion, MeasureTheory.setIntegral_union (Set.Ioc_disjoint_Ioi_same) measurableSet_Ioi hint_Ioc
    ((integrableOn_zero).congr_fun (fun z hz => (hzero_hi z hz.le).symm) measurableSet_Ioi)]
  have htail : ∫ z in Ioi c⁻¹, z ^ (k - 1) * psiNeg ((z * c) ^ ((1 : ℝ) / (m : ℝ))) = 0 := by
    refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun z hz => hzero_hi z hz.le
  rw [htail, add_zero, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hf_eq, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hcinv.le, hftc, sub_zero, hHc]

lemma integral_psiPos_moment {x R : ℝ} (hx : 0 < x) (hxR : x ≤ R) {m : ℕ} (hm : 2 ≤ m) :
    IntegrableOn (fun r : ℝ => r ^ (m - 1) * psiPos (x / r)) (Ioc 0 R) ∧
    ∫ r in Ioc (0 : ℝ) R, r ^ (m - 1) * psiPos (x / r) =
      x ^ m / ((m : ℝ) ^ 2 * ((m : ℝ) - 1)) := by
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hzero_hi : ∀ r : ℝ, x ≤ r → r ^ (m - 1) * psiPos (x / r) = 0 := by
    intro r hr
    have h1 : x / r ≤ 1 := (div_le_one (lt_of_lt_of_le hx hr)).mpr hr
    rw [psiPos_eq_zero_of_le_one h1, mul_zero]
  set f : ℝ → ℝ := fun r => r ^ (m - 1) * (x / r - 1 - (Real.log x - Real.log r))
  have hf_eq : ∀ r ∈ Ioo (0 : ℝ) x, r ^ (m - 1) * psiPos (x / r) = f r := by
    intro r hr
    have h1 : 1 < x / r := (one_lt_div hr.1).mpr hr.2
    simp only [psiPos, h1, ite_true, psi, f, Real.log_div hx.ne' hr.1.ne']
  have hf_int : IntervalIntegrable f volume 0 x := by
    have h1 : IntervalIntegrable (fun r : ℝ => x * r ^ (m - 2)) volume 0 x :=
      (continuous_const.mul (continuous_pow (m - 2))).intervalIntegrable 0 x
    have h2 : IntervalIntegrable (fun r : ℝ => r ^ (m - 1)) volume 0 x :=
      (continuous_pow (m - 1)).intervalIntegrable 0 x
    have h3 : IntervalIntegrable (fun r : ℝ => r ^ (m - 1) * Real.log r) volume 0 x := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le]
      have hlog : IntegrableOn Real.log (Ioc 0 x) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le).mp intervalIntegral.intervalIntegrable_log'
      refine (hlog.norm.const_mul (x ^ (m - 1))).mono' ?_ ?_
      · exact ((continuous_pow (m - 1)).measurable.mul Real.measurable_log).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hr.1.le _), Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.1.le hr.2 _) (abs_nonneg _)
    have h4 : IntervalIntegrable (fun r : ℝ => r ^ (m - 1) * Real.log x) volume 0 x :=
      h2.mul_const (Real.log x)
    have hcomb := ((h1.sub h2).sub h4).add h3
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le] at hcomb ⊢
    refine hcomb.congr_fun (fun r hr => ?_) measurableSet_Ioc
    have hr0 : r ≠ 0 := hr.1.ne'
    have hpow : r ^ (m - 1) * (x / r) = x * r ^ (m - 2) := by
      have hm_eq : m - 1 = (m - 2) + 1 := by omega
      rw [hm_eq, pow_succ]
      field_simp [hr0]
    simp only [f]
    linarith [hpow]
  set J : ℝ → ℝ := fun r =>
    x * r ^ (m - 1) / ((m : ℝ) - 1) - r ^ m / (m : ℝ) -
    r ^ m * (Real.log x - Real.log r) / (m : ℝ) - r ^ m / ((m : ℝ) ^ 2)
  have hderiv : ∀ r ∈ Ioo (0 : ℝ) x, HasDerivAt J (f r) r := by
    intro r hr
    have hr0 : 0 < r := hr.1
    have hd1 : HasDerivAt (fun t : ℝ => x * t ^ (m - 1) / ((m : ℝ) - 1))
        (x * (((m - 1 : ℕ) : ℝ) * r ^ (m - 1 - 1)) / ((m : ℝ) - 1)) r :=
      (((hasDerivAt_pow (m - 1) r).const_mul x).div_const _)
    have hd2 : HasDerivAt (fun t : ℝ => t ^ m / (m : ℝ))
        (((m : ℝ) * r ^ (m - 1)) / (m : ℝ)) r :=
      (hasDerivAt_pow m r).div_const _
    have hd3 : HasDerivAt (fun t : ℝ => t ^ m * (Real.log x - Real.log t) / (m : ℝ))
        ((((m : ℝ) * r ^ (m - 1)) * (Real.log x - Real.log r) + r ^ m * (0 - r⁻¹)) / (m : ℝ)) r :=
      (((hasDerivAt_pow m r).mul ((hasDerivAt_const r (Real.log x)).sub (Real.hasDerivAt_log hr0.ne'))).div_const _)
    have hd4 : HasDerivAt (fun t : ℝ => t ^ m / ((m : ℝ) ^ 2))
        (((m : ℝ) * r ^ (m - 1)) / ((m : ℝ) ^ 2)) r :=
      (hasDerivAt_pow m r).div_const _
    refine (((hd1.sub hd2).sub hd3).sub hd4).congr_deriv ?_
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    have hpow1 : r ^ (m - 1 - 1) = r ^ (m - 1) / r := by
      have hm_eq : m - 1 = (m - 1 - 1) + 1 := by omega
      conv_rhs => rw [hm_eq, pow_succ]
      field_simp [hr0.ne']
    have hpow2 : r ^ m * r⁻¹ = r ^ (m - 1) := by
      have hm_eq : m = (m - 1) + 1 := by omega
      conv_lhs => rw [hm_eq, pow_succ]
      field_simp [hr0.ne']
    rw [hpow1, zero_sub, mul_neg, hpow2]
    simp only [f]
    field_simp [hm0.ne', hm1.ne', hr0.ne']
    ring
  have hlim0 : Tendsto J (𝓝[>] 0) (𝓝 0) := by
    have hp1 : Tendsto (fun r : ℝ => r ^ (m - 1)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hc0 : ContinuousAt (fun r : ℝ => r ^ (m - 1)) (0 : ℝ) := (continuous_pow (m - 1)).continuousAt
      have ht0 : Tendsto (fun r : ℝ => r ^ (m - 1)) (𝓝 (0 : ℝ)) (𝓝 ((0 : ℝ) ^ (m - 1))) := hc0.tendsto
      rw [zero_pow (by omega : m - 1 ≠ 0)] at ht0
      exact ht0.mono_left nhdsWithin_le_nhds
    have hp2 : Tendsto (fun r : ℝ => r ^ m) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hc0 : ContinuousAt (fun r : ℝ => r ^ m) (0 : ℝ) := (continuous_pow m).continuousAt
      have ht0 : Tendsto (fun r : ℝ => r ^ m) (𝓝 (0 : ℝ)) (𝓝 ((0 : ℝ) ^ m)) := hc0.tendsto
      rw [zero_pow (by omega : m ≠ 0)] at ht0
      exact ht0.mono_left nhdsWithin_le_nhds
    have h1 : Tendsto (fun r : ℝ => x * r ^ (m - 1) / ((m : ℝ) - 1)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (hp1.const_mul x).div_const ((m : ℝ) - 1)
    have h2 : Tendsto (fun r : ℝ => r ^ m / (m : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      simpa using hp2.div_const (m : ℝ)
    have h3 : Tendsto (fun r : ℝ => r ^ m * (Real.log x - Real.log r) / (m : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      have hlog : Tendsto (fun r : ℝ => r ^ m * Real.log r) (𝓝[>] 0) (𝓝 0) := by
        refine (tendsto_log_mul_rpow_nhdsGT_zero hm0).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with r _
        rw [Real.rpow_natCast, mul_comm]
      have hconst : Tendsto (fun r : ℝ => r ^ m * Real.log x) (𝓝[>] 0) (𝓝 0) := by
        simpa using hp2.mul_const (Real.log x)
      have hsub := hconst.sub hlog
      simp only [sub_zero] at hsub
      have heq : (fun r : ℝ => r ^ m * (Real.log x - Real.log r) / (m : ℝ)) =
          fun r : ℝ => (r ^ m * Real.log x - r ^ m * Real.log r) / (m : ℝ) := by
        ext r; ring
      rw [heq]
      simpa using hsub.div_const (m : ℝ)
    have h4 : Tendsto (fun r : ℝ => r ^ m / ((m : ℝ) ^ 2)) (𝓝[>] 0) (𝓝 0) := by
      simpa using hp2.div_const ((m : ℝ) ^ 2)
    simpa [J] using (((h1.sub h2).sub h3).sub h4)
  have hlim1 : Tendsto J (𝓝[<] x) (𝓝 (J x)) := by
    have hcont : ContinuousAt J x := by
      unfold J
      refine (((((continuous_pow (m - 1)).continuousAt.const_mul x).div_const _).sub
        ((continuous_pow m).continuousAt.div_const _)).sub
        (((continuous_pow m).continuousAt.mul
          (continuousAt_const.sub (Real.continuousAt_log hx.ne'))).div_const _)).sub
        ((continuous_pow m).continuousAt.div_const _)
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hx hderiv hf_int hlim0 hlim1
  have hJx : J x = x ^ m / ((m : ℝ) ^ 2 * ((m : ℝ) - 1)) := by
    simp only [J, sub_self, mul_zero, zero_div, sub_zero]
    have hpow : x * x ^ (m - 1) = x ^ m := by
      have hm_eq : m = (m - 1) + 1 := by omega
      conv_rhs => rw [hm_eq, pow_succ']
    rw [hpow]
    field_simp [hm0.ne', hm1.ne']
    ring
  have hint_Iocx : IntegrableOn (fun r : ℝ => r ^ (m - 1) * psiPos (x / r)) (Ioc 0 x) := by
    have hf_Ioc : IntegrableOn f (Ioc 0 x) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le).mp hf_int
    refine hf_Ioc.congr_fun_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae (ae_not_mem_of_measure_zero (Real.volume_singleton (a := x)))] with r hr hne
    exact (hf_eq r ⟨hr.1, lt_of_le_of_ne hr.2 hne⟩).symm
  have hunion : Ioc (0 : ℝ) R = Ioc 0 x ∪ Ioc x R := (Set.Ioc_union_Ioc_eq_Ioc hx.le hxR).symm
  have hint_tail : IntegrableOn (fun r : ℝ => r ^ (m - 1) * psiPos (x / r)) (Ioc x R) :=
    (integrableOn_zero).congr_fun (fun r hr => (hzero_hi r hr.1.le).symm) measurableSet_Ioc
  refine ⟨by rw [hunion]; exact hint_Iocx.union hint_tail, ?_⟩
  rw [hunion, MeasureTheory.setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl)
    measurableSet_Ioc hint_Iocx hint_tail]
  have htail : ∫ r in Ioc x R, r ^ (m - 1) * psiPos (x / r) = 0 :=
    MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun r hr => hzero_hi r hr.1.le
  rw [htail, add_zero, MeasureTheory.integral_Ioc_eq_integral_Ioo,
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hf_eq,
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx.le,
    hftc, sub_zero, hJx]

lemma beta_kernel_unit {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    IntegrableOn (fun t : ℝ => t ^ (a - 1) * (t + 1) ^ (-((a + b : ℕ) : ℤ))) (Ioi 0) ∧
    ∫ t in Ioi (0 : ℝ), t ^ (a - 1) * (t + 1) ^ (-((a + b : ℕ) : ℤ)) =
      ((Nat.factorial (a - 1) * Nat.factorial (b - 1) : ℕ) : ℝ) / ((Nat.factorial (a + b - 1) : ℕ) : ℝ) := by
  have hbase_all : ∀ k : ℕ, 1 ≤ k →
      IntegrableOn (fun t : ℝ => (t + 1) ^ (-((1 + k : ℕ) : ℤ))) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), (t + 1) ^ (-((1 + k : ℕ) : ℤ)) = 1 / (k : ℝ) := by
    intro k hk
    have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    set g : ℝ → ℝ := fun t => -((t + 1) ^ (-(k : ℤ))) / (k : ℝ)
    have hderiv : ∀ t ∈ Ici (0 : ℝ),
        HasDerivAt g ((t + 1) ^ (-((1 + k : ℕ) : ℤ))) t := by
      intro t ht
      have ht1 : 0 < t + 1 := by linarith [Set.mem_Ici.mp ht]
      have hz0 := (hasDerivAt_zpow (-(k : ℤ)) (t + 1) (Or.inl ht1.ne')).comp t
        ((hasDerivAt_id t).add_const (1 : ℝ))
      have hz : HasDerivAt (fun x : ℝ => (x + 1) ^ (-(k : ℤ)))
          ((-(k : ℤ) : ℝ) * (t + 1) ^ (-(k : ℤ) - 1) * 1) t := hz0
      have hd := (hz.neg).div_const (k : ℝ)
      refine hd.congr_deriv ?_
      simp only [Int.cast_natCast, mul_one]
      have hexp : -(k : ℤ) - 1 = -((1 + k : ℕ) : ℤ) := by omega
      rw [hexp]
      field_simp [hk0.ne']
    have hnonneg : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ (t + 1) ^ (-((1 + k : ℕ) : ℤ)) := fun t ht =>
      zpow_nonneg (by linarith [Set.mem_Ioi.mp ht]) _
    have hlim : Tendsto g atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => (t + 1) ^ k) atTop atTop :=
        (tendsto_pow_atTop (by omega : k ≠ 0)).comp (tendsto_id.atTop_add tendsto_const_nhds)
      have h2 : Tendsto (fun t : ℝ => ((t + 1) ^ k)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp h1
      have heq : g = fun t : ℝ => -(((t + 1) ^ k)⁻¹) / (k : ℝ) := by
        ext t; simp [g, zpow_neg]
      rw [heq]
      simpa using h2.neg.div_const (k : ℝ)
    have hint := MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' hderiv hnonneg hlim
    have hval := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg hlim
    refine ⟨hint, ?_⟩
    rw [hval]
    simp [g, neg_div]
  have hint_gen : ∀ a' : ℕ, 1 ≤ a' →
      IntegrableOn (fun t : ℝ => t ^ (a' - 1) * (t + 1) ^ (-((a' + b : ℕ) : ℤ))) (Ioi 0) := by
    intro a' ha'
    refine (hbase_all b hb).1.mono' ?_ ?_
    · have hEq : (fun t : ℝ => t ^ (a' - 1) * (t + 1) ^ (-((a' + b : ℕ) : ℤ))) =
          fun t : ℝ => t ^ (a' - 1) * ((t + 1) ^ (a' + b))⁻¹ := by
        ext t; rw [zpow_neg, zpow_natCast]
      rw [hEq]
      exact ((continuous_pow (a' - 1)).measurable.mul
        (((continuous_id.add continuous_const).pow (a' + b)).measurable.inv)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := ht
      have ht1 : 0 < t + 1 := by linarith
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg ht0.le _) (zpow_nonneg ht1.le _))]
      have hratio : t ^ (a' - 1) ≤ (t + 1) ^ (a' - 1) :=
        pow_le_pow_left₀ ht0.le (by linarith) (a' - 1)
      calc t ^ (a' - 1) * (t + 1) ^ (-((a' + b : ℕ) : ℤ))
          ≤ (t + 1) ^ (a' - 1) * (t + 1) ^ (-((a' + b : ℕ) : ℤ)) :=
            mul_le_mul_of_nonneg_right hratio (zpow_nonneg ht1.le _)
        _ = (t + 1) ^ (-((1 + b : ℕ) : ℤ)) := by
            rw [← zpow_natCast, ← zpow_add₀ ht1.ne']
            congr 1
            omega
  refine ⟨hint_gen a ha, ?_⟩
  induction a with
  | zero => omega
  | succ a' ih =>
    cases a' with
    | zero =>
      have h1 := (hbase_all b hb).2
      have hfact : ((Nat.factorial (1 - 1) * Nat.factorial (b - 1) : ℕ) : ℝ) /
          ((Nat.factorial (1 + b - 1) : ℕ) : ℝ) = 1 / (b : ℝ) := by
        have hb1 : b = (b - 1) + 1 := by omega
        have hsub : 1 + b - 1 = (b - 1) + 1 := by omega
        rw [Nat.sub_self, Nat.factorial_zero, one_mul, hsub, Nat.factorial_succ]
        have hfne : ((Nat.factorial (b - 1) : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
        have hb_cast : ((b - 1 : ℕ) : ℝ) + 1 = (b : ℝ) := by
          rw [Nat.cast_sub hb, Nat.cast_one]; ring
        push_cast
        rw [hb_cast]
        field_simp [hfne]
      have hgoal : ∫ t in Ioi (0 : ℝ), t ^ (0 + 1 - 1) * (t + 1) ^ (-((0 + 1 + b : ℕ) : ℤ)) =
          ∫ t in Ioi (0 : ℝ), (t + 1) ^ (-((1 + b : ℕ) : ℤ)) := by
        simp
      rw [hgoal, h1]
      exact hfact.symm
    | succ a'' =>
      set m0 : ℕ := a'' + 1
      have hm0 : 1 ≤ m0 := by omega
      have hih := ih hm0
      set g : ℝ → ℝ := fun t => t ^ m0 * (t + 1) ^ (-((m0 + b : ℕ) : ℤ))
      have hderiv : ∀ t ∈ Ici (0 : ℝ),
          HasDerivAt g
            ((m0 : ℝ) * (t ^ (m0 - 1) * (t + 1) ^ (-((m0 + b : ℕ) : ℤ))) -
             ((m0 + b : ℕ) : ℝ) * (t ^ m0 * (t + 1) ^ (-((m0 + 1 + b : ℕ) : ℤ)))) t := by
        intro t ht
        have ht1 : 0 < t + 1 := by linarith [Set.mem_Ici.mp ht]
        have hz0 := (hasDerivAt_zpow (-((m0 + b : ℕ) : ℤ)) (t + 1) (Or.inl ht1.ne')).comp t
          ((hasDerivAt_id t).add_const (1 : ℝ))
        have hz : HasDerivAt (fun x : ℝ => (x + 1) ^ (-((m0 + b : ℕ) : ℤ)))
            ((-((m0 + b : ℕ) : ℤ) : ℝ) * (t + 1) ^ (-((m0 + b : ℕ) : ℤ) - 1) * 1) t := hz0
        have hd := (hasDerivAt_pow m0 t).mul hz
        refine hd.congr_deriv ?_
        have hexp : -((m0 + b : ℕ) : ℤ) - 1 = -((m0 + 1 + b : ℕ) : ℤ) := by omega
        rw [hexp]
        simp only [Int.cast_natCast, mul_one]
        ring
      have hint1 : IntegrableOn (fun t : ℝ => (m0 : ℝ) * (t ^ (m0 - 1) * (t + 1) ^ (-((m0 + b : ℕ) : ℤ)))) (Ioi 0) :=
        (hint_gen m0 hm0).const_mul (m0 : ℝ)
      have hint2 : IntegrableOn (fun t : ℝ => ((m0 + b : ℕ) : ℝ) * (t ^ m0 * (t + 1) ^ (-((m0 + 1 + b : ℕ) : ℤ)))) (Ioi 0) := by
        have h := (hint_gen (m0 + 1) (by omega)).const_mul ((m0 + b : ℕ) : ℝ)
        refine h.congr (Filter.Eventually.of_forall fun t => ?_)
        rw [Nat.add_sub_cancel]
      have hint_d := hint1.sub hint2
      have hlim : Tendsto g atTop (𝓝 0) := by
        have hdom : Tendsto (fun t : ℝ => ((t + 1) ^ b)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by omega : b ≠ 0)).comp
            (tendsto_id.atTop_add tendsto_const_nhds))
        refine squeeze_zero' ?_ ?_ hdom
        · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
          exact mul_nonneg (pow_nonneg ht.le _) (zpow_nonneg (by linarith) _)
        · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
          have ht1 : 0 < t + 1 := by linarith
          calc t ^ m0 * (t + 1) ^ (-((m0 + b : ℕ) : ℤ))
              ≤ (t + 1) ^ m0 * (t + 1) ^ (-((m0 + b : ℕ) : ℤ)) :=
                mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.le (by linarith) m0) (zpow_nonneg ht1.le _)
            _ = (t + 1) ^ (-(b : ℤ)) := by
                rw [← zpow_natCast, ← zpow_add₀ ht1.ne']; congr 1; omega
            _ = ((t + 1) ^ b)⁻¹ := by rw [zpow_neg, zpow_natCast]
      have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_d hlim
      have hg0 : g 0 = 0 := by simp [g, zero_pow (by omega : m0 ≠ 0)]
      rw [hg0, sub_zero, MeasureTheory.integral_sub hint1 hint2,
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hftc
      have hrel : ((m0 + b : ℕ) : ℝ) *
          ∫ t in Ioi (0 : ℝ), t ^ m0 * (t + 1) ^ (-((m0 + 1 + b : ℕ) : ℤ)) =
          (m0 : ℝ) * ∫ t in Ioi (0 : ℝ), t ^ (m0 - 1) * (t + 1) ^ (-((m0 + b : ℕ) : ℤ)) := by
        linarith
      have hmb_ne : ((m0 + b : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : m0 + b ≠ 0)
      have hval : ∫ t in Ioi (0 : ℝ), t ^ m0 * (t + 1) ^ (-((m0 + 1 + b : ℕ) : ℤ)) =
          (m0 : ℝ) / ((m0 + b : ℕ) : ℝ) *
            (((Nat.factorial (m0 - 1) * Nat.factorial (b - 1) : ℕ) : ℝ) /
             ((Nat.factorial (m0 + b - 1) : ℕ) : ℝ)) := by
        rw [← hih]
        field_simp [hmb_ne]
        linarith
      change ∫ t in Ioi (0 : ℝ), t ^ (m0 + 1 - 1) * (t + 1) ^ (-((m0 + 1 + b : ℕ) : ℤ)) =
        ((Nat.factorial (m0 + 1 - 1) * Nat.factorial (b - 1) : ℕ) : ℝ) /
        ((Nat.factorial (m0 + 1 + b - 1) : ℕ) : ℝ)
      rw [Nat.add_sub_cancel, hval]
      have hm_fact : Nat.factorial m0 = m0 * Nat.factorial (m0 - 1) := by
        have hm_eq : m0 = (m0 - 1) + 1 := by omega
        conv_lhs => rw [hm_eq, Nat.factorial_succ]
        rw [← hm_eq]
      have hmb_fact : Nat.factorial (m0 + 1 + b - 1) = (m0 + b) * Nat.factorial (m0 + b - 1) := by
        have h1 : m0 + 1 + b - 1 = (m0 + b - 1) + 1 := by omega
        have h2 : m0 + b - 1 + 1 = m0 + b := by omega
        rw [h1, Nat.factorial_succ, h2]
      rw [hm_fact, hmb_fact]
      have hne1 : ((Nat.factorial (m0 + b - 1) : ℕ) : ℝ) ≠ 0 := by
        exact_mod_cast Nat.factorial_ne_zero _
      push_cast
      field_simp [hmb_ne, hne1]

lemma beta_kernel_general {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    IntegrableOn (fun t : ℝ => t ^ (a - 1) * (t * u + v) ^ (-((a + b : ℕ) : ℤ))) (Ioi 0) ∧
    ∫ t in Ioi (0 : ℝ), t ^ (a - 1) * (t * u + v) ^ (-((a + b : ℕ) : ℤ)) =
      ((Nat.factorial (a - 1) * Nat.factorial (b - 1) : ℕ) : ℝ) / ((Nat.factorial (a + b - 1) : ℕ) : ℝ) *
      u ^ (-(a : ℤ)) * v ^ (-(b : ℤ)) := by
  set c : ℝ := u / v
  have hc : 0 < c := div_pos hu hv
  have hrew : ∀ t : ℝ, t ^ (a - 1) * (t * u + v) ^ (-((a + b : ℕ) : ℤ)) =
      c * (u ^ (-(a : ℤ)) * v ^ (-(b : ℤ))) *
      ((c * t) ^ (a - 1) * (c * t + 1) ^ (-((a + b : ℕ) : ℤ))) := by
    intro t
    have htu : t * u + v = v * (c * t + 1) := by
      simp only [c]; field_simp [hv.ne']
    rw [htu, mul_zpow, mul_pow]
    have hc_pow : c * (u ^ (-(a : ℤ)) * v ^ (-(b : ℤ))) * c ^ (a - 1) = v ^ (-((a + b : ℕ) : ℤ)) := by
      have ha_eq : c * c ^ (a - 1) = c ^ a := by
        have ha1 : a = (a - 1) + 1 := by omega
        conv_rhs => rw [ha1, pow_succ']
      calc c * (u ^ (-(a : ℤ)) * v ^ (-(b : ℤ))) * c ^ (a - 1)
          = (c * c ^ (a - 1)) * u ^ (-(a : ℤ)) * v ^ (-(b : ℤ)) := by ring
        _ = (u / v) ^ a * u ^ (-(a : ℤ)) * v ^ (-(b : ℤ)) := by rw [ha_eq]
        _ = (u ^ a / v ^ a) * u ^ (-(a : ℤ)) * v ^ (-(b : ℤ)) := by rw [div_pow]
        _ = (u ^ (a : ℤ) * u ^ (-(a : ℤ))) * (v ^ (-(a : ℤ)) * v ^ (-(b : ℤ))) := by
              rw [div_eq_mul_inv, zpow_natCast, zpow_neg v a, zpow_natCast]; ring
        _ = v ^ (-((a + b : ℕ) : ℤ)) := by
              rw [← zpow_add₀ hu.ne', add_neg_cancel, zpow_zero, one_mul, ← zpow_add₀ hv.ne']
              congr 1; omega
    calc t ^ (a - 1) * (v ^ (-((a + b : ℕ) : ℤ)) * (c * t + 1) ^ (-((a + b : ℕ) : ℤ)))
        = v ^ (-((a + b : ℕ) : ℤ)) * (t ^ (a - 1) * (c * t + 1) ^ (-((a + b : ℕ) : ℤ))) := by ring
      _ = c * (u ^ (-(a : ℤ)) * v ^ (-(b : ℤ))) * c ^ (a - 1) *
          (t ^ (a - 1) * (c * t + 1) ^ (-((a + b : ℕ) : ℤ))) := by rw [hc_pow]
      _ = _ := by ring
  set g : ℝ → ℝ := fun x => x ^ (a - 1) * (x + 1) ^ (-((a + b : ℕ) : ℤ))
  have hunit := beta_kernel_unit ha hb
  have hcomp_int : IntegrableOn (fun t : ℝ => g (c * t)) (Ioi 0) := by
    have h1 : IntegrableOn g (Ioi (c * 0)) := by rw [mul_zero]; exact hunit.1
    exact (MeasureTheory.integrableOn_Ioi_comp_mul_left_iff g (0 : ℝ) hc).mpr h1
  have hcomp_val : ∫ t in Ioi (0 : ℝ), g (c * t) = c⁻¹ * ∫ x in Ioi (0 : ℝ), g x := by
    simpa [mul_zero, smul_eq_mul] using MeasureTheory.integral_comp_mul_left_Ioi g (0 : ℝ) hc
  refine ⟨?_, ?_⟩
  · simp_rw [hrew]
    exact hcomp_int.const_mul _
  · simp_rw [hrew]
    rw [MeasureTheory.integral_const_mul, hcomp_val, hunit.2]
    field_simp [hc.ne']

end Conjectures.QuantumProblems.BmvWordLower.ThresholdInternal
end
