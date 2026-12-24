import Mathlib
import Conjectures.QuantumProblems.BmvWordLower.Defs

/-!
Golden-Thompson doubling inequality, Lie-Trotter product formula, Schur triangularization,
and edge cases (`d = 0`, `n = 0`, `m = 0`, `m = 1`) for `Conjectures.QuantumProblems.BmvWordLower`.

Proof follows Saturnboots (2026), Section 5 (Corollary), using unitary Schur triangularization,
diagonal Jensen on positive semidefinite matrices, and the Lie-Trotter product formula.
-/

open scoped ComplexOrder

noncomputable section
namespace Conjectures.QuantumProblems.BmvWordLower

/-! ### Section 1: Continuous functional calculus and matrix powers -/

private lemma unitary_mul_star {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ) :
    U.val * star U.val = 1 :=
  Unitary.mul_star_self_of_mem U.2

private lemma unitary_star_mul {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ) :
    star U.val * U.val = 1 :=
  Unitary.star_mul_self_of_mem U.2

private lemma isHermitian_smul_real {d : ℕ} {M : Mat d} (hM : M.IsHermitian) (r : ℝ) :
    (r • M).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hM.eq]

lemma cfc_hermitian_eq {d : ℕ} {M : Mat d} (hM : M.IsHermitian) (f : ℝ → ℝ) :
    cfc f M = (hM.eigenvectorUnitary : Mat d) *
      Matrix.diagonal (fun i : Fin d => (f (hM.eigenvalues i) : ℂ)) *
      star (hM.eigenvectorUnitary : Mat d) := by
  rw [hM.cfc_eq f, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  rfl

lemma cfc_isHermitian {d : ℕ} {M : Mat d} (hM : M.IsHermitian) (f : ℝ → ℝ) :
    (cfc f M).IsHermitian := by
  rw [cfc_hermitian_eq hM f]
  have hd : Matrix.conjTranspose (Matrix.diagonal (fun i : Fin d => (f (hM.eigenvalues i) : ℂ))) =
      Matrix.diagonal (fun i : Fin d => (f (hM.eigenvalues i) : ℂ)) := by
    ext i j
    by_cases h : i = j
    · subst h; simp [Matrix.diagonal]
    · simp [Matrix.diagonal, h, Ne.symm h]
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hd,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose, ← Matrix.mul_assoc]

lemma cfc_posDef {d : ℕ} {M : Mat d} (hM : M.IsHermitian) {f : ℝ → ℝ}
    (hf : ∀ i : Fin d, 0 < f (hM.eigenvalues i)) :
    (cfc f M).PosDef := by
  rw [cfc_hermitian_eq hM f]
  have hdiag : (Matrix.diagonal (fun i : Fin d => (f (hM.eigenvalues i) : ℂ))).PosDef := by
    rw [Matrix.posDef_diagonal_iff]
    intro i
    exact_mod_cast hf i
  have hU : IsUnit (hM.eigenvectorUnitary : Mat d) := Unitary.isUnit_coe
  exact (Matrix.IsUnit.posDef_star_right_conjugate_iff hU).mpr hdiag

lemma matPow_isHermitian {d : ℕ} {A : Mat d} (hA : A.PosDef) (r : ℝ) :
    (matPow A r).IsHermitian :=
  cfc_isHermitian hA.isHermitian _

lemma matPow_posDef {d : ℕ} {A : Mat d} (hA : A.PosDef) (r : ℝ) :
    (matPow A r).PosDef :=
  cfc_posDef hA.isHermitian (fun i => Real.rpow_pos_of_pos (hA.eigenvalues_pos i) r)

lemma matPow_add {d : ℕ} {A : Mat d} (hA : A.PosDef) (r s : ℝ) :
    matPow A (r + s) = matPow A r * matPow A s := by
  let U := hA.isHermitian.eigenvectorUnitary
  let lam := hA.isHermitian.eigenvalues
  simp only [matPow, cfc_hermitian_eq hA.isHermitian]
  calc U.val * Matrix.diagonal (fun i => ((lam i ^ (r + s) : ℝ) : ℂ)) * star U.val
      = U.val * (Matrix.diagonal (fun i => ((lam i ^ r : ℝ) : ℂ)) *
          Matrix.diagonal (fun i => ((lam i ^ s : ℝ) : ℂ))) * star U.val := by
        congr 2
        rw [Matrix.diagonal_mul_diagonal]
        ext i j
        by_cases h : i = j
        · subst h
          simp only [Matrix.diagonal_apply_eq]
          rw [← Complex.ofReal_mul, Real.rpow_add (hA.eigenvalues_pos i)]
        · simp [Matrix.diagonal, h, Ne.symm h]
    _ = U.val * Matrix.diagonal (fun i => ((lam i ^ r : ℝ) : ℂ)) * (star U.val * U.val) *
          Matrix.diagonal (fun i => ((lam i ^ s : ℝ) : ℂ)) * star U.val := by
        rw [unitary_star_mul U]
        simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = (U.val * Matrix.diagonal (fun i => ((lam i ^ r : ℝ) : ℂ)) * star U.val) *
          (U.val * Matrix.diagonal (fun i => ((lam i ^ s : ℝ) : ℂ)) * star U.val) := by
        simp only [Matrix.mul_assoc]

lemma matPow_zero {d : ℕ} {A : Mat d} (hA : A.PosDef) :
    matPow A 0 = 1 := by
  simp only [matPow, cfc_hermitian_eq hA.isHermitian, Real.rpow_zero, Complex.ofReal_one]
  rw [Matrix.diagonal_one, Matrix.mul_one, unitary_mul_star hA.isHermitian.eigenvectorUnitary]

lemma matPow_one {d : ℕ} {A : Mat d} (hA : A.PosDef) :
    matPow A 1 = A := by
  simp only [matPow, cfc_hermitian_eq hA.isHermitian, Real.rpow_one]
  conv_rhs => rw [hA.isHermitian.spectral_theorem]
  rfl

lemma matPow_natCast {d : ℕ} {A : Mat d} (hA : A.PosDef) (n : ℕ) :
    matPow A (n : ℝ) = A ^ n := by
  induction n with
  | zero => simp [matPow_zero hA]
  | succ n ih =>
    rw [Nat.cast_succ, matPow_add hA (n : ℝ) 1, ih, matPow_one hA, pow_succ]

lemma matPow_neg_mul {d : ℕ} {A : Mat d} (hA : A.PosDef) (r : ℝ) :
    matPow A (-r) * matPow A r = 1 := by
  rw [← matPow_add hA (-r) r, neg_add_cancel, matPow_zero hA]

lemma matPow_mul_neg {d : ℕ} {A : Mat d} (hA : A.PosDef) (r : ℝ) :
    matPow A r * matPow A (-r) = 1 := by
  rw [← matPow_add hA r (-r), add_neg_cancel, matPow_zero hA]

lemma conj_pow_eq {d : ℕ} (X Y Z : Mat d) (hXY : X * Y = 1) (hYX : Y * X = 1) (m : ℕ) :
    (X * Z * Y) ^ m = X * Z ^ m * Y := by
  induction m with
  | zero => simp [hXY]
  | succ m ih =>
    rw [pow_succ, ih, pow_succ]
    calc X * Z ^ m * Y * (X * Z * Y)
        = X * Z ^ m * (Y * X) * Z * Y := by simp only [Matrix.mul_assoc]
      _ = X * (Z ^ m * Z) * Y := by rw [hYX]; simp only [Matrix.mul_one, Matrix.mul_assoc]

lemma mul_pow_comm_aux {d : ℕ} (X Y : Mat d) (m : ℕ) :
    X * (Y * X) ^ m = (X * Y) ^ m * X := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_succ, ← Matrix.mul_assoc, ih]
    simp only [Matrix.mul_assoc]

lemma trace_matPow_symm_eq {d : ℕ} {A : Mat d} (hA : A.PosDef) (B : Mat d) (p : ℝ) (m : ℕ) :
    ((matPow A p * B) ^ m).trace = ((matPow A (p / 2) * B * matPow A (p / 2)) ^ m).trace := by
  have hp : matPow A p = matPow A (p / 2) * matPow A (p / 2) := by
    rw [← matPow_add hA (p / 2) (p / 2), add_halves]
  rw [hp]
  have hcomm : matPow A (p / 2) * (matPow A (p / 2) * B * matPow A (p / 2)) ^ m =
      (matPow A (p / 2) * matPow A (p / 2) * B) ^ m * matPow A (p / 2) := by
    have h1 := mul_pow_comm_aux (matPow A (p / 2)) (matPow A (p / 2) * B) m
    simpa only [Matrix.mul_assoc] using h1
  have hinv := matPow_mul_neg hA (p / 2)
  have hconj : (matPow A (p / 2) * matPow A (p / 2) * B) ^ m =
      matPow A (p / 2) * (matPow A (p / 2) * B * matPow A (p / 2)) ^ m * matPow A (-(p / 2)) := by
    rw [hcomm]
    calc (matPow A (p / 2) * matPow A (p / 2) * B) ^ m
        = (matPow A (p / 2) * matPow A (p / 2) * B) ^ m *
            (matPow A (p / 2) * matPow A (-(p / 2))) := by rw [hinv, Matrix.mul_one]
      _ = (matPow A (p / 2) * matPow A (p / 2) * B) ^ m * matPow A (p / 2) *
            matPow A (-(p / 2)) := by simp only [Matrix.mul_assoc]
  rw [hconj, Matrix.trace_mul_cycle, matPow_neg_mul hA (p / 2), Matrix.one_mul]

/-! ### Section 2: Schur upper-triangularization over the complex numbers -/

private lemma upperTriangular_pow {d : ℕ} {U : Mat d}
    (hU : ∀ i j : Fin d, j < i → U i j = 0) (k : ℕ) :
    (∀ i j : Fin d, j < i → (U ^ k) i j = 0) ∧ ∀ i : Fin d, (U ^ k) i i = (U i i) ^ k := by
  induction k with
  | zero =>
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · simp [ne_of_gt hij]
    · simp
  | succ k ih =>
    rcases ih with ⟨ih_low, ih_diag⟩
    rw [pow_succ]
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · rw [Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro l _
      by_cases hli : l < i
      · rw [ih_low i l hli, zero_mul]
      · have hjl : j < l := lt_of_lt_of_le hij (not_lt.mp hli)
        rw [hU l j hjl, mul_zero]
    · rw [Matrix.mul_apply, Finset.sum_eq_single i]
      · rw [ih_diag i, pow_succ]
      · intro l _ hli
        rcases lt_or_gt_of_ne hli with hlt | hgt
        · rw [ih_low i l hlt, zero_mul]
        · rw [hU l i hgt, mul_zero]
      · intro hni; exact (hni (Finset.mem_univ i)).elim

lemma exists_unitary_upperTriangular :
    ∀ {d : ℕ} (M : Mat d),
      ∃ (Q : Matrix.unitaryGroup (Fin d) ℂ) (U : Mat d),
        U = star Q.val * M * Q.val ∧ ∀ i j : Fin d, j < i → U i j = 0 := by
  intro d
  induction d with
  | zero =>
    intro M
    refine ⟨1, 0, ?_, fun i => Fin.elim0 i⟩
    ext i; exact Fin.elim0 i
  | succ d ih =>
    intro M
    let V := EuclideanSpace ℂ (Fin (d + 1))
    let T : Module.End ℂ V := (Matrix.toEuclideanCLM (n := Fin (d + 1)) (𝕜 := ℂ) M).toLinearMap
    have hnt : Nontrivial V := by
      refine ⟨⟨WithLp.toLp 2 (Pi.single 0 (1 : ℂ)), 0, fun h => ?_⟩⟩
      have h0 := congrArg (fun x : V => x.ofLp 0) h
      simp at h0
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue T
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    have hv_ne : v ≠ 0 := hv.2
    have hv_norm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    let v₀ : V := ((‖v‖ : ℂ)⁻¹) • v
    have hv₀_norm : ‖v₀‖ = 1 := by
      dsimp only [v₀]
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hv_norm_pos.le,
        inv_mul_cancel₀ hv_norm_pos.ne']
    have hv₀_ne : v₀ ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hv₀_norm
      norm_num at hv₀_norm
    have hv₀_eig : T v₀ = μ • v₀ := by
      dsimp only [v₀]
      rw [map_smul, hv.apply_eq_smul, smul_comm]
    let W : Submodule ℂ V := (ℂ ∙ v₀)ᗮ
    have hfinW : Module.finrank ℂ W = d := by
      have hsum : Module.finrank ℂ (ℂ ∙ v₀) + Module.finrank ℂ W = Module.finrank ℂ V :=
        Submodule.finrank_add_finrank_orthogonal (ℂ ∙ v₀)
      have h1 : Module.finrank ℂ (ℂ ∙ v₀) = 1 := finrank_span_singleton hv₀_ne
      have hV : Module.finrank ℂ V = d + 1 := by
        dsimp only [V]
        exact finrank_euclideanSpace_fin
      omega
    let bW : OrthonormalBasis (Fin d) ℂ W :=
      (stdOrthonormalBasis ℂ W).reindex (finCongr hfinW)
    let e : Fin (d + 1) → V := Fin.cons v₀ (fun j => (bW j : V))
    have he_ortho : Orthonormal ℂ e := by
      rw [orthonormal_iff_ite]
      intro i j
      refine Fin.cases ?_ (fun i' => ?_) i
      · refine Fin.cases ?_ (fun j' => ?_) j
        · simp [e, inner_self_eq_norm_sq_to_K, hv₀_norm]
        · simp only [e, Fin.cons_zero, Fin.cons_succ, (Fin.succ_ne_zero j').symm, ↓reduceIte]
          exact Submodule.inner_right_of_mem_orthogonal (Submodule.mem_span_singleton_self v₀)
            (bW j').2
      · refine Fin.cases ?_ (fun j' => ?_) j
        · simp only [e, Fin.cons_zero, Fin.cons_succ, Fin.succ_ne_zero i', ↓reduceIte]
          exact Submodule.inner_left_of_mem_orthogonal (Submodule.mem_span_singleton_self v₀)
            (bW i').2
        · simp only [e, Fin.cons_succ, Fin.succ_inj]
          exact orthonormal_iff_ite.mp bW.orthonormal i' j'
    let Q₁ : Mat (d + 1) := fun i j => (e j).ofLp i
    have hQ₁_star_mul : star Q₁ * Q₁ = 1 := by
      ext i j
      rw [Matrix.mul_apply, Matrix.one_apply]
      have hinner : inner ℂ (e i) (e j) = ∑ k : Fin (d + 1), star ((e i).ofLp k) * (e j).ofLp k := by
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp [RCLike.inner_apply, mul_comm]
      calc ∑ k : Fin (d + 1), (star Q₁) i k * Q₁ k j
          = ∑ k : Fin (d + 1), star ((e i).ofLp k) * (e j).ofLp k := rfl
        _ = inner ℂ (e i) (e j) := hinner.symm
        _ = if i = j then 1 else 0 := orthonormal_iff_ite.mp he_ortho i j
    have hQ₁_mem : Q₁ ∈ Matrix.unitaryGroup (Fin (d + 1)) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff']
      exact hQ₁_star_mul
    let Q₁u : Matrix.unitaryGroup (Fin (d + 1)) ℂ := ⟨Q₁, hQ₁_mem⟩
    let M₁ : Mat (d + 1) := star Q₁ * M * Q₁
    have hM₁_col0 : ∀ i : Fin d, M₁ i.succ 0 = 0 := by
      intro i
      have hMQ : ∀ k : Fin (d + 1), (M * Q₁) k 0 = μ * (e 0).ofLp k := by
        intro k
        have h1 : ((Matrix.toEuclideanCLM (n := Fin (d + 1)) (𝕜 := ℂ) M) v₀).ofLp k =
            (μ • v₀).ofLp k := congrArg (fun x : V => x.ofLp k) hv₀_eig
        rw [Matrix.ofLp_toEuclideanCLM] at h1
        have h2 : (μ • v₀).ofLp k = μ * v₀.ofLp k := rfl
        rw [h2] at h1
        exact h1
      have hinner : inner ℂ (e i.succ) (e 0) =
          ∑ k : Fin (d + 1), star ((e i.succ).ofLp k) * (e 0).ofLp k := by
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp [RCLike.inner_apply, mul_comm]
      calc M₁ i.succ 0
          = (star Q₁ * (M * Q₁)) i.succ 0 := by dsimp only [M₁]; rw [Matrix.mul_assoc]
        _ = ∑ k : Fin (d + 1), star ((e i.succ).ofLp k) * (μ * (e 0).ofLp k) := by
              rw [Matrix.mul_apply]
              refine Finset.sum_congr rfl fun k _ => by rw [hMQ k]; rfl
        _ = μ * ∑ k : Fin (d + 1), star ((e i.succ).ofLp k) * (e 0).ofLp k := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => by ring
        _ = μ * inner ℂ (e i.succ) (e 0) := by rw [hinner]
        _ = 0 := by
              rw [orthonormal_iff_ite.mp he_ortho i.succ 0]
              simp
    let M' : Mat d := fun i j => M₁ i.succ j.succ
    obtain ⟨Q₂, U', hU'_eq, hU'_tri⟩ := ih M'
    let Q₂hat : Mat (d + 1) := fun i j =>
      Fin.cases
        (Fin.cases (1 : ℂ) (fun _ => 0) j)
        (fun i' => Fin.cases (0 : ℂ) (fun j' => Q₂.val i' j') j)
        i
    have hQ₂hat_00 : Q₂hat 0 0 = 1 := rfl
    have hQ₂hat_0s : ∀ j' : Fin d, Q₂hat 0 j'.succ = 0 := fun _ => rfl
    have hQ₂hat_s0 : ∀ i' : Fin d, Q₂hat i'.succ 0 = 0 := fun _ => rfl
    have hQ₂hat_ss : ∀ i' j' : Fin d, Q₂hat i'.succ j'.succ = Q₂.val i' j' := fun _ _ => rfl
    have hQ₂hat_mem : Q₂hat ∈ Matrix.unitaryGroup (Fin (d + 1)) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff']
      ext i j
      rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ]
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero =>
          simp [Matrix.star_apply, hQ₂hat_00, hQ₂hat_s0]
        | succ j' =>
          simp [Matrix.star_apply, hQ₂hat_00, hQ₂hat_0s, hQ₂hat_s0, (Fin.succ_ne_zero j').symm]
      | succ i' =>
        induction j using Fin.cases with
        | zero =>
          simp [Matrix.star_apply, hQ₂hat_0s, hQ₂hat_s0, Fin.succ_ne_zero i']
        | succ j' =>
          simp only [Matrix.star_apply, hQ₂hat_0s, hQ₂hat_ss, star_zero, zero_mul, zero_add,
            Fin.succ_inj]
          have h2 := congrFun (congrFun (unitary_star_mul Q₂) i') j'
          simpa only [Matrix.mul_apply, Matrix.one_apply, Matrix.star_apply] using h2
    let Q₂u : Matrix.unitaryGroup (Fin (d + 1)) ℂ := ⟨Q₂hat, hQ₂hat_mem⟩
    let Q : Matrix.unitaryGroup (Fin (d + 1)) ℂ := Q₁u * Q₂u
    let U : Mat (d + 1) := star Q.val * M * Q.val
    refine ⟨Q, U, rfl, ?_⟩
    have hU_M1 : U = star Q₂hat * M₁ * Q₂hat := by
      dsimp only [U, Q, Q₁u, Q₂u, M₁]
      simp only [Submonoid.coe_mul, star_mul, Matrix.mul_assoc]
    intro i j hij
    rw [hU_M1]
    induction i using Fin.cases with
    | zero => exact absurd hij (Fin.not_lt_zero j)
    | succ i' =>
      induction j using Fin.cases with
      | zero =>
        rw [Matrix.mul_assoc, Matrix.mul_apply, Fin.sum_univ_succ]
        have hcol : ∀ k : Fin (d + 1), (M₁ * Q₂hat) k 0 = M₁ k 0 := by
          intro k
          rw [Matrix.mul_apply, Fin.sum_univ_succ]
          simp [hQ₂hat_00, hQ₂hat_s0]
        simp only [hcol, Matrix.star_apply, hQ₂hat_0s, hQ₂hat_ss, star_zero, zero_mul, zero_add]
        apply Finset.sum_eq_zero
        intro k _
        rw [hM₁_col0 k, mul_zero]
      | succ j' =>
        have hij' : j' < i' := Fin.succ_lt_succ_iff.mp hij
        have hcalc : (star Q₂hat * M₁ * Q₂hat) i'.succ j'.succ =
            (star Q₂.val * M' * Q₂.val) i' j' := by
          rw [Matrix.mul_apply, Fin.sum_univ_succ]
          simp only [hQ₂hat_0s, hQ₂hat_ss, mul_zero, zero_add]
          rw [Matrix.mul_apply]
          refine Finset.sum_congr rfl fun l _ => ?_
          congr 1
          rw [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.mul_apply]
          simp only [Matrix.star_apply, hQ₂hat_0s, hQ₂hat_ss, star_zero, zero_mul, zero_add]
          rfl
        rw [hcalc, ← hU'_eq]
        exact hU'_tri i' j' hij'

/-! ### Section 3: Diagonal Jensen inequality for positive semidefinite matrices -/

lemma sum_diag_pow_le_trace_pow {d : ℕ} {P : Mat d} (hP : P.PosSemidef) (k : ℕ) :
    ∑ i : Fin d, ((P i i).re) ^ k ≤ ((P ^ k).trace).re := by
  let U := hP.isHermitian.eigenvectorUnitary
  let lam := hP.isHermitian.eigenvalues
  have hlam : ∀ j : Fin d, 0 ≤ lam j := fun j => hP.eigenvalues_nonneg j
  have hP_spec : P = U.val * Matrix.diagonal (fun j => (lam j : ℂ)) * star U.val := by
    conv_lhs => rw [hP.isHermitian.spectral_theorem]
    rfl
  have hPk_spec : P ^ k = U.val * Matrix.diagonal (fun j => ((lam j : ℂ) ^ k)) * star U.val := by
    rw [hP_spec, conj_pow_eq U.val (star U.val) _ (unitary_mul_star U) (unitary_star_mul U) k,
      Matrix.diagonal_pow]
    rfl
  have hP_diag_re : ∀ i : Fin d, (P i i).re = ∑ j : Fin d, ‖U.val i j‖ ^ 2 * lam j := by
    intro i
    have h1 : P i i = ∑ j : Fin d, ((‖U.val i j‖ ^ 2 * lam j : ℝ) : ℂ) := by
      rw [hP_spec, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.mul_diagonal]
      have hmul : U.val i j * (lam j : ℂ) * (star U.val) j i =
          (U.val i j * (starRingEnd ℂ) (U.val i j)) * (lam j : ℂ) := by
        simp only [Matrix.star_apply, Complex.star_def]; ring
      rw [hmul, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_mul]
    rw [h1, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => Complex.ofReal_re _
  have hrow_sum : ∀ i : Fin d, ∑ j : Fin d, ‖U.val i j‖ ^ 2 = 1 := by
    intro i
    have h1 := congrArg Complex.re (congrFun (congrFun (unitary_mul_star U) i) i)
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq, Complex.one_re,
      Complex.re_sum] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hcol_sum : ∀ j : Fin d, ∑ i : Fin d, ‖U.val i j‖ ^ 2 = 1 := by
    intro j
    have h1 := congrArg Complex.re (congrFun (congrFun (unitary_star_mul U) j) j)
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq, Complex.one_re,
      Complex.re_sum] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hjensen : ∀ i : Fin d,
      ((P i i).re) ^ k ≤ ∑ j : Fin d, ‖U.val i j‖ ^ 2 * (lam j) ^ k := by
    intro i
    rw [hP_diag_re i]
    have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ => x ^ k) := convexOn_pow k
    have hle := hconv.map_sum_le (t := Finset.univ) (w := fun j => ‖U.val i j‖ ^ 2) (p := lam)
      (fun j _ => sq_nonneg _) (hrow_sum i) (fun j _ => hlam j)
    simpa only [smul_eq_mul] using hle
  have htr : ((P ^ k).trace).re = ∑ j : Fin d, (lam j) ^ k := by
    rw [hPk_spec, Matrix.trace_mul_cycle, unitary_star_mul U, Matrix.one_mul,
      Matrix.trace_diagonal, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  rw [htr]
  calc ∑ i : Fin d, ((P i i).re) ^ k
      ≤ ∑ i : Fin d, ∑ j : Fin d, ‖U.val i j‖ ^ 2 * (lam j) ^ k :=
        Finset.sum_le_sum fun i _ => hjensen i
    _ = ∑ j : Fin d, (∑ i : Fin d, ‖U.val i j‖ ^ 2) * (lam j) ^ k := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]
    _ = ∑ j : Fin d, (lam j) ^ k := by
        refine Finset.sum_congr rfl fun j _ => by rw [hcol_sum j, one_mul]

/-! ### Section 4: Matrix exponential, doubling inequality, and Lie-Trotter formula -/

section L2Op

open scoped Matrix.Norms.L2Operator

private local instance instNormedAlgebraRatMat {d : ℕ} : NormedAlgebra ℚ (Mat d) where
  norm_smul_le q A := by
    rw [← Rat.cast_smul_eq_qsmul ℂ q A, norm_smul, Complex.norm_ratCast, ← Real.norm_eq_abs,
      Rat.norm_cast_real]

private lemma norm_one_le_one_mat {d : ℕ} : ‖(1 : Mat d)‖ ≤ 1 := by
  have h := Matrix.l2_opNorm_diagonal (n := Fin d) (𝕜 := ℂ) (fun _ => (1 : ℂ))
  rw [Matrix.diagonal_one] at h
  rw [h]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ => by simp

private lemma norm_pow_le_mat {d : ℕ} (X : Mat d) (n : ℕ) : ‖X ^ n‖ ≤ ‖X‖ ^ n := by
  induction n with
  | zero => simp [norm_one_le_one_mat]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg X))

private lemma exp_diagonal_eq {d : ℕ} (v : Fin d → ℂ) :
    NormedSpace.exp (Matrix.diagonal v) = Matrix.diagonal (fun i => Complex.exp (v i)) := by
  have hs := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (Matrix.diagonal v)
  ext i j
  let evL : Mat d →ₗ[ℂ] ℂ :=
    { toFun := fun M => M i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let ev : Mat d →L[ℂ] ℂ := evL.toContinuousLinearMap
  have hse : HasSum (fun n : ℕ => ev (((n.factorial : ℂ)⁻¹) • (Matrix.diagonal v) ^ n))
      (ev (NormedSpace.exp (Matrix.diagonal v))) := hs.map ev ev.continuous
  have hterm : ∀ n : ℕ, ev (((n.factorial : ℂ)⁻¹) • (Matrix.diagonal v) ^ n) =
      if i = j then (v i) ^ n / (n.factorial : ℂ) else 0 := by
    intro n
    change ((((n.factorial : ℂ)⁻¹) • (Matrix.diagonal v) ^ n) i j) = _
    rw [Matrix.diagonal_pow, Matrix.smul_apply]
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Pi.pow_apply, smul_eq_mul, ↓reduceIte, div_eq_inv_mul]
    · rw [Matrix.diagonal_apply_ne _ hij, smul_zero, ite_eq_right hij]
  simp_rw [hterm] at hse
  change ev (NormedSpace.exp (Matrix.diagonal v)) = Matrix.diagonal (fun i => Complex.exp (v i)) i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_apply_eq, ↓reduceIte] at hse ⊢
    have hexp : HasSum (fun n : ℕ => (v i) ^ n / (n.factorial : ℂ)) (Complex.exp (v i)) := by
      rw [Complex.exp_eq_exp_ℂ]
      have hsum := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (v i)
      have hconv : (fun n : ℕ => ((n.factorial : ℂ)⁻¹) • (v i) ^ n) =
          (fun n : ℕ => (v i) ^ n / (n.factorial : ℂ)) := by
        funext n; simp [div_eq_inv_mul]
      rwa [hconv] at hsum
    exact hse.unique hexp
  · simp only [Matrix.diagonal_apply_ne _ hij, hij, ↓reduceIte] at hse ⊢
    exact hse.unique hasSum_zero

private lemma exp_unitary_conj {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ) (X : Mat d) :
    NormedSpace.exp (U.val * X * star U.val) = U.val * NormedSpace.exp X * star U.val := by
  let fL : Mat d →ₗ[ℂ] Mat d :=
    { toFun := fun Y => U.val * Y * star U.val
      map_add' := fun Y₁ Y₂ => by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c Y => by simp }
  let f : Mat d →L[ℂ] Mat d := fL.toContinuousLinearMap
  have h1 : HasSum (fun n : ℕ => f (((n.factorial : ℂ)⁻¹) • X ^ n)) (f (NormedSpace.exp X)) :=
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) X).map f f.continuous
  have h2 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (U.val * X * star U.val)
  have hterm : (fun n : ℕ => f (((n.factorial : ℂ)⁻¹) • X ^ n)) =
      (fun n : ℕ => ((n.factorial : ℂ)⁻¹) • (U.val * X * star U.val) ^ n) := by
    funext n
    change U.val * (((n.factorial : ℂ)⁻¹) • X ^ n) * star U.val =
      ((n.factorial : ℂ)⁻¹) • (U.val * X * star U.val) ^ n
    rw [conj_pow_eq U.val (star U.val) X (unitary_mul_star U) (unitary_star_mul U) n,
      Matrix.mul_smul, Matrix.smul_mul]
  rw [hterm] at h1
  exact h2.unique h1

lemma cfc_exp_eq_exp {d : ℕ} {M : Mat d} (hM : M.IsHermitian) :
    cfc Real.exp M = NormedSpace.exp M := by
  rw [cfc_hermitian_eq hM Real.exp]
  conv_rhs => rw [hM.spectral_theorem]
  change (hM.eigenvectorUnitary : Mat d) *
      Matrix.diagonal (fun i => (Real.exp (hM.eigenvalues i) : ℂ)) *
      star (hM.eigenvectorUnitary : Mat d) =
    NormedSpace.exp ((hM.eigenvectorUnitary : Mat d) *
      Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ)) *
      star (hM.eigenvectorUnitary : Mat d))
  rw [exp_unitary_conj, exp_diagonal_eq]
  congr 2
  ext i j
  by_cases h : i = j
  · subst h; simp [Complex.ofReal_exp]
  · simp [Matrix.diagonal, h]

lemma exp_smul_cfc_log {d : ℕ} {A : Mat d} (hA : A.PosDef) (r : ℝ) :
    NormedSpace.exp (r • cfc Real.log A) = matPow A r := by
  have h1 : r • cfc Real.log A =
      (hA.isHermitian.eigenvectorUnitary : Mat d) *
        Matrix.diagonal (fun i => ((r * Real.log (hA.isHermitian.eigenvalues i) : ℝ) : ℂ)) *
        star (hA.isHermitian.eigenvectorUnitary : Mat d) := by
    rw [cfc_hermitian_eq hA.isHermitian Real.log, ← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2
    ext i j
    by_cases h : i = j
    · subst h; simp [Complex.real_smul]
    · simp [Matrix.diagonal, h, Ne.symm h]
  rw [h1, exp_unitary_conj, exp_diagonal_eq]
  simp only [matPow, cfc_hermitian_eq hA.isHermitian]
  congr 2
  ext i j
  by_cases h : i = j
  · subst h
    simp only [Matrix.diagonal_apply_eq]
    rw [← Complex.ofReal_exp, Real.rpow_def_of_pos (hA.eigenvalues_pos i), mul_comm]
  · simp [Matrix.diagonal, h]

private lemma exp_isHermitian {d : ℕ} {M : Mat d} (hM : M.IsHermitian) :
    (NormedSpace.exp M).IsHermitian := by
  rw [← cfc_exp_eq_exp hM]
  exact cfc_isHermitian hM Real.exp

private lemma trace_exp_doubling {d : ℕ} {H J : Mat d}
    (hH : H.IsHermitian) (hJ : J.IsHermitian) (k : ℕ) (hk : 1 ≤ k) :
    ((NormedSpace.exp (((2 * k : ℕ) : ℝ)⁻¹ • H) *
        NormedSpace.exp (((2 * k : ℕ) : ℝ)⁻¹ • J)) ^ (2 * k)).trace.re ≤
      ((NormedSpace.exp (((k : ℝ)⁻¹) • H) *
        NormedSpace.exp (((k : ℝ)⁻¹) • J)) ^ k).trace.re := by
  let a : ℝ := ((2 * k : ℕ) : ℝ)⁻¹
  let X : Mat d := NormedSpace.exp (a • H)
  let Y : Mat d := NormedSpace.exp (a • J)
  have hX_herm : X.IsHermitian := exp_isHermitian (isHermitian_smul_real hH a)
  have hY_herm : Y.IsHermitian := exp_isHermitian (isHermitian_smul_real hJ a)
  have h2a : (2 : ℕ) • a = (k : ℝ)⁻¹ := by
    dsimp only [a]
    rw [nsmul_eq_mul]
    push_cast
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hk0]
  have hX2 : X ^ 2 = NormedSpace.exp (((k : ℝ)⁻¹) • H) := by
    dsimp only [X]
    rw [← NormedSpace.exp_nsmul 2, ← smul_assoc, h2a]
  have hY2 : Y ^ 2 = NormedSpace.exp (((k : ℝ)⁻¹) • J) := by
    dsimp only [Y]
    rw [← NormedSpace.exp_nsmul 2, ← smul_assoc, h2a]
  change ((X * Y) ^ (2 * k)).trace.re ≤ ((NormedSpace.exp (((k : ℝ)⁻¹) • H) *
      NormedSpace.exp (((k : ℝ)⁻¹) • J)) ^ k).trace.re
  rw [← hX2, ← hY2]
  let M : Mat d := X * Y
  obtain ⟨Q, U, hU_eq, hU_tri⟩ := exists_unitary_upperTriangular M
  have hM_star_M : star M * M = Y * X ^ 2 * Y := by
    dsimp only [M]
    rw [star_mul, Matrix.star_eq_conjTranspose, Matrix.star_eq_conjTranspose,
      hX_herm.eq, hY_herm.eq, sq]
    simp only [Matrix.mul_assoc]
  have hYinv : Y * NormedSpace.exp (-(a • J)) = 1 := by
    dsimp only [Y]
    rw [← NormedSpace.exp_add_of_commute (Commute.refl _).neg_right, add_neg_cancel,
      NormedSpace.exp_zero]
  have hYinv' : NormedSpace.exp (-(a • J)) * Y = 1 := by
    dsimp only [Y]
    rw [← NormedSpace.exp_add_of_commute (Commute.refl _).neg_left, neg_add_cancel,
      NormedSpace.exp_zero]
  have htr_eq : ((star U * U) ^ k).trace = ((X ^ 2 * Y ^ 2) ^ k).trace := by
    have hUU : star U * U = star Q.val * (star M * M) * Q.val := by
      rw [hU_eq, star_mul, star_mul, star_star]
      calc star Q.val * (star M * Q.val) * (star Q.val * M * Q.val)
          = star Q.val * star M * (Q.val * star Q.val) * M * Q.val := by
              simp only [Matrix.mul_assoc]
        _ = star Q.val * (star M * M) * Q.val := by
              rw [unitary_mul_star Q]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    rw [hUU, conj_pow_eq (star Q.val) Q.val _ (unitary_star_mul Q) (unitary_mul_star Q) k,
      Matrix.trace_mul_cycle, unitary_mul_star Q, Matrix.one_mul, hM_star_M]
    have hcomm : Y * (X ^ 2 * Y ^ 2) ^ k = (Y * X ^ 2 * Y) ^ k * Y := by
      have hc := mul_pow_comm_aux Y (X ^ 2 * Y) k
      simpa only [sq, Matrix.mul_assoc] using hc
    have hconj : (Y * X ^ 2 * Y) ^ k = Y * (X ^ 2 * Y ^ 2) ^ k * NormedSpace.exp (-(a • J)) := by
      rw [hcomm]
      calc (Y * X ^ 2 * Y) ^ k
          = (Y * X ^ 2 * Y) ^ k * (Y * NormedSpace.exp (-(a • J))) := by
              rw [hYinv, Matrix.mul_one]
        _ = (Y * X ^ 2 * Y) ^ k * Y * NormedSpace.exp (-(a • J)) := by
              simp only [Matrix.mul_assoc]
    rw [hconj, Matrix.trace_mul_cycle, hYinv', Matrix.one_mul]
  have htr_lhs : ((M ^ (2 * k)).trace).re = ∑ i : Fin d, ((U i i) ^ (2 * k)).re := by
    have hU2k : U ^ (2 * k) = star Q.val * M ^ (2 * k) * Q.val := by
      rw [hU_eq, conj_pow_eq (star Q.val) Q.val M (unitary_star_mul Q) (unitary_mul_star Q) (2 * k)]
    have ht : (M ^ (2 * k)).trace = (U ^ (2 * k)).trace := by
      rw [hU2k, Matrix.trace_mul_cycle, unitary_mul_star Q, Matrix.one_mul]
    rw [ht]
    change (∑ i : Fin d, (U ^ (2 * k)) i i).re = _
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(upperTriangular_pow hU_tri (2 * k)).2 i]
  have hdiag_le : ∀ i : Fin d, ‖U i i‖ ^ 2 ≤ ((star U * U) i i).re := by
    intro i
    have hsum : ((star U * U) i i).re = ∑ j : Fin d, ‖U j i‖ ^ 2 := by
      rw [Matrix.mul_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.star_apply, Complex.star_def, mul_comm, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [hsum]
    exact Finset.single_le_sum (fun j _ => sq_nonneg ‖U j i‖) (Finset.mem_univ i)
  have hpos : (star U * U).PosSemidef := by
    rw [Matrix.star_eq_conjTranspose]
    exact Matrix.posSemidef_conjTranspose_mul_self U
  calc ((M ^ (2 * k)).trace).re
      = ∑ i : Fin d, ((U i i) ^ (2 * k)).re := htr_lhs
    _ ≤ ∑ i : Fin d, ‖(U i i) ^ (2 * k)‖ :=
        Finset.sum_le_sum fun i _ => Complex.re_le_norm _
    _ = ∑ i : Fin d, (‖U i i‖ ^ 2) ^ k := by
        refine Finset.sum_congr rfl fun i _ => by rw [norm_pow, pow_mul]
    _ ≤ ∑ i : Fin d, (((star U * U) i i).re) ^ k :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (sq_nonneg _) (hdiag_le i) k
    _ ≤ (((star U * U) ^ k).trace).re := sum_diag_pow_le_trace_pow hpos k
    _ = (((X ^ 2 * Y ^ 2) ^ k).trace).re := by rw [htr_eq]

private lemma norm_exp_le_exp_norm {d : ℕ} (X : Mat d) :
    ‖NormedSpace.exp X‖ ≤ Real.exp ‖X‖ := by
  have hs := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) X
  have hr : HasSum (fun n : ℕ => ‖X‖ ^ n / (n.factorial : ℝ)) (Real.exp ‖X‖) := by
    simpa only [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div] using
      (Real.summable_pow_div_factorial ‖X‖).hasSum
  have hnorm_sum : Summable (fun n : ℕ => ‖((n.factorial : ℂ)⁻¹) • X ^ n‖) :=
    NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) X
  have hle_term : ∀ n : ℕ, ‖((n.factorial : ℂ)⁻¹) • X ^ n‖ ≤ ‖X‖ ^ n / (n.factorial : ℝ) := by
    intro n
    rw [norm_smul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (norm_pow_le_mat X n) (by positivity)
  calc ‖NormedSpace.exp X‖
      ≤ ∑' n : ℕ, ‖((n.factorial : ℂ)⁻¹) • X ^ n‖ := by
        rw [← hs.tsum_eq]
        exact norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' n : ℕ, ‖X‖ ^ n / (n.factorial : ℝ) :=
        Summable.tsum_le_tsum hle_term hnorm_sum hr.summable
    _ = Real.exp ‖X‖ := hr.tsum_eq

private lemma norm_exp_sub_one_add_le {d : ℕ} (X : Mat d) :
    ‖NormedSpace.exp X - (1 + X)‖ ≤ ‖X‖ ^ 2 * Real.exp ‖X‖ := by
  have hs := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) X
  have hshift : HasSum (fun m : ℕ => (((m + 2).factorial : ℂ)⁻¹) • X ^ (m + 2))
      (NormedSpace.exp X - (1 + X)) := by
    have h2 := (hasSum_nat_add_iff' (f := fun n : ℕ => ((n.factorial : ℂ)⁻¹) • X ^ n) 2).mpr hs
    have hfin : ∑ i ∈ Finset.range 2, ((i.factorial : ℂ)⁻¹) • X ^ i = 1 + X := by
      simp [Finset.sum_range_succ]
    rwa [hfin] at h2
  have hnorm_sum : Summable (fun m : ℕ => ‖(((m + 2).factorial : ℂ)⁻¹) • X ^ (m + 2)‖) := by
    exact (NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) X).comp_injective
      (fun a b hab => by omega)
  have hr : HasSum (fun m : ℕ => ‖X‖ ^ 2 * (‖X‖ ^ m / (m.factorial : ℝ)))
      (‖X‖ ^ 2 * Real.exp ‖X‖) := by
    have h0 : HasSum (fun m : ℕ => ‖X‖ ^ m / (m.factorial : ℝ)) (Real.exp ‖X‖) := by
      simpa only [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div] using
        (Real.summable_pow_div_factorial ‖X‖).hasSum
    exact h0.mul_left (‖X‖ ^ 2)
  have hle_term : ∀ m : ℕ,
      ‖(((m + 2).factorial : ℂ)⁻¹) • X ^ (m + 2)‖ ≤
        ‖X‖ ^ 2 * (‖X‖ ^ m / (m.factorial : ℝ)) := by
    intro m
    rw [norm_smul, norm_inv, Complex.norm_natCast]
    have hfac : (m.factorial : ℝ) ≤ ((m + 2).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega)
    have hfac_pos : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr (Nat.factorial_pos m)
    have hinv : (((m + 2).factorial : ℝ)⁻¹) ≤ ((m.factorial : ℝ)⁻¹) :=
      inv_anti₀ hfac_pos hfac
    calc (((m + 2).factorial : ℝ)⁻¹) * ‖X ^ (m + 2)‖
        ≤ ((m.factorial : ℝ)⁻¹) * (‖X‖ ^ (m + 2)) :=
          mul_le_mul hinv (norm_pow_le_mat X (m + 2)) (norm_nonneg _) (by positivity)
      _ = ‖X‖ ^ 2 * (‖X‖ ^ m / (m.factorial : ℝ)) := by
          rw [pow_add]; ring
  calc ‖NormedSpace.exp X - (1 + X)‖
      ≤ ∑' m : ℕ, ‖(((m + 2).factorial : ℂ)⁻¹) • X ^ (m + 2)‖ := by
        rw [← hshift.tsum_eq]
        exact norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' m : ℕ, ‖X‖ ^ 2 * (‖X‖ ^ m / (m.factorial : ℝ)) :=
        Summable.tsum_le_tsum hle_term hnorm_sum hr.summable
    _ = ‖X‖ ^ 2 * Real.exp ‖X‖ := hr.tsum_eq

private lemma norm_pow_sub_pow_le {d : ℕ} (A B : Mat d) (M : ℝ) (hM : 1 ≤ M)
    (hA : ‖A‖ ≤ M) (hB : ‖B‖ ≤ M) :
    ∀ k : ℕ, 1 ≤ k → ‖A ^ k - B ^ k‖ ≤ (k : ℝ) * M ^ (k - 1) * ‖A - B‖ := by
  intro k
  induction k with
  | zero => intro h; omega
  | succ k ih =>
    intro _
    cases k with
    | zero => simp
    | succ k =>
      have hk1 : 1 ≤ k + 1 := Nat.succ_pos k
      have hsub : A ^ (k + 2) - B ^ (k + 2) =
          A * (A ^ (k + 1) - B ^ (k + 1)) + (A - B) * B ^ (k + 1) := by
        rw [show A ^ (k + 2) = A * A ^ (k + 1) from pow_succ' A (k + 1),
          show B ^ (k + 2) = B * B ^ (k + 1) from pow_succ' B (k + 1),
          mul_sub, sub_mul, sub_add_sub_cancel]
      have hM0 : 0 ≤ M := by linarith
      have h1 : ‖A * (A ^ (k + 1) - B ^ (k + 1))‖ ≤
          ((k + 1 : ℕ) : ℝ) * M ^ (k + 1) * ‖A - B‖ := by
        calc ‖A * (A ^ (k + 1) - B ^ (k + 1))‖
            ≤ ‖A‖ * ‖A ^ (k + 1) - B ^ (k + 1)‖ := norm_mul_le _ _
          _ ≤ M * (((k + 1 : ℕ) : ℝ) * M ^ k * ‖A - B‖) :=
              mul_le_mul hA (ih hk1) (norm_nonneg _) hM0
          _ = ((k + 1 : ℕ) : ℝ) * M ^ (k + 1) * ‖A - B‖ := by rw [pow_succ']; ring
      have h2 : ‖(A - B) * B ^ (k + 1)‖ ≤ M ^ (k + 1) * ‖A - B‖ := by
        calc ‖(A - B) * B ^ (k + 1)‖
            ≤ ‖A - B‖ * ‖B ^ (k + 1)‖ := norm_mul_le _ _
          _ ≤ ‖A - B‖ * (‖B‖ ^ (k + 1)) :=
              mul_le_mul_of_nonneg_left (norm_pow_le_mat B (k + 1)) (norm_nonneg _)
          _ ≤ ‖A - B‖ * M ^ (k + 1) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg B) hB (k + 1))
                (norm_nonneg _)
          _ = M ^ (k + 1) * ‖A - B‖ := mul_comm _ _
      calc ‖A ^ (k + 2) - B ^ (k + 2)‖
          ≤ ‖A * (A ^ (k + 1) - B ^ (k + 1))‖ + ‖(A - B) * B ^ (k + 1)‖ := by
            rw [hsub]; exact norm_add_le _ _
        _ ≤ ((k + 1 : ℕ) : ℝ) * M ^ (k + 1) * ‖A - B‖ + M ^ (k + 1) * ‖A - B‖ :=
            (add_le_add h1 h2)
        _ = ((k + 2 : ℕ) : ℝ) * M ^ (k + 1) * ‖A - B‖ := by push_cast; ring

private lemma exp_diff_id {d : ℕ} (a b c x y : Mat d) :
    a * b - c = x * y + (1 + x) * (b - (1 + y)) + (a - (1 + x)) * (1 + y) +
      (a - (1 + x)) * (b - (1 + y)) - (c - (1 + (x + y))) := by
  have h1 : a = (1 + x) + (a - (1 + x)) := by abel
  have h2 : b = (1 + y) + (b - (1 + y)) := by abel
  have h3 : c = (1 + (x + y)) + (c - (1 + (x + y))) := by abel
  have hxy : (1 + x) * (1 + y) = 1 + (x + y) + x * y := by
    rw [add_mul, mul_add, mul_add, one_mul, one_mul, mul_one]; abel
  conv_lhs => rw [h1, h2, h3]
  rw [add_mul, mul_add (1 + x) (1 + y) (b - (1 + y)),
    mul_add (a - (1 + x)) (1 + y) (b - (1 + y)), hxy]
  abel

private lemma tendsto_lie_trotter {d : ℕ} (H J : Mat d) :
    Filter.Tendsto
      (fun k : ℕ =>
        (NormedSpace.exp (((k : ℝ)⁻¹) • H) * NormedSpace.exp (((k : ℝ)⁻¹) • J)) ^ k)
      Filter.atTop (nhds (NormedSpace.exp (H + J))) := by
  let R : ℝ := ‖H‖ + ‖J‖
  have hR0 : 0 ≤ R := add_nonneg (norm_nonneg H) (norm_nonneg J)
  let C : ℝ := (R ^ 2 + 2 * (1 + R) * R ^ 2 * Real.exp R +
      R ^ 4 * (Real.exp R) ^ 2 + R ^ 2 * Real.exp R) * Real.exp R
  have hbound : ∀ k : ℕ, 1 ≤ k →
      ‖(NormedSpace.exp (((k : ℝ)⁻¹) • H) * NormedSpace.exp (((k : ℝ)⁻¹) • J)) ^ k -
        NormedSpace.exp (H + J)‖ ≤ C / (k : ℝ) := by
    intro k hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    let x : Mat d := ((k : ℝ)⁻¹) • H
    let y : Mat d := ((k : ℝ)⁻¹) • J
    let Ak : Mat d := NormedSpace.exp x * NormedSpace.exp y
    let Bk : Mat d := NormedSpace.exp (x + y)
    have hBk_pow : Bk ^ k = NormedSpace.exp (H + J) := by
      dsimp only [Bk, x, y]
      rw [← smul_add, ← NormedSpace.exp_nsmul k, ← smul_assoc, nsmul_eq_mul,
        mul_inv_cancel₀ hk_pos.ne', one_smul]
    have hx_le : ‖x‖ ≤ R / (k : ℝ) := by
      dsimp only [x, R]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hk_pos.le), div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg J))
        (inv_nonneg.mpr hk_pos.le)
    have hy_le : ‖y‖ ≤ R / (k : ℝ) := by
      dsimp only [y, R]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hk_pos.le), div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg H))
        (inv_nonneg.mpr hk_pos.le)
    have hxy_le : ‖x + y‖ ≤ R / (k : ℝ) := by
      dsimp only [x, y, R]
      rw [← smul_add, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hk_pos.le), div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (norm_add_le H J) (inv_nonneg.mpr hk_pos.le)
    have hx_R : ‖x‖ ≤ R := hx_le.trans (div_le_self hR0 (by exact_mod_cast hk))
    have hy_R : ‖y‖ ≤ R := hy_le.trans (div_le_self hR0 (by exact_mod_cast hk))
    have hxy_R : ‖x + y‖ ≤ R := hxy_le.trans (div_le_self hR0 (by exact_mod_cast hk))
    let M : ℝ := Real.exp (R / (k : ℝ))
    have hM1 : 1 ≤ M := Real.one_le_exp (div_nonneg hR0 hk_pos.le)
    have hAk_le : ‖Ak‖ ≤ M := by
      calc ‖Ak‖ ≤ ‖NormedSpace.exp x‖ * ‖NormedSpace.exp y‖ := norm_mul_le _ _
        _ ≤ Real.exp ‖x‖ * Real.exp ‖y‖ :=
            mul_le_mul (norm_exp_le_exp_norm x) (norm_exp_le_exp_norm y) (norm_nonneg _)
              (Real.exp_pos _).le
        _ = Real.exp (‖x‖ + ‖y‖) := (Real.exp_add _ _).symm
        _ ≤ Real.exp (R / (k : ℝ)) := by
            apply Real.exp_le_exp.mpr
            dsimp only [x, y, R]
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hk_pos.le)]
            rw [div_eq_inv_mul, mul_add]
    have hBk_le : ‖Bk‖ ≤ M :=
      (norm_exp_le_exp_norm (x + y)).trans (Real.exp_le_exp.mpr hxy_le)
    let E1 : Mat d := NormedSpace.exp x - (1 + x)
    let E2 : Mat d := NormedSpace.exp y - (1 + y)
    let E3 : Mat d := NormedSpace.exp (x + y) - (1 + (x + y))
    have hE1 : ‖E1‖ ≤ (R / (k : ℝ)) ^ 2 * Real.exp R :=
      (norm_exp_sub_one_add_le x).trans
        (mul_le_mul (pow_le_pow_left₀ (norm_nonneg x) hx_le 2)
          (Real.exp_le_exp.mpr hx_R) (Real.exp_pos _).le (sq_nonneg _))
    have hE2 : ‖E2‖ ≤ (R / (k : ℝ)) ^ 2 * Real.exp R :=
      (norm_exp_sub_one_add_le y).trans
        (mul_le_mul (pow_le_pow_left₀ (norm_nonneg y) hy_le 2)
          (Real.exp_le_exp.mpr hy_R) (Real.exp_pos _).le (sq_nonneg _))
    have hE3 : ‖E3‖ ≤ (R / (k : ℝ)) ^ 2 * Real.exp R :=
      (norm_exp_sub_one_add_le (x + y)).trans
        (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hxy_le 2)
          (Real.exp_le_exp.mpr hxy_R) (Real.exp_pos _).le (sq_nonneg _))
    have hdiff_id : Ak - Bk = x * y + (1 + x) * E2 + E1 * (1 + y) + E1 * E2 - E3 :=
      exp_diff_id (NormedSpace.exp x) (NormedSpace.exp y) (NormedSpace.exp (x + y)) x y
    have h1x : ‖(1 : Mat d) + x‖ ≤ 1 + R :=
      (norm_add_le _ _).trans (add_le_add norm_one_le_one_mat hx_R)
    have h1y : ‖(1 : Mat d) + y‖ ≤ 1 + R :=
      (norm_add_le _ _).trans (add_le_add norm_one_le_one_mat hy_R)
    have hdiff_norm : ‖Ak - Bk‖ ≤
        (R ^ 2 + 2 * (1 + R) * R ^ 2 * Real.exp R +
          R ^ 4 * (Real.exp R) ^ 2 + R ^ 2 * Real.exp R) / (k : ℝ) ^ 2 := by
      have hxy_n : ‖x * y‖ ≤ (R / (k : ℝ)) ^ 2 :=
        (norm_mul_le x y).trans (by rw [sq]; exact mul_le_mul hx_le hy_le (norm_nonneg y) (by positivity))
      have h1xE2 : ‖(1 + x) * E2‖ ≤ (1 + R) * ((R / (k : ℝ)) ^ 2 * Real.exp R) :=
        (norm_mul_le _ _).trans (mul_le_mul h1x hE2 (norm_nonneg E2) (by linarith))
      have hE11y : ‖E1 * (1 + y)‖ ≤ ((R / (k : ℝ)) ^ 2 * Real.exp R) * (1 + R) :=
        (norm_mul_le _ _).trans (mul_le_mul hE1 h1y (norm_nonneg _) (by positivity))
      have hE1E2 : ‖E1 * E2‖ ≤ ((R / (k : ℝ)) ^ 2 * Real.exp R) ^ 2 :=
        (norm_mul_le _ _).trans (by rw [sq]; exact mul_le_mul hE1 hE2 (norm_nonneg _) (by positivity))
      have hE1E2' : ((R / (k : ℝ)) ^ 2 * Real.exp R) ^ 2 ≤
          R ^ 4 * (Real.exp R) ^ 2 / (k : ℝ) ^ 2 := by
        have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          nlinarith
        have hdiv : 1 / (k : ℝ) ^ 4 ≤ 1 / (k : ℝ) ^ 2 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        calc ((R / (k : ℝ)) ^ 2 * Real.exp R) ^ 2
            = (R ^ 4 * (Real.exp R) ^ 2) * (1 / (k : ℝ) ^ 4) := by ring
          _ ≤ (R ^ 4 * (Real.exp R) ^ 2) * (1 / (k : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_left hdiv (by positivity)
          _ = R ^ 4 * (Real.exp R) ^ 2 / (k : ℝ) ^ 2 := by ring
      have htri : ‖Ak - Bk‖ ≤
          ‖x * y‖ + ‖(1 + x) * E2‖ + ‖E1 * (1 + y)‖ + ‖E1 * E2‖ + ‖E3‖ := by
        rw [hdiff_id]
        calc ‖x * y + (1 + x) * E2 + E1 * (1 + y) + E1 * E2 - E3‖
            ≤ ‖x * y + (1 + x) * E2 + E1 * (1 + y) + E1 * E2‖ + ‖E3‖ := norm_sub_le _ _
          _ ≤ ‖x * y + (1 + x) * E2 + E1 * (1 + y)‖ + ‖E1 * E2‖ + ‖E3‖ := by
              linarith [norm_add_le (x * y + (1 + x) * E2 + E1 * (1 + y)) (E1 * E2)]
          _ ≤ ‖x * y + (1 + x) * E2‖ + ‖E1 * (1 + y)‖ + ‖E1 * E2‖ + ‖E3‖ := by
              linarith [norm_add_le (x * y + (1 + x) * E2) (E1 * (1 + y))]
          _ ≤ ‖x * y‖ + ‖(1 + x) * E2‖ + ‖E1 * (1 + y)‖ + ‖E1 * E2‖ + ‖E3‖ := by
              linarith [norm_add_le (x * y) ((1 + x) * E2)]
      have hcomb : ‖x * y‖ + ‖(1 + x) * E2‖ + ‖E1 * (1 + y)‖ + ‖E1 * E2‖ + ‖E3‖ ≤
          (R / (k : ℝ)) ^ 2 + (1 + R) * ((R / (k : ℝ)) ^ 2 * Real.exp R) +
          ((R / (k : ℝ)) ^ 2 * Real.exp R) * (1 + R) +
          R ^ 4 * (Real.exp R) ^ 2 / (k : ℝ) ^ 2 + (R / (k : ℝ)) ^ 2 * Real.exp R := by
        linarith [hxy_n, h1xE2, hE11y, hE1E2.trans hE1E2', hE3]
      calc ‖Ak - Bk‖
          ≤ _ := htri.trans hcomb
        _ = (R ^ 2 + 2 * (1 + R) * R ^ 2 * Real.exp R +
              R ^ 4 * (Real.exp R) ^ 2 + R ^ 2 * Real.exp R) / (k : ℝ) ^ 2 := by ring
    have hMpow : M ^ (k - 1) ≤ Real.exp R := by
      have h1 : M ^ (k - 1) ≤ M ^ k := pow_le_pow_right₀ hM1 (Nat.sub_le k 1)
      have h2 : M ^ k = Real.exp R := by
        dsimp only [M]
        rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hk_pos.ne']
      exact h1.trans_eq h2
    rw [← hBk_pow]
    calc ‖Ak ^ k - Bk ^ k‖
        ≤ (k : ℝ) * M ^ (k - 1) * ‖Ak - Bk‖ := norm_pow_sub_pow_le Ak Bk M hM1 hAk_le hBk_le k hk
      _ ≤ (k : ℝ) * Real.exp R *
            ((R ^ 2 + 2 * (1 + R) * R ^ 2 * Real.exp R +
              R ^ 4 * (Real.exp R) ^ 2 + R ^ 2 * Real.exp R) / (k : ℝ) ^ 2) := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left hMpow hk_pos.le
          · exact hdiff_norm
          · exact norm_nonneg _
          · positivity
      _ = C / (k : ℝ) := by
          dsimp only [C]
          field_simp [hk_pos.ne']
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' (a := fun k : ℕ => C / (k : ℝ)) ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    simpa only [Real.norm_eq_abs, abs_norm] using hbound k hk
  · simpa only [Function.comp_def, div_eq_mul_inv, mul_zero] using
      (tendsto_const_nhds (x := C)).mul
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)

lemma golden_thompson_multi {d : ℕ} {H J : Mat d}
    (hH : H.IsHermitian) (hJ : J.IsHermitian) (m : ℕ) (hm : 1 ≤ m) :
    (cfc Real.exp (H + J)).trace.re ≤
      ((NormedSpace.exp (((m : ℝ)⁻¹) • H) * NormedSpace.exp (((m : ℝ)⁻¹) • J)) ^ m).trace.re := by
  let seq : ℕ → ℝ := fun k =>
    ((NormedSpace.exp (((k : ℝ)⁻¹) • H) * NormedSpace.exp (((k : ℝ)⁻¹) • J)) ^ k).trace.re
  have hstep : ∀ j : ℕ, seq (2 ^ j * m) ≤ seq m := by
    intro j
    induction j with
    | zero => simp [seq]
    | succ j ih =>
      have hk : 1 ≤ 2 ^ j * m := Nat.mul_pos (Nat.two_pow_pos j) (by omega)
      have hdbl := trace_exp_doubling hH hJ (2 ^ j * m) hk
      have heq : 2 * (2 ^ j * m) = 2 ^ (j + 1) * m := by ring
      rw [heq] at hdbl
      exact hdbl.trans ih
  have htend_full : Filter.Tendsto seq Filter.atTop (nhds (NormedSpace.exp (H + J)).trace.re) := by
    have hcont : Continuous (fun X : Mat d => X.trace.re) := by
      have htr : Continuous (Matrix.traceLinearMap (Fin d) ℂ ℂ) :=
        LinearMap.continuous_of_finiteDimensional _
      exact Complex.continuous_re.comp htr
    exact (hcont.tendsto _).comp (tendsto_lie_trotter H J)
  have hsub : Filter.Tendsto (fun j : ℕ => 2 ^ j * m) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨b, fun j hj => ?_⟩
    have h1 : j ≤ 2 ^ j := (Nat.lt_two_pow_self (n := j)).le
    have h2 : 2 ^ j ≤ 2 ^ j * m := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have htend : Filter.Tendsto (fun j : ℕ => seq (2 ^ j * m)) Filter.atTop
      (nhds (NormedSpace.exp (H + J)).trace.re) := htend_full.comp hsub
  have hle : (NormedSpace.exp (H + J)).trace.re ≤ seq m :=
    le_of_tendsto htend (Filter.Eventually.of_forall hstep)
  rwa [← cfc_exp_eq_exp (hH.add hJ)] at hle

theorem golden_thompson_matPow_left {d : ℕ} {A B : Mat d} (hA : A.PosDef) (hB : B.PosDef)
    (n m : ℕ) (hm : 1 ≤ m) :
    let p : ℝ := (n : ℝ) / (m : ℝ)
    let H : Mat d := (n : ℝ) • cfc Real.log A + (m : ℝ) • cfc Real.log B
    (cfc Real.exp H).trace.re ≤ ((matPow A p * B) ^ m).trace.re := by
  intro p H
  have hH1 : ((n : ℝ) • cfc Real.log A).IsHermitian :=
    isHermitian_smul_real (cfc_isHermitian hA.isHermitian Real.log) (n : ℝ)
  have hH2 : ((m : ℝ) • cfc Real.log B).IsHermitian :=
    isHermitian_smul_real (cfc_isHermitian hB.isHermitian Real.log) (m : ℝ)
  have hgt := golden_thompson_multi hH1 hH2 m hm
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : NormedSpace.exp (((m : ℝ)⁻¹) • ((n : ℝ) • cfc Real.log A)) = matPow A p := by
    rw [smul_smul, show (m : ℝ)⁻¹ * (n : ℝ) = p by dsimp only [p]; ring]
    exact exp_smul_cfc_log hA p
  have h2 : NormedSpace.exp (((m : ℝ)⁻¹) • ((m : ℝ) • cfc Real.log B)) = B := by
    rw [smul_smul, inv_mul_cancel₀ hm0]
    exact (exp_smul_cfc_log hB 1).trans (matPow_one hB)
  rw [h1, h2] at hgt
  exact hgt

theorem exp_trace_le_evenly_spread {d : ℕ} (A B : Mat d) (hA : A.PosDef) (hB : B.PosDef)
    (n m : ℕ) (_hn : 0 < n) (hm : 0 < m) :
    let p : ℝ := (n : ℝ) / (m : ℝ)
    let C : Mat d := matPow A (p / 2) * B * matPow A (p / 2)
    let H : Mat d := (n : ℝ) • cfc Real.log A + (m : ℝ) • cfc Real.log B
    (cfc Real.exp H).trace.re ≤ (C ^ m).trace.re := by
  intro p C H
  rw [← trace_matPow_symm_eq hA B p m]
  exact golden_thompson_matPow_left hA hB n m hm

end L2Op

/-! ### Section 5: Edge cases (`d = 0`, `m = 0`, `n = 0`, `m = 1`) -/

theorem bmv_word_lower_d_zero (A B : Mat 0) (n m : ℕ) :
    (cfc Real.exp ((n : ℝ) • cfc Real.log A + (m : ℝ) • cfc Real.log B)).trace.re ≤
      (wordAvg n m A B).re := by
  simp [wordAvg]

theorem bmv_word_lower_m_zero {d : ℕ} {A B : Mat d} (hA : A.PosDef) (n : ℕ) :
    (cfc Real.exp ((n : ℝ) • cfc Real.log A + ((0 : ℕ) : ℝ) • cfc Real.log B)).trace.re ≤
      (wordAvg n 0 A B).re := by
  open Matrix.Norms.L2Operator in
  have hlhs : cfc Real.exp ((n : ℝ) • cfc Real.log A + ((0 : ℕ) : ℝ) • cfc Real.log B) = A ^ n := by
    simp only [Nat.cast_zero, zero_smul, add_zero]
    rw [cfc_exp_eq_exp (isHermitian_smul_real (cfc_isHermitian hA.isHermitian Real.log) (n : ℝ)),
      exp_smul_cfc_log hA (n : ℝ), matPow_natCast hA n]
  have hW : ((Finset.univ : Finset (Fin (n + 0) → Bool)).filter
      (fun w => (Finset.univ.filter (fun i => w i = true)).card = n)) = {fun _ => true} := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hcard
      have hfull : Finset.univ.filter (fun i : Fin (n + 0) => w i = true) = Finset.univ := by
        apply Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
        rw [hcard, Finset.card_fin]
        omega
      ext i
      have hi : i ∈ Finset.univ.filter (fun i : Fin (n + 0) => w i = true) := by
        rw [hfull]; exact Finset.mem_univ i
      exact (Finset.mem_filter.mp hi).2
    · rintro rfl
      simp
  have hprod : (List.ofFn (fun _ : Fin (n + 0) => if true then A else B)).prod = A ^ n := by
    simp [List.ofFn_const]
  rw [hlhs]
  unfold wordAvg
  dsimp only
  rw [hW, Finset.sum_singleton, hprod, Nat.add_zero, Nat.choose_self, Nat.cast_one, div_one]

theorem bmv_word_lower_n_zero {d : ℕ} {A B : Mat d} (hB : B.PosDef) (m : ℕ) :
    (cfc Real.exp (((0 : ℕ) : ℝ) • cfc Real.log A + (m : ℝ) • cfc Real.log B)).trace.re ≤
      (wordAvg 0 m A B).re := by
  open Matrix.Norms.L2Operator in
  have hlhs : cfc Real.exp (((0 : ℕ) : ℝ) • cfc Real.log A + (m : ℝ) • cfc Real.log B) = B ^ m := by
    simp only [Nat.cast_zero, zero_smul, zero_add]
    rw [cfc_exp_eq_exp (isHermitian_smul_real (cfc_isHermitian hB.isHermitian Real.log) (m : ℝ)),
      exp_smul_cfc_log hB (m : ℝ), matPow_natCast hB m]
  have hW : ((Finset.univ : Finset (Fin (0 + m) → Bool)).filter
      (fun w => (Finset.univ.filter (fun i => w i = true)).card = 0)) = {fun _ => false} := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    constructor
    · intro h
      ext i
      cases hw : w i
      · rfl
      · exact absurd hw (h trivial)
    · rintro rfl
      intro i _
      exact Bool.false_ne_true
  have hprod : (List.ofFn (fun _ : Fin (0 + m) => if false then A else B)).prod = B ^ m := by
    simp [List.ofFn_const]
  rw [hlhs]
  unfold wordAvg
  dsimp only
  rw [hW, Finset.sum_singleton, hprod, Nat.zero_add, Nat.choose_zero_right, Nat.cast_one, div_one]

theorem bmv_word_lower_m_one {d : ℕ} {A B : Mat d} (hA : A.PosDef) (hB : B.PosDef) (n : ℕ) :
    (cfc Real.exp ((n : ℝ) • cfc Real.log A + ((1 : ℕ) : ℝ) • cfc Real.log B)).trace.re ≤
      (wordAvg n 1 A B).re := by
  let W := (Finset.univ : Finset (Fin (n + 1) → Bool)).filter
    (fun w => (Finset.univ.filter (fun i => w i = true)).card = n)
  have hcard_false_one : ∀ w : Fin (n + 1) → Bool,
      (Finset.univ.filter (fun i : Fin (n + 1) => w i = true)).card = n →
      (Finset.univ.filter (fun i : Fin (n + 1) => w i = false)).card = 1 := by
    intro w hcard_t
    have htot := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (n + 1)))) (p := fun i => w i = true)
    have heq_f : Finset.univ.filter (fun i : Fin (n + 1) => ¬ w i = true) =
        Finset.univ.filter (fun i : Fin (n + 1) => w i = false) := by
      ext i; cases w i <;> simp
    rw [heq_f, hcard_t, Finset.card_fin] at htot
    omega
  have hword_trace : ∀ w ∈ W,
      (List.ofFn (fun i : Fin (n + 1) => if w i then A else B)).prod.trace = (A ^ n * B).trace := by
    intro w hw
    have hcard_f := hcard_false_one w (Finset.mem_filter.mp hw).2
    obtain ⟨k, hk_eq⟩ := Finset.card_eq_one.mp hcard_f
    have hwk : w k = false := by
      have hk_mem : k ∈ Finset.univ.filter (fun i : Fin (n + 1) => w i = false) := by
        rw [hk_eq]; exact Finset.mem_singleton_self k
      exact (Finset.mem_filter.mp hk_mem).2
    have hw_ne : ∀ i : Fin (n + 1), i ≠ k → w i = true := by
      intro i hik
      cases hi : w i with
      | true => rfl
      | false =>
        have hmem : i ∈ Finset.univ.filter (fun j : Fin (n + 1) => w j = false) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
        rw [hk_eq, Finset.mem_singleton] at hmem
        exact absurd hmem hik
    have hlist : List.ofFn (fun i : Fin (n + 1) => if w i then A else B) =
        List.replicate k.val A ++ (B :: List.replicate (n - k.val) A) := by
      refine List.ext_getElem ?_ ?_
      · simp; omega
      · intro i hi1 hi2
        have hi1' : i < n + 1 := by simpa only [List.length_ofFn] using hi1
        rw [List.getElem_ofFn]
        by_cases hlt : i < k.val
        · have hne : (⟨i, hi1'⟩ : Fin (n + 1)) ≠ k := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          rw [hw_ne _ hne, ite_eq_left rfl,
            List.getElem_append_left (by simp [hlt]), List.getElem_replicate]
        · by_cases heq : i = k.val
          · have hk' : (⟨i, hi1'⟩ : Fin (n + 1)) = k := Fin.ext heq
            rw [hk', hwk, ite_eq_right Bool.false_ne_true,
              List.getElem_append_right (by simp; omega)]
            simp [heq]
          · have hgt : k.val < i := by omega
            have hne : (⟨i, hi1'⟩ : Fin (n + 1)) ≠ k := fun h => by
              have := congrArg Fin.val h; dsimp at this; omega
            rw [hw_ne _ hne, ite_eq_left rfl,
              List.getElem_append_right (by simp; omega)]
            have hidx : i - (List.replicate k.val A).length = (i - k.val - 1) + 1 := by
              simp; omega
            simp only [hidx, List.getElem_cons_succ, List.getElem_replicate]
    rw [hlist, List.prod_append, List.prod_cons, List.prod_replicate, List.prod_replicate,
      ← Matrix.mul_assoc, Matrix.trace_mul_comm (A ^ k.val * B) (A ^ (n - k.val)),
      ← Matrix.mul_assoc, ← pow_add, show n - k.val + k.val = n by omega]
  have hW_card : W.card = Nat.choose (n + 1) n := by
    have hbij : W = Finset.univ.image (fun k : Fin (n + 1) => fun i : Fin (n + 1) => decide (i ≠ k)) := by
      ext w
      simp only [W, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hcard_t
        obtain ⟨k, hk_eq⟩ := Finset.card_eq_one.mp (hcard_false_one w hcard_t)
        refine ⟨k, ?_⟩
        ext i
        by_cases hik : i = k
        · subst hik
          have hk_mem : i ∈ Finset.univ.filter (fun j : Fin (n + 1) => w j = false) := by
            rw [hk_eq]; exact Finset.mem_singleton_self i
          rw [(Finset.mem_filter.mp hk_mem).2, decide_eq_false (not_not.mpr rfl)]
        · rw [decide_eq_true hik]
          cases hi : w i with
          | true => rfl
          | false =>
            have hmem : i ∈ Finset.univ.filter (fun j : Fin (n + 1) => w j = false) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
            rw [hk_eq, Finset.mem_singleton] at hmem
            exact absurd hmem hik
      · rintro ⟨k, rfl⟩
        have hflt : Finset.univ.filter (fun i : Fin (n + 1) => decide (i ≠ k) = true) =
            Finset.univ.erase k := by
          ext i; simp [Finset.mem_erase]
        rw [hflt, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin]
        omega
    rw [hbij, Finset.card_image_of_injective]
    · rw [Finset.card_fin, Nat.choose_succ_self_right]
    · intro k₁ k₂ heq
      have h1 := congrFun heq k₁
      by_contra hne
      simp [hne] at h1
  have havg : wordAvg n 1 A B = (A ^ n * B).trace := by
    unfold wordAvg
    change (∑ w ∈ W, (List.ofFn (fun i : Fin (n + 1) => if w i then A else B)).prod.trace) /
      ((Nat.choose (n + 1) n : ℕ) : ℂ) = (A ^ n * B).trace
    rw [Finset.sum_congr rfl hword_trace, Finset.sum_const, nsmul_eq_mul, hW_card]
    have hch : ((Nat.choose (n + 1) n : ℕ) : ℂ) ≠ 0 := by
      rw [Nat.choose_succ_self_right]
      exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    exact mul_div_cancel_left₀ _ hch
  rw [havg]
  have hgt := golden_thompson_matPow_left hA hB n 1 le_rfl
  dsimp only at hgt
  rw [Nat.cast_one, div_one, pow_one, matPow_natCast hA n] at hgt
  exact hgt

theorem bmv_word_lower_edge_cases {d : ℕ} (A B : Mat d) (hA : A.PosDef) (hB : B.PosDef)
    (n m : ℕ) (h : d = 0 ∨ n = 0 ∨ m = 0 ∨ m = 1) :
    let H : Mat d := (n : ℝ) • cfc Real.log A + (m : ℝ) • cfc Real.log B
    (cfc Real.exp H).trace.re ≤ (wordAvg n m A B).re := by
  rcases h with rfl | rfl | rfl | rfl
  · exact bmv_word_lower_d_zero A B n m
  · exact bmv_word_lower_n_zero hB m
  · exact bmv_word_lower_m_zero hA n
  · exact bmv_word_lower_m_one hA hB n

end Conjectures.QuantumProblems.BmvWordLower
end
