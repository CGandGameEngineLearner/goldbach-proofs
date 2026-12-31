import Mathlib

theorem rgo_invol (K : Type) [Field K] (h2 : (2 : K) ≠ 0) (n : ℕ) (P : Matrix (Fin n) (Fin n) K)
    (c : K) (hc : c ≠ 0) (hP : P * P = (c * c) • (1 : Matrix (Fin n) (Fin n) K)) :
    ∃ (Q Q' : Matrix (Fin n) (Fin n) K) (w : Fin n → ℕ), Q * Q' = 1 ∧ Q' * Q = 1 ∧
      (∀ i, w i = 0 ∨ w i = 1) ∧
      ∑ i, w i = Module.finrank K (LinearMap.range
        (Matrix.toLin' (c • (1 : Matrix (Fin n) (Fin n) K) - P))) ∧
      P * Q = Q * Matrix.diagonal (fun i => (-1) ^ w i * c) := by
  classical
  let m := Matrix.toLin' P
  have hmm : ∀ x, m (m x) = (c * c) • x := by
    intro x
    change P.mulVec (P.mulVec x) = _
    rw [Matrix.mulVec_mulVec, hP, Matrix.smul_mulVec, Matrix.one_mulVec]
  have h2c : 2 * c ≠ 0 := mul_ne_zero h2 hc
  let E1 : Submodule K (Fin n → K) := LinearMap.ker (m - c • LinearMap.id)
  let E2 : Submodule K (Fin n → K) := LinearMap.ker (m + c • LinearMap.id)
  have hE1 : ∀ x, x ∈ E1 ↔ m x = c • x := fun x => by
    change m x - c • x = 0 ↔ _
    exact sub_eq_zero
  have hE2 : ∀ x, x ∈ E2 ↔ m x = -(c • x) := fun x => by
    change m x + c • x = 0 ↔ _
    exact eq_neg_iff_add_eq_zero.symm
  have hcomp : IsCompl E1 E2 := by
    constructor
    · rw [Submodule.disjoint_def]
      intro x h1 h3
      have h4 : (2 * c) • x = 0 := by
        have h5 := ((hE1 x).1 h1).symm.trans ((hE2 x).1 h3)
        rw [mul_smul, two_smul]
        exact eq_neg_iff_add_eq_zero.1 h5
      exact (smul_eq_zero.1 h4).resolve_left h2c
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      refine Submodule.mem_sup.2 ⟨(2 * c)⁻¹ • (m x + c • x), ?_, (2 * c)⁻¹ • (c • x - m x), ?_, ?_⟩
      · rw [hE1, map_smul, map_add, hmm, map_smul]; module
      · rw [hE2, map_smul, map_sub, hmm, map_smul]; module
      · rw [← smul_add, show m x + c • x + (c • x - m x) = (2 * c) • x by
          rw [mul_smul, two_smul]; abel, smul_smul, inv_mul_cancel₀ h2c, one_smul]
  have hrange : LinearMap.range (Matrix.toLin' (c • (1 : Matrix (Fin n) (Fin n) K) - P)) = E2 := by
    have hap : ∀ x, Matrix.toLin' (c • (1 : Matrix (Fin n) (Fin n) K) - P) x = c • x - m x := by
      intro x
      rw [map_sub, map_smul, Matrix.toLin'_one]
      rfl
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      rw [hap, hE2, map_sub, hmm, map_smul, smul_sub, smul_smul, neg_sub]
    · intro hy
      refine ⟨(2 * c)⁻¹ • y, ?_⟩
      rw [hap, map_smul, (hE2 y).1 hy, smul_comm c, ← smul_sub, sub_neg_eq_add, ← two_smul K,
        smul_smul 2 c, smul_smul, inv_mul_cancel₀ h2c, one_smul]
  let b1 := Module.finBasis K E1
  let b2 := Module.finBasis K E2
  let bb := (b1.prod b2).map (Submodule.prodEquivOfIsCompl E1 E2 hcomp)
  have hcard : Fintype.card (Fin (Module.finrank K E1) ⊕ Fin (Module.finrank K E2)) =
      Fintype.card (Fin n) := by
    rw [← Module.finrank_eq_card_basis bb, Module.finrank_fin_fun, Fintype.card_fin]
  let g := Fintype.equivOfCardEq hcard
  let b := bb.reindex g
  let v : Fin (Module.finrank K E1) ⊕ Fin (Module.finrank K E2) → ℕ :=
    Sum.elim (fun _ => 0) (fun _ => 1)
  let w : Fin n → ℕ := fun i => v (g.symm i)
  have hbb : ∀ i, m (bb i) = ((-1) ^ v i * c) • bb i := by
    intro i
    rcases i with i | i
    · have h3 : bb (Sum.inl i) = (b1 i).val := by simp [bb]
      rw [h3]
      change _ = ((-1) ^ 0 * c) • _
      rw [pow_zero, one_mul]
      exact (hE1 _).1 (b1 i).2
    · have h3 : bb (Sum.inr i) = (b2 i).val := by simp [bb]
      rw [h3]
      change _ = ((-1) ^ 1 * c) • _
      rw [pow_one, neg_one_mul, neg_smul]
      exact (hE2 _).1 (b2 i).2
  have hb : ∀ i, m (b i) = ((-1) ^ w i * c) • b i := by
    intro i
    change m (bb.reindex g i) = _ • bb.reindex g i
    rw [Module.Basis.reindex_apply]
    exact hbb _
  refine ⟨(Pi.basisFun K (Fin n)).toMatrix b, b.toMatrix (Pi.basisFun K (Fin n)), w,
    Module.Basis.toMatrix_mul_toMatrix_flip _ _, Module.Basis.toMatrix_mul_toMatrix_flip _ _,
    ?_, ?_, ?_⟩
  · intro i
    change v (g.symm i) = 0 ∨ v (g.symm i) = 1
    rcases g.symm i with j | j
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rw [hrange]
    change ∑ i, v (g.symm i) = _
    rw [Equiv.sum_comp g.symm v, Fintype.sum_sum_type]
    simp [v]
  · ext j i
    rw [Matrix.mul_diagonal]
    have h3 := congrFun (hb i) j
    change ∑ l, P j l * b i l = b i j * _
    rw [mul_comm (b i j)]
    exact h3


theorem Conjectures.Liuxiv.V1ReflectionGaugeOrder : (∀ (K : Type) [Field K], (2 : K) ≠ 0 →
  ∀ (n D : ℕ) (d : Polynomial K) (M : Matrix (Fin n) (Fin n) (Polynomial K)),
    let X : Polynomial K := Polynomial.X
    let σ := fun p : Polynomial K => p.comp (-X)
    let atZero := fun p : Polynomial K => p.eval 0
    let e := Module.finrank K (LinearMap.range
      (Matrix.toLin' (atZero d • (1 : Matrix (Fin n) (Fin n) K) - M.map atZero)))
    let sol := fun B : Matrix (Fin n) (Fin n) (Polynomial K) => M * B.map σ = d • B
    atZero d ≠ 0 → d.natDegree ≤ D → (∀ i j, (M i j).natDegree ≤ D) →
    M * M.map σ = (d * σ d) • (1 : Matrix (Fin n) (Fin n) (Polynomial K)) →
    (∀ B, sol B → X ^ e ∣ B.det) ∧
    ∃ B, sol B ∧ (∀ i j, (B i j).natDegree ≤ 2 * D + 1) ∧
      ¬ X ^ (e + 1) ∣ B.det) := by
  intro K _ h2 n D d M X σ atZero e sol hd0 hdD hMD hM
  classical
  let S : Matrix (Fin n) (Fin n) (Polynomial K) →+* Matrix (Fin n) (Fin n) (Polynomial K) :=
    (Polynomial.compRingHom (-Polynomial.X)).mapMatrix
  let V0 : Matrix (Fin n) (Fin n) (Polynomial K) →+* Matrix (Fin n) (Fin n) K :=
    (Polynomial.evalRingHom 0).mapMatrix
  let L : Matrix (Fin n) (Fin n) K →+* Matrix (Fin n) (Fin n) (Polynomial K) :=
    (Polynomial.C : K →+* Polynomial K).mapMatrix
  have hS : ∀ A, A.map σ = S A := fun _ => rfl
  have hσσ : ∀ p, σ (σ p) = p := by
    intro p
    change (p.comp (-Polynomial.X)).comp (-Polynomial.X) = p
    rw [Polynomial.comp_assoc]
    simp
  have hσ0 : ∀ p, (σ p).eval 0 = p.eval 0 := by
    intro p
    change (p.comp (-Polynomial.X)).eval 0 = _
    rw [Polynomial.eval_comp]
    simp
  have hSS : ∀ A, S (S A) = A := fun A => Matrix.ext fun i j => hσσ (A i j)
  have hVS : ∀ A, V0 (S A) = V0 A := fun A => Matrix.ext fun i j => hσ0 (A i j)
  have hVL : ∀ A, V0 (L A) = A := fun A => Matrix.ext fun i j => Polynomial.eval_C
  have hSL : ∀ A, S (L A) = L A := fun A => Matrix.ext fun i j => Polynomial.C_comp
  have hVs : ∀ (p : Polynomial K) A, V0 (p • A) = p.eval 0 • V0 A :=
    fun p A => Matrix.ext fun i j => Polynomial.eval_mul
  have hSs : ∀ (p : Polynomial K) A, S (p • A) = σ p • S A :=
    fun p A => Matrix.ext fun i j => Polynomial.mul_comp _ _ _
  have hdetV : ∀ A, (V0 A).det = A.det.eval 0 := fun A =>
    (RingHom.map_det (Polynomial.evalRingHom 0) A).symm
  let c := d.eval 0
  have hc : c ≠ 0 := hd0
  rw [hS] at hM
  have hP : V0 M * V0 M = (c * c) • (1 : Matrix (Fin n) (Fin n) K) := by
    have h := congrArg V0 hM
    rw [map_mul, hVS, hVs, map_one, Polynomial.eval_mul, hσ0] at h
    exact h
  obtain ⟨Q, Q', w, hQQ', hQ'Q, hw, hsum, hPQ⟩ := rgo_invol K h2 n (V0 M) c hc hP
  have hsum' : ∑ i, w i = e := hsum
  have hdX : (Matrix.diagonal (fun i => (Polynomial.X : Polynomial K) ^ w i)).det =
      Polynomial.X ^ e := by
    rw [Matrix.det_diagonal, Finset.prod_pow_eq_pow_sum, hsum']
  constructor
  · intro B hB
    have hB' : M * S B = d • B := hB
    have hB0 : V0 M * V0 B = c • V0 B := by
      have h := congrArg V0 hB'
      rwa [map_mul, hVS, hVs] at h
    have hQM : Q' * V0 M = Matrix.diagonal (fun i => (-1) ^ w i * c) * Q' := by
      calc Q' * V0 M = Q' * (V0 M * Q) * Q' := by
            rw [mul_assoc, mul_assoc, hQQ', mul_one]
        _ = _ := by rw [hPQ, ← mul_assoc, hQ'Q, one_mul]
    let N := L Q' * B
    have hN0 : ∀ i j, w i = 1 → (N i j).eval 0 = 0 := by
      intro i j hi
      have h1 : Matrix.diagonal (fun i => (-1) ^ w i * c) * V0 N = c • V0 N := by
        change _ * V0 (L Q' * B) = c • V0 (L Q' * B)
        rw [map_mul, hVL, ← mul_assoc, ← hQM, mul_assoc, hB0, Matrix.mul_smul]
      have h3 := congrFun (congrFun h1 i) j
      rw [Matrix.diagonal_mul, hi, Matrix.smul_apply, smul_eq_mul, pow_one] at h3
      have h4 : (2 * c) * V0 N i j = 0 := by linear_combination -h3
      exact (mul_eq_zero.1 h4).resolve_left (mul_ne_zero h2 hc)
    have hdiv : ∀ i j, ∃ q, N i j = Polynomial.X ^ w i * q := by
      intro i j
      rcases hw i with hi | hi
      · exact ⟨N i j, by rw [hi, pow_zero, one_mul]⟩
      · rw [hi, pow_one]
        apply Polynomial.X_dvd_iff.2
        rw [Polynomial.coeff_zero_eq_eval_zero]
        exact hN0 i j hi
    choose N' hN' using hdiv
    have h5 : N = Matrix.diagonal (fun i => Polynomial.X ^ w i) * Matrix.of N' := by
      ext1 i j
      rw [Matrix.diagonal_mul]
      exact hN' i j
    have h6 : B = L Q * N := by
      change B = L Q * (L Q' * B)
      rw [← mul_assoc, ← map_mul, hQQ', map_one, one_mul]
    rw [h6, h5, Matrix.det_mul, Matrix.det_mul, hdX]
    exact (dvd_mul_right _ _).mul_left _
  · let J := Matrix.diagonal (fun i => (Polynomial.X : Polynomial K) ^ w i)
    let I := Matrix.diagonal (fun i => (-1 : K) ^ w i)
    let C' := L Q * J
    let Z := σ d • L Q + M * L Q * L I
    have hSJ : S J = L I * J := by
      ext1 i j
      change σ (J i j) = (L I * J) i j
      have hLI : L I = Matrix.diagonal (fun i => (-1 : Polynomial K) ^ w i) := by
        change (Matrix.diagonal _).map Polynomial.C = _
        rw [Matrix.diagonal_map Polynomial.C_0]
        congr 1
        funext i
        simp
      rw [hLI, Matrix.diagonal_mul_diagonal]
      by_cases hij : i = j
      · subst hij
        change σ (Matrix.diagonal _ i i) = _
        rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, ← mul_pow, neg_one_mul]
        change (Polynomial.X ^ w i).comp (-Polynomial.X) = _
        rw [Polynomial.X_pow_comp]
      · change σ (Matrix.diagonal _ i j) = _
        rw [Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ hij]
        exact Polynomial.zero_comp
    have hSC : S C' = L Q * L I * J := by
      change S (L Q * J) = _
      rw [map_mul, hSL, hSJ, mul_assoc]
    have hBZ : σ d • C' + M * S C' = Z * J := by
      rw [hSC]
      change σ d • (L Q * J) + _ = (σ d • L Q + M * L Q * L I) * J
      rw [add_mul, Matrix.smul_mul, mul_assoc M (L Q), mul_assoc M]
    refine ⟨σ d • C' + M * S C', ?_, ?_, ?_⟩
    · change M * S (σ d • C' + M * S C') = d • (σ d • C' + M * S C')
      rw [map_add, hSs, hσσ, map_mul S M (S C'), hSS, mul_add, ← mul_assoc, hM, Matrix.mul_smul,
        Matrix.smul_mul, one_mul, smul_add, smul_smul, add_comm]
    · have hσdeg : ∀ p, (σ p).natDegree = p.natDegree := by
        intro p
        change (p.comp (-Polynomial.X)).natDegree = _
        rw [Polynomial.natDegree_comp, Polynomial.natDegree_neg, Polynomial.natDegree_X, mul_one]
      have hC' : ∀ i j, (C' i j).natDegree ≤ 1 := by
        intro i j
        have h : C' i j = Polynomial.C (Q i j) * Polynomial.X ^ w j := Matrix.mul_diagonal _ _ _ _
        rw [h]
        change (Polynomial.C (Q i j) * Polynomial.X ^ w j).natDegree ≤ 1
        refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
        rcases hw j with h | h <;> omega
      intro i j
      change (σ d * C' i j + ∑ l, M i l * σ (C' l j)).natDegree ≤ 2 * D + 1
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · refine Polynomial.natDegree_mul_le.trans ?_
        rw [hσdeg]
        have := hC' i j
        omega
      · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun l _ => ?_
        refine Polynomial.natDegree_mul_le.trans ?_
        rw [hσdeg]
        have := hC' l j
        have := hMD i l
        omega
    · rw [hBZ, Matrix.det_mul, hdX, pow_succ, mul_comm Z.det]
      intro hdvd
      have h7 := (mul_dvd_mul_iff_left (pow_ne_zero e Polynomial.X_ne_zero)).1 hdvd
      have h8 : Z.det.eval 0 = 0 := by
        rw [← Polynomial.coeff_zero_eq_eval_zero]
        exact Polynomial.X_dvd_iff.1 h7
      have hII : ∀ i, (-1 : K) ^ w i * c * (-1) ^ w i = c := by
        intro i
        rcases hw i with h | h <;> rw [h] <;> ring
      have h9 : V0 Z = (2 * c) • Q := by
        change V0 (σ d • L Q + M * L Q * L I) = _
        rw [map_add, hVs, hσ0, hVL, map_mul, map_mul, hVL, hVL, hPQ, mul_assoc]
        change c • Q + Q * (_ * Matrix.diagonal _) = _
        rw [Matrix.diagonal_mul_diagonal]
        simp only [hII]
        rw [← Matrix.smul_one_eq_diagonal, Matrix.mul_smul, mul_one, ← two_smul K, smul_smul]
      rw [← hdetV, h9, Matrix.det_smul] at h8
      have h10 : Q.det * Q'.det = 1 := by rw [← Matrix.det_mul, hQQ', Matrix.det_one]
      have h11 : Q.det ≠ 0 := left_ne_zero_of_mul_eq_one h10
      exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero h2 hc)) h11 h8
