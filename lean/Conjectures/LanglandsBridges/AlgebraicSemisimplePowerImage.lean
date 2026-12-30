import Mathlib

theorem Conjectures.LanglandsBridges.AlgebraicSemisimplePowerImage : (by
  classical
  exact
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (m n : ℕ)
      (A : Matrix (Fin m) (Fin m) k) (B : Matrix (Fin n) (Fin n) k)
      (P : Fin n → Fin n → MvPolynomial (Fin m × Fin m) k),
      Module.End.IsSemisimple A.toLin' →
      (∀ (r : ℕ) i j, (B ^ r) i j = MvPolynomial.eval
        (fun s => (A ^ r) s.1 s.2) (P i j)) →
      ∃ T : Finset k, minpoly k B ∣ (∏ a ∈ T, (Polynomial.X - Polynomial.C a)) ∧
        Module.End.IsSemisimple B.toLin') := by
  classical
  intro k _ _ _ m n A B P hA hB
  have hmA : Squarefree (minpoly k A) := by
    rw [← Matrix.minpoly_toLin']
    exact hA.minpoly_squarefree
  have hA0 : minpoly k A ≠ 0 := hmA.ne_zero
  let T0 := (minpoly k A).roots.toFinset
  have hT0 : ∀ p : Polynomial k, (∀ a ∈ T0, p.eval a = 0) → Polynomial.aeval A p = 0 := by
    intro p hp
    by_cases hp0 : p = 0
    · rw [hp0, map_zero]
    refine (minpoly.dvd_iff).1 ((IsAlgClosed.splits _).dvd_of_roots_le_roots hA0 ?_)
    rw [Multiset.le_iff_subset (Polynomial.nodup_roots (PerfectField.separable_iff_squarefree.2 hmA))]
    intro a ha
    exact (Polynomial.mem_roots hp0).2 (hp a (Multiset.mem_toFinset.2 ha))
  have hAr : ∀ r : ℕ, A ^ r = ∑ a ∈ T0, a ^ r • Polynomial.aeval A (Lagrange.basis T0 id a) := by
    intro r
    have h := hT0 (Polynomial.X ^ r - ∑ a ∈ T0, a ^ r • Lagrange.basis T0 id a) (by
      intro b hb
      rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_finsetSum,
        Finset.sum_eq_single b]
      · have e : Polynomial.eval b (Lagrange.basis T0 id b) = 1 := Lagrange.eval_basis_self (v := id) (Set.injOn_id _) hb
        rw [Polynomial.eval_smul, e, smul_eq_mul, mul_one, sub_self]
      · intro a ha hab
        have e : Polynomial.eval b (Lagrange.basis T0 id a) = 0 := Lagrange.eval_basis_of_ne (v := id) hab hb
        rw [Polynomial.eval_smul, e, smul_zero]
      · exact fun h => absurd hb h)
    rw [map_sub, map_pow, Polynomial.aeval_X, map_sum, sub_eq_zero] at h
    rw [h]
    exact Finset.sum_congr rfl fun a _ => map_smul _ _ _
  let φ : k →* (ℕ → k) :=
    { toFun := fun a r => a ^ r
      map_one' := funext fun r => one_pow r
      map_mul' := fun a b => funext fun r => mul_pow a b r }
  let U := Algebra.adjoin k (Set.range φ)
  have hφ : ∀ a, φ a ∈ U := fun a => Algebra.subset_adjoin ⟨a, rfl⟩
  have hAU : ∀ i j, (fun r => (A ^ r) i j) ∈ U := by
    intro i j
    have : (fun r => (A ^ r) i j) = ∑ a ∈ T0, (Polynomial.aeval A (Lagrange.basis T0 id a)) i j • φ a := by
      funext r
      rw [hAr r, Matrix.sum_apply, Finset.sum_apply]
      exact Finset.sum_congr rfl fun a _ => mul_comm _ _
    rw [this]
    exact U.sum_mem fun a _ => U.smul_mem (hφ a) _
  have hPU : ∀ Q : MvPolynomial (Fin m × Fin m) k,
      (fun r => MvPolynomial.eval (fun s : Fin m × Fin m => (A ^ r) s.1 s.2) Q) ∈ U := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C a =>
      convert U.algebraMap_mem a using 1
      funext r
      exact MvPolynomial.eval_C a
    | add p q hp hq =>
      convert U.add_mem hp hq using 1
      funext r
      exact map_add _ _ _
    | mul_X p s hp =>
      convert U.mul_mem hp (hAU s.1 s.2) using 1
      funext r
      rw [map_mul, MvPolynomial.eval_X]
      rfl
  have hBU : ∀ i j, ∃ c : k →₀ k, ∀ r, (B ^ r) i j = c.sum fun a x => x * a ^ r := by
    intro i j
    have h : (fun r => (B ^ r) i j) ∈ U := by
      convert hPU (P i j) using 1
      funext r
      exact hB r i j
    have h2 : (fun r => (B ^ r) i j) ∈ Submodule.span k (Set.range φ) := by
      have h3 : (fun r => (B ^ r) i j) ∈ Subalgebra.toSubmodule U := h
      rw [Algebra.adjoin_eq_span, ← MonoidHom.coe_mrange, Submonoid.closure_eq] at h3
      exact h3
    obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 h2
    refine ⟨c, fun r => ?_⟩
    have := congrFun hc r
    rw [← this, Finsupp.sum, Finset.sum_apply]
    rfl
  choose c hc using hBU
  let T : Finset k := Finset.univ.biUnion fun i => Finset.univ.biUnion fun j => (c i j).support
  let p : Polynomial k := ∏ a ∈ T, (Polynomial.X - Polynomial.C a)
  have hp : ∀ a ∈ T, p.eval a = 0 := by
    intro a ha
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero ha (by simp)
  have hpB : Polynomial.aeval B p = 0 := by
    refine Matrix.ext fun i j => ?_
    rw [Polynomial.aeval_eq_sum_range, Matrix.sum_apply]
    have : ∀ r ∈ Finset.range (p.natDegree + 1), (p.coeff r • B ^ r) i j =
        ∑ a ∈ (c i j).support, c i j a * (p.coeff r * a ^ r) := by
      intro r _
      rw [Matrix.smul_apply, hc, Finsupp.sum, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => mul_left_comm _ _ _
    rw [Finset.sum_congr rfl this, Finset.sum_comm]
    refine Finset.sum_eq_zero fun a ha => ?_
    rw [← Finset.mul_sum, ← Polynomial.eval_eq_sum_range, hp a, mul_zero]
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, ha⟩⟩
  have hd : minpoly k B ∣ p := minpoly.dvd _ _ hpB
  have hsq : Squarefree p := (Polynomial.separable_prod_X_sub_C_iff'.2 (fun _ _ _ _ h => h)).squarefree
  refine ⟨T, hd, ?_⟩
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero hsq ?_
  refine (minpoly.dvd_iff).1 ?_
  rw [Matrix.minpoly_toLin']
  exact hd
