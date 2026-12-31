import Mathlib

theorem Conjectures.LanglandsBridges.BridgeEffectiveJordanReflection : (by
  classical
  exact
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k]
      (G H D : Type) [Group G] [Group H] [Group D] [Finite D]
      (p : G →* H) (d : G →* D) (m n : ℕ)
      (A : G →* (Matrix (Fin m) (Fin m) k)ˣ)
      (B : H →* (Matrix (Fin n) (Fin n) k)ˣ)
      (P : Fin n → Fin n → MvPolynomial (Bool × Fin m × Fin m) k)
      (Q : Fin m → Fin m → MvPolynomial (Bool × Fin n × Fin n) k),
      (∀ x ∈ d.ker, ∀ i j, (B (p x)).val i j = MvPolynomial.eval
        (fun z => (A (if z.1 then x else x⁻¹)).val z.2.1 z.2.2) (P i j)) →
      (∀ x ∈ d.ker, ∀ i j, (A x).val i j = MvPolynomial.eval
        (fun z => (B (p (if z.1 then x else x⁻¹))).val z.2.1 z.2.2) (Q i j)) →
      ∀ g : G, (Module.End.IsSemisimple (A g).val.toLin' ↔
        Module.End.IsSemisimple (B (p g)).val.toLin')) := by
  classical
  intro k _ _ _ G H D _ _ _ _ p d m n A B P Q hB hA g
  have ss : ∀ (m n : ℕ) (gA : (Matrix (Fin m) (Fin m) k)ˣ) (gB : (Matrix (Fin n) (Fin n) k)ˣ) (P : Fin n → Fin n → MvPolynomial (Bool × Fin m × Fin m) k),
      (∀ (N : ℕ) i j, (gB ^ N).val i j = MvPolynomial.eval (fun s => (if s.1 then gA ^ N else (gA ^ N)⁻¹).val s.2.1 s.2.2) (P i j)) →
      Module.End.IsSemisimple gA.val.toLin' → Module.End.IsSemisimple gB.val.toLin' := by
    intro m n gA gB P hP hA
    have hPU : ∀ (U : Subalgebra k (ℕ → k)) (x : ℕ → Bool × Fin m × Fin m → k), (∀ s, (fun N => x N s) ∈ U) →
        ∀ Q : MvPolynomial (Bool × Fin m × Fin m) k, (fun N => MvPolynomial.eval (x N) Q) ∈ U := by
      intro U x hx Q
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
        convert U.mul_mem hp (hx s) using 1
        funext r
        rw [map_mul, MvPolynomial.eval_X]
        rfl
    have hent : ∀ (U : Subalgebra k (ℕ → k)),
        (∀ i j, (fun N : ℕ => (gA.val ^ N) i j) ∈ U) → (∀ i j, (fun N : ℕ => (gA⁻¹.val ^ N) i j) ∈ U) →
        ∀ i j, (fun N : ℕ => (gB.val ^ N) i j) ∈ U := by
      intro U h1 h2 i j
      have h := hPU U (fun N s => (if s.1 then gA ^ N else (gA ^ N)⁻¹).val s.2.1 s.2.2) (by
        rintro ⟨c, a, b⟩
        cases c with
        | true => exact h1 a b
        | false =>
          convert h2 a b using 1
          funext N
          change ((gA ^ N)⁻¹).val a b = _
          rw [← inv_pow, Units.val_pow_eq_pow_val]) (P i j)
      convert h using 1
      funext N
      rw [← hP, Units.val_pow_eq_pow_val]
    let A := gA.val
    let B := gB.val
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
    have hne : ∀ a ∈ T0, a ≠ 0 := by
      rintro a ha rfl
      have h1 := (Polynomial.mem_roots hA0).1 (Multiset.mem_toFinset.1 ha)
      have h2 : A.charpoly.eval 0 = 0 := h1.dvd (Matrix.minpoly_dvd_charpoly A)
      rw [Matrix.eval_charpoly, map_zero, zero_sub] at h2
      exact ((Matrix.isUnit_iff_isUnit_det _).1 (gA.isUnit.neg)).ne_zero h2
    let Λ := fun a => Polynomial.aeval A (Lagrange.basis T0 id a)
    have hself : ∀ b ∈ T0, Polynomial.eval b (Lagrange.basis T0 id b) = 1 := fun b hb =>
      Lagrange.eval_basis_self (v := id) (Set.injOn_id _) hb
    have hoth : ∀ a b, a ≠ b → b ∈ T0 → Polynomial.eval b (Lagrange.basis T0 id a) = 0 := fun a b hab hb =>
      Lagrange.eval_basis_of_ne (v := id) hab hb
    have hAr : ∀ r : ℕ, A ^ r = ∑ a ∈ T0, a ^ r • Λ a := by
      intro r
      have h := hT0 (Polynomial.X ^ r - ∑ a ∈ T0, a ^ r • Lagrange.basis T0 id a) (by
        intro b hb
        rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_finsetSum,
          Finset.sum_eq_single b]
        · rw [Polynomial.eval_smul, hself b hb, smul_eq_mul, mul_one, sub_self]
        · intro a ha hab
          rw [Polynomial.eval_smul, hoth a b hab hb, smul_zero]
        · exact fun h => absurd hb h)
      rw [map_sub, map_pow, Polynomial.aeval_X, map_sum, sub_eq_zero] at h
      rw [h]
      exact Finset.sum_congr rfl fun a _ => map_smul _ _ _
    have hAi : ∀ r : ℕ, gA⁻¹.val ^ r = ∑ a ∈ T0, (a⁻¹) ^ r • Λ a := by
      intro r
      have h := hT0 ((∑ a ∈ T0, (a⁻¹) ^ r • Lagrange.basis T0 id a) * Polynomial.X ^ r - 1) (by
        intro b hb
        rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
          Polynomial.eval_finsetSum, Finset.sum_eq_single b]
        · rw [Polynomial.eval_smul, hself b hb, smul_eq_mul, mul_one, ← mul_pow, inv_mul_cancel₀ (hne b hb), one_pow, sub_self]
        · intro a ha hab
          rw [Polynomial.eval_smul, hoth a b hab hb, smul_zero]
        · exact fun h => absurd hb h)
      rw [map_sub, map_mul, map_pow, Polynomial.aeval_X, map_sum, map_one, sub_eq_zero] at h
      have h2 : (∑ a ∈ T0, (a⁻¹) ^ r • Λ a) * A ^ r = 1 := by
        rw [← h]
        congr 1
        exact Finset.sum_congr rfl fun a _ => (map_smul _ _ _).symm
      have h3 : A ^ r * gA⁻¹.val ^ r = 1 := by
        change gA.val ^ r * _ = 1
        rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, inv_pow, Units.mul_inv]
      exact (left_inv_eq_right_inv h2 h3).symm
    let φ : k →* (ℕ → k) :=
      { toFun := fun a r => a ^ r
        map_one' := funext fun r => one_pow r
        map_mul' := fun a b => funext fun r => mul_pow a b r }
    let U := Algebra.adjoin k (Set.range φ)
    have hφ : ∀ a, φ a ∈ U := fun a => Algebra.subset_adjoin ⟨a, rfl⟩
    have hBU : ∀ i j, ∃ c : k →₀ k, ∀ r, (B ^ r) i j = c.sum fun a x => x * a ^ r := by
      intro i j
      have h : (fun r => (B ^ r) i j) ∈ U := by
        refine hent U ?_ ?_ i j
        · intro i j
          have : (fun r => (A ^ r) i j) = ∑ a ∈ T0, (Λ a) i j • φ a := by
            funext r
            rw [hAr r, Matrix.sum_apply, Finset.sum_apply]
            exact Finset.sum_congr rfl fun a _ => mul_comm _ _
          change (fun r => (A ^ r) i j) ∈ U
          rw [this]
          exact U.sum_mem fun a _ => U.smul_mem (hφ a) _
        · intro i j
          have : (fun r => (gA⁻¹.val ^ r) i j) = ∑ a ∈ T0, (Λ a) i j • φ (a⁻¹) := by
            funext r
            rw [hAi r, Matrix.sum_apply, Finset.sum_apply]
            exact Finset.sum_congr rfl fun a _ => mul_comm _ _
          rw [this]
          exact U.sum_mem fun a _ => U.smul_mem (hφ _) _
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
    refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero hsq ?_
    refine (minpoly.dvd_iff).1 ?_
    rw [Matrix.minpoly_toLin']
    exact hd
  have root : ∀ (N m : ℕ) (gA : (Matrix (Fin N) (Fin N) k)ˣ), m ≠ 0 → Module.End.IsSemisimple (gA ^ m).val.toLin' → Module.End.IsSemisimple gA.val.toLin' := by
    intro N m gA hm hss
    let f : Module.End k (Fin N → k) := gA.val.toLin'
    have hfm : (gA ^ m).val.toLin' = f ^ m := by
      rw [Units.val_pow_eq_pow_val, Matrix.toLin'_pow]
    have hwm : (f ^ m).IsSemisimple := by
      rw [← hfm]
      exact hss
    have hinjw : Function.Injective (f ^ m) := by
      rw [← hfm]
      intro x y hxy
      have h1 : ∀ z, (gA ^ m)⁻¹.val.mulVec ((gA ^ m).val.toLin' z) = z := by
        intro z
        rw [Matrix.toLin'_apply, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
      rw [← h1 x, hxy, h1]
    change f.IsSemisimple
    let q := minpoly k (f ^ m)
    have hgs : q.Separable := PerfectField.separable_iff_squarefree.2 hwm.minpoly_squarefree
    have hg0 : q.coeff 0 ≠ 0 := by
      intro h0
      have h1 : (f ^ m).HasEigenvalue 0 := by
        rw [Module.End.hasEigenvalue_iff_isRoot, Polynomial.IsRoot.def, ← Polynomial.coeff_zero_eq_eval_zero]
        exact h0
      obtain ⟨x, hx⟩ := h1.exists_hasEigenvector
      refine hx.2 (hinjw ?_)
      rw [hx.apply_eq_smul, zero_smul, map_zero]
    have hsep : (Polynomial.expand k m q).Separable := by
      have h1 : IsCoprime (Polynomial.expand k m q) (Polynomial.expand k m (Polynomial.derivative q)) :=
        IsCoprime.map hgs (Polynomial.expand k m).toRingHom
      have h2 : IsCoprime (Polynomial.expand k m q) (Polynomial.X ^ (m - 1)) := by
        refine IsCoprime.pow_right (IsCoprime.symm ?_)
        refine (Polynomial.irreducible_X.coprime_iff_not_dvd).2 fun h => hg0 ?_
        have h3 := Polynomial.X_dvd_iff.1 h
        rwa [Polynomial.coeff_expand (Nat.pos_of_ne_zero hm), if_pos (dvd_zero m), Nat.zero_div] at h3
      have h3 : IsUnit ((m : Polynomial k)) := by
        rw [← Polynomial.C_eq_natCast]
        exact Polynomial.isUnit_C.2 (isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2 hm))
      change IsCoprime _ _
      rw [Polynomial.derivative_expand]
      obtain ⟨v, hv⟩ := h3.exists_left_inv
      exact h1.mul_right (IsCoprime.mul_right ⟨0, v, by rw [zero_mul, zero_add, hv]⟩ h2)
    refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero hsep.squarefree ?_
    rw [Polynomial.expand_aeval]
    exact minpoly.aeval _ _
  have hpow : ∀ (N m : ℕ) (gA : (Matrix (Fin N) (Fin N) k)ˣ), Module.End.IsSemisimple gA.val.toLin' → Module.End.IsSemisimple (gA ^ m).val.toLin' := by
    intro N m gA h
    rw [Units.val_pow_eq_pow_val, Matrix.toLin'_pow]
    exact h.pow m
  have hK : Nat.card D ≠ 0 := Nat.card_pos.ne'
  have hker : ∀ N : ℕ, (g ^ Nat.card D) ^ N ∈ d.ker := by
    intro N
    change d _ = 1
    rw [map_pow, map_pow, pow_card_eq_one', one_pow]
  constructor
  · intro h
    refine root n (Nat.card D) (B (p g)) hK ?_
    refine ss m n (A g ^ Nat.card D) (B (p g) ^ Nat.card D) P (fun N i j => ?_) (hpow m _ _ h)
    have h1 := hB _ (hker N) i j
    rw [map_pow p, map_pow p, map_pow B, map_pow B] at h1
    rw [h1]
    congr 2
    funext z
    rcases z with ⟨c, z⟩
    cases c
    · change (A ((g ^ Nat.card D) ^ N)⁻¹).val _ _ = ((A g ^ Nat.card D) ^ N)⁻¹.val _ _
      rw [map_inv, map_pow, map_pow]
    · change (A ((g ^ Nat.card D) ^ N)).val _ _ = ((A g ^ Nat.card D) ^ N).val _ _
      rw [map_pow, map_pow]
  · intro h
    refine root m (Nat.card D) (A g) hK ?_
    refine ss n m (B (p g) ^ Nat.card D) (A g ^ Nat.card D) Q (fun N i j => ?_) (hpow n _ _ h)
    have h1 := hA _ (hker N) i j
    rw [map_pow A, map_pow A] at h1
    rw [h1]
    congr 2
    funext z
    rcases z with ⟨c, z⟩
    cases c
    · change (B (p ((g ^ Nat.card D) ^ N)⁻¹)).val _ _ = ((B (p g) ^ Nat.card D) ^ N)⁻¹.val _ _
      rw [map_inv, map_inv, map_pow, map_pow, map_pow, map_pow]
    · change (B (p ((g ^ Nat.card D) ^ N))).val _ _ = ((B (p g) ^ Nat.card D) ^ N).val _ _
      rw [map_pow, map_pow, map_pow, map_pow]
