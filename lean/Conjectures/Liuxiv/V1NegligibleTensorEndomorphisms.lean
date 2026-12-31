import Mathlib

theorem Conjectures.Liuxiv.V1NegligibleTensorEndomorphisms : (∀ (k G : Type) [Field k] [IsAlgClosed k] [Group G] (n : ℕ)
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) k),
  let M := Matrix (Fin n) (Fin n) k
  let equiv := fun A : M => ∀ g, A * (ρ g).val = (ρ g).val * A
  let neg := fun A : M => ∀ B, equiv B → (A * B).trace = 0
  (∀ A, equiv A → neg A →
    ∀ (m : ℕ) (σ : G →* Matrix.GeneralLinearGroup (Fin m) k)
      (C : Matrix (Fin m) (Fin m) k), (∀ g, C * (σ g).val = (σ g).val * C) →
      let T := fun g => Matrix.kronecker (ρ g).val (σ g).val
      ∀ D : Matrix (Fin n × Fin m) (Fin n × Fin m) k,
        (∀ g, D * T g = T g * D) → (Matrix.kronecker A C * D).trace = 0) ∧
  ((∀ E, equiv E → E * E = E → E = 0 ∨ E = 1) →
    ∀ A, equiv A → (neg A ↔ (n : k) = 0 ∨ A.det = 0))) := by
  intro k G _ _ _ n ρ M equiv neg
  classical
  constructor
  · intro A hA hneg m σ C hC T D hD
    have hk : ∀ (P Q : Matrix (Fin n) (Fin n) k) (R S : Matrix (Fin m) (Fin m) k),
        Matrix.kronecker (P * Q) (R * S) = Matrix.kronecker P R * Matrix.kronecker Q S :=
      fun P Q R S => Matrix.mul_kronecker_mul P Q R S
    let D' := Matrix.kronecker (1 : Matrix (Fin n) (Fin n) k) C * D
    let B : M := Matrix.of fun j i => ∑ a, D' (j, a) (i, a)
    have hB : ∀ X : M, (X * B).trace =
        (Matrix.kronecker X (1 : Matrix (Fin m) (Fin m) k) * D').trace := by
      intro X
      have h1 : ∀ (i : Fin n) (a : Fin m),
          (Matrix.kronecker X (1 : Matrix (Fin m) (Fin m) k) * D') (i, a) (i, a) =
            ∑ j, X i j * D' (j, a) (i, a) := by
        intro i a
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.sum_eq_single a]
        · change X i j * (1 : Matrix (Fin m) (Fin m) k) a a * _ = _
          rw [Matrix.one_apply_eq, mul_one]
        · intro b _ hb
          change X i j * (1 : Matrix (Fin m) (Fin m) k) a b * _ = _
          rw [Matrix.one_apply_ne hb.symm, mul_zero, zero_mul]
        · intro h; exact absurd (Finset.mem_univ a) h
      change ∑ i, (X * B) i i = ∑ z : Fin n × Fin m, _
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro i _
      rw [Matrix.mul_apply]
      change ∑ j, X i j * ∑ a, D' (j, a) (i, a) = _
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      exact (h1 i a).symm
    have hD' : ∀ g, D' * T g = T g * D' := by
      intro g
      have h1 : Matrix.kronecker (1 : Matrix (Fin n) (Fin n) k) C * T g =
          T g * Matrix.kronecker (1 : Matrix (Fin n) (Fin n) k) C := by
        change Matrix.kronecker _ C * Matrix.kronecker _ _ = Matrix.kronecker _ _ * _
        rw [← hk, ← hk, hC, one_mul, mul_one]
      change Matrix.kronecker 1 C * D * T g = T g * (Matrix.kronecker 1 C * D)
      rw [mul_assoc, hD, ← mul_assoc, h1, mul_assoc]
    have hBe : equiv B := by
      intro g
      refine Matrix.ext_iff_trace_mul_left.2 fun X => ?_
      have hs : (σ g).val * (σ g)⁻¹.val = 1 := by rw [← Units.val_mul, mul_inv_cancel]; rfl
      have hs' : (σ g)⁻¹.val * (σ g).val = 1 := by rw [← Units.val_mul, inv_mul_cancel]; rfl
      have h1 : (X * (B * (ρ g).val)).trace = (((ρ g).val * X) * B).trace := by
        rw [← mul_assoc, Matrix.trace_mul_comm, mul_assoc]
      rw [h1, ← mul_assoc, hB, hB, ← hs, hk]
      change (T g * _ * D').trace = _
      rw [mul_assoc, Matrix.trace_mul_comm, mul_assoc, hD', ← mul_assoc]
      change (Matrix.kronecker _ _ * Matrix.kronecker _ _ * D').trace = _
      rw [← hk, hs', hs]
    have h1 := hneg B hBe
    rw [hB] at h1
    change (Matrix.kronecker A 1 * (Matrix.kronecker 1 C * D)).trace = 0 at h1
    rwa [← mul_assoc, ← hk, mul_one, one_mul] at h1
  · intro hidem A hA
    have hmul : ∀ P Q : M, equiv P → equiv Q → equiv (P * Q) := by
      intro P Q hP hQ g
      rw [mul_assoc, hQ, ← mul_assoc, hP, mul_assoc]
    have hpoly : ∀ (P : M), equiv P → ∀ p : Polynomial k, equiv (Polynomial.aeval P p) := by
      intro P hP p g
      induction p using Polynomial.induction_on' with
      | add p q hp hq => rw [map_add, add_mul, hp, hq, mul_add]
      | monomial i c =>
        rw [Polynomial.aeval_monomial]
        exact (Commute.mul_left (Algebra.commute_algebraMap_left c (ρ g).val)
          (Commute.pow_left (hP g) i)).eq
    have key : ∀ (P : M) (c : k), equiv P → (P - algebraMap k M c).det = 0 →
        IsNilpotent (P - algebraMap k M c) := by
      intro P c hP hdet
      let χ : Polynomial k := (Polynomial.X - Polynomial.C c) * P.charpoly
      have hχ0 : χ ≠ 0 := mul_ne_zero (Polynomial.X_sub_C_ne_zero c) P.charpoly_monic.ne_zero
      have hχP : Polynomial.aeval P χ = 0 := by
        rw [map_mul, Matrix.aeval_self_charpoly, mul_zero]
      obtain ⟨h, hh, hnd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd χ hχ0 c
      generalize Polynomial.rootMultiplicity c χ = e at hh
      have hXP : Polynomial.aeval P (Polynomial.X - Polynomial.C c) = P - algebraMap k M c := by
        rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
      have he : e ≠ 0 := by
        rintro rfl
        rw [pow_zero, one_mul] at hh
        exact hnd (hh ▸ dvd_mul_right _ _)
      have hco : IsCoprime ((Polynomial.X - Polynomial.C c) ^ e) h :=
        IsCoprime.pow_left (((Polynomial.irreducible_X_sub_C c).coprime_iff_not_dvd).2 hnd)
      obtain ⟨a, b, hab⟩ := hco
      let E : M := Polynomial.aeval P (b * h)
      let L : M := Polynomial.aeval P (a * (Polynomial.X - Polynomial.C c) ^ e)
      have hLE : L + E = 1 := by
        change Polynomial.aeval P _ + Polynomial.aeval P _ = 1
        rw [← map_add, hab, map_one]
      have hLE0 : L * E = 0 := by
        change Polynomial.aeval P _ * Polynomial.aeval P _ = 0
        rw [← map_mul, show a * (Polynomial.X - Polynomial.C c) ^ e * (b * h) =
          (a * b) * χ by rw [hh]; ring, map_mul, hχP, mul_zero]
      have hEE : E * E = E := by
        have h1 : (L + E) * E = E := by rw [hLE, one_mul]
        rwa [add_mul, hLE0, zero_add] at h1
      rcases hidem E (hpoly P hP _) hEE with h0 | h1
      · exfalso
        rw [h0] at hLE
        have h2 : L = 1 := by rw [← hLE]; abel
        have h3 : L.det = 0 := by
          change (Polynomial.aeval P (a * (Polynomial.X - Polynomial.C c) ^ e)).det = 0
          rw [map_mul, map_pow, hXP, Matrix.det_mul, Matrix.det_pow, hdet, zero_pow he, mul_zero]
        rw [h2, Matrix.det_one] at h3
        exact one_ne_zero h3
      · refine ⟨e, ?_⟩
        have h2 : (P - algebraMap k M c) ^ e = (P - algebraMap k M c) ^ e * E := by
          rw [h1, mul_one]
        rw [h2, ← hXP, ← map_pow]
        change Polynomial.aeval P _ * Polynomial.aeval P _ = 0
        rw [← map_mul, show (Polynomial.X - Polynomial.C c) ^ e * (b * h) = b * χ by
          rw [hh]; ring, map_mul, hχP, mul_zero]
    have htr : ∀ N : M, IsNilpotent N → N.trace = 0 := fun N hN =>
      (Matrix.isNilpotent_trace_of_isNilpotent hN).eq_zero
    constructor
    · intro hneg
      by_contra hcon
      push Not at hcon
      have hu : IsUnit A.det := isUnit_iff_ne_zero.2 hcon.2
      have h1 : equiv A⁻¹ := by
        intro g
        have h2 : A⁻¹ * (A * (ρ g).val) * A⁻¹ = A⁻¹ * ((ρ g).val * A) * A⁻¹ := by rw [hA g]
        rw [← mul_assoc, Matrix.nonsing_inv_mul A hu, one_mul, mul_assoc, mul_assoc,
          Matrix.mul_nonsing_inv A hu, mul_one] at h2
        exact h2.symm
      have h2 := hneg _ h1
      rw [Matrix.mul_nonsing_inv A hu, Matrix.trace_one, Fintype.card_fin] at h2
      exact hcon.1 h2
    · rintro (hn | hdet) B hB
      · rcases Nat.eq_zero_or_pos n with h0 | hpos
        · subst h0
          exact Finset.sum_empty
        · have hd : (A * B).charpoly.degree ≠ 0 := by
            rw [Matrix.charpoly_degree_eq_dim, Fintype.card_fin]
            exact_mod_cast hpos.ne'
          obtain ⟨c, hc⟩ := IsAlgClosed.exists_root _ hd
          have h1 : (A * B - algebraMap k M c).det = 0 := by
            rw [Polynomial.IsRoot, Matrix.eval_charpoly] at hc
            rw [← neg_sub, Matrix.det_neg]
            change _ * (Matrix.scalar (Fin n) c - A * B).det = 0
            rw [hc, mul_zero]
          have h2 := htr _ (key _ c (hmul A B hA hB) h1)
          rw [Matrix.trace_sub, sub_eq_zero] at h2
          rw [h2, Matrix.algebraMap_eq_diagonal, Matrix.trace_diagonal]
          simp [hn]
      · apply htr
        have h1 := key (A * B) 0 (hmul A B hA hB) (by
          rw [map_zero, sub_zero, Matrix.det_mul, hdet, zero_mul])
        rwa [map_zero, sub_zero] at h1
