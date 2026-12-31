import Mathlib

theorem Conjectures.LanglandsBridges.BridgeBlockOrbitLimit : (by
  classical
  exact
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (n m : ℕ),
    let M := Matrix (Fin n) (Fin n) k
    ∀ A : Fin m → M,
    let conj := fun (g : Mˣ) (i : Fin m) => g.val * A i * (↑(g⁻¹) : M)
    let ev := fun (B : Fin m → M) (f : MvPolynomial (Fin m × Fin n × Fin n) k) =>
      MvPolynomial.eval (fun t => B t.1 t.2.1 t.2.2) f
    ∀ P : M, P * P = P → (∀ i, (1 - P) * A i * P = 0) →
    let D := fun i => P * A i * P + (1 - P) * A i * (1 - P)
    ∀ f, (∀ g : Mˣ, ev (conj g) f = 0) → ev D f = 0) := by
  classical
  intro k _ _ _ n m M A conj ev P hP hA D f hf
  obtain ⟨Q, hQ⟩ : ∃ Q : M, Q = 1 - P := ⟨_, rfl⟩
  have hPQ : P * Q = 0 := by rw [hQ, mul_sub, mul_one, hP, sub_self]
  have hQP : Q * P = 0 := by rw [hQ, sub_mul, one_mul, hP, sub_self]
  have hQQ : Q * Q = Q := by
    nth_rewrite 1 [hQ]
    rw [sub_mul, one_mul, hPQ, sub_zero]
  have hsum : P + Q = 1 := by rw [hQ, add_sub_cancel]
  let N : Fin m → M := fun i => P * A i * Q
  have hprod : ∀ a b : k, a * b = 1 → (P + a • Q) * (P + b • Q) = 1 := by
    intro a b hab
    rw [add_mul, mul_add, mul_add, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, hP, hPQ, hQP, hQQ, smul_zero, smul_zero,
      smul_smul, hab, one_smul, zero_add]
    have h1 : ∀ z : M, z + 0 + Q = z + Q := fun z => by abel
    exact (h1 P).trans hsum
  let g : ∀ t : k, t ≠ 0 → Mˣ := fun t ht => ⟨P + t⁻¹ • Q, P + t • Q, hprod _ _ (inv_mul_cancel₀ ht), hprod _ _ (mul_inv_cancel₀ ht)⟩
  have hD : ∀ i, D i = P * A i * P + Q * A i * Q := fun i => by rw [hQ]
  have hg : ∀ t ht i, conj (g t ht) i = D i + t • N i := by
    intro t ht i
    change (P + t⁻¹ • Q) * A i * (P + t • Q) = D i + t • (P * A i * Q)
    have h0 : Q * A i * P = 0 := by
      rw [hQ]
      exact hA i
    rw [hD, add_mul, mul_add, add_mul, add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, h0, smul_zero,
      smul_smul, mul_inv_cancel₀ ht, one_smul]
    abel
  let x : Fin m × Fin n × Fin n → Polynomial k := fun s => Polynomial.C (D s.1 s.2.1 s.2.2) + Polynomial.X * Polynomial.C (N s.1 s.2.1 s.2.2)
  have hx : ∀ (t : k) (p : MvPolynomial (Fin m × Fin n × Fin n) k), (MvPolynomial.aeval x p).eval t = ev (fun i => D i + t • N i) p := by
    intro t p
    induction p using MvPolynomial.induction_on with
    | C a =>
      change _ = MvPolynomial.eval _ _
      rw [MvPolynomial.eval_C, MvPolynomial.aeval_C]
      exact Polynomial.eval_C
    | add p q hp hq =>
      rw [map_add, Polynomial.eval_add, hp, hq]
      exact (map_add _ _ _).symm
    | mul_X p s hp =>
      rw [map_mul, Polynomial.eval_mul, hp, MvPolynomial.aeval_X]
      change _ = MvPolynomial.eval _ _
      rw [map_mul, MvPolynomial.eval_X]
      congr 1
      change Polynomial.eval t (Polynomial.C _ + Polynomial.X * Polynomial.C _) = D s.1 s.2.1 s.2.2 + t * N s.1 s.2.1 s.2.2
      rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_C]
  haveI : Infinite k := IsAlgClosed.instInfinite
  have h0 : MvPolynomial.aeval x f = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot _ ((Set.finite_singleton (0 : k)).infinite_compl.mono ?_)
    intro t ht
    change Polynomial.eval t _ = 0
    have h4 := hf (g t ht)
    have h3 : conj (g t ht) = fun i => D i + t • N i := funext (hg t ht)
    rw [h3] at h4
    rw [hx]
    exact h4
  have h1 := hx 0 f
  rw [h0, Polynomial.eval_zero] at h1
  have h5 : (fun i => D i + (0 : k) • N i) = D := funext fun i => by
    rw [zero_smul]
    abel
  rw [h5] at h1
  exact h1.symm
