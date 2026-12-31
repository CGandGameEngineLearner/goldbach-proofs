import Conjectures.Liuxiv.V1NewtonHyperplaneProduct.Newton

open MvPolynomial

namespace LiuNwt

theorem finish
    (red : ∀ {K J : Type} [Field K] [Fintype J] (F : J → MvPolynomial J K)
      (B : MvPolynomial J K), B ≠ 0 →
      ∃ P : MvPolynomial J K, P ≠ 0 ∧ B ∣ MvPolynomial.aeval F P)
    (extract : ∀ {K J : Type} [Field K] [Nonempty J] (r : J → ℕ), (∀ j, 1 ≤ r j) →
      ∀ (F : J → MvPolynomial J K), (∀ j, (F j).IsHomogeneous (r j)) →
      ∀ (m : ℕ) (B : MvPolynomial J K), B.IsHomogeneous m →
      ∀ (P : MvPolynomial J K), P ≠ 0 → B ∣ MvPolynomial.aeval F P →
      ∃ (N : ℕ) (Q : MvPolynomial J K), m ≤ N ∧ Q.IsWeightedHomogeneous r N ∧
        B ∣ MvPolynomial.aeval F Q ∧ Q ≠ 0) :
  (∀ (K : Type) [Field K] [CharZero K] (n m s : ℕ),
  let J := Fin (n + 1)
  let R := MvPolynomial J K
  let lin := fun a : J → K => ∑ j, (MvPolynomial.C (a j) : R) * MvPolynomial.X j
  ∀ (a : Fin m → J → K),
  (∀ j : J, ∃ c : Fin m → K, ∑ i, (MvPolynomial.C (c i) : R) * lin (a i) = MvPolynomial.X j) →
  ∃ r : J → ℕ, Function.Injective r ∧ (∀ j, 1 ≤ r j ∧ r j ≤ m) ∧
    let t := fun j : J => ∑ i, (lin (a i)) ^ (r j)
    AlgebraicIndependent K t ∧
    ∀ (F : J → R) (b : Fin (s + 1) → J → K),
      (∀ j, (F j).IsHomogeneous (r j)) → (∀ i, b i ≠ 0) →
      ∃ (N : ℕ) (P : R), s + 1 ≤ N ∧ P.IsWeightedHomogeneous r N ∧
        (∏ i, lin (b i)) ∣ MvPolynomial.aeval F P ∧
        (N.factorial : K) • MvPolynomial.aeval t P ≠ (0 : R)) := by
  classical
  intro K _ _ n m s J R lin a ha
  obtain ⟨r,hr,hr',ht⟩ := indep K (fun i => lin (a i)) ha
  refine ⟨r,hr,hr',ht,?_⟩
  intro F b hF hb
  have hlin (i : Fin (s+1)) : lin (b i) ≠ 0 := by
    intro h
    apply hb i
    funext j
    have he := congrArg (eval (fun k => if k = j then (1 : K) else 0)) h
    simpa [lin, eval_sum, mul_ite] using he
  let B := ∏ i, lin (b i)
  have hB : B ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hlin i
  have hom (i : Fin (s+1)) : (lin (b i)).IsHomogeneous 1 :=
    IsHomogeneous.sum _ _ _ (fun j _ => isHomogeneous_C_mul_X _ _)
  have homB : B.IsHomogeneous (s+1) := by
    simpa [B] using IsHomogeneous.prod Finset.univ (fun i => lin (b i))
      (fun _ => 1) (fun i _ => hom i)
  obtain ⟨P,hP,hd⟩ := red F B hB
  obtain ⟨N,Q,hN,hQ,dQ,nQ⟩ := extract r (fun j => (hr' j).1) F hF (s+1) B homB P hP hd
  refine ⟨N,Q,hN,hQ,dQ,?_⟩
  exact smul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N))
    (fun h => nQ (ht.eq_zero_of_aeval_eq_zero Q h))

end LiuNwt
