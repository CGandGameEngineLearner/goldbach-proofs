import Mathlib

open MvPolynomial

theorem JacobianScale.zeros {ι A B K : Type} [CommRing A] [CommRing B] [Field K]
    [Algebra A K] [Algebra B K] {p : MvPolynomial ι A} {q : MvPolynomial ι B}
    {c : K} (hc : c ≠ 0)
    (h : MvPolynomial.map (algebraMap A K) p = C c * MvPolynomial.map (algebraMap B K) q)
    (u : ι → K) : aeval u p = 0 ↔ aeval u q = 0 := by
  have e := congrArg (aeval u) h
  rw [aeval_map_algebraMap, map_mul, aeval_C, aeval_map_algebraMap, Algebra.algebraMap_self_apply] at e
  rw [e,mul_eq_zero,or_iff_right hc]

theorem Conjectures.CenterManuscripts.NodeJacobianSpecialization : (by
  classical
  exact ∀ m : ℕ, let R := MvPolynomial (Fin m) ℚ; let F := FractionRing R; ∀ g : MvPolynomial (Fin 2) R, let T := insert g (Finset.univ.image (fun i : Fin 2 => MvPolynomial.pderiv i g)); let K := AlgebraicClosure ℚ; let V := fun x : Fin m → ℚ => {u : K × K | ∀ f ∈ T, MvPolynomial.aeval ![u.1,u.2] (MvPolynomial.map (MvPolynomial.eval x) f) = 0}; ∀ (x : Fin m → ℚ) (h : MvPolynomial (Fin 2) ℤ), (∃ c : K, c ≠ 0 ∧ MvPolynomial.map (algebraMap ℚ K) (MvPolynomial.map (MvPolynomial.eval x) g) = MvPolynomial.C c * MvPolynomial.map (Int.castRingHom K) h) → {u : K × K | MvPolynomial.aeval ![u.1,u.2] h = 0 ∧ ∀ i : Fin 2, MvPolynomial.aeval ![u.1,u.2] (MvPolynomial.pderiv i h) = 0} = V x) := by
  classical
  intro m R _F g T K V x h
  rintro ⟨c,hc,hs⟩
  change MvPolynomial.map (algebraMap ℚ K) _ = C c * MvPolynomial.map (algebraMap ℤ K) h at hs
  ext u
  simp only [V,T,Set.mem_ofPred_eq,Finset.forall_mem_insert,Finset.forall_mem_image,
    Finset.mem_univ,forall_const]
  refine and_congr (JacobianScale.zeros hc hs _).symm (forall_congr' fun i => ?_)
  have d := congrArg (pderiv i) hs
  rw [pderiv_map,pderiv_map,pderiv_C_mul,pderiv_map] at d
  exact (JacobianScale.zeros hc d _).symm
