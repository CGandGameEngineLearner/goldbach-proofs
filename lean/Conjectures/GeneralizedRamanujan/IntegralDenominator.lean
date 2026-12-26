import Mathlib

theorem Conjectures.GeneralizedRamanujan.IntegralDenominator : (by
  classical
  exact ∀ (R I J : Type) [CommRing R] [IsDomain R] (p : J → MvPolynomial I R) (x y : I → R) (d : R), d ≠ 0 → (∀ i, d ∣ x i-y i) → ∃! z : J → R, ∀ j, MvPolynomial.eval x (p j)-MvPolynomial.eval y (p j)=d*z j) := by
  classical
  intro R I J _ _ p x y d hd hxy
  let K : Ideal R := Ideal.span ({d} : Set R)
  let q : R →+* R ⧸ K := Ideal.Quotient.mk K
  have hq : ∀ i, q (x i) = q (y i) := by
    intro i
    rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem]
    exact Ideal.mem_span_singleton.mpr (hxy i)
  have heval : ∀ j, q (MvPolynomial.eval x (p j)) = q (MvPolynomial.eval y (p j)) := by
    intro j
    change q ((MvPolynomial.eval₂Hom (RingHom.id R) x) (p j)) =
      q ((MvPolynomial.eval₂Hom (RingHom.id R) y) (p j))
    rw [MvPolynomial.map_eval₂Hom (RingHom.id R) x q (p j),
      MvPolynomial.map_eval₂Hom (RingHom.id R) y q (p j)]
    apply MvPolynomial.eval₂Hom_congr rfl
    · funext i
      exact hq i
    · rfl
  have hdiv : ∀ j, d ∣ MvPolynomial.eval x (p j) - MvPolynomial.eval y (p j) := by
    intro j
    apply Ideal.mem_span_singleton.mp
    exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp (heval j)
  choose z hz using hdiv
  refine ⟨z, ?_, ?_⟩
  · intro j
    exact hz j
  · intro z' hz'
    funext j
    apply mul_left_cancel₀ hd
    rw [← hz j, ← hz' j]
