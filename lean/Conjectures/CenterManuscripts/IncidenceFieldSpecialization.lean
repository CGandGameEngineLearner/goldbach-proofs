import Mathlib
import Conjectures.CenterManuscripts.HilbertIrreducibleSpecialization

/-!
# Task L-center-manuscripts-incidence-field-specialization

Source of the statement: the center manuscript on incidence varieties, the part on the
specialization of a finite free algebra to a field. The proof uses Mathlib and the verified
module `HilbertIrreducibleSpecialization` of this directory (the irreducibility theorem of
Hilbert for a polynomial over a polynomial ring with rational coefficients). I wrote the proof
for this file.

Steps of the proof.
1. The first hypothesis gives an element `y` and a monic irreducible polynomial `P` of degree
   `d` with `P(y) = 0`.
2. The verified module gives a rational point `x` where the product `b * h` is not zero and
   where the specialization of `P` is irreducible of the same degree.
3. In the quotient by the ideal of `x`, each coefficient `c` of `P` is equal to the scalar
   `c(x)`, because `c - c(x)` is in the kernel of the evaluation. Thus the class of `y` is a
   root of the specialization of `P`.
4. The second hypothesis gives the dimension of the quotient. The third hypothesis gives the
   field property and the absence of a rational point.
-/

theorem Conjectures.CenterManuscripts.IncidenceFieldSpecialization : (by
  classical
  exact (∀ n : ℕ, let R := MvPolynomial (Fin n) ℚ; ∀ b : R, b ≠ 0 → let S := Localization.Away b; ∀ (B : Type) [CommRing B] [IsDomain B] [Algebra ℚ B] [Algebra R B] [Algebra S B] [IsScalarTower ℚ R B] [IsScalarTower R S B] [Module.Free S B] [Module.Finite S B], let d := Module.finrank S B; 2 ≤ d → ∃ (y : B) (P : Polynomial R), P.Monic ∧ Irreducible P ∧ P.natDegree = d ∧ Polynomial.aeval y P = 0) → (∀ n : ℕ, let R := MvPolynomial (Fin n) ℚ; ∀ b : R, b ≠ 0 → let S := Localization.Away b; ∀ (B : Type) [CommRing B] [IsDomain B] [Algebra ℚ B] [Algebra R B] [Algebra S B] [IsScalarTower ℚ R B] [IsScalarTower R S B] [Module.Free S B] [Module.Finite S B], let d := Module.finrank S B; 2 ≤ d → ∀ x : Fin n → ℚ, MvPolynomial.eval x b ≠ 0 → let I := Ideal.map (algebraMap R B) (RingHom.ker (MvPolynomial.eval x)); FiniteDimensional ℚ (B ⧸ I) ∧ Module.finrank ℚ (B ⧸ I) = d) → (∀ (A : Type) [CommRing A] [Algebra ℚ A] [FiniteDimensional ℚ A] (P : Polynomial ℚ) (z : A), Irreducible P → 2 ≤ P.natDegree → P.natDegree = Module.finrank ℚ A → Polynomial.aeval z P = 0 → IsField A ∧ IsEmpty (A →ₐ[ℚ] ℚ)) → (∀ n : ℕ, let R := MvPolynomial (Fin n) ℚ; ∀ b : R, b ≠ 0 → let S := Localization.Away b; ∀ (B : Type) [CommRing B] [IsDomain B] [Algebra ℚ B] [Algebra R B] [Algebra S B] [IsScalarTower ℚ R B] [IsScalarTower R S B] [Module.Free S B] [Module.Finite S B], let d := Module.finrank S B; 2 ≤ d → ∀ h : R, h ≠ 0 → ∃ x : Fin n → ℚ, MvPolynomial.eval x b ≠ 0 ∧ MvPolynomial.eval x h ≠ 0 ∧ let I := Ideal.map (algebraMap R B) (RingHom.ker (MvPolynomial.eval x)); IsField (B ⧸ I) ∧ Module.finrank ℚ (B ⧸ I) = d ∧ IsEmpty ((B ⧸ I) →ₐ[ℚ] ℚ))) := by
  classical
  intro H1 H2 H3 n R b hb S B _ _ _ _ _ _ _ _ _ d hd h hh
  obtain ⟨y, P, hmon, hirr, hdeg, hy⟩ := H1 n b hb B hd
  have hbh : b * h ≠ 0 := mul_ne_zero hb hh
  obtain ⟨x, hx, hq⟩ := Conjectures.CenterManuscripts.HilbertIrreducibleSpecialization n P (b * h)
    hirr (by rw [hdeg]; exact hd) hbh
  obtain ⟨hqirr, hqdeg, hne⟩ := hq
  have hxb : MvPolynomial.eval x b ≠ 0 := by
    intro h0
    apply hx
    rw [map_mul, h0, zero_mul]
  have hxh : MvPolynomial.eval x h ≠ 0 := by
    intro h0
    apply hx
    rw [map_mul, h0, mul_zero]
  refine ⟨x, hxb, hxh, ?_⟩
  obtain ⟨hfd, hrank⟩ := H2 n b hb B hd x hxb
  have hcoef : (Ideal.Quotient.mk (Ideal.map (algebraMap R B) (RingHom.ker (MvPolynomial.eval x)))).comp
      (algebraMap R B) =
      (algebraMap ℚ (B ⧸ Ideal.map (algebraMap R B) (RingHom.ker (MvPolynomial.eval x)))).comp
        (MvPolynomial.eval x) := by
    ext c
    · -- constants
      show Ideal.Quotient.mk _ (algebraMap R B (MvPolynomial.C c)) =
        algebraMap ℚ (B ⧸ _) (MvPolynomial.eval x (MvPolynomial.C c))
      rw [MvPolynomial.eval_C, ← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply ℚ R B]
      rfl
    · -- variables
      show Ideal.Quotient.mk _ (algebraMap R B (MvPolynomial.X c)) =
        algebraMap ℚ (B ⧸ _) (MvPolynomial.eval x (MvPolynomial.X c))
      rw [MvPolynomial.eval_X]
      have hmem : (MvPolynomial.X c - MvPolynomial.C (x c) : R) ∈ RingHom.ker (MvPolynomial.eval x) := by
        rw [RingHom.mem_ker, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_self]
      have h2 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem (algebraMap R B) hmem)
      rw [map_sub, map_sub, sub_eq_zero] at h2
      rw [h2, ← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply ℚ R B]
      rfl
  have hroot : Polynomial.aeval (Ideal.Quotient.mk (Ideal.map (algebraMap R B)
      (RingHom.ker (MvPolynomial.eval x))) y) (P.map (MvPolynomial.eval x)) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, ← hcoef, ← Polynomial.hom_eval₂,
      ← Polynomial.aeval_def, hy, map_zero]
  have hres := H3 (B ⧸ Ideal.map (algebraMap R B) (RingHom.ker (MvPolynomial.eval x)))
    (P.map (MvPolynomial.eval x)) (Ideal.Quotient.mk _ y) hqirr
    (by rw [hqdeg, hdeg]; exact hd) (by rw [hqdeg, hdeg, hrank]) hroot
  exact ⟨hres.1, hrank, hres.2⟩
