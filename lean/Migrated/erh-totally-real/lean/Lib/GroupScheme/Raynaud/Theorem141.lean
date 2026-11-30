import Lib.GroupScheme.Raynaud.BinaryUnit
import Lib.GroupScheme.Raynaud.Presentation

/-!
# Raynaud's Théorème 1.4.1, forward direction, for a fundamental character

Source: M. Raynaud, *Schémas en groupes de type (p,…,p)*, Bull. Soc. Math. France 102 (1974),
§1.4, pp. 253–255, and Corollaire 1.5.1, p. 257.

Let `F` be a finite field with `q = p ^ r` elements and `A` the bialgebra over `R` of a scheme in
`F`-vector spaces (`Raynaud.VectorSpaceAction`, formulas (2) and (3) of the source). Suppose
hypothesis (★★) of the source in its free form: every character component `I_χ` of the
augmentation ideal is free of rank one. Let `χ₁` be a fundamental character with values in `D`
(Définition 1.1.1) and suppose that the elements of `D` outside `𝔭` are units of `R`. Then there
are generators `x i` of the lines `I_{χ_i}`, `χ_i = χ₁ ^ p ^ i`, and elements `δ i` of `R` with
`x i ^ p = δ i • x (i + 1)`; the `q` monomials `∏ i, x i ^ a i` with `0 ≤ a i ≤ p - 1` form a
basis of `A`; and `A` is the quotient of `R[X_1, …, X_r]` by the equations
`X_i ^ p = δ_i X_{i+1}`.

The unit statement used in `Raynaud.VectorSpaceAction.exists_presentation` is discharged here by
`Raynaud.isUnit_algebraMap_w_of_carryFree`.
-/

open MvPolynomial

namespace Raynaud.VectorSpaceAction

variable {F D R A : Type*} [Field F] [Fintype F] [DecidableEq F] [CommRing D] [IsDomain D]
  [CommRing R] [Algebra D R] [CommRing A] [Bialgebra R A] (V : VectorSpaceAction F R A)
variable {p r : ℕ} [Fact p.Prime] [CharP F p] [NeZero r]

/-- **Raynaud, Théorème 1.4.1 (forward direction) and the equations of Corollaire 1.5.1.**
For a scheme in `F`-vector spaces whose character components `I_χ` are free of rank one
(hypothesis (★★)), and a fundamental character `χ₁` with respect to an ideal `𝔭` of `D` outside
which the elements of `D` are units of `R`: there are generators `x i` of the components of the
fundamental characters `χ₁ ^ p ^ i` and elements `δ i` of `R` with `x i ^ p = δ i • x (i + 1)`
(formula (19 bis)); for every `p`-adic writing `χ = ∏ i, (χ₁ ^ p ^ i) ^ a i` the monomial
`∏ i, x i ^ a i` generates `I_χ` (formula (19)); the monomials with `0 ≤ a i ≤ p - 1` are a basis
of `A`; and `A` is presented by the equations `X i ^ p = δ i * X (i + 1)`. -/
theorem exists_presentation_of_fundamental [Fintype (MulChar F D)]
    (hcard : Fintype.card F = p ^ r) (hq : IsUnit ((Fintype.card F : D) - 1)) {ζ : D}
    (hζ : IsPrimitiveRoot ζ (Fintype.card F - 1)) {𝔭 : Ideal D} (h𝔭 : 𝔭 ≠ ⊤)
    (hR : ∀ x : D, x ∉ 𝔭 → IsUnit (algebraMap D R x)) {χ₁ : MulChar F D}
    (θ : F →+* D ⧸ 𝔭) (hθ : ∀ x, Ideal.Quotient.mk 𝔭 (χ₁ x) = θ x)
    (hfree : ∀ χ : MulChar F D, ∃ v : A, V.component χ = R ∙ v ∧ ∀ c : R, c • v = 0 → c = 0) :
    ∃ (x : Fin r → A) (δ : Fin r → R),
      (∀ i : Fin r, V.component (χ₁ ^ p ^ (i : ℕ)) = R ∙ x i) ∧
      (∀ i, x i ^ p = δ i • x (i + 1)) ∧
      (∀ a : Fin r → ℕ, (∀ i, a i ≤ p - 1) → (∃ i, a i ≠ 0) →
        V.component (χ₁ ^ N p a) = R ∙ ∏ i, x i ^ a i) ∧
      LinearIndependent R (fun a : Fin r → Fin p => ∏ i, x i ^ (a i : ℕ)) ∧
      Submodule.span R (Set.range fun a : Fin r → Fin p => ∏ i, x i ^ (a i : ℕ)) = ⊤ ∧
      ∃ φ : (MvPolynomial (Fin r) R ⧸ Ideal.span (Set.range fun i : Fin r =>
          (X i ^ p - C (δ i) * X (i + 1) : MvPolynomial (Fin r) R))) →ₐ[R] A,
        (∀ i, φ (Ideal.Quotient.mk _ (X i)) = x i) ∧ Function.Bijective φ :=
  V.exists_presentation
    (fun a' a'' h h0' h0'' ↦
      isUnit_algebraMap_w_of_carryFree hcard hq 𝔭 h𝔭 hR χ₁ θ hθ a' a'' h h0' h0'')
    hcard hq hζ h𝔭 θ hθ hfree

end Raynaud.VectorSpaceAction
