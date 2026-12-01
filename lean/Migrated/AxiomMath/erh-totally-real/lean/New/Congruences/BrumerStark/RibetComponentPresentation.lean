import Lib.General.Algebra.FittingIdealComponents
import Lib.General.Algebra.FittingIdealInclusionEquality
import New.Congruences.BrumerStark.CharacterIndexEquality
import New.Congruences.BrumerStark.RibetNablaFitting

/-! # Recovering the integral Ribet determinant from its character components

The matrix is chosen before projecting to the nonvanishing characters. The ordinary
quotient tests its determinant on this projection. The class-number length and the
vanishing characters then recover the principal ideal in the full minus order.
-/

namespace ERH.DKRibet

open Matrix Submodule New.Selmer Module

variable {S R Z : Type} [CommRing S] [CommRing R] [CommRing Z]
  {n : ℕ} (A : Matrix (Fin n) (Fin n) S) (θ : S)

/-- On the nonvanishing component one needs only the relations represented by the rows,
provided their columns generate the source of the ordinary Ribet epimorphism. -/
theorem ribet_det_mem_of_surjection {N V : Type*} [AddCommGroup N] [Module R N]
    [AddCommGroup V] [Module R V] [Module.Finite R N]
    (π : S →+* R) (β : N →ₗ[R] V) (hβ : Function.Surjective β)
    (cols : Fin n → N) (hcols : span R (Set.range cols) = ⊤)
    (hA : ∀ i, (π.mapMatrix A) i ∈ relations R cols)
    (hupper : letI := Module.Finite.of_surjective β hβ
      fitt R V ≤ Ideal.span {π θ}) :
    π A.det ∈ Ideal.span {π θ} := by
  let := Module.Finite.of_surjective β hβ
  apply hupper
  apply fitt_le_of_surjective β hβ
  rw [fitt_eq cols hcols, RingHom.map_det]
  exact fittingIdeal.det_mem hA

/-- Arithmetic forms of the reverse index on a nonvanishing component.
The character product form does not require an identification of the two
individual integral lengths before the ordinary inclusion has been proved. An upper
bound for the integral length suffices because the inclusion gives the opposite bound. -/
inductive RibetIndexComparison {R : Type} [CommRing R] (f θ : R) : Prop where
  | integralLength {O : Type} [CommRing O] [New.DVR O] [Algebra O R] [Module.Free O R]
    [Module.Finite O R] (finite : Module.length O (R ⧸ Ideal.span {θ}) ≠ ⊤)
    (equal : Module.length O (R ⧸ Ideal.span {f}) = Module.length O (R ⧸ Ideal.span {θ}))
  | upperLength {O : Type} [CommRing O] [New.DVR O] [Algebra O R] [Module.Free O R]
    [Module.Finite O R] (finite : Module.length O (R ⧸ Ideal.span {θ}) ≠ ⊤)
    (le : Module.length O (R ⧸ Ideal.span {f}) ≤ Module.length O (R ⧸ Ideal.span {θ}))
  | characterProduct {O J : Type} [CommRing O] [IsDomain O] [Fintype J] [Nonempty J]
    (χ : J → R →+* O) [∀ j, IsLocalHom (χ j)] (nonzero : ∀ j, χ j θ ≠ 0)
    [∀ j, Finite (O ⧸ Ideal.span {χ j f})]
    (equal : (∏ j, Nat.card (O ⧸ Ideal.span {χ j θ})) =
      ∏ j, Nat.card (O ⧸ Ideal.span {χ j f}))

/-- Cancel the excess factor of the determinant using the class-number comparison.
The character argument uses the nonzero test on a local specialization. -/
theorem RibetIndexComparison.span_eq {f θ : R} (index : RibetIndexComparison f θ)
    (upper : f ∈ Ideal.span {θ}) : Ideal.span {f} = Ideal.span {θ} := by
  cases index with
  | integralLength finite equal => exact New.span_singleton_eq_of_mem_of_length_eq upper finite equal
  | @upperLength O _ _ _ _ _ finite le =>
    have h : Ideal.span {f} ≤ Ideal.span {θ} := (Ideal.span_singleton_le_iff_mem _).mpr upper
    apply New.span_singleton_eq_of_mem_of_length_eq upper finite
    exact le_antisymm le (Module.length_le_of_surjective
      ((Submodule.factor h).restrictScalars O) (Submodule.factor_surjective h))
  | characterProduct χ nonzero equal =>
    exact span_eq_of_character_product χ (Ideal.mem_span_singleton.1 upper) nonzero equal

/-- The reverse inclusion uses the finite arithmetic index on precisely the component
where the Stickelberger value is nonzero. Both determinants may vanish on the other
component. No division by a zero value or by the index of the character lattice occurs. -/
theorem ribet_det_span_of_index (π : S →+* R) (ζ : S →+* Z)
    (hπ : Function.Surjective π) (hinj : ∀ x, π x = 0 → ζ x = 0 → x = 0)
    (hA : ζ A.det = 0) (hθ : ζ θ = 0) (hupper : π A.det ∈ Ideal.span {π θ})
    (index : RibetIndexComparison (π A.det) (π θ)) :
    Ideal.span {A.det} = Ideal.span {θ} :=
  span_singleton_eq_of_components π ζ hπ hinj hA hθ
    (index.span_eq hupper)

end ERH.DKRibet
