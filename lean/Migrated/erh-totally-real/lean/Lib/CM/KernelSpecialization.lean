import Lib.General.Geometry.PointsOfProperSchemes
import Lib.Shimura.AbelianScheme.Basic
import Mathlib.Algebra.Module.SpanRankOperations
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-! # Specialization of the degree of a finite kernel

For a finite group kernel over a local ring its special-fibre length bounds
the number of distinct geometric points over any field above the base. This
inequality uses Nakayama and independence of characters and requires no
flatness or reducedness. -/

noncomputable section
open CategoryTheory AlgebraicGeometry Module IsLocalRing
open scoped TensorProduct

namespace New.CMGoodReduction

variable {R : Type} [CommRing R] [IsLocalRing R] (F : Type) [Field F] [Algebra R F]

private theorem fibre_finrank_le (S : Type) [CommRing S] [Algebra R S] [Module.Finite R S] :
    finrank F (F ⊗[R] S) ≤ finrank (ResidueField R) (ResidueField R ⊗[R] S) := by
  let N := (⊤ : Submodule R S)
  have hr (L : Type) [Field L] [Algebra R L] :
      finrank L (L ⊗[R] N) = finrank L (L ⊗[R] S) :=
    ((Submodule.topEquiv : N ≃ₗ[R] S).baseChange R L N S).finrank_eq
  rw [← hr F, ← hr (ResidueField R), finrank_eq_spanFinrank_of_free,
    finrank_eq_spanFinrank_of_free, TensorProduct.spanFinrank_top_eq_of_residueField N Module.Finite.fg_top]
  exact TensorProduct.spanFinrank_top_le_of_fg N Module.Finite.fg_top

/-- Distinct field-valued points of a finite algebra over a local ring contribute
at least their number to its special-fibre length. -/
theorem card_points_le_special_fibre (S : Type) [CommRing S] [Algebra R S] [Module.Finite R S] :
    Nat.card (S →ₐ[R] F) ≤ finrank (ResidueField R) (ResidueField R ⊗[R] S) := by
  rw [Nat.card_congr (AlgHom.liftEquiv R F S F)]
  exact (card_algHom_le_finrank F (F ⊗[R] S) F).trans (fibre_finrank_le F S)

/-- Field-valued kernel points are represented by the same finite kernel algebra. -/
def kernelPointsEquiv {R : Type} [CommRing R] (F : Type) [Field F] [Algebra R F]
    {A B : Over (Spec (.of R))} [AddObj A] [AddObj B]
    (f : A ⟶ B) {S : CommAlgCat R} {ι : specOver R S ⟶ A} (hK : Variety.IsFiniteKernelRing f S ι) :
    (S →ₐ[R] F) ≃ {y : specOver R F ⟶ A // y ≫ f = 0} := by
  let : IsClosedImmersion ι.left := hK.isClosedImmersion
  let : Mono ι := Over.mono_of_mono_left ι
  let ev (u : S →ₐ[R] F) : {y : specOver R F ⟶ A // y ≫ f = 0} :=
    ⟨specOver.map u ≫ ι, by simp [Category.assoc, hK.comp_eq_zero]⟩
  have hi : Function.Injective ev := fun _ _ h ↦
    specOver.map_bijective.injective ((cancel_mono ι).mp (congrArg Subtype.val h))
  have hs : Function.Surjective ev := by
    rintro ⟨y, hy⟩
    obtain ⟨z, hz⟩ := hK.exists_comp_eq y hy
    obtain ⟨u, rfl⟩ := specOver.map_bijective.surjective z
    exact ⟨u, Subtype.ext hz⟩
  exact Equiv.ofBijective ev ⟨hi, hs⟩

/-- For the actual scheme kernel, the comparison is on the points killed by the
given homomorphism. The finite kernel algebra is recovered by its universal property. -/
theorem kernel_points_le_special_fibre {A B : Over (Spec (.of R))} [AddObj A] [AddObj B]
    (f : A ⟶ B) {S : CommAlgCat R} {ι : specOver R S ⟶ A}
    (hK : Variety.IsFiniteKernelRing f S ι) :
    Nat.card {y : specOver R F ⟶ A // y ≫ f = 0} ≤
      finrank (ResidueField R) (ResidueField R ⊗[R] S) := by
  let := hK.finite
  rw [← Nat.card_congr (kernelPointsEquiv F f hK)]
  exact card_points_le_special_fibre F S

end New.CMGoodReduction
