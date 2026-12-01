import Lib.Shimura.AbelianScheme.FiniteMultiplication
import Mathlib.NumberTheory.NumberField.Ideal.Basic

/-! # Nonzero order scalars on a polarized abelian scheme

The norm of a nonzero algebraic integer factors through its action on the
group. Multiplication by this norm is finite on the abelian scheme. The two factorizations then prove
that the scalar is an isogeny over the local base.
-/

noncomputable section

namespace New.Variety

open AlgebraicGeometry CategoryTheory NumberField Ideal MonoidalCategory

variable {R E : Type} [CommRing R] [IsLocalRing R] [Field E] [NumberField E]
  {A : Over (Spec (CommRingCat.of R))} [IsAbelianScheme A] [ModuleObj (𝓞 E) A]

/-- Every nonzero order scalar on an abelian scheme over a local ring
is an isogeny. Its norm factors through the scalar in either order. -/
theorem isIsogeny_orderScalar
    (a : 𝓞 E) (ha : a ≠ 0) : IsIsogeny (a • 𝟙 A) := by
  let N : ℕ := (Ideal.span {a}).absNorm
  obtain ⟨c, hc⟩ : ∃ c : 𝓞 E, c * a = N :=
    mem_span_singleton'.mp (Ideal.span {a}).absNorm_mem
  have hN : N ≠ 0 := by simpa [N]
  have comp {b c : 𝓞 E} (h : c * b = N) :
      (N • 𝟙 A).left = (b • 𝟙 A).left ≫ (c • 𝟙 A).left := by
    simp [← Over.comp_left, smul_smul, h, Nat.cast_smul_eq_nsmul]
  have := isFinite_nsmul_id A hN
  have finiteFibres : LocallyQuasiFinite (N • 𝟙 A).left := inferInstance
  have onto : Surjective (N • 𝟙 A).left := IsAbelianScheme.nsmul_surjective N hN
  rw [comp hc] at finiteFibres
  rw [comp ((mul_comm a c).trans hc)] at onto
  exact isIsogeny_of_locallyQuasiFinite _ (.of_comp _ (c • 𝟙 A).left)
    (.of_comp (c • 𝟙 A).left _)

/-- The projective-lattice interface to the scalar isogeny. -/
theorem isIsogeny_smul_of_projective_lattice {ι : Type} {L : LineBundle A.left ι}
    (_emb : L.IsProjEmbedding A.hom)
    (_powLaw : ∀ n : ℕ, Pic.pull (n • 𝟙 A).left L.picClass = n ^ 2 • L.picClass)
    (a : 𝓞 E) (ha : a ≠ 0) : IsIsogeny (a • 𝟙 A) := isIsogeny_orderScalar a ha

end New.Variety
