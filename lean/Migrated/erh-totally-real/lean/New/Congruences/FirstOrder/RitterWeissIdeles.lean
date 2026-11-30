import Lib.ClassField.Places.Ideles
import Mathlib.NumberTheory.NumberField.AdeleRing

/-!
# The ray quotient of the full idèle class term

The global Tate sequence uses full idèle classes. In the CM case the local
degree-zero cycles contain all archimedean components (the complex
exponential is onto). The quotient of full classes by these components
and a finite ray subgroup is the finite idèle quotient used by reciprocity.
-/

noncomputable section

namespace New.OddPart.RitterWeiss

open NumberField
open scoped NumberField.AdeleRing

variable (K : Type*) [Field K] [NumberField K]

/-- Projection from full idèles to finite idèles. -/
def finitePart : IdeleGroup (𝓞 K) K →* (𝔸f K)ˣ :=
  Units.map (MonoidHom.snd (InfiniteAdeleRing K) (𝔸f K))

@[simp] theorem finitePart_principal (x : Kˣ) :
    finitePart K (IdeleGroup.unitEmbedding (𝓞 K) K x) = principalIdele x := rfl

theorem finitePart_surjective : Function.Surjective (finitePart K) := fun y ↦
  ⟨MulEquiv.prodUnits.symm (1, y), rfl⟩

variable (U : Subgroup (𝔸f K)ˣ)

/-- Full local coefficient idèles, modulo the diagonal image. At the finite
places, the subgroup argument carries the ray and localization conditions. -/
def localCoefficientImage : Subgroup (IdeleClassGroup (𝓞 K) K) :=
  (U.comap (finitePart K)).map (QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 K) K))

/-- Quotient map from the full idèle classes to the finite idèlic ray group. -/
def finiteRayProjection : IdeleClassGroup (𝓞 K) K →*
    (𝔸f K)ˣ ⧸ (principalIdele.range ⊔ U) :=
  QuotientGroup.map _ _ (finitePart K) fun _ ⟨x, hx⟩ ↦ hx ▸ Subgroup.mem_sup_left ⟨x, rfl⟩

theorem finiteRayProjection_surjective : Function.Surjective (finiteRayProjection K U) := by
  intro z
  obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective _ z
  obtain ⟨x, rfl⟩ := finitePart_surjective K y
  exact ⟨QuotientGroup.mk x, rfl⟩

theorem ker_finiteRayProjection : (finiteRayProjection K U).ker = localCoefficientImage K U := by
  ext z
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective _ z
  constructor
  · intro hx
    change QuotientGroup.mk (s := principalIdele.range ⊔ U) (finitePart K x) = 1 at hx
    obtain ⟨_, ⟨a, rfl⟩, b, hb, hab⟩ := Subgroup.mem_sup.mp ((QuotientGroup.eq_one_iff _).mp hx)
    let y := IdeleGroup.unitEmbedding (𝓞 K) K a
    refine ⟨x / y, ?_, ?_⟩
    · change finitePart K (x / y) ∈ U
      rw [map_div, ← hab]
      simpa [y] using hb
    · rw [map_div, show QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 K) K) y = 1 from
        (QuotientGroup.eq_one_iff y).mpr ⟨a, rfl⟩, div_one]
  · rintro ⟨y, hy, hxy⟩
    rw [← hxy]
    exact (QuotientGroup.eq_one_iff (finitePart K y)).mpr (Subgroup.mem_sup_right hy)

/-- The part of the Ritter–Weiss exact sequence coming from idèle classes,
in the finite idèle coordinates used for the arithmetic ray group. -/
def fullToFiniteRayEquiv :
    IdeleClassGroup (𝓞 K) K ⧸ localCoefficientImage K U ≃* (𝔸f K)ˣ ⧸ (principalIdele.range ⊔ U) :=
  (QuotientGroup.quotientMulEquivOfEq (ker_finiteRayProjection K U).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (finiteRayProjection_surjective K U))

end New.OddPart.RitterWeiss
