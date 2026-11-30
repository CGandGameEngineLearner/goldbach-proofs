import Lib.CM.Colmez.FaltingsHeightExists
import Lib.Shimura.AbelianScheme.GenericOverlap
import New.Derivatives.Vacuum.CubicalFibreUniformisationIso

/-! # The relative dimension from one complex fibre of an integral CM model -/

noncomputable section
open CategoryTheory AlgebraicGeometry CommRingCat NumberField MonoidalCategory CartesianMonoidalCategory
namespace New.Arakelov

variable {K : Type} [Field K] {A : Over (Spec (of (𝓞 K)))} [IsAbelianScheme A]
  {κ : Type} [Finite κ] {N : LineBundle A.left κ} (hN : N.IsProjEmbedding A.hom)
  {B : Over (Spec (of ℂ))} [AddObj B] {O : Type} [Ring O] [ModuleObj O A] [ModuleObj O B]
  {η : K →+* ℂ} {p : (Over.map (complexBase η)).obj B ⟶ A}
  (hp : IsGroupBaseChange (R := O) (complexBase η) p) {W : Type} [FinComplexSpace W]

include hp hN in
/-- A projective abelian scheme over the integers of a number field has
relative dimension equal to the complex dimension of a uniformising space
of one identified complex fibre. -/
theorem smoothOfRelativeDimension_of_complexFibre (u : Uniformisation B W) :
    SmoothOfRelativeDimension (Module.finrank ℂ W) A.hom := by
  classical
  let b := complexBase η
  let hbc := Variety.isGroupBaseChange_counit (O := O) (A := A) b
  obtain ⟨e, he, _⟩ := ModelDescent.exists_linearIso_over_model hp hbc
  let u' := u.ofIso e (fun x y ↦ add_comp x y e.hom)
  have denseBase : IsDenseFamily (fun _ : Unit ↦ b) := by
    have hi : Function.Injective (η.comp (algebraMap (𝓞 K) K)) := fun _ _ h ↦ Subtype.ext (η.injective h)
    have h := (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical
      (η.comp (algebraMap (𝓞 K) K))).mpr (by rw [(RingHom.injective_iff_ker_eq_bot _).mp hi]; exact bot_le)
    apply h.mono
    rintro _ ⟨x, rfl⟩
    exact ⟨(), congrArg b (Subsingleton.elim _ x)⟩
  have denseA : IsDenseFamily (fun y : Over.mk b ⟶ A ↦ y.left) :=
    denseBase.of_fibres A.hom (fun _ y hy ↦ ⟨Over.homMk y hy, rfl⟩)
  apply AddObj.smoothOfRelativeDimension_of_fibres denseA
  intro _ n hn
  obtain ⟨v⟩ : Nonempty (Uniformisation ((Over.pullback b).obj A) (Fin n → ℂ)) :=
    (hN.of_isPullback hbc.isPullback).nonempty_uniformisation hn
  have hcard := (v.card_torsion (m := 2) (by decide)).symm.trans (u'.card_torsion (m := 2) (by decide))
  have h := Nat.pow_right_injective (by decide : 2 ≤ 2) hcard
  rw [Module.finrank_fin_fun] at h
  omega

end New.Arakelov
