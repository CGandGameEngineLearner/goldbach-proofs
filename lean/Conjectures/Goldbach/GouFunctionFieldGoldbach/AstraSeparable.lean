import Mathlib.RingTheory.Etale.Field
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraSeparable
section
section
universe u v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace FieldTheory


def etaleSubalgebraDiagram (K : Type u) (L : Type v) [Field K] [Field L]
    [Algebra K L] :
    {A : Subalgebra K L // Algebra.Etale K A ∧ A.FG} ⥤ CommRingCat :=
  { obj := fun A => CommRingCat.of A.1
    map := fun {A B} f =>
      CommRingCat.ofHom (Subalgebra.inclusion (leOfHom f)).toRingHom
    map_id := by intros; ext; rfl
    map_comp := by intros; ext; rfl }


def etaleSubalgebraCocone (K : Type u) (L : Type v) [Field K] [Field L]
    [Algebra K L] : Cocone (etaleSubalgebraDiagram K L) :=
  { pt := CommRingCat.of L
    ι :=
      { app := fun A => CommRingCat.ofHom A.1.val.toRingHom
        naturality := by intros; ext; rfl } }





theorem separable_extension_is_filtered_colimit_etale
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    [Algebra.IsSeparable K L] :
    Nonempty {A : Subalgebra K L // Algebra.Etale K A ∧ A.FG} ∧
      Directed (· ≤ ·)
        (fun A : {A : Subalgebra K L // Algebra.Etale K A ∧ A.FG} => A.1) ∧
      (∀ x : L, ∃ A : {A : Subalgebra K L // Algebra.Etale K A ∧ A.FG}, x ∈ A.1) ∧
      Nonempty (IsColimit (etaleSubalgebraCocone K L)) ∧
      Nonempty (IsLimit (Scheme.Spec.mapCone (etaleSubalgebraCocone K L).op)) ∧
      (∀ A : {A : Subalgebra K L // Algebra.Etale K A ∧ A.FG},
        Algebra.Etale K A.1) ∧
      (∀ (A B : {A : Subalgebra K L // Algebra.Etale K A ∧ A.FG}) (f : B ⟶ A),
        IsAffineHom
        (Spec.map (CommRingCat.ofHom
          (Subalgebra.inclusion (leOfHom f)).toRingHom))) := by
  classical
  let S := {A : Subalgebra K L // Algebra.Etale K A ∧ A.FG}
  have finite_cover (s : Finset L) : ∃ A : S, ∀ x ∈ s, x ∈ A.1 := by
    let F := IntermediateField.adjoin K (s : Set L)
    have : Algebra.IsSeparable K F := Algebra.IsSeparable.of_algHom _ _ F.val
    have : FiniteDimensional K F :=
      IntermediateField.finiteDimensional_adjoin fun _ _ ↦ Algebra.IsIntegral.isIntegral _
    have he : Algebra.Etale K F := ⟨Algebra.FormallyEtale.of_isSeparable K F,
      Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩
    have hfg : F.toSubalgebra.FG :=
      F.toSubalgebra.fg_iff_finiteType.mpr (inferInstanceAs (Algebra.FiniteType K F))
    exact ⟨⟨F.toSubalgebra, he, hfg⟩, fun _ hx ↦ IntermediateField.subset_adjoin K (s : Set L) hx⟩
  have hne : Nonempty S := by
    obtain ⟨A, _⟩ := finite_cover ∅
    exact ⟨A⟩
  have hdir : Directed (· ≤ ·) (fun A : S ↦ A.1) := by
    intro A B
    obtain ⟨s, hs⟩ := A.2.2
    obtain ⟨t, ht⟩ := B.2.2
    obtain ⟨C, hC⟩ := finite_cover (s ∪ t)
    refine ⟨C, ?_, ?_⟩
    · change A.1 ≤ C.1
      rw [← hs]
      exact Algebra.adjoin_le fun x hx ↦ hC x (Finset.mem_union.mpr (Or.inl hx))
    · change B.1 ≤ C.1
      rw [← ht]
      exact Algebra.adjoin_le fun x hx ↦ hC x (Finset.mem_union.mpr (Or.inr hx))
  have hcover : ∀ x : L, ∃ A : S, x ∈ A.1 := by
    intro x
    obtain ⟨A, hA⟩ := finite_cover {x}
    exact ⟨A, hA x (Finset.mem_singleton_self x)⟩
  let := hne
  let : IsDirectedOrder S := ⟨hdir⟩
  have hc : IsColimit (etaleSubalgebraCocone K L) := by
    let : ReflectsColimitsOfShape S (forget CommRingCat) :=
      reflectsColimitsOfShape_of_reflectsIsomorphisms
    apply isColimitOfReflects (forget CommRingCat)
    apply Types.FilteredColimit.isColimitOf'
    · intro x
      obtain ⟨A, hx⟩ := hcover x
      exact ⟨A, ⟨x, hx⟩, rfl⟩
    · intro A x y hxy
      refine ⟨A, 𝟙 A, ?_⟩
      exact Subtype.ext hxy
  refine ⟨hne, hdir, hcover, ⟨hc⟩, ?_, fun A ↦ A.2.1, ?_⟩
  · exact ⟨isLimitOfPreserves Scheme.Spec hc.op⟩
  · intro A B f
    infer_instance

end FieldTheory



end
end
