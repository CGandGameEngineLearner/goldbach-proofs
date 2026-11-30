import Lib.Shimura.AbelianScheme.IsogenyFlatness
import Lib.Shimura.ArcExtension

/-! # Identifying the targets of étale isogenies by their complex kernels -/

noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AddMonObj
namespace New.Variety

variable {O : Type} [Ring O]
variable {G A B : Over (Spec (.of ℂ))} [IsAbelianScheme G] [IsAbelianScheme A] [IsAbelianScheme B]
    [ModuleObj O G] [ModuleObj O A] [ModuleObj O B]

/-- For an étale quotient over the complex numbers, vanishing on the
ordinary complex kernel suffices for a homomorphism to factor algebraically. -/
theorem linear_descent_of_complex_kernel (q : G ⟶ A) [IsLinear (R := O) q] [IsIsogeny q] [Etale q.left]
    (f : G ⟶ B) [IsLinear (R := O) f] (ker : ∀ x : ComplexPoint G, x ≫ q = 0 → x ≫ f = 0) :
    ∃ d : A ⟶ B, IsLinear (R := O) d ∧ q ≫ d = f := by
  let z := ζ[A]
  let Z : Over (Spec (.of ℂ)) := Over.mk (pullback.snd q.left z.left)
  let i : Z ⟶ G := Over.homMk (pullback.fst q.left z.left) (by
    change pullback.fst q.left z.left ≫ G.hom = pullback.snd q.left z.left
    rw [← q.w, ← Category.assoc, pullback.condition, Category.assoc, z.w]
    exact Category.comp_id _)
  have iq : i ≫ q = 0 := by
    apply eq_zero_iff_factors_zero_section.mpr
    exact ⟨Z.hom, (pullback.condition (f := q.left) (g := z.left)).symm⟩
  have : Smooth Z.hom := inferInstanceAs (Smooth (pullback.snd q.left z.left))
  have : IsProper Z.hom := inferInstanceAs (IsProper (pullback.snd q.left z.left))
  have pts := isSeparatingFamily_atGeneric_of_surjective (A := Z) (Function.surjective_id (α := ComplexPoint Z))
  rw [atGeneric_eq] at pts
  have if' : i ≫ f = 0 := pts.hom_ext fun x ↦ by
    rw [← Category.assoc, comp_zero]
    exact ker _ (by rw [Category.assoc, iq, comp_zero])
  obtain ⟨d, add, hd⟩ := exists_isAdditive_comp_eq_of_isIsogeny q f (by
    intro S _ _ _ _ _ y hy
    have zero : y.left ≫ q.left = (specOver ℂ S).hom ≫ z.left := congrArg CommaMorphism.left hy
    let l : specOver ℂ S ⟶ Z := Over.homMk (pullback.lift y.left (specOver ℂ S).hom zero) (pullback.lift_snd ..)
    have e : l ≫ i = y := Over.OverMorphism.ext (pullback.lift_fst ..)
    rw [← e, Category.assoc, if', comp_zero])
  have : Epi q.left := Flat.epi_of_flat_of_surjective _
  have : Epi q := Over.epi_of_epi_left _
  refine ⟨d, ⟨fun a ↦ (cancel_epi q).mp ?_⟩, hd⟩
  rw [← Category.assoc, ModuleObj.comp_smul, Category.comp_id, ← IsLinear.smul_id_comp (f := q) a,
    Category.assoc, hd, IsLinear.smul_comp, Category.id_comp, ModuleObj.comp_smul, hd]

/-- Two finite étale linear quotients of the same group with equal complex
kernels have linearly isomorphic targets, compatibly with both quotient maps. -/
theorem iso_of_same_complex_kernel (q : G ⟶ A) [IsLinear (R := O) q] [IsIsogeny q] [Etale q.left]
    (f : G ⟶ B) [IsLinear (R := O) f] [IsIsogeny f] [Etale f.left]
    (same : ∀ x : ComplexPoint G, x ≫ q = 0 ↔ x ≫ f = 0) :
    ∃ e : A ≅ B, IsLinear (R := O) e.hom ∧ q ≫ e.hom = f := by
  obtain ⟨d, hd, hq⟩ := linear_descent_of_complex_kernel q f fun x ↦ (same x).mp
  obtain ⟨c, _, hf⟩ := linear_descent_of_complex_kernel f q fun x ↦ (same x).mpr
  have : Epi q.left := Flat.epi_of_flat_of_surjective _
  have : Epi f.left := Flat.epi_of_flat_of_surjective _
  have : Epi q := Over.epi_of_epi_left _
  have : Epi f := Over.epi_of_epi_left _
  refine ⟨⟨d,c,(cancel_epi q).mp ?_,(cancel_epi f).mp ?_⟩,hd,hq⟩
  · rw [← Category.assoc, hq, hf, Category.comp_id]
  · rw [← Category.assoc, hf, hq, Category.comp_id]

end New.Variety
