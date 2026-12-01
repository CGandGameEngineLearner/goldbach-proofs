import New.Derivatives.Vacuum.PhysicalCMVariety
import New.Derivatives.Vacuum.IdempotentKernelBaseChange

/-!
# The physical CM variety as a tensor product, and its models

`P.cmVariety s` is constructed as the kernel of the idempotent `matEnd (P.stageMatrix s 1)` of the
power `(P.cmBase)^(P.stageRank s + 1)` of the single variety `P.cmBase` of the integers of the
bottom stage `P.E 0`. This file names the inclusion and the retraction, and proves that a model of
`P.cmBase` over a base gives a model of every `P.cmVariety s` over the same base.

## Main definitions and statements

* `New.Parameters.cmVarietyInclusion`, `New.Parameters.cmVarietyRetraction`,
  `New.Parameters.cmVariety_splitting`: `P.cmVariety s` as a direct factor of the power
  `(P.cmBase)^(P.stageRank s + 1)`.
* `New.Parameters.exists_stageModel_of_baseModel`: a model of `P.cmBase`, with the action of the
  integers of `P.E 0`, over a locally noetherian base gives a model of `P.cmVariety s` with the
  action of the integers of `P.E s`, as the kernel of the same idempotent matrix, with its
  inclusion in and retraction from the power of the model.
* `New.Parameters.exists_integralStageModel_of_baseModel`: the case of the ring of integers of a
  number field.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory NumberField New New.Space New.ThetaTori
  New.Variety New.PointFn

namespace New.Parameters

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k] (P : Parameters k)
  (s : ℕ)

/-- The inclusion of `P.cmVariety s` in the power `(P.cmBase)^(P.stageRank s + 1)` of the variety
of the integers of the bottom stage: `P.cmVariety s` is the kernel of the idempotent
`matEnd (P.stageMatrix s 1)`. -/
def cmVarietyInclusion : P.cmVariety s ⟶ powObj P.cmBase (P.stageRank s) :=
  (P.exists_halfIdeal_abelianVariety s).choose_spec.choose_spec.choose_spec.choose_spec
    |>.choose_spec.choose_spec.choose_spec.2.2.2.2.2.choose

/-- The retraction of the power `(P.cmBase)^(P.stageRank s + 1)` onto `P.cmVariety s`. -/
def cmVarietyRetraction : powObj P.cmBase (P.stageRank s) ⟶ P.cmVariety s :=
  (P.exists_halfIdeal_abelianVariety s).choose_spec.choose_spec.choose_spec.choose_spec
    |>.choose_spec.choose_spec.choose_spec.2.2.2.2.2.choose_spec.choose

/-- **`P.cmVariety s` is a direct factor of a power of `P.cmBase`.** The inclusion is a closed
immersion; the inclusion and the retraction are homomorphisms; the retraction followed by the
inclusion is the idempotent `matEnd (P.stageMatrix s 1)`, the inclusion followed by the retraction
is the identity; and an integer `c` of `P.E s` acts on `P.cmVariety s` through
`matEnd (P.stageMatrix s c)`. -/
theorem cmVariety_splitting :
    IsClosedImmersion (P.cmVarietyInclusion s).left ∧ IsAdditive (P.cmVarietyInclusion s) ∧
      IsAdditive (P.cmVarietyRetraction s) ∧
      P.cmVarietyRetraction s ≫ P.cmVarietyInclusion s = matEnd (P.stageMatrix s 1) ∧
      P.cmVarietyInclusion s ≫ P.cmVarietyRetraction s = 𝟙 (P.cmVariety s) ∧
      ∀ {T' : Over (Spec (CommRingCat.of ℂ))} (c : 𝓞 (P.E s)) (x : T' ⟶ P.cmVariety s),
        (c • x) ≫ P.cmVarietyInclusion s =
          x ≫ P.cmVarietyInclusion s ≫ matEnd (P.stageMatrix s c) :=
  (P.exists_halfIdeal_abelianVariety s).choose_spec.choose_spec.choose_spec.choose_spec
    |>.choose_spec.choose_spec.choose_spec.2.2.2.2.2.choose_spec.choose_spec

/-- **A model of `P.cmBase` gives a model of every stage variety.** Let `S` be a locally
noetherian scheme with a complex point `b`, and `A₀` an abelian scheme over `S` with an action of
the integers of `P.E 0` whose complex fibre is identified, compatibly with that action, with
`P.cmBase`. Then for every stage `s` the kernel `B` of the idempotent `matEnd (P.stageMatrix s 1)`
of the power `A₀^(P.stageRank s + 1)` is an abelian scheme over `S` with an action of the integers
of `P.E s` — with its inclusion `ι` (a closed immersion) and retraction `π`, both homomorphisms
over `S`, `π ≫ ι = matEnd (P.stageMatrix s 1)`, `ι ≫ π = 𝟙` — and its complex fibre is identified
with `P.cmVariety s` by an isomorphism `e`, linear over the integers of `P.E s`, that matches the
components of the inclusions. -/
theorem exists_stageModel_of_baseModel {S : Scheme} [IsLocallyNoetherian S]
    (b : Spec (CommRingCat.of ℂ) ⟶ S) (A₀ : Over S) [IsAbelianScheme A₀]
    [ModuleObj (𝓞 (P.E 0)) A₀] (e₀ : P.cmBase ≅ (Over.pullback b).obj A₀)
    [IsLinear (R := 𝓞 (P.E 0)) e₀.hom] :
    ∃ (B : Over S) (_ : IsAbelianScheme B) (_ : ModuleObj (𝓞 (P.E s)) B)
      (ι : B ⟶ powObj A₀ (P.stageRank s)) (π : powObj A₀ (P.stageRank s) ⟶ B)
      (e : P.cmVariety s ≅ (Over.pullback b).obj B),
      IsClosedImmersion ι.left ∧ IsAdditive ι ∧ IsAdditive π ∧
      π ≫ ι = matEnd (P.stageMatrix s 1) ∧ ι ≫ π = 𝟙 B ∧
      (∀ {T : Over S} (c : 𝓞 (P.E s)) (x : T ⟶ B),
        (c • x) ≫ ι = x ≫ ι ≫ matEnd (P.stageMatrix s c)) ∧
      IsLinear (R := 𝓞 (P.E s)) e.hom ∧
      ∀ j : Fin (P.stageRank s + 1),
        e.hom ≫ (Over.pullback b).map (ι ≫ powProj (P.stageRank s) j) =
          P.cmVarietyInclusion s ≫ powProj (P.stageRank s) j ≫ e₀.hom := by
  obtain ⟨-, hi_add, -, hρi, hiρ, h_act⟩ := P.cmVariety_splitting s
  exact exists_idempotentKernel_baseChange b A₀ e₀ (P.stageMatrix s) (P.stageMatrix_add s)
    (P.stageMatrix_mul s) (P.cmVarietyInclusion s) (P.cmVarietyRetraction s) hρi hiρ
    fun c x ↦ h_act c x

/-- **A model of `P.cmBase` over the integers of a number field gives a model of every stage
variety.** The case of `New.Parameters.exists_stageModel_of_baseModel` for the ring of integers
of a number field `K ⊆ ℂ`: from an abelian scheme `A₀` over `𝓞 K` with an action of the integers
of `P.E 0` and a linear identification of its complex fibre with `P.cmBase`, an abelian scheme `B`
over `𝓞 K` with an action of the integers of `P.E s` and a linear identification of its complex
fibre with `P.cmVariety s`. -/
theorem exists_integralStageModel_of_baseModel {K : IntermediateField ℚ ℂ} [NumberField K]
    (A₀ : Over (Spec (CommRingCat.of (𝓞 K)))) [IsAbelianScheme A₀] [ModuleObj (𝓞 (P.E 0)) A₀]
    (e₀ : P.cmBase ≅ (Over.pullback (ERH.VacuumDescent.CubicalFibreModel.complexBase K.val.toRingHom)).obj A₀)
    [IsLinear (R := 𝓞 (P.E 0)) e₀.hom] :
    ∃ (B : Over (Spec (CommRingCat.of (𝓞 K)))) (_ : IsAbelianScheme B)
      (_ : ModuleObj (𝓞 (P.E s)) B)
      (e : P.cmVariety s ≅ (Over.pullback (ERH.VacuumDescent.CubicalFibreModel.complexBase K.val.toRingHom)).obj B),
      IsLinear (R := 𝓞 (P.E s)) e.hom := by
  obtain ⟨B, hB, hR, -, -, e, -, -, -, -, -, -, he, -⟩ :=
    P.exists_stageModel_of_baseModel s (ERH.VacuumDescent.CubicalFibreModel.complexBase K.val.toRingHom) A₀ e₀
  exact ⟨B, hB, hR, e, he⟩

end New.Parameters
