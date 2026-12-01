import Lib.CM.TateHalfTransfer
import Lib.CM.ReflexNormTower
import Lib.ClassField.Global.ArtinMap

/-! # The reflex norm and Tate's half-transfer over the splitting field

When the model field contains all conjugates of the CM field, each mark
is fixed separately. The correction in the half-transfer is then ordinary
restriction through that embedding. Functoriality of Artin for the relative
norm identifies the two arithmetic constructions on every finite idele. -/

noncomputable section

open NumberField Finset
open scoped Classical

namespace New.CMType

variable {F : Type} [Field F] [NumberField F]

private def complexRead : (F →ₐ[ℚ] Ω) ≃ (F →ₐ[ℚ] ℂ) :=
  Equiv.ofBijective (fun ρ ↦ isComplexConj_cmConj.choose.toRatAlgHom.comp ρ)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h ↦ AlgHom.ext fun x ↦ isComplexConj_cmConj.choose.injective (DFunLike.congr_fun h x),
        by rw [AlgHom.card, AlgHom.card]⟩)

/-- The lift of the given complex embedding into the algebraic closure with
the same complex reading as the Tate representatives. -/
def tateComplexLift (φ : F →ₐ[ℚ] ℂ) : F →ₐ[ℚ] Ω := complexRead.symm φ

theorem tateComplexLift_on (φ : F →ₐ[ℚ] ℂ) (x : F) :
    isComplexConj_cmConj.choose (tateComplexLift φ x) = φ x :=
  DFunLike.congr_fun (complexRead.apply_symm_apply φ) x

variable (E : Type) [Field E] [CMType E]
local notation "L" => galoisClosureC E

/-- Absolute embeddings in the Tate product indexed by the original marked places. -/
def tateMarkEquiv : InfinitePlace E ≃ ↥(tateMarks E) where
  toFun v := ⟨tateComplexLift (Φ v).toRatAlgHom, by
    have h : isComplexConj_cmConj.choose.comp (tateComplexLift (Φ v).toRatAlgHom).toRingHom = Φ v :=
      RingHom.ext (tateComplexLift_on (Φ v).toRatAlgHom)
    simp only [tateMarks, mem_filter, mem_univ, true_and]
    change isComplexConj_cmConj.choose.comp (tateComplexLift (Φ v).toRatAlgHom).toRingHom =
      Φ (InfinitePlace.mk (isComplexConj_cmConj.choose.comp (tateComplexLift (Φ v).toRatAlgHom).toRingHom))
    rw [h, mk_Φ]⟩
  invFun ρ := InfinitePlace.mk (isComplexConj_cmConj.choose.comp ρ.val.toRingHom)
  left_inv v := by
    dsimp only
    rw [show isComplexConj_cmConj.choose.comp (tateComplexLift (Φ v).toRatAlgHom).toRingHom = Φ v from
      RingHom.ext (tateComplexLift_on _), mk_Φ]
  right_inv ρ := by
    apply Subtype.ext
    apply AlgHom.ext
    intro x
    apply isComplexConj_cmConj.choose.injective
    rw [tateComplexLift_on]
    have h := (mem_filter.mp ρ.prop).2
    exact RingHom.congr_fun h.symm x

/-- The specified copy of the splitting field in Ω. -/
abbrev tateSplittingAlgebra : Algebra L Ω := (tateComplexLift (galoisClosureC E).val).toRingHom.toAlgebra

local instance : Algebra L Ω := tateSplittingAlgebra E
variable [Algebra E Ω]

omit [Algebra E Ω] in
private theorem mark_through_splitting (v : InfinitePlace E) (x : E) :
    (tateMarkEquiv E v).val x = algebraMap L Ω (normalMark E v x) := by
  apply isComplexConj_cmConj.choose.injective
  change isComplexConj_cmConj.choose (tateComplexLift (Φ v).toRatAlgHom x) =
    isComplexConj_cmConj.choose (tateComplexLift (galoisClosureC E).val _)
  rw [tateComplexLift_on, tateComplexLift_on]
  rfl

private theorem artin_at_mark (g : Gal(Ω/L)) (y : (𝔸f L)ˣ)
    (hy : artinMap Gal(Ω/L) y = g) (v : InfinitePlace E) :
    artinMap Gal(Ω/E) (y.map (finiteNormAlong (normalMark E v))) =
      QuotientGroup.mk ((tateSystem E).correction (tateSystem E) (g.restrictScalars ℚ) (tateMarkEquiv E v).val) := by
  let _ := (normalMark E v).toAlgebra
  let ρ := (tateMarkEquiv E v).val
  have hfix : tateAction E (g.restrictScalars ℚ) ρ = ρ := by
    apply AlgHom.ext
    intro x
    change g (ρ x) = ρ x
    rw [show ρ x = _ from mark_through_splitting E v x, g.commutes]
  apply artinMap_map_adeleNorm hy (tateLift E ρ).toRingHom
  · intro x
    exact (tateLift_on E ρ x).trans (mark_through_splitting E v x)
  · intro x
    change tateLift E ρ ((tateLift E (tateAction E (g.restrictScalars ℚ) ρ)).symm
      (g (tateLift E ρ x))) = g (tateLift E ρ x)
    rw [hfix, AlgEquiv.apply_symm_apply]

/-- The exact Artin symbol of the type norm from the splitting field, for arbitrary
ramification and arbitrary finite ideles. -/
theorem tateHalfTransfer_splitting_artin (g : Gal(Ω/L)) (y : (𝔸f L)ˣ)
    (hy : artinMap Gal(Ω/L) y = g) :
    tateHalfTransfer E (g.restrictScalars ℚ) = artinMap Gal(Ω/E) (y.map (splittingFiniteNorm E)) := by
  have hprod : y.map (splittingFiniteNorm E) = ∏ v : InfinitePlace E, y.map (finiteNormAlong (normalMark E v)) := by
    apply Units.ext
    simp [splittingFiniteNorm, MonoidHom.finsetProd_apply]
  rw [hprod, map_prod, tateHalfTransfer, TateLiftSystem.product, ← prod_coe_sort]
  symm
  exact Fintype.prod_equiv (tateMarkEquiv E) _ _ (artin_at_mark E g y hy)

/-- In the reflex-field description the same class is obtained by first
taking the ordinary norm down to the reflex field. -/
theorem tateHalfTransfer_reflex_of_splitting (j : E →ₐ[ℚ] L) (g : Gal(Ω/L)) (y : (𝔸f L)ˣ)
    (hy : artinMap Gal(Ω/L) y = g) :
    tateHalfTransfer E (g.restrictScalars ℚ) =
      artinMap Gal(Ω/E) ((y.map (adeleNorm (reflexField E) L)).map (reflexFiniteNorm E j)) := by
  rw [tateHalfTransfer_splitting_artin E g y hy]
  exact congrArg (artinMap Gal(Ω/E)) (Units.ext (reflexFiniteNorm_adeleNorm E j y.val).symm)

end New.CMType
