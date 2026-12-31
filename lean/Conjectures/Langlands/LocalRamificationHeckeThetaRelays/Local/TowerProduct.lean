import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.FiberPolynomial
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.RingTheory.Valuation.Extension

namespace LanglandsBCKit.LocalInterfaces

/-! Serre's product over lifts. One inequality uses integral interpolation,
the other descends the coefficients of a fiber polynomial. The argument
takes place before any normalization of the two valuation groups. -/

noncomputable section
namespace LanglandsBCLocal.Local.Tower

open Polynomial ValuativeRel FiberPolynomial
variable {K L E : Type*} [Field K] [Field L] [Field E] [Algebra K L] [Algebra K E]
  [Algebra L E] [IsScalarTower K L E] [IsGalois K L]
  [FiniteDimensional K E] [IsGalois K E]
  [ValuativeRel L] [ValuativeRel E]
  [(valuation L).HasExtension (valuation E)]

abbrev restriction (K L E : Type*) [Field K] [Field L] [Field E] [Algebra K L] [Algebra K E]
    [Algebra L E] [IsScalarTower K L E] [IsGalois K L] :
    (E ≃ₐ[K] E) →* (L ≃ₐ[K] L) := AlgEquiv.restrictNormalHom L

variable {z : (E ≃ₐ[K] E) → integers E}
  (hz : ∀ s g, (s : E ≃ₐ[K] E) (z g) = (z (s*g) : E))
  (h : Interpolates z)

omit [FiniteDimensional K E] [IsGalois K E] [ValuativeRel L] [ValuativeRel E]
  [(valuation L).HasExtension (valuation E)] in
theorem commutes (s : E ≃ₐ[K] E) (u : L) :
    s (algebraMap L E u) = algebraMap L E (restriction K L E s u) :=
  (s.restrictNormal_commutes L u).symm

include hz in
theorem coeffOver (n : ℕ) :
    ∃ y : L, valuation L y ≤ 1 ∧
      algebraMap L E y = (fieldPoly (restriction K L E) z 1).coeff n := by
  let _ := IsGalois.tower_top_of_isGalois K L E
  let _ := FiniteDimensional.right K L E
  suffices (fieldPoly (restriction K L E) z 1).coeff n ∈ Set.range (algebraMap L E) by
    obtain ⟨y,hy⟩ := this
    refine ⟨y,?_,hy⟩
    rw [← Valuation.HasExtension.val_map_le_one_iff (valuation L) (valuation E),hy]
    exact integralCoeff _ _ _ _
  rw [IsGalois.mem_range_algebraMap_iff_fixed]
  intro a
  let b := a.restrictScalars K
  have e : restriction K L E b = 1 := by
    ext u
    apply (algebraMap L E).injective
    rw [← commutes]
    exact a.commutes _
  have eq := equivariant (restriction K L E) z b b.toAlgHom.toRingHom (hz b)
  rw [e] at eq
  have ec := congrArg (fun p : E[X] => p.coeff n) eq
  rw [coeff_map] at ec
  exact ec

omit [FiniteDimensional K E] in
include h in
theorem restrictStable (t : L ≃ₐ[K] L) (u : L) (hu : valuation L u ≤ 1) :
    valuation L (t u) ≤ 1 := by
  obtain ⟨a,rfl⟩ := (AlgEquiv.restrictNormalHom_surjective E) t
  rw [← Valuation.HasExtension.val_map_le_one_iff (valuation L) (valuation E)]
  change valuation E (algebraMap L E (restriction K L E a u)) ≤ _
  rw [← commutes]
  exact h.stable a ((Valuation.HasExtension.val_map_le_one_iff _ _ _).mpr hu)

include h in
theorem lowerBound (t : L ≃ₐ[K] L) (u : L) (hu : valuation L u ≤ 1) :
    valuation E (algebraMap L E (t u - u)) ≤
      valuation E ((fieldPoly (restriction K L E) z t).eval (z 1 : E)) := by
  let i := algebraMap L E
  obtain ⟨p,hp⟩ := h (i u) ((Valuation.HasExtension.val_map_le_one_iff _ _ _).mpr hu)
  let c : integers E := ⟨i (t u),(Valuation.HasExtension.val_map_le_one_iff (valuation L) (valuation E) _).mpr
    (restrictStable h t u hu)⟩
  have hc (j : Over (restriction K L E) t) : p.eval (z j.val) = c := by
    apply Subtype.ext
    change (integers E).subtype (p.eval (z j.val)) = algebraMap L E (t u)
    rw [hp,commutes,j.property]
  have he := lower (restriction K L E) z t h.injective p c hc
  rw [hp, AlgEquiv.one_apply, Valuation.map_sub_swap] at he
  rw [map_sub]
  exact he

include hz h in
theorem productFormula (t : L ≃ₐ[K] L) (u : L) (hu : valuation L u ≤ 1)
    (hmax : ∀ y : L, valuation L y ≤ 1 → valuation L (t y - y) ≤ valuation L (t u - u)) :
    let _ := Fintype.ofFinite (Over (restriction K L E) t)
    (∏ j : Over (restriction K L E) t, valuation E ((z j.val : E) - z 1)) =
      valuation E (algebraMap L E (t u - u)) := by
  intro ft
  rw [← value (restriction K L E) z t]
  refine le_antisymm ?_ (lowerBound h t u hu)
  let r := restriction K L E
  let f := fieldPoly r z
  have he : eval (z 1 : E) (f t - f 1) = eval (z 1 : E) (f t) := by
    rw [eval_sub,first,sub_zero]
  rw [← he]
  apply evalBound
  intro n
  obtain ⟨s,hs⟩ := (AlgEquiv.restrictNormalHom_surjective E) t
  obtain ⟨y,hy,ey⟩ := coeffOver hz (L := L) n
  have eq := equivariant r z s s.toAlgHom.toRingHom (hz s)
  change r s = t at hs
  rw [hs] at eq
  change algebraMap L E y = (fieldPoly r z 1).coeff n at ey
  dsimp only [f]
  rw [coeff_sub,← eq,coeff_map,← ey]
  change valuation E (s (algebraMap L E y) - algebraMap L E y) ≤ _
  rw [commutes,show restriction K L E s = t from hs,← map_sub]
  exact (Valuation.HasExtension.val_map_le_iff _ _ _ _).mpr (hmax y hy)

end LanglandsBCLocal.Local.Tower
end

end LanglandsBCKit.LocalInterfaces
