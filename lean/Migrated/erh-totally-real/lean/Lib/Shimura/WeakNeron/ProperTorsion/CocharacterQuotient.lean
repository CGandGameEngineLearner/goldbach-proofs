import Lib.Shimura.WeakNeron.ProperTorsion.CocharacterCriterion
import Lib.Shimura.WeakNeron.ProperTorsion.TorusImage.Image
import Lib.Shimura.WeakNeron.ProperTorsion.TorusQuotient.SmoothQuotient

/-! # Quotient by the image of a nontrivial cocharacter -/

noncomputable section
open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
namespace New.WeakNeron.ProperTorsion

/-- The quotient map is a torsor under a positive-dimensional split torus. -/
theorem cocharacterQuotient : CocharacterQuotient := by
  intro k _ _ G _ hG ⟨f, hf, hn⟩
  obtain ⟨X, _, _, _, i, ρ, hi, _, _, e, hc⟩ :=
    TorusImage.exists_factor_goodOpen k G hG (ULift.{0} ℤ) f hf
  obtain ⟨B, _, q, hq⟩ := TorusQuotientGlue.main k G hG X i hi hc
  refine ⟨X, inferInstance, inferInstance, inferInstance, B, inferInstance, i, q, hq, ?_⟩
  by_contra! hr
  have : Subsingleton X := Module.finrank_zero_iff.mp (Nat.eq_zero_of_le_zero hr)
  have hρ : ρ = 1 := by
    apply (splitTorusPointsEquiv (Spec (.of k)) X _).injective
    refine MonoidHom.ext fun a => ?_
    have ha : a = 1 := by
      show a = Multiplicative.ofAdd 0
      rw [← ofAdd_toAdd a, Subsingleton.elim (Multiplicative.toAdd a) 0]
    rw [ha, map_one, map_one]
  exact hn (by rw [← e, hρ, MonObj.one_comp])

end New.WeakNeron.ProperTorsion
