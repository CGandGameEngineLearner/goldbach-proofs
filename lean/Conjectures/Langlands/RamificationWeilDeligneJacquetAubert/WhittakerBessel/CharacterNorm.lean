
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.Analysis.Complex.Basic


namespace LFInfra.WhittakerBessel

/-- Unitarity is automatic, even for characters of noncommutative groups. -/
theorem character_norm {G : Type*} [Group G] [Finite G] (χ : G →* ℂˣ) (x : G) :
    ‖(χ x : ℂ)‖ = 1 :=
  (((Units.coeHom ℂ).comp χ).isOfFinOrder (isOfFinOrder_of_finite x)).norm_eq_one

end LFInfra.WhittakerBessel
