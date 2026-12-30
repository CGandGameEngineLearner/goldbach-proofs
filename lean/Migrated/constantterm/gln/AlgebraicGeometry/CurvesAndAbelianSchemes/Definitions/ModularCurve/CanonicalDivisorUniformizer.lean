-- Adapted for the Goldbach Watt proof from constantterm/gln 2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474.
import Mathlib
import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ModularCurve.CanonicalDivisor

set_option autoImplicit false

open KaehlerDifferential

noncomputable section

namespace AlgebraicCurve

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

namespace Place

variable (v : Place K F)

def uniformizer_gln0176 : F :=
  ((IsDiscreteValuationRing.exists_irreducible v.toValuationSubring).choose : F)

theorem ord_uniformizer_gln0176 : v.ord v.uniformizer_gln0176 = 1 := by
  have hirr := (IsDiscreteValuationRing.exists_irreducible v.toValuationSubring).choose_spec
  simpa [uniformizer_gln0176] using v.ord_coe_irreducible hirr

theorem uniformizer_ne_zero_gln0176 : v.uniformizer_gln0176 ≠ 0 := by
  intro h
  simpa [h, v.ord_zero] using v.ord_uniformizer_gln0176

theorem dCoord_eq : v.dCoord = KaehlerDifferential.D K F v.uniformizer_gln0176 := rfl

end Place

end AlgebraicCurve

end
