-- Adapted for the Goldbach Watt proof from constantterm/gln 2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474.
import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AlgebraicCurve.DivisorClassGroup
import AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.Places.MemIffValuationLeOne
import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AlgebraicCurve.RatFuncPlaces

open AlgebraicCurve
theorem FermatLemmas.Dup.AlgebraicCurve.Place.mem_iff_adicValuation_le_one {K F : Type*} [Field K] [Field F] [Algebra K F] (v : Place K F) {f : F} :
    f ∈ v.toValuationSubring ↔ v.adicValuation f ≤ 1 := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicCurve_Place_mem_iff_adicValuation_le_one.solution
#p2m_type_eq_warn FermatLemmas.Dup.AlgebraicCurve.Place.mem_iff_adicValuation_le_one AlgebraicCurve.Place.mem_iff_adicValuation_le_one_gln0043
