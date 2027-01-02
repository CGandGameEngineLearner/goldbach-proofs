-- Adapted for the Goldbach Watt proof from constantterm/gln 2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474.
import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AlgebraicCurve.DivisorClassGroup
import AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.Places.MaximalIdealValuation
import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AlgebraicCurve.RatFuncPlaces

open AlgebraicCurve
theorem FermatLemmas.Dup.AlgebraicCurve.Place.mem_maximalIdeal_iff_adicValuation_lt_one {K F : Type*} [Field K] [Field F] [Algebra K F] (v : Place K F) (a : v.toValuationSubring) :
    a ∈ IsLocalRing.maximalIdeal v.toValuationSubring ↔ v.adicValuation (a : F) < 1 := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicCurve_Place_mem_maximalIdeal_iff_adicValuation_lt_one.solution
#p2m_type_eq_warn FermatLemmas.Dup.AlgebraicCurve.Place.mem_maximalIdeal_iff_adicValuation_lt_one AlgebraicCurve.Place.mem_maximalIdeal_iff_adicValuation_lt_one
