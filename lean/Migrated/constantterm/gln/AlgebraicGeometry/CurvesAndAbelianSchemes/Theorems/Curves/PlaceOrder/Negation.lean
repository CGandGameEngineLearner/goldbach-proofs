-- Adapted for the Goldbach Watt proof from constantterm/gln 2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474.
import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AlgebraicCurve.DivisorClassGroup
import AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.Places.OrderOfNegation
import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AlgebraicCurve.PlacesOverDVR

theorem FermatLemmas.Dup.AlgebraicCurve.Place.ord_neg {K F : Type*} [Field K] [Field F] [Algebra K F] (v : AlgebraicCurve.Place K F) (f : F) :
    v.ord (-f) = v.ord f := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicCurve_Place_ord_neg.solution
#p2m_type_eq_warn FermatLemmas.Dup.AlgebraicCurve.Place.ord_neg AlgebraicCurve.Place.ord_neg
