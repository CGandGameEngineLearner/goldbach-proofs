-- Adapted for the Goldbach Watt proof from constantterm/gln 2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474.
import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AlgebraicCurve.DivisorClassGroup
import AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.Places.OrderNonnegOfMem
import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ModularCurve.FrobeniusGeometricSpecialFibre

open AlgebraicCurve
theorem FermatLemmas.Dup.AlgebraicCurve.Place.ord_nonneg_of_mem {K F : Type*} [Field K] [Field F] [Algebra K F] (v : Place K F) {f : F} (hf : f ∈ v.toValuationSubring) :
    0 ≤ v.ord f := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicCurve_Place_ord_nonneg_of_mem.solution
#p2m_type_eq_warn FermatLemmas.Dup.AlgebraicCurve.Place.ord_nonneg_of_mem AlgebraicCurve.Place.ord_nonneg_of_mem_gln0180
