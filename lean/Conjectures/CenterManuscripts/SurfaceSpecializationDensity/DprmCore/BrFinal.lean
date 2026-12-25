import Conjectures.CenterManuscripts.SurfaceSpecializationDensity.DprmCore.BrMain
import Conjectures.CenterManuscripts.SurfaceSpecializationDensity.DprmCore.BrClose

/-!
Hypothesis free DPRM targets. Compile only after `BrClose.lean` (agent A)
provides `DprmCore.boundedForallDioph : BoundedForallDioph`.
-/

namespace DprmCore

theorem partrecDiophStatement' : PartrecDiophStatement :=
  partrecDiophStatement_of boundedForallDioph

/-- T1. -/
theorem dprm_nat' : DPRMNat := dprm_nat boundedForallDioph

/-- T2. -/
theorem dprm_int' : DPRMInt := dprm_int boundedForallDioph

/-- T3. -/
theorem dprm_quad' : DPRMQuadSys := dprm_quad boundedForallDioph

/-- T4. -/
theorem dprm_universal' : DPRMUniversal := dprm_universal boundedForallDioph

/-- T5. -/
theorem dprm_complete' : DPRMComplete := dprm_complete boundedForallDioph

/-- T5 sub 2. -/
theorem dprm_quad_complete' : DPRMQuadComplete := dprm_quad_complete boundedForallDioph

/-- T5 sub 2, under the name used in FINALIZE.md. -/
theorem dprm_complete_quad : DPRMQuadComplete := dprm_quad_complete boundedForallDioph

end DprmCore
