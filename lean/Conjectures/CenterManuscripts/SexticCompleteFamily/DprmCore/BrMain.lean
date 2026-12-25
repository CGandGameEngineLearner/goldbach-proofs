import Conjectures.CenterManuscripts.SexticCompleteFamily.DprmCore.BrNat
import Conjectures.CenterManuscripts.SexticCompleteFamily.DprmCore.BrInt
import Conjectures.CenterManuscripts.SexticCompleteFamily.DprmCore.BrUniv
import Conjectures.CenterManuscripts.SexticCompleteFamily.DprmCore.PrMain

/- Adapted from CGandGameEngineLearner/goldbach-proofs at 6ac06bbbd (Apache-2.0). -/
/-!
The DPRM targets T1 to T5 (and T5 sub 2), assuming only bounded universal
quantifier elimination for Diophantine sets.
-/

namespace DprmCore

theorem partrecDiophStatement_of (hB : BoundedForallDioph) : PartrecDiophStatement :=
  fun _ hf => dioph_of_partrec hB hf

theorem dprm_nat (hB : BoundedForallDioph) : DPRMNat :=
  dprmNat_of (partrecDiophStatement_of hB)

theorem dprm_int (hB : BoundedForallDioph) : DPRMInt :=
  dprmInt_of_nat (dprm_nat hB)

theorem dprm_quad (hB : BoundedForallDioph) : DPRMQuadSystem :=
  dprmQuad_of_int (dprm_int hB)

theorem dprm_universal (hB : BoundedForallDioph) : DPRMUniversal :=
  dprmUniversal_of_nat (dprm_nat hB)

theorem dprm_complete (hB : BoundedForallDioph) : DPRMComplete :=
  dprmComplete_of_nat (dprm_nat hB)

theorem dprm_quad_complete (hB : BoundedForallDioph) : DPRMQuadComplete :=
  dprmQuadComplete_of_quad (dprm_quad hB)

end DprmCore
