import Conjectures.Goldbach.KcTargetThm12Existence.InteriorPrimeAP
import Conjectures.Goldbach.GrhProgressionError
import Main

namespace TriangleDensity

theorem ap_input : ∃ C : ℝ, 0 < C ∧ KcSieveInterior.ProgressionEstimate C :=
  KcSieveInterior.progressionEstimate_of_psi
    (Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re)

end TriangleDensity
