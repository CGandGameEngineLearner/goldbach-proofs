import Conjectures.Goldbach.F8Direct.CountCoarseBinding
import Conjectures.Goldbach.F8Direct.CountMainTerm
import Conjectures.Goldbach.F8Direct.ApproxEndpoint

namespace F8Direct.CountBinding
open Complex Set
noncomputable section

theorem main_term_1000_bounds :
    (164518/100:ℝ) ≤ mainTerm 1000 ∧ mainTerm 1000 ≤ 164519/100 := by
  exact CountMainTerm.main_term_bounds

theorem count_1000_of_endpoint_box
    (htop : ∀ σ ∈ uIcc (1/2:ℝ) (5/4:ℝ),
      0 < (Zero1.chi.LFunction ((σ:ℂ)+1000*I)).re)
    (hbox : 31/100 ≤ ApproxEndpoint.approximation.re ∧
      ApproxEndpoint.approximation.re ≤ 35/100 ∧
      39/100 ≤ ApproxEndpoint.approximation.im ∧
      ApproxEndpoint.approximation.im ≤ 43/100) :
    count 1000 = 1646 := by
  have hp := ApproxEndpoint.phase_of_box hbox.1 hbox.2.1 hbox.2.2.1 hbox.2.2.2
  have he : |(count 1000 : ℝ) - (mainTerm 1000 +
      2*(ApproxEndpoint.value.arg/Real.pi))| ≤ 61/100 :=
    phase_error_high (by norm_num) (by simpa using htop)
  exact EndpointPhase.unique_integer_coarse _ _ _
    main_term_1000_bounds.1 main_term_1000_bounds.2 hp.1 hp.2 he

end
end F8Direct.CountBinding
