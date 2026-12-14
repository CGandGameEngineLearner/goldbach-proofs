import Conjectures.Goldbach.F8Direct.EMIntegerApprox
import Conjectures.Goldbach.F8Direct.EndpointPhase

namespace F8Direct.ApproxEndpoint
open Complex
noncomputable section

def value : ℂ := Zero1.chi.LFunction ((1/2:ℂ)+1000*I)
def approximation : ℂ := EM10.integerCharacterApprox ((1/2:ℂ)+1000*I)

theorem error_bound : ‖value-approximation‖ ≤ 1/100 := by
  have h := EM10.norm_actual_character_sub_integer_lt
    (σ := 1/2) (by norm_num) (by norm_num)
  have hn : ‖value-approximation‖ < 21/25000 := by
    simpa only [value,approximation,Complex.ofReal_div,Complex.ofReal_one,
      Complex.ofReal_ofNat] using h
  exact hn.le.trans (by norm_num)

theorem phase_of_box
    (hxlo : 31/100 ≤ approximation.re) (hxhi : approximation.re ≤ 35/100)
    (hylo : 39/100 ≤ approximation.im) (hyhi : approximation.im ≤ 43/100) :
    1/4 < value.arg/Real.pi ∧ value.arg/Real.pi < 1/3 := by
  exact EndpointPhase.arg_window_of_approximation
    (z := value) (w := approximation) error_bound hxlo hxhi hylo hyhi

end
end F8Direct.ApproxEndpoint
