import Conjectures.Goldbach.F8Direct.CountBinding
import Conjectures.Goldbach.F8Direct.HighGammaPhase
import Conjectures.Goldbach.F8Direct.EndpointPhase

namespace F8Direct.CountBinding
open Complex Set
noncomputable section

theorem phase_error_high {T : ℝ} (hT : 4 ≤ T)
    (htop : ∀ σ ∈ uIcc (1/2:ℝ) (5/4:ℝ),
      0 < (Zero1.chi.LFunction ((σ:ℂ)+T*I)).re) :
    |(count T : ℝ) - (mainTerm T +
      2*((Zero1.chi.LFunction ((1/2:ℂ)+T*I)).arg/Real.pi))| ≤ 61/100 := by
  have he := HighGammaPhase.odd_gamma_phase_error_high hT
  have ht : 0 < T := by linarith
  have hm : mainTerm T = (T/Real.pi)*Real.log (3/Real.pi) +
      (T/Real.pi)*Real.log (T/(2*Real.exp 1)) := by
    unfold mainTerm
    rw [show 3*T/(2*Real.pi*Real.exp 1) =
      (3/Real.pi)*(T/(2*Real.exp 1)) by ring,
      Real.log_mul (by positivity) (by positivity)]
    ring
  rw [exact_phase (by linarith) htop,hm]
  dsimp only [oddPhase]
  convert he using 1 <;> ring

theorem count_1000_of_coarse_certificates
    (htop : ∀ σ ∈ uIcc (1/2:ℝ) (5/4:ℝ),
      0 < (Zero1.chi.LFunction ((σ:ℂ)+1000*I)).re)
    (hmlo : (164518/100:ℝ) ≤ mainTerm 1000)
    (hmhi : mainTerm 1000 ≤ 164519/100)
    (hbox : 30/100 ≤ (Zero1.chi.LFunction ((1/2:ℂ)+1000*I)).re ∧
      (Zero1.chi.LFunction ((1/2:ℂ)+1000*I)).re ≤ 36/100 ∧
      38/100 ≤ (Zero1.chi.LFunction ((1/2:ℂ)+1000*I)).im ∧
      (Zero1.chi.LFunction ((1/2:ℂ)+1000*I)).im ≤ 44/100) :
    count 1000 = 1646 := by
  have hp := EndpointPhase.arg_window_of_box hbox.1 hbox.2.1 hbox.2.2.1 hbox.2.2.2
  exact EndpointPhase.unique_integer_coarse _ _ _ hmlo hmhi hp.1 hp.2
    (phase_error_high (by norm_num) (by simpa using htop))

end
end F8Direct.CountBinding
