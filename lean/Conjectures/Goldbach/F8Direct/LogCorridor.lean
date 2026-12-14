import Mathlib

namespace F8Direct.LogCorridor
open Complex Set
noncomputable section

theorem segment (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (z v : ℂ) (a b : ℝ)
    (hpos : ∀ t ∈ uIcc a b, 0 < (f (z+(t:ℂ)*v)).re) :
    (∫ t in a..b, logDeriv f (z+(t:ℂ)*v)*v) =
      Complex.log (f (z+(b:ℂ)*v))-Complex.log (f (z+(a:ℂ)*v)) := by
  have hn (t : ℝ) (ht : t ∈ uIcc a b) : f (z+(t:ℂ)*v) ≠ 0 := by
    intro he
    have hp := hpos t ht
    rw [he] at hp
    exact lt_irrefl 0 hp
  have line : Continuous (fun t : ℝ => z+(t:ℂ)*v) := by fun_prop
  have ha : AnalyticOnNhd ℂ f univ := fun t _ => hf.analyticAt t
  have hd : Continuous (deriv f) := continuousOn_univ.mp ha.deriv.continuousOn
  have hc : ContinuousOn (fun t : ℝ => logDeriv f (z+(t:ℂ)*v)*v) (uIcc a b) := by
    intro t ht
    dsimp only [logDeriv_apply]
    exact (((hd.comp line).continuousAt.continuousWithinAt).div
      (hf.continuous.comp line).continuousAt.continuousWithinAt (hn t ht)).mul
        continuousWithinAt_const
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hc.intervalIntegrable
  intro t ht
  have hl : HasDerivAt (fun u : ℝ => z+(u:ℂ)*v) v t := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x:=t)).mul_const v).const_add z
  have hh := ((hf (z+(t:ℂ)*v)).hasDerivAt.comp t hl).clog_real
    (Complex.mem_slitPlane_iff.mpr (.inl (hpos t ht)))
  refine hh.congr_deriv ?_
  simp only [logDeriv_apply,Function.comp_def]
  ring

theorem horizontal (f : ℂ → ℂ) (hf : Differentiable ℂ f) (a b T : ℝ)
    (hpos : ∀ t ∈ uIcc a b, 0 < (f ((t:ℂ)+T*I)).re) :
    (∫ t in a..b, logDeriv f ((t:ℂ)+T*I)).im =
      (f ((b:ℂ)+T*I)).arg-(f ((a:ℂ)+T*I)).arg := by
  have h := segment f hf ((T:ℂ)*I) 1 a b (by simpa [add_comm] using hpos)
  have hi := congrArg Complex.im h
  simpa only [mul_one,add_comm,Complex.sub_im,Complex.log_im] using hi

theorem vertical (f : ℂ → ℂ) (hf : Differentiable ℂ f) (a b σ : ℝ)
    (hpos : ∀ t ∈ uIcc a b, 0 < (f ((σ:ℂ)+t*I)).re) :
    (∫ t in a..b, logDeriv f ((σ:ℂ)+t*I)*I).im =
      (f ((σ:ℂ)+b*I)).arg-(f ((σ:ℂ)+a*I)).arg := by
  have hi := congrArg Complex.im (segment f hf σ I a b hpos)
  simpa only [Complex.sub_im,Complex.log_im] using hi

end
end F8Direct.LogCorridor
