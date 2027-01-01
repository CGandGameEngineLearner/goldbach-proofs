import Conjectures.EdgePublic.GeoSobolevLogQuadrature.EllSpin

noncomputable section
namespace GSQ
open Filter Topology
open scoped ComplexConjugate RealInnerProductSpace ContDiff

lemma ellU_zero (d : ℂ) : ellU 0 d = Complex.I * d := by
  simp [ellU_formula (by simp : ‖(0:ℂ)‖ < 1)]

lemma ellL_zero (d : ℂ) : ellL 0 d = 0 := by
  simp [ellL,ellU_zero]

lemma ellU_deriv (ξ d : ℂ) :
    HasDerivAt (fun s : ℝ => ellU (s * ξ) d) (Complex.I * (-(2 * ξ * conj d))) 0 := by
  have hs (z : ℂ) : HasDerivAt (fun s : ℝ => (s:ℂ) * z) z 0 := by
    simpa only [one_smul,Complex.real_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const z)
  have hc : HasDerivAt (fun s : ℝ => conj (s * ξ)) (conj ξ) 0 := by
    simp only [map_mul,Complex.conj_ofReal]
    exact hs _
  have hh : HasDerivAt (fun s : ℝ => (s * ξ) * conj (s * ξ)) 0 0 := by
    simpa using ((hs ξ).fun_mul hc)
  have h1 := ((hh.const_add 1).mul_const d).sub (((hs ξ).const_mul 2).mul_const (conj d))
  have h2 := hh.const_sub 1
  have h3 := (h1.const_mul Complex.I).fun_div h2 (by simp)
  have hl : ∀ᶠ s : ℝ in 𝓝 0, ‖(s:ℂ)*ξ‖ < 1 :=
    (hs ξ).continuousAt.norm.eventually (gt_mem_nhds (by simp))
  simp only [zero_mul,sub_zero,zero_sub,one_pow,div_one,mul_one,
    Complex.ofReal_zero,map_zero,neg_zero,mul_zero] at h3
  exact h3.congr_of_eventuallyEq (hl.mono fun s h => ellU_formula h d)

theorem ellL_deriv (ξ d : ℂ) :
    HasDerivAt (fun s : ℝ => ellL (s * ξ) d) (2 * spin ξ d) 0 := by
  by_cases hd : d = 0
  · subst d
    simpa [ellL,spin_zero] using (hasDerivAt_const (0:ℝ) (0:ℝ))
  have hh := (((ellU_deriv ξ d).norm_sq.log (by
    simp only [Complex.ofReal_zero,zero_mul,ellU_zero,norm_mul,Complex.norm_I,one_mul]
    positivity)).div_const 2).const_sub (Real.log ‖d‖)
  simp only [Complex.ofReal_zero,zero_mul,ellU_zero,norm_mul,Complex.norm_I,one_mul,
    Real.log_pow,Nat.cast_ofNat] at hh
  convert hh using 1
  · ext s
    unfold ellL
    ring
  · rw [spin,Complex.inner]
    simp only [map_mul,Complex.conj_I]
    rw [show Complex.I * -(2 * ξ * conj d) * (-Complex.I * conj d) =
        -(2 * (ξ * conj d ^ 2)) by linear_combination 2 * ξ * conj d ^ 2 * Complex.I_sq]
    rw [Complex.neg_re,two_mul (ξ * conj d ^ 2),Complex.add_re]
    ring

end GSQ
