module

public import EHP.StationaryExteriorEnergy
public import EHP.FirstExteriorEnergy
public import EHP.Deformation.MaximizerFirstMoment

@[expose] public section

noncomputable section

open Polynomial Complex Filter Metric Set MeasureTheory
open scoped Topology ENNReal

namespace EHP

/-- The first source-square-root coefficient has zero arclength mean
at a centered global maximizer. -/
theorem maximizer_first_sqrt_moment_zero (n:ℕ) (hn:2≤n) (p:ℂ[X]) (hp:p.Monic)
    (hd:p.natDegree=n) (hc:IsCentered p)
    (hm:∀ q:ℂ[X], q.Monic → q.natDegree=n → length q≤length p) :
    (∫ z in lemniscate p,
      (C (1/2:ℂ)*(deformationQuotient p).derivative).eval z ∂(μH[1]:Measure ℂ))=0 := by
  simp only [eval_mul,eval_C]
  rw [integral_const_mul,maximizer_first_moment_zero n hn p hp hd hc hm,mul_zero]

theorem maximizer_first_exterior_coefficient_energy
    (p:ℂ[X]) (hp:p.Monic) (hn:2≤p.natDegree) (hc:IsCentered p)
    (hm:∀ q:ℂ[X],q.Monic → q.natDegree=p.natDegree → length q≤length p)
    (g H:ℂ→ℂ) (hg0:g 0=1) (hga:AnalyticOnNhd ℂ g (ball (0:ℂ) 1))
    (hg:∀ t∈ball (0:ℂ) 1,bivariateEval (homogenizedPolynomial p) t (g t)=1)
    (hH0:H 0=1) (hHa:AnalyticOnNhd ℂ H (ball (0:ℂ) 1))
    (hH:∀ t∈ball (0:ℂ) 1,H t^2=exteriorJacobian g t)
    (E:ℝ) (hE:0<E) (hupper:(length p).toReal≤2*Real.pi*(1+E)) :
    2*Real.pi*(1+1/E)*((1-(p.natDegree:ℝ)⁻¹)/2)^2*
      ‖iteratedDeriv p.natDegree H 0/(p.natDegree.factorial:ℂ)‖^2 ≤
      sourceCoefficientExcess p p.natDegree (fun _=>deformationQuotient p) 1 := by
  let B:ℂ[X] := C (1/2:ℂ)*(deformationQuotient p).derivative
  have hn0 : 0<p.natDegree := by omega
  have hunit := critical_values_on_unit_circle_of_maximal p.natDegree hn p hp rfl hm
  have hcv (ζ:ℂ) (hζ:IsCriticalPoint p ζ) : ‖p.eval ζ‖≤1 :=
    (hunit _ ⟨ζ,hζ,rfl⟩).le
  have hB : B.natDegree=p.natDegree := by
    dsimp only [B]
    rw [natDegree_C_mul (by norm_num : (1/2:ℂ)≠0),natDegree_derivative,
      deformationQuotient_natDegree p hn0,Nat.add_sub_cancel]
  have he := stationary_exterior_coefficient_energy p B hp hn0 (by rw [hB]; exact hn0)
    hcv g H hg0 hga hg hH0 hHa hH
    (maximizer_first_sqrt_moment_zero p.natDegree hn p hp rfl hc hm) E hE hupper
  rw [hB] at he
  dsimp only [B] at he
  rw [exterior_first_weight_coefficient p hn g H hga hg hH0 hHa hH,
    deformation_first_coefficient_leadingCoeff p hp hn0] at he
  have hb : (1-(p.natDegree:ℂ)⁻¹)/2=(((1-(p.natDegree:ℝ)⁻¹)/2:ℝ):ℂ) := by
    push_cast; rfl
  have ha : ((p.natDegree:ℂ)+1)/(2*p.natDegree)=
      ((((p.natDegree:ℝ)+1)/(2*p.natDegree):ℝ):ℂ) := by push_cast; rfl
  rw [hb,ha,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,
    mul_pow,sq_abs,Complex.norm_real,Real.norm_eq_abs,sq_abs] at he
  rw [sourceCoefficientExcess_one_eq]
  nlinarith

end EHP
