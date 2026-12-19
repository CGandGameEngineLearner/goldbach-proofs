import Conjectures.Goldbach.F8Direct.GmZcExactCount
import Conjectures.Goldbach.F8Direct.SymmetricCounting

namespace F8Direct.CountBinding
open Complex Set
open Conjectures.Goldbach.GmDirichletZeroCountAux
open DirichletCountIdentity
noncomputable section

def oddPhase (T : ℝ) : ℝ :=
  2*TernaryGoldbach.RSBounds.BacklundGammaPhase.phaseIntegral T/Real.pi +
    (1/Real.pi)*(∫ σ : ℝ in (1/2)..(3/2),
      (Complex.digamma (((σ:ℂ)+T*I)/2)).im)

def count (T : ℝ) : ℕ :=
  ∑ z ∈ dirZeros Zero1.chi T, analyticOrderNatAt Zero1.chi.LFunction z

def mainTerm (T : ℝ) : ℝ :=
  (T/Real.pi)*Real.log (3*T/(2*Real.pi*Real.exp 1))

theorem exact_phase {T : ℝ} (hT : 2 ≤ T)
    (htop : ∀ σ ∈ uIcc (1/2:ℝ) (5/4:ℝ),
      0 < (Zero1.chi.LFunction ((σ:ℂ)+T*I)).re) :
    (count T : ℝ) = (T/Real.pi)*Real.log (3/Real.pi) +
      2*(Zero1.chi.LFunction ((1/2:ℂ)+T*I)).arg/Real.pi + oddPhase T := by
  have hg : dirGoodHeight Zero1.chi T := SymmetricQ3.good_height_of_top T htop
  have h := ExactCount.symmetric_count_decomposition (by norm_num : 2 ≤ 3)
    Zero1.chi_primitive hT hg
  rw [Zero1.chi_inv_eq,ite_eq_right Zero1.chi_odd.not_even] at h
  have hi := SymmetricQ3.real_integrals T htop
    (fun t _ => DirichletBasics.re_LFunction_anchor_pos Zero1.chi t)
  change (count T : ℝ) = _ at h
  rw [h]
  dsimp [oddPhase]
  linear_combination (1/Real.pi)*hi

theorem phase_error {T : ℝ} (hT : 2 ≤ T)
    (htop : ∀ σ ∈ uIcc (1/2:ℝ) (5/4:ℝ),
      0 < (Zero1.chi.LFunction ((σ:ℂ)+T*I)).re) :
    |(count T : ℝ) - (mainTerm T +
      2*((Zero1.chi.LFunction ((1/2:ℂ)+T*I)).arg/Real.pi))| ≤ 70/100 := by
  have he := DirichletGammaPhaseOdd.odd_gamma_phase_error hT
  have ht : 0 < T := by linarith
  have hm : mainTerm T = (T/Real.pi)*Real.log (3/Real.pi) +
      (T/Real.pi)*Real.log (T/(2*Real.exp 1)) := by
    unfold mainTerm
    rw [show 3*T/(2*Real.pi*Real.exp 1) =
      (3/Real.pi)*(T/(2*Real.exp 1)) by ring,
      Real.log_mul (by positivity) (by positivity)]
    ring
  rw [exact_phase hT htop,hm]
  dsimp only [oddPhase]
  convert he using 1 <;> ring

theorem count_1000_of_certificates
    (htop : ∀ σ ∈ uIcc (1/2:ℝ) (5/4:ℝ),
      0 < (Zero1.chi.LFunction ((σ:ℂ)+1000*I)).re)
    (hmlo : (164518/100:ℝ) ≤ mainTerm 1000)
    (hmhi : mainTerm 1000 ≤ 164519/100)
    (halo : (28/100:ℝ) ≤ (Zero1.chi.LFunction ((1/2:ℂ)+1000*I)).arg/Real.pi)
    (hahi : (Zero1.chi.LFunction ((1/2:ℂ)+1000*I)).arg/Real.pi ≤ 29/100) :
    count 1000 = 1646 := by
  apply CountWindow.unique_integer (count 1000) (mainTerm 1000)
    ((Zero1.chi.LFunction ((1/2:ℂ)+1000*I)).arg/Real.pi) hmlo hmhi halo hahi
  exact phase_error (by norm_num) (by simpa using htop)

end
end F8Direct.CountBinding
