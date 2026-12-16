module

public import EHP.Certificates.Generated.SepticCriticalPairs.Full.Cover
public import EHP.SixSevenPairedComparison

@[expose] public section
noncomputable section
open Polynomial Metric Set
open EHP.Certificates

namespace EHP

def septicCriticalCaps (v t : ℚ) : ℕ→ℚ
  | 1 => v
  | 2 => 425/1000
  | 3 => 271/1000
  | 4 => 660/1000
  | 5 => t
  | _ => 0

theorem critical_pair_forces_linear (v t : ℚ) (hv : 0≤v) (ht : 0≤t)
    (cert : CriticalPair.Covered 7 (septicCriticalCaps v t) (1999/1000) CriticalPair.root)
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=7) (hc : IsCentered p)
    (diameter : diam (criticalValues p)=2)
    (a₂ : ‖p.coeff 2‖≤425/1000) (a₃ : ‖p.coeff 3‖≤271/1000)
    (a₄ : ‖p.coeff 4‖≤660/1000) (a₅ : ‖p.coeff 5‖≤(t:ℝ)) :
    (v:ℝ)<‖p.coeff 1‖ := by
  by_contra! a₁
  have zero : p.coeff 6=0 := by simpa only [IsCentered,hd,Nat.reduceSub] using hc
  have nonneg (j : ℕ) : 0≤septicCriticalCaps v t j := by
    unfold septicCriticalCaps
    split <;> first | assumption | norm_num
  have cap (j : ℕ) (hj : 0<j) (hk : j<7) : ‖p.coeff j‖≤(septicCriticalCaps v t j:ℝ) := by
    interval_cases j
    · exact a₁
    · simpa [septicCriticalCaps] using a₂
    · simpa [septicCriticalCaps] using a₃
    · simpa [septicCriticalCaps] using a₄
    · exact a₅
    · simp [septicCriticalCaps,zero]
  have h := CriticalPair.diameter_of_cover nonneg cert p hp (by decide) hd cap (by norm_num)
  rw [diameter] at h
  norm_num at h

/-- A critical-value chord of length two forces a lower bound on the
linear coefficient throughout the full remaining septic coefficient box. -/
theorem septic_linear_gt_two_fifths (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=7)
    (hc : IsCentered p) (diameter : diam (criticalValues p)=2)
    (a₂ : ‖p.coeff 2‖≤425/1000) (a₃ : ‖p.coeff 3‖≤271/1000)
    (a₄ : ‖p.coeff 4‖≤660/1000) (a₅ : ‖p.coeff 5‖≤853/1000) : 2/5<‖p.coeff 1‖ := by
  have C : CriticalPair.Covered 7 (septicCriticalCaps (400/1000) (853/1000))
      (1999/1000) CriticalPair.root := Certificates.SepticCriticalPairs.Full.disk
  have lower := critical_pair_forces_linear _ _ (by norm_num) (by norm_num) C p hp hd hc
    diameter a₂ a₃ a₄ (by simpa using a₅)
  norm_num at lower ⊢
  exact lower

end EHP
