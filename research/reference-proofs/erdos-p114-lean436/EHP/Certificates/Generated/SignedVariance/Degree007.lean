module

public import EHP.ExactCriticalVariance
public import EHP.Certificates.VariancePolynomial

@[expose] public section
noncomputable section
open Polynomial Finset
namespace EHP.Certificates.SignedVariance

set_option maxRecDepth 6000
set_option maxHeartbeats 10000000

def terms7 : List (ℚ × List (Fin 5)) :=
  [(-72/49, [0,0,4]),
   (-180/49, [0,1,3]),
   (-96/49, [0,2,2]),
   (-100/49, [1,1,2]),
   (760/343, [0,2,4,4]),
   (792/343, [0,3,3,4]),
   (820/1029, [1,1,4,4]),
   (1396/343, [1,2,3,4]),
   (288/343, [1,3,3,3]),
   (288/343, [2,2,2,4]),
   (276/343, [2,2,3,3]),
   (-1000/2401, [0,4,4,4,4]),
   (-9400/7203, [1,3,4,4,4]),
   (-2200/2401, [2,2,4,4,4]),
   (-5360/2401, [2,3,3,4,4]),
   (-1152/2401, [3,3,3,3,4]),
   (5000/16807, [2,4,4,4,4,4]),
   (29500/50421, [3,3,4,4,4,4]),
   (-25000/823543, [4,4,4,4,4,4,4])]

/-- The exact centered critical-value variance as a polynomial in the
nonconstant coefficients below the centering term. -/
theorem expansion7 (p : ℂ[X]) (hc : p.coeff 6=0) (S : ℕ → ℂ)
    (hs : ∀ k, 0<k → S k= -(k:ℂ)*criticalNewtonCoeff p 7 k -
      ∑ j∈range (k-1), criticalNewtonCoeff p 7 (j+1)*S (k-(j+1))) :
    criticalVarianceFromSums p 7 S =
      variancePolynomialValue (fun i : Fin 5 => p.coeff (i.val+1)) terms7 := by
  have s1 := hs 1 (by decide)
  have s2 := hs 2 (by decide)
  have s3 := hs 3 (by decide)
  have s4 := hs 4 (by decide)
  have s5 := hs 5 (by decide)
  have s6 := hs 6 (by decide)
  have s7 := hs 7 (by decide)
  have s8 := hs 8 (by decide)
  have s9 := hs 9 (by decide)
  have s10 := hs 10 (by decide)
  norm_num [criticalNewtonCoeff,Finset.sum_range_succ,hc] at s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
  norm_num [criticalVarianceFromSums,reducedCriticalCoeff,Finset.sum_Ico_eq_sum_range,
    Finset.sum_range_succ,hc,terms7,variancePolynomialValue,List.prod_cons]
  simp only [s10,s9,s8,s7,s6,s5,s4,s3,s2,s1]
  ring

end EHP.Certificates.SignedVariance
