module

public import EHP.ExactCriticalVariance
public import EHP.Certificates.VariancePolynomial

@[expose] public section
noncomputable section
open Polynomial Finset
namespace EHP.Certificates.SignedVariance

set_option maxRecDepth 6000
set_option maxHeartbeats 10000000

def terms6 : List (ℚ × List (Fin 4)) :=
  [(-25/18, [0,0,3]),
   (-10/3, [0,1,2]),
   (-16/27, [1,1,1]),
   (2, [0,2,3,3]),
   (92/135, [1,1,3,3]),
   (53/30, [1,2,2,3]),
   (3/40, [2,2,2,2]),
   (-32/135, [1,3,3,3,3]),
   (-98/135, [2,2,3,3,3]),
   (32/1215, [3,3,3,3,3,3])]

/-- The exact centered critical-value variance as a polynomial in the
nonconstant coefficients below the centering term. -/
theorem expansion6 (p : ℂ[X]) (hc : p.coeff 5=0) (S : ℕ → ℂ)
    (hs : ∀ k, 0<k → S k= -(k:ℂ)*criticalNewtonCoeff p 6 k -
      ∑ j∈range (k-1), criticalNewtonCoeff p 6 (j+1)*S (k-(j+1))) :
    criticalVarianceFromSums p 6 S =
      variancePolynomialValue (fun i : Fin 4 => p.coeff (i.val+1)) terms6 := by
  have s1 := hs 1 (by decide)
  have s2 := hs 2 (by decide)
  have s3 := hs 3 (by decide)
  have s4 := hs 4 (by decide)
  have s5 := hs 5 (by decide)
  have s6 := hs 6 (by decide)
  have s7 := hs 7 (by decide)
  have s8 := hs 8 (by decide)
  norm_num [criticalNewtonCoeff,Finset.sum_range_succ,hc] at s1 s2 s3 s4 s5 s6 s7 s8
  norm_num [criticalVarianceFromSums,reducedCriticalCoeff,Finset.sum_Ico_eq_sum_range,
    Finset.sum_range_succ,hc,terms6,variancePolynomialValue,List.prod_cons]
  simp only [s8,s7,s6,s5,s4,s3,s2,s1]
  ring

end EHP.Certificates.SignedVariance
