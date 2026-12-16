module

public import EHP.ExactCriticalVariance
public import EHP.Certificates.VariancePolynomial

@[expose] public section
noncomputable section
open Polynomial Finset
namespace EHP.Certificates.SignedVariance

set_option maxRecDepth 6000
set_option maxHeartbeats 10000000

def terms8 : List (ℚ × List (Fin 6)) :=
  [(-49/32, [0,0,5]),
   (-63/16, [0,1,4]),
   (-35/8, [0,2,3]),
   (-9/4, [1,1,3]),
   (-75/32, [1,2,2]),
   (153/64, [0,2,5,5]),
   (41/8, [0,3,4,5]),
   (225/256, [0,4,4,4]),
   (201/224, [1,1,5,5]),
   (1017/224, [1,2,4,5]),
   (65/28, [1,3,3,5]),
   (45/16, [1,3,4,4]),
   (45/16, [2,2,3,5]),
   (3345/3584, [2,2,4,4]),
   (269/112, [2,3,3,4]),
   (3/28, [3,3,3,3]),
   (-477/256, [0,4,5,5,5]),
   (-333/224, [1,3,5,5,5]),
   (-9015/3584, [1,4,4,5,5]),
   (-513/512, [2,2,5,5,5]),
   (-5067/896, [2,3,4,5,5]),
   (-10725/7168, [2,4,4,4,5]),
   (-83/112, [3,3,3,5,5]),
   (-2605/896, [3,3,4,4,5]),
   (-1125/2048, [3,4,4,4,4]),
   (405/1792, [1,5,5,5,5,5]),
   (11097/7168, [2,4,5,5,5,5]),
   (135/224, [3,3,5,5,5,5]),
   (10935/3584, [3,4,4,5,5,5]),
   (38625/57344, [4,4,4,4,5,5]),
   (-1215/7168, [3,5,5,5,5,5,5]),
   (-37341/57344, [4,4,5,5,5,5,5]),
   (3645/229376, [5,5,5,5,5,5,5,5])]

/-- The exact centered critical-value variance as a polynomial in the
nonconstant coefficients below the centering term. -/
theorem expansion8 (p : ℂ[X]) (hc : p.coeff 7=0) (S : ℕ → ℂ)
    (hs : ∀ k, 0<k → S k= -(k:ℂ)*criticalNewtonCoeff p 8 k -
      ∑ j∈range (k-1), criticalNewtonCoeff p 8 (j+1)*S (k-(j+1))) :
    criticalVarianceFromSums p 8 S =
      variancePolynomialValue (fun i : Fin 6 => p.coeff (i.val+1)) terms8 := by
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
  have s11 := hs 11 (by decide)
  have s12 := hs 12 (by decide)
  norm_num [criticalNewtonCoeff,Finset.sum_range_succ,hc] at s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12
  norm_num [criticalVarianceFromSums,reducedCriticalCoeff,Finset.sum_Ico_eq_sum_range,
    Finset.sum_range_succ,hc,terms8,variancePolynomialValue,List.prod_cons]
  simp only [s12,s11,s10,s9,s8,s7,s6,s5,s4,s3,s2,s1]
  ring

end EHP.Certificates.SignedVariance
