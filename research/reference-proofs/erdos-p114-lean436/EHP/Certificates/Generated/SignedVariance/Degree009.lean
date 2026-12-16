module

public import EHP.ExactCriticalVariance
public import EHP.Certificates.VariancePolynomial

@[expose] public section
noncomputable section
open Polynomial Finset
namespace EHP.Certificates.SignedVariance

set_option maxRecDepth 6000
set_option maxHeartbeats 10000000

def terms9 : List (ℚ × List (Fin 7)) :=
  [(-128/81, [0,0,6]),
   (-112/27, [0,1,5]),
   (-128/27, [0,2,4]),
   (-200/81, [0,3,3]),
   (-196/81, [1,1,4]),
   (-140/27, [1,2,3]),
   (-8/9, [2,2,2]),
   (616/243, [0,2,6,6]),
   (1348/243, [0,3,5,6]),
   (2080/729, [0,4,4,6]),
   (236/81, [0,4,5,5]),
   (1435/1458, [1,1,6,6]),
   (401/81, [1,2,5,6]),
   (3758/729, [1,3,4,6]),
   (248/81, [1,3,5,5]),
   (760/243, [1,4,4,5]),
   (248/81, [2,2,4,6]),
   (19/18, [2,2,5,5]),
   (760/243, [2,3,3,6]),
   (434/81, [2,3,4,5]),
   (800/729, [2,4,4,4]),
   (800/729, [3,3,3,5]),
   (770/729, [3,3,4,4]),
   (-13328/6561, [0,4,6,6,6]),
   (-28/9, [0,5,5,6,6]),
   (-10829/6561, [1,3,6,6,6]),
   (-4081/729, [1,4,5,6,6]),
   (-502/243, [1,5,5,5,6]),
   (-784/729, [2,2,6,6,6]),
   (-1505/243, [2,3,5,6,6]),
   (-280/81, [2,4,4,6,6]),
   (-463/81, [2,4,5,5,6]),
   (-10/27, [2,5,5,5,5]),
   (-6202/2187, [3,3,4,6,6]),
   (-32/9, [3,3,5,5,6]),
   (-4210/729, [3,4,4,5,6]),
   (-532/243, [3,4,5,5,5]),
   (-4000/6561, [4,4,4,4,6]),
   (-100/81, [4,4,4,5,5]),
   (19208/59049, [0,6,6,6,6,6]),
   (27097/19683, [1,5,6,6,6,6]),
   (35672/19683, [2,4,6,6,6,6]),
   (7007/2187, [2,5,5,6,6,6]),
   (86779/118098, [3,3,6,6,6,6]),
   (122647/19683, [3,4,5,6,6,6]),
   (8050/2187, [3,5,5,5,6,6]),
   (225400/177147, [4,4,4,6,6,6]),
   (21665/4374, [4,4,5,5,6,6]),
   (1214/729, [4,5,5,5,5,6]),
   (10/243, [5,5,5,5,5,5]),
   (-134456/531441, [2,6,6,6,6,6,6]),
   (-228095/177147, [3,5,6,6,6,6,6]),
   (-422576/531441, [4,4,6,6,6,6,6]),
   (-201341/59049, [4,5,5,6,6,6,6]),
   (-24598/19683, [5,5,5,5,6,6,6]),
   (941192/4782969, [4,6,6,6,6,6,6,6]),
   (621859/1062882, [5,5,6,6,6,6,6,6]),
   (-6588344/387420489, [6,6,6,6,6,6,6,6,6])]

/-- The exact centered critical-value variance as a polynomial in the
nonconstant coefficients below the centering term. -/
theorem expansion9 (p : ℂ[X]) (hc : p.coeff 8=0) (S : ℕ → ℂ)
    (hs : ∀ k, 0<k → S k= -(k:ℂ)*criticalNewtonCoeff p 9 k -
      ∑ j∈range (k-1), criticalNewtonCoeff p 9 (j+1)*S (k-(j+1))) :
    criticalVarianceFromSums p 9 S =
      variancePolynomialValue (fun i : Fin 7 => p.coeff (i.val+1)) terms9 := by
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
  have s13 := hs 13 (by decide)
  have s14 := hs 14 (by decide)
  norm_num [criticalNewtonCoeff,Finset.sum_range_succ,hc] at s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14
  norm_num [criticalVarianceFromSums,reducedCriticalCoeff,Finset.sum_Ico_eq_sum_range,
    Finset.sum_range_succ,hc,terms9,variancePolynomialValue,List.prod_cons]
  simp only [s14,s13,s12,s11,s10,s9,s8,s7,s6,s5,s4,s3,s2,s1]
  ring

end EHP.Certificates.SignedVariance
