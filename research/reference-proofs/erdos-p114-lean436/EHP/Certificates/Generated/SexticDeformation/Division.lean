module

public import EHP.Deformation.FirstCoefficientEnergy

@[expose] public section
noncomputable section
open Polynomial Finset Metric Set
open scoped Topology BigOperators

namespace EHP.Certificates.SexticDeformation

set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

def quotientCoeff (a : ℕ → ℂ) : ℕ → ℂ
  | 0 => (5/54) * (a 1) * (a 4) + (1/9) * (a 2) * (a 3) - (5/108) * (a 3) * (a 4)^2
  | 1 => (1/3) * (a 0) + (2/27) * (a 2) * (a 4) + (1/24) * (a 3)^2 - (1/81) * (a 4)^3
  | 2 => (11/36) * (a 1) + (1/18) * (a 3) * (a 4)
  | 3 => (5/18) * (a 2) + (1/54) * (a 4)^2
  | 4 => (1/4) * (a 3)
  | 5 => (2/9) * (a 4)
  | 6 => 0
  | 7 => (1/6)
  | _ => 0

def remainderCoeff (a : ℕ → ℂ) : ℕ → ℂ
  | 0 => (a 0)^2 - (5/54) * (a 1)^2 * (a 4) - (1/9) * (a 1) * (a 2) * (a 3) + (5/108) * (a 1) * (a 3) * (a 4)^2
  | 1 => (5/3) * (a 0) * (a 1) - (7/27) * (a 1) * (a 2) * (a 4) - (1/24) * (a 1) * (a 3)^2 - (2/9) * (a 2)^2 * (a 3) + (1/81) * (a 1) * (a 4)^3 + (5/54) * (a 2) * (a 3) * (a 4)^2
  | 2 => (4/3) * (a 0) * (a 2) + (25/36) * (a 1)^2 - (1/3) * (a 1) * (a 3) * (a 4) - (4/27) * (a 2)^2 * (a 4) - (5/12) * (a 2) * (a 3)^2 + (2/81) * (a 2) * (a 4)^3 + (5/36) * (a 3)^2 * (a 4)^2
  | 3 => (a 0) * (a 3) + (10/9) * (a 1) * (a 2) - (7/18) * (a 1) * (a 4)^2 - (7/9) * (a 2) * (a 3) * (a 4) - (1/8) * (a 3)^3 + (2/9) * (a 3) * (a 4)^3
  | 4 => (2/3) * (a 0) * (a 4) + (5/6) * (a 1) * (a 3) + (4/9) * (a 2)^2 - (1/3) * (a 2) * (a 4)^2 - (1/3) * (a 3)^2 * (a 4) + (4/81) * (a 4)^4
  | _ => 0

/-- Polynomial division, coefficient by coefficient, in centered degree six. -/
theorem division_coefficients (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=6)
    (hc : IsCentered p) :
    (∀ j≤7, (deformationQuotient p).coeff j = quotientCoeff p.coeff j) ∧
    (∀ j≤4, (deformationRemainder p).coeff j = remainderCoeff p.coeff j) := by
  have pt : p.coeff 6=1 := hd ▸ hp.coeff_natDegree
  have pc : p.coeff 5=0 := by simpa [IsCentered,hd] using hc
  have pz (j : ℕ) (hj : 6<j) : p.coeff j=0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have qd := deformationQuotient_natDegree p (by omega)
  have qz (j : ℕ) (hj : 7<j) : (deformationQuotient p).coeff j=0 :=
    coeff_eq_zero_of_natDegree_lt (by omega)
  have rd := deformationRemainder_natDegree_lt p (by omega)
  have rz (j : ℕ) (hj : 4<j) : (deformationRemainder p).coeff j=0 :=
    coeff_eq_zero_of_natDegree_lt (by omega)
  have eqn (j : ℕ) : (∑ i∈range (j+1), p.coeff i * p.coeff (j-i)) =
      (∑ i∈range (j+1), p.coeff (i+1) * ((i:ℂ)+1) * (deformationQuotient p).coeff (j-i))
        + (deformationRemainder p).coeff j := by
    have h := congrArg (fun f : ℂ[X] => f.coeff j) (deformation_division p)
    simpa only [pow_two,coeff_add,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      coeff_derivative] using h
  have q7 : (deformationQuotient p).coeff 7 = (1/6) := by
    have h := eqn 12
    norm_num [sum_range_succ,pt,pc,pz 7 (by decide),pz 8 (by decide),pz 9 (by decide),pz 10 (by decide),pz 11 (by decide),pz 12 (by decide),pz 13 (by decide),qz 8 (by decide),qz 9 (by decide),qz 10 (by decide),qz 11 (by decide),qz 12 (by decide),rz 12 (by decide)] at h
    linear_combination -h/6
  have q6 : (deformationQuotient p).coeff 6 = 0 := by
    have h := eqn 11
    norm_num [sum_range_succ,pt,pc,pz 7 (by decide),pz 8 (by decide),pz 9 (by decide),pz 10 (by decide),pz 11 (by decide),pz 12 (by decide),qz 8 (by decide),qz 9 (by decide),qz 10 (by decide),qz 11 (by decide),rz 11 (by decide),q7] at h
    exact h
  have q5 : (deformationQuotient p).coeff 5 = (2/9) * (p.coeff 4) := by
    have h := eqn 10
    norm_num [sum_range_succ,pt,pc,pz 7 (by decide),pz 8 (by decide),pz 9 (by decide),pz 10 (by decide),pz 11 (by decide),qz 8 (by decide),qz 9 (by decide),qz 10 (by decide),rz 10 (by decide),q6,q7] at h
    linear_combination -h/6
  have q4 : (deformationQuotient p).coeff 4 = (1/4) * (p.coeff 3) := by
    have h := eqn 9
    norm_num [sum_range_succ,pt,pc,pz 7 (by decide),pz 8 (by decide),pz 9 (by decide),pz 10 (by decide),qz 8 (by decide),qz 9 (by decide),rz 9 (by decide),q5,q6,q7] at h
    linear_combination -h/6
  have q3 : (deformationQuotient p).coeff 3 = (5/18) * (p.coeff 2) + (1/54) * (p.coeff 4)^2 := by
    have h := eqn 8
    norm_num [sum_range_succ,pt,pc,pz 7 (by decide),pz 8 (by decide),pz 9 (by decide),qz 8 (by decide),rz 8 (by decide),q4,q5,q6,q7] at h
    linear_combination -h/6
  have q2 : (deformationQuotient p).coeff 2 = (11/36) * (p.coeff 1) + (1/18) * (p.coeff 3) * (p.coeff 4) := by
    have h := eqn 7
    norm_num [sum_range_succ,pt,pc,pz 7 (by decide),pz 8 (by decide),rz 7 (by decide),q3,q4,q5,q6,q7] at h
    linear_combination -h/6
  have q1 : (deformationQuotient p).coeff 1 = (1/3) * (p.coeff 0) + (2/27) * (p.coeff 2) * (p.coeff 4) + (1/24) * (p.coeff 3)^2 - (1/81) * (p.coeff 4)^3 := by
    have h := eqn 6
    norm_num [sum_range_succ,pt,pc,pz 7 (by decide),rz 6 (by decide),q2,q3,q4,q5,q6] at h
    linear_combination -h/6
  have q0 : (deformationQuotient p).coeff 0 = (5/54) * (p.coeff 1) * (p.coeff 4) + (1/9) * (p.coeff 2) * (p.coeff 3) - (5/108) * (p.coeff 3) * (p.coeff 4)^2 := by
    have h := eqn 5
    norm_num [sum_range_succ,pt,pc,rz 5 (by decide),q1,q2,q3,q4,q5] at h
    linear_combination -h/6
  have r4 : (deformationRemainder p).coeff 4 = (2/3) * (p.coeff 0) * (p.coeff 4) + (5/6) * (p.coeff 1) * (p.coeff 3) + (4/9) * (p.coeff 2)^2 - (1/3) * (p.coeff 2) * (p.coeff 4)^2 - (1/3) * (p.coeff 3)^2 * (p.coeff 4) + (4/81) * (p.coeff 4)^4 := by
    have h := eqn 4
    norm_num [sum_range_succ,pt,pc,q0,q1,q2,q3,q4] at h
    linear_combination -h
  have r3 : (deformationRemainder p).coeff 3 = (p.coeff 0) * (p.coeff 3) + (10/9) * (p.coeff 1) * (p.coeff 2) - (7/18) * (p.coeff 1) * (p.coeff 4)^2 - (7/9) * (p.coeff 2) * (p.coeff 3) * (p.coeff 4) - (1/8) * (p.coeff 3)^3 + (2/9) * (p.coeff 3) * (p.coeff 4)^3 := by
    have h := eqn 3
    norm_num [sum_range_succ,pt,pc,q0,q1,q2,q3] at h
    linear_combination -h
  have r2 : (deformationRemainder p).coeff 2 = (4/3) * (p.coeff 0) * (p.coeff 2) + (25/36) * (p.coeff 1)^2 - (1/3) * (p.coeff 1) * (p.coeff 3) * (p.coeff 4) - (4/27) * (p.coeff 2)^2 * (p.coeff 4) - (5/12) * (p.coeff 2) * (p.coeff 3)^2 + (2/81) * (p.coeff 2) * (p.coeff 4)^3 + (5/36) * (p.coeff 3)^2 * (p.coeff 4)^2 := by
    have h := eqn 2
    norm_num [sum_range_succ,pt,pc,q0,q1,q2] at h
    linear_combination -h
  have r1 : (deformationRemainder p).coeff 1 = (5/3) * (p.coeff 0) * (p.coeff 1) - (7/27) * (p.coeff 1) * (p.coeff 2) * (p.coeff 4) - (1/24) * (p.coeff 1) * (p.coeff 3)^2 - (2/9) * (p.coeff 2)^2 * (p.coeff 3) + (1/81) * (p.coeff 1) * (p.coeff 4)^3 + (5/54) * (p.coeff 2) * (p.coeff 3) * (p.coeff 4)^2 := by
    have h := eqn 1
    norm_num [sum_range_succ,pt,pc,q0,q1] at h
    linear_combination -h
  have r0 : (deformationRemainder p).coeff 0 = (p.coeff 0)^2 - (5/54) * (p.coeff 1)^2 * (p.coeff 4) - (1/9) * (p.coeff 1) * (p.coeff 2) * (p.coeff 3) + (5/108) * (p.coeff 1) * (p.coeff 3) * (p.coeff 4)^2 := by
    have h := eqn 0
    norm_num [sum_range_succ,pt,pc,q0] at h
    linear_combination -h
  constructor
  · intro j hj; interval_cases j <;> first | exact q0 | exact q1 | exact q2 | exact q3 | exact q4 | exact q5 | exact q6 | exact q7
  · intro j hj; interval_cases j <;> first | exact r0 | exact r1 | exact r2 | exact r3 | exact r4

end EHP.Certificates.SexticDeformation
