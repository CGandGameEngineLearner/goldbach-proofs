module

public import EHP.Certificates.Generated.SexticDeformation.Division
public import EHP.Deformation.SecondSourceJet

@[expose] public section
noncomputable section
open Polynomial Finset Metric Set
open scoped Topology BigOperators

namespace EHP.Certificates.SexticDeformation

set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

def quotientVelocity (a : ℕ → ℂ) : ℕ → ℂ
  | 0 => (35/162) * (a 0) * (a 1) * (a 4) + (7/27) * (a 0) * (a 2) * (a 3) + (25/162) * (a 1)^2 * (a 3) + (40/243) * (a 1) * (a 2)^2 - (35/324) * (a 0) * (a 3) * (a 4)^2 - (109/729) * (a 1) * (a 2) * (a 4)^2 - (193/1296) * (a 1) * (a 3)^2 * (a 4) - (40/243) * (a 2)^2 * (a 3) * (a 4) - (13/216) * (a 2) * (a 3)^3 + (415/17496) * (a 1) * (a 4)^4 + (25/243) * (a 2) * (a 3) * (a 4)^3 + (5/96) * (a 3)^3 * (a 4)^2 - (65/4374) * (a 3) * (a 4)^5
  | 1 => (1/3) * (a 0)^2 + (4/27) * (a 0) * (a 2) * (a 4) + (1/12) * (a 0) * (a 3)^2 + (5/243) * (a 1)^2 * (a 4) + (19/162) * (a 1) * (a 2) * (a 3) + (8/243) * (a 2)^3 - (2/81) * (a 0) * (a 4)^3 - (47/648) * (a 1) * (a 3) * (a 4)^2 - (38/729) * (a 2)^2 * (a 4)^2 - (13/108) * (a 2) * (a 3)^2 * (a 4) - (1/96) * (a 3)^4 + (13/729) * (a 2) * (a 4)^4 + (10/243) * (a 3)^2 * (a 4)^3 - (4/2187) * (a 4)^6
  | 2 => (55/108) * (a 0) * (a 1) + (5/54) * (a 0) * (a 3) * (a 4) - (17/972) * (a 1) * (a 2) * (a 4) + (29/864) * (a 1) * (a 3)^2 - (7/162) * (a 2)^2 * (a 3) - (13/729) * (a 1) * (a 4)^3 - (65/1944) * (a 2) * (a 3) * (a 4)^2 - (11/432) * (a 3)^3 * (a 4) + (11/729) * (a 3) * (a 4)^4
  | 3 => (10/27) * (a 0) * (a 2) + (125/648) * (a 1)^2 + (2/81) * (a 0) * (a 4)^2 - (5/81) * (a 1) * (a 3) * (a 4) - (2/81) * (a 2)^2 * (a 4) - (25/216) * (a 2) * (a 3)^2 - (4/729) * (a 2) * (a 4)^3 + (17/648) * (a 3)^2 * (a 4)^2 + (4/2187) * (a 4)^5
  | 4 => (1/4) * (a 0) * (a 3) + (5/18) * (a 1) * (a 2) - (7/72) * (a 1) * (a 4)^2 - (7/36) * (a 2) * (a 3) * (a 4) - (1/32) * (a 3)^3 + (1/18) * (a 3) * (a 4)^3
  | 5 => (4/27) * (a 0) * (a 4) + (5/27) * (a 1) * (a 3) + (8/81) * (a 2)^2 - (2/27) * (a 2) * (a 4)^2 - (2/27) * (a 3)^2 * (a 4) + (8/729) * (a 4)^4
  | 6 => 0
  | 7 => 0
  | _ => 0

def weightCoeff (a : ℕ → ℂ) : ℕ → ℂ
  | 0 => (7/72) * (a 0)^2 + (7/162) * (a 0) * (a 2) * (a 4) + (7/288) * (a 0) * (a 3)^2 + (25/1296) * (a 1)^2 * (a 4) + (5/108) * (a 1) * (a 2) * (a 3) + (2/243) * (a 2)^3 - (7/972) * (a 0) * (a 4)^3 - (11/486) * (a 1) * (a 3) * (a 4)^2 - (1/81) * (a 2)^2 * (a 4)^2 - (17/648) * (a 2) * (a 3)^2 * (a 4) - (11/4608) * (a 3)^4 + (37/8748) * (a 2) * (a 4)^4 + (23/2592) * (a 3)^2 * (a 4)^3 - (23/52488) * (a 4)^6
  | 1 => (77/216) * (a 0) * (a 1) + (7/108) * (a 0) * (a 3) * (a 4) + (17/324) * (a 1) * (a 2) * (a 4) + (17/576) * (a 1) * (a 3)^2 + (2/81) * (a 2)^2 * (a 3) - (59/5832) * (a 1) * (a 4)^3 - (7/243) * (a 2) * (a 3) * (a 4)^2 - (1/96) * (a 3)^3 * (a 4) + (65/11664) * (a 3) * (a 4)^4
  | 2 => (35/72) * (a 0) * (a 2) + (617/2592) * (a 1)^2 + (7/216) * (a 0) * (a 4)^2 + (37/648) * (a 1) * (a 3) * (a 4) + (1/36) * (a 2)^2 * (a 4) + (13/576) * (a 2) * (a 3)^2 - (17/1944) * (a 2) * (a 4)^3 - (53/5184) * (a 3)^2 * (a 4)^2 + (5/5832) * (a 4)^5
  | 3 => (7/12) * (a 0) * (a 3) + (745/1296) * (a 1) * (a 2) + (11/432) * (a 1) * (a 4)^2 + (37/648) * (a 2) * (a 3) * (a 4) + (1/96) * (a 3)^3 - (1/216) * (a 3) * (a 4)^3
  | 4 => (35/54) * (a 0) * (a 4) + (563/864) * (a 1) * (a 3) + (845/2592) * (a 2)^2 + (145/3888) * (a 2) * (a 4)^2 + (1/24) * (a 3)^2 * (a 4) - (59/23328) * (a 4)^4
  | 5 => (457/648) * (a 1) * (a 4) + (103/144) * (a 2) * (a 3) + (17/324) * (a 3) * (a 4)^2
  | 6 => (49/72) * (a 0) + (127/162) * (a 2) * (a 4) + (229/576) * (a 3)^2 + (11/648) * (a 4)^3
  | 7 => (319/432) * (a 1) + (185/216) * (a 3) * (a 4)
  | 8 => (115/144) * (a 2) + (589/1296) * (a 4)^2
  | 9 => (41/48) * (a 3)
  | 10 => (97/108) * (a 4)
  | 11 => 0
  | 12 => (133/288)
  | _ => 0

theorem quotientCoeff_hasDerivAt (a : ℂ → ℕ → ℂ)
    (ha : ∀ j≤4, HasDerivAt (fun t => a t j) (remainderCoeff (a 0) j) 0)
    (j : ℕ) (hj : j≤7) : HasDerivAt (fun t => quotientCoeff (a t) j)
      (quotientVelocity (a 0) j) 0 := by
  interval_cases j
  · convert (((((hasDerivAt_const (0:ℂ) ((5/54):ℂ)).mul (ha 1 (by decide))).mul (ha 4 (by decide))).add (((hasDerivAt_const (0:ℂ) ((1/9):ℂ)).mul (ha 2 (by decide))).mul (ha 3 (by decide)))).sub (((hasDerivAt_const (0:ℂ) ((5/108):ℂ)).mul (ha 3 (by decide))).mul ((ha 4 (by decide)).pow 2))) using 1
    all_goals try funext t
    all_goals norm_num [quotientCoeff,quotientVelocity,remainderCoeff,Pi.add_apply,
      Pi.sub_apply,Pi.mul_apply,Pi.pow_apply,Pi.neg_apply]
    ring
  · convert (((((hasDerivAt_const (0:ℂ) ((1/3):ℂ)).mul (ha 0 (by decide))).add (((hasDerivAt_const (0:ℂ) ((2/27):ℂ)).mul (ha 2 (by decide))).mul (ha 4 (by decide)))).add ((hasDerivAt_const (0:ℂ) ((1/24):ℂ)).mul ((ha 3 (by decide)).pow 2))).sub ((hasDerivAt_const (0:ℂ) ((1/81):ℂ)).mul ((ha 4 (by decide)).pow 3))) using 1
    all_goals try funext t
    all_goals norm_num [quotientCoeff,quotientVelocity,remainderCoeff,Pi.add_apply,
      Pi.sub_apply,Pi.mul_apply,Pi.pow_apply,Pi.neg_apply]
    ring
  · convert (((hasDerivAt_const (0:ℂ) ((11/36):ℂ)).mul (ha 1 (by decide))).add (((hasDerivAt_const (0:ℂ) ((1/18):ℂ)).mul (ha 3 (by decide))).mul (ha 4 (by decide)))) using 1
    all_goals try funext t
    all_goals norm_num [quotientCoeff,quotientVelocity,remainderCoeff,Pi.add_apply,
      Pi.sub_apply,Pi.mul_apply,Pi.pow_apply,Pi.neg_apply]
    ring
  · convert (((hasDerivAt_const (0:ℂ) ((5/18):ℂ)).mul (ha 2 (by decide))).add ((hasDerivAt_const (0:ℂ) ((1/54):ℂ)).mul ((ha 4 (by decide)).pow 2))) using 1
    all_goals try funext t
    all_goals norm_num [quotientCoeff,quotientVelocity,remainderCoeff,Pi.add_apply,
      Pi.sub_apply,Pi.mul_apply,Pi.pow_apply,Pi.neg_apply]
    ring
  · convert ((hasDerivAt_const (0:ℂ) ((1/4):ℂ)).mul (ha 3 (by decide))) using 1
    all_goals try funext t
    all_goals norm_num [quotientCoeff,quotientVelocity,remainderCoeff,Pi.add_apply,
      Pi.sub_apply,Pi.mul_apply,Pi.pow_apply,Pi.neg_apply]
    ring
  · convert ((hasDerivAt_const (0:ℂ) ((2/9):ℂ)).mul (ha 4 (by decide))) using 1
    all_goals try funext t
    all_goals norm_num [quotientCoeff,quotientVelocity,remainderCoeff,Pi.add_apply,
      Pi.sub_apply,Pi.mul_apply,Pi.pow_apply,Pi.neg_apply]
    ring
  · convert (hasDerivAt_const (0:ℂ) (0:ℂ)) using 1
    all_goals try funext t
    all_goals norm_num [quotientCoeff,quotientVelocity,remainderCoeff,Pi.add_apply,
      Pi.sub_apply,Pi.mul_apply,Pi.pow_apply,Pi.neg_apply]
  · convert (hasDerivAt_const (0:ℂ) ((1/6):ℂ)) using 1
    all_goals try funext t
    all_goals norm_num [quotientCoeff,quotientVelocity,remainderCoeff,Pi.add_apply,
      Pi.sub_apply,Pi.mul_apply,Pi.pow_apply,Pi.neg_apply]

theorem secondSourceWeight_eval (a : ℕ → ℂ) (j : ℕ) (hj : j≤12) :
    secondSourceWeight 6 (quotientCoeff a) (quotientVelocity a) j = weightCoeff a j := by
  interval_cases j <;> norm_num [secondSourceWeight,sum_range_succ,quotientCoeff,
    quotientVelocity,weightCoeff] <;> ring

end EHP.Certificates.SexticDeformation
