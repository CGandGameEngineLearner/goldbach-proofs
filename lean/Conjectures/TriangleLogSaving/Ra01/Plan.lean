import Conjectures.TriangleLogSaving.Ra01.LogCompare

/-!
The interpolation certificate. The quantity x is the overhead
from column sizes and the individual polynomial degrees, shifted
by μ. The remaining variables are all nonnegative.
-/
namespace RAOne.LB
noncomputable section
open Real

structure Plan where
  a : ℝ
  b : ℝ
  p : ℝ
  d : ℝ
  B : ℝ
  m : ℝ
  μ : ℝ
  A : ℝ
  h : ℝ
  C : ℝ
  D : ℝ
  V : ℝ
  W : ℝ
  H : ℝ
  F : ℝ
  c : ℝ
  t : ℝ
  lt : ℝ

namespace Plan
variable (P : Plan)

def z := P.d - P.a
def score (x J v w l e : ℝ) :=
  P.A - P.h*x - P.C*x^2 - P.D*J - P.V*v - P.W*w - P.H*l^2 - P.F*e

def poly (q y : ℝ) :=
  (P.m - P.z + P.z*q) *
    (P.c*(P.z*q)^2 + P.W*(y^2-P.b)^2 - P.F) +
    P.D * P.m * (1-q) * (1-y)^2

def ratio := P.z * P.B / P.D
def qa := P.c * P.ratio^2 - 1/(4*P.C) - 1/P.t
def qb := 4 - P.lt - 2*P.c*P.z*P.ratio + P.h/(2*P.C)
def qc := P.c * P.z^2 - P.A - P.h^2/(4*P.C)

structure Valid : Prop where
  ha : 0 ≤ P.a
  hb : 0 ≤ P.b
  hb' : P.b < 1
  hp : 0 < P.p
  hp' : P.p ≤ 1
  hB : 0 < P.B
  hz : 0 < P.z
  hm : P.z < P.m
  hC : 0 < P.C
  hD : 0 < P.D
  hV : 0 < P.V
  hW : 0 < P.W
  hH : 0 < P.H
  hF : 0 < P.F
  hc : 0 < P.c
  ht : 0 < P.t
  htop : P.A + P.h^2/(4*P.C) ≤ P.F
  hpair : P.c * (P.V + P.H) ≤ P.V * P.H
  hfirst : P.F ≤ P.c * P.z^2
  hsecond : P.F ≤ P.W * (1-P.b)^2
  hqa : 0 < P.qa
  hdisc : P.qb^2 ≤ 4*P.qa*P.qc
  hlog : log P.t ≤ P.lt
  hsos : ∀ q y : ℝ, 0 ≤ q → q ≤ 1 → 0 ≤ y → 0 ≤ P.poly q y

variable {P}

lemma quad_min {a b c : ℝ} (ha : 0 < a) (hd : b^2 ≤ 4*a*c) (x : ℝ) :
    0 ≤ a*x^2 + b*x + c := by
  apply nonneg_of_mul_nonneg_right _ (by positivity : 0 < 4*a)
  nlinarith only [sq_nonneg (2*a*x+b), hd]

lemma quad_high {a : ℝ} (ha : 0 < a) (b x : ℝ) : b*x-a*x^2 ≤ b^2/(4*a) := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith only [sq_nonneg (2*a*x-b)]

lemma Valid.top (h : P.Valid) (x : ℝ) : P.A-P.h*x-P.C*x^2 ≤ P.F := by
  linarith only [h.htop, quad_high h.hC P.h (-x)]

lemma Valid.pair (h : P.Valid) {v : ℝ} (hv : 0 ≤ v) (l : ℝ) :
    P.c * (√v+l)^2 ≤ P.V*v + P.H*l^2 := by
  have he : 0 < P.V + P.H := add_pos h.hV h.hH
  apply le_of_mul_le_mul_left _ he
  have hh := mul_le_mul_of_nonneg_right h.hpair (sq_nonneg (√v+l))
  nlinarith only [hh, sq_nonneg (P.V*√v - P.H*l),
    congrArg (fun t => (P.V+P.H)*P.V*t) (sq_sqrt hv)]

end Plan
end
end RAOne.LB
