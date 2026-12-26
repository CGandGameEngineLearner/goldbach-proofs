import Conjectures.TriangleLogSaving.Ra01.Decode
import Conjectures.TriangleLogSaving.Ra01.Plan

/-!
The score as a sum over pairs. Each outside pair contributes a
quadratic in the number of common neighbors in the chosen set.
For a mixed pair the contribution is affine in its edge indicator.
Every other argument is a degree or a fixed parameter.
-/

namespace RAOne.LB
open Table

structure Rule (α : Type) (k m s : ℕ) where
  a : α
  b : α
  p : α
  d : ℕ
  B : α
  A : α
  h : α
  C : α
  D : α
  V : α
  W : α
  H : α
  F : α
  col : ℕ → α
  shift : ℕ → α
  dummy : α

namespace Rule
variable {k m s : ℕ} {α : Type} [Field α] [LinearOrder α] (R : Rule α k m s)

def z := (R.d : α) - R.a
def mass (x : ℕ) := 2*(x:α) + s*R.p
def prod (v : α) := 2*v + s*R.p^2
def centered (x y : ℕ) (v : α) := R.prod v - R.mass x * R.mass y / m
def miss (x : ℕ) := 1 - R.mass x / R.mass x
def gap (x : ℕ) := 1 - min 1 (R.B / R.mass x)
def small (v : ℕ) : α := if v < R.d then 1 else 0
def factor (v : α) := 1/R.z - 1/(max R.z (v-R.a))
def intercept (v r : α) := R.factor v * (2*r+r^2)
def slope (v r : α) := -2*R.factor v*r
def blockCost (x : ℕ) :=
  R.intercept (m*R.p) R.dummy / m + R.slope (m*R.p) R.dummy * (R.p / R.mass x)
def traceTerm (x : ℕ) (a : α) (o : ℕ) :=
  -2*a * (1/R.mass x^o * R.centered x x x) + a^2*((k:α)+s/(s:α)-1)/m
def errTerm (x y : ℕ) :=
  R.V*(1/R.mass x)*(1/R.mass y) + R.W*(1/R.mass x^2)*(1/R.mass y^2)
def solo (x : ℕ) :=
  R.A/m - R.h*R.col x - R.F*R.miss x -
    R.D*((1-2*(R.mass x/R.mass x))/R.z + s*R.blockCost x) -
    R.V*R.traceTerm x R.a 1 - R.W*R.traceTerm x R.b 2

def outer (x y : ℕ) : Coefs α :=
  ⟨R.solo x / m - R.C * R.col x * R.col y - R.H * R.gap x * R.gap y -
    R.D * (R.prod 0 / (R.mass x * R.mass y)) / R.z -
    R.errTerm x y * R.centered x y 0 ^ 2,
   -R.D * (2 / (R.mass x * R.mass y)) / R.z - 4 * R.errTerm x y * R.centered x y 0,
   -4 * R.errTerm x y⟩
def inner (v x : ℕ) : Coefs α :=
  ⟨(-R.F * R.small v - R.D * 2 * R.intercept v (R.shift v)) / m,
   -R.D * 2 * R.slope v (R.shift v) / R.mass x, 0⟩

def score (x J v w l e : α) :=
  R.A - R.h*x - R.C*x^2 - R.D*J - R.V*v - R.W*w - R.H*l^2 - R.F*e

def Compatible (U : Rule ℝ k m s) (P : Plan) : Prop :=
  U.a = P.a ∧ U.b = P.b ∧ U.p = P.p ∧ (U.d:ℝ) = P.d ∧ U.B = P.B ∧
  U.score = P.score ∧ P.m = m

noncomputable def toReal (U : Rule ℚ k m s) : Rule ℝ k m s :=
  ⟨U.a,U.b,U.p,U.d,U.B,U.A,U.h,U.C,U.D,U.V,U.W,U.H,U.F,
    fun i => U.col i,fun i => U.shift i,U.dummy⟩

end Rule
end RAOne.LB
