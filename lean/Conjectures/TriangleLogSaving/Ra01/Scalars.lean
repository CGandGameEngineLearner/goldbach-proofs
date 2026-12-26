import Conjectures.TriangleLogSaving.Ra01.Formula
import Conjectures.TriangleLogSaving.Ra01.Pointwise

namespace RAOne.LB.Rule
noncomputable section
open Table Finset
variable {k m s : ℕ} (R : Rule ℝ k m s)
  (e : Fin m → ℕ) (t : Fin m → Fin m → ℕ)

def grams (j l : Fin m) := R.centered (e j) (e l) (t j l)
def T (j : Fin m) := R.mass (e j)
def Vtest (o : ℕ) (a : ℝ) :=
  test (R.grams e t) (R.T e) o a ((k:ℝ) + s/(s:ℝ)-1)

def variance :=
  (∑ j, ∑ l, R.prod (t j l) / (R.mass (e j) * R.mass (e l))) +
  ∑ j, (1-2*(R.mass (e j)/R.mass (e j)))

def outsideJ := R.variance e t / R.z + s * ∑ j, R.blockCost (e j)

lemma eval_outer (x y v : ℕ) :
    (R.outer x y).eval v (v^2) =
      R.solo x / m - R.C * R.col x * R.col y - R.H * R.gap x * R.gap y -
      R.D * (R.prod v / (R.mass x * R.mass y)) / R.z -
      R.V * (1/R.mass x * (1/R.mass y) * R.centered x y v ^ 2) -
      R.W * (1/R.mass x^2 * (1/R.mass y^2) * R.centered x y v ^ 2) := by
  rw [outer, Coefs.eval]
  simp only [errTerm, centered, prod, Nat.cast_pow]
  ring

lemma sum_pure (u : ℝ) (w : Fin m → ℝ) :
    (∑ i, ∑ j, u*w i*w j) = u*(∑ i, w i)^2 := by
  simp_rw [sq, ← mul_sum, ← sum_mul]
  rw [← mul_sum, mul_assoc]

lemma sum_trace (hm : 0 < m) (o : ℕ) (a : ℝ) :
    (∑ j, R.traceTerm (e j) a o) =
      -2*a * (∑ j, 1/R.mass (e j)^o * R.centered (e j) (e j) (e j)) +
        a^2*((k:ℝ)+s/(s:ℝ)-1) := by
  simp only [traceTerm, sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  rw [mul_div_cancel₀ _ (by positivity : (m:ℝ) ≠ 0)]

lemma sum_solo (hm : 0 < m) :
    (∑ j, ∑ _l : Fin m, R.solo (e j) / m) =
      R.A - R.h*(∑ j, R.col (e j)) - R.F*(∑ j, R.miss (e j)) -
        R.D*((∑ j, (1-2*(R.mass (e j)/R.mass (e j))))/R.z + s*(∑ j, R.blockCost (e j))) -
        R.V*(∑ j, R.traceTerm (e j) R.a 1) - R.W*(∑ j, R.traceTerm (e j) R.b 2) := by
  have he : (m:ℝ) ≠ 0 := by positivity
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ he]
  simp only [solo, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_sum, sum_add_distrib, ← sum_div, mul_div_cancel₀ _ he]

set_option maxHeartbeats 800000 in
theorem sum_outer (hm : 0 < m) (ht : ∀ j, t j j = e j) :
    (∑ j, ∑ l, (R.outer (e j) (e l)).eval (t j l) ((t j l)^2)) =
      R.score (∑ j, R.col (e j)) (R.outsideJ e t)
        (R.Vtest e t 1 R.a) (R.Vtest e t 2 R.b)
        (∑ j, R.gap (e j)) (∑ j, R.miss (e j)) := by
  simp only [eval_outer, sum_sub_distrib]
  rw [sum_pure, sum_pure, sum_solo R e hm, sum_trace R e hm, sum_trace R e hm]
  simp only [← sum_div, ← mul_sum, score, outsideJ, variance, Vtest, test, deviation, grams, T,
    ht, pow_one]
  ring

def centerJ (v : ℕ) (r : ℝ) :=
  R.intercept v (R.shift v) + R.slope v (R.shift v) * r

lemma sum_inner (hm : 0 < m) (v : ℕ) (p : Fin m → ℕ) :
    (∑ j, (R.inner v (e j)).eval (p j) 0) =
      -R.F * R.small v - R.D * 2 * R.centerJ v (∑ j, (p j:ℝ) / R.mass (e j)) := by
  have he : (m:ℝ) ≠ 0 := by positivity
  have hx (j : Fin m) : (R.inner v (e j)).eval (p j) 0 =
      (-R.F * R.small v - R.D * 2 * R.intercept v (R.shift v)) / m -
       R.D * 2 * R.slope v (R.shift v) * ((p j:ℝ)/R.mass (e j)) := by
    simp only [inner,Coefs.eval]
    ring
  simp only [hx,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_div_cancel₀ _ he, ← mul_sum,centerJ]
  ring

end
end RAOne.LB.Rule
