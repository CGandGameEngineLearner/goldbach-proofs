import Conjectures.EdgePublic.FerroPressureDifferentiability.Pressure

noncomputable section
namespace FTOD.Press
open Filter Finset EndWindow Equiv
open scoped Classical Topology

variable {a b : ℝ}

def generated (l k : ℕ) (x y : ℝ) :=
  total l (Real.exp x) (marked univ y k)

lemma generated_pos (l k : ℕ) (x y : ℝ) : 0 < generated l k x y := by
  have h := base_pos l (Real.exp_pos x) (-y) k
  rw [base,neg_neg] at h
  exact h

lemma generated_zero (l k : ℕ) (x : ℝ) : generated l k x 0 = part l (Real.exp x) 0 := by
  exact congrArg (total l (Real.exp x)) (funext fun σ => by simp [marked])

private def fee (x n : ℝ) (d : ℕ) (c f : ℝ) :=
  f * ((1/2:ℝ)^d / d.factorial) * Real.exp (x*d + n - c)

private lemma fee_eq (x y c : ℝ) (d k l : ℕ) (σ : Perm (X l)) :
    fee x (y*longCount k σ) d c (weight 0 σ) =
      ((Real.exp x/2)^d / d.factorial * marked univ y k σ) / Real.exp c := by
  rw [fee,Real.exp_sub,Real.exp_add,mul_comm x,Real.exp_nat_mul,marked]
  unfold longCount
  ring

private def tick (l k : ℕ) (x y c : ℝ) (n : ℕ) :=
  ∑ p : Fin n → (X l × Fin 3), fee x (y * longCount k (FSM.net (tau l) p)) n c
    (weight 0 (FSM.net (tau l) p))

private lemma normalized_ticks (l k : ℕ) (x y c : ℝ) :
    HasSum (tick l k x y c) (generated l k x y / Real.exp c) := by
  unfold tick
  simp_rw [fee_eq,← Finset.sum_div,← Finset.mul_sum]
  exact (FSM.tot_summable (tau l) (Real.exp x/2) (marked univ y k)).hasSum.div_const _

private lemma fee_bound (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1)
    (d : ℕ) (x y u v c z S w : ℝ) (hw : 0 ≤ w) :
    fee (a*x+b*y) ((a*u+b*v)*S) d (a*c+b*z) w ≤
      a * fee x (u*S) d c w + b * fee y (v*S) d z w := by
  have hi := convexOn_exp.2 (Set.mem_univ (x*d+u*S-c)) (Set.mem_univ (y*d+v*S-z)) ha hb hab
  simp only [smul_eq_mul] at hi
  unfold fee
  rw [show (a*x+b*y)*(d:ℝ)+(a*u+b*v)*S-(a*c+b*z) =
    a*(x*d+u*S-c)+b*(y*d+v*S-z) by ring]
  exact (mul_le_mul_of_nonneg_left hi (by positivity :
    0 ≤ w*((1/2:ℝ)^d / d.factorial))).trans_eq (by ring)

theorem gen_mix (l k : ℕ) (x y u v : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1) :
    Real.log (generated l k (a*x+b*y) (a*u+b*v)) ≤
      a*Real.log (generated l k x u) + b*Real.log (generated l k y v) := by
  let c := Real.log (generated l k x u)
  let z := Real.log (generated l k y v)
  have hc := normalized_ticks l k x u c
  have hz := normalized_ticks l k y v z
  rw [show Real.exp c = _ from Real.exp_log (generated_pos l k x u),
    div_self (generated_pos l k x u).ne'] at hc
  rw [show Real.exp z = _ from Real.exp_log (generated_pos l k y v),
    div_self (generated_pos l k y v).ne'] at hz
  have hr := (hc.mul_left a).add (hz.mul_left b)
  rw [mul_one,mul_one,hab] at hr
  rw [Real.log_le_iff_le_exp (generated_pos _ _ _ _), ← div_le_one (Real.exp_pos _)]
  apply hasSum_le _ (normalized_ticks _ _ _ _ _) hr
  intro n
  dsimp only [tick]
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact sum_le_sum fun p _ => fee_bound ha hb hab n x y u v c z _ _ (weight_pos 0 _).le

theorem field_payment (l k : ℕ) (x h : ℝ) :
    generated l k x (quota h k) ≤ part l (Real.exp x) h := by
  refine FSM.tot_mono (tau l) (by positivity) fun σ => ?_
  have hh := Real.exp_le_exp.mpr (count_log k h σ)
  rw [Real.exp_log (div_pos (weight_pos _ _) (weight_pos _ _)),
    le_div_iff₀ (weight_pos _ _),mul_comm] at hh
  exact hh

end FTOD.Press
