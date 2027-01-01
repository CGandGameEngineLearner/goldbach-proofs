import Conjectures.EdgePublic.FerroHalfCircleClockTail.PulseScalarCross

noncomputable section
namespace FTOD.HalfPulse.Scalar
open Finset
open scoped Classical ComplexConjugate

open Press.Sample Metric
variable {Ω J : Type} [Fintype Ω] [Fintype J] {w : Ω → ℝ} {A : Ω → J → Cell}
  {κ p a x B R : ℝ}

def F (w : Ω → ℝ) (A : Ω → J → Cell) (a : ℝ) (i : J → Option Bool) (z : ℂ) :=
  ∑ u, (w u:ℂ) * ∏ j, (A u j).pick a z (i j)

theorem F_entire (i : J → Option Bool) (z : ℂ) :
    AnalyticAt ℂ (F w A a i) z := by
  have hf (u : Ω) (j : J) : AnalyticAt ℂ (fun z => (A u j).pick a z (i j)) z := by
    rcases i j with _|b
    · simp only [Cell.pick]; exact analyticAt_const
    cases b <;> simp only [Cell.pick,Cell.read] <;> fun_prop
  unfold F
  exact Finset.analyticAt_fun_sum _ fun u _ => analyticAt_const.fun_mul
    (Finset.analyticAt_fun_prod _ fun j _ => hf u j)

theorem pair_plus (w : Ω → ℝ) (A : Ω → J → Cell) (p a x : ℝ) :
    (∑ i, (prob p i:ℂ) * (F w A a i x * F w A a i (-(x:ℂ)))) =
      (pairs w (fun u v => ∏ j, same p a x (A u j) (A v j)) : ℂ) := by
  have he := paired w p (fun u j => (A u j).pick a x)
    (fun v j => (A v j).pick a (-(x:ℂ)))
  simp only [same_eq] at he
  unfold pairs
  push_cast
  exact he

theorem pair_squared (w : Ω → ℝ) (A : Ω → J → Cell) (p a : ℝ) (z : ℂ) :
    ((∑ i, prob p i * ‖F w A a i z‖^2 : ℝ) : ℂ) =
      ∑ u, ∑ v, ((w u:ℂ)*(w v:ℂ)) * ∏ j, mix p a z (A u j) (A v j) := by
  have he := paired w p (fun u j => (A u j).pick a z)
    (fun v j i => conj ((A v j).pick a z i))
  refine Eq.trans ?_ he
  rw [Complex.ofReal_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Complex.ofReal_mul,←Complex.normSq_eq_norm_sq,←Complex.mul_conj]
  simp only [F,map_sum,map_mul,map_prod,Complex.conj_ofReal]

theorem squares_le (hw : ∀ u, 0 ≤ w u) (A : Ω → J → Cell) (p a : ℝ) (z : ℂ) :
    (∑ i, prob p i * ‖F w A a i z‖^2) ≤
    pairs w (fun u v => ∏ j, ‖mix p a z (A u j) (A v j)‖) := by
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs,← Complex.norm_real,pair_squared]
  refine (norm_sum_le _ _).trans (sum_le_sum fun u _ => ?_)
  refine (norm_sum_le _ _).trans_eq (sum_congr rfl fun v _ => ?_)
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw _),norm_prod]

lemma pairs_shift (w : Ω → ℝ) (f : Ω → Ω → ℝ) (x : ℝ) :
    pairs w (fun u v => Real.exp (f u v + x)) =
      pairs w (fun u v => Real.exp (f u v)) * Real.exp x := by
  simp only [pairs,Real.exp_add,sum_mul,mul_assoc]

lemma squares_hi (hw : ∀ u, 0 ≤ w u) (h : ∀ u j, (A u j).Ok a κ)
    (b : Budget a κ p) (hc : CrossLaw w A p B) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    (∑ i, prob p i * ‖F w A a i z‖^2) ≤
      Real.exp (B + p*(7*a*κ+5*a*‖z‖)*(Fintype.card J:ℝ)) := by
  refine (squares_le hw _ _ _ _).trans ?_
  rw [Real.exp_add]
  apply le_trans _ (mul_le_mul_of_nonneg_right hc.1 (Real.exp_pos _).le)
  rw [← pairs_shift]
  refine pairs_le hw fun u v => ?_
  have hi := Finset.prod_le_prod₀ (s:=(univ : Finset J))
    (fun j _ => norm_nonneg _) (fun j _ => mix_hi (h u j) (h v j) b hz)
  refine hi.trans_eq ?_
  rw [← Real.exp_sum,← mul_sum,sum_add_distrib,sum_add_distrib,sum_const,
    sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul]
  congr 1
  ring

def score (A : Ω → J → Cell) (u : Ω) := ∑ j, (A u j).c

def pairTilt (A : Ω → J → Cell) (p a x : ℝ) (u v : Ω) :=
  p * a * x * (score A u - score A v) + p * ∑ j, cross (A u j) (A v j)

lemma plus_lo (hw : ∀ u, 0 ≤ w u) (h : ∀ u j, (A u j).Ok a κ)
    (b : Budget a κ p) (hx : |x| ≤ 1) :
    pairs w (fun u v => Real.exp (pairTilt A p a x u v)) *
        Real.exp (-(p*(207*a*κ)*(Fintype.card J:ℝ))) ≤
      ‖∑ i, (prob p i:ℂ) * (F w A a i x * F w A a i (-(x:ℂ)))‖ := by
  rw [pair_plus,Complex.norm_real,Real.norm_eq_abs,← pairs_shift]
  refine le_trans ?_ (le_abs_self _)
  refine pairs_le hw fun u v => ?_
  have hi := Finset.prod_le_prod₀ (s:=(univ : Finset J))
    (fun j _ => (Real.exp_pos _).le) (fun j _ => same_lo (h u j) (h v j) b hx)
  refine le_trans (le_of_eq ?_) hi
  rw [← Real.exp_sum,← mul_sum,sum_sub_distrib,sum_add_distrib,sum_const,
    card_univ,nsmul_eq_mul,← mul_sum, sum_sub_distrib]
  unfold pairTilt score
  congr 1
  ring

theorem signed (hw : ∀ u, 0 ≤ w u) (h : ∀ u j, (A u j).Ok a κ)
    (b : Budget a κ p) (hc : CrossLaw w A p B) (hr : 0 < R) (hr' : R ≤ 1)
    (hx : 0 ≤ x) (hx' : x ≤ R/2)
    (hn : ∀ i, ∀ z ∈ closedBall (0:ℂ) R, F w A a i z ≠ 0) :
    pairs w (fun u v => Real.exp (pairTilt A p a x u v)) ≤
      Real.exp (B + (214*κ+10*x^2/R^2)*p*a*(Fintype.card J:ℝ)) := by
  have hx1 : |x| ≤ 1 := by rw [abs_of_nonneg hx];linarith
  have hl := plus_lo hw h b hx1
  have hz := squares_hi hw h b hc (0:ℂ) (by simp)
  rw [norm_zero,mul_zero,add_zero] at hz
  have he := Press.signed_pair univ (prob p) (F w A a)
    (b:=B+p*(7*a*κ+5*a*R)*(Fintype.card J:ℝ)) hr hx hx'
    (fun i _ => prob_nn b.hp (by linarith only [b.hl]) i)
    (fun i _ z _ => F_entire _ _) (fun i _ => hn i) hz (fun z hz => by
      rw [mem_sphere,dist_zero_right] at hz
      have ht := squares_hi hw h b hc z (hz.le.trans hr')
      rwa [hz] at ht)
  apply le_trans ((le_div_iff₀ (Real.exp_pos _)).mpr (hl.trans he))
  rw [← Real.exp_sub, Real.exp_le_exp]
  have hh : 0 ≤ (10*x^2/R^2)*p*a*(Fintype.card J:ℝ) := by
    have := b.hp
    have := b.ha
    positivity
  have hrr := mul_le_of_le_one_right hh hr'
  simp only [div_eq_mul_inv] at hrr ⊢
  linarith only [hrr]

end FTOD.HalfPulse.Scalar
