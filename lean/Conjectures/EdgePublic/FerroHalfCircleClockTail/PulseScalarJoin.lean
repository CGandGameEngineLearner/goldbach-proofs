import Conjectures.EdgePublic.FerroHalfCircleClockTail.PulseScalarFree

noncomputable section
namespace FTOD.HalfPulse.Scalar
open Finset
open scoped Classical ComplexConjugate

variable {Ω J : Type} [Fintype Ω] {w : Ω → ℝ}

lemma average (hw : ∀ u, 0 ≤ w u) {f g H : Ω → Ω → ℝ} {Z : ℝ}
    (hf : pairs w (fun u v => Real.exp (f u v)) ≤ Z)
    (hg : pairs w (fun u v => Real.exp (g u v)) ≤ Z)
    (hH : ∀ u v, H u v = (f u v + g u v)/2) :
    pairs w (fun u v => Real.exp (H u v)) ≤ Z := by
  have hi (u v : Ω) : Real.exp (H u v) ≤ (Real.exp (f u v) + Real.exp (g u v))/2 := by
    have h := convexOn_exp.2 (Set.mem_univ (f u v)) (Set.mem_univ (g u v))
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    rw [hH]
    simp only [smul_eq_mul] at h
    rw [show (f u v + g u v)/2 = 1/2*f u v + 1/2*g u v by ring]
    linarith only [h]
  refine (pairs_le hw hi).trans ?_
  simp only [pairs,← mul_div_assoc,mul_add,sum_add_distrib,← sum_div] at *
  linarith only [hf,hg]

variable [Fintype J] {χ : Ω → J → ℝ}

lemma centered (hw : ∀ u, 0 ≤ w u) (hs : ∑ u, w u = 1)
    (χ : Ω → J → ℝ) (c : J → ℝ) (d : ℝ) :
    ∑ u, w u * Real.exp (d*∑ j, c j * (χ u j - mu w χ j)) ≤
    pairs w (fun u v => Real.exp (d*((∑ j, c j*χ u j)-(∑ j, c j*χ v j)))) := by
  refine sum_le_sum fun u _ => ?_
  simp_rw [mul_assoc (w u), ← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (hw u)
  apply le_trans _ (exp_avg hw hs (fun v => d*((∑ j, c j*χ u j)-(∑ j, c j*χ v j))))
  apply le_of_eq
  congr 1
  simp only [mu, mul_sub,mul_sum]
  rw [sum_sub_distrib,sum_comm]
  simp only [sum_sub_distrib]
  simp only [mul_left_comm (c _) (w _),mul_left_comm d (w _)]
  rw [sum_comm (f:=fun v j => w v * (d * (c j * χ u j)))]
  simp only [← sum_mul,hs,one_mul]

lemma symmetrize {A : Ω → J → Cell} {p a x κ B R : ℝ}
    (hw : ∀ u, 0 ≤ w u) (h : ∀ u j, (A u j).Ok a κ)
    (b : Budget a κ p) (hc : CrossLaw w A p B) (hr : 0 < R) (hr' : R ≤ 1)
    (hx : 0 ≤ x) (hx' : x ≤ R/2)
    (hn : ∀ i, ∀ z ∈ Metric.closedBall (0:ℂ) R, F w A a i z ≠ 0) :
    pairs w (fun u v => Real.exp ((p*a*x/2) * (score A u - score A v))) ≤
      Real.exp (B + (214*κ+10*x^2/R^2)*p*a*(Fintype.card J:ℝ)) := by
  have h₁ := signed hw h b hc hr hr' hx hx' hn
  have h₂ : Real.exp B ≤ Real.exp (B + (214*κ+10*x^2/R^2)*p*a*(Fintype.card J:ℝ)) := by
    have := b.hp
    have := b.ha
    have := b.ha.trans_le b.ha'
    exact Real.exp_le_exp.mpr (le_add_of_nonneg_right (by positivity))
  apply average hw h₁ (hc.2.trans h₂)
  intro u v
  unfold pairTilt
  ring

variable {I : Type} [Fintype I] {y : Ω → J → I → Bool}

theorem calming {p κ ε η d x : ℝ} {s : ℂ}
    (h : Bound w y s κ η d p) (hχ : ∀ u j, |χ u j| ≤ 1)
    (b : Budget (‖s‖^Fintype.card I) κ p) (hsafe : Safe w y χ)
    (hx : 0 ≤ x) (hx' : x ≤ radius I / 2)
    (hc : 8*tall I*η ≤ κ * ‖s‖^Fintype.card I)
    (hr : 215*κ + 10*x^2/(radius I)^2 ≤ ε*x/2) :
    Calm w χ ε (p * ‖s‖^Fintype.card I * x / 2) := by
  intro c hc'
  refine (centered h.hw h.hs _ _ _).trans ?_
  apply le_trans (symmetrize h.hw (h.angle.tile_ok h.hw h.hs y hχ hc') b (h.cost hc' hχ)
    (radius_pos I) (radius_small I) hx hx' (free h.angle h.hw h.hs hsafe hc'))
  rw [Real.exp_le_exp]
  unfold fee
  have hh := mul_le_mul_of_nonneg_right hc
    (mul_nonneg b.hp.le (Nat.cast_nonneg (α:=ℝ) (Fintype.card J)))
  have hh' := mul_le_mul_of_nonneg_right hr
    (mul_nonneg (mul_nonneg b.hp.le b.ha.le) (Nat.cast_nonneg (α:=ℝ) (Fintype.card J)))
  linarith only [hh,hh']

end FTOD.HalfPulse.Scalar
