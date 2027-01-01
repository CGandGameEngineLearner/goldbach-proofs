import Conjectures.EdgePublic.FerroFixedLengthConcentration.ClockSpinMargin

noncomputable section
namespace FTOD.FixedClock.Spin
open Finset CD
open scoped Classical Topology

open CD.Scalar
variable {Ω J : Type} [Fintype Ω] [Fintype J] {w : Ω → ℝ} {y : Ω → J → Bool} {t ε : ℝ}

def bit (b : Bool) : ℝ := if b then 1 else 0

def one (w : Ω → ℝ) (y : Ω → J → Bool) (c : J → ℝ) (z : ℂ) :=
  ∑ u, (w u:ℂ) * Complex.exp (z * (∑ j, c j * bit (y u j) : ℝ))

lemma one_free (h : Good w y t) {c : J → ℝ} (hc : ∀ j, |c j| ≤ 1)
    (z : ℂ) (hz : ‖z‖ ≤ t/2) : one w y c z ≠ 0 := by
  let b := fun i => Complex.exp (-(z * c i))
  have hb (j : J) : ‖b j‖ < Real.exp t := by
    dsimp only [b]
    rw [Complex.norm_exp,Real.exp_lt_exp]
    apply (Complex.re_le_norm _).trans_lt
    rw [norm_neg,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact ((mul_le_of_le_one_right (norm_nonneg _) (hc j)).trans hz).trans_lt
      (by linarith only [h.ht])
  refine ne_of_eq_of_ne ?_ (mul_ne_zero (Complex.exp_ne_zero (z*(∑ j, (c j:ℂ)))) (h.ok b hb))
  rw [one,mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [mul_left_comm,Complex.ofReal_sum,mul_sum,mul_sum,Complex.exp_sum,Complex.exp_sum,
      ← prod_mul_distrib]
  refine congrArg ((w u:ℂ)*·) (prod_congr rfl fun j _ => ?_)
  cases y u j <;> simp [bit,Lee.tag,b,←Complex.exp_add]

theorem solo (h : Good w y t) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ t/2/2) :
    Calm w (fun u j => bit (y u j)) (16*p/t) p := by
  intro c hc
  let F := one w y c
  have hs (z : ℂ) (hz : z ∈ Metric.sphere (0:ℂ) (t/2)) :
      ‖F z‖^2 ≤ Real.exp (2*t*Fintype.card J) := by
    rw [Metric.mem_sphere,dist_zero_right] at hz
    have hu : ‖F z‖ ≤ Real.exp (t*Fintype.card J) := by
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ u, w u * Real.exp (t*Fintype.card J) := by
          refine sum_le_sum fun u _ => ?_
          rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (h.nn u), Complex.norm_exp]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (h.nn u)
          apply (Complex.re_le_norm _).trans
          rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,hz]
          refine mul_le_mul (by linarith only [h.ht] : t/2 ≤ t) ?_ (abs_nonneg _) h.ht.le
          refine (abs_sum_le_sum_abs _ _).trans ?_
          have hb (j : J) : |c j * bit (y u j)| ≤ 1 := by
            cases y u j <;> simp [bit,hc]
          simpa using sum_le_sum (s:=univ) (fun j _ => hb j)
        _ = _ := by rw [← sum_mul,h.sum,one_mul]
    apply (pow_le_pow_left₀ (norm_nonneg _) hu 2).trans
    rw [sq,← Real.exp_add]; exact le_of_eq (by congr 1;ring)
  have h0 : ‖F 0‖^2 ≤ Real.exp 0 := by
    simp only [F,one,zero_mul,Complex.exp_zero,mul_one,← Complex.ofReal_sum,
      h.sum,Complex.ofReal_one,norm_one,one_pow,Real.exp_zero,le_refl]
  have he := Press.signed_one F (half_pos h.ht) hp hp'
    (fun _ _ => Finset.analyticAt_fun_sum _ fun u _ => analyticAt_const.fun_mul
      (analyticAt_id.fun_mul analyticAt_const).cexp')
    (fun z hz => one_free h hc z
      (by simpa only [Metric.mem_closedBall,dist_zero_right] using hz)) h0 hs
  refine (centered h.nn h.sum _ _ _).trans ?_
  have eq : F p * F (-p) =
      (pairs w (fun u v => Real.exp (p*((∑ j, c j*bit (y u j))-
        (∑ j, c j*bit (y v j))))) : ℂ) := by
    simp only [F,one,pairs,Complex.ofReal_sum,Complex.ofReal_mul,
      Complex.ofReal_exp,Complex.ofReal_sub]
    rw [sum_mul]
    refine sum_congr rfl fun u _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [mul_mul_mul_comm,← Complex.exp_add]
    ring_nf
  rw [eq,Complex.norm_real,Real.norm_eq_abs] at he
  refine (le_abs_self _).trans (he.trans_eq ?_)
  congr 1
  have := h.ht
  field_simp
  ring

end FTOD.FixedClock.Spin
