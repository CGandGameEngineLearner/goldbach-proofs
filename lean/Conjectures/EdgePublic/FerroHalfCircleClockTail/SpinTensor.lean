import Conjectures.EdgePublic.FerroHalfCircleClockTail.SpinMargin

noncomputable section
namespace FTOD.HC.Spin
open Finset HalfPulse
open scoped Classical Topology

open Lee Press
variable {l D : ℕ} {β t : ℝ}

def flatten (l D : ℕ) : Spins l D ≃ ((T D × X l) → Bool) where
  toFun u := fun q => u q.1 q.2
  invFun a := fun i x => a (i,x)
  left_inv _ := rfl
  right_inv _ := rfl

def chainM (l D : ℕ) (β : ℝ) : Lee.Mat (T D × X l) :=
  fun u v => ∏ i : T D, Clock.free l (time β D i)
    (fun x => u (i,x)) (fun x => v (i+1,x))

def shift (l D : ℕ) : Spins l D ≃ Spins l D where
  toFun v := fun i => v (i-1)
  invFun v := fun i => v (i+1)
  left_inv v := by simp
  right_inv v := by simp

lemma cell_pos (hb : 0 < β) (hD : 0 < D) (i : T D) : 0 < time β D i := by
  unfold time small
  split <;> positivity

lemma free_stable (l : ℕ) {r : ℝ} (hr : 0 < r) : Lee.Stable (Clock.free l r) := by
  have h := Press.Disc.heat_stable l (show 0 < 2*r by positivity)
  rw [spinH,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h
  exact h

lemma tower (l : ℕ) (hb : 0 < β) (hD : 0 < D) : Lee.Stable (chainM l D β) := by
  intro x y hx hy
  have h : (∏ i : T D, Lee.sym (Clock.free l (time β D i))
      (fun a => x (i,a)) (fun a => y (i+1,a))) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i _ =>
      free_stable l (cell_pos hb hD i) _ _ (fun a => hx _) (fun a => hy _)
  refine ne_of_eq_of_ne ?_ h
  simp_rw [Lee.sym_eq]
  rw [← (flatten l D).sum_comp,Fintype.prod_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [← ((shift l D).trans (flatten l D)).sum_comp,Fintype.prod_sum]
  refine sum_congr rfl fun v _ => ?_
  simp only [chainM,flatten,shift,Equiv.coe_fn_mk,Equiv.trans_apply,add_sub_cancel_right,
    Complex.ofReal_prod,Fintype.prod_prod_type,prod_mul_distrib]
  have he := Equiv.prod_comp (Equiv.addRight (1:T D))
    (fun i => ∏ a, Lee.tag (y (i,a)) (v (i-1) a))
  simp only [Equiv.coe_addRight,add_sub_cancel_right] at he
  rw [he]

lemma tilted_sum (t : ℝ) (u : Spins l D) (b : T D × X l → ℂ) :
    (Real.exp (t * ∑ i, spinSum (u i)):ℂ) *
        ∏ k : T D × X l, Lee.tag (b k) (flatten l D u k) =
      (∏ _ : T D × X l, (Real.exp (t/2):ℂ)) *
        ∏ k : T D × X l, Lee.tag ((Real.exp (-t):ℂ)*b k) (flatten l D u k) := by
  rw [show (∑ i, spinSum (u i)) = ∑ k, spinValue (flatten l D u k) by
    (rw [Fintype.sum_prod_type];rfl),mul_sum,Real.exp_sum,Complex.ofReal_prod,
    ← prod_mul_distrib,← prod_mul_distrib]
  refine prod_congr rfl fun k _ => ?_
  cases flatten l D u k
  · simp only [spinValue,Bool.false_eq_true,ite_false,tag,← mul_assoc,
      ← Complex.ofReal_mul,← Real.exp_add]
    rw [show t*(-1/2) = t/2 + -t by ring]
  · simp only [spinValue,ite_true,tag,mul_one]
    rw [show t*(1/2) = t/2 by ring]

end FTOD.HC.Spin
