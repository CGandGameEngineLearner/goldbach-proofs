import Conjectures.EdgePublic.FerroFixedLengthConcentration.ColorLaw

noncomputable section
namespace FTOD.FLC.Color
open Finset FixedClock FixedClock.Spin CD Press
open scoped Classical Topology

variable {l D : ℕ} {β t : ℝ}

def rate (D : ℕ) (t : ℝ) := t / ((D:ℝ)+1)

lemma rate_pos (D : ℕ) (ht : 0 < t) : 0 < rate D t := by unfold rate;positivity

def equalHeat (l D : ℕ) (β : ℝ) : Lee.Mat (T D × X l) :=
  fun u v => ∏ i : T D, Clock.free l (dt β D)
    (fun x => u (i,x)) (fun x => v (i+1,x))

lemma equalTower (l D : ℕ) (hb : 0 < β) : Lee.Stable (equalHeat l D β) := by
  intro x y hx hy
  have h : (∏ i : T D, Lee.sym (Clock.free l (dt β D))
      (fun a => x (i,a)) (fun a => y (i+1,a))) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i _ =>
      free_stable l (show 0 < dt β D by unfold dt; positivity) _ _ (fun a => hx _) (fun a => hy _)
  refine ne_of_eq_of_ne ?_ h
  simp_rw [Lee.sym_eq]
  rw [← (flatten l D).sum_comp,Fintype.prod_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [← ((shift l D).trans (flatten l D)).sum_comp,Fintype.prod_sum]
  refine sum_congr rfl fun v _ => ?_
  simp only [equalHeat,flatten,shift,Equiv.coe_fn_mk,Equiv.trans_apply,add_sub_cancel_right,
    Complex.ofReal_prod,Fintype.prod_prod_type,prod_mul_distrib]
  have he := Equiv.prod_comp (Equiv.addRight (1:T D))
    (fun i => ∏ a, Lee.tag (y (i,a)) (v (i-1) a))
  simp only [Equiv.coe_addRight,add_sub_cancel_right] at he
  rw [he]

def sliceLaw (l D : ℕ) (β t : ℝ) (u : Spins l D) :=
  (∑ p, FLC.joint β t p u) / part l β t

lemma sliceLaw_sum (hb : 0 < β) (l : ℕ) (t : ℝ) :
    ∑ u, sliceLaw l D β t u = 1 := by
  rw [show (∑ u, sliceLaw l D β t u) =
     (∑ u : Spins l D, ∑ p, FLC.joint β t p u)/part l β t from (sum_div ..).symm,
    sum_comm]
  simp only [FLC.joint,← mul_sum,sum_dye,FLC.sum_law]
  exact div_self (part_pos l hb t).ne'

lemma sliceLaw_nonneg (hb : 0 < β) (u : Spins l D) :
    0 ≤ sliceLaw l D β t u := by
  refine div_nonneg (sum_nonneg fun p _ => ?_) (part_pos _ hb _).le
  exact mul_nonneg (prod_nonneg fun i _ => ker_nonneg (show 0 < dt β D by unfold dt; positivity).le _)
    (ite_nonneg (Real.exp_pos _).le le_rfl)

theorem sliceLaw_good (hb : 0 < β) (ht : 0 < t) (ht' : t ≤ 1) (l : ℕ) :
    Good (sliceLaw l D β t) (flatten l D) (rate D t) := by
  refine ⟨rate_pos _ ht,?_,sliceLaw_nonneg hb,sliceLaw_sum hb _ _,?_⟩
  · unfold rate
    rw [div_le_iff₀ (by positivity : (0:ℝ) < D+1)]
    linarith only [ht',Nat.cast_nonneg (α:=ℝ) D]
  intro b hb'
  let z := fun k => (Real.exp (-(rate D t)):ℂ)*b k
  have hz : Lee.Small z := by
    intro k
    dsimp only [z]
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact (mul_lt_mul_of_pos_left (hb' k) (Real.exp_pos _)).trans_eq
      (by rw [← Real.exp_add,neg_add_cancel,Real.exp_zero])
  let T0 := ∏ _ : T D × X l, (Real.exp (rate D t/2):ℂ)
  have h0 : T0 ≠ 0 :=
    prod_ne_zero_iff.mpr fun _ _ => Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  refine ne_of_eq_of_ne ?_ (div_ne_zero
    (mul_ne_zero h0 (Solo.diag_ne (equalTower l D hb) hz))
    (Complex.ofReal_ne_zero.mpr (part_pos l hb t).ne'))
  rw [Solo.diagVal,← (flatten l D).sum_comp,mul_sum,sum_div]
  refine sum_congr rfl fun u _ => ?_
  rw [sliceLaw,FLC.sum_joint,Complex.ofReal_div,Complex.ofReal_mul,div_mul_eq_mul_div,
    mul_right_comm _ _ (∏ k, _)]
  have he := tilted_sum (rate D t) u b
  rw [show rate D t = t / ((D:ℝ)+1) from rfl] at he
  rw [he]
  unfold T0 z rate equalHeat
  simp only [flatten,Equiv.coe_fn_mk]
  ring

end FTOD.FLC.Color
