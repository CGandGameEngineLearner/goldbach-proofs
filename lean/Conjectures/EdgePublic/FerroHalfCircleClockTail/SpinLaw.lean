import Conjectures.EdgePublic.FerroHalfCircleClockTail.SpinTensor
import Conjectures.EdgePublic.FerroHalfCircleClockTail.KernelJoint
import Conjectures.EdgePublic.FerroHalfCircleClockTail.KernelSplit

noncomputable section
namespace FTOD.HC.Spin
open Finset HalfPulse
open scoped Classical Topology

open Press
variable {l D : ℕ} {β t : ℝ}

def freq (l D : ℕ) (β t : ℝ) (u : Spins l D) :=
  (∑ p, joint β t p u) / part l β t

def rate (D : ℕ) (t : ℝ) := t / ((D:ℝ)+1)

lemma rate_pos (D : ℕ) (ht : 0 < t) : 0 < rate D t := by unfold rate;positivity

lemma freq_sum (hD : 0 < D) (hb : 0 < β) (l : ℕ) (t : ℝ) :
    ∑ u, freq l D β t u = 1 := by
  rw [show (∑ u, freq l D β t u) =
     (∑ u : Spins l D, ∑ p, joint β t p u)/part l β t from (sum_div ..).symm,
    sum_comm]
  simp only [joint,← mul_sum,sum_dye,sum_law hD]
  exact div_self (part_pos l hb t).ne'

lemma freq_nonneg (hD : 0 < D) (hb : 0 < β) (u : Spins l D) :
    0 ≤ freq l D β t u := by
  refine div_nonneg (sum_nonneg fun p _ => ?_) (part_pos _ hb _).le
  exact mul_nonneg (prod_nonneg fun i _ => ker_nonneg (cell_pos hb hD i).le _)
    (ite_nonneg (Real.exp_pos _).le le_rfl)

theorem freq_good (hD : 0 < D) (hb : 0 < β) (ht : 0 < t) (ht' : t ≤ 1) (l : ℕ) :
    Good (freq l D β t) (flatten l D) (rate D t) := by
  refine ⟨rate_pos _ ht,?_,freq_nonneg hD hb,freq_sum hD hb _ _,?_⟩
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
    (mul_ne_zero h0 (Solo.diag_ne (tower l hb hD) hz))
    (Complex.ofReal_ne_zero.mpr (part_pos l hb t).ne'))
  rw [Solo.diagVal,← (flatten l D).sum_comp,mul_sum,sum_div]
  refine sum_congr rfl fun u _ => ?_
  rw [freq,sum_joint_avg,Complex.ofReal_div,Complex.ofReal_mul,div_mul_eq_mul_div,
    mul_right_comm _ _ (∏ k, _)]
  have he := tilted_sum (rate D t) u b
  rw [show rate D t = t / ((D:ℝ)+1) from rfl] at he
  rw [he]
  unfold T0 z rate chainM
  simp only [flatten,Equiv.coe_fn_mk]
  ring

end FTOD.HC.Spin
