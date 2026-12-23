import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/- Mathematics from Ziyu Neroli, The parity of the diameter of unlabelled trees, Dec 2026. -/

open Finset

namespace TreeRatio
noncomputable section

abbrev SeqR := ℕ → ℝ

def cv (a b : SeqR) (n : ℕ) := ∑ i ∈ range (n+1), a i * b (n-i)

def unitSeq : SeqR := fun n => if n = 0 then 1 else 0

def ones : SeqR := fun _ => 1

theorem cv_series (a b : SeqR) :
    PowerSeries.mk (cv a b) = PowerSeries.mk a * PowerSeries.mk b := by
  ext n
  simp only [PowerSeries.coeff_mk,PowerSeries.coeff_mul,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk,cv]

theorem mk_inj {a b : SeqR} (h : PowerSeries.mk a = PowerSeries.mk b) : a = b := by
  funext n
  simpa only [PowerSeries.coeff_mk] using congrArg (PowerSeries.coeff n) h

theorem cv_comm (a b : SeqR) : cv a b = cv b a := by
  apply mk_inj
  rw [cv_series,cv_series,mul_comm]

theorem cv_assoc (a b c : SeqR) : cv (cv a b) c = cv a (cv b c) := by
  apply mk_inj
  rw [cv_series,cv_series,cv_series,cv_series,mul_assoc]

theorem cv_add (a b c : SeqR) : cv (a+b) c = cv a c + cv b c := by
  funext n
  simp [cv,add_mul,sum_add_distrib]

theorem cv_sub (a b c : SeqR) : cv (a-b) c = cv a c - cv b c := by
  funext n
  simp [cv,sub_mul,sum_sub_distrib]

theorem cv_right_sub (a b c : SeqR) : cv a (b-c) = cv a b - cv a c := by
  rw [cv_comm,cv_sub,cv_comm b,cv_comm c]

theorem cv_unit (a : SeqR) : cv unitSeq a = a := by
  funext n
  simp [unitSeq,cv,ite_mul]

theorem cv_ones (a : SeqR) (n : ℕ) : cv a ones n = ∑ i ∈ range (n+1), a i := by
  simp [cv,ones]

theorem cv_zero (a b : SeqR) : cv a b 0 = a 0*b 0 := by simp [cv]

theorem cv_nonneg {a b : SeqR} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (n : ℕ) :
    0 ≤ cv a b n := sum_nonneg fun i _ => mul_nonneg (ha i) (hb _)

def derivSeq (a : SeqR) : SeqR := fun i => i * a i

theorem cv_deriv (a b : SeqR) :
    derivSeq (cv a b) = cv (derivSeq a) b + cv (derivSeq b) a := by
  rw [cv_comm (derivSeq b)]
  funext n
  simp only [derivSeq,cv,Pi.add_apply,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have h : (i : ℝ) + (↑(n-i) : ℝ) = n := by
    exact_mod_cast Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))
  linarith only [congrArg (fun u : ℝ => u * a i * b (n-i)) h]

def tailMass (a : SeqR) := ones - cv a ones

def remainder (a : SeqR) := a + a - cv a a

theorem tails (a : SeqR) :
    cv (unitSeq-a) (tailMass a) = tailMass (remainder a) := by
  have h1 : cv (unitSeq-a) ones = tailMass a := by rw [cv_sub,cv_unit]; rfl
  rw [← h1,← cv_assoc,cv_sub,cv_unit,cv_right_sub,cv_comm a unitSeq,cv_unit]
  rw [show unitSeq-a-(a-cv a a) = unitSeq-remainder a by
    funext i; simp only [remainder,Pi.sub_apply,Pi.add_apply]; ring,cv_sub,cv_unit]
  rfl

theorem tail_square (a : SeqR) : cv (tailMass a) (tailMass a) = cv (tailMass (remainder a)) ones := by
  have he : cv (unitSeq-a) ones = tailMass a := by rw [cv_sub,cv_unit]; rfl
  rw [← tails,cv_assoc,cv_comm (tailMass a) ones,← cv_assoc,he]

end
end TreeRatio
