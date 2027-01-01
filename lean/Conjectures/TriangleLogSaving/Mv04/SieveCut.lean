import Conjectures.TriangleLogSaving.Mv04.SievePeriod

open Finset Filter
open scoped Classical
noncomputable section
namespace MVFour.Sieve
open MvPairEight.Distribution

def integral (S : Finset ℕ) (f : ℕ → ℝ) (c : ℕ → ℝ) :=
  ∑ A ∈ S.powerset, c A.card * ∏ p ∈ A, f p

def bin (d i : ℕ) : ℝ := if i < d then (-1:ℝ)^i else 0
def level (d i : ℕ) : ℝ := if i = d then 1 else 0

lemma integral_next {p : ℕ} {S : Finset ℕ} (hp : p ∉ S) (f c : ℕ → ℝ) :
    integral (insert p S) f c =
      integral S f c + f p * integral S f (fun i => c (i+1)) := by
  rw [integral,sum_powerset_insert hp,integral,integral,mul_sum]
  refine congrArg (_ + ·) (sum_congr rfl fun A hA => ?_)
  have hpa : p ∉ A := fun h => hp (mem_powerset.mp hA h)
  rw [card_insert_of_notMem hpa,prod_insert hpa]
  ring

lemma level_next {p : ℕ} {S : Finset ℕ} (hp : p ∉ S) (f : ℕ → ℝ) (d : ℕ) :
    integral (insert p S) f (level (d+1)) =
      integral S f (level (d+1)) + f p * integral S f (level d) := by
  rw [integral_next hp,show (fun i => level (d+1) (i+1)) = level d by
    funext i; simp [level]]

lemma bin_next {p : ℕ} {S : Finset ℕ} (hp : p ∉ S) (f : ℕ → ℝ) (d : ℕ) :
    integral (insert p S) f (bin (d+1)) =
      integral S f (bin (d+1)) - f p * integral S f (bin d) := by
  rw [integral_next hp,show integral S f (fun i => bin (d+1) (i+1)) = -integral S f (bin d) by
    rw [integral,integral,← sum_neg_distrib]
    refine sum_congr rfl fun A _ => ?_
    by_cases hh : A.card < d <;> simp [bin,pow_succ,hh]]
  ring

lemma level_zero (S : Finset ℕ) (f : ℕ → ℝ) : integral S f (level 0) = 1 := by
  simp [integral,level,ite_mul]

theorem truncation (S : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ p ∈ S, 0 ≤ f p ∧ f p ≤ 1) (d : ℕ) :
    |(∏ p ∈ S, (1-f p)) - integral S f (bin d)| ≤ integral S f (level d) := by
  induction S using Finset.induction_on generalizing d with
  | empty =>
    cases d with
    | zero => simp [integral,level,bin]
    | succ => simp [integral,level,bin]
  | @insert p S hp ih =>
    cases d with
    | zero =>
      rw [level_zero,show integral (insert p S) f (bin 0) = 0 by simp [integral,bin],sub_zero]
      have h (x : ℕ) (hx : x ∈ insert p S) := sub_nonneg.mpr (hf x hx).2
      rw [abs_of_nonneg (prod_nonneg h)]
      exact prod_le_one₀ h fun x hx => sub_le_self _ (hf x hx).1
    | succ d =>
      have hs : ∀ x ∈ S, 0 ≤ f x ∧ f x ≤ 1 := fun x hx => hf x (mem_insert_of_mem hx)
      rw [prod_insert hp,level_next hp,bin_next hp]
      let a := ∏ x ∈ S, (1 - f x)
      rw [show (1-f p)*a-(integral S f (bin (d+1))- f p * integral S f (bin d)) =
        (a-integral S f (bin (d+1))) - f p * (a-integral S f (bin d)) by ring]
      have h0 := (hf p (mem_insert_self _ _)).1
      apply (abs_sub _ _).trans
      rw [abs_mul,abs_of_nonneg h0]
      exact add_le_add (ih hs (d+1)) (mul_le_mul_of_nonneg_left (ih hs d) h0)

lemma level_small {S : Finset ℕ} (h : ∀ p ∈ S, 2 < p) (d : ℕ) :
    integral S a (level d) ≤ Real.exp (4 * ∑ p ∈ S, 1/(p:ℝ)) / 2^d := by
  rw [le_div_iff₀ (by positivity : 0 < (2:ℝ)^d),integral,sum_mul]
  calc
    _ ≤ ∑ A ∈ S.powerset, ∏ p ∈ A, (2*a p) := by
      refine sum_le_sum fun A hA => ?_
      have ha : ∀ p ∈ A, 0 ≤ a p := fun p hp => (a_pos (h p (mem_powerset.mp hA hp))).le
      by_cases hd : A.card = d
      · rw [level,ite_eq_left hd,one_mul,prod_mul_distrib,prod_const,hd,mul_comm]
      · rw [level,ite_eq_right hd,zero_mul,zero_mul]
        exact prod_nonneg fun p hp => mul_nonneg (by norm_num) (ha p hp)
    _ = ∏ p ∈ S, (1 + 2*a p) := (prod_one_add (f := fun p => 2*a p) S).symm
    _ ≤ ∏ p ∈ S, Real.exp (4 * (1/(p:ℝ))) := by
      refine Finset.prod_le_prod₀ (fun p hp => by have := a_pos (h p hp); positivity) ?_
      intro p hp
      linarith only [Real.add_one_le_exp (4 * (1/(p:ℝ))),a_le (h p hp)]
    _ = _ := by rw [← Real.exp_sum,mul_sum]

end MVFour.Sieve
