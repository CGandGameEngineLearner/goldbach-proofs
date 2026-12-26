import Conjectures.Goldbach.SurplusAffineHingeMove.HPDefs
import Conjectures.Goldbach.SurplusAffineHingeMove.HElementary
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

namespace NianAffineMove.Peel
noncomputable section
open Finset
variable {N m p : ℕ} {P : Finset ℕ}

def wt (N : ℕ) (P : Finset ℕ) : ℝ := ∑ p ∈ P, u N p

def diff (N : ℕ) (P : Finset ℕ) (f : ℝ → ℝ) (z : ℝ) : ℝ :=
  ∑ T ∈ P.powerset, (-1:ℝ)^T.card * f (z - wt N T)

def right (N : ℕ) (P : Finset ℕ) := diff N P (fun z => max 0 z)
def left (N : ℕ) (P : Finset ℕ) := diff N P (fun z => max 0 (-z))

lemma weight_prod (N : ℕ) (hP : ∀ p ∈ P, p.Prime) :
    u N (∏ p ∈ P, p) = wt N P := by
  have hne : ∀ p ∈ P, (p : ℝ) ≠ 0 := fun p hp => Nat.cast_ne_zero.mpr (hP p hp).ne_zero
  unfold wt u
  rw [Nat.cast_prod, Real.log_prod hne]
  simp only [div_eq_mul_inv, sum_mul]

lemma weight_rad (N m : ℕ) : u N (rad m) = wt N m.primeFactors :=
  weight_prod _ (fun _ hp => Nat.prime_of_mem_primeFactors hp)

lemma moebius_sum (N : ℕ) (hm : 0 < m) (f : ℝ → ℝ) (z : ℝ) :
    (∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℝ) * f (z - u N d)) =
      diff N m.primeFactors f z := by
  rw [← sum_filter_of_ne (p := Squarefree), Nat.sum_divisors_filter_squarefree hm.ne',
    Nat.factors_eq]
  · refine sum_congr (show m.primeFactors.powerset = m.primeFactors.powerset from rfl) ?_
    intro T hT
    have hsub : T ⊆ m.primeFactors := mem_powerset.mp hT
    have ht : ∀ p ∈ T, p.Prime := fun _ hp => Nat.prime_of_mem_primeFactors (hsub hp)
    rw [T.prod_val,Function.id_def,weight_prod _ ht,
      ArithmeticFunction.isMultiplicative_moebius.map_prod_of_subset_primeFactors m T hsub]
    have hh : (∏ p ∈ T, ArithmeticFunction.moebius p) = (-1:ℤ)^T.card := by
      rw [← prod_const]
      exact prod_congr rfl fun _ hp => ArithmeticFunction.moebius_apply_prime (ht _ hp)
    rw [hh]
    simp
  · intro d _ hd
    by_contra hs
    exact hd (by simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs])

lemma right_eq (N : ℕ) (hm : 0 < m) : H N m = right N m.primeFactors := by
  funext z
  exact moebius_sum N hm (fun x => max 0 x) z

lemma left_eq (N : ℕ) (hm : 0 < m) : G N m = left N m.primeFactors := by
  funext z
  simpa only [neg_sub,G,left] using moebius_sum N hm (fun x => max 0 (-x)) z

lemma diff_insert (N : ℕ) (hp : p ∉ P) (f : ℝ → ℝ) (z : ℝ) :
    diff N (insert p P) f z = diff N P f z - diff N P f (z-u N p) := by
  unfold diff
  rw [sum_powerset_insert hp, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun T hT => ?_
  have hpT : p ∉ T := notMem_mono (mem_powerset.mp hT) hp
  rw [card_insert_of_notMem hpT, pow_succ, wt, sum_insert hpT, sub_add_eq_sub_sub]
  simp [wt]

lemma right_insert (N : ℕ) (hp : p ∉ P) (z : ℝ) :
    right N (insert p P) z = right N P z - right N P (z-u N p) :=
  diff_insert N hp _ z

lemma left_insert (N : ℕ) (hp : p ∉ P) (z : ℝ) :
    left N (insert p P) z = left N P z - left N P (z-u N p) :=
  diff_insert N hp _ z

@[simp] lemma right_empty (N : ℕ) (z : ℝ) : right N ∅ z = max 0 z := by
  simp [right,diff,wt]
@[simp] lemma left_empty (N : ℕ) (z : ℝ) : left N ∅ z = max 0 (-z) := by
  simp [left,diff,wt]

lemma u_mono (hL : 0 < Real.log N) {p q : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q) :
    u N p ≤ u N q :=
  div_le_div_of_nonneg_right (Real.log_le_log (by exact_mod_cast (show 0 < p by omega))
    (by exact_mod_cast hpq)) hL.le

lemma u_nn (hL : 0 < Real.log N) (p : ℕ) : 0 ≤ u N p := by
  rcases Nat.eq_zero_or_pos p with h|h
  · simp [h,u]
  exact div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ p from h))) hL.le

lemma u_top (hL : 0 < Real.log N) (hp : 1 ≤ p) (hpn : p ≤ N) : u N p ≤ 1 := by
  exact (u_mono hL hp hpn).trans_eq (div_self hL.ne')

lemma wt_mono (hL : 0 < Real.log N) {T : Finset ℕ} (hT : T ⊆ P) : wt N T ≤ wt N P :=
  sum_le_sum_of_subset_of_nonneg hT (fun p _ _ => u_nn hL p)

end
end NianAffineMove.Peel
