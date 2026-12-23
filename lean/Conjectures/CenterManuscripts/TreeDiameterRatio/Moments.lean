import Conjectures.CenterManuscripts.TreeDiameterRatio.Recurrence
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/- Mathematics from Ziyu Neroli, The parity of the diameter of unlabelled trees, Dec 2026. -/

open Finset

namespace TreeRatio
noncomputable section

def value (a : ℕ → ℕ) (N : ℕ) (x : ℝ) := ∑ n ∈ range N, (a n : ℝ) * x^n

def moment (a : ℕ → ℕ) (N : ℕ) (x : ℝ) := ∑ n ∈ range N, (n : ℝ) * a n * x^n

def low (h n : ℕ) := small n h

theorem value_nonneg (a : ℕ → ℕ) (N : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ value a N x :=
  sum_nonneg fun _ _ => by positivity

theorem coeff_le (a : ℕ → ℕ) {n N : ℕ} (hn : n < N) {x : ℝ} (hx : 0 ≤ x) :
    (a n : ℝ)*x^n ≤ value a N x :=
  single_le_sum (f := fun i => (a i : ℝ)*x^i) (fun _ _ => by positivity) (mem_range.mpr hn)

theorem slide {a : ℕ → ℕ} (ha : a 0 = 0) (d N : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (∑ n ∈ range N, (a (n-d) : ℝ) * x^n) ≤ x^d * value a N x := by
  have sub : range N ⊆ range (d+N) := range_mono (by omega)
  refine (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => by positivity)).trans ?_
  rw [sum_range_add]
  have hz : (∑ i ∈ range d, (a (i-d) : ℝ) * x^i) = 0 := by
    apply sum_eq_zero
    intro i hi
    rw [Nat.sub_eq_zero_of_le (mem_range.mp hi).le,ha,Nat.cast_zero,zero_mul]
  rw [hz,zero_add,value,mul_sum]
  apply sum_le_sum
  intro i _
  rw [Nat.add_sub_cancel_left,pow_add]
  exact le_of_eq (mul_left_comm _ _ _)

theorem rn_zero : rn 0 = 0 := by rw [← small_stable (h := 0) (by omega),small_zero]

theorem tall_step (n h N : ℕ) (hn : n ≤ N) :
    tall n (h+1) ≤ ∑ d ∈ range N, tall d h * rn (n-d) := by
  let X := Σ i : Fin N, rooted i.val (h ≤ ·) × Roots (n-i.val)
  have inst (i : Fin N) : Finite (rooted i.val (h ≤ ·)) := (finite_rooted _ _).to_subtype
  have card : Nat.card X = ∑ d ∈ range N, tall d h * rn (n-d) := by
    unfold X
    rw [Nat.card_sigma,← Fin.sum_univ_eq_sum_range]
    exact sum_congr rfl fun i _ => Nat.card_prod _ _
  let f : X → Root := fun y => sprout y.2.1.val y.2.2.val
  have good (x : rooted n (h+1 ≤ ·)) : ∃ y, f y = x.val := by
    have he : h+1 ≤ height x.val := x.property.2
    obtain ⟨p,q,eq,hp,_⟩ := maximal_child (r := x.val) (k := height x.val-1) (by omega)
    have ho := x.property.1
    rw [eq,sprout_order] at ho
    have := order_pos q
    let i : Fin N := ⟨order p,by omega⟩
    exact ⟨⟨i,⟨p,rfl,by omega⟩,⟨q,show order q = n-order p by omega⟩⟩,eq.symm⟩
  choose g hg using good
  rw [← card]
  exact Nat.card_le_card_of_injective g fun x y h =>
    Subtype.ext ((hg x).symm.trans ((congrArg f h).trans (hg y)))

theorem tall_bound (h N : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    value (fun n => tall n h) N x ≤ value rn N x ^ (h+1) := by
  induction h with
  | zero =>
    rw [pow_one]
    apply sum_le_sum
    intro n _
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hx _)
    rw [Nat.cast_le]
    change Nat.card (rooted n (0 ≤ ·)) ≤ Nat.card (Roots n)
    exact Nat.card_le_card_of_injective (fun p => (⟨p.val,p.property.1⟩ : Roots n))
      (fun _ _ h => Subtype.ext (Subtype.mk.inj h))
  | succ h ih =>
    rw [pow_succ _ (h+1)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (value_nonneg _ _ hx))
    have ht (n : ℕ) (hn : n ∈ range N) :
        (tall n (h+1) : ℝ) * x^n ≤
        ∑ d ∈ range N, (tall d h : ℝ) * ((rn (n-d) : ℝ) * x^n) := by
      simp_rw [← mul_assoc, ← sum_mul]
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hx _)
      exact_mod_cast tall_step n h N (mem_range.mp hn).le
    refine (sum_le_sum ht).trans ?_
    rw [sum_comm, value, sum_mul]
    apply sum_le_sum
    intro d _
    rw [← mul_sum,mul_assoc]
    exact mul_le_mul_of_nonneg_left (slide rn_zero d N hx) (Nat.cast_nonneg _)

def copies (d N : ℕ) (x : ℝ) := ∑ j ∈ range N, x^((j+1)*d)

theorem first_moment (h N : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    moment (low (h+1)) N x ≤ value (low (h+1)) N x *
      (1 + ∑ d ∈ range N, (d : ℝ) * low h d * copies d N x) := by
  let a := low (h+1)
  let c := fun d : ℕ => (d : ℝ) * low h d
  have eq (n : ℕ) (hn : n ∈ range N) :
      (n : ℝ) * a n * x^n = (a n : ℝ)*x^n +
        ∑ d ∈ range N, c d * ∑ j ∈ range N, (a (n-(j+1)*d) : ℝ)*x^n := by
    have hrec := height_recurrence n h N (mem_range.mp hn).le
    have id : n * a n = a n + (n-1) * a n := by
      cases n with
      | zero => simp [a,low,small_zero]
      | succ n => rw [Nat.succ_sub_one,Nat.succ_mul,add_comm]
    have eq' : (n : ℝ)*a n = (a n : ℝ) +
        ∑ d ∈ range N, c d * ∑ j ∈ range N, (a (n-(j+1)*d) : ℝ) := by
      unfold a c low
      exact_mod_cast id.trans (congrArg (small n (h+1) + ·) hrec)
    rw [eq',add_mul,sum_mul]
    simp only [mul_assoc, sum_mul]
  change (∑ n ∈ range N, (n : ℝ)*a n*x^n) ≤ _
  rw [sum_congr rfl eq, sum_add_distrib, mul_add, mul_one]
  apply add_le_add_right
  rw [sum_comm, mul_sum]
  apply sum_le_sum
  intro d _
  change (∑ n ∈ range N, c d * ∑ j ∈ range N, (a (n-(j+1)*d) : ℝ)*x^n) ≤
    value a N x * (c d * copies d N x)
  rw [← mul_sum, mul_left_comm (value a N x), sum_comm]
  apply mul_le_mul_of_nonneg_left _ (by unfold c; positivity)
  rw [copies,mul_sum]
  apply sum_le_sum
  intro j _
  rw [mul_comm (value a N x)]
  exact slide (a := a) (small_zero _) _ _ hx

end
end TreeRatio
