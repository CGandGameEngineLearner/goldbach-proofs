import Mathlib
open Finset
namespace CoinSketch
variable {n : ℕ}

noncomputable def s (a : Fin n → Bool) (i : Fin n) : ℝ := if a i then 1 else -1

lemma ss (a : Fin n → Bool) (i : Fin n) : s a i * s a i = 1 := by
  unfold s
  split <;> norm_num

def flipAt (i : Fin n) : Equiv.Perm (Fin n → Bool) where
  toFun a j := if j = i then !(a j) else a j
  invFun a j := if j = i then !(a j) else a j
  left_inv a := by funext j; by_cases h : j = i <;> simp [h]
  right_inv a := by funext j; by_cases h : j = i <;> simp [h]

lemma sf (a : Fin n → Bool) (i j : Fin n) :
    s (flipAt i a) j = if j = i then -s a j else s a j := by
  by_cases h : j = i
  · subst j; cases e : a i <;> simp [s, flipAt, e]
  · simp [s, flipAt, h]

lemma vanish (i : Fin n) (f : (Fin n → Bool) → ℝ)
    (e : ∀ a, f (flipAt i a) = - f a) : ∑ a, f a = 0 := by
  have h := Equiv.sum_comp (flipAt i) f
  simp_rw [e, sum_neg_distrib] at h
  linarith

lemma moment (i j k l : Fin n) (h : i ≠ j) :
    (∑ a, s a i * s a j * (s a k * s a l)) =
      if k = i ∧ l = j ∨ k = j ∧ l = i then (2:ℝ)^n else 0 := by
  split
  · next e =>
    rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      simp only [show ∀ a b c, s (n:=n) a b * s a c * (s a b * s a c) = 1 by
        intro a b c; rw [mul_mul_mul_comm, ss, ss, one_mul],
        show ∀ a b c, s (n:=n) a b * s a c * (s a c * s a b) = 1 by
          intro a b c; rw [mul_comm (s a c) (s a b), mul_mul_mul_comm, ss, ss, one_mul]] <;>
      simp
  · next e =>
    by_cases p : k = i
    · subst k
      have q : l ≠ j := fun f => e (.inl ⟨rfl,f⟩)
      apply vanish j; intro a; simp [sf,h,q]
    by_cases q : l = i
    · subst l
      have t : k ≠ j := fun f => e (.inr ⟨f,rfl⟩)
      apply vanish j; intro a; simp [sf,h,t]
    apply vanish i; intro a; simp [sf,h.symm,p,q]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
noncomputable def Q (x : Fin n → E) (a : Fin n → Bool) := ‖∑ i, s a i • x i‖ ^ 2
lemma expand (x : Fin n → E) (a : Fin n → Bool) :
    Q x a = ∑ i, ∑ j, s a i * s a j * inner ℝ (x i) (x j) := by
  simp only [Q, ← real_inner_self_eq_norm_sq, sum_inner, inner_sum,
    real_inner_smul_left, real_inner_smul_right, mul_assoc]
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro j _; rw [real_inner_comm (x j) (x i)]

lemma corr (x : Fin n → E) (i j : Fin n) :
    (∑ a, s a i * s a j * Q x a) =
    if i = j then 2^n * ∑ k, ‖x k‖ ^ 2 else
      2^n * (2 * inner ℝ (x i) (x j)) := by
  simp_rw [expand, mul_sum]
  rw [sum_comm]
  simp_rw [show ∀ k, (∑ a, ∑ l, s a i * s a j * (s a k * s a l * inner ℝ (x k) (x l))) =
    ∑ l, (∑ a, s a i * s a j * (s a k * s a l)) * inner ℝ (x k) (x l) by
      intro k; rw [sum_comm]; simp_rw [sum_mul,mul_assoc]]
  split
  · next he =>
    subst j
    have aux (k l : Fin n) : (∑ a, s a i * s a i * (s a k * s a l)) =
        if k = l then (2:ℝ)^n else 0 := by
      simp only [ss,one_mul]
      split
      · next h => subst l; simp [ss]
      · next h => apply vanish k; intro a; simp [sf,Ne.symm h]
    simp [aux,ite_mul]
  · next h =>
    have aux (k l : Fin n) :
        (∑ a, s a i * s a j * (s a k * s a l)) =
        (if k = i then if l = j then (2:ℝ)^n else 0 else 0) +
        (if k = j then if l = i then (2:ℝ)^n else 0 else 0) := by
      rw [moment i j k l h]; split_ifs <;> simp_all
    simp [aux,add_mul,ite_mul,sum_add_distrib,real_inner_comm (x j) (x i)]
    ring

end CoinSketch
open CoinSketch


theorem Conjectures.Goldbach.Cond2PairedSketch : (∀ (E F : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (n : ℕ) (x : Fin n → E) (y : Fin n → F),
  (∑ ε : Fin n → Bool,
    ‖∑ i : Fin n, (if ε i then (1 : ℝ) else -1) • x i‖ ^ 2 *
    ‖∑ i : Fin n, (if ε i then (1 : ℝ) else -1) • y i‖ ^ 2) =
  (2 : ℝ) ^ n * ((∑ i, ‖x i‖ ^ 2) * (∑ i, ‖y i‖ ^ 2) +
    2 * ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
      Inner.inner ℝ (x i) (x j) * Inner.inner ℝ (y i) (y j))) := by
  intro E F _ _ _ _ n x y
  change ∑ a, Q x a * Q y a = _
  have aux (a : Fin n → Bool) : Q x a * Q y a =
      ∑ i, ∑ j, inner ℝ (x i) (x j) * (s a i * s a j * Q y a) := by
    rw [expand]; simp only [sum_mul]
    apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro j _; ring
  simp_rw [aux]
  rw [sum_comm]
  rw [mul_add, sum_mul, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [sum_comm, ← sum_erase_add _ _ (mem_univ i)]
  simp_rw [← mul_sum, corr]
  simp only [ite_true, real_inner_self_eq_norm_sq]
  rw [add_comm]
  congr 1
  · ring
  · simp only [mul_sum]
    apply sum_congr rfl
    intro j hj
    rw [if_neg (Ne.symm (mem_erase.mp hj).1)]
    ring
