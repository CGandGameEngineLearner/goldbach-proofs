import Mathlib
import Conjectures.TriangleLogSaving.Nx03.X3onto

namespace X3
open Finset XFour
noncomputable section

def stable (f : ℕ → ℝ) : Prop :=
  ∀ (d m : ℕ → ℝ), (∀ x ∈ D, 0 < m x) →
  (∀ i ∈ I, sc d (r i) = 0 ∨ sc m (r i) = 0) → ∑ i ∈ I, f i * sc d (r i) = 0

lemma perturb (m d : ℕ → ℝ) (a b : ℝ) (U : Finset ℕ) :
    sc (fun x => a * m x + b * d x) U = a * sc m U + b * sc d U := by
  simp only [sc, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro x _
  split <;> ring

set_option maxRecDepth 8192 in
lemma twoSignals (d m : ℕ → ℝ) (hm : ∀ x ∈ D, 0 < m x)
    (h : ∀ i ∈ I, sc d (r i) = 0 ∨ sc m (r i) = 0) :
    ∃ w v : ℕ → ℝ, (∀ x ∈ D, 0 < w x) ∧ (∀ x ∈ D, 0 < v x) ∧
      (∀ i ∈ I, sc w (r i)^2 = sc v (r i)^2) ∧
      ∀ x, w x - v x = 2 * d x := by
  let t := (∑ x ∈ D, |d x| / m x) + 1
  have big (x : ℕ) (hx : x ∈ D) : |d x| < t * m x := by
    have q := single_le_sum (f := fun z => |d z| / m z)
      (fun z hz => div_nonneg (abs_nonneg _) (hm z hz).le) hx
    exact (div_lt_iff₀ (hm x hx)).mp (lt_of_le_of_lt q (lt_add_one _))
  refine ⟨fun x => t * m x + 1 * d x, fun x => t * m x + (-1) * d x, ?_, ?_, ?_, ?_⟩
  · intro x hx
    linarith only [(abs_lt.mp (big x hx)).1]
  · intro x hx
    linarith only [(abs_lt.mp (big x hx)).2]
  · intro i hi
    rw [perturb, perturb]
    rcases h i hi with h | h <;> rw [h] <;> ring
  · intro x
    ring

def dot3 (i j k : ℕ) (a b c : ℤ) (l : ℕ) : ℝ :=
  (if l = i then (a : ℝ) else 0) +
  (if l = j then (b : ℝ) else 0) +
  (if l = k then (c : ℝ) else 0)

lemma evalDot {i j k : ℕ} {a b c : ℤ} (hi : i ∈ I) (hj : j ∈ I) (hk : k ∈ I)
    (f : ℕ → ℝ) :
    ∑ l ∈ I, f l * dot3 i j k a b c l = f i * a + f j * b + f k * c := by
  simp only [dot3, mul_add, sum_add_distrib, mul_ite, mul_zero]
  simp [hi,hj,hk]

def cert (i j k : ℕ) (a b c : ℤ) : Prop :=
  ∀ l ∈ Ico 171 175, adj l i * a + adj l j * b + adj l k * c = 0

instance (i j k : ℕ) (a b c : ℤ) : Decidable (cert i j k a b c) := by
  unfold cert
  infer_instance

theorem transmit {i j k : ℕ} {a b c : ℤ} (hi : i ∈ I) (hj : j ∈ I) (hk : k ∈ I)
    (ha : a ≠ 0) (hc : cert i j k a b c)
    (hm : ∃ m : ℕ → ℝ, (∀ x ∈ D, 0 < m x) ∧
        sc m (r i) = 0 ∧ sc m (r j) = 0 ∧ sc m (r k) = 0)
    {f : ℕ → ℝ} (hf : stable f) (fj : f j = 0) (fk : f k = 0) : f i = 0 := by
  obtain ⟨m,hpos,zi,zj,zk⟩ := hm
  obtain ⟨d,hd⟩ := onto (dot3 i j k a b c) (by
    intro l hl
    rw [evalDot hi hj hk]
    exact_mod_cast hc l hl)
  have e := hf d m hpos (by
    intro l hl
    rw [hd l hl]
    by_cases li : l = i
    · exact .inr (li.symm ▸ zi)
    by_cases lj : l = j
    · exact .inr (lj.symm ▸ zj)
    by_cases lk : l = k
    · exact .inr (lk.symm ▸ zk)
    left
    simp [dot3,li,lj,lk])
  have eq : ∑ l ∈ I, f l * dot3 i j k a b c l = 0 :=
    (sum_congr rfl fun l hl => congrArg (f l * ·) (hd l hl).symm).trans e
  rw [evalDot hi hj hk, fj, fk, zero_mul, zero_mul, add_zero, add_zero] at eq
  exact (mul_eq_zero.mp eq).resolve_right (by exact_mod_cast ha)

end
end X3
