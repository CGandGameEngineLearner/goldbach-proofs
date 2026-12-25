import Mathlib

open Finset

private lemma sumBlocks (f : ℕ → ℝ) (k l : ℕ) :
    (∑ n ∈ range (k*l), f n) = ∑ j ∈ range k, ∑ i ∈ range l, f (j*l+i) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ]

theorem Conjectures.Collatz.BasinCellCount : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let R : ℕ → ℕ → Prop := fun x t => ∃ k : ℕ, Tn k x = t; let cnt : ℕ → (ℕ → Prop) → ℕ := fun n p => (@Finset.filter ℕ p (fun i => Classical.propDecidable (p i)) (Finset.range n)).card; let F : ℕ → ℕ → ℝ := fun t X => (cnt X (fun i => R (i + 1) t) : ℝ); let hi : ℕ → ℕ → ℕ → ℕ → ℕ := fun t X l k => cnt k (fun j => ∃ i : ℕ, i < l ∧ R (X + 1 + j * l + i) t); let lo : ℕ → ℕ → ℕ → ℕ → ℕ := fun t X l k => cnt k (fun j => ∀ i : ℕ, i < l → R (X + 1 + j * l + i) t); ∀ X l k t : ℕ, 0 < l → (lo t X l k : ℝ) * l ≤ F t (X + k * l) - F t X ∧ F t (X + k * l) - F t X ≤ (hi t X l k : ℝ) * l)) := by
  classical
  intro _ _ R cnt F hi lo X l k t _
  have ind (n : ℕ) (p : ℕ → Prop) :
      (cnt n p : ℝ) = ∑ j ∈ range n, if p j then (1:ℝ) else 0 := by
    rw [sum_boole]
  simp only [F,lo,hi,ind,sum_range_add,add_sub_cancel_left,sum_mul]
  rw [sumBlocks]
  constructor
  · apply sum_le_sum
    intro j _
    rw [show (l:ℝ) = ∑ _i ∈ range l, (1:ℝ) by simp,mul_sum]
    apply sum_le_sum
    intro i hi'
    rw [show X + (j*l+i) + 1 = X+1+j*l+i by omega]
    split
    · rename_i h
      simp [h i (mem_range.mp hi')]
    · simp; split <;> norm_num
  · apply sum_le_sum
    intro j _
    rw [show (l:ℝ) = ∑ _i ∈ range l, (1:ℝ) by simp,mul_sum]
    apply sum_le_sum
    intro i hi'
    rw [show X + (j*l+i) + 1 = X+1+j*l+i by omega]
    by_cases h : R (X+1+j*l+i) t
    · have h' : ∃ a < l, R (X+1+j*l+a) t := ⟨i,mem_range.mp hi',h⟩
      simp [h,h']
    · simp [h]; split <;> norm_num
