import Mathlib



theorem Conjectures.Collatz.SpineClose : (by
  classical
  exact ((let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; ∀ x : ℕ, x ≥ 1 → ∃ i j : ℕ, i < j ∧ Tn i x = Tn j x) → (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; ¬ ∃ x k : ℕ, x > 2 ∧ k > 0 ∧ Tn k x = x) → (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; ∀ x : ℕ, x ≥ 1 → ∃ k : ℕ, Tn k x = 1))) := by
  let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3*x+1)/2
  let R : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k
  intro rep noLoop _ _ x hx
  obtain ⟨i,j,hij,h⟩ := rep x hx
  have add (a b : ℕ) : R b (R a x) = R (a+b) x := by
    induction b with
    | zero => rfl
    | succ b ih => exact congrArg T ih
  have pos (k : ℕ) : 1 ≤ R k x := by
    induction k with
    | zero => exact hx
    | succ k ih =>
      change 1 ≤ T (R k x)
      unfold T
      split <;> omega
  have le : R i x ≤ 2 := by
    by_contra! hi
    apply noLoop
    refine ⟨R i x,j-i,hi,by omega,?_⟩
    change R (j-i) (R i x) = R i x
    rw [add, Nat.add_sub_of_le hij.le]
    exact h.symm
  have p := pos i
  rcases (show R i x = 1 ∨ R i x = 2 by omega) with hy | hy
  · exact ⟨i,hy⟩
  · refine ⟨i+1,?_⟩
    change T (R i x) = 1
    rw [hy]
    rfl
