import Mathlib



theorem Conjectures.Collatz.BasinBadUnit : (by
  classical
  exact ((¬ (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; ∀ x : ℕ, x ≥ 1 → ∃ k : ℕ, Tn k x = 1)) → (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let R : ℕ → ℕ → Prop := fun x t => ∃ k : ℕ, Tn k x = t; ∃ t : ℕ, 0 < t ∧ t % 2 = 1 ∧ t % 3 ≠ 0 ∧ ¬ R t 1))) := by
  intro hn T U R
  by_contra! h
  have back (x : ℕ) (h' : R (T x) 1) : R x 1 := by
    obtain ⟨k,hk⟩ := h'
    have hs (j : ℕ) : U (j+1) x = U j (T x) := by
      induction j with
      | zero => rfl
      | succ j ih => exact congrArg T ih
    exact ⟨k+1,(hs k).trans hk⟩
  have unit (x : ℕ) (hx : 0 < x) (h3 : x % 3 ≠ 0) : R x 1 := by
    induction x using Nat.strong_induction_on with
    | ind x ih =>
      by_cases h2 : x % 2 = 0
      · apply back
        rw [show T x = x/2 by simp [T,h2]]
        exact ih _ (by omega) (by omega) (by omega)
      · exact h x hx (by omega) h3
  apply hn
  change ∀ x : ℕ, x ≥ 1 → R x 1
  intro x hx
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    apply back
    by_cases h2 : x % 2 = 0
    · rw [show T x = x/2 by simp [T,h2]]
      exact ih _ (by omega) (by omega)
    · rw [show T x = (3*x+1)/2 by simp [T,h2]]
      exact unit _ (by omega) (by omega)
