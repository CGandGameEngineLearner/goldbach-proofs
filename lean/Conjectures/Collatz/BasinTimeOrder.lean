import Mathlib



theorem Conjectures.Collatz.BasinTimeOrder : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let R : ℕ → ℕ → Prop := fun x t => ∃ k : ℕ, Tn k x = t; ∀ x a b : ℕ, R x a → R x b → R a b ∨ R b a)) := by
  intro T R H x a b ha hb
  have add (i j : ℕ) : R j (R i x) = R (i+j) x := by
    induction j with
    | zero => rfl
    | succ j ih => exact congrArg T ih
  obtain ⟨i,rfl⟩ := ha
  obtain ⟨j,rfl⟩ := hb
  rcases le_total i j with h | h
  · exact .inl ⟨j-i, (add i _).trans (by rw [Nat.add_sub_of_le h])⟩
  · exact .inr ⟨i-j, (add j _).trans (by rw [Nat.add_sub_of_le h])⟩
