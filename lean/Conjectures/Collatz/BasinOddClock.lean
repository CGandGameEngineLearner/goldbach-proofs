import Mathlib



theorem Conjectures.Collatz.BasinOddClock : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let C : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else 3 * x + 1; let Cn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => C y) k; ∀ x t j : ℕ, t % 2 = 1 → Cn j x = t → ∃ k : ℕ, k ≤ j ∧ Tn k x = t)) := by
  intro T R C U x t j ht he
  have reach (n : ℕ) : ∃ k ≤ n, R k x = U n x ∨ (U n x % 2 = 0 ∧ R k x = U n x / 2) := by
    induction n with
    | zero => exact ⟨0,le_rfl,.inl rfl⟩
    | succ n ih =>
      obtain ⟨k,hk,e | ⟨h,e⟩⟩ := ih
      · refine ⟨k+1, Nat.succ_le_succ hk, ?_⟩
        change T (R k x) = C (U n x) ∨ C (U n x) % 2 = 0 ∧ T (R k x) = C (U n x)/2
        rw [e]
        dsimp [T,C]
        split <;> omega
      · refine ⟨k,by omega,.inl ?_⟩
        change R k x = C (U n x)
        simp [C,h,e]
  obtain ⟨k,hk,e | ⟨h,_⟩⟩ := reach j
  · exact ⟨k,hk,e.trans he⟩
  · omega
