import Mathlib



theorem Conjectures.Collatz.BasinFinitePrefix : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let R : ℕ → ℕ → Prop := fun x t => ∃ k : ℕ, Tn k x = t; ∀ X : ℕ, ∃ H : ℕ, ∀ x : ℕ, 1 ≤ x → x ≤ X → (R x 1 ↔ ∃ k : ℕ, k ≤ H ∧ Tn k x = 1))) := by
  intro _ U R X
  induction X with
  | zero => exact ⟨0,fun x h h' => by omega⟩
  | succ n ih =>
    obtain ⟨H,hH⟩ := ih
    obtain ⟨J,hJ⟩ : ∃ J, R (n+1) 1 → U J (n+1) = 1 := by
      by_cases e : R (n+1) 1
      · obtain ⟨j,hj⟩ := e
        exact ⟨j,fun _ => hj⟩
      · exact ⟨0,fun a => (e a).elim⟩
    refine ⟨H+J,fun x hx h => ⟨?_,fun ⟨k,_,hk⟩ => ⟨k,hk⟩⟩⟩
    intro e
    rcases h.eq_or_lt with rfl | lt
    · exact ⟨J,by omega,hJ e⟩
    · obtain ⟨k,hk,h'⟩ := (hH x hx (by omega)).mp e
      exact ⟨k,by omega,h'⟩
