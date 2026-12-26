import Conjectures.Collatz.InverseOffsetComparison.Comparison
import Conjectures.Collatz.InverseOffsetComparison.Sandwich

theorem Conjectures.Collatz.InverseOffsetComparison : (by
  classical
  exact (∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k y : ℕ, K ≤ k → 0 < k → y % 3 ≠ 0 → ∀ h : Fin k → ℕ, let B : ℕ := 54; let V : Finset (Fin k → Fin B) := Finset.univ; let A := V.filter (fun v => ∃ z : ℕ → ℕ, z 0 = y ∧ ∀ i : Fin k, let b := B * h i + (v i).val + 1; 2 ^ b * z i.val % 3 = 1 ∧ (i.val + 1 = k ∨ 2 ^ b * z i.val % 9 ≠ 1) ∧ z (i.val + 1) = (2 ^ b * z i.val - 1) / 3); ∀ m : ℕ, let F : Finset (Fin k → Fin B) → ℝ := fun S => ((S.filter (fun v => (∑ i : Fin k, ((v i).val + 1)) ≤ m)).card : ℝ) / (S.card : ℝ); |F A - F V| ≤ ε)) := by
  classical
  intro ε hε
  obtain ⟨K,hK⟩ := IOC.threshold ε hε
  refine ⟨K,?_⟩
  intro k y hk hk' hy h B V A m F
  obtain ⟨w,hw,he⟩ := hK k hk
  exact (IOC.sandwich hk' hy h m w hw (IOC.compare_smooth hk' hy h)).trans he
