import Mathlib
import Conjectures.Collatz.InverseWindowCriterion.Lower
import Conjectures.Collatz.InverseWindowCriterion.Cycle
import Conjectures.Collatz.InverseWindowCriterion.Forward

open InvWin

theorem Conjectures.Collatz.InverseWindowCriterion : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let I : ℕ → Finset ℕ := fun n => Finset.Ico (2 ^ n) (2 ^ (n + 1)); let P : ℕ → ℕ → Prop := fun n y => 0 < y ∧ ∃ p : ℕ, 0 < p ∧ p ≤ n ∧ Tn p y = y; let W : ℕ → ℕ → ℕ := fun n a => ((I n).filter (fun x => a ≤ x ∧ x < a + n ∧ P n (Tn n x))).card; ((∃ M : ℕ, ∀ x p : ℕ, 0 < x → 0 < p → Tn p x = x → x ≤ M) ↔ (∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∃ n : ℕ, 2 ^ (7 * k) ≤ n ∧ n ≤ 2 ^ (9 * k) ∧ ∀ a : ℕ, (W n a) ^ 5 ≤ n)))) := by
  classical
  intro t₀ r₀ i₀ p₀ w₀
  have hw : w₀ = W := by
    funext n a
    unfold w₀ W
    congr 1
    ext x
    simp only [Finset.mem_filter]
    rfl
  rw [hw]
  change Bounded ↔ ∃ L : ℕ, ∀ k : ℕ, L ≤ k → ∃ n : ℕ,
    2^(7*k) ≤ n ∧ n ≤ 2^(9*k) ∧ ∀ a : ℕ, W n a ^ 5 ≤ n
  constructor
  · intro hb
    obtain ⟨L, hL⟩ := forward hb
    exact ⟨L, fun k hk => ⟨2^(7*k), le_rfl, Nat.pow_le_pow_right (by decide) (by omega), hL k hk⟩⟩
  · rintro ⟨L, hL⟩
    by_contra hb
    obtain ⟨k,y,hk,hl,hu,hy,hp⟩ := large_cycle hb (max L 20)
    obtain ⟨n,hn,hn',h⟩ := hL k (le_trans (le_max_left _ _) hk)
    obtain ⟨a,ha⟩ := fail_window k y n (le_trans (le_max_right _ _) hk) hl hu hy hp hn hn'
    exact ha.not_ge (h a)
