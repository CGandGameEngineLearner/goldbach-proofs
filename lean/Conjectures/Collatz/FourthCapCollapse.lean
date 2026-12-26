import Mathlib
import Conjectures.Collatz.FourthCapCollapse.Reverse
import Conjectures.Collatz.FourthCapCollapse.Forward

open Finset
open Esythium.ScaleProfilePrimitives Esythium.ScaleProfileResearch CapCollapse

theorem Conjectures.Collatz.FourthCapCollapse : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let U : ℕ → ℕ → ℕ := fun n x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) n; let I : ℕ → Finset ℕ := fun n => Finset.Ico (2 ^ n) (2 ^ (n + 1)); let K : ℕ → ℕ → ℕ := fun n x => ((Finset.range n).filter (fun t => U t x % 2 = 1)).card; let J : ℕ → ℕ → ℕ × ℕ := fun n x => (K n x, U n (x % (2 ^ n))); let Mix : ℕ → ℕ → ℕ → ℕ → Prop := fun n x y z =>
  (∀ j : ℕ, j < n → U j z % 2 = U j x % 2) ∧
  (∀ j : ℕ, j < n → U (n+j) z % 2 = U (n+j) y % 2)
let E : ℕ → Finset ℕ → ℕ := fun n S =>
  ((S ×ˢ S).filter (fun p => (∃ z ∈ S, Mix n p.1 p.2 z) ∧ (∃ z ∈ S, Mix n p.2 p.1 z))).card
let P : ℕ → ℕ → Prop := fun r x => 0 < x ∧ ∃ p : ℕ, 1 ≤ p ∧ p ≤ r ∧ U p x = x
let S : ℕ → ℕ → Finset ℕ := fun r n => (I (2*n)).filter (fun x => P r (U (2*n+2) x) ∧ ¬ P r (U (2*n+1) x))
((∃ M : ℕ, ∀ x p : ℕ, 0 < x → 0 < p → U p x = x → x ≤ M) ↔ (∃ c : ℝ, 0 < c ∧ ∀ r N : ℕ, 1 ≤ r → ∃ n : ℕ, N ≤ n ∧ c * ((S r n).card : ℝ)^2 ≤ (E n (S r n) : ℝ))))) := by
  classical
  intro t₀ u₀ i₀ k₀ j₀ mix₀ e₀ p₀ s₀
  have hs : s₀ = sel := by
    funext r n
    ext x
    unfold s₀ sel starts
    rw [mem_filter,mem_filter]
    change (x ∈ I (2*n) ∧ p₀ r (U (2*n+2) x) ∧ ¬p₀ r (U (2*n+1) x)) ↔
      (x ∈ I (2*n) ∧ Y r (U (2*n) x) = true)
    have hpb (y : ℕ) : P r y = true ↔ p₀ r y := pb
    rw [U_add (2*n) 2, U_add (2*n) 1]
    simp only [Y,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,Ne,hpb]
    rfl
  have he : e₀ = E := by
    funext n S
    unfold e₀ E
    congr 1
    ext x
    simp only [mem_filter]
    rfl
  rw [hs,he]
  exact ⟨forward,reverse_bound⟩
