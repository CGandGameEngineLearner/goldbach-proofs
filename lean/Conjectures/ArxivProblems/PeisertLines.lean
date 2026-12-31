import Mathlib
import Conjectures.ArxivProblems.PeisertLines.Lines

/-- A size condition for the line property in a union of cyclotomic classes.
For two classes the condition is automatic at every index at least four. -/
theorem Conjectures.ArxivProblems.PeisertLines : (by
  classical
  exact ∀ q d m r : ℕ, 2 ≤ r → 2 * r ≤ d → d * m = q + 1 →
    (r - 2) ^ 2 * q < (q + 1 + r - 2 * r * m) ^ 2 →
    ∀ (E : Type) [Field E] [Fintype E], Fintype.card E = q ^ 2 →
    ∀ S C : Finset E, q ≤ S.card → C.card ≤ r →
    (∀ x ∈ S, ∀ y ∈ S, x ≠ y → (x - y) ^ ((q - 1) * m) ∈ C) →
    S.card = q ∧ ∃ u v : E, v ≠ 0 ∧
      (∀ x : E, x ∈ S ↔ ∃ z : E, z ^ q = z ∧ x = u + v * z)) := by
  intro q d m r hr hd hm hgap E _ _ hE S C hs hc hab
  have hq : 3 ≤ q := by
    have hn : m ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hm
      omega
    have := Nat.mul_le_mul_right m (show 4 ≤ d by omega)
    omega
  let p := ringChar E
  obtain ⟨n,hp,hcard⟩ := FiniteField.card E p
  let _ : Fact p.Prime := ⟨hp⟩
  have hdiv : q ∣ p ^ (n : ℕ) := by rw [← hcard, hE]; exact dvd_pow_self _ (by decide)
  obtain ⟨k,_,hk⟩ := (Nat.dvd_prime_pow hp).mp hdiv
  have hprime : ∃ n : ℕ, q = p ^ n := ⟨k,hk⟩
  refine PeisertLines.union_transfer hq hprime hE S hs ?_
  intro U hU hu
  exact PeisertLines.rigid hprime hE hq hr hd hm hgap U C hu hc
    (fun x hx y hy => hab x (hU hx) y (hU hy))
