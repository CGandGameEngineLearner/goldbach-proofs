import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Group.Even

theorem Conjectures.RationalDistanceSquare.FiveCommonRoots : (by
  classical
  exact ∀ X Y N : ℤ,
    5 ∣ N → ¬ 5 ∣ X → ¬ 5 ∣ Y →
    (IsSquare (X ^ 2 + Y ^ 2) ∧
      IsSquare ((X - N) ^ 2 + Y ^ 2) ∧
      IsSquare ((X - N) ^ 2 + (Y - N) ^ 2) ∧
      IsSquare (X ^ 2 + (Y - N) ^ 2)) →
    25 ∣ N ∧ 25 ∣ X ^ 2 + Y ^ 2) := by
  intro X Y N hn hx hy h
  have aux (a : ℤ) (ha : ¬ 5 ∣ a) (hs : IsSquare (a ^ 2 + Y ^ 2)) : 25 ∣ a ^ 2 + Y ^ 2 := by
    obtain ⟨z,hz⟩ := hs
    have r (x : ℤ) : (5 ∣ x ∧ x ^ 2 % 5 = 0) ∨ x ^ 2 % 5 = 1 ∨ x ^ 2 % 5 = 4 := by
      rw [sq, Int.mul_emod]
      have he : x % 5 = 0 ∨ x % 5 = 1 ∨ x % 5 = 2 ∨ x % 5 = 3 ∨ x % 5 = 4 := by omega
      rcases he with h|h|h|h|h <;> rw [h] <;> omega
    have e := congrArg (fun v : ℤ => v % 5) hz
    change (a ^ 2 + Y ^ 2) % 5 = z * z % 5 at e
    rw [Int.add_emod, ← sq] at e
    have := r a
    have := r Y
    have := r z
    have hd : 5 ∣ z := by omega
    rw [hz]
    exact mul_dvd_mul hd hd
  have h₁ := aux X hx h.1
  have h₂ := aux (X - N) (by omega) h.2.1
  refine ⟨?_,h₁⟩
  obtain ⟨k,rfl⟩ := hn
  have he : (X - 5 * k) ^ 2 + Y ^ 2 = X ^ 2 + Y ^ 2 + 25 * k ^ 2 - 10 * (X * k) := by ring
  rw [he] at h₂
  have hd : 5 ∣ X * k := by omega
  have hp : Prime (5 : ℤ) := Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 5)
  have hk := (hp.dvd_or_dvd hd).resolve_left hx
  omega
