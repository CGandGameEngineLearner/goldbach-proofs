import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

theorem Conjectures.Collatz.EscapeParityStep : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; ∀ k u v : ℕ, u % 2 = v % 2 → Nat.ModEq (2 ^ k) (T u) (T v) → Nat.ModEq (2 ^ (k + 1)) u v)) := by
  dsimp only
  intro k u v hpar hmod
  have h2 : Nat.ModEq (2 ^ (k + 1)) (2 * (if u % 2 = 0 then u / 2 else (3 * u + 1) / 2))
      (2 * (if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)) := by
    have hm := hmod.mul_left' 2
    rw [show 2 * 2 ^ k = 2 ^ (k + 1) by ring] at hm
    exact hm
  by_cases hu : u % 2 = 0
  · have hv : v % 2 = 0 := hpar.symm.trans hu
    rw [if_pos hu, if_pos hv] at h2
    have hu2 : 2 * (u / 2) = u := by omega
    have hv2 : 2 * (v / 2) = v := by omega
    rw [hu2, hv2] at h2
    exact h2
  · have hv : v % 2 ≠ 0 := by omega
    rw [if_neg hu, if_neg hv] at h2
    have hu2 : 2 * ((3 * u + 1) / 2) = 3 * u + 1 := by omega
    have hv2 : 2 * ((3 * v + 1) / 2) = 3 * v + 1 := by omega
    rw [hu2, hv2] at h2
    have h3 : Nat.ModEq (2 ^ (k + 1)) (3 * u) (3 * v) := Nat.ModEq.add_right_cancel' 1 h2
    have hcop : Nat.Coprime (2 ^ (k + 1)) 3 := (show Nat.Coprime 2 3 by decide).pow_left (k + 1)
    exact Nat.ModEq.cancel_left_of_coprime hcop h3
