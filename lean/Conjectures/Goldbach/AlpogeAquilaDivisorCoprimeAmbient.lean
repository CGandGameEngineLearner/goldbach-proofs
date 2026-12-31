import Mathlib

theorem Conjectures.Goldbach.AlpogeAquilaDivisorCoprimeAmbient : (∀ a h N : ℕ,
  h ∣ a → 1 ≤ a → Nat.Coprime a N →
  h ≤ a ∧ Nat.Coprime h N ∧ 0 < h) := by
  intro a h N hd ha hcop
  exact ⟨Nat.le_of_dvd (by omega) hd, Nat.Coprime.coprime_dvd_left hd hcop, Nat.pos_of_dvd_of_pos hd (by omega)⟩
