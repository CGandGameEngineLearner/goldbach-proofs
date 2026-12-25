import Mathlib

theorem Conjectures.Collatz.ArcOffset : (by
  classical
  exact (let run : ℕ → ℕ → ℕ → ℕ → ℕ → Prop := fun q p z u v =>
      0 < u ∧ 0 < v ∧ q % 4 = 3 ∧ p % 8 = 1 ∧ 1 < p ∧ z % 4 = 3 ∧
      2 ^ u * (p + 1) = 3 ^ u * (q + 1) ∧
      4 ^ v * (z - 1) = 3 ^ v * (p - 1);
    ∀ q p z u v : ℕ, run q p z u v →
      2 ^ (u + 2 * v) * z = 3 ^ (u + v) * q +
        3 ^ v * (3 ^ u - 2 ^ u) + 2 ^ u * (4 ^ v - 3 ^ v) ∧
      3 ^ (u + v) * q < 2 ^ (u + 2 * v) * z))  := by
  dsimp only
  intro q p z u v hr
  rcases hr with ⟨hu, hv, hq, hp, hp1, hz, h1, h2⟩
  have hpow2 : 2 ^ (u + 2 * v) = 2 ^ u * 4 ^ v := by
    rw [show (4:ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]
  have hpow3 : 3 ^ (u + v) = 3 ^ u * 3 ^ v := by rw [pow_add]
  rw [hpow2, hpow3]
  have h1z : (2:ℤ) ^ u * ((p:ℤ) + 1) = (3:ℤ) ^ u * ((q:ℤ) + 1) := by exact_mod_cast h1
  have hz1 : 1 ≤ z := by omega
  have hp1e : 1 ≤ p := by omega
  have h2cast : (4:ℤ) ^ v * ((z - 1 : ℕ) : ℤ) = (3:ℤ) ^ v * ((p - 1 : ℕ) : ℤ) := by exact_mod_cast h2
  have h2z : (4:ℤ) ^ v * ((z:ℤ) - 1) = (3:ℤ) ^ v * ((p:ℤ) - 1) := by
    rw [show ((z - 1 : ℕ) : ℤ) = (z:ℤ) - 1 by rw [Nat.cast_sub hz1]; norm_num,
        show ((p - 1 : ℕ) : ℤ) = (p:ℤ) - 1 by rw [Nat.cast_sub hp1e]; norm_num] at h2cast
    exact h2cast
  have hEqZ : (2:ℤ) ^ u * (4:ℤ) ^ v * (z:ℤ)
      = (3:ℤ) ^ u * (3:ℤ) ^ v * (q:ℤ) + (3:ℤ) ^ v * ((3:ℤ) ^ u - (2:ℤ) ^ u)
        + (2:ℤ) ^ u * ((4:ℤ) ^ v - (3:ℤ) ^ v) := by
    linear_combination (3:ℤ) ^ v * h1z + (2:ℤ) ^ u * h2z
  have hle1 : 2 ^ u ≤ 3 ^ u := by
    exact le_of_lt (Nat.pow_lt_pow_left (by norm_num) (by omega))
  have hle2 : 3 ^ v ≤ 4 ^ v := by
    exact le_of_lt (Nat.pow_lt_pow_left (by norm_num) (by omega))
  have hs1 : Int.subNatNat (3 ^ u) (2 ^ u) = (3:ℤ) ^ u - (2:ℤ) ^ u := by
    rw [Int.subNatNat_of_le hle1]
    norm_num [Nat.cast_sub hle1]
  have hs2 : Int.subNatNat (4 ^ v) (3 ^ v) = (4:ℤ) ^ v - (3:ℤ) ^ v := by
    rw [Int.subNatNat_of_le hle2]
    norm_num [Nat.cast_sub hle2]
  have hEqZ' : (2:ℤ) ^ u * (4:ℤ) ^ v * (z:ℤ)
      = (3:ℤ) ^ u * (3:ℤ) ^ v * (q:ℤ) + (3:ℤ) ^ v * Int.subNatNat (3 ^ u) (2 ^ u)
        + (2:ℤ) ^ u * Int.subNatNat (4 ^ v) (3 ^ v) := by
    simpa [hs1, hs2] using hEqZ
  have hcast : ((2 ^ u * 4 ^ v * z : ℕ) : ℤ) =
      ((3 ^ u * 3 ^ v * q + 3 ^ v * (3 ^ u - 2 ^ u) + 2 ^ u * (4 ^ v - 3 ^ v) : ℕ) : ℤ) := by
    push_cast
    rw [Nat.cast_sub hle1, Nat.cast_sub hle2]
    simpa [hs1, hs2] using hEqZ'
  have hEq : 2 ^ u * 4 ^ v * z = 3 ^ u * 3 ^ v * q + 3 ^ v * (3 ^ u - 2 ^ u) + 2 ^ u * (4 ^ v - 3 ^ v) :=
    Nat.cast_injective hcast
  constructor
  · exact hEq
  · have hp12 : 2 ^ u < 3 ^ u := Nat.pow_lt_pow_left (by norm_num) (by omega)
    have hp34 : 3 ^ v < 4 ^ v := Nat.pow_lt_pow_left (by norm_num) (by omega)
    have hnu : 0 < 3 ^ u - 2 ^ u := Nat.sub_pos_of_lt hp12
    have hnv : 0 < 4 ^ v - 3 ^ v := Nat.sub_pos_of_lt hp34
    have hpos : 0 < 3 ^ v * (3 ^ u - 2 ^ u) + 2 ^ u * (4 ^ v - 3 ^ v) := by positivity
    nlinarith [hEq, hpos]
