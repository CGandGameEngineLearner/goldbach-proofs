import Mathlib
import Conjectures.CenterManuscripts.SexticCompleteFamily.NormalParam

/-! Two-branch sextic encoding data for fixed (N, a, b) with d = 17*(2^N - 1):
    Choose c0 : Z with 7*c0 ≡ 2 (mod d), 3 | c0, 9 ∤ c0.
    T = d * X, D = 3^k + 1,
    G = c0 + T^D, J1 = G - 2, J2 = G - 1,
    F_i = 1 + 2 * T^(3^i) * J1 * J2. -/

open Polynomial

namespace SCF
noncomputable section

/-- Parameters bundled for clean passing across modules. -/
structure Cfg where
  N : ℕ
  hN : N.Prime
  h5 : 5 ≤ N
  h11 : N ≠ 11
  h53 : N ≠ 53
  a : ℤ
  b : ℤ
  ha : (17 * ((2 : ℤ) ^ N - 1)) ∣ 7 * a - 45000
  hb : (17 * ((2 : ℤ) ^ N - 1)) ∣ 7 * b - 27000

def Cfg.d (P : Cfg) : ℤ := 17 * ((2 : ℤ) ^ P.N - 1)

theorem Cfg.ha_d (P : Cfg) : P.d ∣ 7 * P.a - 45000 := P.ha

theorem Cfg.hb_d (P : Cfg) : P.d ∣ 7 * P.b - 27000 := P.hb

theorem Cfg.d_pos (P : Cfg) : 0 < P.d := by
  unfold Cfg.d
  have h32 : (32 : ℤ) ≤ (2 : ℤ) ^ P.N := by
    have h1 : (2 : ℤ) ^ 5 ≤ (2 : ℤ) ^ P.N := pow_le_pow_right₀ (by norm_num) P.h5
    norm_num at h1; exact h1
  linarith

theorem Cfg.d_ne_zero (P : Cfg) : P.d ≠ 0 := P.d_pos.ne'

theorem Cfg.d_odd (P : Cfg) : Odd P.d := by
  have h2 := d_coprime_two (N := P.N) (by have := P.h5; omega)
  have hnd : ¬ (2 : ℤ) ∣ P.d := (Int.prime_two.coprime_iff_not_dvd).mp h2
  rcases Int.even_or_odd P.d with ⟨r, hr⟩ | ho
  · exfalso; exact hnd ⟨r, by linarith⟩
  · exact ho

theorem Cfg.cop_9_d (P : Cfg) : IsCoprime (9 : ℤ) P.d := by
  rw [show (9 : ℤ) = 3 ^ 2 by norm_num]
  exact (d_coprime_3 P.hN P.h5).pow_left

theorem Cfg.cop_7_d (P : Cfg) : IsCoprime (7 : ℤ) P.d := d_coprime_7 P.hN P.h5

theorem Cfg.cop_b_d (P : Cfg) : IsCoprime P.b P.d := by
  have h27 : IsCoprime (27000 : ℤ) P.d := by
    rw [show (27000 : ℤ) = 2 ^ 3 * 3 ^ 3 * 5 ^ 3 by norm_num]
    exact ((d_coprime_two (by have := P.h5; omega)).pow_left.mul_left
      (d_coprime_3 P.hN P.h5).pow_left).mul_left (d_coprime_5 P.hN P.h5).pow_left
  obtain ⟨q, hq⟩ := P.hb_d
  obtain ⟨u, v, huv⟩ := h27
  refine ⟨7 * u, v - u * q, ?_⟩
  have hb7 : 7 * P.b = 27000 + P.d * q := by linarith
  calc 7 * u * P.b + (v - u * q) * P.d = u * (7 * P.b) + v * P.d - u * q * P.d := by ring
    _ = u * (27000 + P.d * q) + v * P.d - u * q * P.d := by rw [hb7]
    _ = u * 27000 + v * P.d := by ring
    _ = 1 := huv

theorem exists_c0 (P : Cfg) :
    ∃ c0 : ℤ, P.d ∣ 7 * c0 - 2 ∧ (3 : ℤ) ∣ c0 ∧ ¬ (9 : ℤ) ∣ c0 := by
  obtain ⟨u7, v7, h7⟩ := P.cop_7_d
  -- x1 = 2 * u7 satisfies 7 * x1 ≡ 2 (mod d)
  obtain ⟨u9, v9, h9⟩ := P.cop_9_d
  -- By CRT: c0 = 2 * u7 * (9 * u9) + 3 * (P.d * v9)
  let c0 : ℤ := 2 * u7 * (9 * u9) + 3 * (P.d * v9)
  refine ⟨c0, ?_, ?_, ?_⟩
  · refine ⟨2 * u7 * (-7 * v9) + 2 * (-v7) + 21 * v9, ?_⟩
    have h1 : 9 * u9 = 1 - P.d * v9 := by linarith
    have h2 : 7 * u7 = 1 - P.d * v7 := by linarith
    dsimp only [c0]
    rw [h1]
    linear_combination 2 * h2
  · exact ⟨2 * u7 * (3 * u9) + P.d * v9, by dsimp only [c0]; ring⟩
  · intro hdiv
    obtain ⟨m, hm⟩ := hdiv
    have h3 : (9 : ℤ) ∣ 3 * (P.d * v9) := ⟨m - 2 * u7 * u9, by dsimp only [c0] at hm; linarith⟩
    have h3' : (3 : ℤ) ∣ P.d * v9 := by
      obtain ⟨r, hr⟩ := h3; exact ⟨r, by linarith⟩
    have h91 : P.d * v9 = 1 - 9 * u9 := by linarith
    rw [h91] at h3'
    obtain ⟨r, hr⟩ := h3'
    omega

def Cfg.c0 (P : Cfg) : ℤ := Classical.choose (exists_c0 P)

theorem Cfg.c0_mod_d (P : Cfg) : P.d ∣ 7 * P.c0 - 2 := (Classical.choose_spec (exists_c0 P)).1
theorem Cfg.c0_dvd3 (P : Cfg) : (3 : ℤ) ∣ P.c0 := (Classical.choose_spec (exists_c0 P)).2.1
theorem Cfg.c0_ndvd9 (P : Cfg) : ¬ (9 : ℤ) ∣ P.c0 := (Classical.choose_spec (exists_c0 P)).2.2

theorem Cfg.cop_c0_d (P : Cfg) : IsCoprime P.c0 P.d := by
  obtain ⟨q, hq⟩ := P.c0_mod_d
  obtain ⟨u2, v2, h2⟩ := d_coprime_two (N := P.N) (by have := P.h5; omega)
  refine ⟨7 * u2, v2 - u2 * q, ?_⟩
  have hc7 : 7 * P.c0 = 2 + P.d * q := by linarith
  calc 7 * u2 * P.c0 + (v2 - u2 * q) * P.d = u2 * (7 * P.c0) + v2 * P.d - u2 * q * P.d := by ring
    _ = u2 * (2 + P.d * q) + v2 * P.d - u2 * q * P.d := by rw [hc7]
    _ = u2 * 2 + v2 * P.d := by ring
    _ = 1 := h2

theorem Cfg.dvd17_d (P : Cfg) : (17 : ℤ) ∣ P.d := ⟨(2 : ℤ) ^ P.N - 1, rfl⟩

/-! ## Polynomial definitions -/

def dd (k : ℕ) : ℕ := 3 ^ k + 1

def TT (P : Cfg) : ℤ[X] := C P.d * X

def GG (P : Cfg) (k : ℕ) : ℤ[X] := C P.c0 + TT P ^ dd k

def J1 (P : Cfg) (k : ℕ) : ℤ[X] := GG P k - C 2

def J2 (P : Cfg) (k : ℕ) : ℤ[X] := GG P k - 1

def FF (P : Cfg) (k i : ℕ) : ℤ[X] := 1 + C 2 * TT P ^ (3 ^ i) * J1 P k * J2 P k

def FA (P : Cfg) (k : ℕ) : ℤ[X] := GG P k * ∏ i : Fin k, FF P k i

theorem dd_pos (k : ℕ) : 0 < dd k := by unfold dd; positivity

theorem GG_eq_J1 (P : Cfg) (k : ℕ) : GG P k = C 2 + J1 P k := by unfold J1; ring

theorem GG_eq_J2 (P : Cfg) (k : ℕ) : GG P k = 1 + J2 P k := by unfold J2; ring

theorem J2_eq_J1 (P : Cfg) (k : ℕ) : J2 P k = J1 P k + 1 := by
  unfold J1 J2; rw [show (C 2 : ℤ[X]) = 1 + 1 by norm_num]; ring

theorem TT_pow (P : Cfg) (n : ℕ) : TT P ^ n = C (P.d ^ n) * X ^ n := by
  simp [TT, mul_pow]

end
end SCF
