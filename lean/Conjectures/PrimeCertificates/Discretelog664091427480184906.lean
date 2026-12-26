import Mathlib

theorem Conjectures.PrimeCertificates.Discretelog664091427480184906 : ∃ x : ℕ, x < 4692726930913596623 ∧ (2 : ZMod 4692726930913596623) ^ x = (664091427480184906 : ZMod 4692726930913596623) :=
  ⟨1656746891959462206, by norm_num, by
    have s0 : (2 : ZMod 4692726930913596623) ^ (2 ^ 0) = 2 := by norm_num
    have s1 : (2 : ZMod 4692726930913596623) ^ (2 ^ 4) = 65536 := by rw [show (2 : ℕ) ^ 4 = 2 ^ 0 * 16 by norm_num, pow_mul, s0]; decide
    have s2 : (2 : ZMod 4692726930913596623) ^ (2 ^ 8) = 2437814499633963569 := by rw [show (2 : ℕ) ^ 8 = 2 ^ 4 * 16 by norm_num, pow_mul, s1]; decide
    have s3 : (2 : ZMod 4692726930913596623) ^ (2 ^ 12) = 2539829622801682979 := by rw [show (2 : ℕ) ^ 12 = 2 ^ 8 * 16 by norm_num, pow_mul, s2]; decide
    have s4 : (2 : ZMod 4692726930913596623) ^ (2 ^ 16) = 1291291566192937163 := by rw [show (2 : ℕ) ^ 16 = 2 ^ 12 * 16 by norm_num, pow_mul, s3]; decide
    have s5 : (2 : ZMod 4692726930913596623) ^ (2 ^ 20) = 2361819173173351806 := by rw [show (2 : ℕ) ^ 20 = 2 ^ 16 * 16 by norm_num, pow_mul, s4]; decide
    have s6 : (2 : ZMod 4692726930913596623) ^ (2 ^ 24) = 969239968694749165 := by rw [show (2 : ℕ) ^ 24 = 2 ^ 20 * 16 by norm_num, pow_mul, s5]; decide
    have s7 : (2 : ZMod 4692726930913596623) ^ (2 ^ 28) = 2869286156736938169 := by rw [show (2 : ℕ) ^ 28 = 2 ^ 24 * 16 by norm_num, pow_mul, s6]; decide
    have s8 : (2 : ZMod 4692726930913596623) ^ (2 ^ 32) = 208647764646100961 := by rw [show (2 : ℕ) ^ 32 = 2 ^ 28 * 16 by norm_num, pow_mul, s7]; decide
    have s9 : (2 : ZMod 4692726930913596623) ^ (2 ^ 36) = 2456100100338430995 := by rw [show (2 : ℕ) ^ 36 = 2 ^ 32 * 16 by norm_num, pow_mul, s8]; decide
    have s10 : (2 : ZMod 4692726930913596623) ^ (2 ^ 40) = 2537386248084818023 := by rw [show (2 : ℕ) ^ 40 = 2 ^ 36 * 16 by norm_num, pow_mul, s9]; decide
    have s11 : (2 : ZMod 4692726930913596623) ^ (2 ^ 44) = 106132233985334464 := by rw [show (2 : ℕ) ^ 44 = 2 ^ 40 * 16 by norm_num, pow_mul, s10]; decide
    have s12 : (2 : ZMod 4692726930913596623) ^ (2 ^ 48) = 2728816385553801768 := by rw [show (2 : ℕ) ^ 48 = 2 ^ 44 * 16 by norm_num, pow_mul, s11]; decide
    have s13 : (2 : ZMod 4692726930913596623) ^ (2 ^ 52) = 912220248721520209 := by rw [show (2 : ℕ) ^ 52 = 2 ^ 48 * 16 by norm_num, pow_mul, s12]; decide
    have s14 : (2 : ZMod 4692726930913596623) ^ (2 ^ 56) = 724159602614563199 := by rw [show (2 : ℕ) ^ 56 = 2 ^ 52 * 16 by norm_num, pow_mul, s13]; decide
    have s15 : (2 : ZMod 4692726930913596623) ^ (2 ^ 60) = 3676566734997919795 := by rw [show (2 : ℕ) ^ 60 = 2 ^ 56 * 16 by norm_num, pow_mul, s14]; decide
    rw [show 1656746891959462206 = 1*2^60+6*2^56+15*2^52+13*2^48+15*2^44+2*2^40+8*2^36+5*2^32+3*2^28+9*2^24+15*2^20+9*2^16+14*2^12+9*2^8+3*2^4+14*2^0 by norm_num, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_mul', pow_mul', pow_mul', pow_mul', pow_mul', pow_mul', pow_mul', pow_mul', pow_mul', pow_mul', pow_mul', pow_mul', pow_mul', pow_mul', pow_mul', pow_mul', s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0]; decide⟩
