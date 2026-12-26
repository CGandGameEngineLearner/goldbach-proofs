import Mathlib

theorem Conjectures.PrimeCertificates.Discretelog5762659348171413108 : ∃ x : ℕ, x < 6585423591996217547 ∧ (2 : ZMod 6585423591996217547) ^ x = (5762659348171413108 : ZMod 6585423591996217547) :=
  ⟨545220125414646453, by norm_num, by
    have s0 : (2 : ZMod 6585423591996217547) ^ (2 ^ 0) = 2 := by norm_num
    have s1 : (2 : ZMod 6585423591996217547) ^ (2 ^ 4) = 65536 := by rw [show (2 : ℕ) ^ 4 = 2 ^ 0 * 16 by norm_num, pow_mul, s0]; decide
    have s2 : (2 : ZMod 6585423591996217547) ^ (2 ^ 8) = 2891455086017947365 := by rw [show (2 : ℕ) ^ 8 = 2 ^ 4 * 16 by norm_num, pow_mul, s1]; decide
    have s3 : (2 : ZMod 6585423591996217547) ^ (2 ^ 12) = 4983336564301268954 := by rw [show (2 : ℕ) ^ 12 = 2 ^ 8 * 16 by norm_num, pow_mul, s2]; decide
    have s4 : (2 : ZMod 6585423591996217547) ^ (2 ^ 16) = 3667744590054944921 := by rw [show (2 : ℕ) ^ 16 = 2 ^ 12 * 16 by norm_num, pow_mul, s3]; decide
    have s5 : (2 : ZMod 6585423591996217547) ^ (2 ^ 20) = 6209845520991195122 := by rw [show (2 : ℕ) ^ 20 = 2 ^ 16 * 16 by norm_num, pow_mul, s4]; decide
    have s6 : (2 : ZMod 6585423591996217547) ^ (2 ^ 24) = 3666979626638431702 := by rw [show (2 : ℕ) ^ 24 = 2 ^ 20 * 16 by norm_num, pow_mul, s5]; decide
    have s7 : (2 : ZMod 6585423591996217547) ^ (2 ^ 28) = 4624713331036685228 := by rw [show (2 : ℕ) ^ 28 = 2 ^ 24 * 16 by norm_num, pow_mul, s6]; decide
    have s8 : (2 : ZMod 6585423591996217547) ^ (2 ^ 32) = 1782747678713720842 := by rw [show (2 : ℕ) ^ 32 = 2 ^ 28 * 16 by norm_num, pow_mul, s7]; decide
    have s9 : (2 : ZMod 6585423591996217547) ^ (2 ^ 36) = 3186291150218946362 := by rw [show (2 : ℕ) ^ 36 = 2 ^ 32 * 16 by norm_num, pow_mul, s8]; decide
    have s10 : (2 : ZMod 6585423591996217547) ^ (2 ^ 40) = 2557358751000251789 := by rw [show (2 : ℕ) ^ 40 = 2 ^ 36 * 16 by norm_num, pow_mul, s9]; decide
    have s11 : (2 : ZMod 6585423591996217547) ^ (2 ^ 44) = 2518840011729904672 := by rw [show (2 : ℕ) ^ 44 = 2 ^ 40 * 16 by norm_num, pow_mul, s10]; decide
    have s12 : (2 : ZMod 6585423591996217547) ^ (2 ^ 48) = 5977836792488267981 := by rw [show (2 : ℕ) ^ 48 = 2 ^ 44 * 16 by norm_num, pow_mul, s11]; decide
    have s13 : (2 : ZMod 6585423591996217547) ^ (2 ^ 52) = 1757807682752022978 := by rw [show (2 : ℕ) ^ 52 = 2 ^ 48 * 16 by norm_num, pow_mul, s12]; decide
    have s14 : (2 : ZMod 6585423591996217547) ^ (2 ^ 56) = 2406306573744889496 := by rw [show (2 : ℕ) ^ 56 = 2 ^ 52 * 16 by norm_num, pow_mul, s13]; decide
    rw [show 545220125414646453 = 7*2^56+9*2^52+1*2^48+2*2^40+13*2^36+11*2^28+11*2^24+11*2^20+11*2^16+14*2^12+2*2^8+11*2^4+5*2^0 by norm_num, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_mul', pow_mul', pow_mul', pow_mul', pow_mul', pow_mul', pow_mul', pow_mul', pow_mul', pow_mul', pow_mul', pow_mul', pow_mul', s14, s13, s12, s10, s9, s7, s6, s5, s4, s3, s2, s1, s0]; decide⟩
