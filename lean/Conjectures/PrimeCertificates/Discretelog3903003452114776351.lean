import Mathlib

theorem Conjectures.PrimeCertificates.Discretelog3903003452114776351 : ∃ x : ℕ, x < 5640704724532262843 ∧ (2 : ZMod 5640704724532262843) ^ x = (3903003452114776351 : ZMod 5640704724532262843) :=
  ⟨125197888052358345, by norm_num, by
    have s0 : (2 : ZMod 5640704724532262843) ^ (2 ^ 0) = 2 := by norm_num
    have s1 : (2 : ZMod 5640704724532262843) ^ (2 ^ 4) = 65536 := by rw [show (2 : ℕ) ^ 4 = 2 ^ 0 * 16 by norm_num, pow_mul, s0]; decide
    have s2 : (2 : ZMod 5640704724532262843) ^ (2 ^ 8) = 3558070663101458788 := by rw [show (2 : ℕ) ^ 8 = 2 ^ 4 * 16 by norm_num, pow_mul, s1]; decide
    have s3 : (2 : ZMod 5640704724532262843) ^ (2 ^ 12) = 720416570954120922 := by rw [show (2 : ℕ) ^ 12 = 2 ^ 8 * 16 by norm_num, pow_mul, s2]; decide
    have s4 : (2 : ZMod 5640704724532262843) ^ (2 ^ 16) = 5328379166889101857 := by rw [show (2 : ℕ) ^ 16 = 2 ^ 12 * 16 by norm_num, pow_mul, s3]; decide
    have s5 : (2 : ZMod 5640704724532262843) ^ (2 ^ 20) = 4393314449398185081 := by rw [show (2 : ℕ) ^ 20 = 2 ^ 16 * 16 by norm_num, pow_mul, s4]; decide
    have s6 : (2 : ZMod 5640704724532262843) ^ (2 ^ 24) = 3204176115319364292 := by rw [show (2 : ℕ) ^ 24 = 2 ^ 20 * 16 by norm_num, pow_mul, s5]; decide
    have s7 : (2 : ZMod 5640704724532262843) ^ (2 ^ 28) = 2347960249901132559 := by rw [show (2 : ℕ) ^ 28 = 2 ^ 24 * 16 by norm_num, pow_mul, s6]; decide
    have s8 : (2 : ZMod 5640704724532262843) ^ (2 ^ 32) = 3095113566214375374 := by rw [show (2 : ℕ) ^ 32 = 2 ^ 28 * 16 by norm_num, pow_mul, s7]; decide
    have s9 : (2 : ZMod 5640704724532262843) ^ (2 ^ 36) = 2015996820184638874 := by rw [show (2 : ℕ) ^ 36 = 2 ^ 32 * 16 by norm_num, pow_mul, s8]; decide
    have s10 : (2 : ZMod 5640704724532262843) ^ (2 ^ 40) = 2999113676963360746 := by rw [show (2 : ℕ) ^ 40 = 2 ^ 36 * 16 by norm_num, pow_mul, s9]; decide
    have s11 : (2 : ZMod 5640704724532262843) ^ (2 ^ 44) = 1736467614975247771 := by rw [show (2 : ℕ) ^ 44 = 2 ^ 40 * 16 by norm_num, pow_mul, s10]; decide
    have s12 : (2 : ZMod 5640704724532262843) ^ (2 ^ 48) = 4337824337874418371 := by rw [show (2 : ℕ) ^ 48 = 2 ^ 44 * 16 by norm_num, pow_mul, s11]; decide
    have s13 : (2 : ZMod 5640704724532262843) ^ (2 ^ 52) = 3674362589608424807 := by rw [show (2 : ℕ) ^ 52 = 2 ^ 48 * 16 by norm_num, pow_mul, s12]; decide
    have s14 : (2 : ZMod 5640704724532262843) ^ (2 ^ 56) = 5487547130553938648 := by rw [show (2 : ℕ) ^ 56 = 2 ^ 52 * 16 by norm_num, pow_mul, s13]; decide
    rw [show 125197888052358345 = 1*2^56+11*2^52+12*2^48+12*2^44+10*2^40+13*2^36+13*2^28+11*2^24+15*2^20+13*2^16+6*2^12+12*2^8+12*2^4+9*2^0 by norm_num, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_mul', pow_mul', pow_mul', pow_mul', pow_mul', pow_mul', pow_mul', pow_mul', pow_mul', pow_mul', pow_mul', pow_mul', pow_mul', pow_mul', s14, s13, s12, s11, s10, s9, s7, s6, s5, s4, s3, s2, s1, s0]; decide⟩
