import Mathlib

theorem Conjectures.PrimeCertificates.Discretelog3954547412691983180 : ∃ x : ℕ, x < 6265853939395504799 ∧ (2 : ZMod 6265853939395504799) ^ x = (3954547412691983180 : ZMod 6265853939395504799) :=
  ⟨436080015226539223, by norm_num, by
    have s0 : (2 : ZMod 6265853939395504799) ^ (2 ^ 0) = 2 := by norm_num
    have s1 : (2 : ZMod 6265853939395504799) ^ (2 ^ 4) = 65536 := by rw [show (2 : ℕ) ^ 4 = 2 ^ 0 * 16 by norm_num, pow_mul, s0]; decide
    have s2 : (2 : ZMod 6265853939395504799) ^ (2 ^ 8) = 1438593472761605176 := by rw [show (2 : ℕ) ^ 8 = 2 ^ 4 * 16 by norm_num, pow_mul, s1]; decide
    have s3 : (2 : ZMod 6265853939395504799) ^ (2 ^ 12) = 2030235039304220234 := by rw [show (2 : ℕ) ^ 12 = 2 ^ 8 * 16 by norm_num, pow_mul, s2]; decide
    have s4 : (2 : ZMod 6265853939395504799) ^ (2 ^ 16) = 4993147501939942319 := by rw [show (2 : ℕ) ^ 16 = 2 ^ 12 * 16 by norm_num, pow_mul, s3]; decide
    have s5 : (2 : ZMod 6265853939395504799) ^ (2 ^ 20) = 6161926564989361314 := by rw [show (2 : ℕ) ^ 20 = 2 ^ 16 * 16 by norm_num, pow_mul, s4]; decide
    have s6 : (2 : ZMod 6265853939395504799) ^ (2 ^ 24) = 4810322181858427425 := by rw [show (2 : ℕ) ^ 24 = 2 ^ 20 * 16 by norm_num, pow_mul, s5]; decide
    have s7 : (2 : ZMod 6265853939395504799) ^ (2 ^ 28) = 5009405481671598870 := by rw [show (2 : ℕ) ^ 28 = 2 ^ 24 * 16 by norm_num, pow_mul, s6]; decide
    have s8 : (2 : ZMod 6265853939395504799) ^ (2 ^ 32) = 1211225164898776858 := by rw [show (2 : ℕ) ^ 32 = 2 ^ 28 * 16 by norm_num, pow_mul, s7]; decide
    have s9 : (2 : ZMod 6265853939395504799) ^ (2 ^ 36) = 3913122889662089224 := by rw [show (2 : ℕ) ^ 36 = 2 ^ 32 * 16 by norm_num, pow_mul, s8]; decide
    have s10 : (2 : ZMod 6265853939395504799) ^ (2 ^ 40) = 5113534341378530311 := by rw [show (2 : ℕ) ^ 40 = 2 ^ 36 * 16 by norm_num, pow_mul, s9]; decide
    have s11 : (2 : ZMod 6265853939395504799) ^ (2 ^ 44) = 4717295284470963449 := by rw [show (2 : ℕ) ^ 44 = 2 ^ 40 * 16 by norm_num, pow_mul, s10]; decide
    have s12 : (2 : ZMod 6265853939395504799) ^ (2 ^ 48) = 5513222585510474849 := by rw [show (2 : ℕ) ^ 48 = 2 ^ 44 * 16 by norm_num, pow_mul, s11]; decide
    have s13 : (2 : ZMod 6265853939395504799) ^ (2 ^ 52) = 2885565559263652253 := by rw [show (2 : ℕ) ^ 52 = 2 ^ 48 * 16 by norm_num, pow_mul, s12]; decide
    have s14 : (2 : ZMod 6265853939395504799) ^ (2 ^ 56) = 2482441504416985449 := by rw [show (2 : ℕ) ^ 56 = 2 ^ 52 * 16 by norm_num, pow_mul, s13]; decide
    rw [show 436080015226539223 = 6*2^56+13*2^48+4*2^44+4*2^40+7*2^36+6*2^32+10*2^28+1*2^24+3*2^20+9*2^16+8*2^12+12*2^8+13*2^4+7*2^0 by norm_num, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_mul', pow_mul', pow_mul', pow_mul', pow_mul', pow_mul', pow_mul', pow_mul', pow_mul', pow_mul', pow_mul', pow_mul', pow_mul', pow_mul', s14, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0]; decide⟩
