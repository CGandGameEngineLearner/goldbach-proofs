import Mathlib

theorem Conjectures.PrimeCertificates.Discretelog1206813529000558432 : ∃ x : ℕ, x < 6347560051217542259 ∧ (2 : ZMod 6347560051217542259) ^ x = (1206813529000558432 : ZMod 6347560051217542259) :=
  ⟨2903216580534261242, by norm_num, by
    have s0 : (2 : ZMod 6347560051217542259) ^ (2 ^ 0) = 2 := by norm_num
    have s1 : (2 : ZMod 6347560051217542259) ^ (2 ^ 4) = 65536 := by rw [show (2 : ℕ) ^ 4 = 2 ^ 0 * 16 by norm_num, pow_mul, s0]; decide
    have s2 : (2 : ZMod 6347560051217542259) ^ (2 ^ 8) = 2653347139111259728 := by rw [show (2 : ℕ) ^ 8 = 2 ^ 4 * 16 by norm_num, pow_mul, s1]; decide
    have s3 : (2 : ZMod 6347560051217542259) ^ (2 ^ 12) = 1714908179415293402 := by rw [show (2 : ℕ) ^ 12 = 2 ^ 8 * 16 by norm_num, pow_mul, s2]; decide
    have s4 : (2 : ZMod 6347560051217542259) ^ (2 ^ 16) = 6171296560048008881 := by rw [show (2 : ℕ) ^ 16 = 2 ^ 12 * 16 by norm_num, pow_mul, s3]; decide
    have s5 : (2 : ZMod 6347560051217542259) ^ (2 ^ 20) = 3113947242852042599 := by rw [show (2 : ℕ) ^ 20 = 2 ^ 16 * 16 by norm_num, pow_mul, s4]; decide
    have s6 : (2 : ZMod 6347560051217542259) ^ (2 ^ 24) = 2410316200277227139 := by rw [show (2 : ℕ) ^ 24 = 2 ^ 20 * 16 by norm_num, pow_mul, s5]; decide
    have s7 : (2 : ZMod 6347560051217542259) ^ (2 ^ 28) = 5654412880446704599 := by rw [show (2 : ℕ) ^ 28 = 2 ^ 24 * 16 by norm_num, pow_mul, s6]; decide
    have s8 : (2 : ZMod 6347560051217542259) ^ (2 ^ 32) = 1245912300781888841 := by rw [show (2 : ℕ) ^ 32 = 2 ^ 28 * 16 by norm_num, pow_mul, s7]; decide
    have s9 : (2 : ZMod 6347560051217542259) ^ (2 ^ 36) = 3923387639661586077 := by rw [show (2 : ℕ) ^ 36 = 2 ^ 32 * 16 by norm_num, pow_mul, s8]; decide
    have s10 : (2 : ZMod 6347560051217542259) ^ (2 ^ 40) = 3146320650573550204 := by rw [show (2 : ℕ) ^ 40 = 2 ^ 36 * 16 by norm_num, pow_mul, s9]; decide
    have s11 : (2 : ZMod 6347560051217542259) ^ (2 ^ 44) = 4058948560026788609 := by rw [show (2 : ℕ) ^ 44 = 2 ^ 40 * 16 by norm_num, pow_mul, s10]; decide
    have s12 : (2 : ZMod 6347560051217542259) ^ (2 ^ 48) = 3829739962769221047 := by rw [show (2 : ℕ) ^ 48 = 2 ^ 44 * 16 by norm_num, pow_mul, s11]; decide
    have s13 : (2 : ZMod 6347560051217542259) ^ (2 ^ 52) = 1174010909522258108 := by rw [show (2 : ℕ) ^ 52 = 2 ^ 48 * 16 by norm_num, pow_mul, s12]; decide
    have s14 : (2 : ZMod 6347560051217542259) ^ (2 ^ 56) = 1625959056655851917 := by rw [show (2 : ℕ) ^ 56 = 2 ^ 52 * 16 by norm_num, pow_mul, s13]; decide
    have s15 : (2 : ZMod 6347560051217542259) ^ (2 ^ 60) = 104472812395574994 := by rw [show (2 : ℕ) ^ 60 = 2 ^ 56 * 16 by norm_num, pow_mul, s14]; decide
    rw [show 2903216580534261242 = 2*2^60+8*2^56+4*2^52+10*2^48+4*2^44+12*2^40+1*2^36+9*2^32+1*2^28+12*2^24+12*2^20+4*2^16+13*2^12+5*2^8+15*2^4+10*2^0 by norm_num, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_mul', pow_mul', pow_mul', pow_mul', pow_mul', pow_mul', pow_mul', pow_mul', pow_mul', pow_mul', pow_mul', pow_mul', pow_mul', pow_mul', pow_mul', pow_mul', s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0]; decide⟩
