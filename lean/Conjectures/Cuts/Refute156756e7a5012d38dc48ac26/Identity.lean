import Conjectures.Cuts.Refute156756e7a5012d38dc48ac26.OneScalar

/-
Adapted from Cameron-Lyons, Left to Solve, proofs/oeis-a234475.lean.
https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a234475.lean
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Apache License 2.0, see LICENSE. Adapted to the Goldbach Proofs statement
and split into modules with separate numerical checks.
-/

namespace SunCheck
set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
def nEP1 : ℤ := by
  have h := Eq.refl (top 64 false 2252 : ℤ)
  conv at h => lhs; whnf; arg 1; whnf
  exact SunCheck.leftValue h
set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
def cEP1 : PLift (top 64 false 2252 = nEP1) := ⟨by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
def nEM0 : ℤ := by
  have h := Eq.refl (bot 64 true 2252 : ℤ)
  conv at h => lhs; whnf; arg 1; whnf
  exact SunCheck.leftValue h
set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
def cEM0 : PLift (bot 64 true 2252 = nEM0) := ⟨by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
def nEM1 : ℤ := by
  have h := Eq.refl (top 64 true 2252 : ℤ)
  conv at h => lhs; whnf; arg 1; whnf
  exact SunCheck.leftValue h
set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
def cEM1 : PLift (top 64 true 2252 = nEM1) := ⟨by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
def nES0 : ℤ := by
  have h := Eq.refl (bot 128 false 1592 : ℤ)
  conv at h => lhs; whnf; arg 1; whnf
  exact SunCheck.leftValue h
set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
def cES0 : PLift (bot 128 false 1592 = nES0) := ⟨by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
def nES1 : ℤ := by
  have h := Eq.refl (top 128 false 1592 : ℤ)
  conv at h => lhs; whnf; arg 1; whnf
  exact SunCheck.leftValue h
set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
def cES1 : PLift (top 128 false 1592 = nES1) := ⟨by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
def nTP : ℤ := by
  have h := Eq.refl (plusSq 128 : ℤ)
  conv at h => lhs; whnf; arg 1; whnf
  exact SunCheck.leftValue h
set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
def cTP : PLift (plusSq 128 = nTP) := ⟨by decide +kernel⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
def nTM : ℤ := by
  have h := Eq.refl (minusSq 128 : ℤ)
  conv at h => lhs; whnf; arg 1; whnf
  exact SunCheck.leftValue h
set_option maxRecDepth 48000 in
set_option maxHeartbeats 40000000 in
def cTM : PLift (minusSq 128 = nTM) := ⟨by decide +kernel⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 80000000 in
def numcheck : PLift (
    (nEP0+nEP1)*(nEM0+nEM1) ≡
    (nES0+nES1)*(1+(nTP+nTP)-(nTM+nTM))
      [ZMOD (↑((1:ℕ) <<< (64*(2*(3798720)))):ℤ)]) := ⟨by decide +kernel⟩

theorem small_power (w n : ℕ) :
    ((↑((1:ℕ) <<< (w*n))) : ℤ) = ((2:ℤ)^w)^n := by
  rw [Nat.shiftLeft_eq,one_mul,Nat.cast_pow,Nat.cast_ofNat,pow_mul]

theorem finite_identity :
    (bot 64 false 2252 + top 64 false 2252)*(bot 64 true 2252 + top 64 true 2252) ≡
    (bot 128 false 1592 + top 128 false 1592)*
      (1+(plusSq 128+plusSq 128)-(minusSq 128+minusSq 128))
      [ZMOD ((2:ℤ)^64)^(2*(3798720))] := by
  rw [cEP0.down,cEP1.down,cEM0.down,cEM1.down,cES0.down,cES1.down,cTP.down,cTM.down]
  rw [← small_power]
  exact numcheck.down
end SunCheck

-- The square series identity up to the required degree.
namespace SunCheck
open PowerSeries Sun15595

def m : ℕ := 3798720
def z : ℤ := 2^64

theorem length_large (k : ℤ) (hk : pentagonal k < 2*m) : k.natAbs < 2252 := by
  have h := (bracket k).1
  change pentagonal k < 7597440 at hk
  by_contra! hn
  have h0 : 2252 ≤ k.natAbs := hn
  nlinarith [Nat.mul_le_mul h0 (le_refl k.natAbs)]

theorem length_half (k : ℤ) (hk : pentagonal k < m) : k.natAbs < 1592 := by
  have h := (bracket k).1
  change pentagonal k < 3798720 at hk
  by_contra! hn
  have h0 : 1592 ≤ k.natAbs := hn
  nlinarith [Nat.mul_le_mul h0 (le_refl k.natAbs)]

theorem checked_theta :
    enc z (2*m) (E*Em) ≡ enc z (2*m) (lift2 (E*T)) [ZMOD z^(2*m)] := by
  have hp : enc z (2*m) E ≡ bot 64 false 2252 + top 64 false 2252 [ZMOD z^(2*m)] :=
    encode_e 64 false (2*m) 2252 (by decide) (by decide) length_large
  have hn : enc (-z) (2*m) E ≡ bot 64 true 2252 + top 64 true 2252 [ZMOD (-z)^(2*m)] :=
    encode_e 64 true (2*m) 2252 (by decide) (by decide) length_large
  rw [pow_mul (-z), neg_sq, ← pow_mul z, ← rescale_enc] at hn
  have hz : z ^ 2 = 2 ^ 128 := by rw [z,← pow_mul]
  have hs : enc (2^128) m E ≡ bot 128 false 1592 + top 128 false 1592 [ZMOD ((2:ℤ)^128)^m] :=
    encode_e 128 false m 1592 (by decide) (by decide) length_half
  have ht := enc_t 128 m
  rw [lift_enc,hz]
  apply (enc_mul z _ E Em).trans
  apply (hp.mul hn).trans
  apply finite_identity.trans
  have hr := (enc_mul (2^128) m E T).trans (hs.mul ht)
  rw [show ((2:ℤ)^64)^(2*(3798720)) = ((2:ℤ)^128)^m by
    change z^(2*m) = _
    rw [pow_mul z,hz]]
  exact hr.symm

theorem theta_identity :
    agree (2*(3798720)) (E*Em) (lift2 (E*T)) := by
  apply decode (by decide : 0 < z) checked_theta
  intro i hi
  have hE (j : ℕ) (_ : j < 2*m) : |coeff j E| ≤ 1 := e_le _
  have hEm (j : ℕ) (_ : j < 2*m) : |coeff j Em| ≤ 1 := by
    rw [Em,coeff_rescale,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    exact e_le _
  have hET : |coeff i (lift2 (E*T))| ≤ (↑(2*m) : ℤ)*(1*3899) := by
    rw [lift2,coeff_expand]
    split
    · exact coeff_prod_bound hE (fun k _ => T_bound k) (by omega)
    · rw [abs_zero]
      positivity
  have h1 := (abs_sub _ _).trans
    (add_le_add hET (coeff_prod_bound hE hEm hi))
  exact h1.trans_lt (by decide +kernel)


theorem length_extra (k : ℤ) (hk : pentagonal k < 2*(m+1)) : k.natAbs < 2252 := by
  have h := (bracket k).1
  change pentagonal k < 7597442 at hk
  by_contra! hn
  have h0 : 2252 ≤ k.natAbs := hn
  nlinarith [Nat.mul_le_mul h0 (le_refl k.natAbs)]

theorem half_series (y : ℤ)
    (h : nEP0+nEP1+(nEM0+nEM1) ≡ 2*y [ZMOD 2*((2:ℤ)^128)^m]) :
    enc (2^128) m (evenPart E) ≡ y [ZMOD ((2:ℤ)^128)^m] := by
  have hp : enc z (2*(m+1)) E ≡ bot 64 false 2252 + top 64 false 2252 [ZMOD z^(2*(m+1))] :=
    encode_e 64 false (2*(m+1)) 2252 (by decide) (by decide) length_extra
  have hn : enc (-z) (2*(m+1)) E ≡ bot 64 true 2252 + top 64 true 2252 [ZMOD (-z)^(2*(m+1))] :=
    encode_e 64 true (2*(m+1)) 2252 (by decide) (by decide) length_extra
  rw [pow_mul (-z),neg_sq,← pow_mul z] at hn
  have hz : z^2 = 2^128 := by rw [z,← pow_mul]
  rw [cEP0.down,cEP1.down] at hp
  rw [cEM0.down,cEM1.down] at hn
  rw [← hz] at h ⊢
  apply pair_congr z
  refine (Int.ModEq.of_dvd ?_ (hp.add hn)).trans h
  rw [pow_mul,pow_succ' (z^2) m,hz]
  exact mul_dvd_mul (by decide : (2:ℤ) ∣ 2^128) (dvd_refl _)

end SunCheck
