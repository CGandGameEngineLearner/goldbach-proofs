import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.ExplicitRoth.ExplicitBoundsRothTheoremCondition

section

noncomputable section
namespace ExplicitBounds.RothTheorem
open Arithmetic Arithmetic.Roth

private theorem powBoundInProof_626 {n : ℕ} {d κ : ℝ} (hd : 3 ≤ d) (hCardBound_13 : 2 ≤ κ)
    (lamInProof_90 : d * (4 * (κ - 1)) ^ n ≤ κ ^ (2 * n)) : 2 * κ ^ 2 ≤ 3 * n * (κ - 2) ^ 2 := by
  have hValueNonneg_22 : 0 < κ := by linarith
  have hvImpl : 0 < κ ^ 2 := by positivity
  set a : ℝ := (κ - 2) ^ 2 / κ ^ 2 with hAEqAdd_2
  have ha : 1 + -a = 4 * (κ - 1) / κ ^ 2 := by
    rw [hAEqAdd_2]
    field_simp
    ring
  have ha1Impl : a ≤ 1 := by
    rw [hAEqAdd_2, div_le_one hvImpl]
    nlinarith
  have hb := one_add_mul_le_pow (show -2 ≤ -a by linarith) n
  have hpowImpl : (1 + -a) ^ n = (4 * (κ - 1)) ^ n / κ ^ (2 * n) := by
    rw [ha, div_pow, pow_mul]
  have hle : d * (1 + -a) ^ n ≤ 1 := by
    rw [hpowImpl, mul_div_assoc', div_le_one (by positivity)]
    exact lamInProof_90
  have hna : 2 ≤ 3 * (n * a) := by
    by_contra hc
    push_neg at hc
    have h1 : 0 ≤ 1 - n * a := by linarith
    have e1 := mul_le_mul_of_nonneg_left hb (show (0 : ℝ) ≤ d by linarith)
    have e2 := mul_le_mul_of_nonneg_right hd h1
    linarith
  have hAtPrime : n * a * κ ^ 2 = n * (κ - 2) ^ 2 := by
    rw [hAEqAdd_2]
    field_simp
  nlinarith [mul_le_mul_of_nonneg_right hna hvImpl.le]

private theorem powStrictBound_34 {n : ℕ} {d κ e ν η : ℝ} (hn : 1 ≤ n) (hd : 3 ≤ d) (hCardBound_13 : 2 ≤ κ)
    (hDStrictBound : κ < d) (lamInProof_90 : d * (4 * (κ - 1)) ^ n ≤ κ ^ (2 * n)) (he : 0 < e) (hν : 0 ≤ ν)
    (hMulLeSub : κ * ν ≤ (1 - η) * e) (lamInProof_91 : κ * (η * e) = 8 * n * d ^ 2) :
    d * (e + (κ - 2) * ν + 2 * (2 + (κ - 2))) ^ (2 * n) < (1 + (κ - 2)) ^ n * e ^ (2 * n) := by
  have hValueNonneg_22 : 0 < κ := by linarith
  have hn0Impl : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsq := powBoundInProof_626 hd hCardBound_13 lamInProof_90
  set lam : ℝ := κ - 2 with hlam
  have hLamNonneg_2 : 0 ≤ lam := by linarith
  have hLamIdentity_14 : 0 < lam := by
    rcases hLamNonneg_2.lt_or_eq with h | h
    · exact h
    · rw [← h] at hsq
      nlinarith
  have toIntegerInProof : 2 * κ ^ 3 < 8 * n * lam * d ^ 2 := by
    have h1 : 2 * κ ^ 3 ≤ 3 * n * lam ^ 2 * κ := by nlinarith
    have hlk : lam * κ < d ^ 2 := by nlinarith
    have hnl : 0 < (n : ℝ) * lam := by positivity
    nlinarith [mul_lt_mul_of_pos_left hlk hnl]
  have hlinImpl : κ * (e + lam * ν + 2 * (2 + lam)) < 2 * (1 + lam) * e := by
    have h1 : κ * (lam * ν) ≤ lam * ((1 - η) * e) := by
      have := mul_le_mul_of_nonneg_left hMulLeSub hLamNonneg_2
      linarith
    have h2 : κ * (2 * κ ^ 2) < κ * (lam * (η * e)) := by
      have : κ * (lam * (η * e)) = lam * (8 * n * d ^ 2) := by rw [← lamInProof_91]; ring
      rw [this]
      nlinarith
    have h3 : 2 * κ ^ 2 < lam * (η * e) := lt_of_mul_lt_mul_left h2 hValueNonneg_22.le
    have h4 : 2 + lam = κ := by rw [hlam]; ring
    rw [h4]
    nlinarith
  have hA0Impl : 0 ≤ κ * (e + lam * ν + 2 * (2 + lam)) := by positivity
  have hsq2 : (κ * (e + lam * ν + 2 * (2 + lam))) ^ 2 < (2 * (1 + lam) * e) ^ 2 :=
    pow_lt_pow_left₀ hlinImpl hA0Impl two_ne_zero
  have hpowImpl : ((κ * (e + lam * ν + 2 * (2 + lam))) ^ 2) ^ n < ((2 * (1 + lam) * e) ^ 2) ^ n :=
    pow_lt_pow_left₀ hsq2 (by positivity) (by omega)
  have hL : ((κ * (e + lam * ν + 2 * (2 + lam))) ^ 2) ^ n =
      κ ^ (2 * n) * (e + lam * ν + 2 * (2 + lam)) ^ (2 * n) := by
    rw [← pow_mul, mul_pow]
  have hR : ((2 * (1 + lam) * e) ^ 2) ^ n = (4 * (κ - 1)) ^ n * ((1 + lam) ^ n * e ^ (2 * n)) := by
    have : (2 * (1 + lam) * e) ^ 2 = (4 * (κ - 1)) * ((1 + lam) * e ^ 2) := by rw [hlam]; ring
    rw [this, mul_pow, mul_pow (1 + lam), ← pow_mul]
  rw [hL, hR] at hpowImpl
  have hd0Impl : 0 < d := by linarith
  have hPowIdentity_375 : 0 < κ ^ (2 * n) := by positivity
  have hB : 0 ≤ (1 + lam) ^ n * e ^ (2 * n) := by positivity
  have hmainImpl : κ ^ (2 * n) * (d * (e + lam * ν + 2 * (2 + lam)) ^ (2 * n)) <
      κ ^ (2 * n) * ((1 + lam) ^ n * e ^ (2 * n)) := by
    calc κ ^ (2 * n) * (d * (e + lam * ν + 2 * (2 + lam)) ^ (2 * n))
        = d * (κ ^ (2 * n) * (e + lam * ν + 2 * (2 + lam)) ^ (2 * n)) := by ring
      _ < d * ((4 * (κ - 1)) ^ n * ((1 + lam) ^ n * e ^ (2 * n))) := mul_lt_mul_of_pos_left hpowImpl hd0Impl
      _ = (d * (4 * (κ - 1)) ^ n) * ((1 + lam) ^ n * e ^ (2 * n)) := by ring
      _ ≤ κ ^ (2 * n) * ((1 + lam) ^ n * e ^ (2 * n)) := mul_le_mul_of_nonneg_right lamInProof_90 hB
  exact lt_of_mul_lt_mul_left hmainImpl hPowIdentity_375.le

theorem lamCondition_7 : LamCondition_25 := by
  intro n d t hn hd κ hκ hβ
  obtain ⟨hCardBound_13, lamInProof_90⟩ := hκ
  set β : ℝ := 1 / ((t : ℝ) + 1) with hAddIdentity_9
  set e : ℕ := arithmeticRoth_13 n d t with he
  set K : ℕ := arithmeticRoth_12 n d t with hK
  set h : ℕ := arithmeticRoth_53 n d t with hh
  set k : ℕ := arithmeticRoth_30 n d t with hk
  have hEEqPow : e = 32 * n * d ^ 2 * (t + 1) := rfl
  have hKEqAdd : K = (d - 1) * (n + 2) * (e + 1) := rfl
  have hHEqFactorial : h = explicitBoundsRothTheorem (2 * (n - 1)) e + K + 4 * n := rfl
  have hKEqFactorial : k = 6 * h + e + 8 * (d + 2) := rfl
  have hPowEqBy_124 : 64 * d ^ 2 ≤ e := by
    rw [hEEqPow]
    calc 64 * d ^ 2 = 32 * 2 * d ^ 2 * 1 := by ring
      _ ≤ 32 * n * d ^ 2 * (t + 1) := by gcongr <;> omega
  have hPowEqLeTrans_49 : 9 ≤ d ^ 2 := le_trans (by norm_num) (Nat.pow_le_pow_left hd 2)
  have hMulDivAssoc_2 : 4 ≤ e := by omega
  have toIntegerInProof : (2 * d) ^ 3 ≤ K := by
    have hdd : 8 * d ≤ 256 * (d - 1) := by omega
    calc (2 * d) ^ 3 = 8 * d * d ^ 2 := by ring
      _ ≤ 256 * (d - 1) * d ^ 2 := Nat.mul_le_mul_right _ hdd
      _ = (d - 1) * 4 * (64 * d ^ 2) := by ring
      _ ≤ (d - 1) * (n + 2) * (e + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left (d - 1) (by omega)) (Nat.le_succ_of_le hPowEqBy_124)
      _ = K := hKEqAdd.symm
  have hMulEqLeTrans_10 : 6 ≤ n * d := le_trans (by norm_num) (Nat.mul_le_mul hn hd)
  have ht0Impl : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have ht1Impl : (0 : ℝ) < (t : ℝ) + 1 := by linarith
  have filterInProof_54 : 0 < β := by rw [hAddIdentity_9]; positivity
  have hn0Impl : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hd0Impl : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hPowIdentity_253 : (6 : ℝ) ≤ n * d := by exact_mod_cast hMulEqLeTrans_10
  have hValueNonneg_22 : 0 < κ := by linarith
  have hAddIdentity_77 : κ + β ≤ d := by linarith
  have hLogFactorial : κ ≤ d := by linarith
  have hDStrictBound : κ < d := by linarith
  have heR : (e : ℝ) = 32 * n * d ^ 2 * (t + 1) := by rw [hEEqPow]; push_cast; ring
  have hByIdentity_77 : (0 : ℝ) < e := by
    have : (4 : ℝ) ≤ e := by exact_mod_cast hMulDivAssoc_2
    linarith
  have effectiveForm_25 : β * e = 32 * n * d ^ 2 := by
    rw [heR, hAddIdentity_9, div_mul_eq_mul_div, one_mul, mul_div_assoc, div_self ht1Impl.ne', mul_one]
  set η : ℝ := β / (4 * κ) with antidiagonalTupleInProof_5
  have hMulIdentity_89 : 4 * κ * η = β := by
    rw [antidiagonalTupleInProof_5, mul_div_assoc']
    exact mul_div_cancel_left₀ β (mul_pos (by norm_num) hValueNonneg_22).ne'
  have hValueNonneg_21 : 0 < η := div_pos filterInProof_54 (by linarith)
  have hAlgebraMapEqMapPow_2 : 8 * η ≤ 1 := by
    have hAddBound_15 : β ≤ 1 := by
      have := one_div_le_one_div_of_le one_pos (show (1 : ℝ) ≤ t + 1 by linarith)
      rw [div_one] at this
      exact this
    linarith [mul_le_mul_of_nonneg_right hCardBound_13 hValueNonneg_21.le]
  have hq : κ + β / 2 ≤ (κ + β) * (1 - η) := by
    linarith [mul_nonneg filterInProof_54.le (show (0 : ℝ) ≤ 1 / 4 - η by linarith)]
  set x : ℝ := (1 - η) * (e : ℝ) / κ with hxdef
  have hMulEqAdd_3 : κ * x = (1 - η) * (e : ℝ) := by
    rw [hxdef, mul_div_assoc']
    exact mul_div_cancel_left₀ _ hValueNonneg_22.ne'
  have hx0 : 0 ≤ x := div_nonneg (mul_nonneg (by linarith) hByIdentity_77.le) hValueNonneg_22.le
  have hAddEqBy_43 : κ * ((e : ℝ) + 16 * n * d) ≤ κ * ((κ + β) * x) := by
    calc κ * ((e : ℝ) + 16 * n * d) ≤ κ * (e : ℝ) + 16 * n * d ^ 2 := by
          have : κ * (16 * n * d) ≤ d * (16 * n * d) :=
            mul_le_mul_of_nonneg_right hLogFactorial (by positivity)
          nlinarith
      _ = κ * (e : ℝ) + β * e / 2 := by rw [effectiveForm_25]; ring
      _ = (κ + β / 2) * (e : ℝ) := by ring
      _ ≤ ((κ + β) * (1 - η)) * (e : ℝ) := mul_le_mul_of_nonneg_right hq hByIdentity_77.le
      _ = κ * ((κ + β) * x) := by linear_combination (-(κ + β)) * hMulEqAdd_3
  have hF1Impl : (e : ℝ) + 16 * n * d ≤ (κ + β) * x := le_of_mul_le_mul_left hAddEqBy_43 hValueNonneg_22
  have hdx : (e : ℝ) + 16 * n * d ≤ d * x :=
    le_trans hF1Impl (mul_le_mul_of_nonneg_right hAddIdentity_77 hx0)
  have hSubalgebraEqLeTrans_3 : 16 * (n : ℝ) ≤ x := by
    have : (d : ℝ) * (16 * n) ≤ d * x := by linarith
    exact le_of_mul_le_mul_left this (by linarith)
  set ν : ℕ := ⌊x⌋₊ with hMaxSqrtIdentity
  have hMulEqCastLe : (ν : ℝ) ≤ x := Nat.floor_le hx0
  have hAddEqLtFloorAddOne_2 : x < (ν : ℝ) + 1 := Nat.lt_floor_add_one x
  have hPowIdentity_187 : 4 * n + 2 ≤ ν := by
    have : ((4 * n + 1 : ℕ) : ℝ) < ν := by push_cast; linarith
    have : 4 * n + 1 < ν := by exact_mod_cast this
    omega
  set t₀ : ℕ := ν + 1 - 4 * n with mulDivAssoc
  have hAddIdentity_65 : t₀ + 4 * n = ν + 1 := by omega
  have hAdjoinEqBy_3 : (t₀ : ℝ) + 4 * n = ν + 1 := by exact_mod_cast hAddIdentity_65
  have hκν : κ * ν ≤ κ * x := mul_le_mul_of_nonneg_left hMulEqCastLe hValueNonneg_22.le
  have hMulEqBy_91 : (2 : ℝ) * ν ≤ e := by
    linarith [mul_le_mul_of_nonneg_right hCardBound_13 (Nat.cast_nonneg ν : (0 : ℝ) ≤ ν),
        mul_nonneg hValueNonneg_21.le hByIdentity_77.le]
  have hMulIdentity_209 : 2 * ν ≤ e := by exact_mod_cast hMulEqBy_91
  have hMulEqAdd_6 : t₀ ≤ e := by omega
  have hdt : d * t₀ ≤ K := by
    calc d * t₀ ≤ d * e := Nat.mul_le_mul_left d hMulEqAdd_6
      _ ≤ ((d - 1) * 4) * e := Nat.mul_le_mul_right e (by omega)
      _ ≤ ((d - 1) * (n + 2)) * (e + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left (d - 1) (by omega)) (Nat.le_succ e)
      _ = K := hKEqAdd.symm
  have hMulIdentity_234 : (d : ℝ) * t₀ ≤ K := by exact_mod_cast hdt
  have hCastNonnegIdentity_2 : (0 : ℝ) ≤ t₀ := Nat.cast_nonneg t₀
  have hKBound_2 : 8 * ((d : ℝ) + 2) ≤ k := by
    have : 8 * (d + 2) ≤ k := by omega
    exact_mod_cast this
  have hkInProof : (0 : ℝ) < k := by linarith
  have hValuationIdentity : 4 * ((d : ℝ) + 2) / k ≤ 1 := by
    rw [div_le_iff₀ hkInProof]
    linarith
  have lamInProof_91 : κ * (η * e) = 8 * n * d ^ 2 := by
    linear_combination ((e : ℝ) / 4) * hMulIdentity_89 + (1 / 4 : ℝ) * effectiveForm_25
  have hcountImpl := powStrictBound_34 (n := n) (d := (d : ℝ)) (by omega) hd0Impl hCardBound_13 hDStrictBound lamInProof_90 hByIdentity_77
    (Nat.cast_nonneg ν) (by linarith) lamInProof_91
  refine ⟨K, h, e, t₀, ν, κ - 2, ?_, ?_, by omega, by linarith, hcountImpl⟩
  · unfold ArithmeticRothCondition_8
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by linarith, ?_, ?_⟩
    · linarith [mul_le_mul_of_nonneg_right hAddIdentity_77 hCastNonnegIdentity_2]
    · have hMatrixBound : (κ + β) * (x - 5 * n) ≤ (κ + β) * ((t₀ : ℝ) - 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith [mul_le_mul_of_nonneg_left hAddIdentity_77 (by positivity : (0 : ℝ) ≤ 5 * n)]
  · unfold ExplicitBoundsRothTheoremCondition
    exact ⟨by omega, by omega, Nat.mul_le_mul_left _ (by omega), by omega, by omega, by omega⟩

end ExplicitBounds.RothTheorem
