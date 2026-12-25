import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.MultiPrimeLifting.SubringMembershipScale
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.MultiPrimeLifting.LogBound

namespace ExplicitBounds

def maxInProof_18 (M n : ℕ) : ℕ := max (max n 10) M

def maxInProof_78 (M n : ℕ) : ℕ := 17 * 1755 ^ n + maxInProof_18 M n + 5

def explicitBounds_113 (n : ℕ) : ℕ := 1729 * 2 ^ n

def maxInProof_86 (M n : ℕ) : ℕ :=
  max (maxInProof_78 M n * explicitBounds_113 n) (10 * ((n + 4) * 10 + 21))

def maxInProof_107 (M n : ℕ) : ℕ :=
  maxInProof_86 M n + 10 * (maxInProof_78 M n + 30) +
    maxInProof_78 M n * explicitBounds_113 n

def maxInProof_82 (M n : ℕ) : ℕ :=
  maxInProof_107 M n ^ 2 + 10 ^ 6 * (maxInProof_18 M n + 1) ^ 3 + maxInProof_86 M n +
    11 * n + 20 + 10 ^ 30

def maxInProof_106 (M n : ℕ) : ℕ := 3 ^ maxInProof_82 M n

theorem logBound_648 (M n : ℕ) (J : ℝ) (hJImpl : (maxInProof_106 M n : ℝ) ≤ J) :
    scaleInProof_3 ≤ Real.log J ∧ 10 ^ 6 * ((maxInProof_18 M n : ℝ) + 1) ^ 3 ≤ Real.log J ∧
    Real.log J ^ (maxInProof_78 M n * explicitBounds_113 n) ≤ J ∧
    ∀ c₀ : ℝ, c₀ ≤ M →
      LogBoundLogScaleData n (maxInProof_78 M n) (maxInProof_86 M n) c₀ J (Real.log J) := by
  set t := Real.log J
  have hPowEqHalfLeSelf : (3 : ℝ) ^ maxInProof_82 M n ≤ J := by
    rw [maxInProof_106, Nat.cast_pow, Nat.cast_ofNat] at hJImpl
    exact hJImpl
  have hJ₀ : 0 < J := lt_of_lt_of_le (by positivity) hPowEqHalfLeSelf
  have hR : (maxInProof_82 M n : ℝ) ≤ t := by
    have h := Real.log_le_log (by positivity) hPowEqHalfLeSelf
    rw [Real.log_pow] at h
    nlinarith [logBound_176, (maxInProof_82 M n).cast_nonneg (α := ℝ)]
  simp only [maxInProof_82, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    Nat.cast_one] at hR
  have hn := n.cast_nonneg (α := ℝ)
  have hC := (maxInProof_86 M n).cast_nonneg (α := ℝ)
  have hK : (0 : ℝ) ≤ (maxInProof_107 M n : ℝ) ^ 2 := by positivity
  have hm : (maxInProof_18 M n : ℝ) + 1 ≤ (maxInProof_18 M n + 1) ^ 3 :=
    le_self_pow₀ (by linarith [(maxInProof_18 M n).cast_nonneg (α := ℝ)]) (by norm_num)
  have ht : (10 : ℝ) ^ 30 ≤ t := by linarith
  have hpowImpl : ∀ a ≤ maxInProof_107 M n, t ^ a ≤ J := fun a ha =>
    (pow_le_pow_right₀ (by linarith) ha).trans <|
      (powLeExp_13 t _ (by linarith)).trans_eq (Real.exp_log hJ₀)
  have hsum : maxInProof_107 M n = maxInProof_86 M n +
      10 * (maxInProof_78 M n + 30) + maxInProof_78 M n * explicitBounds_113 n := rfl
  refine ⟨ht, by linarith, hpowImpl _ (by omega), fun c₀ hc₀ => ?_⟩
  have hByIdentity_594 : (20 : ℝ) ≤ J := by
    have h := Real.add_one_le_exp t
    rw [Real.exp_log hJ₀] at h
    linarith
  have hb : 20 ≤ maxInProof_78 M n := by
    have : 10 ≤ maxInProof_18 M n := le_trans (le_max_right n 10) (le_max_left _ _)
    have : 1 ≤ 1755 ^ n := Nat.one_le_pow _ _ (by norm_num)
    unfold maxInProof_78
    omega
  have hM : (M : ℝ) ≤ maxInProof_18 M n := by exact_mod_cast le_max_right _ _
  have ht₂ : t ≤ t ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
  exact ⟨le_rfl, hByIdentity_594, hb, ⟨by linarith, by linarith, by linarith⟩, hpowImpl _ (by omega),
    hpowImpl _ (by omega)⟩

end ExplicitBounds
