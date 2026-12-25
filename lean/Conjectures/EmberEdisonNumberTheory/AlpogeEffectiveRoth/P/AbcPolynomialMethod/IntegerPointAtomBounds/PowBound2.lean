import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.IntegerPointAtomBounds.ExplicitBounds2

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds.IntegerPointReduction
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

variable {ι κ φ : Type} [Fintype φ] {n s k : ℕ}

private theorem mulLePow_132 {x : ℝ} (hx : x ≤ (k : ℝ) ^ 2 / 4) :
    ⌈(explicitBounds_26 n k : ℝ) * x⌉₊ ≤ (n + 1) * k ^ 4 := by
  refine Nat.ceil_le.2 ?_
  calc (explicitBounds_26 n k : ℝ) * x ≤ 4 * ((n : ℝ) + 1) * k ^ 2 * ((k : ℝ) ^ 2 / 4) := by
        unfold explicitBounds_26; push_cast; gcongr
    _ = ((n + 1) * k ^ 4 : ℕ) := by push_cast; ring

private theorem powBoundInProof_995 (hk : 1 ≤ k) (hnk : n ≤ k) {γ : ℕ → ℝ} {i : ℕ} (hValueNonneg_24 : 0 ≤ γ i)
    (hγ : γ i ≤ (k : ℝ) ^ 2 / 4) :
    (explicitBounds_61 n k γ i : ℝ) ≤ explicitBounds_26 n k * γ i + (n + 1) * k ∧
      explicitBounds_61 n k γ i ≤ 3 * k ^ 5 := by
  have hc := mulLePow_132 (n := n) hγ
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  constructor
  · unfold explicitBounds_61
    push_cast
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ (explicitBounds_26 n k : ℝ) * γ i)]
  · have h1 : (n + 1) * k ^ 4 ≤ 2 * k ^ 5 := by
      calc (n + 1) * k ^ 4 ≤ 2 * k * k ^ 4 := by gcongr; omega
        _ = 2 * k ^ 5 := by ring
    have h2 : n * k ≤ k ^ 5 := by
      calc n * k ≤ k ^ 2 := by rw [sq]; gcongr
        _ ≤ k ^ 5 := Nat.pow_le_pow_right hk (by norm_num)
    unfold explicitBounds_61
    omega

theorem powBoundInProof_880 (hφ : Fintype.card φ ≤ k) (hn : 0 < n) (hnk : n ≤ k) {AevalIdentitySubmoduleSystem : ℕ} {J : ℝ}
    {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ}
    {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ} {τ : ι → ℝ} {γ : ℕ → ℝ}
    (hJImpl : 0 < J) (hC : Arithmetic.ConstantTuple.EvalPairwiseCondition s k AevalIdentitySubmoduleSystem J z ρ u g τ γ) :
    (∀ l, 0 ≤ τ l ∧ (explicitBounds_20 n k τ l : ℝ) ≤ explicitBounds_26 n k * τ l + 1 ∧
      explicitBounds_20 n k τ l ≤ (n + 1) * k ^ 2) ∧
    (∀ i < s, 0 ≤ γ i ∧ γ i ≤ (k : ℝ) ^ 2 / 4 ∧ (explicitBounds_26 n k : ℝ) * γ i + n
      * k ≤ explicitBounds_61 n k γ i ∧
      n * k + explicitBounds_61 n k γ i ≤ explicitBounds_44 n k ∧
      explicitBounds_47 n k * explicitBounds_61 n k γ i ≤ explicitBounds_37 k γ i) ∧
    4 * explicitBounds_44 n k + 2 * k ≤ explicitBounds_17 k := by
  have hk : 1 ≤ k := hn.trans_le hnk
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hr : (explicitBounds_26 n k : ℝ) = 4 * ((n : ℝ) + 1) * k ^ 2 := by
    unfold explicitBounds_26; push_cast; ring
  have hE : explicitBounds_44 n k = 12 * ((n + 1) * k ^ 5) := by unfold explicitBounds_44 explicitBounds_26; ring
  have hMulEqMulLeMul : k ≤ k ^ 5 := by simpa using Nat.pow_le_pow_right hk (by norm_num : 1 ≤ 5)
  refine ⟨fun l => ?_, fun i hi => ?_, ?_⟩
  · obtain ⟨hzlImpl, hτ⟩ := hC.1 l
    have hlpImpl : 0 ≤ Arithmetic.intLogHeight (z l) := Real.log_nonneg (le_max_left _ _)
    have inlInProof_57 : 0 ≤ τ l := by nlinarith
    refine ⟨inlInProof_57, (Nat.ceil_lt_add_one (by positivity)).le, Nat.ceil_le.2 ?_⟩
    calc (explicitBounds_26 n k : ℝ) * τ l ≤ 4 * ((n : ℝ) + 1) * k ^ 2 * (1 / 4) := by
          rw [hr]; gcongr
      _ = ((n + 1) * k ^ 2 : ℕ) := by push_cast; ring
  · obtain ⟨hf, -, hValueNonneg_24, hγ⟩ := hC.2.2 i hi
    have hsum : ∑ f, (g i f : ℝ) * (Arithmetic.intLogHeight (eval z (u i f)) / J) ≤ ∑ _f : φ, (k : ℝ) * (1 / 4) :=
        by
      refine Finset.sum_le_sum fun f _ => ?_
      obtain ⟨-, hg, -, hl⟩ := hf f
      have hlpImpl : 0 ≤ Arithmetic.intLogHeight (eval z (u i f)) := Real.log_nonneg (le_max_left _ _)
      refine mul_le_mul (by exact_mod_cast hg) ?_ (by positivity) (by positivity)
      rw [div_le_iff₀ hJImpl]
      linarith
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    have hKBound_4 : γ i ≤ (k : ℝ) ^ 2 / 4 := by
      have := mul_le_mul_of_nonneg_right (show (Fintype.card φ : ℝ) ≤ k by exact_mod_cast hφ)
        (by positivity : (0 : ℝ) ≤ k * (1 / 4))
      have : 0 ≤ 1 / (k : ℝ) := by positivity
      nlinarith
    obtain ⟨hD1, hD2Impl⟩ := powBoundInProof_995 hk hnk hValueNonneg_24 hKBound_4
    refine ⟨hValueNonneg_24, hKBound_4, ?_, ?_, ?_⟩
    · unfold explicitBounds_61
      push_cast
      linarith [Nat.le_ceil ((explicitBounds_26 n k : ℝ) * γ i)]
    · have hc := mulLePow_132 (n := n) hKBound_4
      have h4 : k ^ 4 ≤ k ^ 5 := Nat.pow_le_pow_right hk (by norm_num)
      have h1 : (n + 1) * k ^ 4 ≤ (n + 1) * k ^ 5 := by gcongr
      have h2 : n * k ≤ (n + 1) * k ^ 5 := by gcongr; omega
      rw [hE]
      unfold explicitBounds_61
      omega
    · have frameInProof_9 : (explicitBounds_61 n k γ i : ℝ) ≤ 3 * (k : ℝ) ^ 5 := by exact_mod_cast hD2Impl
      have hA : 1 / (explicitBounds_26 n k : ℝ) * explicitBounds_61 n k γ i ≤ γ         i + 1 / (4 * k) := by
        rw [one_div_mul_eq_div, div_le_iff₀ (by rw [hr]; positivity)]
        calc (explicitBounds_61 n k γ i : ℝ) ≤ explicitBounds_26 n k * γ i + (n         + 1) * k := hD1
          _ = (γ i + 1 / (4 * k)) * explicitBounds_26 n k := by rw [hr]; field_simp
      have hB : explicitBounds_49 k * explicitBounds_61 n k γ i ≤ 1 / (4 * k) :=        by
        calc explicitBounds_49 k * explicitBounds_61 n k γ i ≤ 1 / (40 * (k : ℝ)        ^ 6) * (3 * k ^ 5) := by
              unfold explicitBounds_49; gcongr
          _ = 3 / 40 * (1 / k) := by field_simp
          _ ≤ 1 / (4 * k) := by
            rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
      unfold explicitBounds_47 explicitBounds_37
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by unfold explicitBounds_33; positivity),
        add_mul]
      have : 1 / (2 * (k : ℝ)) = 1 / (4 * k) + 1 / (4 * k) := by ring
      linarith
  · rw [hE]
    unfold explicitBounds_17
    have h1 : (n + 1) * k ^ 5 ≤ 2 * k ^ 6 := by
      calc (n + 1) * k ^ 5 ≤ 2 * k * k ^ 5 := by gcongr; omega
        _ = 2 * k ^ 6 := by ring
    have h2 : k ^ 6 ≤ k ^ 8 := Nat.pow_le_pow_right hk (by norm_num)
    have h3 : k ≤ k ^ 8 := by simpa using Nat.pow_le_pow_right hk (by norm_num : 1 ≤ 8)
    omega

end ExplicitBounds.IntegerPointReduction
