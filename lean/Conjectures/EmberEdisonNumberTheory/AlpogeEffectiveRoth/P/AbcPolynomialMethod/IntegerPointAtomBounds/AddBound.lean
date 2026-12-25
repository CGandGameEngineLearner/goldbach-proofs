import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.IntegerPointAtomBounds.MvPolynomialPrimeCondition

section

noncomputable section
namespace ExplicitBounds.DepZMODTheory

theorem valueNonneg_338 (k s j : ℕ) : 0 ≤ explicitBounds_23 k s j := by
  unfold explicitBounds_23 explicitBounds_28 explicitBounds_16
  split_ifs <;> positivity

private theorem powIdentity_1180 {k s j : ℕ} (hj : j ≠ 0) :
    explicitBounds_23 k s j = 1 / (4 * explicitBounds_28 k) * (explicitBounds_16 k / (k : ℝ) ^ 2) ^ (s - j) := by
  simp only [explicitBounds_23, hj, ↓reduceIte]

theorem valueNonneg_216 (k : ℕ) : 0 ≤ explicitBounds_16 k := by
  unfold explicitBounds_16; positivity

theorem valuePos_179 {k : ℕ} (hk : 1 ≤ k) : 0 < explicitBounds_16 k := by
  have : (0 : ℝ) < k := Nat.cast_pos.2 hk
  unfold explicitBounds_16; positivity

section BGtPrimePrimeSetoidData
variable {ι κ φ : Type} {n s k : ℕ}

theorem nBound_19 (hn : 0 < n) (l : BGtPrimePrimeSetoidData ι κ φ s) : depthInProof_3 ι κ φ n s l ≤ n := by
  unfold depthInProof_3; split <;> omega

end BGtPrimePrimeSetoidData

section BirationalData
variable {k s : ℕ} (hk : 1 ≤ k)
include hk

theorem valuePos_128 : 0 < explicitBounds_28 k := by
  have : (0 : ℝ) < k := Nat.cast_pos.2 hk
  unfold explicitBounds_28; positivity

theorem powPos_29 :
    0 < explicitBounds_16 k / (k : ℝ) ^ 2 ∧ explicitBounds_16 k / (k : ℝ) ^ 2 ≤ 1 / 12 := by
  have h : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ (Nat.one_le_cast.2 hk)
  unfold explicitBounds_16
  refine ⟨by positivity, ?_⟩
  rw [div_div]
  exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)

theorem addPos_10 (j : ℕ) : 0 < explicitBounds_23 k s (j + 1) := by
  have := valuePos_128 hk
  have := (powPos_29 hk).1
  rw [powIdentity_1180 j.succ_ne_zero]
  positivity

theorem mulLeAdd_43 {j : ℕ} (hj : j < s) : 12 * explicitBounds_23 k s j ≤ explicitBounds_23 k s (j + 1) := by
  rcases j with _ | j
  · simpa [explicitBounds_23] using (addPos_10 (s := s) hk 0).le
  have e : explicitBounds_23 k s (j + 1) =
      explicitBounds_23 k s (j + 1 + 1) * (explicitBounds_16 k / (k : ℝ) ^ 2) := by
    rw [powIdentity_1180 j.succ_ne_zero, powIdentity_1180 (j + 1).succ_ne_zero,
      show s - (j + 1) = s - (j + 1 + 1) + 1 by omega, pow_succ, mul_assoc]
  have := mul_le_mul_of_nonneg_left (powPos_29 hk).2
    (addPos_10 (s := s) hk (j + 1)).le
  linarith

theorem rangeLeMul_6 {j : ℕ} (hj : j ≤ s) :
    ∑ i ∈ Finset.range j, explicitBounds_23 k s (i + 1) ≤ 2 * explicitBounds_23 k s j := by
  induction j with
  | zero => simp [explicitBounds_23]
  | succ j ih =>
    rw [Finset.sum_range_succ]
    linarith [ih (by omega), mulLeAdd_43 hk (show j < s by omega), valueNonneg_338 k s j]

theorem mulBoundInProof_218 (j : ℕ) : explicitBounds_28 k * explicitBounds_23 k s j ≤ 1 / 4 := by
  have hq := valuePos_128 hk
  obtain ⟨h0, h12⟩ := powPos_29 hk
  rw [explicitBounds_23]
  split_ifs
  · norm_num
  · have h1 : (explicitBounds_16 k / (k : ℝ) ^ 2) ^ (s - j) ≤ 1 := pow_le_one₀ h0.le (by linarith)
    have e : explicitBounds_28 k / (4 * explicitBounds_28 k) = 1 / 4 := by field_simp
    rw [← mul_assoc, mul_one_div, e]
    linarith

theorem powIdentity_95 : explicitBounds_12 k s = explicitBounds_23 k s 1 * (explicitBounds_16 k / (k : ℝ) ^ 2) / 20 := by
  rw [explicitBounds_12]; ring

theorem valuePos_159 : 0 < explicitBounds_12 k s := by
  have := addPos_10 (s := s) hk 0
  have := (powPos_29 hk).1
  rw [powIdentity_95 hk]; positivity

theorem mulLeAdd_35 {j : ℕ} (hj : j < s) :
    240 * explicitBounds_12 k s ≤ explicitBounds_23 k s (j + 1) := by
  induction j with
  | zero =>
    have := mul_le_mul_of_nonneg_left (powPos_29 hk).2
      (addPos_10 (s := s) hk 0).le
    rw [powIdentity_95 hk]
    linarith
  | succ j ih =>
    linarith [ih (by omega), mulLeAdd_43 hk hj, addPos_10 (s := s) hk j]

omit hk in
theorem iocIdentity_18 {j : ℕ} (hj : j < s) :
    iocInProof k s j = iocInProof k s (j + 1) + explicitBounds_28 k * explicitBounds_23 k s (j + 1) := by
  have e : Finset.Ioc j s = insert (j + 1) (Finset.Ioc (j + 1) s) := by
    ext i; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
  rw [iocInProof, iocInProof, e, Finset.sum_insert (by simp)]
  ring

theorem iocBound_6 {i j : ℕ} (h : i ≤ j) (hj : j ≤ s) : iocInProof k s j ≤ iocInProof k s i := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    have := iocIdentity_18 (k := k) (show j < s by omega)
    have := mul_pos (valuePos_128 hk) (addPos_10 (s := s) hk j)
    linarith [ih (by omega)]

theorem iocBound_7 (hs : 0 < s) {j : ℕ} (hj : j ≤ s) : iocInProof k s j ≤ 2 / 3 := by
  refine (iocBound_6 hk j.zero_le hj).trans ?_
  have e : ∑ i ∈ Finset.Ioc 0 s, explicitBounds_23 k s i =
      ∑ i ∈ Finset.range s, explicitBounds_23 k s (i + 1) := by
    rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (explicitBounds_23 k s) 0 s 1]
    rfl
  have h1 := mul_le_mul_of_nonneg_left (rangeLeMul_6 (s := s) hk le_rfl) (valuePos_128 hk).le
  have h5 : 1 ≤ explicitBounds_28 k := by
    have : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
    unfold explicitBounds_28; nlinarith
  have h6Impl := le_mul_of_one_le_left (addPos_10 (s := s) hk 0).le h5
  rw [iocInProof, e]
  linarith [mulBoundInProof_218 (s := s) hk s, mulBoundInProof_218 (s := s) hk 1,
    mulLeAdd_35 hk hs]

theorem addBound_317 {i j : ℕ} (h : i < j) (hj : j ≤ s) :
    explicitBounds_36 k s j + 2 * explicitBounds_12 k s ≤ explicitBounds_36 k s i := by
  have h1 : ((s - j : ℕ) : ℝ) + 1 ≤ (s - i : ℕ) := by
    exact_mod_cast (show s - j + 1 ≤ s - i by omega)
  have := mul_le_mul_of_nonneg_right h1 (valuePos_159 (s := s) hk).le
  unfold explicitBounds_36
  linarith

end BirationalData

end ExplicitBounds.DepZMODTheory
