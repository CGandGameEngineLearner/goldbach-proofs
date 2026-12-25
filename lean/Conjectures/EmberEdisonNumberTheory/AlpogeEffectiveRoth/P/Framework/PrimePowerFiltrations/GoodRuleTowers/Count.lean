module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.IsAdmissibleWindow

@[expose] public section

open scoped BigOperators
noncomputable section

namespace ArithmeticProofFramework.Ultralimits.BoundedDegreeCondition

theorem rangeBound_27 {a ρ : ℝ} (ha : 0 ≤ a) (hρ : 0 < ρ) (K : ℕ) :
    ∑ k ∈ Finset.range K, a * ρ ^ k * Real.log ρ ≤ a * ρ ^ K - a ∧
      a * ρ ^ K - a ≤ ρ * ∑ k ∈ Finset.range K, a * ρ ^ k * Real.log ρ := by
  have low : Real.log ρ ≤ ρ - 1 := Real.log_le_sub_one_of_pos hρ
  have high : ρ - 1 ≤ ρ * Real.log ρ := by
    have := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hρ) hρ.le
    rwa [mul_sub, mul_one, mul_inv_cancel₀ hρ.ne'] at this
  induction K with
  | zero => simp
  | succ K ih =>
    have pos : 0 ≤ a * ρ ^ K := by positivity
    rw [Finset.sum_range_succ, pow_succ]
    constructor
    · linarith [ih.1, mul_le_mul_of_nonneg_left low pos]
    · linarith [ih.2, mul_le_mul_of_nonneg_left high pos]

def matrixIdentity_3 (η : ℝ) : ℝ := (1 + η / 2) / (1 - η / 4)
def countImpl (θ η : ℝ) : ℕ := ⌊Real.log θ⁻¹ / ResidueGeometry.windowMass η⌋₊
def valuationLtOne_4 (θ η L : ℝ) (k : ℕ) : ℝ := θ * L * matrixIdentity_3 η ^ k / (1 - η / 4)
def cardFactorialLinearIndependent (θ η L : ℝ) : Finset ℝ := (Finset.range (countImpl θ η)).image (valuationLtOne_4 θ η L)

variable {θ η L : ℝ}

theorem oneLtMatrixIdentity (hη : 0 < η) (existsCongr : η < 1 / 4) : 1 < matrixIdentity_3 η ∧ matrixIdentity_3 η ≤ 1 + η ∧ η / 2 ≤ ResidueGeometry.windowMass η := by
  have pos : 0 < 1 - η / 4 := by linarith
  refine ⟨(one_lt_div pos).2 (by linarith), (div_le_iff₀ pos).2 (by nlinarith), ?_⟩
  refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos (by positivity))
  rw [inv_div, le_sub_comm, div_le_iff₀ (by positivity)]
  nlinarith

theorem matrixIdentityIdentity (existsCongr : η < 1 / 4) (k : ℕ) : ResidueGeometry.lo η (valuationLtOne_4 θ η L k) = θ * L * matrixIdentity_3 η ^ k :=
  div_mul_cancel₀ _ (by linarith)

theorem matrixIdentityIdentity_2 (k : ℕ) : ResidueGeometry.hiEnd η (valuationLtOne_4 θ η L k) = θ * L * matrixIdentity_3 η ^ (k + 1) := by
  rw [ResidueGeometry.hiEnd, valuationLtOne_4, pow_succ, ← mul_assoc, matrixIdentity_3]
  ring

theorem strictMonoInProof (h0 : 1 / 2 ≤ θ) (hη : 0 < η) (existsCongr : η < 1 / 4) (hL : 0 < L) :
    StrictMono (valuationLtOne_4 θ η L) := fun _ _ h =>
  div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (pow_lt_pow_right₀ (oneLtMatrixIdentity hη existsCongr).1 h)
    (mul_pos (by linarith) hL)) (by linarith)

theorem matrixIdentityBound_5 (h0 : 1 / 2 ≤ θ) (h1 : θ < 1) (hη : 0 < η) (existsCongr : η < 1 / 4) :
    θ * matrixIdentity_3 η ^ countImpl θ η ≤ 1 ∧ 1 - η ≤ θ * matrixIdentity_3 η ^ countImpl θ η ∧ (countImpl θ η : ℝ) ≤ 2 / η := by
  obtain ⟨r₁, r₂, w⟩ := oneLtMatrixIdentity hη existsCongr
  have hθ : 0 < θ := by linarith
  have hw : 0 < ResidueGeometry.windowMass η := by linarith
  have hLogEqLogNonneg_60 : 0 ≤ Real.log θ⁻¹ := Real.log_nonneg ((one_le_inv₀ hθ).2 h1.le)
  have hLogEqLogLeLog_22 : Real.log θ⁻¹ ≤ 1 := by
    have : θ⁻¹ ≤ 2 := by rw [inv_le_comm₀ hθ two_pos]; linarith
    linarith [Real.log_le_sub_one_of_pos (inv_pos.2 hθ)]
  have below : (countImpl θ η : ℝ) ≤ Real.log θ⁻¹ / ResidueGeometry.windowMass η := Nat.floor_le (div_nonneg hLogEqLogNonneg_60 hw.le)
  have above : Real.log θ⁻¹ / ResidueGeometry.windowMass η < (countImpl θ η + 1 : ℕ) := by exact_mod_cast Nat.lt_floor_add_one _
  have power : ∀ k : ℕ, Real.log (matrixIdentity_3 η ^ k) = k * ResidueGeometry.windowMass η := fun k => Real.log_pow _ _
  rw [le_div_iff₀ hw] at below
  rw [div_lt_iff₀ hw, ← power, Real.log_lt_log_iff (inv_pos.2 hθ) (by positivity), inv_lt_iff_one_lt_mul₀' hθ,
    pow_succ, ← mul_assoc] at above
  have last : θ * matrixIdentity_3 η ^ countImpl θ η ≤ 1 := by
    rwa [← power, Real.log_le_log_iff (by positivity) (inv_pos.2 hθ), le_inv_comm₀ (by positivity) hθ,
      ← one_div, le_div_iff₀ (by positivity)] at below
  refine ⟨last, ?_, ?_⟩
  · have pos : 0 < θ * matrixIdentity_3 η ^ countImpl θ η := by positivity
    nlinarith [mul_le_mul_of_nonneg_left r₂ pos.le]
  · rw [le_div_iff₀ hη]
    linarith [mul_le_mul_of_nonneg_left w (Nat.cast_nonneg (α := ℝ) (countImpl θ η))]

variable (h0 : 1 / 2 ≤ θ) (h1 : θ < 1) (hη : 0 < η) (existsCongr : η < 1 / 4) (hL : 0 < L)
include h0 h1 hη existsCongr hL

theorem memImagePosMem : ∀ l ∈ cardFactorialLinearIndependent θ η L, L / 2 ≤ l ∧ ResidueGeometry.hiEnd η l ≤ L := by
  intro l hl
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hl
  have r₁ := (oneLtMatrixIdentity hη existsCongr).1.le
  have pos : 0 < θ * L := mul_pos (by linarith) hL
  constructor
  · rw [valuationLtOne_4, le_div_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left (one_le_pow₀ r₁ (n := k)) pos.le]
  · rw [matrixIdentityIdentity_2]
    have := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ r₁ (show k + 1 ≤ _ from Finset.mem_range.1 hk)) pos.le
    linarith [mul_le_mul_of_nonneg_right (matrixIdentityBound_5 h0 h1 hη existsCongr).1 hL.le]

omit h1 in
theorem hlMemImageMem : ∀ l ∈ cardFactorialLinearIndependent θ η L, ∀ l' ∈ cardFactorialLinearIndependent θ η L, l < l' → ResidueGeometry.hiEnd η l ≤ ResidueGeometry.lo η l' := by
  intro l hl l' hl' h
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hl
  obtain ⟨k', -, rfl⟩ := Finset.mem_image.1 hl'
  rw [matrixIdentityIdentity_2, matrixIdentityIdentity existsCongr]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (oneLtMatrixIdentity hη existsCongr).1.le
    ((strictMonoInProof h0 hη existsCongr hL).lt_iff_lt.1 h)) (mul_pos (by linarith) hL).le

omit hL in
theorem cardBound_16 : ((cardFactorialLinearIndependent θ η L).card : ℝ) ≤ 2 / η := by
  refine le_trans ?_ (matrixIdentityBound_5 h0 h1 hη existsCongr).2.2
  exact_mod_cast Finset.card_image_le.trans_eq (Finset.card_range _)

omit h1 in
theorem sumEqRange_3 (f : ℝ → ℝ) :
    ∑ l ∈ cardFactorialLinearIndependent θ η L, f (ResidueGeometry.lo η l) = ∑ k ∈ Finset.range (countImpl θ η), f (θ * L * matrixIdentity_3 η ^ k) := by
  rw [cardFactorialLinearIndependent, Finset.sum_image (strictMonoInProof h0 hη existsCongr hL).injective.injOn]
  simp only [matrixIdentityIdentity existsCongr]

theorem sumLeMul_4 : |∑ l ∈ cardFactorialLinearIndependent θ η L, ResidueGeometry.lo η l * ResidueGeometry.windowMass η - (1 - θ) * L| ≤ 3 * η * L := by
  obtain ⟨r₁, r₂, w⟩ := oneLtMatrixIdentity hη existsCongr
  obtain ⟨c₁, c₂, -⟩ := matrixIdentityBound_5 h0 h1 hη existsCongr
  obtain ⟨s₁, s₂⟩ := rangeBound_27 (mul_pos (by linarith : 0 < θ) hL).le (one_pos.trans r₁) (countImpl θ η)
  rw [sumEqRange_3 h0 hη existsCongr hL (· * ResidueGeometry.windowMass η)]
  change |∑ k ∈ _, _ * Real.log (matrixIdentity_3 η) - _| ≤ _
  set S := ∑ k ∈ Finset.range (countImpl θ η), θ * L * matrixIdentity_3 η ^ k * Real.log (matrixIdentity_3 η)
  have S₀ : 0 ≤ S := Finset.sum_nonneg fun k _ => mul_nonneg (by positivity) (Real.log_nonneg r₁.le)
  have d₁ := mul_le_mul_of_nonneg_right c₁ hL.le
  have d₂ := mul_le_mul_of_nonneg_right c₂ hL.le
  have d₃ := mul_le_mul_of_nonneg_right r₂ S₀
  have rationalInProof_4 : η * S ≤ η * L := mul_le_mul_of_nonneg_left (by nlinarith) hη.le
  rw [abs_le]
  constructor <;> nlinarith

theorem rangeBoundSqNonneg :
    |∑ l ∈ cardFactorialLinearIndependent θ η L, ResidueGeometry.lo η l ^ 2 * ResidueGeometry.windowMass η - (1 - θ ^ 2) / 2 * L ^ 2| ≤ 3 * η * L ^ 2 := by
  obtain ⟨r₁, r₂, w⟩ := oneLtMatrixIdentity hη existsCongr
  obtain ⟨c₁, c₂, -⟩ := matrixIdentityBound_5 h0 h1 hη existsCongr
  obtain ⟨s₁, s₂⟩ := rangeBound_27 (sq_nonneg (θ * L)) (pow_pos (one_pos.trans r₁) 2) (countImpl θ η)
  rw [sumEqRange_3 h0 hη existsCongr hL (· ^ 2 * ResidueGeometry.windowMass η)]
  set S := ∑ k ∈ Finset.range (countImpl θ η), (θ * L * matrixIdentity_3 η ^ k) ^ 2 * ResidueGeometry.windowMass η
  have valuationDistinct_2 : ∑ k ∈ Finset.range (countImpl θ η), (θ * L) ^ 2 * (matrixIdentity_3 η ^ 2) ^ k * Real.log (matrixIdentity_3 η ^ 2) = 2 * S := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Real.log_pow, pow_right_comm]
    change _ = 2 * (_ * Real.log (matrixIdentity_3 η))
    push_cast
    ring
  have last : (θ * L) ^ 2 * (matrixIdentity_3 η ^ 2) ^ countImpl θ η = (θ * matrixIdentity_3 η ^ countImpl θ η) ^ 2 * L ^ 2 := by
    rw [pow_right_comm]
    ring
  rw [valuationDistinct_2, last] at s₁ s₂
  set u := θ * matrixIdentity_3 η ^ countImpl θ η
  have S₀ : 0 ≤ S := Finset.sum_nonneg fun k _ => mul_nonneg (sq_nonneg _) (by linarith)
  have d₁ : u ^ 2 * L ^ 2 ≤ 1 * L ^ 2 := mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg L)
  have d₂ : (1 - 2 * η) * L ^ 2 ≤ u ^ 2 * L ^ 2 := mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg L)
  have d₃ : matrixIdentity_3 η ^ 2 * (2 * S) ≤ (1 + 3 * η) * (2 * S) := mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
  have rationalInProof_4 : η * (2 * S) ≤ η * L ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (θ * L)]) hη.le
  have hRedIdentity_3 : 0 ≤ η * L ^ 2 := by positivity
  rw [abs_le]
  constructor <;> nlinarith

end ArithmeticProofFramework.Ultralimits.BoundedDegreeCondition
