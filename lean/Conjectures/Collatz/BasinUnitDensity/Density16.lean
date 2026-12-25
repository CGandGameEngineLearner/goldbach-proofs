import Mathlib.Analysis.PSeries
import Conjectures.Collatz.BasinUnitDensity.Density15

/- Copyright 2026 Lech Mazur, licensed under Apache-2.0.
Adapted for version 4.36. Imports, grouping and proofs have changed.
See Density01 for the source, license and attribution notices. -/

-- Upstream module Erdos1135.Tao.Renewal.Prop78Case3BaseKcutFiniteSum
section
namespace Erdos1135

namespace Tao

open scoped BigOperators

noncomputable section

def taoSection7Case3BaseKcutPolynomialBudgetTerm
    (constants : TaoSection7Lemma710Constants)
    (Aweight base Kcut p : ℕ) : ℝ :=
  constants.C710 *
    (((Aweight : ℝ) ^ 2 * (1 + (p : ℝ))) /
      taoSection7Case3LargeTriangleBoundWithBase (base : ℝ) Kcut p)

def taoSection7Case3BaseKcutExponentialBudgetTerm
    (constants : TaoSection7Lemma710Constants)
    (Aweight p : ℕ) : ℝ :=
  constants.C710 *
    Real.exp (-(constants.c710 * (Aweight : ℝ) ^ 2 * (1 + (p : ℝ))))

noncomputable def taoSection7Case3BaseKcutPolynomialScale
    (constants : TaoSection7Lemma710Constants)
    (Aweight base Kcut : ℕ) : ℝ :=
  constants.C710 * (Aweight : ℝ) ^ 2 / ((base : ℝ) ^ Kcut)

theorem taoSection7Case3BaseKcutPolynomialBudgetTerm_eq_scale_invSq
    {constants : TaoSection7Lemma710Constants}
    {Aweight base Kcut p : ℕ}
    (hbase : 0 < base) :
    taoSection7Case3BaseKcutPolynomialBudgetTerm constants Aweight base Kcut p =
      taoSection7Case3BaseKcutPolynomialScale constants Aweight base Kcut *
        (((1 : ℝ) + (p : ℝ)) ^ 2)⁻¹ := by
  have hbase_ne : (base : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hbase)
  have hbase_pow_ne : (base : ℝ) ^ Kcut ≠ 0 := pow_ne_zero Kcut hbase_ne
  have hp_ne : (1 + (p : ℝ)) ≠ 0 := by positivity
  have hp2_ne : ((1 : ℝ) + (p : ℝ)) ^ 2 ≠ 0 := pow_ne_zero 2 hp_ne
  unfold taoSection7Case3BaseKcutPolynomialBudgetTerm
  unfold taoSection7Case3BaseKcutPolynomialScale
  unfold taoSection7Case3LargeTriangleBoundWithBase
  field_simp [hbase_pow_ne, hp_ne, hp2_ne]

theorem taoSection7Case3BaseKcut_polynomial_pointwise_le_canonical
    {allowed : Finset ℕ}
    {Aweight base Kcut : ℕ}
    {constants : TaoSection7Lemma710Constants}
    (hbase : 0 < base) :
    ∀ p, p ∈ allowed →
      taoSection7Case3BaseKcutPolynomialBudgetTerm constants Aweight base Kcut p ≤
        taoSection7Case3BaseKcutPolynomialScale constants Aweight base Kcut *
          (((1 : ℝ) + (p : ℝ)) ^ 2)⁻¹ := by
  intro p _hp
  rw [taoSection7Case3BaseKcutPolynomialBudgetTerm_eq_scale_invSq
    (constants := constants) (Aweight := Aweight) (base := base)
    (Kcut := Kcut) (p := p) hbase]

theorem taoSection7Case3BaseKcutPolynomialScale_nonneg
    {constants : TaoSection7Lemma710Constants}
    {Aweight base Kcut : ℕ}
    (hbase : 0 < base) :
    0 ≤ taoSection7Case3BaseKcutPolynomialScale constants Aweight base Kcut := by
  have hbase_real : 0 < (base : ℝ) := by
    exact_mod_cast hbase
  have hden_nonneg : 0 ≤ (base : ℝ) ^ Kcut :=
    le_of_lt (pow_pos hbase_real Kcut)
  unfold taoSection7Case3BaseKcutPolynomialScale
  exact div_nonneg (mul_nonneg constants.C710_nonneg (sq_nonneg _)) hden_nonneg

theorem taoSection7Case3_invSq_range_sum_eq_Ioo (m : ℕ) :
    (Finset.range m).sum (fun p => (((1 : ℝ) + (p : ℝ)) ^ 2)⁻¹) =
      (Finset.Ioo 0 (m + 1)).sum (fun i => (((i : ℝ) ^ 2)⁻¹)) := by
  have himage :
      (Finset.range m).image (fun p => p + 1) = Finset.Ioo 0 (m + 1) := by
    ext i
    constructor
    · intro hi
      rcases Finset.mem_image.1 hi with ⟨p, hp, rfl⟩
      simp only [Finset.mem_Ioo]
      constructor
      · omega
      · exact Nat.succ_lt_succ (Finset.mem_range.1 hp)
    · intro hi
      have hi_pos : 0 < i := (Finset.mem_Ioo.1 hi).1
      have hi_lt : i < m + 1 := (Finset.mem_Ioo.1 hi).2
      refine Finset.mem_image.2 ⟨i - 1, ?_, ?_⟩
      · exact Finset.mem_range.2
          (Nat.sub_lt_left_of_lt_add hi_pos (by
            simpa [Nat.add_comm] using hi_lt))
      · omega
  rw [← himage]
  rw [Finset.sum_image]
  · refine Finset.sum_congr rfl ?_
    intro p _hp
    congr 1
    norm_num [Nat.cast_add]
    ring
  · intro a _ha b _hb hab
    exact Nat.succ.inj (by simpa [Nat.succ_eq_add_one] using hab)

theorem taoSection7Case3_invSq_range_sum_le_two (m : ℕ) :
    (Finset.range m).sum (fun p => (((1 : ℝ) + (p : ℝ)) ^ 2)⁻¹) ≤ 2 := by
  rw [taoSection7Case3_invSq_range_sum_eq_Ioo]
  simpa using (sum_Ioo_inv_sq_le (α := ℝ) 0 (m + 1))

theorem taoSection7Case3_invSq_sum_le_two_of_subset_range
    {allowed : Finset ℕ} {m : ℕ}
    (hsub : ∀ p, p ∈ allowed → p < m) :
    allowed.sum (fun p => (((1 : ℝ) + (p : ℝ)) ^ 2)⁻¹) ≤ 2 := by
  have hsubset : allowed ⊆ Finset.range m := by
    intro p hp
    exact Finset.mem_range.2 (hsub p hp)
  calc
    allowed.sum (fun p => (((1 : ℝ) + (p : ℝ)) ^ 2)⁻¹)
        ≤ (Finset.range m).sum
            (fun p => (((1 : ℝ) + (p : ℝ)) ^ 2)⁻¹) := by
          exact Finset.sum_le_sum_of_subset_of_nonneg hsubset (by
            intro p _hp _hnot
            positivity)
    _ ≤ 2 := taoSection7Case3_invSq_range_sum_le_two m

structure TaoSection7Case3BaseKcutFiniteSumAbsorptionInputs
    (allowed : Finset ℕ)
    (Aweight base Kcut : ℕ)
    (constants : TaoSection7Lemma710Constants) where
  base_ge_four : 4 ≤ base
  polynomialBudget : ℝ
  exponentialBudget : ℝ
  polynomial_nonneg : 0 ≤ polynomialBudget
  exponential_nonneg : 0 ≤ exponentialBudget
  polynomial_sum_le :
    allowed.sum
        (fun p =>
          taoSection7Case3BaseKcutPolynomialBudgetTerm
            constants Aweight base Kcut p) ≤
      polynomialBudget
  exponential_sum_le :
    allowed.sum
        (fun p =>
          taoSection7Case3BaseKcutExponentialBudgetTerm
            constants Aweight p) ≤
      exponentialBudget
  scalar_tail_budget :
    polynomialBudget + exponentialBudget ≤
      (Aweight : ℝ) ^ 2 / ((4 : ℝ) ^ Kcut)

structure TaoSection7Case3BaseKcutScalarRowInputs
    (allowed : Finset ℕ)
    (Aweight base Kcut : ℕ)
    (constants : TaoSection7Lemma710Constants) where
  base_ge_four : 4 ≤ base
  polynomialScale : ℝ
  invSqBound : ℝ
  expTail : ℝ
  polynomialBudget : ℝ
  exponentialBudget : ℝ
  polynomial_scale_nonneg : 0 ≤ polynomialScale
  polynomial_nonneg : 0 ≤ polynomialBudget
  exponential_nonneg : 0 ≤ exponentialBudget
  polynomial_pointwise_le :
    ∀ p, p ∈ allowed →
      taoSection7Case3BaseKcutPolynomialBudgetTerm constants Aweight base Kcut p ≤
        polynomialScale * (((1 : ℝ) + (p : ℝ)) ^ 2)⁻¹
  invSq_sum :
    allowed.sum (fun p => (((1 : ℝ) + (p : ℝ)) ^ 2)⁻¹) ≤ invSqBound
  polynomial_absorb :
    polynomialScale * invSqBound ≤ polynomialBudget
  exp_sum :
    allowed.sum
        (fun p =>
          Real.exp (-(constants.c710 * (Aweight : ℝ) ^ 2 * (1 + (p : ℝ))))) ≤
      expTail
  exponential_absorb :
    constants.C710 * expTail ≤ exponentialBudget
  scalar_tail_budget :
    polynomialBudget + exponentialBudget ≤
      (Aweight : ℝ) ^ 2 / ((4 : ℝ) ^ Kcut)

theorem TaoSection7Case3BaseKcutScalarRowInputs.polynomial_sum_le
    {allowed : Finset ℕ}
    {Aweight base Kcut : ℕ}
    {constants : TaoSection7Lemma710Constants}
    (h :
      TaoSection7Case3BaseKcutScalarRowInputs
        allowed Aweight base Kcut constants) :
    allowed.sum
        (fun p =>
          taoSection7Case3BaseKcutPolynomialBudgetTerm
            constants Aweight base Kcut p) ≤
      h.polynomialBudget := by
  calc
    allowed.sum
        (fun p =>
          taoSection7Case3BaseKcutPolynomialBudgetTerm
            constants Aweight base Kcut p)
        ≤ allowed.sum
            (fun p => h.polynomialScale * (((1 : ℝ) + (p : ℝ)) ^ 2)⁻¹) :=
          Finset.sum_le_sum fun p hp => h.polynomial_pointwise_le p hp
    _ = h.polynomialScale *
          allowed.sum (fun p => (((1 : ℝ) + (p : ℝ)) ^ 2)⁻¹) := by
          rw [Finset.mul_sum]
    _ ≤ h.polynomialScale * h.invSqBound :=
          mul_le_mul_of_nonneg_left h.invSq_sum h.polynomial_scale_nonneg
    _ ≤ h.polynomialBudget := h.polynomial_absorb

theorem TaoSection7Case3BaseKcutScalarRowInputs.exponential_sum_le
    {allowed : Finset ℕ}
    {Aweight base Kcut : ℕ}
    {constants : TaoSection7Lemma710Constants}
    (h :
      TaoSection7Case3BaseKcutScalarRowInputs
        allowed Aweight base Kcut constants) :
    allowed.sum
        (fun p =>
          taoSection7Case3BaseKcutExponentialBudgetTerm
            constants Aweight p) ≤
      h.exponentialBudget := by
  calc
    allowed.sum
        (fun p =>
          taoSection7Case3BaseKcutExponentialBudgetTerm
            constants Aweight p)
        = constants.C710 *
            allowed.sum
              (fun p =>
                Real.exp
                  (-(constants.c710 * (Aweight : ℝ) ^ 2 * (1 + (p : ℝ))))) := by
          rw [Finset.mul_sum]
          rfl
    _ ≤ constants.C710 * h.expTail :=
          mul_le_mul_of_nonneg_left h.exp_sum constants.C710_nonneg
    _ ≤ h.exponentialBudget := h.exponential_absorb

structure TaoSection7Case3BaseKcutScalarTailSchedule
    (Aweight Kcut : ℕ)
    (constants : TaoSection7Lemma710Constants) where
  expTail : ℝ
  polynomialBudget : ℝ
  exponentialBudget : ℝ
  polynomial_nonneg : 0 ≤ polynomialBudget
  exponential_nonneg : 0 ≤ exponentialBudget
  exponential_tail_le :
    constants.C710 * expTail ≤ exponentialBudget
  final_tail :
    polynomialBudget + exponentialBudget ≤
      (Aweight : ℝ) ^ 2 / ((4 : ℝ) ^ Kcut)

noncomputable def taoSection7Case3BaseKcutUnitTailBudget
    (Aweight Kcut : ℕ) : ℝ :=
  (Aweight : ℝ) ^ 2 / ((4 : ℝ) ^ Kcut)

theorem taoSection7Case3BaseKcutUnitTailBudget_nonneg
    (Aweight Kcut : ℕ) :
    0 ≤ taoSection7Case3BaseKcutUnitTailBudget Aweight Kcut := by
  unfold taoSection7Case3BaseKcutUnitTailBudget
  exact div_nonneg (sq_nonneg _)
    (le_of_lt (pow_pos (by norm_num : (0 : ℝ) < 4) Kcut))

noncomputable def taoSection7Case3BaseKcutSharpExpTail
    (constants : TaoSection7Lemma710Constants)
    (Aweight : ℕ) : ℝ :=
  Real.exp (-(constants.c710 * (Aweight : ℝ) ^ 2)) *
    (1 - Real.exp (-(constants.c710 * (Aweight : ℝ) ^ 2)))⁻¹

structure TaoSection7Case3BaseKcutFactorizedSlackSchedule
    (Aweight base Kcut : ℕ)
    (constants : TaoSection7Lemma710Constants) where
  base_ge_four : 4 ≤ base
  polySlack : ℝ
  expSlack : ℝ
  polySlack_nonneg : 0 ≤ polySlack
  expSlack_nonneg : 0 ≤ expSlack
  slack_sum : polySlack + expSlack ≤ 1
  polynomial_base_slack :
    constants.C710 * 2 *
        (((4 : ℝ) ^ Kcut) / ((base : ℝ) ^ Kcut)) ≤
      polySlack
  exponential_kcut_slack :
    constants.C710 *
        taoSection7Case3BaseKcutSharpExpTail constants Aweight *
        ((4 : ℝ) ^ Kcut) ≤
      expSlack * ((Aweight : ℝ) ^ 2)

theorem TaoSection7Case3BaseKcutFactorizedSlackSchedule.base_pos
    {Aweight base Kcut : ℕ}
    {constants : TaoSection7Lemma710Constants}
    (h :
      TaoSection7Case3BaseKcutFactorizedSlackSchedule
        Aweight base Kcut constants) :
    0 < base :=
  lt_of_lt_of_le (by norm_num : 0 < 4) h.base_ge_four

theorem TaoSection7Case3BaseKcutFactorizedSlackSchedule.polynomial_absorb
    {Aweight base Kcut : ℕ}
    {constants : TaoSection7Lemma710Constants}
    (h :
      TaoSection7Case3BaseKcutFactorizedSlackSchedule
        Aweight base Kcut constants) :
    taoSection7Case3BaseKcutPolynomialScale constants Aweight base Kcut * 2 ≤
      h.polySlack *
        taoSection7Case3BaseKcutUnitTailBudget Aweight Kcut := by
  have hbase_pos_real : 0 < (base : ℝ) := by
    exact_mod_cast h.base_pos
  have hbase_pow_ne : (base : ℝ) ^ Kcut ≠ 0 :=
    pow_ne_zero Kcut (ne_of_gt hbase_pos_real)
  have h4_pow_pos : 0 < (4 : ℝ) ^ Kcut :=
    pow_pos (by norm_num : (0 : ℝ) < 4) Kcut
  have h4_pow_ne : (4 : ℝ) ^ Kcut ≠ 0 := ne_of_gt h4_pow_pos
  have hunit_nonneg :
      0 ≤ taoSection7Case3BaseKcutUnitTailBudget Aweight Kcut :=
    taoSection7Case3BaseKcutUnitTailBudget_nonneg Aweight Kcut
  have hmul := mul_le_mul_of_nonneg_right h.polynomial_base_slack hunit_nonneg
  calc
    taoSection7Case3BaseKcutPolynomialScale constants Aweight base Kcut * 2 =
        (constants.C710 * 2 *
            (((4 : ℝ) ^ Kcut) / ((base : ℝ) ^ Kcut))) *
          taoSection7Case3BaseKcutUnitTailBudget Aweight Kcut := by
          unfold taoSection7Case3BaseKcutPolynomialScale
          unfold taoSection7Case3BaseKcutUnitTailBudget
          field_simp [hbase_pow_ne, h4_pow_ne]
    _ ≤ h.polySlack *
          taoSection7Case3BaseKcutUnitTailBudget Aweight Kcut := hmul

theorem TaoSection7Case3BaseKcutFactorizedSlackSchedule.exponential_absorb
    {Aweight base Kcut : ℕ}
    {constants : TaoSection7Lemma710Constants}
    (h :
      TaoSection7Case3BaseKcutFactorizedSlackSchedule
        Aweight base Kcut constants) :
    constants.C710 *
        taoSection7Case3BaseKcutSharpExpTail constants Aweight ≤
      h.expSlack *
        taoSection7Case3BaseKcutUnitTailBudget Aweight Kcut := by
  have h4_pow_pos : 0 < (4 : ℝ) ^ Kcut :=
    pow_pos (by norm_num : (0 : ℝ) < 4) Kcut
  have hle' :
      constants.C710 *
          taoSection7Case3BaseKcutSharpExpTail constants Aweight ≤
        h.expSlack * ((Aweight : ℝ) ^ 2) / ((4 : ℝ) ^ Kcut) :=
    (le_div_iff₀ h4_pow_pos).2 h.exponential_kcut_slack
  simpa [taoSection7Case3BaseKcutUnitTailBudget, mul_div_assoc] using hle'

theorem TaoSection7Case3BaseKcutFactorizedSlackSchedule.final_tail
    {Aweight base Kcut : ℕ}
    {constants : TaoSection7Lemma710Constants}
    (h :
      TaoSection7Case3BaseKcutFactorizedSlackSchedule
        Aweight base Kcut constants) :
    h.polySlack * taoSection7Case3BaseKcutUnitTailBudget Aweight Kcut +
        h.expSlack * taoSection7Case3BaseKcutUnitTailBudget Aweight Kcut ≤
      taoSection7Case3BaseKcutUnitTailBudget Aweight Kcut := by
  have hunit_nonneg :
      0 ≤ taoSection7Case3BaseKcutUnitTailBudget Aweight Kcut :=
    taoSection7Case3BaseKcutUnitTailBudget_nonneg Aweight Kcut
  calc
    h.polySlack * taoSection7Case3BaseKcutUnitTailBudget Aweight Kcut +
        h.expSlack * taoSection7Case3BaseKcutUnitTailBudget Aweight Kcut =
        (h.polySlack + h.expSlack) *
          taoSection7Case3BaseKcutUnitTailBudget Aweight Kcut := by
          ring
    _ ≤ 1 * taoSection7Case3BaseKcutUnitTailBudget Aweight Kcut :=
          mul_le_mul_of_nonneg_right h.slack_sum hunit_nonneg
    _ = taoSection7Case3BaseKcutUnitTailBudget Aweight Kcut := by
          ring

def TaoSection7Case3BaseKcutFactorizedSlackSchedule.to_tailSchedule
    {Aweight base Kcut : ℕ}
    {constants : TaoSection7Lemma710Constants}
    (h :
      TaoSection7Case3BaseKcutFactorizedSlackSchedule
        Aweight base Kcut constants) :
    TaoSection7Case3BaseKcutScalarTailSchedule Aweight Kcut constants where
  expTail := taoSection7Case3BaseKcutSharpExpTail constants Aweight
  polynomialBudget :=
    h.polySlack * taoSection7Case3BaseKcutUnitTailBudget Aweight Kcut
  exponentialBudget :=
    h.expSlack * taoSection7Case3BaseKcutUnitTailBudget Aweight Kcut
  polynomial_nonneg :=
    mul_nonneg h.polySlack_nonneg
      (taoSection7Case3BaseKcutUnitTailBudget_nonneg Aweight Kcut)
  exponential_nonneg :=
    mul_nonneg h.expSlack_nonneg
      (taoSection7Case3BaseKcutUnitTailBudget_nonneg Aweight Kcut)
  exponential_tail_le := h.exponential_absorb
  final_tail := by
    simpa [taoSection7Case3BaseKcutUnitTailBudget] using h.final_tail

def TaoSection7Case3BaseKcutScalarRowInputs.of_tailSchedule
    {allowed : Finset ℕ}
    {Aweight base Kcut : ℕ}
    {constants : TaoSection7Lemma710Constants}
    (schedule :
      TaoSection7Case3BaseKcutScalarTailSchedule
        Aweight Kcut constants)
    (base_ge_four : 4 ≤ base)
    {polynomialScale invSqBound : ℝ}
    (polynomial_scale_nonneg : 0 ≤ polynomialScale)
    (polynomial_pointwise_le :
      ∀ p, p ∈ allowed →
        taoSection7Case3BaseKcutPolynomialBudgetTerm constants Aweight base Kcut p ≤
          polynomialScale * (((1 : ℝ) + (p : ℝ)) ^ 2)⁻¹)
    (invSq_sum :
      allowed.sum (fun p => (((1 : ℝ) + (p : ℝ)) ^ 2)⁻¹) ≤ invSqBound)
    (polynomial_absorb :
      polynomialScale * invSqBound ≤ schedule.polynomialBudget)
    (exp_sum :
      allowed.sum
          (fun p =>
            Real.exp (-(constants.c710 * (Aweight : ℝ) ^ 2 * (1 + (p : ℝ))))) ≤
        schedule.expTail) :
    TaoSection7Case3BaseKcutScalarRowInputs
      allowed Aweight base Kcut constants where
  base_ge_four := base_ge_four
  polynomialScale := polynomialScale
  invSqBound := invSqBound
  expTail := schedule.expTail
  polynomialBudget := schedule.polynomialBudget
  exponentialBudget := schedule.exponentialBudget
  polynomial_scale_nonneg := polynomial_scale_nonneg
  polynomial_nonneg := schedule.polynomial_nonneg
  exponential_nonneg := schedule.exponential_nonneg
  polynomial_pointwise_le := polynomial_pointwise_le
  invSq_sum := invSq_sum
  polynomial_absorb := polynomial_absorb
  exp_sum := exp_sum
  exponential_absorb := schedule.exponential_tail_le
  scalar_tail_budget := schedule.final_tail

theorem taoSection7Case3_exp_shifted_sum_le_exp_mul_inv_one_sub_of_subset_range
    {allowed : Finset ℕ} {m : ℕ} {c : ℝ}
    (hc : 0 < c)
    (hsub : ∀ p, p ∈ allowed → p < m) :
    allowed.sum (fun p => Real.exp (-(c * (1 + (p : ℝ))))) ≤
      Real.exp (-c) * (1 - Real.exp (-c))⁻¹ := by
  have hsubset : allowed ⊆ Finset.range m := by
    intro p hp
    exact Finset.mem_range.2 (hsub p hp)
  have hsum_range :
      allowed.sum (fun p => Real.exp (-c * (p : ℝ))) ≤
        (Finset.range m).sum (fun p => Real.exp (-c * (p : ℝ))) := by
    exact Finset.sum_le_sum_of_subset_of_nonneg hsubset (by
      intro p _hp _hnot
      exact le_of_lt (Real.exp_pos _))
  have hshift :
      allowed.sum (fun p => Real.exp (-(c * (1 + (p : ℝ))))) =
        Real.exp (-c) *
          allowed.sum (fun p => Real.exp (-c * (p : ℝ))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro p _hp
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    allowed.sum (fun p => Real.exp (-(c * (1 + (p : ℝ)))))
        = Real.exp (-c) *
            allowed.sum (fun p => Real.exp (-c * (p : ℝ))) := hshift
    _ ≤ Real.exp (-c) *
          (Finset.range m).sum (fun p => Real.exp (-c * (p : ℝ))) := by
          exact mul_le_mul_of_nonneg_left hsum_range
            (le_of_lt (Real.exp_pos (-c)))
    _ ≤ Real.exp (-c) * (1 - Real.exp (-c))⁻¹ := by
          exact mul_le_mul_of_nonneg_left
            (finite_exp_neg_mul_sum_le_inv_one_sub (c := c) hc m)
            (le_of_lt (Real.exp_pos (-c)))

theorem taoSection7Case3BaseKcut_exponential_sum_le_exp_mul_inv_one_sub_of_subset_range
    {allowed : Finset ℕ} {Aweight m : ℕ}
    {constants : TaoSection7Lemma710Constants}
    (hA : 0 < Aweight)
    (hsub : ∀ p, p ∈ allowed → p < m) :
    allowed.sum
        (fun p =>
          Real.exp (-(constants.c710 * (Aweight : ℝ) ^ 2 * (1 + (p : ℝ))))) ≤
      Real.exp (-(constants.c710 * (Aweight : ℝ) ^ 2)) *
        (1 - Real.exp (-(constants.c710 * (Aweight : ℝ) ^ 2)))⁻¹ := by
  have hAreal : 0 < (Aweight : ℝ) := by
    exact_mod_cast hA
  have hc : 0 < constants.c710 * (Aweight : ℝ) ^ 2 :=
    mul_pos constants.c710_pos (pow_pos hAreal 2)
  simpa [mul_assoc] using
    (taoSection7Case3_exp_shifted_sum_le_exp_mul_inv_one_sub_of_subset_range
      (allowed := allowed) (m := m)
      (c := constants.c710 * (Aweight : ℝ) ^ 2) hc hsub)

def TaoSection7Case3BaseKcutScalarRowInputs.of_canonicalRangeTailSchedule
    {allowed : Finset ℕ}
    {Aweight base Kcut m : ℕ}
    {constants : TaoSection7Lemma710Constants}
    (schedule :
      TaoSection7Case3BaseKcutScalarTailSchedule
        Aweight Kcut constants)
    (base_ge_four : 4 ≤ base)
    (hA : 0 < Aweight)
    (hsub : ∀ p, p ∈ allowed → p < m)
    (polynomial_absorb :
      taoSection7Case3BaseKcutPolynomialScale constants Aweight base Kcut * 2 ≤
        schedule.polynomialBudget)
    (exp_tail_le :
      Real.exp (-(constants.c710 * (Aweight : ℝ) ^ 2)) *
          (1 - Real.exp (-(constants.c710 * (Aweight : ℝ) ^ 2)))⁻¹ ≤
        schedule.expTail) :
    TaoSection7Case3BaseKcutScalarRowInputs
      allowed Aweight base Kcut constants := by
  have hbase : 0 < base := lt_of_lt_of_le (by norm_num : 0 < 4) base_ge_four
  exact
    TaoSection7Case3BaseKcutScalarRowInputs.of_tailSchedule
      (allowed := allowed) (Aweight := Aweight) (base := base)
      (Kcut := Kcut) (constants := constants)
      schedule base_ge_four
      (polynomialScale :=
        taoSection7Case3BaseKcutPolynomialScale constants Aweight base Kcut)
      (invSqBound := 2)
      (taoSection7Case3BaseKcutPolynomialScale_nonneg
        (constants := constants) (Aweight := Aweight) (base := base)
        (Kcut := Kcut) hbase)
      (taoSection7Case3BaseKcut_polynomial_pointwise_le_canonical
        (allowed := allowed) (Aweight := Aweight) (base := base)
        (Kcut := Kcut) (constants := constants) hbase)
      (taoSection7Case3_invSq_sum_le_two_of_subset_range
        (allowed := allowed) (m := m) hsub)
      polynomial_absorb
      ((taoSection7Case3BaseKcut_exponential_sum_le_exp_mul_inv_one_sub_of_subset_range
        (allowed := allowed) (Aweight := Aweight) (m := m)
        (constants := constants) hA hsub).trans exp_tail_le)

def TaoSection7Case3BaseKcutScalarRowInputs.of_factorizedSlackSchedule
    {allowed : Finset ℕ}
    {Aweight base Kcut m : ℕ}
    {constants : TaoSection7Lemma710Constants}
    (schedule :
      TaoSection7Case3BaseKcutFactorizedSlackSchedule
        Aweight base Kcut constants)
    (hA : 0 < Aweight)
    (hsub : ∀ p, p ∈ allowed → p < m) :
    TaoSection7Case3BaseKcutScalarRowInputs
      allowed Aweight base Kcut constants :=
  TaoSection7Case3BaseKcutScalarRowInputs.of_canonicalRangeTailSchedule
    (allowed := allowed) (Aweight := Aweight) (base := base)
    (Kcut := Kcut) (m := m) (constants := constants)
    schedule.to_tailSchedule schedule.base_ge_four hA hsub
    (by
      simpa [TaoSection7Case3BaseKcutFactorizedSlackSchedule.to_tailSchedule]
        using schedule.polynomial_absorb)
    (by
      simp [TaoSection7Case3BaseKcutFactorizedSlackSchedule.to_tailSchedule,
        taoSection7Case3BaseKcutSharpExpTail])

def TaoSection7Case3BaseKcutFiniteSumAbsorptionInputs.of_scalarRows
    {allowed : Finset ℕ}
    {Aweight base Kcut : ℕ}
    {constants : TaoSection7Lemma710Constants}
    (h :
      TaoSection7Case3BaseKcutScalarRowInputs
        allowed Aweight base Kcut constants) :
    TaoSection7Case3BaseKcutFiniteSumAbsorptionInputs
      allowed Aweight base Kcut constants where
  base_ge_four := h.base_ge_four
  polynomialBudget := h.polynomialBudget
  exponentialBudget := h.exponentialBudget
  polynomial_nonneg := h.polynomial_nonneg
  exponential_nonneg := h.exponential_nonneg
  polynomial_sum_le := h.polynomial_sum_le
  exponential_sum_le := h.exponential_sum_le
  scalar_tail_budget := h.scalar_tail_budget

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.Lemma79InclusiveTrace
section
namespace Erdos1135

namespace Tao

noncomputable section

namespace TaoSection7Case3SourceStoppingRun

namespace Lemma79TailExpectation

local instance (p : Prop) : Decidable p := Classical.propDecidable p

inductive Lemma79InclusiveStoppingPrefix
    (pointAt : ℕ -> TaoSection7Point)
    (family : Set TaoSection7Triangle) :
    List (ℕ × TaoSection7Triangle) -> Prop
  | nil : Lemma79InclusiveStoppingPrefix pointAt family []
  | cons {first : ℕ} {Delta : TaoSection7Triangle}
      {rest : List (ℕ × TaoSection7Triangle)}
      (first_hit : Lemma79FirstTriangleHitFromZero pointAt family first)
      (mem_family : Delta ∈ family)
      (mem : Delta.Mem (pointAt first))
      (tail :
        TaoSection7Case3StoppingTail pointAt family first Delta rest) :
      Lemma79InclusiveStoppingPrefix
        pointAt family ((first, Delta) :: rest)

structure Lemma79BoundedInclusiveTrace
    (pointAt : ℕ -> TaoSection7Point)
    (family : Set TaoSection7Triangle)
    (H : ℕ) (steps : List (ℕ × TaoSection7Triangle)) : Prop where
  trace_prefix : Lemma79InclusiveStoppingPrefix pointAt family steps
  all_stop_lt : ∀ step ∈ steps, step.1 < H
  terminal_empty :
    steps = [] ->
      ∀ t : ℕ, t < H ->
        ¬ TaoSection7Case3TriangleHit pointAt family t
  terminal_last :
    ∀ last : ℕ × TaoSection7Triangle,
      TaoSection7Case3StoppingLast? steps = some last ->
        ∀ t : ℕ, last.1 < t -> t < H ->
          ¬ TaoSection7Case3AfterTriangleHit pointAt family last.2 t

structure Lemma79BoundedStoppingTail
    (pointAt : ℕ -> TaoSection7Point)
    (family : Set TaoSection7Triangle)
    (q : ℕ) (old : TaoSection7Triangle)
    (endTime : ℕ) (steps : List (ℕ × TaoSection7Triangle)) : Prop where
  trace_tail : TaoSection7Case3StoppingTail pointAt family q old steps
  all_stop_lt : ∀ step ∈ steps, step.1 < endTime
  terminal_empty :
    steps = [] ->
      ∀ t : ℕ, q < t -> t < endTime ->
        ¬ TaoSection7Case3AfterTriangleHit pointAt family old t
  terminal_last :
    ∀ last : ℕ × TaoSection7Triangle,
      TaoSection7Case3StoppingLast? steps = some last ->
        ∀ t : ℕ, last.1 < t -> t < endTime ->
          ¬ TaoSection7Case3AfterTriangleHit pointAt family last.2 t

private noncomputable def lemma79TriangleOfHit
    {pointAt : ℕ -> TaoSection7Point}
    {family : Set TaoSection7Triangle} {t : ℕ}
    (h : TaoSection7Case3TriangleHit pointAt family t) :
    TaoSection7Triangle :=
  Classical.choose h

private theorem lemma79TriangleOfHit_mem_family
    {pointAt : ℕ -> TaoSection7Point}
    {family : Set TaoSection7Triangle} {t : ℕ}
    (h : TaoSection7Case3TriangleHit pointAt family t) :
    lemma79TriangleOfHit h ∈ family :=
  (Classical.choose_spec h).1

private theorem lemma79TriangleOfHit_mem
    {pointAt : ℕ -> TaoSection7Point}
    {family : Set TaoSection7Triangle} {t : ℕ}
    (h : TaoSection7Case3TriangleHit pointAt family t) :
    (lemma79TriangleOfHit h).Mem (pointAt t) :=
  (Classical.choose_spec h).2

private noncomputable def lemma79TriangleOfAfterHit
    {pointAt : ℕ -> TaoSection7Point}
    {family : Set TaoSection7Triangle}
    {old : TaoSection7Triangle} {t : ℕ}
    (h : TaoSection7Case3AfterTriangleHit pointAt family old t) :
    TaoSection7Triangle :=
  Classical.choose (taoSection7Case3_afterTriangleHit_new_triangle h)

private theorem lemma79TriangleOfAfterHit_spec
    {pointAt : ℕ -> TaoSection7Point}
    {family : Set TaoSection7Triangle}
    {old : TaoSection7Triangle} {t : ℕ}
    (h : TaoSection7Case3AfterTriangleHit pointAt family old t) :
    lemma79TriangleOfAfterHit h ∈ family ∧
      (lemma79TriangleOfAfterHit h).Mem (pointAt t) ∧
      lemma79TriangleOfAfterHit h ≠ old :=
  Classical.choose_spec (taoSection7Case3_afterTriangleHit_new_triangle h)

private noncomputable def lemma79BoundedTailScan
    (pointAt : ℕ -> TaoSection7Point)
    (family : Set TaoSection7Triangle) :
    (q : ℕ) -> (old : TaoSection7Triangle) ->
      (start count : ℕ) -> List (ℕ × TaoSection7Triangle)
  | _q, _old, _start, 0 => []
  | q, old, start, count + 1 =>
      if h : TaoSection7Case3AfterTriangleHit pointAt family old start then
        let Delta := lemma79TriangleOfAfterHit h
        (start, Delta) ::
          lemma79BoundedTailScan pointAt family
            start Delta (start + 1) count
      else
        lemma79BoundedTailScan pointAt family q old (start + 1) count

private noncomputable def lemma79BoundedInitialScan
    (pointAt : ℕ -> TaoSection7Point)
    (family : Set TaoSection7Triangle) :
    (start count : ℕ) -> List (ℕ × TaoSection7Triangle)
  | _start, 0 => []
  | start, count + 1 =>
      if h : TaoSection7Case3TriangleHit pointAt family start then
        let Delta := lemma79TriangleOfHit h
        (start, Delta) ::
          lemma79BoundedTailScan pointAt family
            start Delta (start + 1) count
      else
        lemma79BoundedInitialScan pointAt family (start + 1) count

private theorem lemma79BoundedTailScan_congr_of_eq_on_range
    {pointAt pointAt' : ℕ -> TaoSection7Point}
    {family : Set TaoSection7Triangle}
    {q start count : ℕ} {old : TaoSection7Triangle}
    (hpair : TaoSection7TriangleFamilyPairwiseDisjoint family)
    (hpoint :
      ∀ t : ℕ, start ≤ t -> t < start + count ->
        pointAt t = pointAt' t) :
    lemma79BoundedTailScan pointAt family q old start count =
      lemma79BoundedTailScan pointAt' family q old start count := by
  classical
  induction count generalizing q old start with
  | zero => rfl
  | succ count ih =>
      have hstart_eq : pointAt start = pointAt' start :=
        hpoint start le_rfl (by omega)
      by_cases hhit :
          TaoSection7Case3AfterTriangleHit pointAt family old start
      · have hhit' :
            TaoSection7Case3AfterTriangleHit pointAt' family old start := by
          simpa [TaoSection7Case3AfterTriangleHit, hstart_eq] using hhit
        have hDelta := lemma79TriangleOfAfterHit_spec hhit
        have hDelta' := lemma79TriangleOfAfterHit_spec hhit'
        have hDelta_eq :
            lemma79TriangleOfAfterHit hhit =
              lemma79TriangleOfAfterHit hhit' :=
          taoSection7Triangle_eq_of_familyPairwiseDisjoint_mem
            hpair hDelta.1 hDelta'.1 hDelta.2.1
              (by simpa [hstart_eq] using hDelta'.2.1)
        simp only [lemma79BoundedTailScan, dite_eq_left hhit, dite_eq_left hhit']
        rw [hDelta_eq]
        apply congrArg
          (fun tail => (start, lemma79TriangleOfAfterHit hhit') :: tail)
        exact
          ih (q := start) (old := lemma79TriangleOfAfterHit hhit')
            (start := start + 1)
            (by
              intro t hle hlt
              exact hpoint t (by omega) (by omega))
      · have hhit' :
            ¬ TaoSection7Case3AfterTriangleHit pointAt' family old start := by
          intro hhit'
          apply hhit
          simpa [TaoSection7Case3AfterTriangleHit, hstart_eq] using hhit'
        simp only [lemma79BoundedTailScan, dite_eq_right hhit, dite_eq_right hhit']
        exact ih (q := q) (old := old) (start := start + 1)
          (by
            intro t hle hlt
            exact hpoint t (by omega) (by omega))

private theorem lemma79BoundedInitialScan_congr_of_eq_on_range
    {pointAt pointAt' : ℕ -> TaoSection7Point}
    {family : Set TaoSection7Triangle}
    {start count : ℕ}
    (hpair : TaoSection7TriangleFamilyPairwiseDisjoint family)
    (hpoint :
      ∀ t : ℕ, start ≤ t -> t < start + count ->
        pointAt t = pointAt' t) :
    lemma79BoundedInitialScan pointAt family start count =
      lemma79BoundedInitialScan pointAt' family start count := by
  classical
  induction count generalizing start with
  | zero => rfl
  | succ count ih =>
      have hstart_eq : pointAt start = pointAt' start :=
        hpoint start le_rfl (by omega)
      by_cases hhit : TaoSection7Case3TriangleHit pointAt family start
      · have hhit' : TaoSection7Case3TriangleHit pointAt' family start := by
          simpa [TaoSection7Case3TriangleHit, hstart_eq] using hhit
        have hDelta := Classical.choose_spec hhit
        have hDelta' := Classical.choose_spec hhit'
        have hDelta_eq : lemma79TriangleOfHit hhit = lemma79TriangleOfHit hhit' :=
          taoSection7Triangle_eq_of_familyPairwiseDisjoint_mem
            hpair hDelta.1 hDelta'.1 hDelta.2
              (by simpa [hstart_eq] using! hDelta'.2)
        simp only [lemma79BoundedInitialScan, dite_eq_left hhit, dite_eq_left hhit']
        rw [hDelta_eq]
        apply congrArg
          (fun tail => (start, lemma79TriangleOfHit hhit') :: tail)
        exact
          lemma79BoundedTailScan_congr_of_eq_on_range
            (q := start) (old := lemma79TriangleOfHit hhit')
            (start := start + 1) (count := count) hpair
            (by
              intro t hle hlt
              exact hpoint t (by omega) (by omega))
      · have hhit' : ¬ TaoSection7Case3TriangleHit pointAt' family start := by
          intro hhit'
          apply hhit
          simpa [TaoSection7Case3TriangleHit, hstart_eq] using hhit'
        simp only [lemma79BoundedInitialScan, dite_eq_right hhit, dite_eq_right hhit']
        exact ih (start := start + 1)
          (by
            intro t hle hlt
            exact hpoint t (by omega) (by omega))

private theorem lemma79BoundedTailScan_spec
    {pointAt : ℕ -> TaoSection7Point}
    {family : Set TaoSection7Triangle}
    {q start count : ℕ} {old : TaoSection7Triangle}
    (hstart : q < start)
    (hno :
      ∀ t : ℕ, q < t -> t < start ->
        ¬ TaoSection7Case3AfterTriangleHit pointAt family old t) :
    Lemma79BoundedStoppingTail pointAt family q old (start + count)
      (lemma79BoundedTailScan pointAt family q old start count) := by
  classical
  induction count generalizing q old start with
  | zero =>
      refine
        { trace_tail := TaoSection7Case3StoppingTail.nil q old
          all_stop_lt := ?_
          terminal_empty := ?_
          terminal_last := ?_ }
      · intro step hmem
        simp [lemma79BoundedTailScan] at hmem
      · intro _ t hqt ht
        simpa using hno t hqt ht
      · intro last hlast
        simp [lemma79BoundedTailScan, TaoSection7Case3StoppingLast?] at hlast
  | succ count ih =>
      rw [lemma79BoundedTailScan]
      split
      next hhit =>
        let Delta := lemma79TriangleOfAfterHit hhit
        have hDelta := lemma79TriangleOfAfterHit_spec hhit
        have hstep :
            TaoSection7Case3StoppingTransition
              pointAt family q old start Delta :=
          { first_after_exit := ⟨hstart, hhit, hno⟩
            new_mem_family := hDelta.1
            new_mem := hDelta.2.1
            new_ne_old := hDelta.2.2 }
        have htail := ih (q := start) (old := Delta)
          (start := start + 1) (Nat.lt_succ_self start)
          (by
            intro t hst ht
            omega)
        refine
          { trace_tail := TaoSection7Case3StoppingTail.cons hstep htail.trace_tail
            all_stop_lt := ?_
            terminal_empty := ?_
            terminal_last := ?_ }
        · intro step hmem
          simp only [List.mem_cons] at hmem
          rcases hmem with hstep_eq | hmem
          · cases hstep_eq
            omega
          · have := htail.all_stop_lt step hmem
            omega
        · intro hnil
          simp at hnil
        · intro last hlast t hlt htend
          change
            TaoSection7Case3StoppingLast?
                ((start, Delta) ::
                  lemma79BoundedTailScan pointAt family
                    start Delta (start + 1) count) =
              some last at hlast
          cases hrest : lemma79BoundedTailScan pointAt family
              start Delta (start + 1) count with
          | nil =>
              rw [hrest] at htail hlast
              simp [TaoSection7Case3StoppingLast?] at hlast
              subst last
              exact htail.terminal_empty rfl t hlt (by omega)
          | cons next rest =>
              rw [hrest] at htail hlast
              exact htail.terminal_last last
                (by
                  simpa [TaoSection7Case3StoppingLast?] using hlast)
                t hlt (by omega)
      next hmiss =>
        have hno' :
            ∀ t : ℕ, q < t -> t < start + 1 ->
              ¬ TaoSection7Case3AfterTriangleHit pointAt family old t := by
          intro t hqt ht
          by_cases hEq : t = start
          · subst t
            exact hmiss
          · exact hno t hqt (by omega)
        have htail := ih (q := q) (old := old)
          (start := start + 1) (by omega) hno'
        refine
          { trace_tail := htail.trace_tail
            all_stop_lt := ?_
            terminal_empty := ?_
            terminal_last := ?_ }
        · intro step hmem
          have := htail.all_stop_lt step hmem
          omega
        · intro hnil t hqt htend
          exact htail.terminal_empty hnil t hqt (by omega)
        · intro last hlast t hlt htend
          exact htail.terminal_last last hlast t hlt (by omega)

private theorem lemma79BoundedInitialScan_spec
    {pointAt : ℕ -> TaoSection7Point}
    {family : Set TaoSection7Triangle}
    {start count : ℕ}
    (hno :
      ∀ t : ℕ, t < start ->
        ¬ TaoSection7Case3TriangleHit pointAt family t) :
    Lemma79BoundedInclusiveTrace pointAt family (start + count)
      (lemma79BoundedInitialScan pointAt family start count) := by
  classical
  induction count generalizing start with
  | zero =>
      refine
        { trace_prefix := Lemma79InclusiveStoppingPrefix.nil
          all_stop_lt := ?_
          terminal_empty := ?_
          terminal_last := ?_ }
      · intro step hmem
        simp [lemma79BoundedInitialScan] at hmem
      · intro _ t ht
        simpa using hno t ht
      · intro last hlast
        simp [lemma79BoundedInitialScan, TaoSection7Case3StoppingLast?] at hlast
  | succ count ih =>
      rw [lemma79BoundedInitialScan]
      split
      next hhit =>
        let Delta := lemma79TriangleOfHit hhit
        have htail := lemma79BoundedTailScan_spec
          (pointAt := pointAt) (family := family)
          (q := start) (old := Delta) (start := start + 1)
          (count := count) (Nat.lt_succ_self start)
          (by
            intro t hst ht
            omega)
        refine
          { trace_prefix := Lemma79InclusiveStoppingPrefix.cons
              ⟨hhit, hno⟩
              (lemma79TriangleOfHit_mem_family hhit)
              (lemma79TriangleOfHit_mem hhit)
              htail.trace_tail
            all_stop_lt := ?_
            terminal_empty := ?_
            terminal_last := ?_ }
        · intro step hmem
          simp only [List.mem_cons] at hmem
          rcases hmem with hstep_eq | hmem
          · cases hstep_eq
            omega
          · have := htail.all_stop_lt step hmem
            omega
        · intro hnil
          simp at hnil
        · intro last hlast t hlt htend
          change
            TaoSection7Case3StoppingLast?
                ((start, Delta) ::
                  lemma79BoundedTailScan pointAt family
                    start Delta (start + 1) count) =
              some last at hlast
          cases hrest : lemma79BoundedTailScan pointAt family
              start Delta (start + 1) count with
          | nil =>
              rw [hrest] at htail hlast
              simp [TaoSection7Case3StoppingLast?] at hlast
              subst last
              exact htail.terminal_empty rfl t hlt (by omega)
          | cons next rest =>
              rw [hrest] at htail hlast
              exact htail.terminal_last last
                (by
                  simpa [TaoSection7Case3StoppingLast?] using hlast)
                t hlt (by omega)
      next hmiss =>
        have hno' :
            ∀ t : ℕ, t < start + 1 ->
              ¬ TaoSection7Case3TriangleHit pointAt family t := by
          intro t ht
          by_cases hEq : t = start
          · subst t
            exact hmiss
          · exact hno t (by omega)
        have htrace := ih (start := start + 1) hno'
        refine
          { trace_prefix := htrace.trace_prefix
            all_stop_lt := ?_
            terminal_empty := ?_
            terminal_last := ?_ }
        · intro step hmem
          have := htrace.all_stop_lt step hmem
          omega
        · intro hnil t ht
          exact htrace.terminal_empty hnil t (by omega)
        · intro last hlast t hlt ht
          exact htrace.terminal_last last hlast t hlt (by omega)

noncomputable def lemma79BoundedInclusiveTraceSteps
    (pointAt : ℕ -> TaoSection7Point)
    (family : Set TaoSection7Triangle)
    (H : ℕ) : List (ℕ × TaoSection7Triangle) :=
  lemma79BoundedInitialScan pointAt family 0 H

theorem lemma79BoundedInclusiveTraceSteps_spec
    (pointAt : ℕ -> TaoSection7Point)
    (family : Set TaoSection7Triangle)
    (H : ℕ) :
    Lemma79BoundedInclusiveTrace pointAt family H
      (lemma79BoundedInclusiveTraceSteps pointAt family H) := by
  simpa [lemma79BoundedInclusiveTraceSteps] using
    lemma79BoundedInitialScan_spec
      (pointAt := pointAt) (family := family)
      (start := 0) (count := H)
      (by
        intro t ht
        omega)

theorem lemma79BoundedInclusiveTraceSteps_congr_of_eq_on_lt
    {pointAt pointAt' : ℕ -> TaoSection7Point}
    {family : Set TaoSection7Triangle} {H : ℕ}
    (hpair : TaoSection7TriangleFamilyPairwiseDisjoint family)
    (hpoint : ∀ t : ℕ, t < H -> pointAt t = pointAt' t) :
    lemma79BoundedInclusiveTraceSteps pointAt family H =
      lemma79BoundedInclusiveTraceSteps pointAt' family H := by
  apply lemma79BoundedInitialScan_congr_of_eq_on_range hpair
  intro t _ht0 htH
  exact hpoint t (by simpa using htH)

def lemma79InclusiveTraceHeadKey
    (pointAt : ℕ -> TaoSection7Point)
    (steps : List (ℕ × TaoSection7Triangle)) :
    Option (ℕ × TaoSection7Point) :=
  steps.head?.map fun step => (step.1, pointAt step.1)

@[simp] theorem lemma79InclusiveTraceHeadKey_nil
    (pointAt : ℕ -> TaoSection7Point) :
    lemma79InclusiveTraceHeadKey pointAt [] = none :=
  rfl

@[simp] theorem lemma79InclusiveTraceHeadKey_cons
    (pointAt : ℕ -> TaoSection7Point)
    (step : ℕ × TaoSection7Triangle)
    (rest : List (ℕ × TaoSection7Triangle)) :
    lemma79InclusiveTraceHeadKey pointAt (step :: rest) =
      some (step.1, pointAt step.1) :=
  rfl

@[simp] theorem lemma79InclusiveTraceHeadKey_eq_none_iff
    (pointAt : ℕ -> TaoSection7Point)
    (steps : List (ℕ × TaoSection7Triangle)) :
    lemma79InclusiveTraceHeadKey pointAt steps = none ↔ steps = [] := by
  cases steps <;> simp

noncomputable def lemma79BoundedInclusiveTraceHeadKey
    (pointAt : ℕ -> TaoSection7Point)
    (family : Set TaoSection7Triangle)
    (H : ℕ) : Option (ℕ × TaoSection7Point) :=
  lemma79InclusiveTraceHeadKey pointAt
    (lemma79BoundedInclusiveTraceSteps pointAt family H)

theorem lemma79FirstTriangleHitFromZero_time_eq
    {pointAt : ℕ -> TaoSection7Point}
    {family : Set TaoSection7Triangle}
    {first first' : ℕ}
    (hfirst : Lemma79FirstTriangleHitFromZero pointAt family first)
    (hfirst' : Lemma79FirstTriangleHitFromZero pointAt family first') :
    first = first' := by
  by_contra hne
  by_cases hlt : first < first'
  · exact hfirst'.2 first hlt hfirst.1
  · have hgt : first' < first := by omega
    exact hfirst.2 first' hgt hfirst'.1

theorem Lemma79FirstTriangleHitFromZero.congr_of_eq_on_lt
    {pointAt pointAt' : ℕ -> TaoSection7Point}
    {family : Set TaoSection7Triangle} {H first : ℕ}
    (hfirst_lt : first < H)
    (hpoint : ∀ t : ℕ, t < H -> pointAt t = pointAt' t)
    (hfirst : Lemma79FirstTriangleHitFromZero pointAt family first) :
    Lemma79FirstTriangleHitFromZero pointAt' family first := by
  constructor
  · rcases hfirst.1 with ⟨Delta, hDelta, hmem⟩
    exact ⟨Delta, hDelta, by
      simpa only [hpoint first hfirst_lt] using hmem⟩
  · intro s hs hhit
    apply hfirst.2 s hs
    rcases hhit with ⟨Delta, hDelta, hmem⟩
    have hsH : s < H := hs.trans hfirst_lt
    exact ⟨Delta, hDelta, by
      simpa only [hpoint s hsH] using hmem⟩

namespace Lemma79InclusiveStoppingPrefix

theorem head_first_hit
    {pointAt : ℕ -> TaoSection7Point}
    {family : Set TaoSection7Triangle}
    {first : ℕ} {Delta : TaoSection7Triangle}
    {rest : List (ℕ × TaoSection7Triangle)}
    (htrace : Lemma79InclusiveStoppingPrefix pointAt family
      ((first, Delta) :: rest)) :
    Lemma79FirstTriangleHitFromZero pointAt family first := by
  cases htrace with
  | cons hfirst _ _ _ => exact hfirst

theorem head_pair_eq_of_pairwiseDisjoint
    {pointAt : ℕ -> TaoSection7Point}
    {family : Set TaoSection7Triangle}
    {first first' : ℕ} {Delta Gamma : TaoSection7Triangle}
    {rest rest' : List (ℕ × TaoSection7Triangle)}
    (hpair : TaoSection7TriangleFamilyPairwiseDisjoint family)
    (htrace : Lemma79InclusiveStoppingPrefix pointAt family
      ((first, Delta) :: rest))
    (htrace' : Lemma79InclusiveStoppingPrefix pointAt family
      ((first', Gamma) :: rest')) :
    (first, Delta) = (first', Gamma) := by
  cases htrace with
  | cons hfirst hDelta hDelta_mem _ =>
      cases htrace' with
      | cons hfirst' hGamma hGamma_mem _ =>
          have htime : first = first' :=
            lemma79FirstTriangleHitFromZero_time_eq hfirst hfirst'
          subst first'
          have htriangle : Delta = Gamma :=
            taoSection7Triangle_eq_of_familyPairwiseDisjoint_mem
              hpair hDelta hGamma hDelta_mem hGamma_mem
          subst Gamma
          rfl

end Lemma79InclusiveStoppingPrefix

namespace Lemma79BoundedStoppingTail

theorem tail
    {pointAt : ℕ -> TaoSection7Point}
    {family : Set TaoSection7Triangle} {H q first : ℕ}
    {old Delta : TaoSection7Triangle}
    {rest : List (ℕ × TaoSection7Triangle)}
    (htrace : Lemma79BoundedStoppingTail pointAt family q old H
      ((first, Delta) :: rest)) :
    Lemma79BoundedStoppingTail pointAt family first Delta H rest := by
  refine
    { trace_tail := TaoSection7Case3StoppingTail.tail htrace.trace_tail
      all_stop_lt := ?_
      terminal_empty := ?_
      terminal_last := ?_ }
  · intro step hmem
    exact htrace.all_stop_lt step (by simp [hmem])
  · intro hnil t hfirst htH
    exact htrace.terminal_last (first, Delta)
      (by simp [hnil, TaoSection7Case3StoppingLast?])
      t hfirst htH
  · intro last hlast t hlast_t htH
    exact htrace.terminal_last last
      (by
        cases rest with
        | nil =>
            simp [TaoSection7Case3StoppingLast?] at hlast
        | cons next rest =>
            simpa [TaoSection7Case3StoppingLast?] using hlast)
      t hlast_t htH

theorem steps_eq_of_pairwiseDisjoint
    {pointAt : ℕ -> TaoSection7Point}
    {family : Set TaoSection7Triangle} {H q : ℕ}
    {old : TaoSection7Triangle}
    {steps steps' : List (ℕ × TaoSection7Triangle)}
    (hpair : TaoSection7TriangleFamilyPairwiseDisjoint family)
    (htrace : Lemma79BoundedStoppingTail pointAt family q old H steps)
    (htrace' : Lemma79BoundedStoppingTail pointAt family q old H steps') :
    steps = steps' := by
  induction steps generalizing q old steps' with
  | nil =>
      cases steps' with
      | nil => rfl
      | cons step' rest' =>
          have hstep' :=
            TaoSection7Case3StoppingTail.head_step htrace'.trace_tail
          have hlt' := htrace'.all_stop_lt step' (by simp)
          exact
            (htrace.terminal_empty rfl step'.1
              hstep'.first_after_exit.1 hlt'
              hstep'.first_after_exit.2.1).elim
  | cons step rest ih =>
      rcases step with ⟨first, Delta⟩
      cases steps' with
      | nil =>
          have hstep :=
            TaoSection7Case3StoppingTail.head_step htrace.trace_tail
          have hlt := htrace.all_stop_lt (first, Delta) (by simp)
          exact
            (htrace'.terminal_empty rfl first
              hstep.first_after_exit.1 hlt
              hstep.first_after_exit.2.1).elim
      | cons step' rest' =>
          rcases step' with ⟨first', Gamma⟩
          have hstep :=
            TaoSection7Case3StoppingTail.head_step htrace.trace_tail
          have hstep' :=
            TaoSection7Case3StoppingTail.head_step htrace'.trace_tail
          have hp : (first, Delta) = (first', Gamma) :=
            TaoSection7Case3StoppingTransition.pair_eq_of_pairwiseDisjoint
              hpair hstep hstep'
          cases hp
          have hrest : rest = rest' :=
            ih (q := first) (old := Delta)
              htrace.tail htrace'.tail
          simp [hrest]

end Lemma79BoundedStoppingTail

theorem Lemma79BoundedInclusiveTrace.toBoundedStoppingTail
    {pointAt : ℕ -> TaoSection7Point}
    {family : Set TaoSection7Triangle} {H first : ℕ}
    {Delta : TaoSection7Triangle}
    {rest : List (ℕ × TaoSection7Triangle)}
    (htrace : Lemma79BoundedInclusiveTrace pointAt family H
      ((first, Delta) :: rest)) :
    Lemma79BoundedStoppingTail pointAt family first Delta H rest := by
  refine
    { trace_tail := ?_
      all_stop_lt := ?_
      terminal_empty := ?_
      terminal_last := ?_ }
  · cases htrace.trace_prefix with
    | cons _ _ _ htail => exact htail
  · intro step hmem
    exact htrace.all_stop_lt step (by simp [hmem])
  · intro hnil t hfirst htH
    exact htrace.terminal_last (first, Delta)
      (by simp [hnil, TaoSection7Case3StoppingLast?])
      t hfirst htH
  · intro last hlast t hlast_t htH
    exact htrace.terminal_last last
      (by
        cases rest with
        | nil =>
            simp [TaoSection7Case3StoppingLast?] at hlast
        | cons next rest =>
            simpa [TaoSection7Case3StoppingLast?] using hlast)
      t hlast_t htH

theorem Lemma79BoundedInclusiveTrace.steps_eq_of_pairwiseDisjoint
    {pointAt : ℕ -> TaoSection7Point}
    {family : Set TaoSection7Triangle} {H : ℕ}
    {steps steps' : List (ℕ × TaoSection7Triangle)}
    (hpair : TaoSection7TriangleFamilyPairwiseDisjoint family)
    (htrace : Lemma79BoundedInclusiveTrace pointAt family H steps)
    (htrace' : Lemma79BoundedInclusiveTrace pointAt family H steps') :
    steps = steps' := by
  cases steps with
  | nil =>
      cases steps' with
      | nil => rfl
      | cons step' rest' =>
          have hfirst' := htrace'.trace_prefix.head_first_hit
          have hlt' := htrace'.all_stop_lt step' (by simp)
          exact (htrace.terminal_empty rfl step'.1 hlt' hfirst'.1).elim
  | cons step rest =>
      rcases step with ⟨first, Delta⟩
      cases steps' with
      | nil =>
          have hfirst := htrace.trace_prefix.head_first_hit
          have hlt := htrace.all_stop_lt (first, Delta) (by simp)
          exact (htrace'.terminal_empty rfl first hlt hfirst.1).elim
      | cons step' rest' =>
          rcases step' with ⟨first', Gamma⟩
          have hhead : (first, Delta) = (first', Gamma) :=
            htrace.trace_prefix.head_pair_eq_of_pairwiseDisjoint
              hpair htrace'.trace_prefix
          cases hhead
          have hrest : rest = rest' :=
            Lemma79BoundedStoppingTail.steps_eq_of_pairwiseDisjoint
              hpair htrace.toBoundedStoppingTail
                htrace'.toBoundedStoppingTail
          simp [hrest]

theorem Lemma79BoundedInclusiveTrace.headKey_some_spec
    {pointAt : ℕ -> TaoSection7Point}
    {family : Set TaoSection7Triangle} {H : ℕ}
    {steps : List (ℕ × TaoSection7Triangle)}
    (htrace : Lemma79BoundedInclusiveTrace pointAt family H steps)
    {key : ℕ × TaoSection7Point}
    (hkey : lemma79InclusiveTraceHeadKey pointAt steps = some key) :
    key.1 < H ∧ key.2 = pointAt key.1 ∧
      Lemma79FirstTriangleHitFromZero pointAt family key.1 := by
  cases steps with
  | nil =>
      simp at hkey
  | cons step rest =>
      have hfirst := htrace.trace_prefix.head_first_hit
      have hlt := htrace.all_stop_lt step (by simp)
      rcases key with ⟨t, p⟩
      simp only [lemma79InclusiveTraceHeadKey_cons,
        Option.some.injEq, Prod.mk.injEq] at hkey
      rcases hkey with ⟨rfl, rfl⟩
      exact ⟨hlt, rfl, hfirst⟩

theorem lemma79BoundedInclusiveTraceHeadKey_some_spec
    {pointAt : ℕ -> TaoSection7Point}
    {family : Set TaoSection7Triangle} {H : ℕ}
    {key : ℕ × TaoSection7Point}
    (hkey : lemma79BoundedInclusiveTraceHeadKey pointAt family H = some key) :
    key.1 < H ∧ key.2 = pointAt key.1 ∧
      Lemma79FirstTriangleHitFromZero pointAt family key.1 := by
  exact
    (lemma79BoundedInclusiveTraceSteps_spec pointAt family H).headKey_some_spec
      (by
        simpa [lemma79BoundedInclusiveTraceHeadKey] using hkey)

theorem lemma79BoundedInclusiveTraceHeadKey_eq_some_of_first_hit
    {pointAt : ℕ -> TaoSection7Point}
    {family : Set TaoSection7Triangle} {H first : ℕ}
    (hfirst_lt : first < H)
    (hfirst : Lemma79FirstTriangleHitFromZero pointAt family first) :
    lemma79BoundedInclusiveTraceHeadKey pointAt family H =
      some (first, pointAt first) := by
  let steps := lemma79BoundedInclusiveTraceSteps pointAt family H
  have htrace := lemma79BoundedInclusiveTraceSteps_spec pointAt family H
  change Lemma79BoundedInclusiveTrace pointAt family H steps at htrace
  cases hsteps : steps with
  | nil =>
      rw [hsteps] at htrace
      exact (htrace.terminal_empty rfl first hfirst_lt hfirst.1).elim
  | cons step rest =>
      rw [hsteps] at htrace
      have hhead := htrace.trace_prefix.head_first_hit
      have htime : step.1 = first :=
        lemma79FirstTriangleHitFromZero_time_eq hhead hfirst
      simp [lemma79BoundedInclusiveTraceHeadKey,
        lemma79InclusiveTraceHeadKey, steps, hsteps, htime]

theorem lemma79BoundedInclusiveTraceHeadKey_congr
    {pointAt pointAt' : ℕ -> TaoSection7Point}
    {family : Set TaoSection7Triangle} {H : ℕ}
    (hpoint : ∀ t : ℕ, t < H -> pointAt t = pointAt' t) :
    lemma79BoundedInclusiveTraceHeadKey pointAt family H =
      lemma79BoundedInclusiveTraceHeadKey pointAt' family H := by
  let steps := lemma79BoundedInclusiveTraceSteps pointAt family H
  let steps' := lemma79BoundedInclusiveTraceSteps pointAt' family H
  have htrace := lemma79BoundedInclusiveTraceSteps_spec pointAt family H
  have htrace' := lemma79BoundedInclusiveTraceSteps_spec pointAt' family H
  change Lemma79BoundedInclusiveTrace pointAt family H steps at htrace
  change Lemma79BoundedInclusiveTrace pointAt' family H steps' at htrace'
  change lemma79InclusiveTraceHeadKey pointAt steps =
    lemma79InclusiveTraceHeadKey pointAt' steps'
  cases hsteps : steps with
  | nil =>
      rw [hsteps] at htrace
      cases hsteps' : steps' with
      | nil => simp
      | cons step' rest' =>
          rw [hsteps'] at htrace'
          have hfirst' := htrace'.trace_prefix.head_first_hit
          have hlt' := htrace'.all_stop_lt step' (by simp)
          have hfirst :
              Lemma79FirstTriangleHitFromZero pointAt family step'.1 :=
            hfirst'.congr_of_eq_on_lt hlt'
              (fun t ht => (hpoint t ht).symm)
          exact (htrace.terminal_empty rfl step'.1 hlt' hfirst.1).elim
  | cons step rest =>
      rw [hsteps] at htrace
      cases hsteps' : steps' with
      | nil =>
          rw [hsteps'] at htrace'
          have hfirst := htrace.trace_prefix.head_first_hit
          have hlt := htrace.all_stop_lt step (by simp)
          have hfirst' :
              Lemma79FirstTriangleHitFromZero pointAt' family step.1 :=
            hfirst.congr_of_eq_on_lt hlt hpoint
          exact (htrace'.terminal_empty rfl step.1 hlt hfirst'.1).elim
      | cons step' rest' =>
          rw [hsteps'] at htrace'
          have hfirst := htrace.trace_prefix.head_first_hit
          have hfirst' := htrace'.trace_prefix.head_first_hit
          have hlt := htrace.all_stop_lt step (by simp)
          have hlt' := htrace'.all_stop_lt step' (by simp)
          have hfirst'_at_pointAt :
              Lemma79FirstTriangleHitFromZero pointAt family step'.1 :=
            hfirst'.congr_of_eq_on_lt hlt'
              (fun t ht => (hpoint t ht).symm)
          have htime : step.1 = step'.1 :=
            lemma79FirstTriangleHitFromZero_time_eq hfirst hfirst'_at_pointAt
          have hpoint_eq : pointAt step.1 = pointAt' step'.1 := by
            rw [← htime]
            exact hpoint step.1 hlt
          simp only [lemma79InclusiveTraceHeadKey_cons,
            Option.some.injEq, Prod.mk.injEq]
          exact ⟨htime, hpoint_eq⟩

end Lemma79TailExpectation

end TaoSection7Case3SourceStoppingRun

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.Lemma79CutoffLocality
section
namespace Erdos1135

namespace Tao

noncomputable section

namespace TaoSection7Case3SourceStoppingRun

namespace Lemma79TailExpectation

def lemma79HoldPathPointAt
    (start : TaoSection7RenewalPoint)
    (full : List TaoSection7RenewalPoint)
    (q : ℕ) : TaoSection7Point :=
  (taoSection7RenewalPathPoint start full q).toPoint

theorem lemma79HoldPathPoint_j_gt_cutoff
    {start : TaoSection7RenewalPoint}
    {full : List TaoSection7RenewalPoint} {C q : ℕ}
    (hlen : C ≤ full.length) (hCq : C ≤ q) :
    C < ((taoSection7RenewalPathPoint start full q).j : ℕ) := by
  by_cases hq : q ≤ full.length
  · have hdelta :=
      TaoSection7Lemma77.lemma77HoldPrefixHorizontalDelta_ge_steps hq
    rw [TaoSection7Lemma77.lemma77RenewalPathPoint_j_eq_start_add_horizontalDelta]
    have hstart : 0 < (start.j : ℕ) := start.j.2
    omega
  · have hlen_q : full.length ≤ q := by omega
    have hdelta :=
      TaoSection7Lemma77.lemma77HoldPrefixHorizontalDelta_ge_steps
        (q := full.length) (full := full) le_rfl
    have hend :
        C < ((taoSection7RenewalPathPoint start full full.length).j : ℕ) := by
      rw [TaoSection7Lemma77.lemma77RenewalPathPoint_j_eq_start_add_horizontalDelta]
      have hstart : 0 < (start.j : ℕ) := start.j.2
      omega
    have hclamp :
        taoSection7RenewalPathPoint start full full.length =
          taoSection7RenewalPathPoint start full q := by
      have h := taoSection7RenewalPathPoint_drop_add
        start full full.length (q - full.length)
      simpa [Nat.add_sub_of_le hlen_q] using h
    rwa [← hclamp]

theorem lemma79HoldPath_noTriangleHit_ge_cutoff
    {n C : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    {family : Set TaoSection7Triangle}
    {start : TaoSection7RenewalPoint}
    {full : List TaoSection7RenewalPoint}
    (hcover :
      TaoSection7TriangleFamilyCoverBlack
        (taoSection7SourceBlackInDomain n xi epsilon C) family)
    (hlen : C ≤ full.length) :
    ∀ q : ℕ, C ≤ q ->
      ¬ TaoSection7Case3TriangleHit
        (lemma79HoldPathPointAt start full) family q := by
  intro q hCq hhit
  have hblack :
      taoSection7SourceBlackInDomain n xi epsilon C
        (lemma79HoldPathPointAt start full q) :=
    (hcover _).mpr hhit
  have hdomain := taoSection7SourceBlackInDomain_domain hblack
  have hgt := lemma79HoldPathPoint_j_gt_cutoff
    (start := start) (full := full) hlen hCq
  have hle :
      ((taoSection7RenewalPathPoint start full q).j : ℕ) ≤ C := by
    simpa [lemma79HoldPathPointAt] using hdomain
  omega

theorem lemma79BoundedInclusiveTrace_complete_of_noHit_ge
    {pointAt : ℕ -> TaoSection7Point}
    {family : Set TaoSection7Triangle} {H : ℕ}
    {steps : List (ℕ × TaoSection7Triangle)}
    (htrace : Lemma79BoundedInclusiveTrace pointAt family H steps)
    (hno :
      ∀ q : ℕ, H ≤ q ->
        ¬ TaoSection7Case3TriangleHit pointAt family q) :
    (steps = [] ->
      ∀ q : ℕ, ¬ TaoSection7Case3TriangleHit pointAt family q) ∧
    (∀ last : ℕ × TaoSection7Triangle,
      TaoSection7Case3StoppingLast? steps = some last ->
        ∀ q : ℕ, last.1 < q ->
          ¬ TaoSection7Case3AfterTriangleHit pointAt family last.2 q) := by
  constructor
  · intro hnil q
    by_cases hq : q < H
    · exact htrace.terminal_empty hnil q hq
    · exact hno q (by omega)
  · intro last hlast q hlast_q
    by_cases hq : q < H
    · exact htrace.terminal_last last hlast q hlast_q hq
    · intro hafter
      exact hno q (by omega) hafter.2

theorem lemma79HoldPathPointAt_take_eq_of_le
    (start : TaoSection7RenewalPoint)
    (full : List TaoSection7RenewalPoint)
    {q C : ℕ} (hq : q ≤ C) :
    lemma79HoldPathPointAt start (full.take C) q =
      lemma79HoldPathPointAt start full q := by
  apply congrArg TaoSection7RenewalPoint.toPoint
  exact TaoSection7Lemma710.renewalPathPoint_take_eq_of_le
    start full q C hq

theorem lemma79HoldPathInclusiveTraceSteps_take
    {start : TaoSection7RenewalPoint}
    {full : List TaoSection7RenewalPoint}
    {family : Set TaoSection7Triangle} {C : ℕ}
    (hpair : TaoSection7TriangleFamilyPairwiseDisjoint family) :
    lemma79BoundedInclusiveTraceSteps
        (lemma79HoldPathPointAt start full) family C =
      lemma79BoundedInclusiveTraceSteps
        (lemma79HoldPathPointAt start (full.take C)) family C := by
  apply lemma79BoundedInclusiveTraceSteps_congr_of_eq_on_lt hpair
  intro q hq
  exact (lemma79HoldPathPointAt_take_eq_of_le start full
    (Nat.le_of_lt hq)).symm

theorem lemma79HoldPathInclusiveTraceHeadKey_take
    {start : TaoSection7RenewalPoint}
    {full : List TaoSection7RenewalPoint}
    {family : Set TaoSection7Triangle} {C : ℕ} :
    lemma79BoundedInclusiveTraceHeadKey
        (lemma79HoldPathPointAt start full) family C =
      lemma79BoundedInclusiveTraceHeadKey
        (lemma79HoldPathPointAt start (full.take C)) family C := by
  apply lemma79BoundedInclusiveTraceHeadKey_congr
  intro q hq
  exact (lemma79HoldPathPointAt_take_eq_of_le start full
    (Nat.le_of_lt hq)).symm

end Lemma79TailExpectation

end TaoSection7Case3SourceStoppingRun

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.Lemma79CutoffStatistic
section
namespace Erdos1135

namespace Tao

noncomputable section

namespace TaoSection7Case3SourceStoppingRun

namespace Lemma79TailExpectation

local instance (p : Prop) : Decidable p := Classical.propDecidable p

noncomputable def lemma79CutoffTrace
    (pointAt : ℕ -> TaoSection7Point)
    (family : Set TaoSection7Triangle) (C : ℕ) :
    List (ℕ × TaoSection7Triangle) :=
  lemma79BoundedInclusiveTraceSteps pointAt family C

theorem lemma79CutoffTrace_spec
    (pointAt : ℕ -> TaoSection7Point)
    (family : Set TaoSection7Triangle) (C : ℕ) :
    Lemma79BoundedInclusiveTrace pointAt family C
      (lemma79CutoffTrace pointAt family C) := by
  simpa [lemma79CutoffTrace] using
    lemma79BoundedInclusiveTraceSteps_spec pointAt family C

noncomputable def lemma79CutoffWhiteCount
    (pointAt : ℕ -> TaoSection7Point)
    (n : ℕ) (xi : ZMod (3 ^ n)) (epsilon : ℝ)
    (C t : ℕ) : ℕ :=
  (Finset.Icc 1 t).sum fun q =>
    if taoSection7SourceWhiteWCutoff n xi epsilon C
        ((pointAt q).j : ℕ) (pointAt q).l then 1 else 0

noncomputable def lemma79CutoffTailMoment
    (pointAt : ℕ -> TaoSection7Point)
    (family : Set TaoSection7Triangle)
    (n : ℕ) (xi : ZMod (3 ^ n)) (epsilon : ℝ)
    (C R : ℕ) : ℝ :=
  match tR? (lemma79CutoffTrace pointAt family C) R with
  | none => 0
  | some t =>
      Real.exp
        (-(lemma79CutoffWhiteCount pointAt n xi epsilon C t : ℝ) +
          epsilon * (R : ℝ))

@[simp] theorem lemma79CutoffTailMoment_zero
    (pointAt : ℕ -> TaoSection7Point)
    (family : Set TaoSection7Triangle)
    (n : ℕ) (xi : ZMod (3 ^ n)) (epsilon : ℝ) (C : ℕ) :
    lemma79CutoffTailMoment pointAt family n xi epsilon C 0 = 0 := by
  unfold lemma79CutoffTailMoment
  cases lemma79CutoffTrace pointAt family C <;> rfl

theorem lemma79CutoffTailMoment_eq_exp_of_tR?
    {pointAt : ℕ -> TaoSection7Point}
    {family : Set TaoSection7Triangle}
    {n C R t : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (ht : tR? (lemma79CutoffTrace pointAt family C) R = some t) :
    lemma79CutoffTailMoment pointAt family n xi epsilon C R =
      Real.exp
        (-(lemma79CutoffWhiteCount pointAt n xi epsilon C t : ℝ) +
          epsilon * (R : ℝ)) := by
  simp [lemma79CutoffTailMoment, ht]

theorem lemma79CutoffTailMoment_eq_zero_of_r_lt
    {pointAt : ℕ -> TaoSection7Point}
    {family : Set TaoSection7Triangle}
    {n C R : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (hlt : r (lemma79CutoffTrace pointAt family C) < R) :
    lemma79CutoffTailMoment pointAt family n xi epsilon C R = 0 := by
  cases ht : tR? (lemma79CutoffTrace pointAt family C) R with
  | none => simp [lemma79CutoffTailMoment, ht]
  | some t =>
      have hle := tR?_some_length_le ht
      have : R ≤ r (lemma79CutoffTrace pointAt family C) := by
        simpa [r] using hle
      omega

theorem lemma79CutoffTrace_tR_lt
    {pointAt : ℕ -> TaoSection7Point}
    {family : Set TaoSection7Triangle} {C R t : ℕ}
    (ht : tR? (lemma79CutoffTrace pointAt family C) R = some t) :
    t < C := by
  have hRpos : 0 < R := tR?_isSome_pos (by rw [ht]; rfl)
  have hRle : HasAtLeast (lemma79CutoffTrace pointAt family C) R := by
    simpa [HasAtLeast, r] using tR?_some_length_le ht
  rcases hasTWithinWindow_of_hasAtLeast_all_ltP
      hRpos hRle (lemma79CutoffTrace_spec pointAt family C).all_stop_lt with
    ⟨t', ht', ht'C⟩
  have htt : t' = t := Option.some.inj (ht'.symm.trans ht)
  subst t'
  exact ht'C

theorem lemma79CutoffWhiteCount_congr
    {pointAt pointAt' : ℕ -> TaoSection7Point}
    {n C t : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (hpoint : ∀ q : ℕ, q ≤ t -> pointAt q = pointAt' q) :
    lemma79CutoffWhiteCount pointAt n xi epsilon C t =
      lemma79CutoffWhiteCount pointAt' n xi epsilon C t := by
  unfold lemma79CutoffWhiteCount
  apply Finset.sum_congr rfl
  intro q hq
  rw [hpoint q (Finset.mem_Icc.mp hq).2]

theorem lemma79CutoffTailMoment_congr_of_trace_eq
    {pointAt pointAt' : ℕ -> TaoSection7Point}
    {family : Set TaoSection7Triangle}
    {n C R : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (htrace : lemma79CutoffTrace pointAt family C =
      lemma79CutoffTrace pointAt' family C)
    (hpoint :
      ∀ t : ℕ,
        tR? (lemma79CutoffTrace pointAt family C) R = some t ->
          ∀ q : ℕ, q ≤ t -> pointAt q = pointAt' q) :
    lemma79CutoffTailMoment pointAt family n xi epsilon C R =
      lemma79CutoffTailMoment pointAt' family n xi epsilon C R := by
  unfold lemma79CutoffTailMoment
  rw [← htrace]
  cases ht : tR? (lemma79CutoffTrace pointAt family C) R with
  | none => rfl
  | some t =>
      have hcount := lemma79CutoffWhiteCount_congr
        (n := n) (xi := xi) (epsilon := epsilon) (C := C)
        (hpoint := hpoint t ht)
      simp [hcount]

theorem lemma79HoldPathCutoffTrace_take
    {start : TaoSection7RenewalPoint}
    {full : List TaoSection7RenewalPoint}
    {family : Set TaoSection7Triangle} {C : ℕ}
    (hpair : TaoSection7TriangleFamilyPairwiseDisjoint family) :
    lemma79CutoffTrace (lemma79HoldPathPointAt start full) family C =
      lemma79CutoffTrace
        (lemma79HoldPathPointAt start (full.take C)) family C := by
  exact lemma79HoldPathInclusiveTraceSteps_take hpair

theorem lemma79HoldPathCutoffTailMoment_take
    {n C R : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    {start : TaoSection7RenewalPoint}
    {full : List TaoSection7RenewalPoint}
    {family : Set TaoSection7Triangle}
    (hpair : TaoSection7TriangleFamilyPairwiseDisjoint family) :
    lemma79CutoffTailMoment
        (lemma79HoldPathPointAt start full)
        family n xi epsilon C R =
      lemma79CutoffTailMoment
        (lemma79HoldPathPointAt start (full.take C))
        family n xi epsilon C R := by
  apply lemma79CutoffTailMoment_congr_of_trace_eq
    (lemma79HoldPathCutoffTrace_take hpair)
  intro t ht q hq
  have htC : t < C := lemma79CutoffTrace_tR_lt ht
  exact
    (lemma79HoldPathPointAt_take_eq_of_le start full (by omega)).symm

end Lemma79TailExpectation

end TaoSection7Case3SourceStoppingRun

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.Lemma79CanonicalTraceProjection
section
namespace Erdos1135

namespace Tao

noncomputable section

namespace TaoSection7Case3SourceStoppingRun

namespace Lemma79TailExpectation

theorem Lemma79BoundedStoppingTail.toBoundedStoppingTail_of_append
    {pointAt : ℕ -> TaoSection7Point}
    {family : Set TaoSection7Triangle}
    {H q t : ℕ} {old Delta : TaoSection7Triangle}
    {before after : List (ℕ × TaoSection7Triangle)}
    (htrace : Lemma79BoundedStoppingTail pointAt family q old H
      (before ++ (t, Delta) :: after)) :
    Lemma79BoundedStoppingTail pointAt family t Delta H after := by
  induction before generalizing q old with
  | nil =>
      simpa using htrace.tail
  | cons step before ih =>
      rcases step with ⟨first, Gamma⟩
      exact ih htrace.tail

theorem Lemma79BoundedInclusiveTrace.toBoundedStoppingTail_of_append
    {pointAt : ℕ -> TaoSection7Point}
    {family : Set TaoSection7Triangle}
    {H t : ℕ} {Delta : TaoSection7Triangle}
    {before after : List (ℕ × TaoSection7Triangle)}
    (htrace : Lemma79BoundedInclusiveTrace pointAt family H
      (before ++ (t, Delta) :: after)) :
    Lemma79BoundedStoppingTail pointAt family t Delta H after := by
  cases before with
  | nil =>
      simpa using htrace.toBoundedStoppingTail
  | cons step before =>
      rcases step with ⟨first, Gamma⟩
      exact htrace.toBoundedStoppingTail.toBoundedStoppingTail_of_append

theorem lemma79CutoffTrace_exists_first_le_of_hit
    {pointAt : ℕ -> TaoSection7Point}
    {family : Set TaoSection7Triangle}
    {C q : ℕ}
    (hqC : q < C)
    (hhit : TaoSection7Case3TriangleHit pointAt family q) :
    ∃ t Delta rest,
      lemma79CutoffTrace pointAt family C = (t, Delta) :: rest ∧
      t ≤ q ∧
      Lemma79FirstTriangleHitFromZero pointAt family t ∧
      Delta ∈ family ∧ Delta.Mem (pointAt t) := by
  have htrace := lemma79CutoffTrace_spec pointAt family C
  cases hsteps : lemma79CutoffTrace pointAt family C with
  | nil =>
      rw [hsteps] at htrace
      exact (htrace.terminal_empty rfl q hqC hhit).elim
  | cons step rest =>
      rcases step with ⟨t, Delta⟩
      rw [hsteps] at htrace
      have hfirst := htrace.trace_prefix.head_first_hit
      have htq : t ≤ q := by
        by_contra hnot
        exact hfirst.2 q (Nat.lt_of_not_ge hnot) hhit
      cases htrace.trace_prefix with
      | cons hfirst hDelta hmem _ =>
          exact ⟨t, Delta, rest, rfl, htq, hfirst, hDelta, hmem⟩

theorem lemma79CutoffTrace_next_of_decomp_of_afterTriangleHit
    {pointAt : ℕ -> TaoSection7Point}
    {family : Set TaoSection7Triangle}
    {C t p : ℕ} {Delta : TaoSection7Triangle}
    {before after : List (ℕ × TaoSection7Triangle)}
    (hdecomp :
      lemma79CutoffTrace pointAt family C =
        before ++ (t, Delta) :: after)
    (htp : t < p)
    (hpC : p < C)
    (hhit : TaoSection7Case3AfterTriangleHit pointAt family Delta p) :
    ∃ tNext Gamma rest,
      lemma79CutoffTrace pointAt family C =
        before ++ (t, Delta) :: (tNext, Gamma) :: rest ∧
      tNext ≤ p ∧
      TaoSection7Case3StoppingTransition
        pointAt family t Delta tNext Gamma := by
  have htrace : Lemma79BoundedInclusiveTrace pointAt family C
      (before ++ (t, Delta) :: after) := by
    rw [← hdecomp]
    exact lemma79CutoffTrace_spec pointAt family C
  have htail := htrace.toBoundedStoppingTail_of_append
  cases hafter : after with
  | nil =>
      rw [hafter] at htail
      exact (htail.terminal_empty rfl p htp hpC hhit).elim
  | cons step rest =>
      rcases step with ⟨tNext, Gamma⟩
      rw [hafter] at htail
      have hstep :=
        TaoSection7Case3StoppingTail.head_step htail.trace_tail
      have hnextP : tNext ≤ p := by
        by_contra hnot
        exact hstep.first_after_exit.2.2 p htp
          (Nat.lt_of_not_ge hnot) hhit
      exact ⟨tNext, Gamma, rest, by simpa [hafter] using hdecomp,
        hnextP, hstep⟩

theorem tR?_append_cons_length_add_one
    (before after : List (ℕ × TaoSection7Triangle))
    (t : ℕ) (Delta : TaoSection7Triangle) :
    tR? (before ++ (t, Delta) :: after) (before.length + 1) = some t := by
  induction before with
  | nil => simp [tR?]
  | cons step before ih =>
      simpa [tR?, Nat.add_assoc] using ih

end Lemma79TailExpectation

end TaoSection7Case3SourceStoppingRun

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.Lemma79CanonicalExitWhite
section
namespace Erdos1135

namespace Tao

noncomputable section

open TaoSection7Lemma77

namespace TaoSection7Case3SourceStoppingRun

namespace Lemma79TailExpectation

theorem lemma79CanonicalLocalizedEndpoint_sourceDomain
    {n : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (hxi : zmodThreePrimitive n xi)
    (hscalar : TaoSection7ClaimStarScalarPacket epsilon)
    {Delta : TaoSection7Triangle}
    (hDelta : Delta ∈ taoSection7CanonicalTriangleFamily hxi hscalar)
    {start : TaoSection7RenewalPoint} {s r B : ℕ} {ell : ℤ}
    (hstart : Delta.Mem start.toPoint)
    (hdepth : Delta.verticalDepth start.toPoint = (s : ℤ))
    (hlocalized : (r, ell) ∈ lemma77CanonicalLocalizedEndpointEvent s B)
    (hsupport : (s : ℤ) < ell)
    (hcollar : taoSection7Case2HorizontalCollar B ^ 2 + (B : ℝ) ^ 2 ≤
      taoSection7TriangleSeparation epsilon ^ 2) :
    taoSection7SourcePointInDomain (n / 2)
      (lemma77RenewalPointOfRelativeEndpoint start (r, ell)).toPoint := by
  let endpoint := lemma77RenewalPointOfRelativeEndpoint start (r, ell)
  rcases taoSection7Case2_exists_topRowWitness hstart hdepth
      hlocalized.1 hsupport hlocalized.2 with
    ⟨w, hw, _hOutside, hdist⟩
  let packet := taoSection7CanonicalFamilyPacket hxi hscalar
  have hwStrip :
      w.jReal ≤ taoSection7TriangleRightBound n epsilon :=
    packet.inStrip hDelta hw
  have hsep0 : 0 ≤ taoSection7TriangleSeparation epsilon :=
    zero_le_one.trans hscalar.separation_one
  have hdistSep :
      endpoint.toPoint.distSq w ≤ taoSection7TriangleSeparation epsilon ^ 2 :=
    hdist.le.trans hcollar
  have hcoord :=
    TaoSection7Point.abs_jReal_sub_le_of_distSq_le_sq
      endpoint.toPoint w hsep0 hdistSep
  have hdiff :
      endpoint.toPoint.jReal - w.jReal ≤
        taoSection7TriangleSeparation epsilon :=
    (le_abs_self _).trans hcoord
  have hhalf :
      endpoint.toPoint.jReal ≤ (n : ℝ) / 2 := by
    unfold taoSection7TriangleRightBound at hwStrip
    linarith
  have hdoubleReal :
      2 * (((endpoint.j : ℕ) : ℝ)) ≤ (n : ℝ) := by
    simpa [TaoSection7Point.jReal, TaoSection7RenewalPoint.toPoint] using
      (show 2 * endpoint.toPoint.jReal ≤ (n : ℝ) by linarith)
  have hdouble : 2 * (endpoint.j : ℕ) ≤ n := by
    exact_mod_cast hdoubleReal
  change (endpoint.j : ℕ) ≤ n / 2
  omega

theorem lemma79CanonicalLocalizedEndpoint_sourceActualW
    {n : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (hxi : zmodThreePrimitive n xi)
    (hscalar : TaoSection7ClaimStarScalarPacket epsilon)
    {Delta : TaoSection7Triangle}
    (hDelta : Delta ∈ taoSection7CanonicalTriangleFamily hxi hscalar)
    {start : TaoSection7RenewalPoint} {s r B : ℕ} {ell : ℤ}
    (hstart : Delta.Mem start.toPoint)
    (hdepth : Delta.verticalDepth start.toPoint = (s : ℤ))
    (hlocalized : (r, ell) ∈ lemma77CanonicalLocalizedEndpointEvent s B)
    (hne : lemma77CanonicalFirstPassageEndpointPMF start s (r, ell) ≠ 0)
    (hcollar : taoSection7Case2HorizontalCollar B ^ 2 + (B : ℝ) ^ 2 ≤
      taoSection7TriangleSeparation epsilon ^ 2) :
    taoSection7SourceActualW n xi epsilon
      (lemma77RenewalPointOfRelativeEndpoint start (r, ell)) := by
  have hsupport :=
    lemma77CanonicalFirstPassageEndpointPMF_nonzero_support hne
  have hDomain := lemma79CanonicalLocalizedEndpoint_sourceDomain
    hxi hscalar hDelta hstart hdepth hlocalized hsupport.2 hcollar
  let hactive := TaoSection7Prop78ActiveCoverData.of_canonical hxi hscalar
  apply taoSection7SourceActualW_of_localizedEndpoint_activeCover
    hactive hDelta hstart hdepth hlocalized hsupport.2 hDomain hcollar

theorem lemma79CanonicalFirstPassage_localizedExitWhite_mass_ge_half
    {n : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (hxi : zmodThreePrimitive n xi)
    (hscalar : TaoSection7ClaimStarScalarPacket epsilon)
    {Delta : TaoSection7Triangle}
    (hDelta : Delta ∈ taoSection7CanonicalTriangleFamily hxi hscalar)
    {start : TaoSection7RenewalPoint} {s B : ℕ}
    (hstart : Delta.Mem start.toPoint)
    (hdepth : Delta.verticalDepth start.toPoint = (s : ℤ))
    (hlocalizedMass :
      (1 / 2 : ℝ) ≤
        ((lemma77CanonicalFirstPassageEndpointPMF start s).toOuterMeasure
          (lemma77CanonicalLocalizedEndpointEvent s B)).toReal)
    (hcollar : taoSection7Case2HorizontalCollar B ^ 2 + (B : ℝ) ^ 2 ≤
      taoSection7TriangleSeparation epsilon ^ 2) :
    (1 / 2 : ℝ) ≤
      ((lemma77CanonicalFirstPassageEndpointPMF start s).toOuterMeasure
        {x | taoSection7SourceActualW n xi epsilon
          (lemma77RenewalPointOfRelativeEndpoint start x)}).toReal := by
  classical
  let p := lemma77CanonicalFirstPassageEndpointPMF start s
  let localized := lemma77CanonicalLocalizedEndpointEvent s B
  let white : Set (ℕ × ℤ) :=
    {x | taoSection7SourceActualW n xi epsilon
      (lemma77RenewalPointOfRelativeEndpoint start x)}
  have hmass :
      p.toOuterMeasure localized ≤ p.toOuterMeasure white := by
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
    apply tsum_le_tsum
    intro x
    by_cases hx : x ∈ localized
    · by_cases hpx : p x = 0
      · simp [Set.indicator, hx, hpx]
      · have hxWhite : x ∈ white := by
          exact lemma79CanonicalLocalizedEndpoint_sourceActualW
            hxi hscalar hDelta hstart hdepth hx hpx hcollar
        simp [Set.indicator, hx, hxWhite]
    · simp [Set.indicator, hx]
  have huniv : p.toOuterMeasure Set.univ = 1 :=
    (p.toOuterMeasure_apply_eq_one_iff Set.univ).2 (Set.subset_univ _)
  have hfinite : p.toOuterMeasure white ≠ ⊤ := by
    apply ne_top_of_le_ne_top ENNReal.one_ne_top
    calc
      p.toOuterMeasure white ≤ p.toOuterMeasure Set.univ :=
        p.toOuterMeasure.mono (Set.subset_univ white)
      _ = 1 := huniv
  have hmassReal :
      (p.toOuterMeasure localized).toReal ≤
        (p.toOuterMeasure white).toReal :=
    ENNReal.toReal_mono hfinite hmass
  exact hlocalizedMass.trans hmassReal

end Lemma79TailExpectation

end TaoSection7Case3SourceStoppingRun

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.Lemma79FirstEntryCylinder
section
namespace Erdos1135

namespace Tao

noncomputable section

namespace TaoSection7Case3SourceStoppingRun

namespace Lemma79TailExpectation

theorem lemma79HoldPath_firstEntryKey_eq_some_iff_take
    {start : TaoSection7RenewalPoint}
    {full : List TaoSection7RenewalPoint}
    {family : Set TaoSection7Triangle}
    {C p : ℕ} {entry : TaoSection7Point}
    (hpC : p < C) :
    lemma79BoundedInclusiveTraceHeadKey
        (lemma79HoldPathPointAt start full) family C =
          some (p, entry) ↔
      lemma79BoundedInclusiveTraceHeadKey
        (lemma79HoldPathPointAt start (full.take p)) family (p + 1) =
          some (p, entry) := by
  have hpath (q : ℕ) (hq : q ≤ p) :
      lemma79HoldPathPointAt start (full.take p) q =
        lemma79HoldPathPointAt start full q :=
    lemma79HoldPathPointAt_take_eq_of_le start full hq
  constructor
  · intro hkey
    have hspec :=
      lemma79BoundedInclusiveTraceHeadKey_some_spec hkey
    have hfirstTake :
        Lemma79FirstTriangleHitFromZero
          (lemma79HoldPathPointAt start (full.take p)) family p :=
      hspec.2.2.congr_of_eq_on_lt (H := p + 1) (by omega)
        (fun q hq => (hpath q (by omega)).symm)
    have hkeyTake :=
      lemma79BoundedInclusiveTraceHeadKey_eq_some_of_first_hit
        (pointAt := lemma79HoldPathPointAt start (full.take p))
        (family := family) (H := p + 1) (first := p)
        (by omega) hfirstTake
    have hentry :
        lemma79HoldPathPointAt start (full.take p) p = entry :=
      (hpath p le_rfl).trans hspec.2.1.symm
    simpa [hentry] using hkeyTake
  · intro hkey
    have hspec :=
      lemma79BoundedInclusiveTraceHeadKey_some_spec hkey
    have hfirstFull :
        Lemma79FirstTriangleHitFromZero
          (lemma79HoldPathPointAt start full) family p :=
      hspec.2.2.congr_of_eq_on_lt (H := p + 1) (by omega)
        (fun q hq => hpath q (by omega))
    have hkeyFull :=
      lemma79BoundedInclusiveTraceHeadKey_eq_some_of_first_hit
        (pointAt := lemma79HoldPathPointAt start full)
        (family := family) (H := C) (first := p)
        hpC hfirstFull
    have hentry :
        lemma79HoldPathPointAt start full p = entry :=
      (hpath p le_rfl).symm.trans hspec.2.1.symm
    simpa [hentry] using hkeyFull

end Lemma79TailExpectation

end TaoSection7Case3SourceStoppingRun

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.Lemma79FirstEntryFiberLaw
section
namespace Erdos1135

namespace Tao

noncomputable section

namespace TaoSection7Case3SourceStoppingRun

namespace Lemma79TailExpectation

noncomputable def lemma79FirstEntryKeyPrefixEvent
    (start : TaoSection7RenewalPoint)
    (family : Set TaoSection7Triangle)
    (p : ℕ) (entry : TaoSection7Point) :
    Set (List TaoSection7RenewalPoint) :=
  {pre |
    lemma79BoundedInclusiveTraceHeadKey
        (lemma79HoldPathPointAt start pre) family (p + 1) =
      some (p, entry)}

theorem lemma79_holdList_map_take_dropTake_eq_of_add_le
    {p N B : ℕ} (hroom : p + N ≤ B) :
    (taoSection7HoldListPMF B).map
        (fun full => (full.take p, (full.drop p).take N)) =
      (taoSection7HoldListPMF p).bind fun pre =>
        (taoSection7HoldListPMF N).map fun tail => (pre, tail) := by
  calc
    (taoSection7HoldListPMF B).map
        (fun full => (full.take p, (full.drop p).take N)) =
      ((taoSection7HoldListPMF B).map
          (fun full => full.take (p + N))).map
        (fun short => (short.take p, short.drop p)) := by
          rw [PMF.map_comp]
          apply congrArg (fun f => (taoSection7HoldListPMF B).map f)
          funext full
          apply Prod.ext
          · simp [Function.comp_apply, List.take_take]
          · exact List.take_drop
    _ = (taoSection7HoldListPMF (p + N)).map
        (fun short => (short.take p, short.drop p)) := by
          rw [taoSection7HoldListPMF_map_take_eq_of_le hroom]
    _ = _ := taoSection7HoldListPMF_map_take_drop_eq p N

theorem lemma79_holdList_firstEntryKey_freshBlockExpectation_of_add_le
    {start : TaoSection7RenewalPoint}
    {family : Set TaoSection7Triangle}
    {C p N B : ℕ} {entry : TaoSection7Point}
    (hpC : p < C) (hroom : p + N ≤ B)
    (future : List TaoSection7RenewalPoint -> ENNReal) :
    lemma79PMFENNExpectation
        (taoSection7HoldListPMF B)
        (fun full =>
          {xs |
            lemma79BoundedInclusiveTraceHeadKey
                (lemma79HoldPathPointAt start xs) family C =
              some (p, entry)}.indicator
            (fun xs => future ((xs.drop p).take N)) full) =
      (taoSection7HoldListPMF p).toOuterMeasure
          (lemma79FirstEntryKeyPrefixEvent start family p entry) *
        lemma79PMFENNExpectation (taoSection7HoldListPMF N) future := by
  classical
  let FullEvent : Set (List TaoSection7RenewalPoint) :=
    {xs |
      lemma79BoundedInclusiveTraceHeadKey
          (lemma79HoldPathPointAt start xs) family C =
        some (p, entry)}
  let PrefixEvent :=
    lemma79FirstEntryKeyPrefixEvent start family p entry
  let split :
      List TaoSection7RenewalPoint ->
        List TaoSection7RenewalPoint × List TaoSection7RenewalPoint :=
    fun full => (full.take p, (full.drop p).take N)
  let prefixWeight : List TaoSection7RenewalPoint -> ENNReal :=
    PrefixEvent.indicator fun _ => 1
  let G :
      List TaoSection7RenewalPoint × List TaoSection7RenewalPoint -> ENNReal :=
    fun pair => prefixWeight pair.1 * future pair.2
  have hfunction :
      (fun full =>
        FullEvent.indicator
          (fun xs => future ((xs.drop p).take N)) full) =
        G ∘ split := by
    funext full
    have hiff :
        full ∈ FullEvent ↔ full.take p ∈ PrefixEvent := by
      simpa [FullEvent, PrefixEvent, lemma79FirstEntryKeyPrefixEvent] using
        (lemma79HoldPath_firstEntryKey_eq_some_iff_take
          (start := start) (full := full) (family := family)
          (C := C) (p := p) (entry := entry) hpC)
    by_cases hfull : full ∈ FullEvent
    · have hpre : full.take p ∈ PrefixEvent := hiff.mp hfull
      simp [G, split, prefixWeight, Set.indicator,
        Function.comp_apply, hfull, hpre]
    · have hpre : full.take p ∉ PrefixEvent :=
        fun h => hfull (hiff.mpr h)
      simp [G, split, prefixWeight, Set.indicator,
        Function.comp_apply, hfull, hpre]
  change lemma79PMFENNExpectation
      (taoSection7HoldListPMF B)
      (fun full =>
        FullEvent.indicator
          (fun xs => future ((xs.drop p).take N)) full) =
    (taoSection7HoldListPMF p).toOuterMeasure PrefixEvent *
      lemma79PMFENNExpectation (taoSection7HoldListPMF N) future
  rw [hfunction]
  calc
    lemma79PMFENNExpectation (taoSection7HoldListPMF B) (G ∘ split) =
        lemma79PMFENNExpectation
          ((taoSection7HoldListPMF B).map split) G :=
      (lemma79PMFENNExpectation_map
        (taoSection7HoldListPMF B) split G).symm
    _ = lemma79PMFENNExpectation
        ((taoSection7HoldListPMF p).bind fun pre =>
          (taoSection7HoldListPMF N).map fun tail => (pre, tail)) G := by
      rw [lemma79_holdList_map_take_dropTake_eq_of_add_le hroom]
    _ = ∑' pre, taoSection7HoldListPMF p pre *
        (prefixWeight pre *
          ∑' tail, taoSection7HoldListPMF N tail * future tail) := by
      simpa [G] using
        (lemma79_pmfENNExpectation_bind_pair_prefix_mul
          (taoSection7HoldListPMF p) (taoSection7HoldListPMF N)
          prefixWeight (fun _ tail => future tail))
    _ = lemma79PMFENNExpectation
        (taoSection7HoldListPMF p)
        (fun pre =>
          prefixWeight pre *
            lemma79PMFENNExpectation
              (taoSection7HoldListPMF N) future) := by
      rfl
    _ = lemma79PMFENNExpectation
          (taoSection7HoldListPMF p) prefixWeight *
        lemma79PMFENNExpectation (taoSection7HoldListPMF N) future :=
      lemma79PMFENNExpectation_mul_const
        (taoSection7HoldListPMF p) prefixWeight
        (lemma79PMFENNExpectation (taoSection7HoldListPMF N) future)
    _ = _ := by
      rw [lemma79PMFENNExpectation_indicator_one_eq_toOuterMeasure]

theorem lemma79_holdList_firstEntryKey_freshBlock_jointMass_of_add_le
    {start : TaoSection7RenewalPoint}
    {family : Set TaoSection7Triangle}
    {C p N B : ℕ} {entry : TaoSection7Point}
    (hpC : p < C) (hroom : p + N ≤ B)
    (TailEvent : Set (List TaoSection7RenewalPoint)) :
    (taoSection7HoldListPMF B).toOuterMeasure
        {full |
          lemma79BoundedInclusiveTraceHeadKey
                (lemma79HoldPathPointAt start full) family C =
              some (p, entry) ∧
            (full.drop p).take N ∈ TailEvent} =
      (taoSection7HoldListPMF p).toOuterMeasure
          (lemma79FirstEntryKeyPrefixEvent start family p entry) *
        (taoSection7HoldListPMF N).toOuterMeasure TailEvent := by
  classical
  let FullEvent : Set (List TaoSection7RenewalPoint) :=
    {xs |
      lemma79BoundedInclusiveTraceHeadKey
          (lemma79HoldPathPointAt start xs) family C =
        some (p, entry)}
  let JointEvent : Set (List TaoSection7RenewalPoint) :=
    {full | full ∈ FullEvent ∧ (full.drop p).take N ∈ TailEvent}
  let tailIndicator : List TaoSection7RenewalPoint -> ENNReal :=
    TailEvent.indicator fun _ => 1
  have hfactor :=
    lemma79_holdList_firstEntryKey_freshBlockExpectation_of_add_le
      (start := start) (family := family) (C := C)
      (p := p) (N := N) (B := B) (entry := entry)
      hpC hroom tailIndicator
  have hleft :
      lemma79PMFENNExpectation
          (taoSection7HoldListPMF B)
          (fun full =>
            FullEvent.indicator
              (fun xs => tailIndicator ((xs.drop p).take N)) full) =
        (taoSection7HoldListPMF B).toOuterMeasure JointEvent := by
    calc
      _ = lemma79PMFENNExpectation
          (taoSection7HoldListPMF B)
          (JointEvent.indicator fun _ => 1) := by
            apply congrArg
              (lemma79PMFENNExpectation (taoSection7HoldListPMF B))
            funext full
            by_cases hfull : full ∈ FullEvent <;>
              by_cases htail : (full.drop p).take N ∈ TailEvent <;>
                simp [JointEvent, tailIndicator,
                  Set.indicator, hfull, htail]
      _ = _ :=
        lemma79PMFENNExpectation_indicator_one_eq_toOuterMeasure
          (taoSection7HoldListPMF B) JointEvent
  have hright :
      lemma79PMFENNExpectation
          (taoSection7HoldListPMF N) tailIndicator =
        (taoSection7HoldListPMF N).toOuterMeasure TailEvent :=
    lemma79PMFENNExpectation_indicator_one_eq_toOuterMeasure
      (taoSection7HoldListPMF N) TailEvent
  change (taoSection7HoldListPMF B).toOuterMeasure JointEvent =
    (taoSection7HoldListPMF p).toOuterMeasure
        (lemma79FirstEntryKeyPrefixEvent start family p entry) *
      (taoSection7HoldListPMF N).toOuterMeasure TailEvent
  rw [← hleft, ← hright]
  simpa [FullEvent, tailIndicator] using hfactor

theorem lemma79_holdList_firstEntryKey_mass_eq_prefixMass_of_add_le
    {start : TaoSection7RenewalPoint}
    {family : Set TaoSection7Triangle}
    {C p N B : ℕ} {entry : TaoSection7Point}
    (hpC : p < C) (hroom : p + N ≤ B) :
    (taoSection7HoldListPMF B).toOuterMeasure
        {full |
          lemma79BoundedInclusiveTraceHeadKey
              (lemma79HoldPathPointAt start full) family C =
            some (p, entry)} =
      (taoSection7HoldListPMF p).toOuterMeasure
        (lemma79FirstEntryKeyPrefixEvent start family p entry) := by
  have h :=
    lemma79_holdList_firstEntryKey_freshBlock_jointMass_of_add_le
      (start := start) (family := family) (C := C)
      (p := p) (N := N) (B := B) (entry := entry)
      hpC hroom Set.univ
  have huniv :
      (taoSection7HoldListPMF N).toOuterMeasure Set.univ = 1 :=
    ((taoSection7HoldListPMF N).toOuterMeasure_apply_eq_one_iff Set.univ).2
      (Set.subset_univ _)
  rw [huniv, mul_one] at h
  simpa using h

end Lemma79TailExpectation

end TaoSection7Case3SourceStoppingRun

end

end Tao

end Erdos1135
end
