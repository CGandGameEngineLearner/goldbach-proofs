import New.Derivatives.Divisibility.Count
import New.Derivatives.Sharpness.NearPairs
import New.Derivatives.Vacuum.Divisibility

/-!
# A lower bound for the divisibility bound by the gain

Fix a prime `p`. The divisibility bound of stage `j` at `p` measures the `p`-divisibility of a lift;
it depends on a set `S` (also written `ev`) of places whose long rows are removed.

This file defines it and bounds it from below by the gain at `p` when `p < x₁` is non-split. Apart
from an error term, only collisions lose; a collision is a pair `(τ, e)` with `0 < e` and
`0 < P.localWeight (primeBelow P.basePlace) e` such that `τ` and `P.partner D.towerExp p e τ` are
`a`-places outside `ev`. In `lowColumns` and `lowBoxes`
a column is a column of a diagram; they count the columns of height below `n_{j+1}` and different
from `1`, and the boxes in them.

## Main definitions and results

* `New.divisibilityBoundOn`, `New.clippedGainOn`, `New.collisionSumOn`: rowwise varying-exit
  divisibility bound, exact clipped gain profile `g_p / m`, and surviving `A`–`A` collision sum
  (R11 §8 eqs. (12)–(13), matching `Count.norm_jet_minorProd_le_of_sourceExits_charges` and
  `ThetaLiftGauge.omega_mem_raises_of_principalLine_pattern` verbatim).
* `New.clippedGainOn_sub_le_divisibilityBoundOn`,
  `New.clippedGainOn_sub_le_divisibilityBoundOn_eq14`: the general rowwise comparison with
  per-edge error `E_{p, j}` (R11 §8 eq. (14)), valid for arbitrary exit sets `exitSet : Φ → Set ℕ`,
  enlarged-diagram defect `H`, and erased-row reserve at arbitrary `e₀` with `p ^ e₀ ≤ x₁`.
* `New.Data.frobDivisibilityBound`: the exact per-place Frobenius-pattern divisibility bound at
  `(p, ιₚ)` of stage `j`, for a set `S` of places.
* `New.Data.le_frobDivisibilityBound`: the lower bound for `frobDivisibilityBound` by the
  reading-level gain `D.gainAtReading p` at `p`, wired directly through
  `New.clippedGainOnWeight_sub_le_divisibilityBoundOnWeight`.

Notions from other files:
* `New.Data.aPlaces`: The `a`-places: the infinite places of `E` in the base row `P.basePlace` whose
  class in `(ℤ/q₁)ˣ` is `1` modulo `q₀`.
* `New.Data.IsExceptional`, `New.Data.ceilLogLifts`: A condition on `p` and `ιₚ`:
  `P.quadChar (primeBelow P.basePlace).asIdeal = -1`, `p ≠ P.d`, `p ≢ ±1` modulo `m`, and the
  first-return step `D.firstReturnStep p = lcm(f(𝔮_ι), o₀)` is odd and at most `𝔯`, the least
  natural number with `m ≤ p^𝔯`.
-/

noncomputable section

namespace New

section RowwiseDivisibilityBound

open Finset Real Nat

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ]

/-- **General weighted rowwise divisibility bound:** generalises `divisibilityBoundOn` to arbitrary
per-place nonnegative exponent weights `wt : Φ → ℕ → ℝ` and `e = 0` deduction weights `w0 : Φ → ℝ`
(matching intrinsic `P.localWeight` profiles). -/
noncomputable def divisibilityBoundOnWeight (p : ℕ) (pr : ℕ → Φ → Φ) (κ : Φ → ℕ → ℕ) (N : ℕ)
    (wt : Φ → ℕ → ℝ) (w0 : Φ → ℝ) (V : Finset Φ) : ℝ :=
  predictedDivisibilityOnWeight p pr (eraseHeightOne κ V) N wt w0 +
    ∑ τ : Φ, (∑' e : ℕ, if 0 < e then wt τ e * (p : ℝ)⁻¹ ^ e else 0) *
      ((boxesAt κ N τ : ℝ) - boxesAt (eraseHeightOne κ V) N τ) -
    diagramDigitSumLoss p κ N

/-- **General weighted rowwise clipped gain profile:** generalises `clippedGainOn` to arbitrary
per-place nonnegative exponent weights `wt : Φ → ℕ → ℝ`. -/
noncomputable def clippedGainOnWeight (p : ℕ) (pr : ℕ → Φ → Φ) (wt : Φ → ℕ → ℝ)
    (A : Finset Φ) (a k : ℝ) (w : Φ → ℝ) : ℝ :=
  (∑ τ ∈ A, ∑' e : ℕ, if 0 < e then wt τ e * (a / p ^ e - w (pr e τ))⁺ else 0) +
    k * (∑ τ : Φ, ∑' e : ℕ, if 0 < e then wt τ e * (w τ / p ^ e - w (pr e τ))⁺ else 0)

open scoped Classical in
/-- **General weighted rowwise surviving `A`–`A` collision sum outside `V`.** -/
noncomputable def collisionSumOnWeight (p : ℕ) (pr : ℕ → Φ → Φ) (wt : Φ → ℕ → ℝ)
    (A : Finset Φ) (a : ℝ) (V : Finset Φ) : ℝ :=
  ∑ τ ∈ A \ V, ∑' e : ℕ, if 0 < e ∧ pr e τ ∈ A \ V then wt τ e * (a / (p : ℝ) ^ e) else 0

open scoped Classical in
/-- **Rowwise varying-exit divisibility bound (R10/R11 §8 eq. (12)).**
Matches the exact exponent produced by `Count.norm_jet_minorProd_le_of_sourceExits_charges` and
`ThetaLiftGauge.omega_mem_raises_of_principalLine_pattern`: the predicted divisibility on
`eraseHeightOne κ V` plus the per-place native rate `γ_τ = vπ * ∑'_{e ∈ exitSet τ, e > 0} p⁻ᵉ`
for each removed box at `τ`, less `card Φ * N ^ 3 * (1 + log_p max (boxes κ N, 1))`. -/
noncomputable def divisibilityBoundOn (p : ℕ) (pr : ℕ → Φ → Φ) (κ : Φ → ℕ → ℕ) (N : ℕ)
    (vπ : ℝ) (exitSet : Φ → Set ℕ) (V : Finset Φ) : ℝ :=
  predictedDivisibilityOn p pr (eraseHeightOne κ V) N vπ exitSet +
    ∑ τ : Φ, (vπ * ∑' e : ℕ, if e ∈ exitSet τ ∧ 0 < e then (p : ℝ)⁻¹ ^ e else 0) *
      ((boxesAt κ N τ : ℝ) - boxesAt (eraseHeightOne κ V) N τ) -
    diagramDigitSumLoss p κ N

open scoped Classical in
/-- **Rowwise exact clipped gain profile `g_p / m` (R11 §8 eq. (13)).**
For arbitrary rowwise exit sets `exitSet : Φ → Set ℕ`, partner map `pr`, valuation scale `vπ`,
`a`-place set `A : Finset Φ`, long-row length `a`, low-column height `k`, and weights `w : Φ → ℝ`. -/
noncomputable def clippedGainOn (p : ℕ) (pr : ℕ → Φ → Φ) (vπ : ℝ) (exitSet : Φ → Set ℕ)
    (A : Finset Φ) (a k : ℝ) (w : Φ → ℝ) : ℝ :=
  vπ * ∑ τ ∈ A, ∑' e : ℕ, (if e ∈ exitSet τ ∧ 0 < e then (a / p ^ e - w (pr e τ))⁺ else 0) +
    k * (vπ * ∑ τ : Φ, ∑' e : ℕ,
      if e ∈ exitSet τ ∧ 0 < e then (w τ / p ^ e - w (pr e τ))⁺ else 0)

open scoped Classical in
/-- **Rowwise surviving `A`–`A` collision sum outside `V` (R11 §8).** -/
noncomputable def collisionSumOn (p : ℕ) (pr : ℕ → Φ → Φ) (exitSet : Φ → Set ℕ)
    (A : Finset Φ) (a : ℝ) (V : Finset Φ) : ℝ :=
  ∑ τ ∈ A \ V, ∑' e : ℕ,
    if e ∈ exitSet τ ∧ 0 < e ∧ pr e τ ∈ A \ V then a / (p : ℝ) ^ e else 0

omit [Fintype Φ] in
private lemma heightOneColumns_eraseHeightOne_eq (κ : Φ → ℕ → ℕ) (N : ℕ) (V : Finset Φ) (τ : Φ) :
    heightOneColumns (eraseHeightOne κ V) N τ = if τ ∈ V then 0 else heightOneColumns κ N τ := by
  by_cases hτ : τ ∈ V <;> simp [heightOneColumns, eraseHeightOne, hτ]

omit [Fintype Φ] in
private lemma lowColumnCount_eraseHeightOne_eq (κ : Φ → ℕ → ℕ) (N : ℕ) (V : Finset Φ) (τ : Φ) :
    lowColumnCount (eraseHeightOne κ V) N τ = lowColumnCount κ N τ :=
  sum_congr rfl fun h _ ↦ by simp +contextual [eraseHeightOne]

omit [Fintype Φ] in
private lemma lowBoxCount_eraseHeightOne_eq (κ : Φ → ℕ → ℕ) (N : ℕ) (V : Finset Φ) (τ : Φ) :
    lowBoxCount (eraseHeightOne κ V) N τ = lowBoxCount κ N τ :=
  sum_congr rfl fun h _ ↦ by simp +contextual [eraseHeightOne]

omit [Fintype Φ] in
private lemma boxesAt_sub_boxesAt_eraseHeightOne (κ : Φ → ℕ → ℕ) (N : ℕ) (V : Finset Φ) (τ : Φ) :
    (boxesAt κ N τ : ℝ) - boxesAt (eraseHeightOne κ V) N τ =
      if τ ∈ V then (heightOneColumns κ N τ : ℝ) else 0 := by
  rw [boxesAt_eq_add, boxesAt_eq_add, heightOneColumns_eraseHeightOne_eq,
    lowBoxCount_eraseHeightOne_eq]
  split_ifs <;> simp

omit [Fintype Φ] [DecidableEq Φ] in
open scoped Classical in
lemma tsum_inv_pow_pos_on_le {p : ℕ} [hp : Fact p.Prime] (Sτ : Set ℕ) :
    (∑' e : ℕ, if e ∈ Sτ ∧ 0 < e then (p : ℝ)⁻¹ ^ e else 0) ≤ 1 / ((p : ℝ) - 1) := by
  have hp1 : (1 : ℝ) < p := mod_cast hp.out.one_lt
  have h_summ_univ : Summable fun e : ℕ ↦ if 0 < e then (p : ℝ)⁻¹ ^ e else 0 := by
    simpa using summable_inv_pow_pos_on p Set.univ
  have h_le : (∑' e : ℕ, if e ∈ Sτ ∧ 0 < e then (p : ℝ)⁻¹ ^ e else 0) ≤
      ∑' e : ℕ, if 0 < e then (p : ℝ)⁻¹ ^ e else 0 := by
    refine (summable_inv_pow_pos_on p Sτ).tsum_le_tsum (fun e ↦ ?_) h_summ_univ
    by_cases h1 : e ∈ Sτ ∧ 0 < e
    · simp [h1]
    · simp only [h1, ite_false]
      split_ifs <;> positivity
  have h_univ : (∑' e : ℕ, if 0 < e then (p : ℝ)⁻¹ ^ e else 0) =
      1 / ((p : ℝ) - 1) := by
    have h_shift : (∑' e : ℕ, if 0 < e then (p : ℝ)⁻¹ ^ e else 0) =
        ∑' e : ℕ, (p : ℝ)⁻¹ * ((p : ℝ)⁻¹ ^ e) := by
      rw [← Nat.succ_injective.tsum_eq (fun e he ↦ by cases e <;> simp_all)]
      exact tsum_congr fun e ↦ by simp [_root_.pow_succ']
    rw [h_shift, tsum_mul_left,
      tsum_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp1)]
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    have hpsub : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp [hp0, hpsub]
  exact h_le.trans_eq h_univ

open scoped Classical in
/-- **General weighted rowwise divisibility comparison:** compares `divisibilityBoundOnWeight`
from below against `clippedGainOnWeight` for arbitrary bounded nonnegative per-place weights
`0 ≤ wt τ e ≤ B` (including intrinsic `P.localWeight` profiles). -/
theorem clippedGainOnWeight_sub_le_divisibilityBoundOnWeight {p : ℕ} [hp : Fact p.Prime]
    {pr : ℕ → Φ → Φ} {κ : Φ → ℕ → ℕ} {N : ℕ}
    {wt : Φ → ℕ → ℝ} {w0 : Φ → ℝ} {B : ℝ}
    (hwt_lo : ∀ τ e, 0 ≤ wt τ e) (hwt_hi : ∀ τ e, wt τ e ≤ B)
    {A V : Finset Φ} {a k x₁ H : ℝ}
    (ha : 0 ≤ a) (hk : 0 ≤ k) (hx₁ : 0 < x₁) (hH : 0 ≤ H)
    {w : Φ → ℝ} (hw_lo : ∀ τ, a / x₁ ≤ w τ) (hw_hi : ∀ τ, w τ ≤ a)
    (h_one : ∀ τ, (heightOneColumns κ N τ : ℝ) = if τ ∈ A then a else 0)
    (hl_lo : ∀ τ, k * w τ ≤ (lowBoxCount κ N τ : ℝ))
    (hl_hi : ∀ τ, (lowBoxCount κ N τ : ℝ) ≤ k * w τ + H)
    (hc_hi : ∀ τ, (lowColumnCount κ N τ : ℝ) ≤ w τ + H)
    (e₀ : Φ → ℕ) (he₀_pos : ∀ τ ∈ A ∩ V, 0 < e₀ τ)
    (he₀_le : ∀ τ ∈ A ∩ V, (p : ℝ) ^ e₀ τ ≤ x₁) :
    clippedGainOnWeight p pr wt A a k w -
        collisionSumOnWeight p pr wt A a V +
        ∑ τ ∈ A ∩ V, wt τ (e₀ τ) * (a / x₁) -
        ((∑ τ : Φ, (∑' e : ℕ, if 0 < e then wt τ e * (p : ℝ)⁻¹ ^ e else 0) *
            (lowColumnCount κ N τ : ℝ)) +
          B * (2 * Fintype.card Φ * H * Nat.clog p ⌈x₁⌉₊) +
          (∑ τ : Φ, w0 τ * deductionTerm p (eraseHeightOne κ V) N ∅ τ (pr 0 τ) 0) +
          Fintype.card Φ * N ^ 3 * (1 + Real.logb p (max (boxes κ N) 1 : ℕ))) ≤
      divisibilityBoundOnWeight p pr κ N wt w0 V := by
  have hw_nn (τ : Φ) : 0 ≤ w τ := le_trans (by positivity) (hw_lo τ)
  have h_one_erased (τ : Φ) :
      (heightOneColumns (eraseHeightOne κ V) N τ : ℝ) = if τ ∈ A \ V then a else 0 := by
    rw [heightOneColumns_eraseHeightOne_eq]
    by_cases hV : τ ∈ V
    · simp [hV]
    · simp [hV, h_one]
  have h_boxes_diff (τ : Φ) :
      (boxesAt κ N τ : ℝ) - boxesAt (eraseHeightOne κ V) N τ = if τ ∈ A ∩ V then a else 0 := by
    rw [boxesAt_sub_boxesAt_eraseHeightOne, h_one]
    by_cases hA : τ ∈ A <;> by_cases hV : τ ∈ V <;> simp [hA, hV]
  have h_place (τ : Φ) :
      (if τ ∈ A then 1 else 0) *
          (∑' e : ℕ, if 0 < e then wt τ e * (a / p ^ e - w (pr e τ))⁺ else 0) +
        k * (∑' e : ℕ, if 0 < e then wt τ e * (w τ / p ^ e - w (pr e τ))⁺ else 0) +
        (if τ ∈ A ∩ V then wt τ (e₀ τ) * (a / x₁) else 0) ≤
      (∑' e : ℕ, if 0 < e then wt τ e * predictedTerm p (eraseHeightOne κ V) N τ (pr e τ) e else 0) +
        ((lowColumnCount κ N τ : ℝ) + if τ ∈ A ∩ V then a else 0) *
          (∑' e : ℕ, if 0 < e then wt τ e * (p : ℝ)⁻¹ ^ e else 0) +
        (if τ ∈ A \ V then 1 else 0) *
          (∑' e : ℕ, if 0 < e ∧ pr e τ ∈ A \ V then wt τ e * (a / (p : ℝ) ^ e) else 0) +
        Nat.clog p ⌈x₁⌉₊ * (B * (2 * H)) := by
    have h_summ_pos (y : ℝ) (hy : 0 ≤ y) :
        Summable fun e : ℕ ↦ if 0 < e then wt τ e * (y / p ^ e - w (pr e τ))⁺ else 0 := by
      refine ((summable_mul_inv_pow_pos_weight p (hwt_lo τ) (hwt_hi τ)).mul_left y).of_nonneg_of_le
        (fun e ↦ by split_ifs <;> positivity [hwt_lo τ e]) fun e ↦ ?_
      split_ifs
      · rw [inv_pow, ← div_eq_mul_inv, posPart_def]
        have h1 : max (y / (p : ℝ) ^ e - w (pr e τ)) 0 ≤ y / (p : ℝ) ^ e :=
          max_le (sub_le_self _ (hw_nn _)) (by positivity)
        exact (mul_le_mul_of_nonneg_left h1 (hwt_lo τ e)).trans_eq (by ring)
      · simp
    have h_summ_coll :
        Summable fun e : ℕ ↦
          if 0 < e ∧ pr e τ ∈ A \ V then wt τ e * (a / (p : ℝ) ^ e) else 0 := by
      refine ((summable_mul_inv_pow_pos_weight p (hwt_lo τ) (hwt_hi τ)).mul_left a).of_nonneg_of_le
        (fun e ↦ by split_ifs <;> positivity [hwt_lo τ e]) fun e ↦ ?_
      split_ifs with h1 h2
      · rw [inv_pow, ← div_eq_mul_inv]; ring_nf; exact le_rfl
      · exact absurd h1.1 h2
      · positivity [hwt_lo τ e]
      · simp
    have h_surplus : HasSum
        (fun e : ℕ ↦ if e = e₀ τ then (if τ ∈ A ∩ V then wt τ (e₀ τ) * (a / x₁) else 0) else 0)
        (if τ ∈ A ∩ V then wt τ (e₀ τ) * (a / x₁) else 0) :=
      hasSum_ite_eq (e₀ τ) _
    have h_err : HasSum
        (fun e : ℕ ↦ if e ∈ range (Nat.clog p ⌈x₁⌉₊) then B * (2 * H) else 0)
        (Nat.clog p ⌈x₁⌉₊ * (B * (2 * H))) := by
      convert hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ)
        (s := range (Nat.clog p ⌈x₁⌉₊)) (fun e he ↦ ite_eq_right he) using 1
      simp [sum_ite_of_true]
    refine hasSum_le (fun e ↦ ?_)
      ((((h_summ_pos a ha).hasSum.mul_left _).add
        ((h_summ_pos (w τ) (hw_nn τ)).hasSum.mul_left k)).add h_surplus)
      (((((summable_mul_predictedTerm_weight p pr (eraseHeightOne κ V) N (hwt_lo τ) (hwt_hi τ) τ).hasSum).add
        ((summable_mul_inv_pow_pos_weight p (hwt_lo τ) (hwt_hi τ)).hasSum.mul_left _)).add
        (h_summ_coll.hasSum.mul_left _)).add h_err)
    by_cases he : 0 < e
    swap
    · have h_not_e₀ : ¬(e = e₀ τ ∧ τ ∈ A ∩ V) := by
        rintro ⟨rfl, hAV⟩
        exact he (he₀_pos τ hAV)
      have h_surp_zero :
          (if e = e₀ τ then if τ ∈ A ∩ V then wt τ (e₀ τ) * (a / x₁) else 0 else 0) = 0 := by
        split_ifs with h1 h2
        · exact absurd ⟨h1, h2⟩ h_not_e₀
        · rfl
        · rfl
      have h_coll_zero :
          (if 0 < e ∧ pr e τ ∈ A \ V then wt τ e * (a / (p : ℝ) ^ e) else 0) = 0 :=
        ite_eq_right fun h ↦ he h.1
      have hB : 0 ≤ B := (hwt_lo τ e).trans (hwt_hi τ e)
      simp only [he, false_and, ite_false, mul_zero, add_zero, zero_add, h_surp_zero]
      by_cases h_mem : e ∈ range (Nat.clog p ⌈x₁⌉₊)
      · rw [ite_eq_left h_mem]; positivity
      · rw [ite_eq_right h_mem]
    have hpe_pos : (0 : ℝ) < (p : ℝ) ^ e := pow_pos (mod_cast hp.out.pos) e
    have h_inv_eq (c : ℝ) : c * (wt τ e * (p : ℝ)⁻¹ ^ e) = wt τ e * (c / (p : ℝ) ^ e) := by
      rw [inv_pow, div_eq_mul_inv]; ring
    have hwt0 : 0 ≤ wt τ e := hwt_lo τ e
    have hwtB : wt τ e ≤ B := hwt_hi τ e
    simp only [he, true_and, ite_true, predictedTerm, h_one_erased, lowColumnCount_eraseHeightOne_eq,
      lowBoxCount_eraseHeightOne_eq, h_inv_eq, add_div]
    have h_surp_eq :
        (if e = e₀ τ then if τ ∈ A ∩ V then wt τ (e₀ τ) * (a / x₁) else 0 else 0) =
          wt τ e * (if e = e₀ τ then if τ ∈ A ∩ V then a / x₁ else 0 else 0) := by
      split_ifs with h1 h2
      · subst h1; rfl
      · simp
      · simp
    rw [h_surp_eq]
    have h_reserve_le :
        (if e = e₀ τ then if τ ∈ A ∩ V then a / x₁ else 0 else 0) ≤
          (if τ ∈ A ∩ V then a else 0) / (p : ℝ) ^ e := by
      split_ifs with h1 h2
      · subst h1
        exact div_le_div_of_nonneg_left ha hpe_pos (he₀_le τ h2)
      · simp
      · positivity
      · simp
    by_cases h_small : e ∈ range (Nat.clog p ⌈x₁⌉₊)
    · rw [ite_eq_left h_small]
      have h_long :
          (if τ ∈ A then 1 else 0) * (a / (p : ℝ) ^ e - w (pr e τ))⁺ +
              (if e = e₀ τ then if τ ∈ A ∩ V then a / x₁ else 0 else 0) ≤
            ((if τ ∈ A \ V then a else 0) / (p : ℝ) ^ e - (if pr e τ ∈ A \ V then a else 0) -
                lowColumnCount κ N (pr e τ))⁺ +
              (if τ ∈ A ∩ V then a else 0) / (p : ℝ) ^ e +
              (if τ ∈ A \ V then 1 else 0) * (if pr e τ ∈ A \ V then a / (p : ℝ) ^ e else 0) + H := by
        have h_pos_le_div : (a / (p : ℝ) ^ e - w (pr e τ))⁺ ≤ a / (p : ℝ) ^ e := by
          rw [posPart_def]
          exact max_le (sub_le_self _ (hw_nn _)) (by positivity)
        by_cases hA : τ ∈ A
        · by_cases hV : τ ∈ V
          · have hAV : τ ∈ A ∩ V := mem_inter.2 ⟨hA, hV⟩
            have h_not_sd : τ ∉ A \ V := by simp [hV]
            simp only [hA, hAV, h_not_sd, ite_true, ite_false, one_mul, zero_mul, add_zero]
            have h_comb : (a / (p : ℝ) ^ e - w (pr e τ))⁺ +
                (if e = e₀ τ then a / x₁ else 0) ≤ a / (p : ℝ) ^ e := by
              split_ifs with h1
              · have h_res : a / x₁ ≤ a / (p : ℝ) ^ e := by
                  rw [h1]
                  exact div_le_div_of_nonneg_left ha (h1 ▸ hpe_pos) (he₀_le τ hAV)
                rw [posPart_def]
                have := hw_lo (pr e τ)
                grind
              · linarith
            have h_nn1 : 0 ≤ (0 / (p : ℝ) ^ e - (if pr e τ ∈ A \ V then a else 0) -
                lowColumnCount κ N (pr e τ))⁺ := posPart_nonneg _
            linarith
          · have h_not_AV : τ ∉ A ∩ V := by simp [hV]
            have h_sd : τ ∈ A \ V := mem_sdiff.2 ⟨hA, hV⟩
            simp only [hA, h_not_AV, h_sd, ite_true, ite_false, ite_self, one_mul, zero_div, add_zero]
            by_cases hpr : pr e τ ∈ A \ V
            · simp only [hpr, ite_true]
              have h_nn1 : 0 ≤ (a / (p : ℝ) ^ e - a - lowColumnCount κ N (pr e τ))⁺ :=
                posPart_nonneg _
              linarith
            · simp only [hpr, ite_false, sub_zero, add_zero]
              have hc' := hc_hi (pr e τ)
              rw [posPart_def, posPart_def]
              grind
        · have h_not_AV : τ ∉ A ∩ V := by simp [hA]
          have h_not_sd : τ ∉ A \ V := by simp [hA]
          simp only [hA, h_not_AV, h_not_sd, ite_false, ite_self, zero_mul, zero_div, add_zero]
          have h_nn1 : 0 ≤ (0 - (if pr e τ ∈ A \ V then a else 0) -
              lowColumnCount κ N (pr e τ))⁺ := posPart_nonneg _
          linarith
      have h_low :
          k * (w τ / (p : ℝ) ^ e - w (pr e τ))⁺ ≤
            ((lowBoxCount κ N τ : ℝ) / (p : ℝ) ^ e - (lowBoxCount κ N (pr e τ) : ℝ))⁺ + H := by
        have h_l1 : k * (w τ / (p : ℝ) ^ e) ≤ (lowBoxCount κ N τ : ℝ) / (p : ℝ) ^ e := by
          rw [← mul_div_assoc]
          exact div_le_div_of_nonneg_right (hl_lo τ) hpe_pos.le
        have h_l2 := hl_hi (pr e τ)
        rw [posPart_def, posPart_def, mul_max_of_nonneg _ _ hk, mul_zero, mul_sub]
        grind
      have h_unweighted :
          (if τ ∈ A then 1 else 0) * (a / (p : ℝ) ^ e - w (pr e τ))⁺ +
              k * (w τ / (p : ℝ) ^ e - w (pr e τ))⁺ +
              (if e = e₀ τ then if τ ∈ A ∩ V then a / x₁ else 0 else 0) ≤
            (((if τ ∈ A \ V then a else 0) / (p : ℝ) ^ e - (if pr e τ ∈ A \ V then a else 0) -
                lowColumnCount κ N (pr e τ))⁺ +
              ((lowBoxCount κ N τ : ℝ) / (p : ℝ) ^ e - (lowBoxCount κ N (pr e τ) : ℝ))⁺ -
              (lowColumnCount κ N τ : ℝ) / (p : ℝ) ^ e) +
            ((lowColumnCount κ N τ : ℝ) / (p : ℝ) ^ e + (if τ ∈ A ∩ V then a else 0) / (p : ℝ) ^ e) +
            (if τ ∈ A \ V then 1 else 0) * (if pr e τ ∈ A \ V then a / (p : ℝ) ^ e else 0) +
            2 * H := by linarith
      have h_mul := mul_le_mul_of_nonneg_left h_unweighted hwt0
      have h_2H : wt τ e * (2 * H) ≤ B * (2 * H) :=
        mul_le_mul_of_nonneg_right hwtB (by positivity)
      have h_ite_mul : (if pr e τ ∈ A \ V then wt τ e * (a / (p : ℝ) ^ e) else 0) =
          wt τ e * (if pr e τ ∈ A \ V then a / (p : ℝ) ^ e else 0) := by split_ifs <;> ring
      rw [h_ite_mul]
      linarith
    · have h_pow : x₁ ≤ (p : ℝ) ^ e := (Nat.le_ceil x₁).trans <| mod_cast
        (le_pow_clog hp.out.one_lt _).trans
          (Nat.pow_le_pow_right hp.out.pos (by simpa using h_small))
      have h_zero {y : ℝ} (hy : y ≤ a) : (y / (p : ℝ) ^ e - w (pr e τ))⁺ = 0 :=
        posPart_eq_zero.2 <| sub_nonpos.2 <|
          (div_le_div₀ ha hy hx₁ h_pow).trans (hw_lo (pr e τ))
      rw [ite_eq_right h_small, h_zero le_rfl, h_zero (hw_hi τ)]
      have h_nn1 : 0 ≤ ((if τ ∈ A \ V then a else 0) / (p : ℝ) ^ e -
          (if pr e τ ∈ A \ V then a else 0) - lowColumnCount κ N (pr e τ))⁺ := posPart_nonneg _
      have h_nn2 : 0 ≤ ((lowBoxCount κ N τ : ℝ) / (p : ℝ) ^ e -
          (lowBoxCount κ N (pr e τ) : ℝ))⁺ := posPart_nonneg _
      have h_nn3 : 0 ≤ (if τ ∈ A \ V then (1 : ℝ) else 0) *
          (if pr e τ ∈ A \ V then wt τ e * (a / (p : ℝ) ^ e) else 0) := by positivity
      have h_unw : (if e = e₀ τ then if τ ∈ A ∩ V then a / x₁ else 0 else 0) ≤
          (((if τ ∈ A \ V then a else 0) / (p : ℝ) ^ e - (if pr e τ ∈ A \ V then a else 0) -
              lowColumnCount κ N (pr e τ))⁺ +
            ((lowBoxCount κ N τ : ℝ) / (p : ℝ) ^ e - (lowBoxCount κ N (pr e τ) : ℝ))⁺ -
            (lowColumnCount κ N τ : ℝ) / (p : ℝ) ^ e) +
          ((lowColumnCount κ N τ : ℝ) / (p : ℝ) ^ e + (if τ ∈ A ∩ V then a else 0) / (p : ℝ) ^ e) := by
        linarith
      have h_mul := mul_le_mul_of_nonneg_left h_unw hwt0
      simp only [mul_zero, add_zero, zero_add] at h_mul ⊢
      linarith
  have h_sum := sum_le_sum (s := (univ : Finset Φ)) fun τ _ ↦ h_place τ
  have h_lhs_a :
      ∑ τ : Φ, (if τ ∈ A then (1 : ℝ) else 0) *
          (∑' e : ℕ, if 0 < e then wt τ e * (a / p ^ e - w (pr e τ))⁺ else 0) =
        ∑ τ ∈ A, ∑' e : ℕ, if 0 < e then wt τ e * (a / p ^ e - w (pr e τ))⁺ else 0 := by
    simp only [boole_mul, sum_ite_mem, univ_inter]
  have h_lhs_res :
      ∑ τ : Φ, (if τ ∈ A ∩ V then wt τ (e₀ τ) * (a / x₁) else 0) =
        ∑ τ ∈ A ∩ V, wt τ (e₀ τ) * (a / x₁) := by
    simp only [sum_ite_mem, univ_inter]
  have h_rhs_coll :
      ∑ τ : Φ, (if τ ∈ A \ V then (1 : ℝ) else 0) *
          (∑' e : ℕ, if 0 < e ∧ pr e τ ∈ A \ V then wt τ e * (a / (p : ℝ) ^ e) else 0) =
        collisionSumOnWeight p pr wt A a V := by
    simp only [collisionSumOnWeight, boole_mul, sum_ite_mem, univ_inter]
  have h_rhs_erased :
      ∑ τ : Φ, (if τ ∈ A ∩ V then a else 0) *
          (∑' e : ℕ, if 0 < e then wt τ e * (p : ℝ)⁻¹ ^ e else 0) =
        ∑ τ : Φ, (∑' e : ℕ, if 0 < e then wt τ e * (p : ℝ)⁻¹ ^ e else 0) *
          ((boxesAt κ N τ : ℝ) - boxesAt (eraseHeightOne κ V) N τ) := by
    refine sum_congr rfl fun τ _ ↦ ?_
    rw [h_boxes_diff, mul_comm]
  have h_rhs_low :
      ∑ τ : Φ, (lowColumnCount κ N τ : ℝ) *
          (∑' e : ℕ, if 0 < e then wt τ e * (p : ℝ)⁻¹ ^ e else 0) =
        ∑ τ : Φ, (∑' e : ℕ, if 0 < e then wt τ e * (p : ℝ)⁻¹ ^ e else 0) *
          (lowColumnCount κ N τ : ℝ) :=
    sum_congr rfl fun τ _ ↦ mul_comm _ _
  simp only [sum_add_distrib, ← mul_sum, add_mul, sum_const, Finset.card_univ, nsmul_eq_mul,
    h_lhs_a, h_lhs_res, h_rhs_coll, h_rhs_low, h_rhs_erased] at h_sum
  rw [clippedGainOnWeight, divisibilityBoundOnWeight, predictedDivisibilityOnWeight]
  have h_err_assoc : (Fintype.card Φ : ℝ) * (Nat.clog p ⌈x₁⌉₊ * (B * (2 * H))) =
      B * (2 * Fintype.card Φ * H * Nat.clog p ⌈x₁⌉₊) := by ring
  have h_loss_le : diagramDigitSumLoss p κ N ≤
      Fintype.card Φ * N ^ 3 * (1 + Real.logb p (max (boxes κ N) 1 : ℕ)) :=
    diagramDigitSumLoss_le_logb κ N
  linarith [h_sum, h_err_assoc, h_loss_le]

open scoped Classical in
/-- **General rowwise varying-exit divisibility comparison (R11 §8 eqs. (12)–(14), exact per-place
rate version).**
Compares `divisibilityBoundOn` (the exact exponent produced by `Count` / `ThetaLiftGauge`) from
below against `clippedGainOn` (eq. (13)), minus surviving `A`–`A` collisions, plus the erased-row
reserve `a / x₁` paid at arbitrary per-row exponent `e₀ τ ∈ exitSet τ` with `p ^ (e₀ τ) ≤ x₁`
(R11 §4 eq. (8)), minus the explicit per-edge error with arbitrary enlarged-diagram defect `H ≥ 0`.
Requires zero uniformity across rows, zero `Parameters`/`Data`/`chiK`, and zero near-pair sparsity. -/
theorem clippedGainOn_sub_le_divisibilityBoundOn {p : ℕ} [hp : Fact p.Prime]
    {pr : ℕ → Φ → Φ} {κ : Φ → ℕ → ℕ} {N : ℕ} {vπ : ℝ} (hvπ : 0 ≤ vπ)
    {exitSet : Φ → Set ℕ} {A V : Finset Φ} {a k x₁ H : ℝ}
    (ha : 0 ≤ a) (hk : 0 ≤ k) (hx₁ : 0 < x₁) (hH : 0 ≤ H)
    {w : Φ → ℝ} (hw_lo : ∀ τ, a / x₁ ≤ w τ) (hw_hi : ∀ τ, w τ ≤ a)
    (h_one : ∀ τ, (heightOneColumns κ N τ : ℝ) = if τ ∈ A then a else 0)
    (hl_lo : ∀ τ, k * w τ ≤ (lowBoxCount κ N τ : ℝ))
    (hl_hi : ∀ τ, (lowBoxCount κ N τ : ℝ) ≤ k * w τ + H)
    (hc_hi : ∀ τ, (lowColumnCount κ N τ : ℝ) ≤ w τ + H)
    (e₀ : Φ → ℕ) (he₀_mem : ∀ τ ∈ A ∩ V, e₀ τ ∈ exitSet τ ∧ 0 < e₀ τ)
    (he₀_le : ∀ τ ∈ A ∩ V, (p : ℝ) ^ e₀ τ ≤ x₁) :
    clippedGainOn p pr vπ exitSet A a k w -
        vπ * collisionSumOn p pr exitSet A a V +
        vπ * #(A ∩ V) * (a / x₁) -
        (vπ * (∑ τ : Φ, (∑' e : ℕ, if e ∈ exitSet τ ∧ 0 < e then (p : ℝ)⁻¹ ^ e else 0) *
            (lowColumnCount κ N τ : ℝ) +
          2 * Fintype.card Φ * H * Nat.clog p ⌈x₁⌉₊ +
          ∑ τ : Φ, if 0 ∈ exitSet τ then
            deductionTerm p (eraseHeightOne κ V) N ∅ τ (pr 0 τ) 0 else 0) +
          Fintype.card Φ * N ^ 3 * (1 + Real.logb p (max (boxes κ N) 1 : ℕ))) ≤
      divisibilityBoundOn p pr κ N vπ exitSet V := by
  let wt : Φ → ℕ → ℝ := fun τ e ↦ if e ∈ exitSet τ then vπ else 0
  let w0 : Φ → ℝ := fun τ ↦ if 0 ∈ exitSet τ then vπ else 0
  have hwt_lo (τ : Φ) (e : ℕ) : 0 ≤ wt τ e := by dsimp [wt]; split_ifs <;> linarith
  have hwt_hi (τ : Φ) (e : ℕ) : wt τ e ≤ vπ := by dsimp [wt]; split_ifs <;> linarith
  have h_main := clippedGainOnWeight_sub_le_divisibilityBoundOnWeight (pr := pr) (κ := κ) (N := N)
    (wt := wt) (w0 := w0) (B := vπ) hwt_lo hwt_hi ha hk hx₁ hH hw_lo hw_hi h_one hl_lo hl_hi hc_hi
    e₀ (fun τ hτ ↦ (he₀_mem τ hτ).2) he₀_le
  have h_gain : clippedGainOn p pr vπ exitSet A a k w = clippedGainOnWeight p pr wt A a k w := by
    simp only [clippedGainOn, clippedGainOnWeight, wt]
    congr 1
    · rw [mul_sum]
      refine sum_congr rfl fun τ _ ↦ ?_
      rw [← tsum_mul_left]
      refine tsum_congr fun e ↦ ?_
      by_cases h1 : e ∈ exitSet τ <;> by_cases h2 : 0 < e <;> simp [h1, h2]
    · refine congrArg (k * ·) ?_
      rw [mul_sum]
      refine sum_congr rfl fun τ _ ↦ ?_
      rw [← tsum_mul_left]
      refine tsum_congr fun e ↦ ?_
      by_cases h1 : e ∈ exitSet τ <;> by_cases h2 : 0 < e <;> simp [h1, h2]
  have h_coll : vπ * collisionSumOn p pr exitSet A a V = collisionSumOnWeight p pr wt A a V := by
    simp only [collisionSumOn, collisionSumOnWeight, wt, mul_sum]
    refine sum_congr rfl fun τ _ ↦ ?_
    rw [← tsum_mul_left]
    refine tsum_congr fun e ↦ ?_
    by_cases h1 : e ∈ exitSet τ <;> by_cases h2 : 0 < e <;> by_cases h3 : pr e τ ∈ A \ V <;>
      simp [h1, h2, h3]
  have h_res : vπ * #(A ∩ V) * (a / x₁) = ∑ τ ∈ A ∩ V, wt τ (e₀ τ) * (a / x₁) := by
    have h_eq : ∑ τ ∈ A ∩ V, wt τ (e₀ τ) * (a / x₁) = ∑ _τ ∈ A ∩ V, vπ * (a / x₁) :=
      sum_congr rfl fun τ hτ ↦ by simp [wt, (he₀_mem τ hτ).1]
    rw [h_eq, sum_const, nsmul_eq_mul]
    ring
  have h_div : divisibilityBoundOn p pr κ N vπ exitSet V =
      divisibilityBoundOnWeight p pr κ N wt w0 V := by
    simp only [divisibilityBoundOn, divisibilityBoundOnWeight,
      predictedDivisibilityOn_eq_predictedDivisibilityOnWeight, wt, w0, ← tsum_mul_left]
    congr 2
    refine sum_congr rfl fun τ _ ↦ congrArg (· * _) (tsum_congr fun e ↦ ?_)
    by_cases h1 : e ∈ exitSet τ <;> by_cases h2 : 0 < e <;> simp [h1, h2]
  have h_low :
      vπ * ∑ τ : Φ, (∑' e : ℕ, if e ∈ exitSet τ ∧ 0 < e then (p : ℝ)⁻¹ ^ e else 0) *
          (lowColumnCount κ N τ : ℝ) =
        ∑ τ : Φ, (∑' e : ℕ, if 0 < e then wt τ e * (p : ℝ)⁻¹ ^ e else 0) *
          (lowColumnCount κ N τ : ℝ) := by
    rw [mul_sum]
    refine sum_congr rfl fun τ _ ↦ ?_
    rw [← mul_assoc, ← tsum_mul_left]
    congr 1
    refine tsum_congr fun e ↦ ?_
    by_cases h1 : e ∈ exitSet τ <;> by_cases h2 : 0 < e <;> simp [wt, h1, h2]
  have h_w0 :
      vπ * ∑ τ : Φ, (if 0 ∈ exitSet τ then
          deductionTerm p (eraseHeightOne κ V) N ∅ τ (pr 0 τ) 0 else 0) =
        ∑ τ : Φ, w0 τ * deductionTerm p (eraseHeightOne κ V) N ∅ τ (pr 0 τ) 0 := by
    rw [mul_sum]
    refine sum_congr rfl fun τ _ ↦ ?_
    by_cases h0 : 0 ∈ exitSet τ <;> simp [w0, h0]
  rw [h_gain, h_coll, h_res, h_div]
  have h_err_eq :
      vπ * (∑ τ : Φ, (∑' e : ℕ, if e ∈ exitSet τ ∧ 0 < e then (p : ℝ)⁻¹ ^ e else 0) *
          (lowColumnCount κ N τ : ℝ) +
        2 * Fintype.card Φ * H * Nat.clog p ⌈x₁⌉₊ +
        ∑ τ : Φ, if 0 ∈ exitSet τ then
          deductionTerm p (eraseHeightOne κ V) N ∅ τ (pr 0 τ) 0 else 0) =
      (∑ τ : Φ, (∑' e : ℕ, if 0 < e then wt τ e * (p : ℝ)⁻¹ ^ e else 0) *
          (lowColumnCount κ N τ : ℝ)) +
        vπ * (2 * Fintype.card Φ * H * Nat.clog p ⌈x₁⌉₊) +
        (∑ τ : Φ, w0 τ * deductionTerm p (eraseHeightOne κ V) N ∅ τ (pr 0 τ) 0) := by
    rw [mul_add, mul_add, h_low, h_w0]
  linarith [h_main, h_err_eq]

open scoped Classical in
/-- **Literal R11 §8 eq. (14) per-edge error bound:** bounding each row's rate by `1 / (p - 1)` and
each `lowColumnCount κ N τ` by `b + H`, the per-edge error in `clippedGainOn_sub_le_divisibilityBoundOn`
reduces to `vπ * (f * (b + H) / (p - 1) + 2 * f * H * clog p ⌈x₁⌉₊ + (0-exit term)) + f * N^3 * (1 + log_p max(B, 1))`. -/
theorem clippedGainOn_sub_le_divisibilityBoundOn_eq14 {p : ℕ} [hp : Fact p.Prime]
    {pr : ℕ → Φ → Φ} {κ : Φ → ℕ → ℕ} {N : ℕ} {vπ : ℝ} (hvπ : 0 ≤ vπ)
    {exitSet : Φ → Set ℕ} {A V : Finset Φ} {a b k x₁ H : ℝ}
    (ha : 0 ≤ a) (hk : 0 ≤ k) (hx₁ : 0 < x₁) (hH : 0 ≤ H)
    {w : Φ → ℝ} (hw_lo : ∀ τ, a / x₁ ≤ w τ) (hw_hi : ∀ τ, w τ ≤ a) (hw_b : ∀ τ, w τ ≤ b)
    (h_one : ∀ τ, (heightOneColumns κ N τ : ℝ) = if τ ∈ A then a else 0)
    (hl_lo : ∀ τ, k * w τ ≤ (lowBoxCount κ N τ : ℝ))
    (hl_hi : ∀ τ, (lowBoxCount κ N τ : ℝ) ≤ k * w τ + H)
    (hc_hi : ∀ τ, (lowColumnCount κ N τ : ℝ) ≤ w τ + H)
    (e₀ : Φ → ℕ) (he₀_mem : ∀ τ ∈ A ∩ V, e₀ τ ∈ exitSet τ ∧ 0 < e₀ τ)
    (he₀_le : ∀ τ ∈ A ∩ V, (p : ℝ) ^ e₀ τ ≤ x₁) :
    clippedGainOn p pr vπ exitSet A a k w -
        vπ * collisionSumOn p pr exitSet A a V +
        vπ * #(A ∩ V) * (a / x₁) -
        (vπ * (Fintype.card Φ * (b + H) / ((p : ℝ) - 1) +
          2 * Fintype.card Φ * H * Nat.clog p ⌈x₁⌉₊ +
          ∑ τ : Φ, if 0 ∈ exitSet τ then
            deductionTerm p (eraseHeightOne κ V) N ∅ τ (pr 0 τ) 0 else 0) +
          Fintype.card Φ * N ^ 3 * (1 + Real.logb p (max (boxes κ N) 1 : ℕ))) ≤
      divisibilityBoundOn p pr κ N vπ exitSet V := by
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (1 : ℝ) < p := mod_cast hp.out.one_lt
    linarith
  have h_rate_sum :
      ∑ τ : Φ, (∑' e : ℕ, if e ∈ exitSet τ ∧ 0 < e then (p : ℝ)⁻¹ ^ e else 0) *
          (lowColumnCount κ N τ : ℝ) ≤
        Fintype.card Φ * (b + H) / ((p : ℝ) - 1) := by
    calc ∑ τ : Φ, (∑' e : ℕ, if e ∈ exitSet τ ∧ 0 < e then (p : ℝ)⁻¹ ^ e else 0) *
            (lowColumnCount κ N τ : ℝ)
        ≤ ∑ _τ : Φ, (1 / ((p : ℝ) - 1)) * (b + H) := by
          refine sum_le_sum fun τ _ ↦ mul_le_mul (tsum_inv_pow_pos_on_le (exitSet τ))
            ((hc_hi τ).trans (add_le_add (hw_b τ) le_rfl)) (Nat.cast_nonneg _) (by positivity)
      _ = Fintype.card Φ * (b + H) / ((p : ℝ) - 1) := by
          simp [sum_const, nsmul_eq_mul]
          ring
  have h_main := clippedGainOn_sub_le_divisibilityBoundOn (pr := pr) hvπ ha hk hx₁ hH hw_lo hw_hi
    h_one hl_lo hl_hi hc_hi e₀ he₀_mem he₀_le
  refine (sub_le_sub_left (add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add h_rate_sum le_rfl) le_rfl) hvπ) le_rfl) _).trans h_main

end RowwiseDivisibilityBound

end New

namespace New.Data

section DivisibilityBound

open Finset Real Nat

variable {kBase : Type} [Field kBase] [NumberField kBase] [NumberField.IsTotallyReal kBase]
  {P : Parameters kBase} {D : Data P}

/-- The number of columns at τ of height below n_{j+1} and different from 1: the sum of
`columnCount τ h` over h < n_{j+1}, h ≠ 1. -/
def lowColumns (j : ℕ) (τ : D.Φ) : ℕ := ∑ h ∈ range (D.n (j + 1)),
  if h = 1 then 0 else D.columnCount τ h

/-- The number of boxes in the columns counted by `New.Data.lowColumns` j τ: the sum of
h·`columnCount τ h` over h < n_{j+1}, h ≠ 1. -/
def lowBoxes (j : ℕ) (τ : D.Φ) : ℕ := ∑ h ∈ range (D.n (j + 1)),
  h * if h = 1 then 0 else D.columnCount τ h

/-- Exact per-place Frobenius-pattern divisibility bound at `(p, ιₚ)` of stage `j`, for a set
`ev` of places, using `P.frobPatternWeight D.towerExp p` (Shimura–Taniyama-exact per-place weight;
matches `HasStandardDataDivisibility.weightedSchurDivisibility` verbatim with zero base-place
`P.localWeight` assumption). -/
noncomputable def frobDivisibilityBound (p : ℕ) [Fact p.Prime] [PadicPlace p] (j : ℕ)
    (ev : Finset D.Φ) : ℝ :=
  divisibilityBoundOnWeight p (P.partner D.towerExp p) D.columnCount (D.n (j + 1))
    (P.frobPatternWeight D.towerExp p) (fun τ ↦ P.frobPatternWeight D.towerExp p τ 0) ev

variable {p : ℕ} [q : Fact p.Prime] [PadicPlace p]

/-- After removing the long rows at the places of `S`, the number of columns of height one at `τ`
below `n_{j+1}` is `D.a` for `τ ∈ D.aPlaces \ S` and `0` otherwise. -/
lemma heightOneColumns_eraseHeightOne (j : ℕ) (S : Finset D.Φ) (τ : D.Φ) :
    (heightOneColumns (eraseHeightOne D.columnCount S) (D.n (j + 1)) τ : ℝ) =
      if τ ∈ D.aPlaces \ S then D.a else 0 := by
  have h_one : 1 < D.n (j + 1) := by grind [n]
  by_cases τ ∈ S <;> simp [heightOneColumns, eraseHeightOne, columnCount, *]

/-- Erasing the columns of height one at the places of `S` from `D.columnCount` keeps the number of
low columns: `lowColumnCount` at height bound `D.n (j + 1)` equals `D.lowColumns j τ`. -/
lemma lowColumnCount_eraseHeightOne (j : ℕ) (S : Finset D.Φ) (τ : D.Φ) :
    lowColumnCount (eraseHeightOne D.columnCount S) (D.n (j + 1)) τ = D.lowColumns j τ :=
  sum_congr rfl fun h _ ↦ by simp +contextual [eraseHeightOne]

/-- Erasing the columns of height one at the places of `S` from `D.columnCount` keeps the number of
boxes in the low columns: `lowBoxCount` at height bound `D.n (j + 1)` equals `D.lowBoxes j τ`. -/
lemma lowBoxCount_eraseHeightOne (j : ℕ) (S : Finset D.Φ) (τ : D.Φ) :
    lowBoxCount (eraseHeightOne D.columnCount S) (D.n (j + 1)) τ = D.lowBoxes j τ :=
  sum_congr rfl fun h _ ↦ by simp +contextual [eraseHeightOne]

variable (D) in
/-- The loss `D.loss p` is at least `f * logB ^ 2 * (a / p)`: for `p ≡ ±1` modulo `m` it carries
the additional factor `m ≥ 1`. -/
lemma le_loss (p : ℕ) : D.f * D.logB ^ 2 * (D.a / p) ≤ D.loss p := by
  unfold loss
  bound [D.ten_thousand_le_m]

/-! ### Intrinsic-host collision arithmetic (R11 §§2, 4 eqs. (1)–(3), (6)) -/

/-- **R11 §2 eq. (1): `-1` is not a square in `(ZMod q₀)ˣ` when `4 ∣ q₀`, so `(p : (ZMod q₀)ˣ) ^ e = -1`
forces `Odd e`, `Odd (orderOf (-(p : (ZMod q₀)ˣ)))`, and `(p : ZMod 4) = 3`.** -/
lemma odd_of_pow_eq_neg_one_zmod {q₀ p e : ℕ} (h4 : 4 ∣ q₀) (hcop : p.Coprime q₀)
    (he : (ZMod.unitOfCoprime p hcop) ^ e = -1) :
    Odd e ∧ Odd (orderOf (-(ZMod.unitOfCoprime p hcop))) ∧ (p : ZMod 4) = 3 := by
  have h4_eq : ((p : ZMod 4)) ^ e = -1 := by
    have h := congrArg (fun u : (ZMod q₀)ˣ ↦ ZMod.castHom h4 (ZMod 4) u.val) he
    simpa [map_pow, map_neg, map_one] using h
  have hp_odd_mod4 : (p : ZMod 4) = 1 ∨ (p : ZMod 4) = 3 := by
    have hp4 : p.Coprime 4 := hcop.coprime_dvd_right h4
    have h_not2 : ¬2 ∣ p := fun h2 ↦ by
      have := Nat.dvd_gcd h2 (by norm_num : 2 ∣ 4)
      rw [hp4] at this
      norm_num at this
    have hmod : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases hmod with h1 | h3
    · left; rw [← ZMod.natCast_mod p 4, h1]; rfl
    · right; rw [← ZMod.natCast_mod p 4, h3]; rfl
  have hp3 : (p : ZMod 4) = 3 := by
    rcases hp_odd_mod4 with h1 | h3
    · rw [h1, one_pow] at h4_eq; exact absurd h4_eq (by decide)
    · exact h3
  have he_odd : Odd e := by
    rcases Nat.even_or_odd e with ⟨k, rfl⟩ | hodd
    · rw [← two_mul, pow_mul, hp3] at h4_eq
      have hsq : (3 : ZMod 4) ^ 2 = 1 := by decide
      rw [hsq, one_pow] at h4_eq
      exact absurd h4_eq (by decide)
    · exact hodd
  have h_neg_pow : (-(ZMod.unitOfCoprime p hcop)) ^ e = 1 := by
    rw [neg_pow, he_odd.neg_one_pow, he]
    simp
  have ho_dvd : orderOf (-(ZMod.unitOfCoprime p hcop)) ∣ e :=
    orderOf_dvd_iff_pow_eq_one.2 h_neg_pow
  exact ⟨he_odd, Odd.of_dvd_nat he_odd ho_dvd, hp3⟩

/-- **R11 §2 eqs. (1)–(2): exact intrinsic collision classification.**
For `4 ∣ q₀`, `p.Coprime q₀`, conjugate-return step `t > 0`, `o₀ = orderOf (-p : (ZMod q₀)ˣ)`,
and `h = Nat.lcm t o₀`, an exponent `e : ℕ` satisfies both conjugate-return
`(t ∣ e ∧ Odd (e / t))` and cyclotomic-sign flip `(p : (ZMod q₀)ˣ) ^ e = -1` if and only if
`Odd t ∧ Odd o₀ ∧ h ∣ e ∧ Odd (e / h)` (equivalently `∃ j, e = h * (2 * j + 1)`). -/
lemma intrinsic_collision_iff {q₀ p t e : ℕ} (h4 : 4 ∣ q₀) (hcop : p.Coprime q₀) :
    let u := ZMod.unitOfCoprime p hcop
    let o₀ := orderOf (-u)
    let h := Nat.lcm t o₀
    ((t ∣ e ∧ Odd (e / t)) ∧ u ^ e = -1) ↔
      (Odd t ∧ Odd o₀ ∧ h ∣ e ∧ Odd (e / h)) := by
  intro u o₀ h
  constructor
  · rintro ⟨⟨ht_dvd, ht_odd_q⟩, hu_neg⟩
    obtain ⟨he_odd, ho_odd, -⟩ := odd_of_pow_eq_neg_one_zmod h4 hcop hu_neg
    have ht_odd : Odd t := Odd.of_dvd_nat he_odd ht_dvd
    have ho_dvd : o₀ ∣ e := orderOf_dvd_iff_pow_eq_one.2 (by
      rw [neg_pow, he_odd.neg_one_pow, hu_neg]; simp)
    have hh_dvd : h ∣ e := Nat.lcm_dvd ht_dvd ho_dvd
    have hh_odd_q : Odd (e / h) := by
      have h_eq : h * (e / h) = e := Nat.mul_div_cancel' hh_dvd
      exact (Nat.odd_mul.1 (h_eq.symm ▸ he_odd)).2
    exact ⟨ht_odd, ho_odd, hh_dvd, hh_odd_q⟩
  · rintro ⟨ht_odd, ho_odd, hh_dvd, hh_odd_q⟩
    have hh_odd : Odd h := by
      have h_mul : Odd (t * o₀) := ht_odd.mul ho_odd
      exact Odd.of_dvd_nat h_mul (Nat.lcm_dvd_mul t o₀)
    have he_eq : h * (e / h) = e := Nat.mul_div_cancel' hh_dvd
    have he_odd : Odd e := he_eq ▸ hh_odd.mul hh_odd_q
    have ht_dvd : t ∣ e := (Nat.dvd_lcm_left t o₀).trans hh_dvd
    have ho_dvd : o₀ ∣ e := (Nat.dvd_lcm_right t o₀).trans hh_dvd
    have ht_odd_q : Odd (e / t) := (Nat.odd_mul.1 ((Nat.mul_div_cancel' ht_dvd).symm ▸ he_odd)).2
    have h_neg : (-u) ^ e = 1 := orderOf_dvd_iff_pow_eq_one.1 ho_dvd
    have hu_neg : u ^ e = -1 := by
      rw [neg_pow, he_odd.neg_one_pow] at h_neg
      exact neg_eq_iff_eq_neg.1 (by simpa using h_neg)
    exact ⟨⟨ht_dvd, ht_odd_q⟩, hu_neg⟩

/-- **R11 §2 eq. (3): exact geometric collision sum and upper bound `≤ 2 * c / p ^ h`.** -/
lemma intrinsic_collision_tsum_le {p h : ℕ} (hp2 : 2 ≤ p) (hh : 0 < h) {c : ℝ} (hc : 0 ≤ c) :
    (∑' j : ℕ, c / (p : ℝ) ^ (h * (2 * j + 1))) =
      c * (p : ℝ) ^ h / ((p : ℝ) ^ (2 * h) - 1) ∧
    (∑' j : ℕ, c / (p : ℝ) ^ (h * (2 * j + 1))) ≤ 2 * c / (p : ℝ) ^ h := by
  have hph_ge2 : (2 : ℝ) ≤ (p : ℝ) ^ h := by
    exact_mod_cast (hp2.trans (Nat.le_self_pow hh.ne' p))
  have hph_pos : (0 : ℝ) < (p : ℝ) ^ h := by linarith
  have h_r_lt : ((p : ℝ) ^ (2 * h))⁻¹ < 1 := by
    refine inv_lt_one_of_one_lt₀ ?_
    have : (4 : ℝ) ≤ (p : ℝ) ^ (2 * h) := by
      rw [mul_comm, pow_mul]
      nlinarith
    linarith
  have h_r_nn : (0 : ℝ) ≤ ((p : ℝ) ^ (2 * h))⁻¹ := by positivity
  have h_term (j : ℕ) :
      c / (p : ℝ) ^ (h * (2 * j + 1)) = (c / (p : ℝ) ^ h) * (((p : ℝ) ^ (2 * h))⁻¹) ^ j := by
    have hexp : h * (2 * j + 1) = (2 * h) * j + h := by ring
    rw [hexp, pow_add, pow_mul, inv_pow, ← div_eq_mul_inv, div_div, mul_comm ((p : ℝ) ^ h)]
  have h_tsum : (∑' j : ℕ, c / (p : ℝ) ^ (h * (2 * j + 1))) =
      c * (p : ℝ) ^ h / ((p : ℝ) ^ (2 * h) - 1) := by
    simp_rw [h_term]
    rw [tsum_mul_left, tsum_geometric_of_lt_one h_r_nn h_r_lt]
    have h_ne : (p : ℝ) ^ (2 * h) ≠ 0 := by positivity
    have h_ne1 : (p : ℝ) ^ (2 * h) - 1 ≠ 0 := by
      have : (4 : ℝ) ≤ (p : ℝ) ^ (2 * h) := by rw [mul_comm, pow_mul]; nlinarith
      linarith
    have h_sq : (p : ℝ) ^ (2 * h) = (p : ℝ) ^ h * (p : ℝ) ^ h := by rw [two_mul, pow_add]
    field_simp [h_ne, h_ne1, hph_pos.ne']
    rw [h_sq]
    ring
  refine ⟨h_tsum, ?_⟩
  rw [h_tsum]
  have h_sq : (p : ℝ) ^ (2 * h) = (p : ℝ) ^ h * (p : ℝ) ^ h := by rw [two_mul, pow_add]
  have h_den : (p : ℝ) ^ (2 * h) / 2 ≤ (p : ℝ) ^ (2 * h) - 1 := by
    have : (4 : ℝ) ≤ (p : ℝ) ^ (2 * h) := by rw [h_sq]; nlinarith
    linarith
  have h_den_pos : (0 : ℝ) < (p : ℝ) ^ (2 * h) - 1 := by linarith
  rw [div_le_div_iff₀ h_den_pos hph_pos]
  calc c * (p : ℝ) ^ h * (p : ℝ) ^ h
      = c * (p : ℝ) ^ (2 * h) := by rw [mul_assoc, ← h_sq]
    _ ≤ 2 * c * ((p : ℝ) ^ (2 * h) - 1) := by nlinarith

/-- **R11 §4 eq. (6): non-exceptional collision bound (`r_p < h ⇒ m * C_p ≤ 2 * c / p`).**
When the first-return step `h` exceeds `r_p = Nat.clog p m` (`m ≤ p ^ r_p`), `m * p ^ (-h) ≤ 1 / p`,
so the `m`-fold collision sum is at most `2 * c / p` (independently of `m`!). -/
lemma intrinsic_nonexceptional_collision_le {p m h : ℕ} (hp2 : 2 ≤ p) (hr_lt : Nat.clog p m < h)
    {c : ℝ} (hc : 0 ≤ c) :
    (m : ℝ) * (∑' j : ℕ, c / (p : ℝ) ^ (h * (2 * j + 1))) ≤ 2 * c / p := by
  have hh_pos : 0 < h := Nat.zero_lt_of_lt hr_lt
  have h1 := (intrinsic_collision_tsum_le hp2 hh_pos hc).2
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have h_mp_le : (m : ℝ) * p ≤ (p : ℝ) ^ h := by
    have h_nat : m * p ≤ p ^ h := calc
      m * p ≤ p ^ Nat.clog p m * p :=
        Nat.mul_le_mul_right p (Nat.le_pow_clog (by omega : 1 < p) m)
      _ = p ^ (Nat.clog p m + 1) := (pow_succ p _).symm
      _ ≤ p ^ h := Nat.pow_le_pow_right (by omega) hr_lt
    exact_mod_cast h_nat
  have hph_pos : (0 : ℝ) < (p : ℝ) ^ h := pow_pos hp_pos h
  calc (m : ℝ) * (∑' j : ℕ, c / (p : ℝ) ^ (h * (2 * j + 1)))
      ≤ (m : ℝ) * (2 * c / (p : ℝ) ^ h) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg m)
    _ = 2 * c * ((m : ℝ) / (p : ℝ) ^ h) := by ring
    _ ≤ 2 * c * (1 / (p : ℝ)) :=
        mul_le_mul_of_nonneg_left ((div_le_div_iff₀ hph_pos hp_pos).2 (by linarith)) (by positivity)
    _ = 2 * c / p := by ring

variable (D) in
/-- For odd `e`, `p` coprime to `P.q₁ D.towerExp`, and an `a`-place `τ`, the partner
`P.partner D.towerExp p e τ` is an `a`-place if and only if `D.firstReturnStep p` divides `e`.
Wired directly through `intrinsic_collision_iff`. -/
lemma partner_mem_aPlaces_iff {p e : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    (hcop : p.Coprime (P.q₁ D.towerExp)) (he : Odd e) (τ : D.Φ) (hτ : τ ∈ D.aPlaces) :
    P.partner D.towerExp p e τ ∈ D.aPlaces ↔ D.firstReturnStep p ∣ e := by
  have hτ_row : P.placeRow D.towerExp τ = P.basePlace := (mem_filter.1 hτ).2.1
  have hτ_cls : P.placeClass (P.q₀.dvd_mul_right (towerDeg D.towerExp)) τ = 1 :=
    (mem_filter.1 hτ).2.2
  have hcop_q₀ : p.Coprime P.q₀ := hcop.coprime_dvd_right (P.q₀.dvd_mul_right _)
  have h4 : 4 ∣ P.q₀ := (by norm_num : 4 ∣ 18480).trans P.dvd_18480
  let u : (ZMod P.q₀)ˣ := ZMod.unitOfCoprime p hcop_q₀
  have h_o₀_eq : orderOf (-u) = D.o₀ p := by
    rw [o₀, ← orderOf_units]
    congr 1
  have h_row : P.placeRow D.towerExp (P.partner D.towerExp p e τ) = P.basePlace ↔
      D.baseInertiaDeg p ∣ e :=
    P.placeRow_partner_eq_basePlace_iff D.towerExp hcop e hτ_row
  have h_coord := congrArg
    (ZMod.castHom (P.q₀.dvd_mul_right (towerDeg D.towerExp)) (ZMod P.q₀))
    (P.placeCoord_partner D.towerExp hcop e τ)
  have h_cls_val : (P.placeClass (P.q₀.dvd_mul_right (towerDeg D.towerExp))
      (P.partner D.towerExp p e τ) : ZMod P.q₀) = -(p : ZMod P.q₀) ^ e := by
    have h1 : (P.placeClass (P.q₀.dvd_mul_right (towerDeg D.towerExp))
        (P.partner D.towerExp p e τ) : ZMod P.q₀) =
        -(p : ZMod P.q₀) ^ e * (P.placeClass (P.q₀.dvd_mul_right (towerDeg D.towerExp)) τ :
          ZMod P.q₀) := by
      simpa [Parameters.placeClass, ZMod.unitsMap_val] using h_coord
    rw [h1, hτ_cls, Units.val_one, mul_one]
  have h_cls : P.placeClass (P.q₀.dvd_mul_right (towerDeg D.towerExp))
      (P.partner D.towerExp p e τ) = 1 ↔ u ^ e = -1 := by
    rw [Units.ext_iff, Units.ext_iff, Units.val_one, Units.val_pow_eq_pow_val, Units.val_neg,
      Units.val_one, h_cls_val]
    change -(p : ZMod P.q₀) ^ e = 1 ↔ (p : ZMod P.q₀) ^ e = -1
    exact ⟨fun h ↦ neg_eq_iff_eq_neg.1 h, fun h ↦ by rw [h, neg_neg]⟩
  have h_iff := intrinsic_collision_iff (t := D.baseInertiaDeg p) (e := e) h4 hcop_q₀
  dsimp only at h_iff
  rw [h_o₀_eq] at h_iff
  rw [aPlaces, mem_filter_univ, h_row, h_cls]
  constructor
  · rintro ⟨hdvd, hu⟩
    have h_odd_q : Odd (e / D.baseInertiaDeg p) :=
      (Nat.odd_mul.1 ((Nat.mul_div_cancel' hdvd).symm ▸ he)).2
    exact (h_iff.1 ⟨⟨hdvd, h_odd_q⟩, hu⟩).2.2.1
  · intro hh_dvd
    have ht_odd : Odd (D.baseInertiaDeg p) :=
      Odd.of_dvd_nat he ((Nat.dvd_lcm_left _ _).trans hh_dvd)
    have ho_odd : Odd (D.o₀ p) :=
      Odd.of_dvd_nat he ((Nat.dvd_lcm_right _ _).trans hh_dvd)
    have hh_odd_q : Odd (e / D.firstReturnStep p) :=
      (Nat.odd_mul.1 ((Nat.mul_div_cancel' hh_dvd).symm ▸ he)).2
    have h_res := h_iff.2 ⟨ht_odd, ho_odd, hh_dvd, hh_odd_q⟩
    exact ⟨h_res.1.1, h_res.2⟩

/-- If `(τ, e)` is a collision at a prime `p` coprime to `P.q₁ D.towerExp`, then `p ≠ P.d`, `e` is
odd, and `D.firstReturnStep p ∣ e` (and `P.quadChar (primeBelow P.basePlace).asIdeal = -1`). -/
lemma IsCollision.ne_and_odd_and_dvd {p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    {S : Finset D.Φ} {τ : D.Φ} {e : ℕ} (hcop : p.Coprime (P.q₁ D.towerExp))
    (h : D.IsCollision p S τ e) :
    p ≠ P.d ∧ Odd e ∧ D.firstReturnStep p ∣ e := by
  have hτ : τ ∈ D.aPlaces := (mem_sdiff.1 h.2.2.1).1
  have hτ' : P.partner D.towerExp p e τ ∈ D.aPlaces := (mem_sdiff.1 h.2.2.2).1
  have h_ne : p ≠ P.d := D.ne_d_of_placeClass_eq ((mem_filter.1 hτ').2.2.trans (mem_filter.1 hτ).2.2.symm)
  have h_odd : Odd e := by
    rcases Nat.even_or_odd e with ⟨m, rfl⟩ | ho
    · exfalso
      have hq₀_dvd : P.q₀ ∣ D.q₁ := P.q₀.dvd_mul_right (towerDeg D.towerExp)
      have h4_q₀ : 4 ∣ P.q₀ := (by decide : 4 ∣ 18480).trans P.dvd_18480
      have h_coord : (P.placeCoord D.towerExp (P.partner D.towerExp p (m + m) τ) : ZMod D.q₁) =
          -(p : ZMod D.q₁) ^ (m + m) * (P.placeCoord D.towerExp τ : ZMod D.q₁) :=
        P.placeCoord_partner D.towerExp hcop (m + m) τ
      have h_q₀ := congrArg (ZMod.castHom hq₀_dvd (ZMod P.q₀)) h_coord
      have h1 : ZMod.castHom hq₀_dvd (ZMod P.q₀)
          (P.placeCoord D.towerExp (P.partner D.towerExp p (m + m) τ) : ZMod D.q₁) = 1 := by
        simpa [Parameters.placeClass, ZMod.unitsMap] using congrArg Units.val (mem_filter.1 hτ').2.2
      have h2 : ZMod.castHom hq₀_dvd (ZMod P.q₀) (P.placeCoord D.towerExp τ : ZMod D.q₁) = 1 := by
        simpa [Parameters.placeClass, ZMod.unitsMap] using congrArg Units.val (mem_filter.1 hτ).2.2
      simp only [map_mul, map_neg, map_pow, map_natCast, h1, h2, mul_one] at h_q₀
      have h4 := congrArg (ZMod.castHom h4_q₀ (ZMod 4)) h_q₀
      simp only [map_one, map_neg, map_pow, map_natCast] at h4
      have hp_odd : p % 2 = 1 := by
        have h2q₁ : 2 ∣ P.q₁ D.towerExp := P.two_dvd_q₀.trans (P.q₀.dvd_mul_right _)
        have hcop2 : p.Coprime 2 := hcop.coprime_dvd_right h2q₁
        exact Nat.odd_iff.1 (Nat.coprime_two_right.1 hcop2)
      have hp4_sq : ((p : ZMod 4) ^ 2) = 1 := by
        have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
        rcases hp4 with h | h
        · rw [← ZMod.natCast_mod p 4, h]; decide
        · rw [← ZMod.natCast_mod p 4, h]; decide
      rw [← two_mul, pow_mul, hp4_sq, one_pow] at h4
      exact absurd h4 (by decide)
    · exact ho
  exact ⟨h_ne, h_odd, (D.partner_mem_aPlaces_iff hcop h_odd τ hτ).1 hτ'⟩

/-- If `(τ, e)` is a collision at a prime `p` coprime to `P.q₁ D.towerExp`, then `q_ι = primeBelow P.basePlace`
satisfies `P.quadChar q_ι.asIdeal = -1` (since `f(q_ι) ∣ e`, `e(q_ι) = 1`, `p ≠ P.d`, and
`0 < P.localWeight q_ι e`). -/
lemma IsCollision.quadChar_eq_neg_one {p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    {S : Finset D.Φ} {τ : D.Φ} {e : ℕ} (hcop : p.Coprime (P.q₁ D.towerExp))
    (h : D.IsCollision p S τ e) :
    P.quadChar (primeBelow P.basePlace (p := p)).asIdeal = -1 := by
  obtain ⟨h_ne, -, h_dvd⟩ := h.ne_and_odd_and_dvd hcop
  have hf_dvd : (primeBelow P.basePlace (p := p)).asIdeal.inertiaDeg ℤ ∣ e :=
    (Nat.dvd_lcm_left _ _).trans h_dvd
  have hp_ndvd_discr : ¬(p : ℤ) ∣ NumberField.discr kBase := fun hdvd ↦ by
    have hp_q₁ : p ∣ P.q₁ D.towerExp :=
      ((prime_dvd_discrRad_iff kBase hp.out).2 hdvd).trans
        (P.discrRad_dvd_q₀.trans (P.q₀.dvd_mul_right _))
    exact hp.out.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hp_q₁)
  have he1 : (primeBelow P.basePlace (p := p)).asIdeal.ramificationIdx ℤ = 1 :=
    ramificationIdx_eq_one_of_not_dvd_discr hp_ndvd_discr (natCast_mem_primeBelow P.basePlace)
  rcases P.quadChar_prime_values (primeBelow P.basePlace (p := p)) with h0 | h1 | hm1
  · exfalso
    have hEq := (P.quadChar_prime_eq_zero_iff _).1 h0
    have hd_mem : (P.d : NumberField.RingOfIntegers kBase) ∈
        (primeBelow P.basePlace (p := p)).asIdeal := by
      rw [hEq]; exact P.isPrime_span_δ.2.2.2.1
    have hpd : p ∣ P.d := by
      have := (primeBelow P.basePlace (p := p)).natCast_mem_iff_dvd
        (natCast_mem_primeBelow P.basePlace) (n := P.d)
      exact this.1 hd_mem
    exact h_ne ((Nat.prime_dvd_prime_iff_eq hp.out P.d_prime).1 hpd)
  · exfalso
    have hwt : P.localWeight (primeBelow P.basePlace (p := p)) e = 0 := by
      rw [Parameters.localWeight, ite_eq_right h.1.ne', ite_eq_left hf_dvd, he1, h1, one_pow]
      norm_num
    linarith [h.2.1]
  · exact hm1

/-- Let `p` be a prime and `S` a set of infinite places of `E` (`D.Φ` is the type of these places,
`f` their number). If every collision has `e ≥ o`, then `collisionSum p S`, the sum of `a / p ^ e`
over the collisions, is at most `2 f a / p ^ o`; here `a = D.a` is the length of a long row. -/
lemma collisionSum_le {S : Finset D.Φ} {o : ℕ}
    (h_le : ∀ {τ : D.Φ} {e : ℕ}, D.IsCollision p S τ e → o ≤ e) :
    D.collisionSum p S ≤ 2 * D.f * D.a / p ^ o := by
  classical
  -- At each of the `f` places the series starts at `e = o`, and as `p ≥ 2` its terms are at most
  -- those of the geometric series with first term `a / p ^ o` and ratio `1 / 2`.
  have h_place (τ : D.Φ) :
      ∑' e : ℕ, ite (D.IsCollision p S τ e) (D.a / p ^ e : ℝ) 0 ≤ D.a / p ^ o * 2 := by
    set t : ℕ → ℝ := fun e ↦ ite (D.IsCollision p S τ e) (D.a / p ^ e : ℝ) 0
    have h_support : Function.support t ⊆ Set.range (o + ·) :=
      fun e he ↦ le.dest (by grind)
    have h_bound (e : ℕ) : ‖t (o + e)‖ ≤ D.a / p ^ o * 2 / 2 / 2 ^ e :=
      calc ‖t (o + e)‖ ≤ (D.a / p ^ o / p ^ e : ℝ) := by
            unfold t
            split <;> simp [pow_add, ← div_div]; positivity
        _ ≤ D.a / p ^ o / 2 ^ e := by gcongr; exact mod_cast q.1.two_le
        _ = _ := by ring
    grw [← (add_right_injective o).tsum_eq h_support, le_norm_self (tsum _)]
    exact tsum_of_norm_bounded (hasSum_geometric_two' _) h_bound
  grw [collisionSum, h_place]
  simp [field]

/-- Let the prime `p` be below `x₁`, coprime to `P.q₁ D.towerExp`, and not exceptional. Then
`m * collisionSum p ∅ ≤ loss p`. Wired directly through `intrinsic_nonexceptional_collision_le`. -/
lemma mul_collisionSum_le_loss (hcop : p.Coprime (P.q₁ D.towerExp))
    (h_not_exceptional : ¬D.IsExceptional p) :
    D.m * D.collisionSum p ∅ ≤ D.loss p := by
  classical
  grw [loss, ← (D.le_of_hasLogBound : 2 ≤ D.logB ^ 2)]
  split
  · grw [collisionSum_le (o := 1) (fun hc ↦ hc.1)]
    grind
  · rename_i h_not_pm
    by_cases h_exists : ∃ (τ : D.Φ) (e : ℕ), D.IsCollision p ∅ τ e
    · obtain ⟨τ₀, e₀, hc₀⟩ := h_exists
      obtain ⟨h_ne, h_odd₀, h_dvd₀⟩ := hc₀.ne_and_odd_and_dvd hcop
      have h_qc : P.quadChar (primeBelow P.basePlace (p := p)).asIdeal = -1 :=
        hc₀.quadChar_eq_neg_one hcop
      have hh_odd : Odd (D.firstReturnStep p) := Odd.of_dvd_nat h_odd₀ h_dvd₀
      have hr_lt : Nat.clog p D.m < D.firstReturnStep p := by
        by_contra h_le
        exact h_not_exceptional ⟨h_qc, h_ne, h_not_pm, hh_odd, not_lt.1 h_le⟩
      set h : ℕ := D.firstReturnStep p
      have h_inj : Function.Injective (fun j : ℕ ↦ h * (2 * j + 1)) := fun j₁ j₂ h_eq ↦ by
        have := Nat.eq_of_mul_eq_mul_left hh_odd.pos h_eq
        omega
      have h_summ_j : Summable (fun j : ℕ ↦ (D.a : ℝ) / (p : ℝ) ^ (h * (2 * j + 1))) := by
        have hp1 : (1 : ℝ) < (p : ℝ) ^ (2 * h) :=
          one_lt_pow₀ (mod_cast q.out.one_lt) (by have := hh_odd.pos; omega)
        have h_eq : (fun j : ℕ ↦ (D.a : ℝ) / (p : ℝ) ^ (h * (2 * j + 1))) =
            fun j : ℕ ↦ ((D.a : ℝ) / (p : ℝ) ^ h) * (((p : ℝ) ^ (2 * h))⁻¹) ^ j := by
          ext j
          have hexp : h * (2 * j + 1) = (2 * h) * j + h := by ring
          rw [hexp, pow_add, pow_mul, inv_pow, ← div_eq_mul_inv, div_div, mul_comm ((p : ℝ) ^ h)]
        rw [h_eq]
        exact (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp1)).mul_left _
      have h_place (τ : D.Φ) :
          (D.m : ℝ) * (∑' e : ℕ, if D.IsCollision p ∅ τ e then (D.a / p ^ e : ℝ) else 0) ≤
            2 * D.a / p := by
        let t : ℕ → ℝ := fun e ↦ if D.IsCollision p ∅ τ e then (D.a / p ^ e : ℝ) else 0
        have h_supp : Function.support t ⊆ Set.range (fun j : ℕ ↦ h * (2 * j + 1)) := by
          intro e he
          have hc : D.IsCollision p ∅ τ e := by
            by_contra hnc; exact he (by simp [t, hnc])
          obtain ⟨-, h_odd_e, h_dvd_e⟩ := hc.ne_and_odd_and_dvd hcop
          have h_odd_q : Odd (e / h) :=
            (Nat.odd_mul.1 ((Nat.mul_div_cancel' h_dvd_e).symm ▸ h_odd_e)).2
          obtain ⟨j, hj⟩ := h_odd_q
          exact ⟨j, by dsimp only; rw [← hj, Nat.mul_div_cancel' h_dvd_e]⟩
        have h_tsum_le : ∑' e : ℕ, t e ≤ ∑' j : ℕ, (D.a : ℝ) / (p : ℝ) ^ (h * (2 * j + 1)) := by
          rw [← h_inj.tsum_eq h_supp]
          refine (h_summ_j.of_nonneg_of_le (fun j ↦ by simp only [t]; split_ifs <;> positivity)
            (fun j ↦ by simp only [t]; split_ifs <;> [exact le_rfl; positivity])).tsum_le_tsum
            (fun j ↦ by simp only [t]; split_ifs <;> [exact le_rfl; positivity]) h_summ_j
        calc (D.m : ℝ) * (∑' e : ℕ, t e)
            ≤ (D.m : ℝ) * (∑' j : ℕ, (D.a : ℝ) / (p : ℝ) ^ (h * (2 * j + 1))) :=
              mul_le_mul_of_nonneg_left h_tsum_le (Nat.cast_nonneg _)
          _ ≤ 2 * D.a / p :=
              intrinsic_nonexceptional_collision_le q.out.two_le hr_lt (Nat.cast_nonneg D.a)
      rw [collisionSum, mul_sum]
      calc ∑ τ : D.Φ, (D.m : ℝ) *
              (∑' e : ℕ, if D.IsCollision p ∅ τ e then (D.a / p ^ e : ℝ) else 0)
          ≤ ∑ _τ : D.Φ, (2 * (D.a : ℝ) / p) := sum_le_sum fun τ _ ↦ h_place τ
        _ = D.f * 2 * (D.a / p * 1) := by simp [f, Core.numInfPlaces]; ring
    · push Not at h_exists
      have h_zero : D.collisionSum p ∅ = 0 := by
        simp [collisionSum, h_exists]
      rw [h_zero, mul_zero]
      positivity

/-- The least height `k` of a low column is below `n_{j+1}`. -/
lemma k_mem_range_n_succ (j : ℕ) : D.k ∈ range (D.n (j + 1)) := by simp [n]

variable {j : ℕ}

/-- The number `lowBoxes j σ` of boxes in the low columns at `σ` is at least `k w`, where
`w = D.weight σ` and `k` is the least height of a low column: the columns of height `k` alone have
that many boxes. -/
lemma mul_weight_le_lowBoxes (j : ℕ) (σ : D.Φ) : D.k * (D.weight σ : ℝ) ≤ D.lowBoxes j σ := by
  have h_single : D.k * (if D.k = 1 then 0 else D.columnCount σ D.k) ≤ D.lowBoxes j σ :=
    single_le_sum (f := fun h : ℕ ↦ h * if h = 1 then 0 else D.columnCount σ h) (by simp)
      (k_mem_range_n_succ j)
  grw [← h_single, weight_le_liftWeight_sub _ 1]
  rify
  gcongr
  norm_cast
  grind [columnCount]

/-- Let `j < m`, with `m = D.m` the number of lifts, and `σ : D.Φ` an infinite place of `E`. The
number `D.lowColumns j σ` of columns at `σ` of height below `n_{j+1}` and other than `1` is at most
`D.weight σ + x ^ 60`, where `x` is the scale `D.x`: there are about `D.weight σ` of height `k` and
at most `D.gap` of every other height. -/
lemma lowColumns_le (hj : j < D.m) (σ : D.Φ) :
    D.lowColumns j σ ≤ (D.weight σ : ℝ) + D.x ^ 60 := by
  -- The size of the rank, as an instance for `D.le_of_hasLogBound`, which compares orders of
  -- magnitude.
  have := D.hasLogUpper_of_le (D.n_mono hj)
  calc (D.lowColumns j σ : ℝ) ≤ D.liftWeight 1 σ + D.n (j + 1) * D.gap := by
        grw [lowColumns, columnCount_le]
        simp [k_mem_range_n_succ j, sum_add_distrib]
    _ ≤ D.weight σ + D.x ^ 60 := by
        grw [D.liftWeight_le_weight_add D.nat_le_of_hasLogBound, add_assoc]
        exact add_le_add le_rfl D.le_of_hasLogBound

/-- For `j < D.m`, the number `D.lowBoxes j σ` of boxes in the columns at `σ` of height below
`n_{j+1}` and different from `1` is at most `D.k * D.weight σ + D.x ^ 60`. -/
lemma lowBoxes_le (hj : j < D.m) (σ : D.Φ) :
    D.lowBoxes j σ ≤ D.k * (D.weight σ : ℝ) + D.x ^ 60 := by
  have := D.hasLogUpper_of_le (D.n_mono hj)
  calc (D.lowBoxes j σ : ℝ) ≤
        D.k * D.liftWeight 1 σ + (D.n (j + 1) * (D.n (j + 1) - 1) / 2 : ℕ) * D.gap := by
        grw [lowBoxes, columnCount_le]
        simp [k_mem_range_n_succ j, mul_add, sum_add_distrib, ← sum_mul, sum_range_id]
    _ ≤ D.k * D.weight σ + D.x ^ 60 := by
        grw [D.liftWeight_le_weight_add D.nat_le_of_hasLogBound, Nat.div_le_self, sub_le, mul_add,
          add_assoc]
        exact add_le_add le_rfl D.le_of_hasLogBound

/-- For `j < m` and an infinite place `σ` of weight `w = D.weight σ` (that is `a / x` at a `b`-place
and `a / x₁` at any other): the number of boxes in the low columns lies between `k w` and
`k w + x ^ 60`, and the number of low columns is at most `w + x ^ 60`. -/
lemma lowColumns_lowBoxes_bounds (hj : j < D.m) (σ : D.Φ) :
    D.k * (D.weight σ : ℝ) ≤ D.lowBoxes j σ ∧
    D.lowColumns j σ ≤ (D.weight σ : ℝ) + D.x ^ 60 ∧
    D.lowBoxes j σ ≤ D.k * (D.weight σ : ℝ) + D.x ^ 60 :=
  ⟨mul_weight_le_lowBoxes j σ, lowColumns_le hj σ, lowBoxes_le hj σ⟩

/-- For `j < D.m`, the number `boxes D.columnCount (D.n (j + 1))` of boxes in the columns of height
below `D.n (j + 1)` equals `D.a` times the number of a-places `D.aPlaces`, plus the sum over `σ` of
`D.lowBoxes j σ`, the boxes in columns at `σ` of height below `D.n (j + 1)` other than `1`. -/
lemma boxes_eq_aPlaces_add_low :
    (boxes D.columnCount (D.n (j + 1)) : ℝ) = #D.aPlaces * D.a + ∑ σ : D.Φ,
      (D.lowBoxes j σ : ℝ) := by
  have h_one : 1 < D.n (j + 1) := by grind [n]
  have h_split (σ : D.Φ) (h : ℕ) : h * D.columnCount σ h =
      (if h = 1 then if σ ∈ D.aPlaces then D.a else 0 else 0) + h * if h = 1 then 0 else
        D.columnCount σ h := by
    split_ifs <;> simp_all [columnCount]
  simp_rw [boxes, h_split, sum_add_distrib]
  simp [lowBoxes, h_one]

/-- The boxes removed with the columns of height one at the places of `S` are the `a` boxes at each
a-place in `S`. -/
lemma boxes_sub_boxes_eraseHeightOne (S : Finset D.Φ) :
    (boxes D.columnCount (D.n (j + 1)) - boxes (eraseHeightOne D.columnCount S) (D.n (j + 1)) : ℝ)
      =
      #(D.aPlaces ∩ S) * D.a := by
  have h_card : (#D.aPlaces : ℝ) = #(D.aPlaces \ S) + #(D.aPlaces ∩ S) :=
    mod_cast (card_sdiff_add_card_inter D.aPlaces S).symm
  simp [-Nat.cast_sum, boxes_eq_aPlaces_add_low (j := j), boxes_eq_sum,
    heightOneColumns_eraseHeightOne, lowBoxCount_eraseHeightOne, sum_add_distrib, h_card,
    add_mul, sum_ite_mem, -mem_sdiff]

omit [PadicPlace p] in
/-- Let `p` be a prime and `j < m`, the number of lifts. The diagram at an infinite place `τ` of `E`
has `D.columnCount τ h` columns of height `h`. Let `B` be the number of boxes of these diagrams, at
all places, in the columns of height below the rank `n_{j+1} = D.n (j + 1)`. Then
`1 + log_p (max B 1)` is at most `(log b) ^ 2`, where `b` is the largest scale of the data and
`log b = D.logB`. -/
lemma one_add_logb_boxes_le (hj : j < D.m) :
    1 + logb p (max (boxes D.columnCount (D.n (j + 1))) 1 : ℕ) ≤ D.logB ^ 2 := by
  have h_low (σ : D.Φ) : (D.lowBoxes j σ : ℝ) ≤ D.M :=
    (lowBoxes_le hj σ).trans D.le_of_hasLogBound
  have h_boxes : ((max (boxes D.columnCount (D.n (j + 1))) 1 : ℕ) : ℝ) ≤ D.f * D.a + D.f * D.M +
    1 := by
    grw [max_le_add_of_nonneg (Nat.zero_le _) zero_le_one, cast_add_one,
      boxes_eq_aPlaces_add_low,
      h_low, card_le_univ]
    simp [f, Core.numInfPlaces]
  have h_log : 1 / 2 ≤ Real.log p := by
    grw [← q.out.two_le]
    linarith [Real.log_two_gt_d9]
  calc _ ≤ 1 + Real.log (D.f * D.a + D.f * D.M + 1) / (1 / 2) := by
        grw [logb, ← h_log, h_boxes]
    _ ≤ D.logB ^ 2 := D.le_of_hasLogBound

omit [Fact p.Prime] [PadicPlace p] in
/-- At `p = P.d`, the exponent-zero deduction term between `τ` and `-τ = P.partner D.towerExp P.d 0 τ`
is at most `3 a / (d m)`, because `τ` and `-τ` are neither both `a`-places nor both `b`-places. -/
lemma deductionTerm_zero_le [PadicPlace P.d] (hj : j < D.m) (S : Finset D.Φ) (τ : D.Φ) :
    deductionTerm P.d (eraseHeightOne D.columnCount S) (D.n (j + 1)) ∅ τ
        (P.partner D.towerExp P.d 0 τ) 0 ≤
      3 * (D.a / P.d / D.m) := by
  set τ' : D.Φ := P.partner D.towerExp P.d 0 τ
  have h_class : P.placeClass ⟨towerDeg D.towerExp, rfl⟩ τ' ≠ P.placeClass
    ⟨towerDeg D.towerExp, rfl⟩ τ :=
    fun h_eq ↦ D.ne_d_of_placeClass_eq h_eq rfl
  set u : ℝ := D.a / P.d / D.m
  have h_columns (σ : D.Φ) : (D.lowColumns j σ : ℝ) ≤ u :=
    (lowColumns_le hj σ).trans D.le_of_hasLogBound
  have h_boxes (σ : D.Φ) (hσ : σ ∉ D.bPlaces) : (D.lowBoxes j σ : ℝ) ≤ u :=
    (lowBoxes_le hj σ).trans (by simpa [cast_weight, hσ] using D.le_of_hasLogBound)
  rw [deductionTerm_empty, pow_zero, div_one, div_one, div_one,
    heightOneColumns_eraseHeightOne, heightOneColumns_eraseHeightOne,
    lowColumnCount_eraseHeightOne, lowColumnCount_eraseHeightOne,
    lowBoxCount_eraseHeightOne, lowBoxCount_eraseHeightOne]
  have h_rows : min (if τ ∈ D.aPlaces \ S then (D.a : ℝ) else 0)
      ((if τ' ∈ D.aPlaces \ S then (D.a : ℝ) else 0) + D.lowColumns j τ') ≤ u := by
    obtain h_not | h_not : τ ∉ D.aPlaces ∨ τ' ∉ D.aPlaces := by grind [aPlaces]
    · exact min_le_of_left_le (by simp [h_not]; positivity)
    · exact min_le_of_right_le (by simpa [h_not] using h_columns τ')
  have h_min : min (D.lowBoxes j τ : ℝ) (D.lowBoxes j τ') ≤ u := by
    obtain h_not | h_not : τ ∉ D.bPlaces ∨ τ' ∉ D.bPlaces := by grind [placeClass_of_mem_bPlaces]
    · exact min_le_of_left_le (h_boxes τ h_not)
    · exact min_le_of_right_le (h_boxes τ' h_not)
  have h_cast (σ : D.Φ) : (↑(if σ ∈ D.aPlaces \ S then D.a else 0) : ℝ) =
      if σ ∈ D.aPlaces \ S then (D.a : ℝ) else 0 := by split_ifs <;> simp
  rw [h_cast τ, h_cast τ']
  linarith [h_columns τ]

omit [PadicPlace p] in
/-- **R11 §8 eq. (14)→(15) per-edge error size bound:** for any enlarged-diagram polynomial defect
`0 ≤ H ≤ D.x ^ 100`, any `j < D.m`, and any prime `p < D.x₁`, the explicit R11 §8 eq. (14)
per-edge error `E_{p, j}` satisfies `E_{p, j} ≤ 3 * D.f * (D.a / p / D.m)`. -/
lemma edgeError_le (hj : j < D.m) (hp_lt : (p : ℝ) < D.x₁) {H : ℝ} (hH0 : 0 ≤ H)
    (hH : H ≤ D.x ^ 100) :
    D.f * (D.b + H) / ((p : ℝ) - 1) +
        2 * D.f * H * Nat.clog p ⌈D.x₁⌉₊ +
        D.f * D.n (j + 1) ^ 3 * (1 + Real.logb p (max (boxes D.columnCount (D.n (j + 1))) 1 : ℕ)) ≤
      3 * D.f * (D.a / p / D.m) := by
  have := D.hasLogUpper_of_le (D.n_mono hj)
  have hp_size : D.HasLogUpper p D.logX₁ := D.hasLogUpper_of_le_of_nonneg hp_lt.le p.cast_nonneg
  set u : ℝ := D.a / p / D.m with hu
  have h_inv : (1 / ((p : ℝ) - 1) : ℝ) ≤ 2 / p := by
    rw [div_le_div_iff₀] <;> linarith [show (2 : ℝ) ≤ p from mod_cast q.out.two_le]
  have h_x100 : D.x ^ 100 ≤ D.x₁ :=
    (pow_le_pow_right₀ (D.le_of_hasLogBound : 1 ≤ D.x) (by norm_num : 100 ≤ 1000000)).trans
      D.x_pow_le_x₁
  have h_term1 : (D.b + H) / ((p : ℝ) - 1) ≤ u := by
    have h_div : (D.b + H) / ((p : ℝ) - 1) ≤ 2 / p * (D.b + D.x₁) := by
      rw [div_eq_mul_inv, mul_comm (D.b + H), ← one_div]
      exact mul_le_mul h_inv (add_le_add le_rfl (hH.trans h_x100)) (by positivity) (by positivity)
    refine h_div.trans ?_
    rw [hu, div_mul_eq_mul_div, div_right_comm]
    exact div_le_div_of_nonneg_right (D.le_of_hasLogBound : 2 * (D.b + D.x₁) ≤ D.a / D.m)
      p.cast_nonneg
  have h_term2 : 2 * H * Nat.clog p ⌈D.x₁⌉₊ ≤ u := by
    have h1_le : (1 : ℝ) ≤ D.x₁ := D.le_of_hasLogBound
    have hclog : (Nat.clog p ⌈D.x₁⌉₊ : ℝ) ≤ 2 * D.x₁ := by
      have h1 : Nat.clog p ⌈D.x₁⌉₊ ≤ ⌈D.x₁⌉₊ :=
        clog_le_of_le_pow (Nat.lt_pow_self q.out.one_lt).le
      linarith [(Nat.cast_le.2 h1).trans (Nat.ceil_lt_add_one (HasLogBound.pos D).le).le]
    have h_nn : (0 : ℝ) ≤ Nat.clog p ⌈D.x₁⌉₊ := Nat.cast_nonneg _
    have h_mul : 2 * H * Nat.clog p ⌈D.x₁⌉₊ ≤ 4 * D.x₁ ^ 2 := by
      have hH_x1 : H ≤ D.x₁ := hH.trans h_x100
      calc 2 * H * Nat.clog p ⌈D.x₁⌉₊ ≤ 2 * D.x₁ * (2 * D.x₁) := by gcongr
        _ = 4 * D.x₁ ^ 2 := by ring
    exact h_mul.trans <|
      (D.le_of_hasLogBound : 4 * D.x₁ ^ 2 ≤ D.a / D.x₁ / D.m).trans
        (div_le_div_of_nonneg_right
          (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Nat.cast_pos.2 q.out.pos) hp_lt.le)
          (Nat.cast_nonneg _))
  have h_term3 :
      D.n (j + 1) ^ 3 * (1 + Real.logb p (max (boxes D.columnCount (D.n (j + 1))) 1 : ℕ)) ≤ u := by
    grw [one_add_logb_boxes_le hj]
    exact D.le_of_hasLogBound
  have hf_nn : (0 : ℝ) ≤ D.f := Nat.cast_nonneg _
  have h1 := mul_le_mul_of_nonneg_left h_term1 hf_nn
  have h2 := mul_le_mul_of_nonneg_left h_term2 hf_nn
  have h3 := mul_le_mul_of_nonneg_left h_term3 hf_nn
  have h1' : D.f * (D.b + H) / ((p : ℝ) - 1) = D.f * ((D.b + H) / ((p : ℝ) - 1)) := by ring
  have h2' : 2 * (D.f : ℝ) * H * Nat.clog p ⌈D.x₁⌉₊ = D.f * (2 * H * Nat.clog p ⌈D.x₁⌉₊) := by ring
  have h3' : (D.f : ℝ) * D.n (j + 1) ^ 3 *
      (1 + Real.logb p (max (boxes D.columnCount (D.n (j + 1))) 1 : ℕ)) =
      D.f * (D.n (j + 1) ^ 3 *
        (1 + Real.logb p (max (boxes D.columnCount (D.n (j + 1))) 1 : ℕ))) := by ring
  linarith

/-- For `p.Coprime (P.q₁ D.towerExp)` and `σ` in `row(P.basePlace)` (or `y = D.weight σ`),
the reading-level local prime sum `D.localPrimeSumAtReading p (primeBelow (realPlaceGaloisClosureC P.F)) y σ`
equals the exact `P.frobPatternWeight`-weighted `tsum` over positive exponents `e`. -/
lemma localPrimeSumAtReading_primeBelow_eq_tsum_frobPatternWeight
    (hcop : p.Coprime (P.q₁ D.towerExp)) {y : ℝ} {σ : D.Φ}
    (hσ : P.placeRow D.towerExp σ = P.basePlace ∨ y = D.weight σ) :
    D.localPrimeSumAtReading p (primeBelow (realPlaceGaloisClosureC P.F) (p := p)) y σ =
      ∑' e : ℕ, if 0 < e then P.frobPatternWeight D.towerExp p σ e *
        (y / (p : ℝ) ^ e - D.weight (P.partner D.towerExp p e σ))⁺ else 0 := by
  have hp_not_dvd : ¬p ∣ P.q₁ D.towerExp := q.out.coprime_iff_not_dvd.1 hcop
  have hp_discr : ¬(p : ℤ) ∣ NumberField.discr kBase := fun hdvd ↦
    hp_not_dvd (((prime_dvd_discrRad_iff kBase q.out).2 hdvd).trans
      (P.discrRad_dvd_q₀.trans (P.q₀.dvd_mul_right _)))
  rw [localPrimeSumAtReading, P.comap_toMaxReal_primeBelow_eq]
  refine tsum_congr fun e ↦ ?_
  rcases e.eq_zero_or_pos with rfl | he
  · simp [P.frobPartnerWeight_zero]
  · simp only [he, ite_true]
    rcases hσ with hrow | rfl
    · rw [P.frobPatternWeight_eq_frobPartnerWeight hp_not_dvd hp_discr he σ, hrow,
        D.weight_partner_eq_partnerWeightAtDeg hcop he hrow, baseInertiaDeg]
    · by_cases hrow : P.placeRow D.towerExp σ = P.basePlace
      · rw [P.frobPatternWeight_eq_frobPartnerWeight hp_not_dvd hp_discr he σ, hrow,
          D.weight_partner_eq_partnerWeightAtDeg hcop he hrow, baseInertiaDeg]
      · have h_not_b : σ ∉ D.bPlaces := fun hb ↦ hrow (D.placeRow_of_mem_bPlaces σ hb)
        have hw_le : (D.weight σ : ℝ) ≤ D.a / D.x₁ := by
          rw [D.cast_weight, ite_eq_right h_not_b]
        have hp_pow : (1 : ℝ) ≤ (p : ℝ) ^ e := one_le_pow₀ (mod_cast q.out.one_lt.le)
        have h_rhs : ((D.weight σ : ℝ) / (p : ℝ) ^ e -
            D.weight (P.partner D.towerExp p e σ))⁺ = 0 := by
          refine posPart_eq_zero.2 (sub_nonpos.2 ?_)
          calc (D.weight σ : ℝ) / (p : ℝ) ^ e ≤ D.weight σ := div_le_self (Nat.cast_nonneg _) hp_pow
            _ ≤ D.a / D.x₁ := hw_le
            _ ≤ D.weight _ := (D.weight_mem_Icc _).1
        have h_lhs : ((D.weight σ : ℝ) / (p : ℝ) ^ e -
            D.partnerWeightAtDeg ((primeBelow P.basePlace (p := p)).asIdeal.inertiaDeg ℤ)
              (p ^ e) σ)⁺ = 0 := by
          refine posPart_eq_zero.2 (sub_nonpos.2 ?_)
          have hpw : D.partnerWeightAtDeg ((primeBelow P.basePlace (p := p)).asIdeal.inertiaDeg ℤ)
              (p ^ e) σ = D.offWeight := by
            simp [partnerWeightAtDeg, hrow]
          rw [hpw]
          calc (D.weight σ : ℝ) / (p : ℝ) ^ e ≤ D.weight σ := div_le_self (Nat.cast_nonneg _) hp_pow
            _ = D.offWeight := by rw [D.weight_eq_ite, ite_eq_right h_not_b]
        rw [h_lhs, h_rhs, mul_zero, mul_zero]

open scoped Classical in
/-- The source-dependent weighted collision cost is bounded by the unweighted
sum over returning long rows used in the coarse chain estimate. -/
lemma frob_collisionSumOnWeight_le (hcop : p.Coprime (P.q₁ D.towerExp)) (S : Finset D.Φ) :
    collisionSumOnWeight p (P.partner D.towerExp p) (P.frobPatternWeight D.towerExp p)
        D.aPlaces D.a S ≤ D.collisionSum p S := by
  classical
  have hp_not_dvd : ¬p ∣ P.q₁ D.towerExp := q.out.coprime_iff_not_dvd.1 hcop
  have hp_discr : ¬(p : ℤ) ∣ NumberField.discr kBase := fun hdvd ↦
    hp_not_dvd (((prime_dvd_discrRad_iff kBase q.out).2 hdvd).trans
      (P.discrRad_dvd_q₀.trans (P.q₀.dvd_mul_right _)))
  have h_summ_univ : Summable fun e : ℕ ↦ if 0 < e then (p : ℝ)⁻¹ ^ e else 0 := by
    simpa using summable_inv_pow_pos_on p Set.univ
  rw [collisionSum, collisionSumOnWeight]
  rw [← sum_subset (subset_univ (D.aPlaces \ S)) (fun τ _ hτ ↦ by
    have : ∀ e, ¬D.IsCollision p S τ e := fun e hc ↦ hτ hc.2.2.1
    simp [this])]
  refine sum_le_sum fun τ hτ ↦ ?_
  have hτ_row : P.placeRow D.towerExp τ = P.basePlace := (mem_filter.1 (mem_sdiff.1 hτ).1).2.1
  have h_summ_rhs : Summable fun e : ℕ ↦ if D.IsCollision p S τ e then (D.a / (p : ℝ) ^ e) else 0 := by
    refine Summable.of_nonneg_of_le (fun e ↦ by split_ifs <;> positivity) (fun e ↦ ?_)
      (h_summ_univ.mul_left (D.a : ℝ))
    by_cases hc : D.IsCollision p S τ e
    · simp [hc, hc.1, inv_pow, ← div_eq_mul_inv]
    · simp only [hc, ite_false]
      split_ifs <;> positivity
  have h_wt_eq (e : ℕ) (he : 0 < e) (hret : P.partner D.towerExp p e τ ∈ D.aPlaces \ S) :
      P.frobPatternWeight D.towerExp p τ e = P.localWeight (primeBelow P.basePlace (p := p)) e := by
    have hret_row : P.placeRow D.towerExp (P.partner D.towerExp p e τ) = P.basePlace :=
      (mem_filter.1 (mem_sdiff.1 hret).1).2.1
    have hfdvd : (primeBelow P.basePlace (p := p)).asIdeal.inertiaDeg ℤ ∣ e :=
      (P.placeRow_partner_eq_basePlace_iff D.towerExp hcop e hτ_row).1 hret_row
    simpa only [hτ_row] using
      P.frobPatternWeight_eq_localWeight_of_inertiaDeg_dvd τ hp_discr he (by rwa [hτ_row])
  have h_term_le (e : ℕ) :
      (if 0 < e ∧ P.partner D.towerExp p e τ ∈ D.aPlaces \ S then
          P.frobPatternWeight D.towerExp p τ e * (D.a / (p : ℝ) ^ e) else 0) ≤
        if D.IsCollision p S τ e then (D.a / (p : ℝ) ^ e) else 0 := by
    split_ifs with h1 h2
    · exact mul_le_of_le_one_left (by positivity) (P.frobPatternWeight_le_one D.towerExp p τ e)
    · have hwt0 : P.frobPatternWeight D.towerExp p τ e = 0 := le_antisymm
        (not_lt.1 fun hpos ↦ h2 ⟨h1.1, by rwa [← h_wt_eq e h1.1 h1.2], hτ, h1.2⟩)
        (P.frobPatternWeight_nonneg D.towerExp p τ e)
      rw [hwt0, zero_mul]
    · positivity
    · exact le_rfl
  have h_summ_lhs : Summable fun e : ℕ ↦
      if 0 < e ∧ P.partner D.towerExp p e τ ∈ D.aPlaces \ S then
        P.frobPatternWeight D.towerExp p τ e * (D.a / (p : ℝ) ^ e) else 0 :=
    Summable.of_nonneg_of_le
      (fun e ↦ by
        split_ifs
        · exact mul_nonneg (P.frobPatternWeight_nonneg D.towerExp p τ e) (by positivity)
        · exact le_rfl)
      h_term_le h_summ_rhs
  exact h_summ_lhs.tsum_le_tsum h_term_le h_summ_rhs

open scoped Classical in
/-- The gain comparison retaining the actual source-dependent collision weights of
the charged jet bound before majorizing them by unit weights. -/
lemma le_frobDivisibilityBound_weightedCollision (hj : j < D.m) (hp_lt : (p : ℝ) < D.x₁)
    (hcop : p.Coprime (P.q₁ D.towerExp)) (S : Finset D.Φ) :
    D.gainAtReading p (primeBelow (realPlaceGaloisClosureC P.F) (p := p)) / D.m -
        collisionSumOnWeight p (P.partner D.towerExp p) (P.frobPatternWeight D.towerExp p)
          D.aPlaces D.a S +
        (if D.IsExceptional p then (1 : ℝ) else 0) * #(D.aPlaces ∩ S) * (D.a / D.x₁) -
        D.f * D.logB ^ 2 * (D.a / p) / D.m ≤
      D.frobDivisibilityBound p j S := by
  classical
  set u : ℝ := D.a / p / D.m with hu
  have hp_not_dvd : ¬p ∣ P.q₁ D.towerExp := q.out.coprime_iff_not_dvd.1 hcop
  have hp_discr : ¬(p : ℤ) ∣ NumberField.discr kBase := fun hdvd ↦
    hp_not_dvd (((prime_dvd_discrRad_iff kBase q.out).2 hdvd).trans
      (P.discrRad_dvd_q₀.trans (P.q₀.dvd_mul_right _)))
  let wt : D.Φ → ℕ → ℝ := P.frobPatternWeight D.towerExp p
  let w0 : D.Φ → ℝ := fun τ ↦ P.frobPatternWeight D.towerExp p τ 0
  let e₀ : ℕ := if D.IsExceptional p then D.firstReturnStep p else 1
  have he₀_pos : 0 < e₀ := by
    unfold e₀
    split_ifs with hexc
    · exact hexc.2.2.2.1.pos
    · exact Nat.one_pos
  have he₀_le : (p : ℝ) ^ e₀ ≤ D.x₁ := by
    unfold e₀
    split_ifs with hexc
    · set r : ℕ := D.ceilLogLifts p
      have h_le_r : D.firstReturnStep p ≤ r := hexc.2.2.2.2
      have hr_pos : 0 < r := hexc.2.2.2.1.pos.trans_le h_le_r
      obtain hr1 | hr2 : r = 1 ∨ 2 ≤ r := by omega
      · have hh1 : D.firstReturnStep p = 1 := by have := hexc.2.2.2.1.pos; omega
        simpa [hh1] using hp_lt.le
      · have h_pred_lt : p ^ (r - 1) < D.m := by
          by_contra h_ge
          have h_le : r ≤ r - 1 := Nat.clog_le_of_le_pow (not_lt.1 h_ge)
          omega
        have hp_lt_m : p < D.m :=
          (Nat.le_self_pow (by omega : r - 1 ≠ 0) p).trans_lt h_pred_lt
        have h_pow_le : p ^ D.firstReturnStep p ≤ D.m ^ 2 := by
          calc p ^ D.firstReturnStep p ≤ p ^ r := Nat.pow_le_pow_right q.out.pos h_le_r
            _ = p ^ (r - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel hr_pos]
            _ ≤ D.m * D.m := Nat.mul_le_mul h_pred_lt.le hp_lt_m.le
            _ = D.m ^ 2 := (sq D.m).symm
        calc (p : ℝ) ^ D.firstReturnStep p ≤ (D.m : ℝ) ^ 2 := by exact_mod_cast h_pow_le
          _ ≤ D.x₁ := D.lt_of_hasLogBound.le
    · simpa using hp_lt.le
  have h_one (τ : D.Φ) : (heightOneColumns D.columnCount (D.n (j + 1)) τ : ℝ) =
      if τ ∈ D.aPlaces then (D.a : ℝ) else 0 := by
    have h1 : 1 < D.n (j + 1) := by grind [n]
    by_cases hτ : τ ∈ D.aPlaces <;> simp [heightOneColumns, columnCount, h1, hτ]
  have h_lowBox (τ : D.Φ) : lowBoxCount D.columnCount (D.n (j + 1)) τ = D.lowBoxes j τ := rfl
  have h_lowCol (τ : D.Φ) : lowColumnCount D.columnCount (D.n (j + 1)) τ = D.lowColumns j τ := rfl
  have h_gen := clippedGainOnWeight_sub_le_divisibilityBoundOnWeight
    (p := p) (pr := P.partner D.towerExp p) (κ := D.columnCount) (N := D.n (j + 1))
    (wt := wt) (w0 := w0) (B := 1) (fun τ e ↦ P.frobPatternWeight_nonneg D.towerExp p τ e)
    (fun τ e ↦ P.frobPatternWeight_le_one D.towerExp p τ e) (A := D.aPlaces) (V := S)
    (a := D.a) (k := D.k) (x₁ := D.x₁) (H := D.x ^ 60)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (HasLogBound.pos D) (by positivity)
    (w := fun τ ↦ (D.weight τ : ℝ)) (fun τ ↦ (D.weight_mem_Icc τ).1)
    (fun τ ↦ D.le_of_hasLogBound) h_one
    (fun τ ↦ by rw [h_lowBox]; exact mul_weight_le_lowBoxes j τ)
    (fun τ ↦ by rw [h_lowBox]; exact lowBoxes_le hj τ)
    (fun τ ↦ by rw [h_lowCol]; exact lowColumns_le hj τ)
    (fun _ ↦ e₀) (fun _ _ ↦ he₀_pos) (fun _ _ ↦ he₀_le)
  have h_gain_eq :
      D.gainAtReading p (primeBelow (realPlaceGaloisClosureC P.F) (p := p)) / D.m =
        clippedGainOnWeight p (P.partner D.towerExp p) wt D.aPlaces D.a D.k
          (fun τ ↦ (D.weight τ : ℝ)) := by
    rw [gainAtReading, mul_div_cancel_left₀ _ (HasLogBound.pos D).ne', clippedGainOnWeight]
    congr 1
    · refine sum_congr rfl fun τ hτ ↦
        D.localPrimeSumAtReading_primeBelow_eq_tsum_frobPatternWeight hcop
          (.inl (mem_filter.1 hτ).2.1)
    · congr 1
      refine sum_congr rfl fun σ _ ↦
        D.localPrimeSumAtReading_primeBelow_eq_tsum_frobPatternWeight hcop (.inr rfl)
  have h_summ_univ : Summable fun e : ℕ ↦ if 0 < e then (p : ℝ)⁻¹ ^ e else 0 := by
    simpa using summable_inv_pow_pos_on p Set.univ
  have h_tsum_univ : (∑' e : ℕ, if 0 < e then (p : ℝ)⁻¹ ^ e else 0) ≤ 1 / ((p : ℝ) - 1) := by
    simpa using tsum_inv_pow_pos_on_le (p := p) Set.univ
  have h_res_le :
      (if D.IsExceptional p then (1 : ℝ) else 0) * #(D.aPlaces ∩ S) * (D.a / D.x₁) ≤
        ∑ τ ∈ D.aPlaces ∩ S, wt τ e₀ * (D.a / D.x₁) := by
    by_cases hexc : D.IsExceptional p
    · rw [ite_eq_left hexc, one_mul]
      have h_wt_one (τ : D.Φ) (hτ : τ ∈ D.aPlaces ∩ S) : wt τ e₀ = 1 := by
        have hτ_row : P.placeRow D.towerExp τ = P.basePlace :=
          (mem_filter.1 (mem_inter.1 hτ).1).2.1
        have he₀_eq : e₀ = D.firstReturnStep p := ite_eq_left hexc
        have hf_dvd : (primeBelow P.basePlace (p := p)).asIdeal.inertiaDeg ℤ ∣ e₀ := by
          rw [he₀_eq]; exact Nat.dvd_lcm_left _ _
        have hram : (primeBelow P.basePlace (p := p)).asIdeal.ramificationIdx ℤ = 1 :=
          ramificationIdx_eq_one_of_not_dvd_discr hp_discr (natCast_mem_primeBelow P.basePlace)
        have hodd_q : Odd (e₀ / (primeBelow P.basePlace (p := p)).asIdeal.inertiaDeg ℤ) := by
          have hodd_e₀ : Odd e₀ := by rw [he₀_eq]; exact hexc.2.2.2.1
          exact (Nat.odd_mul.1 ((Nat.mul_div_cancel' hf_dvd).symm ▸ hodd_e₀)).2
        have heq := P.frobPatternWeight_eq_localWeight_of_inertiaDeg_dvd τ hp_discr he₀_pos
          (by rwa [hτ_row])
        rw [hτ_row] at heq
        change P.frobPatternWeight D.towerExp p τ e₀ = 1
        rw [heq, Parameters.localWeight, ite_eq_right he₀_pos.ne', ite_eq_left hf_dvd,
          hexc.1, hodd_q.neg_one_pow, Complex.neg_re, Complex.one_re, hram]
        norm_num
      exact le_of_eq <| calc (#(D.aPlaces ∩ S) : ℝ) * (D.a / D.x₁)
          = ∑ _τ ∈ D.aPlaces ∩ S, 1 * (D.a / D.x₁) := by simp
        _ = ∑ τ ∈ D.aPlaces ∩ S, wt τ e₀ * (D.a / D.x₁) :=
            sum_congr rfl fun τ hτ ↦ by rw [h_wt_one τ hτ]
    · rw [ite_eq_right hexc, zero_mul, zero_mul]
      exact sum_nonneg fun τ _ ↦ mul_nonneg (P.frobPatternWeight_nonneg D.towerExp p τ e₀)
        (div_nonneg (Nat.cast_nonneg _) (HasLogBound.pos D).le)
  have h_rate_le (τ : D.Φ) :
      (∑' e : ℕ, if 0 < e then wt τ e * (p : ℝ)⁻¹ ^ e else 0) ≤ 1 / ((p : ℝ) - 1) := by
    have h_le : (∑' e : ℕ, if 0 < e then wt τ e * (p : ℝ)⁻¹ ^ e else 0) ≤
        ∑' e : ℕ, if 0 < e then (p : ℝ)⁻¹ ^ e else 0 :=
      (summable_mul_inv_pow_pos_weight p (fun e ↦ P.frobPatternWeight_nonneg D.towerExp p τ e)
        (fun e ↦ P.frobPatternWeight_le_one D.towerExp p τ e)).tsum_le_tsum (fun e ↦ by
          by_cases he : 0 < e
          · simp only [he, ite_true]
            exact mul_le_of_le_one_left (by positivity)
              (P.frobPatternWeight_le_one D.towerExp p τ e)
          · simp [he]) h_summ_univ
    exact h_le.trans h_tsum_univ
  have h_low_sum :
      ∑ τ : D.Φ, (∑' e : ℕ, if 0 < e then wt τ e * (p : ℝ)⁻¹ ^ e else 0) *
          (lowColumnCount D.columnCount (D.n (j + 1)) τ : ℝ) ≤
        D.f * (D.b + D.x ^ 60) / ((p : ℝ) - 1) := by
    calc ∑ τ : D.Φ, (∑' e : ℕ, if 0 < e then wt τ e * (p : ℝ)⁻¹ ^ e else 0) *
            (lowColumnCount D.columnCount (D.n (j + 1)) τ : ℝ)
        ≤ ∑ _τ : D.Φ, (1 / ((p : ℝ) - 1)) * (D.b + D.x ^ 60) := by
          refine sum_le_sum fun τ _ ↦ mul_le_mul (h_rate_le τ) ?_
            (Nat.cast_nonneg _) (by
              have : (1 : ℝ) < p := mod_cast q.out.one_lt
              positivity)
          rw [h_lowCol]
          linarith [lowColumns_le hj τ, D.weight_le_b τ]
      _ = D.f * (D.b + D.x ^ 60) / ((p : ℝ) - 1) := by
          simp [f, Core.numInfPlaces]
          ring
  have h_edge :
      D.f * (D.b + D.x ^ 60) / ((p : ℝ) - 1) +
          2 * D.f * D.x ^ 60 * Nat.clog p ⌈D.x₁⌉₊ +
          D.f * D.n (j + 1) ^ 3 * (1 + Real.logb p (max (boxes D.columnCount (D.n (j + 1))) 1 : ℕ)) ≤
        3 * D.f * u :=
    D.edgeError_le (p := p) hj hp_lt (by positivity)
      (pow_le_pow_right₀ (D.le_of_hasLogBound : 1 ≤ D.x) (by norm_num : 60 ≤ 100))
  have h_zero_err :
      ∑ τ : D.Φ, w0 τ * deductionTerm p (eraseHeightOne D.columnCount S) (D.n (j + 1)) ∅ τ
          (P.partner D.towerExp p 0 τ) 0 ≤ D.f * (2 * u) := by
    by_cases hp_eq : p = P.d
    · subst hp_eq
      have h_term_le (τ : D.Φ) :
          w0 τ * deductionTerm P.d (eraseHeightOne D.columnCount S) (D.n (j + 1)) ∅ τ
              (P.partner D.towerExp P.d 0 τ) 0 ≤ (1 / 2 : ℝ) * (3 * u) := by
        have hw0_le : w0 τ ≤ 1 / 2 := by
          dsimp only [w0]
          rw [P.frobPatternWeight_zero_eq]
          split_ifs <;> norm_num
        exact mul_le_mul hw0_le (deductionTerm_zero_le hj S τ)
          (deductionTerm_empty_nonneg P.d _ _ _ _ 0) (by norm_num)
      calc ∑ τ : D.Φ, w0 τ * deductionTerm P.d (eraseHeightOne D.columnCount S) (D.n (j + 1)) ∅ τ
              (P.partner D.towerExp P.d 0 τ) 0
          ≤ ∑ _τ : D.Φ, (1 / 2 : ℝ) * (3 * u) := sum_le_sum fun τ _ ↦ h_term_le τ
        _ = D.f * ((3 / 2 : ℝ) * u) := by simp [f, Core.numInfPlaces]; ring
        _ ≤ D.f * (2 * u) := by
            have hu_nn : 0 ≤ D.f * u := by positivity
            linarith
    · have hw0_zero (τ : D.Φ) : w0 τ = 0 := by
        dsimp only [w0]
        rw [P.frobPatternWeight_zero_eq, ite_eq_right]
        intro h0
        have h_ideal : (primeBelow (P.placeRow D.towerExp τ) (p := p)).asIdeal = Ideal.span {P.δ} :=
          (P.quadChar_prime_eq_zero_iff _).1 h0
        have h_pow : (primeBelow (P.placeRow D.towerExp τ) (p := p)).q =
            p ^ (primeBelow (P.placeRow D.towerExp τ) (p := p)).asIdeal.inertiaDeg ℤ :=
          (primeBelow (P.placeRow D.towerExp τ) (p := p)).q_eq_pow_inertiaDeg
            (natCast_mem_primeBelow (P.placeRow D.towerExp τ))
        have h_q : (primeBelow (P.placeRow D.towerExp τ) (p := p)).q = P.d := by
          change (primeBelow (P.placeRow D.towerExp τ) (p := p)).asIdeal.absNorm =
            (Ideal.span {P.δ}).absNorm
          rw [h_ideal]
        have h_dvd : p ∣ P.d := by
          rw [← h_q, h_pow]
          exact dvd_pow_self p
            ((primeBelow (P.placeRow D.towerExp τ) (p := p)).asIdeal.inertiaDeg_pos ℤ).ne'
        exact hp_eq ((Nat.prime_dvd_prime_iff_eq q.out P.d_prime).1 h_dvd)
      simp only [hw0_zero, zero_mul, sum_const_zero]
      positivity
  have h_losses : D.f * (5 * u) ≤ D.f * D.logB ^ 2 * (D.a / p) / D.m := by
    grw [mul_div_assoc, mul_assoc, ← hu, (D.le_of_hasLogBound : 5 ≤ D.logB ^ 2)]
  have hf_eq : (Fintype.card (P.Φ D.towerExp) : ℝ) = D.f := by simp [f, Core.numInfPlaces]
  rw [frobDivisibilityBound]
  rw [← h_gain_eq, one_mul, hf_eq] at h_gen
  linarith [h_gen, h_res_le, h_low_sum, h_edge, h_zero_err, h_losses]

open scoped Classical in
/-- **Only collisions lose (exact per-place `P.frobPatternWeight` / `D.gainAtReading`).**
Wired directly through `New.clippedGainOnWeight_sub_le_divisibilityBoundOnWeight` and
`New.Data.edgeError_le`, matching `HasStandardDataDivisibility.weightedSchurDivisibility` verbatim
with zero base-place `P.localWeight` assumption. -/
lemma le_frobDivisibilityBound (hj : j < D.m) (hp_lt : (p : ℝ) < D.x₁)
    (hcop : p.Coprime (P.q₁ D.towerExp)) (S : Finset D.Φ) :
    D.gainAtReading p (primeBelow (realPlaceGaloisClosureC P.F) (p := p)) / D.m -
        D.collisionSum p S +
        (if D.IsExceptional p then (1 : ℝ) else 0) * #(D.aPlaces ∩ S) * (D.a / D.x₁) -
        D.f * D.logB ^ 2 * (D.a / p) / D.m ≤
      D.frobDivisibilityBound p j S := by
  have h := le_frobDivisibilityBound_weightedCollision hj hp_lt hcop S
  linarith [frob_collisionSumOnWeight_le hcop S]

end DivisibilityBound

end New.Data

end
