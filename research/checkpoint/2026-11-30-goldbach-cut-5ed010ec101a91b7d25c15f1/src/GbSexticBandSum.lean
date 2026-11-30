import GbSexticRectangularFourier
import GbSexticBandTransferScales
import SexticBandOperatorCompletion

open scoped BigOperators Classical SchwartzMap
open GoldbachSexticBandKernel (Id bandKernel)
open OAI.CanonicalQuadraticSieve (Supported)
open OAI.DisjointSexticGauss (SixthPowerFree)
open GoldbachSexticPhaseBins GoldbachSexticRectangularBand GoldbachSexticRectangularFourier
open GoldbachSexticBandOperatorCompletion GoldbachSexticBandTransferScales GoldbachSexticTransferEnvelope

namespace GoldbachSexticBandSum

noncomputable def rectangularBand (W : 𝓢(ℝ, ℂ)) (A B : ℝ)
    (left right common : Finset Id) (k l : BinKey) (a : Id → ℂ) (j : ℕ) : ℂ :=
  ∑ i : Outer (BinSharp B left k common) (BinSharp B right l common) common j,
    ∑ u : BinQuotient B left k common, ∑ v : BinQuotient B right l common,
      maskedBandPoint W A (binCols B left k) (binCols B right l) a
        i.2.2.1.val i.1.val i.2.1.val u.val v.val i.2.2.2.val

theorem sum_rectangular_band (W : 𝓢(ℝ, ℂ)) {N : ℕ} {α ε : ℝ}
    (hα : 7 / 6 ≤ α) (hε : 0 < ε) (hp : α + 2 * ε < N) (hq : 1 / 6 + 2 * ε < N) :
    ∃ C : ℝ, 0 < C ∧ ∀ {A B G H mass : ℝ} {left right common : Finset Id} {k l : BinKey},
      1 ≤ A → 1 ≤ B → 1 ≤ G → 0 ≤ H → TransposedFreeCapacity α ε H →
      (∀ I ∈ left, Supported I) → (∀ I ∈ right, Supported I) → (∀ r ∈ common, Supported r) →
      (∀ I ∈ left, SixthPowerFree I) → (∀ I ∈ right, SixthPowerFree I) →
      (∀ I ∈ left, (Ideal.absNorm I : ℝ) ∈ Set.Icc B (2 * B)) →
      (∀ I ∈ right, (Ideal.absNorm I : ℝ) ∈ Set.Icc B (2 * B)) →
      (∀ r ∈ common, (Ideal.absNorm r : ℝ) ∈ Set.Icc G (2 * G)) →
      ∀ a : Id → ℂ, (∑ I ∈ left, ‖a I‖ ^ 2) ≤ mass → (∑ I ∈ right, ‖a I‖ ^ 2) ≤ mass →
      let b := rectangularBand W A B left right common k l a
      Summable (fun j => ‖b j‖) ∧
        ‖∑' j, b j‖ ≤ (C * H * mass) * (B ^ ε * (A * B) ^ (6 * ε)) *
          (A ^ (1 - α) * B ^ (2 * α - 1) + A ^ (5 / 6 : ℝ) * B ^ (1 / 3 : ℝ)) := by
  obtain ⟨C₀, D, hC₀, hD, hRect⟩ := masked_rectangle_bound W N ε hε
  obtain ⟨C₁, hC₁, hOperator⟩ := band_operator_of_transposed hα hε.le
  obtain ⟨J, hJ, hSum⟩ := sum_poisson_transfer (show 1 ≤ α by linarith) (by positivity : 0 ≤ 2 * ε)
    hp hq 4 (by norm_num)
  let C := J * (max 1 C₀) * (2 * D ^ 2 * C₁ * (8 : ℝ) ^ ε)
  have hC : 0 < C := by
    have hm : 0 < max 1 C₀ := zero_lt_one.trans_le (le_max_left _ _)
    dsimp only [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro A B G H mass left right common k l hA hB hG hH hc hs₁ hs₂ hsG hf₁ hf₂ hd₁ hd₂ hdG a hm₁ hm₂
  have hA₀ := zero_lt_one.trans_le hA
  have hB₀ := zero_lt_one.trans_le hB
  have hG₀ := zero_lt_one.trans_le hG
  have hmass : 0 ≤ mass := (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans hm₁
  let b := rectangularBand W A B left right common k l a
  let V (s : Bool) := if s then excessScale l else excessScale k
  let K (s : Bool) (j : ℕ) := if s then bandRowCap k j else bandRowCap l j
  let L (s : Bool) (_j : ℕ) := if s then bandColumnCap B l G else bandColumnCap B k G
  let t := A / (radicalScale B k * radicalScale B l)
  have ht : 0 < t := div_pos hA₀ (mul_pos (radicalScale_pos hB₀ k) (radicalScale_pos hB₀ l))
  have hT (j : ℕ) : A * (2 : ℝ) ^ j / (radicalScale B k * radicalScale B l) = t * (2 : ℝ) ^ j := by
    dsimp only [t]
    ring
  have hKone (s : Bool) (j : ℕ) : 1 ≤ K s j := by cases s <;> exact one_le_bandRowCap _ j
  have hLpos (s : Bool) (j : ℕ) : 0 < L s j := by
    cases s <;> simp only [L, ite_true, Bool.false_eq_true, ite_false, bandColumnCap] <;>
      exact div_pos (mul_pos (by norm_num) (radicalScale_pos hB₀ _)) hG₀
  by_cases hL : 1 ≤ L false 0 ∧ 1 ≤ L true 0
  · have hLone (s : Bool) (j : ℕ) : 1 ≤ L s j := by cases s; exact hL.1; exact hL.2
    let F := 2 * D ^ 2 * (C₁ * H) * (8 * B) ^ ε / B
    let W₀ := C₀ * (2 * D ^ 2 * (C₁ * H) * (8 * B) ^ ε) * mass
    have hF : 0 ≤ F := by dsimp only [F]; positivity
    have hW₀ : 0 ≤ W₀ := by dsimp only [W₀]; positivity
    have hkcap (s : Bool) (j : ℕ) :
        K s j ≤ (4 * B ^ 2 / A) * (t * (2 : ℝ) ^ j) / V s := by
      rw [← hT]
      cases s
      · exact crossed_row_scale hA₀ hB₀ k l j
      · have he : radicalScale B k * radicalScale B l = radicalScale B l * radicalScale B k := mul_comm ..
        rw [he]
        exact crossed_row_scale hA₀ hB₀ l k j
    have hlcap (s : Bool) (j : ℕ) : L s j ≤ 4 * B / V s := by
      cases s <;> exact quotient_scale_le hB₀ hG _
    have hpoint (j : ℕ) :
        ‖b j‖ ≤ (W₀ * (A / B)) *
          (Real.sqrt (V false * completedBound α (2 * ε) (K false j) (L false j)) *
            Real.sqrt (V true * completedBound α (2 * ε) (K true j) (L true j))) /
            (1 + t * (2 : ℝ) ^ j) ^ N := by
      let M₁ := (C₁ * H) * completedBound α ε (K false j) (L false j)
      let M₂ := (C₁ * H) * completedBound α ε (K true j) (L true j)
      have hm (s : Bool) : 0 ≤ (C₁ * H) * completedBound α ε (K s j) (L s j) := by
        have hk := zero_lt_one.trans_le (hKone s j)
        have hl := hLpos s j
        unfold completedBound
        positivity
      have hM₁ : 0 ≤ M₁ := hm false
      have hM₂ : 0 ≤ M₂ := hm true
      have hop₁ := hOperator H hH hc (k := k) (l := l) (j := j) hB₀ hG₀ hs₁ hd₁ hdG
      have hop₂ := hOperator H hH hc (k := l) (l := k) (j := j) hB₀ hG₀ hs₂ hd₂ hdG
      have hb := hRect (k := k) (l := l) (j := j) hA₀ hB₀ hB₀ hG₀ hM₁ hM₂ hs₁ hs₂ hsG hf₁ hf₂ hd₁ hd₂ hdG
        hop₁ hop₂ a hm₁ hm₂
      let E (s : Bool) := (D * (K s j) ^ ε) * ((C₁ * H) * completedBound α ε (K s j) (L s j)) *
        (2 * V s / B) * (D * (8 * B) ^ ε)
      let U (s : Bool) := V s * completedBound α (2 * ε) (K s j) (L s j)
      have he (s : Bool) : E s ≤ F * U s :=
        normalized_side_energy hε.le (hKone s j) (hLone s j) hB₀
          (show 0 ≤ V s by cases s <;> exact (excessScale_pos _).le) (mul_nonneg hC₁.le hH)
      have hsqrt : Real.sqrt (E false) * Real.sqrt (E true) ≤ F * (Real.sqrt (U false) * Real.sqrt (U true)) := by
        calc
          _ ≤ Real.sqrt (F * U false) * Real.sqrt (F * U true) :=
            mul_le_mul (Real.sqrt_le_sqrt (he false)) (Real.sqrt_le_sqrt (he true))
              (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
          _ = _ := by
            rw [Real.sqrt_mul hF, Real.sqrt_mul hF]
            linear_combination Real.mul_self_sqrt hF * (Real.sqrt (U false) * Real.sqrt (U true))
      rw [hT] at hb
      calc
        ‖b j‖ ≤ (C₀ / (1 + t * (2 : ℝ) ^ j) ^ N) * (A * (Real.sqrt (E false) * Real.sqrt (E true))) * mass := hb
        _ ≤ (C₀ / (1 + t * (2 : ℝ) ^ j) ^ N) * (A * (F * (Real.sqrt (U false) * Real.sqrt (U true)))) * mass :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrt hA₀.le)
            (by positivity)) hmass
        _ = _ := by dsimp only [F, W₀, U]; ring
    obtain ⟨hsum, hb⟩ := hSum A B t W₀ hA hB ht hW₀ V K L b
      (fun s => by cases s <;> exact excess_one_le _) (fun s j => zero_le_one.trans (hKone s j))
      (fun s j => (hLpos s j).le) hkcap hlcap hpoint
    refine ⟨hsum, hb.trans ?_⟩
    change J * W₀ * (A * B) ^ (3 * (2 * ε)) * _ ≤ _
    rw [show 3 * (2 * ε) = 6 * ε by ring]
    let p := A ^ (1 - α) * B ^ (2 * α - 1) + A ^ (5 / 6 : ℝ) * B ^ (1 / 3 : ℝ)
    calc
      _ = (J * C₀ * (2 * D ^ 2 * C₁ * (8 : ℝ) ^ ε) * H * mass) *
          (B ^ ε * (A * B) ^ (6 * ε)) * p := by
        dsimp only [W₀]
        rw [Real.mul_rpow (by norm_num : 0 ≤ (8 : ℝ)) hB₀.le]
        ring
      _ ≤ _ := by
        dsimp only [C]
        have he := le_max_right (1 : ℝ) C₀
        gcongr
  · have hz (j : ℕ) : b j = 0 := by
      rcases not_and_or.mp hL with h | h
      · have hempty := bandQuotient_empty_of_cap_lt_one (k := k) hB₀ hG₀ hs₁ hd₁ hdG (lt_of_not_ge h)
        let : IsEmpty (↥(BinQuotient B left k common)) :=
          ⟨fun u => Finset.notMem_empty u.val (hempty ▸ u.property)⟩
        simp [b, rectangularBand]
      · have hempty := bandQuotient_empty_of_cap_lt_one (k := l) hB₀ hG₀ hs₂ hd₂ hdG (lt_of_not_ge h)
        let : IsEmpty (↥(BinQuotient B right l common)) :=
          ⟨fun u => Finset.notMem_empty u.val (hempty ▸ u.property)⟩
        simp [b, rectangularBand]
    change Summable (fun j => ‖b j‖) ∧ ‖∑' j, b j‖ ≤ _
    simp only [hz, norm_zero, summable_zero, tsum_zero, true_and]
    positivity

end GoldbachSexticBandSum

#print axioms GoldbachSexticBandSum.sum_rectangular_band
