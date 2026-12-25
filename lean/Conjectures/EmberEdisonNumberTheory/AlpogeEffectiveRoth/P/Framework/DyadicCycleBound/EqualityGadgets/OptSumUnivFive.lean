module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.EqualityGadgets.OrderReductionHypotheses

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.LevelReduction.DualNumberInProof
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable {D IsSymmSubCondition : Type} [Fintype D] [Fintype IsSymmSubCondition]

def numMemSpan (b : Bool) (p : Fin 5) (g : TwoFamGenSymData D IsSymmSubCondition) : TwoFamGenSymData D IsSymmSubCondition :=
  let x := (g.1, g.2.2.1, g.2.1, g.2.2.2)
  let y := (g.2.2.1, g.2.1, g.1, g.2.2.2)
  cond b (![y, g, y, y, x] p) g
lemma involutiveInProof_2 (b p) : Function.Involutive (numMemSpan (D := D) (IsSymmSubCondition := IsSymmSubCondition) b p) := fun g => by
  cases b <;> fin_cases p <;> rfl
def sd (b : Bool) : Fin 5 → Bool × Bool := ![(false, false), (true, !b), (false, true), (false, true), (true, false)]
abbrev submoduleInProof_69 := (ℕ × ℕ) × (Bool → ℕ)
def toAffinePoint (s : ℕ × ℕ) := min s.1 s.2 / 4
def valuationLtOne_5 (b : Bool) (s : submoduleInProof_69) : Fin 5 → ℕ := ![toAffinePoint s.1 * 4, toAffinePoint s.1 * 4, s.2 (!b), s.1.1 - toAffinePoint s.1 * 4, s.1.2 - toAffinePoint s.1 * 4]
def appendEquivInProof (μ : TwoFamGenSymData D IsSymmSubCondition → submoduleInProof_69) (b : Bool) (g : TwoFamGenSymData D IsSymmSubCondition) : ℝ :=
  ∑ p, ((if (sd b p).1 = (sd b p).2 then 0 else valuationLtOne_5 b (μ (numMemSpan b p g)) p : ℕ) : ℝ)
def dimInProof (μ : TwoFamGenSymData D IsSymmSubCondition → submoduleInProof_69) (b : Bool) : ℝ := ∑ g, appendEquivInProof μ b g ^ 2
def opt (μ : TwoFamGenSymData D IsSymmSubCondition → submoduleInProof_69) : Bool := decide (dimInProof μ true < dimInProof μ false)
lemma mulLeMin (s : ℕ × ℕ) : toAffinePoint s * 4 ≤ min s.1 s.2 := Nat.div_mul_le_self ..
lemma dimBound_21 (μ : TwoFamGenSymData D IsSymmSubCondition → submoduleInProof_69) (b : Bool) : dimInProof μ (opt μ) ≤ dimInProof μ b := by
  by_cases h : dimInProof μ true < dimInProof μ false <;> cases b <;> simp only [opt, h, decide_true, decide_false] <;> linarith

lemma elimBound_4 {c J w s : ℝ} (hJImpl : 0 ≤ J) (hc : J ≤ c) (hw : 0 ≤ w) (hs : 0 ≤ s) (h : s ≤ 4 ∨ w ≤ 4) :
    316 * (8 * c - J + w + s) ^ 2 + 17 / 2 * ((4 * c) ^ 2 + (3 * c + 5 * J) ^ 2 + 16 * (w ^ 2 + s ^ 2)) ≤
      1279 / 2 * ((4 * c + w) ^ 2 + (4 * c + s) ^ 2) + 10240 := by
  have h0 : 0 ≤ c := by linarith
  have a1 : (8 * c - J + w + s) ^ 2 ≤ (8 * c + w + s) ^ 2 - 12 * c * J := by
    nlinarith [mul_nonneg hJImpl (by linarith : 0 ≤ 4 * c + 2 * (w + s) - J)]
  have a2 : (3 * c + 5 * J) ^ 2 ≤ 12 * c ^ 2 + 64 * c * J := by
    nlinarith [mul_nonneg hJImpl (sub_nonneg.2 hc), mul_nonneg hJImpl h0]
  have a3 : 2 * (w * s) ≤ (w ^ 2 + s ^ 2) / 2 + 32 := by
    rcases h with h | h <;> nlinarith [sq_nonneg (w - 2 * s), sq_nonneg (s - 2 * w)]
  nlinarith [mul_nonneg h0 hJImpl, mul_nonneg h0 hw, mul_nonneg h0 hs, sq_nonneg w, sq_nonneg s, sq_nonneg c]

lemma dimLeSum (μ : TwoFamGenSymData D IsSymmSubCondition → submoduleInProof_69) : 4 * dimInProof μ true ≤ ∑ g, 17 / 2 * ((valuationLtOne_5 true (μ g) 1 : ℝ) ^ 2 +
    ((valuationLtOne_5 true (μ g) 2 : ℝ) ^ 2 + 16 * (valuationLtOne_5 true (μ g) 3 : ℝ) ^ 2) + 16 * (valuationLtOne_5 true (μ g) 4 : ℝ) ^ 2) := by
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← (involutiveInProof_2 true 2).bijective.sum_comp (fun g => _ + _),
    ← (involutiveInProof_2 true 4).bijective.sum_comp (fun g => _ * _)]
  simp only [← sum_add_distrib, mul_sum, dimInProof, appendEquivInProof]
  refine sum_le_sum fun g _ => ?_
  simp [Fin.sum_univ_five, sd, numMemSpan]
  generalize (valuationLtOne_5 _ _ 1 : ℝ) = x, (valuationLtOne_5 _ _ 2 : ℝ) = y, (valuationLtOne_5 _ _ 3 : ℝ) = u, (valuationLtOne_5 _ _ 4 : ℝ) = v
  nlinarith [sq_nonneg (x - y), sq_nonneg (u - v),
    sq_nonneg (x - 16 * u), sq_nonneg (x - 16 * v), sq_nonneg (y - 16 * u), sq_nonneg (y - 16 * v)]

lemma uniformBoundsLeCard (μ : TwoFamGenSymData D IsSymmSubCondition → submoduleInProof_69) (h : ∀ g, ∃ J : ℕ, J ≤ toAffinePoint (μ g).1 ∧ (μ g).2 true + J = 8 * toAffinePoint (μ g).1 ∧
    (μ g).2 false = 3 * toAffinePoint (μ g).1 + 5 * J) : dimInProof μ (opt μ) / 1279 ≤
      (∑ g, ((μ g).1.1 : ℝ) ^ 2 + ∑ g, ((μ g).1.2 : ℝ) ^ 2) / 640 + card (TwoFamGenSymData D IsSymmSubCondition) := by
  have h2 : 316 * dimInProof μ false + 4 * dimInProof μ true ≤
      ∑ g, (1279 / 2 * (((μ g).1.1 : ℝ) ^ 2 + ((μ g).1.2 : ℝ) ^ 2) + 10240) := by
    refine (add_le_add_right (dimLeSum μ) _).trans ?_
    rw [dimInProof, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun g _ => ?_
    obtain ⟨J, j1Impl, j2Impl, hValuationSubringGtPowerSeries⟩ := h g
    have hEqSubIffAddEqIdentity : ((μ g).2 true : ℝ) = 8 * toAffinePoint (μ g).1 - J := by rw [eq_sub_iff_add_eq]; exact_mod_cast j2Impl
    have k1Impl := mulLeMin (μ g).1
    have k2Impl : min _ _ < toAffinePoint (μ g).1 * 4 + 4 := Nat.lt_div_mul_add (by omega)
    simp [appendEquivInProof, Fin.sum_univ_five, sd, numMemSpan, valuationLtOne_5, hEqSubIffAddEqIdentity, hValuationSubringGtPowerSeries]
    generalize toAffinePoint (μ g).1 = c, (μ g).1.1 = a, (μ g).1.2 = b at *
    obtain ⟨w, rfl⟩ : ∃ w, a = c * 4 + w := ⟨a - c * 4, by omega⟩
    obtain ⟨s, rfl⟩ : ∃ w, b = c * 4 + w := ⟨b - c * 4, by omega⟩
    simp only [Nat.add_sub_cancel_left]; push_cast
    linarith [elimBound_4 J.cast_nonneg (Nat.cast_le.2 j1Impl) w.cast_nonneg s.cast_nonneg (by norm_cast; omega)]
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul] at h2
  have : (0 : ℝ) ≤ card (TwoFamGenSymData D IsSymmSubCondition) := by positivity
  linarith [dimBound_21 μ false, dimBound_21 μ true]

def rowCond (s : submoduleInProof_69) (f : ℕ) : submoduleInProof_69 := (s.1, fun row => cond row (s.2 true) (s.2 false - 5 * f))

lemma rowCondBound (μ : TwoFamGenSymData D IsSymmSubCondition → submoduleInProof_69) (f : TwoFamGenSymData D IsSymmSubCondition → ℕ) (b g) :
    appendEquivInProof μ b g ≤ appendEquivInProof (fun g => rowCond (μ g) (f g)) b g + 5 * f (numMemSpan b 2 g) := by
  unfold appendEquivInProof
  norm_cast
  cases b <;> simp [Fin.sum_univ_five, sd, valuationLtOne_5, rowCond] <;> omega
lemma powBoundInProof_215 {δ a b : ℝ} (hδ : 0 < δ) : (a + b) ^ 2 ≤ (1 + δ) * a ^ 2 + (1 + δ⁻¹) * b ^ 2 := by
  have := mul_nonneg (inv_pos.2 hδ).le (sq_nonneg (δ * a - b))
  have e : δ⁻¹ * (δ * a - b) ^ 2 = δ * a ^ 2 - 2 * a * b + δ⁻¹ * b ^ 2 := by field_simp; ring
  linarith
lemma dimLeCard {δ : ℝ} (hδ : 0 < δ) (μ : TwoFamGenSymData D IsSymmSubCondition → submoduleInProof_69) (f : TwoFamGenSymData D IsSymmSubCondition → ℕ)
    (h : ∀ g, ∃ J : ℕ, J ≤ toAffinePoint (μ g).1 ∧ (μ g).2 true + J = 8 * toAffinePoint (μ g).1 ∧
      (μ g).2 false = 3 * toAffinePoint (μ g).1 + 5 * J + 5 * f g) : dimInProof μ (opt μ) / 1279 ≤
      (1 + δ) * ((∑ g, ((μ g).1.1 : ℝ) ^ 2 + ∑ g, ((μ g).1.2 : ℝ) ^ 2) / 640 + card (TwoFamGenSymData D IsSymmSubCondition)) +
        (1 + δ⁻¹) * ∑ g, (f g : ℝ) ^ 2 := by
  obtain ⟨μ', hμ'⟩ : ∃ μ' : TwoFamGenSymData D IsSymmSubCondition → submoduleInProof_69, μ' = fun g => rowCond (μ g) (f g) := ⟨_, rfl⟩
  have h1 := uniformBoundsLeCard μ' fun g => by
    obtain ⟨J, j1Impl, j2Impl, hValuationSubringGtPowerSeries⟩ := h g
    exact ⟨J, by simpa [hμ', rowCond] using j1Impl, by simpa [hμ', rowCond] using j2Impl, by simp [hμ', rowCond, hValuationSubringGtPowerSeries]⟩
  have h2 : dimInProof μ (opt μ') ≤ (1 + δ) * dimInProof μ' (opt μ') + (1 + δ⁻¹) * (25 * ∑ g, (f g : ℝ) ^ 2) := by
    rw [← (involutiveInProof_2 (opt μ') 2).bijective.sum_comp fun g => (f g : ℝ) ^ 2]
    simp only [dimInProof, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun g _ => le_trans (pow_le_pow_left₀ (sum_nonneg fun _ _ => Nat.cast_nonneg _)
      (hμ' ▸ rowCondBound μ f _ g) 2) ((powBoundInProof_215 hδ).trans (le_of_eq (by ring)))
  have h3 : 0 ≤ (1 + δ⁻¹) * ∑ g, (f g : ℝ) ^ 2 := by positivity
  have h4 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1 + δ)
  simp only [show ∀ g, (μ' g).1 = (μ g).1 from fun g => by rw [hμ']; rfl] at h4
  linarith [dimBound_21 μ (opt μ')]

end
end ArithmeticProofFramework.DyadicCycleBound.LevelReduction.DualNumberInProof
