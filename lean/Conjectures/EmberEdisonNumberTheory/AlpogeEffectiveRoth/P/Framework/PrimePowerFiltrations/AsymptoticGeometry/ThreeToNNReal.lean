module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.AsymptoticGeometry.WeightedProjectiveModel

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.OnePointMeasurableRealToNNRealTheory
variable {p : ℕ} [Fact p.Prime]

def hom (f : ℝ≥0 → ℝ≥0) (γ : ℝ → ℝ≥0) (μ : ℝ) : ℝ≥0 := μ.toNNReal * f (γ μ / μ.toNNReal)
structure EvalBoundThreeData (k : ℝ≥0) (f : ℝ≥0 → ℝ≥0) : Prop where
  zero : f 0 = 0
  evalBoundInProof : ∀ ω ω', |(f ω : ℝ) - f ω'| ≤ k * |(ω : ℝ) - ω'|

variable {k : ℝ≥0} {f : ℝ≥0 → ℝ≥0} {γ γ' : ℝ → ℝ≥0} {μ : ℝ}
theorem toNNRealIdentity_3 (hμ : 0 ≤ μ) : (hom f γ μ : ℝ) = μ * f (γ μ / μ.toNNReal) := by
  rw [hom, NNReal.coe_mul, Real.coe_toNNReal μ hμ]
theorem toNNRealIdentity_6 (hμ : 0 ≤ μ) (t : ℝ≥0) : ((t / μ.toNNReal : ℝ≥0) : ℝ) = t / μ := by
  rw [NNReal.coe_div, Real.coe_toNNReal μ hμ]
theorem indicatorIdentity_10 (f : ℝ≥0 → ℝ≥0) (h0 : f 0 = 0) (ω : ℝ≥0) (I : Set ℝ) :
    hom f (ω • I.indicator Real.toNNReal) = f ω • I.indicator Real.toNNReal := by
  funext μ
  by_cases hI : μ ∈ I
  · rcases eq_or_ne μ.toNNReal 0 with e | e
    · simp [hom, hI, e]
    · simp [hom, hI, e, mul_comm]
  · simp [hom, hI, h0]

namespace EvalBoundThreeData
variable (h : EvalBoundThreeData k f)
include h
theorem continuousInProof : Continuous f :=
  (LipschitzWith.of_dist_le_mul fun ω ω' => h.evalBoundInProof ω ω').continuous
theorem valueEqZero_83 (h0 : γ μ = 0) : hom f γ μ = 0 := by simp [hom, h0, h.zero]
theorem subLeMul_4 (hμ : 0 < μ) : |(hom f γ μ : ℝ) - hom f γ' μ| ≤ k * |(γ μ : ℝ) - γ' μ| := by
  rw [toNNRealIdentity_3 hμ.le, toNNRealIdentity_3 hμ.le, ← mul_sub, abs_mul, abs_of_pos hμ]
  refine (mul_le_mul_of_nonneg_left (h.evalBoundInProof _ _) hμ.le).trans_eq ?_
  rw [toNNRealIdentity_6 hμ.le, toNNRealIdentity_6 hμ.le, ← sub_div, abs_div, abs_of_pos hμ]
  field_simp
omit [Fact p.Prime] in
theorem measurableRealToNNRealContinuous (hγ : IsBoundedWeight p γ) : IsBoundedWeight p (hom f γ) := by
  refine ⟨measurable_real_toNNReal.mul (h.continuousInProof.measurable.comp (hγ.1.div measurable_real_toNNReal)), ?_⟩
  obtain ⟨C, hC⟩ := hγ.2
  refine ⟨k * C, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  have evalBoundInProof := h.subLeMul_4 (γ := γ) (γ' := 0) (zero_lt_one.trans_le hμ.1)
  rw [h.valueEqZero_83 (γ := 0) rfl] at evalBoundInProof
  simp only [NNReal.coe_zero, sub_zero, Pi.zero_apply, NNReal.abs_eq] at evalBoundInProof
  exact (NNReal.coe_le_coe.1 evalBoundInProof).trans (mul_le_mul_right (hC ⟨μ, hμ, rfl⟩) k)
theorem addIdentity_176 (h0 : ∀ μ, γ μ * γ' μ = 0) : hom f (γ + γ') = hom f γ + hom f γ' := by
  funext μ
  rcases mul_eq_zero.1 (h0 μ) with e | e <;> simp [hom, e, h.zero]
theorem indicatorIdentity_6 (S : Set ℝ) : hom f (S.indicator γ) = S.indicator (hom f γ) := by
  funext μ
  by_cases hS : μ ∈ S <;> simp [hom, hS, h.zero]
end EvalBoundThreeData

variable (N : Finset (OnePoint (ZMod p))) (s t : OnePoint (ZMod p))
def algebraMapIdentity (ω : ℝ≥0) : ℝ≥0 := (N.card * ω - onePointZMod_10 N ω) / 2
open Classical in
def completionIdentity (ω : ℝ≥0) : ℝ≥0 := if existsMatrixTrace N ω s = t then onePointZMod_10 N ω else 0

theorem cardBound_84 (ω : ℝ≥0) : onePointZMod_10 N ω ≤ N.card * ω := by simpa using sumBound_6 N fun _ => ω
theorem valueEqZero_167 : onePointZMod_10 N 0 = 0 := by simpa using cardBound_84 N 0
theorem subLeCard_7 (ω ω' : ℝ≥0) : |(onePointZMod_10 N ω : ℝ) - onePointZMod_10 N ω'| ≤ N.card * |(ω : ℝ) - ω'| := by
  simpa using subLeSum N (fun _ => ω) fun _ => ω'
theorem cardIdentity_12 (ω : ℝ≥0) : (algebraMapIdentity N ω : ℝ) = (N.card * ω - onePointZMod_10 N ω) / 2 := by
  simp [algebraMapIdentity, NNReal.coe_sub (cardBound_84 N ω)]
theorem cardInProof_22 : EvalBoundThreeData N.card (algebraMapIdentity N) where
  zero := by simp [algebraMapIdentity]
  evalBoundInProof ω ω' := by
    have h₁ := abs_le.1 (subLeCard_7 N ω ω')
    have h₂ : |N.card * ((ω : ℝ) - ω')| = N.card * |(ω : ℝ) - ω'| := by rw [abs_mul, Nat.abs_cast]
    have h₃ := abs_le.1 h₂.le
    rw [cardIdentity_12, cardIdentity_12, abs_le, NNReal.coe_natCast]
    constructor <;> linarith [h₁.1, h₁.2, h₃.1, h₃.2]
theorem cardBound_184 {ω ω' : ℝ≥0} (h : existsMatrixTrace N ω s ≠ existsMatrixTrace N ω' s) : (onePointZMod_10 N ω : ℝ) ≤ N.card * |(ω : ℝ) - ω'| := by
  have evalBoundInProof := (abs_le.1 (subLeCard_7 N ω ω')).2
  rcases minEqSum N (fun _ => ω) (fun _ => ω') (fun e => h (congrFun e s)) with e | e
  · rcases min_eq_bot.1 e with e | e
    · rw [onePointZMod_10, e]; positivity
    · rwa [show onePointZMod_10 N ω' = 0 from e, NNReal.coe_zero, sub_zero] at evalBoundInProof
  · simp only [Finset.sum_const, nsmul_eq_mul] at e
    exact (le_add_of_nonneg_right (NNReal.coe_nonneg _)).trans e
theorem cardCompletionIdentity : EvalBoundThreeData N.card (completionIdentity N s t) where
  zero := by simp [completionIdentity, valueEqZero_167]
  evalBoundInProof ω ω' := by
    unfold completionIdentity
    split_ifs with h h' h'
    · exact subLeCard_7 N ω ω'
    · simpa using cardBound_184 N s fun e => h' (e ▸ h)
    · simpa [abs_sub_comm] using cardBound_184 N s fun e => h (e ▸ h')
    · simp only [sub_self, abs_zero]; positivity
theorem toNNRealDistinct (h : hom (completionIdentity N s t) γ μ ≠ 0) : γ μ ≠ 0 ∧ existsMatrixTrace N (γ μ / μ.toNNReal) s = t :=
  ⟨fun e => h ((cardCompletionIdentity N s t).valueEqZero_83 e), by_contra fun e => h (by simp [hom, completionIdentity, e])⟩
theorem completionIdentityEqZero_2 {ω : ℝ≥0} (h : 0 < onePointZMod_10 N ω → existsMatrixTrace N ω s = t) :
    completionIdentity N s t ω = onePointZMod_10 N ω ∧ ∀ u, u ≠ t → completionIdentity N s u ω = 0 := by
  rcases eq_zero_or_pos (onePointZMod_10 N ω) with e | e
  · simp [completionIdentity, e]
  · exact ⟨by simp [completionIdentity, h e], fun u hu => by simp [completionIdentity, h e, hu.symm]⟩

theorem completionIdentityIdentity_3 (hμ : 1 ≤ μ) (h : γ μ = 0 ∨ 2 * μ ≤ N.card * (γ μ : ℝ) ∧ (γ μ : ℝ) ≤ μ) :
    hom (algebraMapIdentity N) γ μ = {μ | γ μ ≠ 0}.indicator Real.toNNReal μ ∧ (∀ u, u ≠ s → hom (completionIdentity N s u) γ μ = 0) ∧
      hom (algebraMapIdentity N) γ μ + hom (completionIdentity N s s) γ μ = N.card * γ μ - μ.toNNReal := by
  have pos : 0 < μ := zero_lt_one.trans_le hμ
  rcases h with h | h
  · simp [(cardInProof_22 N).valueEqZero_83 h, (cardCompletionIdentity N s _).valueEqZero_83 h, h]
  have ne : γ μ ≠ 0 := fun e => by simp only [e, NNReal.coe_zero, mul_zero] at h; linarith [h.1]
  have r := cardInProof_21 N (γ μ / μ.toNNReal) (by rw [toNNRealIdentity_6 pos.le, ← mul_div_assoc, le_div_iff₀ pos]; exact h.1)
    (by rw [← NNReal.coe_le_coe, toNNRealIdentity_6 pos.le, NNReal.coe_one, div_le_one pos]; exact h.2)
  have g := completionIdentityEqZero_2 N s s fun e => congrFun (r.2 e) s
  have b : hom (algebraMapIdentity N) γ μ = μ.toNNReal := by
    have : algebraMapIdentity N (γ μ / μ.toNNReal) = 1 := NNReal.coe_injective (by rw [cardIdentity_12, r.1]; simp)
    rw [hom, this, mul_one]
  refine ⟨by simp [b, ne], fun u hu => by simp [hom, g.2 u hu], ?_⟩
  refine eq_tsub_of_add_eq (NNReal.coe_injective ?_)
  rw [b, NNReal.coe_add, NNReal.coe_add, toNNRealIdentity_3 pos.le, g.1, r.1, toNNRealIdentity_6 pos.le, Real.coe_toNNReal μ pos.le]
  push_cast
  field_simp
  ring

section Three
variable (hp : 7 ≤ p)
include hp
theorem zModNeB {a b : ℕ} (h : a ≠ b) (ha : a < 7) (hb : b < 7) : (a : ZMod p) ≠ b := fun e =>
  h (((ZMod.natCast_eq_natCast_iff a b p).1 e).eq_of_lt_of_lt (ha.trans_le hp) (hb.trans_le hp))
theorem cardIdentity_4 : (onePointZMod_5 p).card = 3 := by
  rw [onePointZMod_5, Finset.card_map]
  exact Finset.card_eq_three.2 ⟨0, 2, 3,
    by exact_mod_cast zModNeB hp (a := 0) (b := 2) (by simp) (by simp) (by simp),
    by exact_mod_cast zModNeB hp (a := 0) (b := 3) (by simp) (by simp) (by simp),
    by exact_mod_cast zModNeB hp (a := 2) (b := 3) (by simp) (by simp) (by simp), by congr⟩
theorem zModDistinct : ((6 : ZMod p) : OnePoint (ZMod p)) ≠ (2 : ZMod p) := fun e =>
  zModNeB hp (a := 6) (b := 2) (by simp) (by simp) (by simp) (by exact_mod_cast OnePoint.coe_injective e)
theorem completionIdentityEqZero (ω : ℝ≥0) :
    completionIdentity (onePointZMod_5 p) (6 : ZMod p) (6 : ZMod p) ω + completionIdentity (onePointZMod_5 p) (6 : ZMod p) (2 : ZMod p) ω = onePointZMod_10 (onePointZMod_5 p) ω ∧
      ∀ u : OnePoint (ZMod p), u ≠ (6 : ZMod p) → u ≠ (2 : ZMod p) → completionIdentity (onePointZMod_5 p) (6 : ZMod p) u ω = 0 := by
  rcases eq_zero_or_pos (onePointZMod_10 (onePointZMod_5 p) ω) with e | e
  · simp [completionIdentity, e]
  rcases zModIdentity_66 ω hp e with h | h
  · have g := completionIdentityEqZero_2 _ _ _ fun _ => h
    exact ⟨by rw [g.1, g.2 _ (zModDistinct hp).symm, add_zero], fun u hu _ => g.2 u hu⟩
  · have g := completionIdentityEqZero_2 _ _ _ fun _ => h
    exact ⟨by rw [g.1, g.2 _ (zModDistinct hp), zero_add], fun u _ hu => g.2 u hu⟩
theorem logPos {ω : ℝ≥0} (h₁ : 2 < 3 * (ω : ℝ)) (h₂ : 3 * (ω : ℝ) < 4) (s : OnePoint (ZMod p)) :
    (onePointZMod_10 (onePointZMod_5 p) ω : ℝ) = min (3 * ω - 2 : ℝ) (4 - 3 * ω) ∧ existsMatrixTrace (onePointZMod_5 p) ω s = s := by
  have card := cardIdentity_4 hp
  rcases le_total ω 1 with h | h
  · have r := cardInProof_21 (onePointZMod_5 p) ω (by rw [card]; exact_mod_cast h₁.le) h
    have h' : (ω : ℝ) ≤ 1 := h
    rw [card, Nat.cast_ofNat] at r
    exact ⟨by rw [r.1, min_eq_left (by linarith)], congrFun (r.2 (by rw [← NNReal.coe_pos, r.1]; linarith)) s⟩
  · have r := minEqRightCardLt (onePointZMod_5 p) ω card h (by exact_mod_cast h₂.le)
    have h' : (1 : ℝ) ≤ ω := h
    exact ⟨by rw [r.1, min_eq_right (by linarith)], congrFun (r.2 (by rw [← NNReal.coe_pos, r.1]; linarith)) s⟩
theorem mulBoundInProof_43 {ω : ℝ≥0} (lo : 2 < p * (ω : ℝ)) (hi : 2 * (ω : ℝ) ≤ p) (h : ¬ (2 < 3 * (ω : ℝ) ∧ 3 * (ω : ℝ) < 4)) :
    5 * (onePointZMod_10 (onePointZMod_5 p) ω : ℝ) ≤ 3 * ω := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
  refine mod_cast mulBoundInProof_48 (onePointZMod_5 p) ω (cardIdentity_4 hp) fun i hi' => ?_
  rcases lt_trichotomy i 0 with neg | rfl | pos
  · have : (p : ℝ) ^ (i + 1) ≤ 1 := zpow_le_one_of_nonpos₀ hp1 (by omega)
    rw [zpow_add_one₀ (by positivity)] at this
    nlinarith [hi'.2]
  · simp only [zpow_zero, mul_one] at hi'
    exact h hi'
  · have : (p : ℝ) ^ (1 : ℤ) ≤ p ^ i := zpow_le_zpow_right₀ hp1 pos
    rw [zpow_one] at this
    linarith [hi'.1]
end Three

end ArithmeticProofFramework.ResidueGeometry.OnePointMeasurableRealToNNRealTheory
