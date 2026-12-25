module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.PrimeErrorTerms.SubmoduleZModCondition
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.EquivariantRules.Box
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.PrimeErrorTerms.ToNNRealLeOneLine
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.PrimeErrorTerms.UnusedSectionVars
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ScaleRegimes.HbaseHr

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction
variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {C : ℝ} {n C₀ : ℕ}

private theorem lamBound_58 {a a' c c' : ℕ} (ha : a' ≤ a) (hc : c ≤ c') : ∀ᶠ s : Sc in subIff_2,
    s.erImpl a ≤ s.erImpl a' ∧ s.lam ^ c ≤ s.lam ^ c' := by
  filter_upwards [antitoneStrictBound, lamBound_2] with s h₁ h₂
  exact ⟨h₁.2.1 ha, pow_le_pow_right₀ (by linarith [h₂.1, h₂.2.1]) hc⟩

private theorem SubIffFamCondition_3.mono {j a a' c c' : ℕ} (h : SubIffFamCondition_3 d n C₀ j a c) (ha : a' ≤ a) (hc : c ≤ c') : SubIffFamCondition_3 d n C₀ j a' c' := by
  filter_upwards [h, lamBound_58 ha hc] with s H m 𝒮 V hV hb
  obtain ⟨y, hy, hl⟩ := H 𝒮 V hV hb
  exact ⟨y, hy.mono le_rfl m.2, hl.mono m.1 m.1⟩

private theorem SubIffFamCondition_2.mono {j a c c' : ℕ} (h : SubIffFamCondition_2 d n C₀ j a c) (hc : c ≤ c') : SubIffFamCondition_2 d n C₀ j a c' := by
  filter_upwards [h, lamBound_58 (le_refl a) hc] with s H m 𝒮
  obtain ⟨l, y, hy, hl⟩ := H 𝒮
  exact ⟨l, y, hy.mono le_rfl m.2, hl⟩

private theorem SubIffFamCondition_4.mono {C₁ : ℝ} {j a c c' : ℕ} (h : SubIffFamCondition_4 d n C₀ C₁ j a c) (hc : c ≤ c') : SubIffFamCondition_4 d n C₀ C₁ j a c' := by
  filter_upwards [h, lamBound_58 (le_refl a) hc] with s H m 𝒮 z h₁ h₂ L hL
  obtain ⟨y, hy, hl⟩ := H 𝒮 z h₁ h₂ L hL
  exact ⟨y, hy.mono le_rfl (by linarith [m.2]), hl⟩

private theorem succPosLe (hA : NumberFieldAlgebraMapCondition d C) (h₀ : 10 ≤ C₀) : ∀ j ≤ n, ∀ a, ∃ c, SubIffFamCondition_3 d n C₀ j a c := by
  intro j
  induction j with
  | zero => exact fun _ a => ⟨0, unusedSectionVarsInProof hA h₀ a⟩
  | succ j ih =>
    intro hj a₅
    obtain ⟨a₄, h₅⟩ := existsUnusedSectionVars_2 hA h₀ hj a₅
    obtain ⟨a₃, h₄⟩ := existsUnusedSectionVars hA h₀ hj a₄
    obtain ⟨a₂, h₃⟩ := existsAevalIdentity hA h₀ hj a₃
    obtain ⟨a₁, h₂⟩ := existsStarIdentityAevalIdentity hA h₀ hj a₂
    obtain ⟨c, hc⟩ := ih (Nat.le_of_lt hj) (max a₁ a₃)
    obtain ⟨c₂, k₂⟩ := h₂ c
    obtain ⟨c₃, k₃⟩ := h₃ c₂
    obtain ⟨c₄, k₄⟩ := h₄ (max c c₃)
    obtain ⟨diagonalInProof_6, hCBound_3⟩ := h₅ c₄
    exact ⟨diagonalInProof_6, hCBound_3 (k₄ ((k₃ (k₂ (hc.mono (le_max_left _ _) le_rfl))).mono (le_max_right _ _))
      (hc.mono (le_max_right _ _) (le_max_left _ _)))⟩

private theorem monoZeroLeLe (hA : NumberFieldAlgebraMapCondition d C) (h₀ : 10 ≤ C₀) (C₁ : ℝ) : ∀ j ≤ n, ∀ a, ∃ c, SubIffFamCondition_4 d n C₀ C₁ j a c := by
  intro j
  induction j with
  | zero => exact fun _ a => ⟨0, arithmeticInProof_30 hA h₀ C₁ a⟩
  | succ j ih =>
    intro hj a'
    obtain ⟨a, h⟩ := fgDefMapSpanGt hA h₀ C₁ hj a'
    obtain ⟨c₁, h₁⟩ := succPosLe hA h₀ (j + 1) hj a
    obtain ⟨c₂, h₂⟩ := ih (Nat.le_of_lt hj) a
    obtain ⟨c, hc⟩ := h (max c₁ c₂)
    exact ⟨c, hc (h₁.mono le_rfl (le_max_left _ _)) (h₂.mono (le_max_right _ _))⟩

private theorem zLeValuationIdentity (hA : NumberFieldAlgebraMapCondition d C) (h₀ : 10 ≤ C₀) (C₁ : ℝ) : ∃ c : ℕ, ∀ᶠ s : Sc in subIff_2, ∀ j : Fin n,
    ∀ (𝒮 : FamImpl A n C₀ s) (z : ℝ), 10 * s.logSubIff n C₀ ≤ z → z ≤ C₁ * s.J →
      IsRatValuationIdentityCondition d 𝒮 (fun p => (𝒮 p).T.G (j + 1)) z (s.erImpl 5) (s.valuationIdentity_5 * ((j : ℕ) + 1 : ℕ) * z + s.lam ^ c) := by
  choose c hc using fun j : Fin n => monoZeroLeLe hA h₀ C₁ (j + 1) j.2 5
  exact ⟨Finset.univ.sup c, eventually_all.2 fun j => (hc j).mono (Finset.le_sup (Finset.mem_univ j))⟩

end ArithmeticProofFramework.ResidueGeometry
