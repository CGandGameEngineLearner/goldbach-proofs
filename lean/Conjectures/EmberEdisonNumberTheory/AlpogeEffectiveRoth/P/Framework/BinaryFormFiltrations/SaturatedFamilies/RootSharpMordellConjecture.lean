module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.IsChainCmp

@[expose] public section

open MeasureTheory Filter Topology Polynomial Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0 RealValuedLattice
namespace BinaryForms
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}

namespace MonotoneOnToRealTheory

omit [Infinite K] in
theorem integrableGtStep_4 (c : SaturatedFiltration M) (χ : SaturatedFamily M → ℝ) (h₀ : χ (SaturatedFamily.const ⊥) = 0) :
    Integrable fun a => χ (c.step a) - if a ≤ 0 then χ (SaturatedFamily.const ⊤) else 0 := by
  obtain ⟨lo, hlo⟩ := c.low
  obtain ⟨hi, hhi⟩ := c.high
  exact integrableGtSub c.anti c.fin (fun a ha => (constBound _).antisymm (hlo ▸ c.anti ha))
    (fun a ha => (hhi ▸ c.anti ha).antisymm (constBound_2 _)) χ h₀

omit [Infinite K] in
theorem integrableGtStep_6 (c : SaturatedFiltration M) : Integrable fun a => (c.step a).degree := by
  simpa [(SaturatedFamily.constEqZero _).2] using integrableGtStep_4 c SaturatedFamily.degree (SaturatedFamily.constEqZero _).2

def rootSharpMordellConjecture_4 (y : submonoidEnd Λ M) (fin : (range y.step).Finite) (F : submonoidEnd_2 Λ M → SaturatedFamily M) (mono : MonotoneOn F (range y.step))
    (deg : ∀ a, (F (y.step a)).HasFiniteDegree) (top : F ⊤ = SaturatedFamily.const ⊤) (bot : F ⊥ = SaturatedFamily.const ⊥) : SaturatedFiltration M where
  step a := F (y.step a)
  fin := range_comp F y.step ▸ fin.image F
  deg := deg
  anti a b h := mono (mem_range_self b) (mem_range_self a) (y.anti h)
  left a := by
    obtain ⟨b, hb, e⟩ := L2Filtration.stepIdentity_19 fin a
    refine ⟨a - b, sub_pos.2 hb, fun s hs => congrArg F (le_antisymm (e ▸ y.anti ?_) (y.anti hs.2))⟩
    simpa using hs.1.le
  low := by
    obtain ⟨R, hR⟩ := L2Filtration.existsHxStep fin
    exact ⟨-R, by rw [hR.low _ le_rfl, top]⟩
  high := by
    obtain ⟨R, hR⟩ := L2Filtration.existsHxStep fin
    exact ⟨R + 1, by rw [hR.high _ (lt_add_one _), bot]⟩

theorem submonoidEndIdentity_8 {f : ℕ} {𝔟 : SaturatedFamily M} {S : M.Sub Unit} (e : 𝔟 = SaturatedFamily.const S) (h : 𝔟.HasFiniteDegree) :
    submonoidEnd_2.gen Λ f 𝔟 h = submonoidEnd_2.coeffEqSupport Λ S := by
  subst e; exact Subtype.ext (submonoidEndIdentity_7 f S h)

theorem distLeAdd_34 {y : submonoidEnd Λ M} (fin : (range y.step).Finite) (hy : ∀ a, (y.step a).ringHomEqSupport ≠ ∞) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ f in atTop, ∃ c : SaturatedFiltration M, dist y (c.submonoidEnd_3 Λ f) ≤ ε ∧ c.ringHomEqSupport / Λ.Q f ≤ y.ringHomEqSupport + ε := by
  obtain ⟨R, hR⟩ := L2Filtration.existsHxStep fin
  obtain ⟨δ, hδ, δ₁, δ₂⟩ : ∃ δ > 0, 16 * (R : ℝ) ^ 2 * δ ≤ ε ^ 2 ∧ 2 * R * δ ≤ ε := by
    have small : ∀ (C : ℝ) {e : ℝ}, 0 < e → ∀ᶠ δ in 𝓝[>] (0 : ℝ), C * δ ≤ e := fun C e he =>
      nhdsWithin_le_nhds ((continuous_const_mul C).continuousAt.eventually_le_const (by simpa using he))
    exact (eventually_mem_nhdsWithin.and ((small _ (sq_pos_of_pos hε)).and (small _ hε))).exists
  have mem : ∀ a, y.step a ∈ fin.toFinset := fun a => fin.mem_toFinset.2 (mem_range_self a)
  filter_upwards [monotoneOnEqConst fin.toFinset (by rw [fin.coe_toFinset]; exact y.anti.isChain_range)
    (fun x hx => by obtain ⟨a, rfl⟩ := fin.mem_toFinset.1 hx; exact hy a) hδ] with f ⟨F, mono, good, top, bot⟩
  let c := rootSharpMordellConjecture_4 y fin F (fin.coe_toFinset ▸ mono) (fun a => (good _ (mem a)).fin) top bot
  have hc : L2Filtration.LowStepFtopData (c.submonoidEnd_3 Λ f) R :=
    ⟨fun a ha => (submonoidEndIdentity_8 ((congrArg F (hR.low a ha)).trans top) (c.deg a)).trans submonoidEnd_2.subEqTop_4,
      fun a ha => (submonoidEndIdentity_8 ((congrArg F (hR.high a ha)).trans bot) (c.deg a)).trans submonoidEnd_2.subEqBot_7⟩
  have isOpenMemTarget : ∀ a, rankDistance (y.step a) ((c.submonoidEnd_3 Λ f).step a) ≤ δ := fun a => (good _ (mem a)).isOpenMemTarget
  refine ⟨c, (L2Filtration.distBound_35 R.coe_nonneg hR hc (fun a => (relBound_10 _ _).trans (isOpenMemTarget a))
    fun a => (relBound_10 _ _).trans ((supCommInfCommEq _ _).trans_le (isOpenMemTarget a))).trans (Real.sqrt_le_iff.2 ⟨hε.le, δ₁⟩), ?_⟩
  have integralIdentityCoeffIdentity : ∫ a, ((c.step a).degree / Λ.Q f - (y.step a).ringHomEqSupport.toReal) ≤ 2 * R * δ :=
    hR.tailLeENNReal R.coe_nonneg fin (fun x => (F x).degree / Λ.Q f - x.ringHomEqSupport.toReal)
      (by simp [bot, (SaturatedFamily.constEqZero _).2, botIdentity_7]) (by simp [top, (SaturatedFamily.constEqZero _).2, submonoidEndEqZero_2])
      fun a => sub_le_iff_le_add'.2 (good _ (mem a)).dg
  rw [integral_sub ((integrableGtStep_6 c).div_const _)
    (L2Filtration.integrableGtStep_3 fin (fun S => S.ringHomEqSupport.toReal) (by simp [botIdentity_7]) (by simp [submonoidEndEqZero_2])), integral_div] at integralIdentityCoeffIdentity
  rw [submonoidEnd.ringHomEqSupport, matrixEqENNReal fin hy, ENNReal.toReal_ofReal (integral_nonneg fun _ => ENNReal.toReal_nonneg)]
  exact (sub_le_iff_le_add'.1 integralIdentityCoeffIdentity).trans (add_le_add_right δ₂ _)

theorem distBound_134 (ξ : submonoidEnd Λ M) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ f in atTop, ∃ c : SaturatedFiltration M, dist ξ (c.submonoidEnd_3 Λ f) ≤ ε := by
  obtain ⟨y, fin, hy, isOpenMemTarget⟩ := existsIsAlgebraicEval ξ (half_pos hε)
  filter_upwards [distLeAdd_34 fin hy (half_pos hε)] with f ⟨c, hc, _⟩
  exact ⟨c, by linarith [dist_triangle ξ y (c.submonoidEnd_3 Λ f)]⟩

theorem distLeAdd_24 {ξ : submonoidEnd Λ M} (h : ξ.MatrixSubmonoidEndCondition) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ f in atTop, ∃ c : SaturatedFiltration M, dist ξ (c.submonoidEnd_3 Λ f) ≤ ε ∧ c.ringHomEqSupport / Λ.Q f ≤ ξ.ringHomEqSupport + ε := by
  obtain ⟨y, fin, hy, isOpenMemTarget, le⟩ := rangeStrictBound_3 h (half_pos hε)
  filter_upwards [distLeAdd_34 fin hy (half_pos hε)] with f ⟨c, hc, dg⟩
  exact ⟨c, by linarith [dist_triangle ξ y (c.submonoidEnd_3 Λ f)], by linarith⟩

end MonotoneOnToRealTheory
end BinaryForms
end ArithmeticProofFramework
