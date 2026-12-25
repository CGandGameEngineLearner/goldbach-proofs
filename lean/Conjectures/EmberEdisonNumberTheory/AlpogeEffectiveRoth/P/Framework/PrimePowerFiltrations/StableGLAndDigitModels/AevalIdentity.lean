module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.AsymptoticGeometry.WeightedProjectiveModel

@[expose] public section

open MeasureTheory
open scoped NNReal
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry

def aevalIdentity_12 (p : ℕ) (c μ : ℝ) : ℝ := c * μ / (p : ℝ) ^ ⌊Real.logb p (c * μ)⌋

namespace DisjointLeftFactTheory
variable {p : ℕ} [hp : Fact p.Prime] {c μ : ℝ}

theorem pStrictBound : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt

omit hp in
theorem measurableAevalIdentity (c : ℝ) : Measurable (aevalIdentity_12 p c) := by
  have h : Measurable fun n : ℤ => (p : ℝ) ^ n := measurable_from_top
  have h' : Measurable fun μ : ℝ => ⌊Real.logb p (c * μ)⌋ := by unfold Real.logb; fun_prop
  exact (measurable_const_mul c).div (h.comp h')

theorem logIdentity_38 (h : 0 < c * μ) :
    Real.log (aevalIdentity_12 p c μ) = Real.log (c * μ) - ⌊Real.logb p (c * μ)⌋ * Real.log p := by
  have := pStrictBound (p := p)
  rw [aevalIdentity_12, Real.log_div h.ne' (by positivity), Real.log_zpow]

theorem aevalIdentityMemIco (h : 0 < c * μ) : aevalIdentity_12 p c μ ∈ Set.Ico (1 : ℝ) p := by
  have h1 := pStrictBound (p := p)
  have h0 : (0 : ℝ) < p := by positivity
  have lo : (p : ℝ) ^ ⌊Real.logb p (c * μ)⌋ ≤ c * μ := by
    rw [← Real.rpow_intCast, ← Real.le_logb_iff_rpow_le h1 h]
    exact Int.floor_le _
  have hi : c * μ < (p : ℝ) ^ (⌊Real.logb p (c * μ)⌋ + 1) := by
    rw [← Real.rpow_intCast, ← Real.logb_lt_iff_lt_rpow h1 h, Int.cast_add, Int.cast_one]
    exact Int.lt_floor_add_one _
  rw [zpow_add_one₀ h0.ne', mul_comm _ (p : ℝ)] at hi
  exact ⟨(one_le_div (by positivity)).2 lo, (div_lt_iff₀ (by positivity)).2 hi⟩

theorem aevalIdentityMemIco_2 (hc : 0 < c) (h : μ ∈ Set.Ico (1 : ℝ) p) : aevalIdentity_12 p c μ ∈ Set.Ico (1 : ℝ) p :=
  aevalIdentityMemIco (mul_pos hc (one_pos.trans_le h.1))

theorem aevalIdentity_72 {γ : ℝ → ℝ≥0} (h : IsBoundedWeight p γ) (hc : 0 < c) : IsBoundedWeight p (γ ∘ aevalIdentity_12 p c) :=
  ⟨h.1.comp (measurableAevalIdentity c), h.2.mono (by
    rintro _ ⟨μ, hμ, rfl⟩
    exact ⟨_, aevalIdentityMemIco_2 hc hμ, rfl⟩)⟩

theorem aevalIdentityEqZero_5 {m : Measure ℝ} (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) (hc : 0 < c) :
    m.map (aevalIdentity_12 p c) (Set.Ico 1 (p : ℝ))ᶜ = 0 := by
  rw [Measure.map_apply (measurableAevalIdentity c) measurableSet_Ico.compl]
  refine measure_mono_null ?_ h
  intro μ hμ hI
  exact hμ (aevalIdentityMemIco_2 hc hI)

theorem integrableGtGaussianReal {m : Measure ℝ} [IsFiniteMeasure m] (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) {γ γ' : ℝ → ℝ≥0}
    (hγ : IsBoundedWeight p γ) (hγ' : IsBoundedWeight p γ') : Integrable (fun μ => (γ μ * γ' μ : ℝ)) m := by
  obtain ⟨measurableGtENNReal, C, hC⟩ := hγ.mul hγ'
  refine Integrable.of_bound (C := C) (measurable_coe_nnreal_real.comp measurableGtENNReal).aestronglyMeasurable ?_
  filter_upwards [h] with μ hμ
  rw [Real.norm_of_nonneg (by positivity)]
  exact_mod_cast hC ⟨μ, hμ, rfl⟩

end DisjointLeftFactTheory
end ArithmeticProofFramework.ResidueGeometry
