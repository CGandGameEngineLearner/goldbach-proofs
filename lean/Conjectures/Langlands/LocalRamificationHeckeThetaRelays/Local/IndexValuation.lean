import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.InertiaIndex

namespace LanglandsBCKit.LocalInterfaces

/-! The ramification index is the exponent of the image of a base
uniformizer. Work with the value groups attached to the two fields. -/

noncomputable section
namespace LanglandsBCLocal.Local.Tower

open ValuativeRel IsLocalRing IsDiscreteValuationRing
variable {K E : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

theorem generatorIdeal {π : integers K} (h : valuation K π = uniformizer K) :
    maximalIdeal (integers K) = Ideal.span {π} := by
  ext x
  rw [Ideal.mem_span_singleton,(Valuation.integer.integers (valuation K)).dvd_iff_le]
  change x ∈ maximalIdeal (integers K) ↔ valuation K x ≤ valuation K π
  rw [h, le_uniformizer_iff, ← residueZero, residue_eq_zero_iff]

theorem valuePower (x : integers K) (hx : x ≠ 0) :
    ∃ n : ℕ, valuation K x = uniformizer K ^ n := by
  obtain ⟨a,ha⟩ := ValuativeRel.valuation_surjective (uniformizer K)
  let π : integers K := ⟨a,ha.le.trans uniformizer_lt_one.le⟩
  have hi : Irreducible π := (irreducible_iff_uniformizer _).mpr (generatorIdeal ha)
  obtain ⟨n,h⟩ := associated_pow_irreducible hx hi
  have e : valuation K x = valuation K ((π ^ n : integers K) : K) :=
    le_antisymm (integralBound h.symm.dvd) (integralBound h.dvd)
  exact ⟨n,by rw [e,Subring.coe_pow,map_pow,show valuation K π = uniformizer K from ha]⟩

variable [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra K E] [(valuation K).HasExtension (valuation E)]

theorem mapBound {π : integers K} (h : valuation K π = uniformizer K) (n : ℕ) :
    (maximalIdeal (integers K)).map (algebraMap (integers K) (integers E)) ≤
        maximalIdeal (integers E) ^ n ↔
      valuation E (algebraMap K E π) ≤ uniformizer E ^ n := by
  obtain ⟨a,ha⟩ := ValuativeRel.valuation_surjective (uniformizer E)
  let t : integers E := ⟨a,ha.le.trans uniformizer_lt_one.le⟩
  have he : valuation E t = uniformizer E := ha
  rw [generatorIdeal h, Ideal.map_span, Set.image_singleton, generatorIdeal he,
    Ideal.span_singleton_pow,Ideal.span_singleton_le_iff_mem,Ideal.mem_span_singleton,
    (Valuation.integer.integers (valuation E)).dvd_iff_le]
  change valuation E ((algebraMap (integers K) (integers E) π : integers E) : E) ≤
    valuation E ((t ^ n : integers E) : E) ↔ _
  rw [Valuation.HasExtension.val_algebraMap,Subring.coe_pow,map_pow,he]

theorem indexValuation {a : K} (ha : valuation K a = uniformizer K) :
    valuation E (algebraMap K E a) =
      uniformizer E ^ (maximalIdeal (integers E)).ramificationIdx (integers K) := by
  let π : integers K := ⟨a,ha.le.trans uniformizer_lt_one.le⟩
  have h : valuation K π = uniformizer K := ha
  have nz : π ≠ 0 := by
    intro e
    rw [e, Subring.coe_zero, map_zero] at h
    exact uniformizer_ne_zero h.symm
  have hn : maximalIdeal (integers K) ≠ ⊥ := by
    rw [generatorIdeal h, ne_eq, Ideal.span_singleton_eq_bot]
    exact nz
  have hi := Valuation.HasExtension.algebraMap_injective (vK := valuation K) (vA := valuation E)
  obtain ⟨n,he⟩ := valuePower (algebraMap (integers K) (integers E) π)
    ((map_ne_zero_iff _ hi).mpr nz)
  rw [Valuation.HasExtension.val_algebraMap] at he
  have hm : (maximalIdeal (integers K)).ramificationIdx' (maximalIdeal (integers E)) = n := by
    apply Ideal.ramificationIdx'_spec ((mapBound h n).mpr he.le)
    rw [mapBound h,he]
    exact (pow_lt_pow_right_of_lt_one₀ uniformizer_pos uniformizer_lt_one n.lt_succ_self).not_ge
  rw [← Ideal.ramificationIdx'_eq_ramificationIdx _ _ hn,hm]
  exact he

end LanglandsBCLocal.Local.Tower
end

end LanglandsBCKit.LocalInterfaces
