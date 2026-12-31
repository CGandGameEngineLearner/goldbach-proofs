import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.InertiaIndex
import Mathlib.Topology.Algebra.Module.FiniteDimension

namespace LanglandsBCKit.LocalInterfaces

/-! A compatible embedding of local fields is continuous. Conjugates
of an integral element are then bounded by the maximum on the compact
unit ball. The same argument compares intermediate valuations. -/

noncomputable section
namespace LanglandsBCLocal.Local.Tower

open ValuativeRel
open scoped WithZeroTopology

variable {K L E : Type*} [Field K] [Field L] [Field E] [Algebra K L] [Algebra K E]
  [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [(valuation K).HasExtension (valuation E)]

theorem continuousBase : Continuous (algebraMap K E) := by
  apply continuous_of_continuousAt_zero
  intro S hS
  rw [map_zero] at hS
  obtain ⟨r,hr⟩ := (IsValuativeTopology.mem_nhds_zero_iff S).mp hS
  obtain ⟨a,ha⟩ := valuation_surjective (uniformizer K)
  have he := (Valuation.HasExtension.val_map_lt_one_iff (valuation K) (valuation E) a).mpr
    (ha.trans_lt uniformizer_lt_one)
  obtain ⟨n,hn⟩ := exists_pow_lt₀ he r
  rw [Filter.mem_map,IsValuativeTopology.mem_nhds_zero_iff]
  refine ⟨Units.mk0 (uniformizer K ^ n) (pow_ne_zero _ uniformizer_ne_zero),fun x hx => hr ?_⟩
  have hx' : valuation K x < valuation K (a ^ n) := by rw [map_pow,ha]; exact hx
  have h := (Valuation.HasExtension.val_map_lt_iff (valuation K) (valuation E) _ _).mpr hx'
  rw [map_pow,map_pow] at h
  exact h.trans hn

variable [(valuation K).HasExtension (valuation L)] [FiniteDimensional K L]

theorem continuousEmbedding (j : L →ₐ[K] E) : Continuous j := by
  let _ := continuousSMul_of_algebraMap K L continuousBase
  let _ := continuousSMul_of_algebraMap K E continuousBase
  let _ := IsTopologicalAddGroup.rightUniformSpace K
  let _ := isUniformAddGroup_of_addCommGroup (G := K)
  let _ : (Valued.v (R := K)).RankOne :=
    Valuation.RankOne.ofRankLeOneStruct IsRankLeOne.nonempty.some
  let _ := Valued.toNontriviallyNormedField K (ValueGroupWithZero K)
  exact j.toLinearMap.continuous_of_finiteDimensional

theorem integralImage (j : L →ₐ[K] E) (x : L) (hx : valuation L x ≤ 1) :
    valuation E (j x) ≤ 1 := by
  have h := (IsNonarchimedeanLocalField.isCompact_closedBall L 1).exists_isMaxOn
    (f := fun a => valuation E (j a)) ⟨1,by simp⟩
    (IsValuativeTopology.continuous_valuation.comp (continuousEmbedding j)).continuousOn
  obtain ⟨a,ha,hm⟩ := h
  have h1 : valuation E (j 1) ≤ valuation E (j a) := hm (show valuation L 1 ≤ 1 by simp)
  rw [map_one,map_one] at h1
  apply le_of_mul_le_mul_right _ (one_pos.trans_le h1)
  rw [one_mul, ← map_mul, ← map_mul]
  apply hm
  rw [Set.mem_ofPred_eq,map_mul]
  exact (mul_le_mul_of_nonneg_right hx zero_le).trans ((one_mul _).le.trans ha)

theorem preserves [FiniteDimensional K E] : Preserves K E :=
  fun s x => integralImage s.toAlgHom x

variable [Algebra L E] [IsScalarTower K L E]

include K in
theorem intermediate : (valuation L).HasExtension (valuation E) := by
  apply Valuation.HasExtension.ofComapInteger
  let j := IsScalarTower.toAlgHom K L E
  ext x
  change valuation E (j x) ≤ 1 ↔ valuation L x ≤ 1
  refine ⟨fun h => le_of_not_gt (fun hx => ?_), integralImage j x⟩
  obtain ⟨a,ha⟩ := valuation_surjective (uniformizer K)
  have na : a ≠ 0 := by
    intro he
    rw [he,map_zero] at ha
    exact uniformizer_ne_zero ha.symm
  have hp : valuation L (algebraMap K L a) ≠ 0 :=
    (map_ne_zero _).mpr ((map_ne_zero _).mpr na)
  have hi : valuation L x⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hx
  obtain ⟨n,hn⟩ := exists_pow_lt₀ hi (Units.mk0 _ hp)
  have hv : valuation L (x⁻¹ ^ n / algebraMap K L a) ≤ 1 := by
    rw [map_div₀,map_pow,div_le_iff₀ (lt_of_le_of_ne zero_le hp.symm),one_mul]
    exact hn.le
  have hu := integralImage j _ hv
  rw [map_div₀,map_pow,map_inv₀,j.commutes,map_div₀,map_pow,map_inv₀] at hu
  have he := (Valuation.HasExtension.val_map_lt_one_iff (valuation K) (valuation E) a).mpr
    (ha.trans_lt uniformizer_lt_one)
  have hx0 : x ≠ 0 := by intro e; rw [e,map_zero] at hx; exact (not_lt_of_ge zero_le hx)
  have ne : valuation E (algebraMap K E a) ≠ 0 :=
    (map_ne_zero _).mpr ((map_ne_zero _).mpr na)
  have nx : valuation E (j x) ≠ 0 := (map_ne_zero _).mpr ((map_ne_zero _).mpr hx0)
  rw [div_le_iff₀ (lt_of_le_of_ne zero_le ne.symm),one_mul] at hu
  exact (not_lt_of_ge (one_le_pow₀ (one_le_inv₀ (lt_of_le_of_ne zero_le nx.symm) |>.mpr h)))
    (hu.trans_lt he)

end LanglandsBCLocal.Local.Tower
end

end LanglandsBCKit.LocalInterfaces
