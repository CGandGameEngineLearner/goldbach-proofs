import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.PrimitiveDigit
import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.IntegerContinuity
import Mathlib.RingTheory.Nakayama

namespace LanglandsBCKit.LocalInterfaces

/-! Pass from finite expansions to exact integral generation by
Nakayama over the base valuation ring. The base uniformizer need not
remain a uniformizer in the extension. -/

noncomputable section
namespace LanglandsBCLocal.Local.Tower

open ValuativeRel IsLocalRing Polynomial
variable {K E : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra K E] [(valuation K).HasExtension (valuation E)]

theorem generates [Module.Finite (integers K) (integers E)]
    {z : integers E} (hz : valuation E (difference z) = uniformizer E)
    (res : ∀ a : (residueField E)ˣ, ∃ n : ℕ, residue (integers E) (z ^ n) = a.val) :
    Algebra.adjoin (integers K) {z} = ⊤ := by
  let S := Algebra.adjoin (integers K) {z}
  have hs : z ∈ S := Algebra.subset_adjoin (Set.mem_singleton z)
  obtain ⟨a,ha⟩ := valuation_surjective (uniformizer K)
  let π : integers K := ⟨a,ha.le.trans uniformizer_lt_one.le⟩
  have hπ : π ∈ maximalIdeal (integers K) :=
    (residue_eq_zero_iff _).mp ((residueZero K π).mpr (ha.trans_lt uniformizer_lt_one))
  have nz : π ≠ 0 := by
    intro e
    have he : valuation K π = uniformizer K := ha
    rw [e,Subring.coe_zero,map_zero] at he
    exact uniformizer_ne_zero he.symm
  let t := algebraMap (integers K) (integers E) π
  have nt : t ≠ 0 := (map_ne_zero_iff _ (Valuation.HasExtension.algebraMap_injective
    (vK := valuation K) (vA := valuation E))).mpr nz
  obtain ⟨m,hm⟩ := valuePower t nt
  have dv : t ∣ difference z ^ m := by
    rw [(Valuation.integer.integers (valuation E)).dvd_iff_le]
    change valuation E ((difference z ^ m : integers E) : E) ≤ valuation E (t : E)
    rw [Subring.coe_pow,map_pow,hz,hm]
  obtain ⟨w,hw⟩ := dv
  have full : (⊤ : Submodule (integers K) (integers E)) ≤ S.toSubmodule := by
    apply Submodule.le_of_le_smul_of_le_jacobson Module.Finite.fg_top
      (I := maximalIdeal (integers K)) (by rw [← Ideal.jacobson_bot]; exact maximalIdeal_le_jacobson ⊥)
    intro y _
    obtain ⟨u,hu,v,hv⟩ := expansion hz res S hs m y
    exact Submodule.mem_sup.mpr ⟨u,hu,π • (w*v),Submodule.smul_mem_smul hπ Submodule.mem_top,
      by rw [hv,hw,mul_assoc,Algebra.smul_def]⟩
  exact top_unique fun _ _ => full Submodule.mem_top

variable [FiniteDimensional K E] [IsGalois K E]

theorem monogenic :
    ∃ z : integers E, valuation E (difference z) = uniformizer E ∧
      Algebra.adjoin (integers K) {z} = ⊤ := by
  let _ := finiteIntegers (preserves (K := K) (E := E))
  obtain ⟨z,hz,hr⟩ := primitiveDigit E
  exact ⟨z,hz,generates hz hr⟩

theorem integralGenerator : ∃ x : E, valuation E x ≤ 1 ∧ IntegralGenerator K x := by
  obtain ⟨z,_,hz⟩ := monogenic (K := K) (E := E)
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hz
  refine ⟨z,z.property,fun y hy => ?_⟩
  obtain ⟨p,hp⟩ := (show (⟨y,hy⟩ : integers E) ∈ (aeval z : Polynomial (integers K) →ₐ[integers K]
    integers E).range by rw [hz]; trivial)
  change aeval z p = (⟨y,hy⟩ : integers E) at hp
  have he := congrArg (integers E).subtype hp
  rw [aeval_def,hom_eval₂] at he
  exact ⟨p,he⟩

end LanglandsBCLocal.Local.Tower
end

end LanglandsBCKit.LocalInterfaces
