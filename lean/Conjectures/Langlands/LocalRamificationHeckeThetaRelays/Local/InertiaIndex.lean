import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.TowerProduct
import Mathlib.NumberTheory.RamificationInertia.Galois

namespace LanglandsBCKit.LocalInterfaces

/-! Identify the cardinality of the subgroup acting trivially on
residues with the ramification index of Mathlib. All actions on rings
of integers are confined to this argument. -/

noncomputable section
namespace LanglandsBCLocal.Local.Tower

open ValuativeRel IsLocalRing
variable {K E : Type*} [Field K] [Field E] [Algebra K E] [ValuativeRel E]

def Preserves (K E : Type*) [Field K] [Field E] [Algebra K E] [ValuativeRel E] : Prop :=
  ∀ (s : E ≃ₐ[K] E) (x : E), valuation E x ≤ 1 → valuation E (s x) ≤ 1

abbrev integersAction (h : Preserves K E) : MulSemiringAction (E ≃ₐ[K] E) (integers E) where
  smul s x := ⟨s x,h s x x.property⟩
  mul_smul _ _ _ := rfl
  one_smul _ := rfl
  smul_zero s := Subtype.ext (s.map_zero)
  smul_one s := Subtype.ext (s.map_one)
  smul_add s x y := Subtype.ext (s.map_add x y)
  smul_mul s x y := Subtype.ext (s.map_mul x y)

variable [ValuativeRel K] [(valuation K).HasExtension (valuation E)]
  [FiniteDimensional K E] [IsGalois K E] (h : Preserves K E)

theorem galoisIntegers :
    let _ := integersAction h
    IsGaloisGroup (E ≃ₐ[K] E) (integers K) (integers E) := by
  let _ := integersAction h
  refine ⟨⟨?_⟩,⟨?_⟩,⟨?_⟩⟩
  · intro a b hab
    have eq (x : E) (hx : valuation E x ≤ 1) : a x = b x :=
      congrArg Subtype.val (hab ⟨x,hx⟩)
    ext x
    rcases le_total (valuation E x) 1 with hx|hx
    · exact eq x hx
    · have he := eq x⁻¹ (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ hx)
      rwa [map_inv₀, map_inv₀, inv_inj] at he
  · intro a r x
    apply Subtype.ext
    change a ((r • x : integers E) : E) = ((r • (a • x) : integers E) : E)
    rw [Valuation.HasExtension.val_smul, Valuation.HasExtension.val_smul, map_smul]
    rfl
  · intro b hb
    obtain ⟨a,ha⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := K) (b : E)).mpr
      (fun s => congrArg Subtype.val (hb s))
    have hv := (Valuation.HasExtension.val_map_le_one_iff (valuation K) (valuation E) a).mp
      (ha.symm ▸ b.property)
    exact ⟨⟨a,hv⟩,Subtype.ext ha⟩

variable [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [TopologicalSpace E] [IsNonarchimedeanLocalField E]

include h in
theorem finiteIntegers : Module.Finite (integers K) (integers E) := by
  let _ := integersAction h
  let _ := galoisIntegers h
  let _ := Algebra.IsInvariant.isIntegral (integers K) (integers E) (E ≃ₐ[K] E)
  let _ := IsIntegralClosure.of_isIntegrallyClosed (integers E) (integers K) E
  exact IsIntegralClosure.finite (integers K) K E (integers E)

theorem finiteAtMaximal (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] : Finite (maximalIdeal (integers K)).ResidueField := by
  let _ : Finite ((integers K) ⧸ maximalIdeal (integers K)) :=
    inferInstanceAs (Finite (residueField K))
  exact Finite.of_surjective _ (maximalIdeal (integers K)).bijective_algebraMap_quotient_residueField.2

include h in
theorem inertiaIndex (I : Subgroup (E ≃ₐ[K] E))
    (test : ∀ s, s ∈ I ↔ ∀ x : E, valuation E x ≤ 1 → valuation E (s x - x) < 1) :
    Nat.card I = (maximalIdeal (integers E)).ramificationIdx (integers K) := by
  let _ := integersAction h
  let _ := galoisIntegers h
  let _ := finiteIntegers h
  let _ := finiteAtMaximal K
  have eq : I = Ideal.inertia (E ≃ₐ[K] E) (maximalIdeal (integers E)) := by
    ext s
    rw [test, Ideal.mem_inertia]
    constructor
    · intro hx x
      exact Valuation.Integer.not_isUnit_iff_valuation_lt_one.mpr (hx _ x.property)
    · intro hx x hv
      exact Valuation.Integer.not_isUnit_iff_valuation_lt_one.mp (hx ⟨x,hv⟩)
  rw [eq,Ideal.card_inertia_eq_ramificationIdxIn (maximalIdeal (integers K)),
    Ideal.ramificationIdxIn_eq_ramificationIdx _ (maximalIdeal (integers E)) (E ≃ₐ[K] E)]

end LanglandsBCLocal.Local.Tower
end

end LanglandsBCKit.LocalInterfaces
