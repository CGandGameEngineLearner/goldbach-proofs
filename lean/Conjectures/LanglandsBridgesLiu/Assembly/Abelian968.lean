import Conjectures.LanglandsBridgesLiu.Assembly.MatrixBalance966
open MeasureTheory MeasureTheory.Measure
open scoped NNReal
namespace LiuGlobalTransfer
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

theorem balanceFromAbelianization (U : Subgroup H)
    (ho : IsOpen (U : Set H)) (hc : IsCompact (U : Set H)) (g : H)
    (finite : ∃ m : ℕ, 0 < m ∧ g^m ∈ U ⊔ Subgroup.center H ⊔ commutator H) :
    (U.map (MulAut.conj g).toMonoidHom).relIndex U =
    (U.map (MulAut.conj g⁻¹).toMonoidHom).relIndex U := by
  classical
  let : MeasurableSpace H := borel H
  have : BorelSpace H := ⟨rfl⟩
  have : LocallyCompactSpace H :=
    hc.locallyCompactSpace_of_mem_nhds_of_group (ho.mem_nhds U.one_mem)
  let μ : Measure H := haar
  let χ : H →* ℝ≥0ˣ := MonoidHom.toHomUnits modularCharacter
  have eq (x : H) : μ.map (· * x) = modularCharacterFun x • μ := by
    have : (μ.map (· * x)).Regular := Regular.map (Homeomorph.mulRight x)
    rw [modularCharacterFun_eq_haarScalarFactor μ]
    exact isMulLeftInvariant_eq_smul_of_regular (μ.map (· * x)) μ
  have aux (x : H) (h : μ.map (· * x) U = μ U) : x ∈ χ.ker := by
    rw [eq, _root_.smul_apply] at h
    have ec : (modularCharacterFun x : ENNReal) * μ U = 1 * μ U := by
      rw [one_mul]
      exact h
    have one := (ENNReal.mul_left_inj (ho.measure_pos μ ⟨1,U.one_mem⟩).ne' hc.measure_lt_top.ne).mp ec
    apply Units.ext
    change modularCharacterFun x = 1
    exact_mod_cast one
  have sub : U ⊔ Subgroup.center H ⊔ commutator H ≤ χ.ker := by
    refine sup_le (sup_le ?_ ?_) (Group.Abelianization.commutator_le_ker χ)
    · intro x hx
      apply aux
      rw [Measure.map_apply (measurable_mul_const x) ho.measurableSet]
      congr 1
      ext y
      exact U.mul_mem_cancel_right hx
    · intro x hx
      apply aux
      have comm : (· * x) = (x * ·) := funext (Subgroup.mem_center_iff.mp hx)
      rw [comm, IsMulLeftInvariant.map_mul_left_eq_self]
  obtain ⟨m,hm,hg⟩ := finite
  have h : modularCharacterFun g = 1 := by
    have e := congrArg Units.val (show χ (g^m) = 1 from sub hg)
    rw [map_pow, Units.val_pow_eq_pow_val] at e
    exact (pow_left_inj₀ zero_le zero_le hm.ne').mp (e.trans (one_pow m).symm)
  apply (balancedIndex_iff μ U ho hc g).mpr
  rw [eq,h,one_smul]
#print axioms balanceFromAbelianization
end LiuGlobalTransfer
