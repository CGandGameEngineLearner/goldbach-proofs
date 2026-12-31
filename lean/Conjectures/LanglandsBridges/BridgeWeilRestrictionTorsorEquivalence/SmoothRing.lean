import Conjectures.LanglandsBridges.BridgeWeilRestrictionTorsorEquivalence.Representation
import Conjectures.LanglandsBridges.BridgeWeilRestrictionTorsorEquivalence.Smooth
import Conjectures.LanglandsBridges.BridgeWeilRestrictionTorsorEquivalence.Fiber

namespace WRT

theorem faithful (R D : Type) [CommRing R] [CommRing D] [Algebra R D] [Module.Flat R D]
    (h : ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra R K], Nonempty (D →ₐ[R] K)) :
    Module.FaithfullyFlat R D := by
  refine { submodule_ne_top := ?_ }
  intro m hm he
  letI : Field (R ⧸ m) := Ideal.Quotient.field m
  let K := AlgebraicClosure (R ⧸ m)
  letI : Algebra R K := ((algebraMap (R ⧸ m) K).comp (Ideal.Quotient.mk m)).toAlgebra
  obtain ⟨f⟩ := h K
  have hle : m.map (algebraMap R D) ≤ RingHom.ker f.toRingHom := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    change f (algebraMap R D x) = 0
    rw [f.commutes]
    change algebraMap (R ⧸ m) K (Ideal.Quotient.mk m x) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
  rw [Ideal.smul_top_eq_map] at he
  have hone : (1 : D) ∈ m.map (algebraMap R D) := by
    change (1 : D) ∈ (m.map (algebraMap R D)).restrictScalars R
    rw [he]
    exact Submodule.mem_top
  have : f 1 = 0 := hle hone
  exact one_ne_zero ((map_one f).symm.trans this)

set_option maxHeartbeats 400000 in
theorem smoothRing :
    ∀ (R B C : Type) [CommRing R] [CommRing B] [CommRing C]
      [Algebra R B] [Module.Finite R B] [Module.Free R B] [Algebra B C]
      [Algebra.Smooth B C] [Module.FaithfullyFlat B C],
      ∃ (D : Type) (_ : CommRing D) (_ : Algebra R D) (_ : Module.FaithfullyFlat R D),
        Nonempty (C →ₐ[B] TensorProduct R B D) := by
  intro R B C _ _ _ _ _ _ _ _ _
  let b := Module.Free.chooseBasis R B
  obtain ⟨D, _, _, _, u, hu⟩ := rep b (Algebra.Presentation.ofFinitePresentation B C)
  have : Algebra.Smooth R D := smooth b u hu
  refine ⟨D, inferInstance, inferInstance, faithful R D ?_, ⟨u⟩⟩
  intro K _ _ _
  obtain ⟨g⟩ := section_geom (B := B) (C := C) R K
  obtain ⟨f, _⟩ := (hu K).2 g
  exact ⟨f⟩

end WRT
