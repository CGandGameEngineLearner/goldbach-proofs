import Mathlib
open Module

namespace LiuRepair

/-- Supplies the intra-block hypothesis of V225Part2IrreducibleTraceSeparation. -/
theorem scalar_on_irreducibles
    (k Z I : Type) [Field k] [IsAlgClosed k] [Group Z]
    (d : I → ℕ) (R : ∀ i, Z →* Matrix (Fin (d i)) (Fin (d i)) k)
    (hd : ∀ i, 0 < d i)
    (hirr : ∀ i, ∀ W : Submodule k (Fin (d i) → k),
      (∀ z, ∀ v ∈ W, (R i z).mulVec v ∈ W) → W = ⊥ ∨ W = ⊤) :
    ∀ i, ∀ T : Matrix (Fin (d i)) (Fin (d i)) k,
      (∀ z, T * R i z = R i z * T) →
        ∃ c : k, T = c • (1 : Matrix (Fin (d i)) (Fin (d i)) k) := by
  intro i T h
  let : Nonempty (Fin (d i)) := ⟨⟨0,hd i⟩⟩
  let f := Matrix.toLin' T
  obtain ⟨c,hc⟩ := Module.End.exists_eigenvalue f
  have hs : ∀ z, ∀ v ∈ Module.End.eigenspace f c, (R i z).mulVec v ∈ Module.End.eigenspace f c := by
    intro z v hv
    rw [Module.End.mem_eigenspace_iff] at hv ⊢
    change T.mulVec v = c • v at hv
    change T.mulVec _ = _
    rw [Matrix.mulVec_mulVec, h, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul]
  have ht := (hirr i _ hs).resolve_left hc
  refine ⟨c, Matrix.toLin'.injective ?_⟩
  apply LinearMap.ext
  intro v
  have hv := Module.End.mem_eigenspace_iff.mp (show v ∈ Module.End.eigenspace f c by rw [ht]; trivial)
  simpa [f] using hv
end LiuRepair
#print axioms LiuRepair.scalar_on_irreducibles
