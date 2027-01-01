import Conjectures.LanglandsBridges.V4BProjectiveSymplecticSiegelBlocks.Split

namespace SB

theorem splitM {k Γ I : Type} [Field k] [Group Γ] [Fintype I] [DecidableEq I]
    (σ : Γ →* (Matrix I I k)ˣ)
    (hs : ∀ U, sstable (fun g => (σ g).val.mulVecLin) U →
       ∃ V, sstable (fun g => (σ g).val.mulVecLin) V ∧ IsCompl U V) :
    ∃ (s : ℕ) (P : Fin s → Matrix I I k), (∑ i, P i) = 1 ∧
      (∀ i, P i ≠ 0 ∧ P i * P i = P i ∧ (∀ g, Commute (P i) (σ g).val) ∧
        ∀ U : Submodule k (I → k), U ≤ LinearMap.range (P i).mulVecLin →
          (∀ g x, x ∈ U → (σ g).val.mulVec x ∈ U) → U = ⊥ ∨ U = LinearMap.range (P i).mulVecLin) ∧
      ∀ i j, i ≠ j → P i * P j = 0 := by
  let E : Matrix I I k ≃ₐ[k] Module.End k (I → k) := Matrix.toLinAlgEquiv'
  let T : Γ → Module.End k (I → k) := fun g => E (σ g).val
  obtain ⟨s, P, hsum, hP, hPP⟩ := SB.split T hs
  refine ⟨s, fun i => E.symm (P i), ?_, ?_, ?_⟩
  · rw [← map_sum, hsum, map_one]
  · intro i
    obtain ⟨hn, he, hc, hir⟩ := hP i
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact fun h => hn (E.symm.injective (h.trans (map_zero E.symm).symm))
    · rw [← map_mul, he]
    · intro g
      change E.symm (P i) * (σ g).val = (σ g).val * E.symm (P i)
      apply E.injective
      rw [map_mul, map_mul, E.apply_symm_apply]
      exact (hc g).eq
    · have h : (E.symm (P i)).mulVecLin = P i := E.apply_symm_apply _
      rw [h]
      exact hir
  · intro i j hij
    rw [← map_mul, hPP i j hij, map_zero]

end SB
