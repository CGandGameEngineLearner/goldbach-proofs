import Mathlib
namespace V1Assembly
theorem kernelApprox {E G B : Type} [Group E] [Group G] [TopologicalSpace E]
    [IsTopologicalGroup E] [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    (p : E →* G) (Γ K : Subgroup E) (S : Set E)
    (bad : p.ker →* B) (L : Subgroup B) (ho : IsOpen (L : Set B))
    (density : DenseRange (fun z : ↥(Γ ⊓ p.ker : Subgroup E) =>
      bad ⟨z.val,z.property.2⟩))
    (good : ∀ z : p.ker, bad z ∈ L →
      z.val ∈ (Subgroup.closure ((K : Set E) ∪ S)).topologicalClosure) :
    p.ker ≤ (Subgroup.closure
      (((Γ ⊓ p.ker : Subgroup E) : Set E) ∪ (K : Set E) ∪ S)).topologicalClosure := by
  intro x hx
  let z : p.ker := ⟨x,hx⟩
  obtain ⟨a,ha⟩ := density.exists_mem_open
    (ho.preimage (show Continuous (fun b : B => b⁻¹ * bad z) by fun_prop)) ⟨bad z, by simp⟩
  let y : p.ker := ⟨a.val,a.property.2⟩
  have hy : bad (y⁻¹*z) ∈ L := by rw [map_mul,map_inv]; exact ha
  let R := Subgroup.closure
      (((Γ ⊓ p.ker : Subgroup E) : Set E) ∪ (K : Set E) ∪ S)
  have h1 : y.val ∈ R.topologicalClosure :=
    R.le_topologicalClosure (Subgroup.subset_closure (Or.inl (Or.inl a.property)))
  have hm : Subgroup.closure ((K : Set E) ∪ S) ≤ R :=
    Subgroup.closure_mono (by intro t ht; exact ht.imp (fun h => Or.inr h) id)
  have h2 : (y⁻¹*z).val ∈ R.topologicalClosure :=
    (closure_mono (show (↑(Subgroup.closure ((K : Set E) ∪ S)) : Set E) ⊆ R from hm))
      (good _ hy)
  change z.val ∈ R.topologicalClosure
  simpa only [← Subgroup.coe_mul, mul_inv_cancel_left] using R.topologicalClosure.mul_mem h1 h2
#print axioms kernelApprox
end V1Assembly
