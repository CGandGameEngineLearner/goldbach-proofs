import Mathlib

theorem Conjectures.GeneralizedRamanujan.AverageCoinvariantKernel : (by
  classical
  exact ∀ (G : Type) [Group G] (K : Subgroup G) (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : G →* Module.End ℂ V) [Fintype K], ∀ v, ((∑ k : K, ρ k.val v)=0 ↔ v ∈ Submodule.span ℂ {w | ∃ k : K, ∃ x : V, w=ρ k.val x-x})) := by
  intro G _ K V _ _ ρ _ v
  let L := Submodule.span ℂ {w | ∃ k : K, ∃ x : V, w = ρ k.val x - x}
  let A : Module.End ℂ V := ∑ k : K, ρ k.val
  constructor
  · intro h
    have b : ∑ k : K, (ρ k.val v - v) ∈ L :=
      L.sum_mem fun k _ => Submodule.subset_span ⟨k,v,rfl⟩
    rw [Finset.sum_sub_distrib,h,zero_sub,Finset.sum_const,Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℂ] at b
    have n : (Fintype.card K : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    change v ∈ L
    simpa [n,smul_smul] using L.smul_mem ((Fintype.card K : ℂ)⁻¹) (L.neg_mem b)
  · have le : L ≤ LinearMap.ker A := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨k,x,rfl⟩
      change A (ρ k.val x - x) = 0
      rw [map_sub,sub_eq_zero]
      unfold A
      rw [LinearMap.sum_apply,LinearMap.sum_apply]
      exact Fintype.sum_equiv (Equiv.mulRight k) _ _ (fun i => by
        change ρ i.val (ρ k.val x) = ρ (i.val*k.val) x
        rw [map_mul,mul_apply_eq_comp])
    intro hv
    have t := LinearMap.mem_ker.mp (le hv)
    simpa only [A,LinearMap.sum_apply] using t
