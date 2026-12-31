import Conjectures.LanglandsBridges.Assembly.ConjugatePlaces
open Polynomial IntermediateField
namespace DanusWeil.Places
variable (k : Type) [Field k] [Fintype k]
theorem dense_degree : Dense (Subgroup.zpowers (phi k) : Set (G k)) := by
  let K := AlgebraicClosure k
  have : IsGalois k K := by rw [isGalois_iff];constructor <;> infer_instance
  let H : ClosedSubgroup (K ≃ₐ[k] K) :=
    ⟨(Subgroup.zpowers (phi k)).topologicalClosure,isClosed_closure⟩
  have hf : fixedField H.toSubgroup = ⊥ := by
    apply bot_unique
    intro x hx
    have hmem : (phi k)⁻¹ ∈ H.toSubgroup :=
      H.toSubgroup.inv_mem (subset_closure (Subgroup.mem_zpowers (phi k)))
    have h := (mem_fixedField_iff H.toSubgroup x).mp hx _ hmem
    have hpow : x ^ Fintype.card k = x := h
    have hs : (X ^ Fintype.card k - X : k[X]).Splits := by
      rw [splits_iff_card_roots,FiniteField.roots_X_pow_card_sub_X,natDegree_X_pow_sub_X Fintype.one_lt_card]
      simp
    apply IntermediateField.mem_bot.mpr
    apply hs.mem_range_of_isRoot (X_pow_sub_X_ne_zero Fintype.one_lt_card) (i := algebraMap k K)
    simp [IsRoot,hpow]
  have hh := InfiniteGalois.fixingSubgroup_fixedField H
  rw [hf,fixingSubgroup_bot] at hh
  intro x
  exact (show x ∈ H.toSubgroup from (show H.toSubgroup = ⊤ from hh.symm) ▸ Subgroup.mem_top x)

theorem coset_degree (D : Subgroup (G k)) (hc : IsClosed (D : Set (G k)))
    (d : ℕ) (hd : 0 < d) (h : (phi k)^d ∈ D) (x : G k) :
    ∃ n : ℤ, (phi k)^(-n) * x ∈ D := by
  let S := fun i : Fin d => {x : G k | (phi k)^(-(i.val:ℤ)) * x ∈ D}
  have hclosed : IsClosed (⋃ i, S i) :=
    isClosed_iUnion_of_finite fun i => hc.preimage (continuous_const.mul continuous_id)
  have hs : (Subgroup.zpowers (phi k) : Set (G k)) ⊆ ⋃ i, S i := by
    rintro _ ⟨m,rfl⟩
    have hm := Int.emod_nonneg m (show (d:ℤ) ≠ 0 by omega)
    have hn := Int.emod_lt_of_pos m (show (0:ℤ) < d by omega)
    let i : Fin d := ⟨(m%d).toNat,by omega⟩
    apply Set.mem_iUnion.mpr
    refine ⟨i,?_⟩
    change (phi k)^(-(i.val:ℤ)) * (phi k)^m ∈ D
    have he : -(i.val:ℤ) + m = (d:ℤ)*(m/d) := by
      have := Int.emod_add_mul_ediv m d
      unfold i
      simp only [Int.toNat_of_nonneg hm];omega
    rw [← zpow_add,he,zpow_mul,zpow_natCast]
    exact D.zpow_mem h _
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (closure_minimal hs hclosed (dense_degree k x))
  exact ⟨i.val,hi⟩
