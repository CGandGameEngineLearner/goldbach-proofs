import Mathlib

namespace V1Assembly.TraceRoute

theorem radicalAction {G N M : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group N] [TopologicalSpace N] [Group M] (P : Subgroup G) (q : ↥P →* M)
    (ι : N →* ↥P) (emb : Topology.IsEmbedding ι) (ker : ι.range = q.ker)
    (z : ↥P) : ∃ A : N ≃ₜ* N, ∀ x, (ι x).val * z.val = z.val * (ι (A x)).val := by
  have lift (p : ↥P) (x : N) : ∃ y : N, ι y = p⁻¹ * ι x * p := by
    have hx : ι x ∈ q.ker := by rw [← ker]; exact ⟨x, rfl⟩
    change q (ι x) = 1 at hx
    change p⁻¹ * ι x * p ∈ ι.range
    rw [ker, MonoidHom.mem_ker, map_mul, map_mul, hx, map_inv, mul_one, inv_mul_cancel]
  choose F eq using lift
  have cont (p : ↥P) : Continuous (F p) := by
    apply emb.isInducing.continuous_iff.mpr
    have e : ι ∘ F p = fun x => p⁻¹ * ι x * p := funext (eq p)
    rw [e]
    exact (continuous_const.mul emb.continuous).mul continuous_const
  let A : N ≃ₜ* N := {
    toFun := F z
    invFun := F z⁻¹
    left_inv := by
      intro x
      apply emb.injective
      rw [eq, eq, inv_inv]
      group
    right_inv := by
      intro x
      apply emb.injective
      rw [eq, eq, inv_inv]
      group
    map_mul' := by
      intro x y
      apply emb.injective
      rw [eq, map_mul, map_mul, eq, eq]
      group
    continuous_toFun := cont z
    continuous_invFun := cont z⁻¹ }
  refine ⟨A, fun x => ?_⟩
  have h : ι x * z = z * ι (F z x) := by rw [eq]; group
  exact congrArg Subtype.val h

#print axioms radicalAction
end V1Assembly.TraceRoute
