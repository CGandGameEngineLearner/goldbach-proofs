import RootEquivalence
namespace ResearchSupport.Defs.Ramanujan.C3.OrbitField
open Field
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  (P : PinnedAction D) (b : Weight r)

open Matrix
variable {L : Type} [Field L] [Algebra F L] [FiniteDimensional F L] [Algebra.IsSeparable F L]
local notation "Ω" => AlgebraicClosure F
variable {d : ℕ} (u : Module.Basis (Fin d) F L)

include u in
theorem embedding_index : Nonempty (Fin d ≃ (L →ₐ[F] Ω)) := by
  classical
  have hc : Nat.card (L →ₐ[F] Ω) = d := by
    rw [← Field.finSepDegree_eq_of_isAlgClosed F L Ω,
      Field.finSepDegree_eq_finrank_of_isSeparable F L,Module.finrank_eq_card_basis u,Fintype.card_fin]
  exact ⟨Fintype.equivOfCardEq (by rw [Fintype.card_fin,← Nat.card_eq_fintype_card,hc])⟩

theorem split_matrix (e : Fin d ≃ (L →ₐ[F] Ω)) :
    IsUnit (Algebra.embeddingsMatrixReindex F Ω u e).transpose.det := by
  rw [Matrix.det_transpose,isUnit_iff_ne_zero]
  intro h
  have hd := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two F Ω u e
  rw [h,zero_pow (by decide : 2 ≠ 0)] at hd
  exact Algebra.discr_not_zero_of_basis F u ((map_eq_zero_iff _ (algebraMap F Ω).injective).mp hd)

theorem split_coordinates :
    ∃ T : (Fin d → Ω) ≃ₗ[Ω] ((L →ₐ[F] Ω) → Ω),
      ∀ x i, T x i = ∑ j, i (u j) * x j := by
  obtain ⟨e⟩ := embedding_index u
  let M := (Algebra.embeddingsMatrixReindex F Ω u e).transpose
  let A := M.toLinearEquiv' (M.invertibleOfIsUnitDet (split_matrix u e))
  refine ⟨A.trans (LinearEquiv.funCongrLeft Ω Ω e.symm),?_⟩
  intro x i
  obtain ⟨l,rfl⟩ := e.surjective i
  change A x (e.symm (e l)) = _
  rw [Equiv.symm_apply_apply]
  change (M *ᵥ x) l = _
  rfl
