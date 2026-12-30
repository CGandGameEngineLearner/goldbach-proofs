import SeparableFixer
namespace ResearchSupport.Defs.Ramanujan.C3.OrbitField
open Field
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  (P : PinnedAction D) (b : Weight r)

open IntermediateField
variable {K : Type} [Field K] [Algebra F K] [Normal F K]

theorem realize_open (H : Subgroup (K ≃ₐ[F] K)) (ho : IsOpen (H : Set (K ≃ₐ[F] K))) :
    ∃ L : IntermediateField F K, FiniteDimensional F L ∧ Algebra.IsSeparable F L ∧
      L.fixingSubgroup = H := by
  obtain ⟨M,hM,hN,h⟩ := (krullTopology_mem_nhds_one_iff_of_normal F K _).mp
    (ho.mem_nhds (H.one_mem))
  let f := AlgEquiv.restrictNormalHom (F := F) (K₁ := K) M
  let T := IntermediateField.fixedField (H.map f)
  let L := T.map M.val
  have : FiniteDimensional F L :=
    Module.Finite.of_surjective (T.equivMap M.val).toLinearMap (T.equivMap M.val).surjective
  refine ⟨sepPart L,(sep_finite L).1,(sep_finite L).2,?_⟩
  rw [sep_fixes]
  have he : T.fixingSubgroup = H.map f := IntermediateField.fixingSubgroup_fixedField _
  ext σ
  have eq : σ ∈ L.fixingSubgroup ↔ f σ ∈ T.fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff,IntermediateField.mem_fixingSubgroup_iff]
    constructor
    · intro hs x hx
      apply Subtype.ext
      rw [show (f σ x).val = σ x.val from AlgEquiv.restrictNormalHom_apply M σ x]
      exact hs x.val ⟨x,hx,rfl⟩
    · rintro hs _ ⟨x,hx,rfl⟩
      exact (AlgEquiv.restrictNormalHom_apply M σ x).symm.trans (congrArg Subtype.val (hs x hx))
  rw [eq,he]
  refine ⟨?_,fun hs => ⟨σ,hs,rfl⟩⟩
  rintro ⟨τ,hτ,ht⟩
  have hm : τ⁻¹ * σ ∈ M.fixingSubgroup := by
    rw [← M.restrictNormalHom_ker,MonoidHom.mem_ker]
    change f (τ⁻¹ * σ) = 1
    rw [map_mul,map_inv,ht,inv_mul_cancel]
  simpa using H.mul_mem hτ (h hm)
