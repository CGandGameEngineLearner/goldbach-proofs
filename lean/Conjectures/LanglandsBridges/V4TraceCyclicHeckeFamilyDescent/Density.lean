import Mathlib
namespace CH
open Module
set_option maxHeartbeats 400000 in
theorem density {k Z I : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group Z]
    [Fintype I] [DecidableEq I] (R : Z →* Matrix I I k)
    (hss : ∀ S : Submodule k (I → k), (∀ z v, v ∈ S → (R z).mulVec v ∈ S) →
      ∃ U : Submodule k (I → k), IsCompl S U ∧ ∀ z v, v ∈ U → (R z).mulVec v ∈ U)
    (T : Matrix I I k)
    (hc : ∀ U, (∀ z, U * R z = R z * U) → T*U=U*T) :
    T ∈ Submodule.span k (Set.range R) := by
  classical
  let r : Representation k Z (I → k) := Matrix.toLinAlgEquiv'.toMonoidHom.comp R
  let E := Matrix.toLinAlgEquiv' (R := k) (n := I)
  haveI : IsSemisimpleModule (MonoidAlgebra k Z) r.asModule := by
    apply (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule r).mp
    constructor
    intro W
    obtain ⟨V,hc',hV⟩ := hss W.toSubmodule (fun g _ hx => W.apply_mem_toSubmodule g hx)
    refine ⟨⟨V, fun g {_} => hV g _⟩, ?_⟩
    exact ⟨disjoint_iff.mpr (Subrepresentation.toSubmodule_injective hc'.inf_eq_bot),
      codisjoint_iff.mpr (Subrepresentation.toSubmodule_injective hc'.sup_eq_top)⟩
  let p : End (End (MonoidAlgebra k Z) r.asModule) r.asModule :=
    { toFun := fun x => E T x
      map_add' := fun x y => map_add (E T) x y
      map_smul' := by
        intro c x
        let f : End k (I → k) := c.restrictScalars k
        have h (g : Z) : E.symm f * R g = R g * E.symm f := by
          apply E.injective
          rw [map_mul,map_mul,E.apply_symm_apply]
          apply LinearMap.ext
          intro v
          have e := c.map_smul (MonoidAlgebra.of k Z g) (r.asModuleEquiv.symm v)
          change c (r.asAlgebraHom _ v) = r.asAlgebraHom _ (c _) at e
          rw [Representation.asAlgebraHom_of] at e
          exact e
        have he := congrArg E (hc _ h)
        rw [map_mul,map_mul,E.apply_symm_apply] at he
        exact DFunLike.congr_fun he x }
  let b := finBasis k (I → k)
  obtain ⟨a,ha⟩ := jacobson_density p (Finset.univ.image b)
  have he : E T = r.asAlgebraHom a :=
    b.ext fun i => ha (b i) (by exact Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩)
  rw [← E.symm_apply_apply T,he]
  clear he ha
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add,map_add]; exact Submodule.add_mem _ ha hb
  | single g z =>
    rw [Representation.asAlgebraHom_single,map_smul]
    change z • E.symm (E (R g)) ∈ _
    rw [E.symm_apply_apply]
    exact Submodule.smul_mem _ z (Submodule.subset_span ⟨g,rfl⟩)
end CH
