import Mathlib
namespace GD

theorem geoBase {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
    (S : Set Ω) (halg : ∀ z : Ω, IsAlgebraic (Algebra.adjoin k S) z) :
    ∃ P : IntermediateField k Ω, IsGalois P Ω ∧
      ∀ g : Gal(Ω/k), g ∈ P.fixingSubgroup ↔ ∀ x ∈ S, g x = x := by
  let R := IntermediateField.adjoin k S
  let P := (perfectClosure R Ω).restrictScalars k
  have hRP : R ≤ P := fun x hx =>
    (perfectClosure R Ω).algebraMap_mem (⟨x,hx⟩ : R)
  have hle : Algebra.adjoin k S ≤ P.toSubalgebra :=
    Algebra.adjoin_le (fun x hx => hRP (IntermediateField.subset_adjoin k S hx))
  have hP (x : Ω) : IsAlgebraic P x := (halg x).tower_top_of_subalgebra_le hle
  haveI : Algebra.IsAlgebraic P Ω := ⟨hP⟩
  haveI : PerfectField P := inferInstanceAs (PerfectField (perfectClosure R Ω))
  haveI : Normal P Ω := { isAlgebraic := hP, splits' := fun _ => IsAlgClosed.splits _ }
  refine ⟨P, ⟨⟩, fun g => ?_⟩
  rw [IntermediateField.mem_fixingSubgroup_iff]
  refine ⟨fun h x hx => h x (hRP (IntermediateField.subset_adjoin k S hx)), ?_⟩
  intro h x hx
  have hR : ∀ x ∈ R, g x = x :=
    (IntermediateField.forall_mem_adjoin_smul_eq_self_iff k (S := S) g).mpr h
  have he : g.toAlgHom.toRingHom.comp (algebraMap (perfectClosure R Ω) Ω) =
      algebraMap (perfectClosure R Ω) Ω := by
    apply IsPurelyInseparable.injective_comp_algebraMap R (perfectClosure R Ω) Ω
    exact RingHom.ext fun a => hR a.val a.property
  exact DFunLike.congr_fun he (⟨x, hx⟩ : perfectClosure R Ω)

theorem geoEquiv {k Ω I : Type} [Field k] [Field Ω] [Algebra k Ω]
    (D : Subgroup ((Ω ≃ₐ[k] Ω) × (I → Multiplicative ℤ)))
    (G : Subgroup D) (hG : ∀ g : D, g ∈ G ↔ g.val.2 = 1) (P : IntermediateField k Ω)
    (hP : ∀ g : Gal(Ω/k), g ∈ P.fixingSubgroup ↔ (g, 1) ∈ D) :
    ∃ e : G ≃* Gal(Ω/P), ∀ g : G, ∀ x : Ω, e g x = g.val.val.1 x := by
  let e : G ≃* P.fixingSubgroup :=
    { toFun := fun g => ⟨g.val.val.1, (hP _).mpr (by
        rw [← (hG g.val).mp g.property]
        exact g.val.property)⟩
      invFun := fun a => ⟨⟨(a.val, 1), (hP _).mp a.property⟩, (hG _).mpr rfl⟩
      left_inv := by
        intro g
        exact Subtype.ext (Subtype.ext (Prod.ext rfl ((hG g.val).mp g.property).symm))
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }
  exact ⟨e.trans P.fixingSubgroupEquiv, fun _ _ => rfl⟩

end GD
