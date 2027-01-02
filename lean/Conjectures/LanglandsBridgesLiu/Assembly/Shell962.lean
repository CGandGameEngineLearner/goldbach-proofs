import Mathlib

namespace LiuGlobalTransfer.Reduction
set_option maxHeartbeats 12000000
variable {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]

theorem finiteCover (B : Set A) (compact : IsCompact B) (L : Subgroup A) (op : IsOpen (L : Set A)) :
    ∃ s : Finset A, ∀ x ∈ B, ∃ y∈s, ∃ j∈L, x = y*j := by
  classical
  let U := fun a : A => (fun x : A => a⁻¹*x) ⁻¹' (L : Set A)
  have ho (a) : IsOpen (U a) := op.preimage (continuous_const.mul continuous_id)
  have cov : B ⊆ ⋃ a, U a := by
    intro x _
    exact Set.mem_iUnion.mpr ⟨x,show x⁻¹*x ∈ L by simp⟩
  obtain ⟨s,hs⟩ := compact.elim_finite_subcover U ho cov
  refine ⟨s,fun x hx => ?_⟩
  obtain ⟨y,hy,hxy⟩ := Set.mem_iUnion₂.mp (hs hx)
  exact ⟨y,hy,y⁻¹*x,hxy,(mul_inv_cancel_left y x).symm⟩

theorem centralShell {Λ : Type} [CommGroup Λ] (Q : Subgroup A)
    (z : Λ →* Subgroup.center A) (T : Set (Subgroup.center A)) (ht : IsCompact T)
    (decomp : ∀ a : Subgroup.center A, ∃ b c : Subgroup.center A, ∃ t : Λ,
      b.val∈Q ∧ c∈T ∧ a=b*c*z t)
    (L : Subgroup A) (op : IsOpen (L : Set A)) (C : Set A) (hc : IsCompact C) :
    let Ξ := ((Subgroup.center A).subtype.comp z).range
    ∃ s : Finset A, ∀ q∈Q, ∀ a : Subgroup.center A, ∀ x∈C,
      ∃ δ : ↥(Q ⊔ Ξ), ∃ y∈s, ∃ j∈L, q*a.val*x=δ.val*y*j := by
  classical
  intro Ξ
  let m := fun p : Subgroup.center A × A => p.1.val * p.2
  have hm : Continuous m := (continuous_subtype_val.comp continuous_fst).mul continuous_snd
  obtain ⟨s,hs⟩ := finiteCover (m '' (T ×ˢ C)) ((ht.prod hc).image hm) L op
  refine ⟨s,fun q hq a x hx => ?_⟩
  obtain ⟨b,c,t,hb,hc',ha⟩ := decomp a
  obtain ⟨y,hy,j,hj,hxy⟩ := hs (c.val*x) ⟨(c,x),⟨hc',hx⟩,rfl⟩
  have hQ : Q ≤ Q ⊔ Ξ := le_sup_left
  have hΞ : Ξ ≤ Q ⊔ Ξ := le_sup_right
  refine ⟨⟨q*b.val*(z t).val, (Q ⊔ Ξ).mul_mem (hQ (Q.mul_mem hq hb)) (hΞ ⟨t,rfl⟩)⟩,y,hy,j,hj,?_⟩
  change q*a.val*x=q*b.val*(z t).val*y*j
  rw [ha,Subgroup.coe_mul,Subgroup.coe_mul, mul_assoc (q*b.val*(z t).val) y j,← hxy]
  rw [mul_assoc b.val,Subgroup.mem_center_iff.mp (z t).property c.val]
  simp only [mul_assoc]

omit [TopologicalSpace A] [IsTopologicalGroup A] in
theorem degreeSubgroup {Λ : Type} [CommGroup Λ] (d : A →* Λ)
    (z : Λ →* Subgroup.center A) (inj : Function.Injective (fun t => d (z t).val)) :
    let Ξ := ((Subgroup.center A).subtype.comp z).range
    Ξ ≤ Subgroup.center A ∧ Set.InjOn d (Ξ : Set A) := by
  intro Ξ
  constructor
  · rintro _ ⟨t,rfl⟩
    exact (z t).property
  rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩ e
  rw [inj (show d (z s).val = d (z t).val from e)]

#print axioms finiteCover
#print axioms centralShell
#print axioms degreeSubgroup
end LiuGlobalTransfer.Reduction
