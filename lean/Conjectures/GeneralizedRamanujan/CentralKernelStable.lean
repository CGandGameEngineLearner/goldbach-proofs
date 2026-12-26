import Mathlib

theorem Conjectures.GeneralizedRamanujan.CentralKernelStable : (by
  classical
  exact ∀ (V : Type) [AddCommGroup V] (I : Type) (χ : I → V →+ ℤ) (s : V ≃+ V) (p : Equiv.Perm I) (L : AddSubgroup V), (∀ x, (x ∈ L ↔ ∀ i, χ i x=0)) → (∀ i x, χ i (s x)=χ (p i) x) → ∃ e : L ≃+ L, ∀ x : L, (e x : V)=s x) := by
  classical
  intro V _ I χ s p L h hs
  have fix : ∀ x, s x ∈ L ↔ x ∈ L := by
    intro x
    rw [h, h x]
    constructor
    · intro hx i
      obtain ⟨j,rfl⟩ := p.surjective i
      rw [← hs]
      exact hx j
    · intro hx i
      rw [hs]
      exact hx _
  let f : L → L := fun x => ⟨s x.val, (fix x.val).mpr x.property⟩
  let g : L → L := fun x => ⟨s.symm x.val,
    (fix _).mp (by rw [s.apply_symm_apply]; exact x.property)⟩
  refine ⟨{ toFun := f
            invFun := g
            left_inv := fun x => Subtype.ext (s.symm_apply_apply x.val)
            right_inv := fun x => Subtype.ext (s.apply_symm_apply x.val)
            map_add' := fun x y => Subtype.ext (map_add s x.val y.val) }, fun _ => rfl⟩
