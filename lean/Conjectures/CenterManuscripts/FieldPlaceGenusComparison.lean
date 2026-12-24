import Mathlib
set_option maxHeartbeats 1800000 in
theorem Conjectures.CenterManuscripts.FieldPlaceGenusComparison : (by
  classical
  exact let V := fun (K F : Type) [Field K] [Field F] [Algebra K F] => {v : Subalgebra K F // v ≠ ⊤ ∧ ∀ x : F, x ∈ v ∨ x⁻¹ ∈ v}; let genus := fun (K F : Type) [Field K] [Field F] [Algebra K F] => let A := Submodule.span K {f : V K F → F | {v | f v ∉ v.1}.Finite}; let B := Submodule.span K {f : V K F → F | ∃ c : F, ∀ v, f v - c ∈ v.1}; Module.finrank K (A ⧸ B.comap A.subtype); let adelic := fun (K F : Type) [Field K] [Field F] [Algebra K F] => let A := RestrictedProduct (fun _ : V K F => F) (fun v => v.1) Filter.cofinite; let I := Submodule.span K {x : A | ∀ v, x.1 v ∈ v.1}; let J := Submodule.span K {x : A | ∃ c : F, ∀ v, x.1 v = c}; Module.finrank K (A ⧸ (I ⊔ J)); ∀ (K F : Type) [Field K] [NumberField K] [Field F] [Algebra K F] , (∀ x : F, {w : V K F | x ∉ w.1}.Finite) → genus K F = adelic K F) := by

  classical
  intro V genus adelic K F _ _ _ _ hfin
  let D := RestrictedProduct (fun _ : V K F => F) (fun v => v.1) Filter.cofinite
  let A := Submodule.span K {f : V K F → F | {v | f v ∉ v.1}.Finite}
  let B := Submodule.span K {f : V K F → F | ∃ c : F, ∀ v, f v - c ∈ v.1}
  let I := Submodule.span K {x : D | ∀ v, x.1 v ∈ v.1}
  let J := Submodule.span K {x : D | ∃ c : F, ∀ v, x.1 v = c}
  let l : D →ₗ[K] (V K F → F) := {
    toFun := fun t => t.1
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective l := by
    intro x y h
    exact RestrictedProduct.ext _ _ (fun v => congrFun h v)
  have ha : A = LinearMap.range l := by
    apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      intro f hf
      exact ⟨⟨f, Filter.eventually_cofinite.mpr hf⟩, rfl⟩
    · rintro f ⟨t,rfl⟩
      exact Submodule.subset_span (Filter.eventually_cofinite.mp t.2)
  let e : D ≃ₗ[K] A := (LinearEquiv.ofInjective l hinj).trans (LinearEquiv.ofEq _ _ ha.symm)
  have emap : (I ⊔ J).map (e : D →ₗ[K] A) = B.comap A.subtype := by
    apply le_antisymm
    · refine Submodule.map_le_iff_le_comap.mpr (sup_le (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_))
      · intro t ht
        change (t.1 : V K F → F) ∈ B
        exact Submodule.subset_span ⟨0, fun v => by simpa using ht v⟩
      · rintro t ⟨c,h⟩
        change (t.1 : V K F → F) ∈ B
        exact Submodule.subset_span ⟨c, fun v => by simp [h v]⟩
    · have hb : B ≤ ((I ⊔ J).map (e : D →ₗ[K] A)).map A.subtype := by
        refine Submodule.span_le.mpr ?_
        rintro f ⟨c,h⟩
        let d : D := ⟨fun _ => c, Filter.eventually_cofinite.mpr (hfin c)⟩
        let r : D := ⟨fun v => f v - c, Filter.Eventually.of_forall h⟩
        have ri : r ∈ I := Submodule.subset_span h
        have dj : d ∈ J := Submodule.subset_span ⟨c, fun _ => rfl⟩
        refine ⟨e (r+d), ⟨r+d, Submodule.add_mem_sup ri dj, rfl⟩, ?_⟩
        funext v
        change f v - c + c = f v
        exact sub_add_cancel _ _
      intro t ht
      obtain ⟨s,hs,hst⟩ := hb (show t.1 ∈ B from ht)
      exact (Subtype.ext hst : s = t) ▸ hs
  exact (Submodule.Quotient.equiv _ _ e emap).finrank_eq.symm
