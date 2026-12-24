import Mathlib

theorem CmpcAux.key {K F : Type} [Field K] [Field F] [Algebra K F] (A : Subalgebra K F)
    (hA : ∀ x : F, x ∈ A ∨ x⁻¹ ∈ A) (φ : A →ₐ[K] K) : algebraicClosure K F = ⊥ := by
  rw [eq_bot_iff]
  intro a ha
  have haA : a ∈ A := by
    rcases hA a with h | h
    · exact h
    · have hi : a⁻¹ ∈ algebraicClosure K F := (algebraicClosure K F).inv_mem ha
      have := A.inv_mem_of_algebraic (x := ⟨a⁻¹, h⟩) (mem_algebraicClosure_iff.mp hi)
      simpa using this
  by_contra hne
  have hb : a - algebraMap K F (φ ⟨a, haA⟩) ≠ 0 := by
    intro h
    apply hne
    rw [sub_eq_zero] at h
    rw [h]
    exact IntermediateField.algebraMap_mem _ _
  have hbmem : a - algebraMap K F (φ ⟨a, haA⟩) ∈ A := A.sub_mem haA (A.algebraMap_mem _)
  have hbalg : IsAlgebraic K (a - algebraMap K F (φ ⟨a, haA⟩)) :=
    mem_algebraicClosure_iff.mp
      ((algebraicClosure K F).sub_mem ha (IntermediateField.algebraMap_mem _ _))
  have hinv := A.inv_mem_of_algebraic (x := ⟨_, hbmem⟩) hbalg
  have h1 : (⟨_, hbmem⟩ : A) * ⟨_, hinv⟩ = 1 := Subtype.ext (mul_inv_cancel₀ hb)
  have h2 : φ ⟨_, hbmem⟩ = 0 := by
    have e : (⟨_, hbmem⟩ : A) = ⟨a, haA⟩ - algebraMap K A (φ ⟨a, haA⟩) := Subtype.ext rfl
    rw [e, map_sub, AlgHom.commutes]
    simp
  have h3 := congrArg φ h1
  rw [map_mul, h2, zero_mul, map_one] at h3
  exact zero_ne_one h3

theorem Conjectures.CenterManuscripts.FieldPlaceConstantField : (by
  classical
  exact let V := fun (K F : Type) [Field K] [Field F] [Algebra K F] => {v : Subalgebra K F // v ≠ ⊤ ∧ ∀ x : F, x ∈ v ∨ x⁻¹ ∈ v}; let R := fun (K F : Type) [Field K] [Field F] [Algebra K F] => {v : V K F | Nonempty (↥v.1 →ₐ[K] K)}; ∀ (K F : Type) [Field K] [NumberField K] [Field F] [Algebra K F] , (R K F).Nonempty → algebraicClosure K F = ⊥) := by
  intro V R K F _ _ _ _ hR
  obtain ⟨w, hw⟩ := hR
  obtain ⟨φ⟩ := hw
  exact CmpcAux.key w.1 w.2.2 φ
