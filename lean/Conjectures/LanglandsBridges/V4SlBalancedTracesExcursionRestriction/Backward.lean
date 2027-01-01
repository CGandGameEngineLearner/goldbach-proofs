import Conjectures.LanglandsBridges.V24Part7CuspidalSumWithAllMatrixTests

namespace BR
theorem backward {k Γ : Type} [Field k] [CharZero k] [Group Γ] {n : ℕ}
    (χ : Γ →* kˣ) :
    let M := Matrix (Fin n) (Fin n) k
    ∀ (a b : Γ →* Mˣ),
    let ss := fun s : Γ →* Mˣ =>
      let stable := fun D : Submodule k (Fin n → k) => ∀ g x, x ∈ D → (s g).val.mulVec x ∈ D
      ∀ D, stable D → ∃ D', stable D' ∧ IsCompl D D'
    ss a → ss b →
    (∀ g, (a g).val.trace = (χ g : k) * (b g).val.trace) →
    ∃ p : Mˣ, ∀ g, p.val * (a g).val = (χ g : k) • ((b g).val * p.val) := by
  intro M a b ss ha hb h
  let t : Γ →* M :=
    { toFun := fun g => (χ g : k) • (b g).val
      map_one' := by simp
      map_mul' := by
        intro g h
        simp only [map_mul,Units.val_mul,mul_smul]
        rw [smul_mul_assoc,mul_smul_comm] }
  have ht (D : Submodule k (Fin n → k)) :
      (∀ g x, x ∈ D → (t g).mulVec x ∈ D) ↔ (∀ g x, x ∈ D → (b g).val.mulVec x ∈ D) := by
    constructor
    · intro h g x hx
      have H := D.smul_mem ((χ g : k)⁻¹) (h g _ hx)
      change (χ g : k)⁻¹ • (((χ g : k) • (b g).val).mulVec x) ∈ D at H
      rwa [Matrix.smul_mulVec,inv_smul_smul₀ (χ g).ne_zero] at H
    · intro h g x hx
      change ((χ g : k) • (b g).val).mulVec x ∈ D
      rw [Matrix.smul_mulVec]
      exact D.smul_mem _ (h g x hx)
  obtain ⟨P,⟨p,rfl⟩,he⟩ := CuspidalSteps.matrix_equiv CuspidalSteps.trace_equiv
    ((Units.coeHom M).comp a) t ha
    (fun D hD => by
      obtain ⟨E,hE,hc⟩ := hb _ ((ht D).mp hD)
      exact ⟨E,(ht E).mpr hE,hc⟩)
    (fun g => by
      change (a g).val.trace = ((χ g : k) • (b g).val).trace
      rw [Matrix.trace_smul,smul_eq_mul,h])
  refine ⟨p,fun g => ?_⟩
  rw [← Matrix.smul_mul]
  exact he g
end BR