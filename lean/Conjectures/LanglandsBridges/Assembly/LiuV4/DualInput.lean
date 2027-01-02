import Conjectures.LanglandsBridges.Assembly.LiuV4.GivenCusp
namespace LiuGlobalTransfer.Dual
variable {k Γ : Type} [Field k] [Group Γ] {n : ℕ}
  {G : Subgroup (M k n)ˣ} {σ : Γ →* Equiv.Perm (Fin n)}

theorem completeOfClosure [CharZero k] [IsAlgClosed k] {W : Set Γ}
    (group : ∃ W₀ : Subgroup Γ, (W₀ : Set Γ) = W)
    (ρ : Γ → G) (c : Cocy W σ ρ)
    (red : ReductiveClosure (fun g => g ∈ W) (fun g => (ρ g).val * TJ.perm k σ g)) :
    Complete W σ ρ := by
  obtain ⟨W₀,rfl⟩ := group
  refine complementOnKernel W₀ σ (fun g => (ρ g).val) ?_ red
  intro g hg a ha
  rw [map_inv]
  exact c g hg a ha

theorem changeKernel {W : Set Γ} (ρ : Γ → G) (h : Complete W σ ρ)
    {C : Γ → Prop} (eq : ∀ g, C g ↔ σ g = 1) :
    let stable := fun Y : Submodule k (Fin n → k) =>
      ∀ g ∈ W, C g → ∀ x ∈ Y, (ρ g).val.val.mulVec x ∈ Y
    ∀ Y, stable Y → ∃ Z, stable Z ∧ IsCompl Y Z := by
  intro stable Y hy
  obtain ⟨Z,hz,co⟩ := h Y (fun g hg he => hy g hg ((eq g).mpr he))
  exact ⟨Z,fun g hg he => hz g hg ((eq g).mp he),co⟩
end LiuGlobalTransfer.Dual
