import Conjectures.LanglandsBridges.Assembly.LiuV4.DualSatake
namespace LiuGlobalTransfer.Dual
set_option maxHeartbeats 4000000
variable {k Γ : Type} [Field k] [Group Γ] {n m : ℕ}
  {G : Subgroup (M k n)ˣ} {H : Subgroup (M k m)ˣ}
  {σ : Γ →* Equiv.Perm (Fin n)} {τ : Γ →* Equiv.Perm (Fin m)}
  [TopologicalSpace Γ] [TopologicalSpace k] [IsTopologicalDivisionRing k]
  (K : Type) [Field K] [Algebra K k] [Algebra.IsAlgebraic K k]
def Param (W U : Set Γ) (σ : Γ →* Equiv.Perm (Fin n)) (ρ : Γ → G) :=
  Cocy W σ ρ ∧ Geom U ρ ∧ Defined K W ρ ∧ Complete W σ ρ

theorem paramMap (ι : k ≃+* ℂ) (W : Subgroup Γ) (U : Set Γ) (a : Stable G σ) (b : Stable H τ)
    (e : G ≃* H) (ht : Equivariance σ τ e) (he : Poly e)
    (hk : ∀ g, σ g = 1 ↔ τ g = 1) (ρ : Γ → G) (h : Param K W U σ ρ) :
    Param K W U τ (e ∘ ρ) :=
  ⟨(cocycle W a b e ht ρ).mp h.1,geomMap U e he ρ h.2.1,
    definedMap K W e he ρ h.1 h.2.2.1,completeMap ι W e he hk ρ h.1 h.2.2.2⟩

theorem params (ι : k ≃+* ℂ) (W : Subgroup Γ) (U : Set Γ) (a : Stable G σ) (b : Stable H τ)
    (e : G ≃* H) (ht : Equivariance σ τ e) (he : Poly e) (hi : Poly e.symm)
    (hk : ∀ g, σ g = 1 ↔ τ g = 1) (ρ : Γ → G) :
    Param K W U σ ρ ↔ Param K W U τ (e ∘ ρ) := by
  refine ⟨paramMap K ι W U a b e ht he hk ρ,fun h => ?_⟩
  have eq : e.symm ∘ (e ∘ ρ) = ρ := funext fun _ => e.symm_apply_apply _
  have back := paramMap K ι W U b a e.symm (ht.symm a b) hi (fun g => (hk g).symm) _ h
  rw [eq] at back
  exact back
#print axioms params
end LiuGlobalTransfer.Dual
