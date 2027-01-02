import Conjectures.LanglandsBridges.Assembly.LiuV4.DualField
namespace LiuGlobalTransfer.Dual
open PinEquivariant
set_option maxHeartbeats 4000000
variable {k Γ : Type} [Field k] [Group Γ] {n m : ℕ}
  {G : Subgroup (M k n)ˣ} {H : Subgroup (M k m)ˣ}
  {σ : Γ →* Equiv.Perm (Fin n)} {τ : Γ →* Equiv.Perm (Fin m)}
def Sat (σ : Γ →* Equiv.Perm (Fin n)) (g : Γ) (x : G) (z : M k n) :=
  ∃ a b : G, let s := a.val.val * z * act (σ g) a.val.inv
             (b.val.val - 1)^n = 0 ∧ b.val.val*s = s*act (σ g) b.val.val ∧ x.val.val = b.val.val*s

theorem sat_iff (a : Stable G σ) (g : Γ) (x t : G) :
    Sat σ g x t.val.val ↔ ∃ y u : G, let s := y*t*rot a g y⁻¹
      (u.val.val - 1)^n = 0 ∧ u*s = s*rot a g u ∧ x = u*s := by
  constructor
  · rintro ⟨y,u,hu,hc,hx⟩
    exact ⟨y,u,hu,ext hc,ext hx⟩
  · rintro ⟨y,u,hu,hc,hx⟩
    exact ⟨y,u,hu,congrArg (fun z : G => z.val.val) hc,congrArg (fun z : G => z.val.val) hx⟩

variable [IsAlgClosed k] [CharZero k]
theorem satMap (a : Stable G σ) (b : Stable H τ) (e : G ≃* H)
    (ht : Equivariance σ τ e) (he : Poly e) (g : Γ) (x t : G)
    (h : Sat σ g x t.val.val) : Sat τ g (e x) (e t).val.val := by
  rw [sat_iff b]
  obtain ⟨y,u,hu,hc,hx⟩ := (sat_iff a g x t).mp h
  refine ⟨e y,e u,unip e he u hu,?_,?_⟩
  · have eq := congrArg e hc
    simp only [map_mul,ht.rot_eq a b,map_inv] at eq
    exact eq
  · have eq := congrArg e hx
    simp only [map_mul,ht.rot_eq a b,map_inv] at eq
    exact eq

theorem satake (a : Stable G σ) (b : Stable H τ) (e : G ≃* H)
    (ht : Equivariance σ τ e) (he : Poly e) (hi : Poly e.symm) (g : Γ) (x t : G) :
    Sat σ g x t.val.val ↔ Sat τ g (e x) (e t).val.val := by
  refine ⟨satMap a b e ht he g x t,fun h => ?_⟩
  simpa only [e.symm_apply_apply] using satMap b a e.symm (ht.symm a b) hi g (e x) (e t) h
#print axioms satake
end LiuGlobalTransfer.Dual
