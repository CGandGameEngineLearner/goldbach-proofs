import Conjectures.LanglandsBridges.Assembly.LiuV4.CrossJordan
import Conjectures.LanglandsBridges.V4TwistedSatakeJordanClass
namespace LiuGlobalTransfer.Dual
open PinEquivariant
set_option maxHeartbeats 5500000
variable {k Γ : Type} [Field k] [IsAlgClosed k] [CharZero k] [Group Γ] {n m : ℕ}
  {G : Subgroup (M k n)ˣ} {H : Subgroup (M k m)ˣ}
  {σ : Γ →* Equiv.Perm (Fin n)} {τ : Γ →* Equiv.Perm (Fin m)}

theorem matchJordan (hn : 0 < n) (hm : 0 < m) (A : Stable G σ) {W : Set Γ}
    (f : G →* H) (hf : RegularHom f) (a : Γ → H) (h : Compatible W σ τ f a)
    (g : Γ) (hg : g ∈ W) (ha : TwSS τ g (a g).val.val) (r : G)
    (b : G) (z : Fin n → kˣ) (u : G) (c : H) (t : Fin m → kˣ) (v : H) :
    let x := b.val.val * Matrix.diagonal (fun i => (z i).val) * act (σ g) b.val.inv
    let y := c.val.val * Matrix.diagonal (fun i => (t i).val) * act (τ g) c.val.inv
    (u.val.val - 1)^n = 0 → u.val.val*x = x*act (σ g) u.val.val →
    r.val.val = u.val.val*x →
    (v.val.val - 1)^m = 0 → v.val.val*y = y*act (τ g) v.val.val →
    (f r * a g).val.val = v.val.val*y →
    ∃ s : G, s.val.val = x ∧ (f s * a g).val.val = y := by
  intro x y un uc ux vn vc vy
  have src := (Conjectures.LanglandsBridges.V4TwistedSatakeJordanClass k Γ n σ g hn).2.1 b.val z
  have tgt := (Conjectures.LanglandsBridges.V4TwistedSatakeJordanClass k Γ m τ g hm).2.2.2
  simp only [map_inv] at src tgt
  let s := u⁻¹ * r
  have sx : s.val.val = x := by
    change u.val.inv * r.val.val = x
    rw [ux, ← mul_assoc, u.val.inv_val, one_mul]
  have hj : Jord σ g r u s := by
    refine ⟨un, ?_, ?_, (mul_inv_cancel_left u r).symm⟩
    · rw [sx]
      exact src.2
    · rw [sx]
      exact uc
  obtain ⟨nu,semi,comm,prod⟩ := pushJordan A f hf a h g hg ha r u s hj
  have decprod : (f r * a g).val.val = (f u).val.val * (f s * a g).val.val :=
    congrArg (fun q : H => q.val.val) prod
  exact ⟨s,sx,(tgt _ _ _ c.val t v.val.val ⟨nu,semi,comm,decprod⟩ vn vc vy).2⟩
#print axioms matchJordan
end LiuGlobalTransfer.Dual
