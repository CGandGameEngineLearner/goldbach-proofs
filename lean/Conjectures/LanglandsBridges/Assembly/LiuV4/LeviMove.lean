import Conjectures.LanglandsBridges.Assembly.LiuV4.CocycleField
namespace LiuGlobalTransfer.Levi
open PinEquivariant LiuGlobalTransfer.Dual LB4
set_option maxHeartbeats 3000000
variable {k Γ : Type} [Field k] [Group Γ] {n : ℕ}
  {G H : Subgroup (Dual.M k n)ˣ}
  {τ : Γ →* Equiv.Perm (Fin n)} {ρ : Γ → G} {ψ : Γ → H} {W : Set Γ}
  {a : (Dual.M k n)ˣ}

def Moves (W : Set Γ) (τ : Γ →* Equiv.Perm (Fin n)) (ρ : Γ → G) (ψ : Γ → H)
    (a : (Dual.M k n)ˣ) :=
  ∀ g ∈ W, (ψ g).val.val = a.val * (ρ g).val.val * act (τ g) a.inv

theorem cocycle (move : Moves W τ ρ ψ a) (mul : ∀ x ∈ W, ∀ y ∈ W, x*y ∈ W)
    (h : Cocy W τ ρ) : Cocy W τ ψ := by
  intro x hx y hy
  have prod (s : Equiv.Perm (Fin n)) (b c : Dual.M k n) :
      act s (b*c) = act s b * act s c := map_mul (Matrix.reindexRingEquiv k s) b c
  rw [move _ (mul x hx y hy),h _ hx _ hy,move x hx,move y hy,map_mul,act_mul,
    prod,prod]
  have hi : act (τ x) a.inv * act (τ x) a.val = 1 := by
    rw [← prod,a.inv_val]
    exact map_one (Matrix.reindexRingEquiv k (τ x))
  simp only [← mul_assoc]
  rw [mul_assoc _ (act (τ x) a.inv) (act (τ x) a.val),hi,mul_one]

theorem atKernel (move : Moves W τ ρ ψ a) (g : Γ) (hg : g ∈ W) (hk : τ g = 1) :
    (ψ g).val.val * a.val = a.val * (ρ g).val.val := by
  rw [move g hg,hk]
  change _ * a.inv * a.val = _
  rw [mul_assoc,a.inv_val,mul_one]

theorem one (move : Moves W τ ρ ψ a) (g : Γ) (hg : g ∈ W) (hk : τ g = 1) :
    ψ g = 1 ↔ ρ g = 1 := by
  have h := atKernel move g hg hk
  constructor
  · intro u
    rw [u] at h
    change 1 * a.val = _ at h
    rw [one_mul] at h
    apply Dual.ext
    exact a.isUnit.mul_left_cancel (by rw [← h]; exact (mul_one _).symm)
  · intro u
    rw [u] at h
    change _ = a.val * 1 at h
    rw [mul_one] at h
    apply Dual.ext
    exact a.isUnit.mul_right_cancel (by rw [h]; exact (one_mul _).symm)

theorem complete (move : Moves W τ ρ ψ a) (h : Complete W τ ρ) : Complete W τ ψ := by
  letI : Invertible a.val := a.invertible
  let e := Matrix.toLinearEquiv' a.val a.invertible
  let E := Submodule.orderIsoMapComap e
  have ht (g : Γ) (hg : g ∈ W) (hk : τ g = 1) (x : Fin n → k) :
      (ψ g).val.val.mulVec (e x) = e ((ρ g).val.val.mulVec x) := by
    change (ψ g).val.val.mulVec (a.val.mulVec x) = a.val.mulVec _
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,atKernel move g hg hk]
  intro Y hy
  obtain ⟨Z,hz,cp⟩ := h (E.symm Y) (by
    intro g hg hk x hx
    change e _ ∈ Y
    rw [← ht g hg hk]
    exact hy g hg hk _ hx)
  refine ⟨E Z,?_,?_⟩
  · intro g hg hk y hY
    obtain ⟨x,hx,rfl⟩ := (show ∃ x ∈ Z, e x = y from hY)
    rw [ht g hg hk]
    exact ⟨_,hz g hg hk x hx,rfl⟩
  · simpa only [OrderIso.apply_symm_apply] using E.isCompl_iff.mp cp
end LiuGlobalTransfer.Levi
