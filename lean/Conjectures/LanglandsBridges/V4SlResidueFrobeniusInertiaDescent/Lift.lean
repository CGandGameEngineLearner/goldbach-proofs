import Mathlib
namespace RF
variable {D B k : Type} [Group D] [Group B] [Field k] {n : ℕ}

theorem unique (hn : 2 ≤ n) (x y : kˣ)
    (e : (x : k) • (1 : Matrix (Fin n) (Fin n) k) = (y : k) • (1 : Matrix (Fin n) (Fin n) k)) : x=y := by
  let i : Fin n := ⟨0,by omega⟩
  exact Units.ext (by simpa [Matrix.smul_apply] using congrArg (fun A => A i i) e)

theorem lift (d : ℕ) (π : D →* B) (φ : D)
    (r : D →* Matrix (Fin n) (Fin n) k)
    (hn : 2 ≤ n) (s : B →* D) (hs : Function.RightInverse s π) (hsφ : s (π φ) = φ)
    (hd : ∀ g, (r g).det ^ d = 1)
    (hi : ∀ i : π.ker, ∃ z : kˣ, r i.val = (z : k) • (1 : Matrix (Fin n) (Fin n) k)) :
    ∃ χ : D →* kˣ, χ φ = 1 ∧ (∀ g, χ g ^ (n*d) = 1) ∧
      (∀ g, r (g * (s (π g))⁻¹) = (χ g : k) • (1 : Matrix (Fin n) (Fin n) k)) ∧
      (∀ i : π.ker, r i.val = (χ i.val : k) • (1 : Matrix (Fin n) (Fin n) k)) ∧
      (∀ g h, π g = π h → ((χ g)⁻¹ : kˣ).val • r g = ((χ h)⁻¹ : kˣ).val • r h) := by
  classical
  let t := s.comp π
  choose z hz using fun g : D => hi (⟨g * (t g)⁻¹, by
    change π (g * (s (π g))⁻¹) = 1
    rw [map_mul,map_inv,hs,mul_inv_cancel]⟩ : π.ker)
  change ∀ g, r (g * (t g)⁻¹) = (z g : k) • (1 : Matrix (Fin n) (Fin n) k) at hz
  have fac (g : D) : r g = (z g : k) • r (t g) := by
    have h := congrArg (fun A => A * r (t g)) (hz g)
    rwa [← map_mul,inv_mul_cancel_right,Matrix.smul_mul,one_mul] at h
  have zero (g : D) (hg : t g = g) : z g = 1 := by
    apply unique hn
    rw [← hz,hg,mul_inv_cancel,map_one,Units.val_one,one_smul]
  let χ : D →* kˣ :=
    { toFun := z
      map_one' := zero 1 (map_one t)
      map_mul' := by
        intro x y
        apply unique hn
        rw [← hz, map_mul r, map_mul r x y, fac x, fac y, map_mul t,
          smul_mul_assoc,mul_smul_comm,← mul_smul,smul_mul_assoc,← map_mul,← map_mul,
          mul_inv_cancel,map_one,Units.val_mul] }
  refine ⟨χ,zero φ hsφ,?_,hz,?_,?_⟩
  · intro g
    apply Units.ext
    have h := hd (g * (t g)⁻¹)
    rw [hz,Matrix.det_smul,Matrix.det_one,mul_one,Fintype.card_fin,← pow_mul] at h
    rw [Units.val_pow_eq_pow_val]
    exact h
  · intro i
    have h : t i.val = 1 := by
      change s (π i.val) = 1
      rw [show π i.val = 1 from i.property,map_one]
    rw [fac i.val,h,map_one]
    rfl
  · intro g h e
    have he : t g = t h := congrArg s e
    rw [fac g,fac h,he,Units.val_inv_eq_inv_val,Units.val_inv_eq_inv_val]
    change (z g : k)⁻¹ • (z g : k) • r (t h) = (z h : k)⁻¹ • (z h : k) • r (t h)
    rw [inv_smul_smul₀ (z g).ne_zero,inv_smul_smul₀ (z h).ne_zero]
end RF