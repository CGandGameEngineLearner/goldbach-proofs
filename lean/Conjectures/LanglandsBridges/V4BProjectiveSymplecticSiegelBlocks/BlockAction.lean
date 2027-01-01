import Mathlib

namespace SB
open Matrix
variable {k Γ I J : Type} [Field k] [Group Γ] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem makeRep (σ : Γ →* (Matrix I I k)ˣ) (P : Matrix I I k)
    (hc : ∀ g, Commute P (σ g).val) (u : Matrix I J k) (v : Matrix J I k)
    (huv : u*v=P) (hvu : v*u=1) :
    ∃ ρ : Γ →* (Matrix J J k)ˣ, ∀ g, (σ g).val * u = u * (ρ g).val ∧
      v * (σ g).val = (ρ g).val * v := by
  have hpu : P * u = u := by rw [← huv, Matrix.mul_assoc, hvu, Matrix.mul_one]
  have hvp : v * P = v := by rw [← huv, ← Matrix.mul_assoc, hvu, Matrix.one_mul]
  let A := fun g => v * (σ g).val * u
  have hA (g : Γ) : (σ g).val * u = u * A g := by
    unfold A
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, huv, (hc g).eq, Matrix.mul_assoc, hpu]
  have hA' (g : Γ) : v * (σ g).val = A g * v := by
    unfold A
    rw [Matrix.mul_assoc, huv, Matrix.mul_assoc, ← (hc g).eq, ← Matrix.mul_assoc, hvp]
  let r : Γ →* Matrix J J k :=
    { toFun := A
      map_one' := by simp [A, hvu]
      map_mul' := by
        intro g h
        change v * (σ (g * h)).val * u = A g * A h
        rw [map_mul, Units.val_mul, ← Matrix.mul_assoc, hA' g, Matrix.mul_assoc, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc v (σ h).val u]
      }
  exact ⟨r.toHomUnits, fun g => ⟨hA g, hA' g⟩⟩

theorem irred (σ : Γ →* (Matrix I I k)ˣ) (P : Matrix I I k)
    (hir : ∀ U : Submodule k (I → k), U ≤ LinearMap.range P.mulVecLin →
      (∀ g x, x ∈ U → (σ g).val.mulVec x ∈ U) → U = ⊥ ∨ U = LinearMap.range P.mulVecLin)
    (u : Matrix I J k) (v : Matrix J I k) (huv : u*v=P) (hvu : v*u=1)
    (ρ : Γ →* (Matrix J J k)ˣ) (hr : ∀ g, (σ g).val * u = u * (ρ g).val) :
    ∀ U : Submodule k (J → k), (∀ g x, x ∈ U → (ρ g).val.mulVec x ∈ U) → U = ⊥ ∨ U = ⊤ := by
  intro U hU
  have inv (x : J → k) : v.mulVec (u.mulVec x) = x := by
    rw [Matrix.mulVec_mulVec, hvu, Matrix.one_mulVec]
  have mem (x : J → k) : u.mulVec x ∈ LinearMap.range P.mulVecLin := by
    refine ⟨u.mulVec x, ?_⟩
    rw [Matrix.mulVecLin_apply, ← huv, ← Matrix.mulVec_mulVec, inv]
  have hl : U.map u.mulVecLin ≤ LinearMap.range P.mulVecLin := by
    rintro _ ⟨x,_,rfl⟩
    exact mem x
  have hs : ∀ g x, x ∈ U.map u.mulVecLin → (σ g).val.mulVec x ∈ U.map u.mulVecLin := by
    rintro g _ ⟨x,hx,rfl⟩
    refine ⟨_,hU g x hx,?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, hr]
  rcases hir _ hl hs with h | h
  · left
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hz : u.mulVec x ∈ U.map u.mulVecLin := ⟨x,hx,rfl⟩
    rw [h, Submodule.mem_bot] at hz
    rw [← inv x, hz, Matrix.mulVec_zero]
  · right
    rw [Submodule.eq_top_iff']
    intro x
    have hx := mem x
    rw [← h] at hx
    obtain ⟨y,hy,he⟩ := hx
    have he' := congrArg v.mulVec he
    rw [Matrix.mulVecLin_apply, inv, inv] at he'
    exact he' ▸ hy

theorem simil (B : Matrix I I k) (σ : Γ →* (Matrix I I k)ˣ) (χ : Γ →* kˣ)
    (hσ : ∀ g, (σ g).val.transpose * B * (σ g).val = (χ g : k) • B)
    (u : Matrix I J k) (ρ : Γ →* (Matrix J J k)ˣ)
    (hr : ∀ g, (σ g).val * u = u * (ρ g).val) (g : Γ) :
    (ρ g).val.transpose * (u.transpose * B * u) * (ρ g).val =
      (χ g : k) • (u.transpose * B * u) := by
  calc
    _ = (u * (ρ g).val).transpose * B * (u * (ρ g).val) := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = u.transpose * ((σ g).val.transpose * B * (σ g).val) * u := by
      rw [← hr]
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = _ := by rw [hσ, Matrix.mul_smul, Matrix.smul_mul]

end SB
