import Midpoint139
namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}
namespace AmbientModels

open Matrix
variable {d : ℕ}


variable {L : Type} [Group L] (ρ : L →* (Matrix (Fin d) (Fin d) ℂ))

def dualRep : L →* (Matrix (Fin d) (Fin d) ℂ) where
  toFun u := (ρ u⁻¹)ᴴ
  map_one' := by simp
  map_mul' u v := by simp

def PolarStep (u p : L) : Prop := (ρ p)ᴴ = ρ p ∧ ρ u * (ρ u)ᴴ = ρ p ^ 4

theorem polar_dual {u p : L} (h : PolarStep ρ u p) : PolarStep (dualRep ρ) u p := by
  have h₁ : (ρ p⁻¹)ᴴ = ρ p⁻¹ := by
    apply left_inv_eq_right_inv (a := ρ p)
    · conv => lhs;rhs;rw [← h.1]
      rw [← conjTranspose_mul,← map_mul,mul_inv_cancel,map_one,conjTranspose_one]
    rw [← map_mul,mul_inv_cancel,map_one]
  constructor
  · change ((ρ p⁻¹)ᴴ)ᴴ = (ρ p⁻¹)ᴴ
    rw [h₁,h₁]
  change (ρ u⁻¹)ᴴ * ((ρ u⁻¹)ᴴ)ᴴ = ((ρ p⁻¹)ᴴ)^4
  rw [conjTranspose_conjTranspose,h₁]
  apply left_inv_eq_right_inv (a := ρ u * (ρ u)ᴴ)
  · rw [Matrix.mul_assoc,← Matrix.mul_assoc (ρ u⁻¹),← map_mul,inv_mul_cancel,map_one,Matrix.one_mul,
      ← conjTranspose_mul,← map_mul,mul_inv_cancel,map_one,conjTranspose_one]
  rw [h.2,← map_pow,← map_pow,← map_mul,inv_pow,mul_inv_cancel,map_one]

theorem gap_eq {u p : L} (h : PolarStep ρ u p) (x : L) :
    energy (ρ x - ρ x * ρ p * ρ p) =
    energy (ρ x) + energy (ρ (x*u)) - 2 * energy (ρ (x*p)) := by
  rw [map_mul,map_mul]
  exact gap _ _ _ h.1 h.2

#print axioms polar_dual
#print axioms gap_eq
