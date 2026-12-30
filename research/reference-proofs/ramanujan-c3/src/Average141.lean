import Gram141
namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}
namespace AmbientModels

open Matrix
variable {d : ℕ}


open scoped ComplexOrder
variable {L : Type} [Group L] [Fintype L] (ρ : L →* (Matrix (Fin d) (Fin d) ℂ)) (H : (Matrix (Fin d) (Fin d) ℂ))

def averaged : (Matrix (Fin d) (Fin d) ℂ) := ∑ g : L, (ρ g)ᴴ * H * ρ g

theorem averaged_pos (h : H.PosDef) : (averaged ρ H).PosDef := by
  apply Matrix.posDef_sum Finset.univ_nonempty
  intro i _
  exact (Matrix.IsUnit.posDef_star_left_conjugate_iff ((Group.isUnit i).map ρ)).mpr h

theorem averaged_fixed (g : L) :
    (ρ g)ᴴ * averaged ρ H * ρ g = averaged ρ H := by
  unfold averaged
  rw [Finset.mul_sum,Finset.sum_mul]
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.mulRight g) (fun x => (ρ x)ᴴ * H * ρ x))
  apply Finset.sum_congr rfl
  intro i _
  change _ = (ρ (i*g))ᴴ * H * ρ (i*g)
  rw [map_mul,conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem averaged_inv (g : L) :
    (ρ g)ᴴ * averaged ρ H = averaged ρ H * ρ g⁻¹ := by
  calc
    _ = (ρ g)ᴴ * averaged ρ H * ρ g * ρ g⁻¹ := by
      rw [Matrix.mul_assoc _ (ρ g),← map_mul,mul_inv_cancel,map_one,Matrix.mul_one]
    _ = _ := by rw [averaged_fixed]

theorem averaged_pair (X Y : (Matrix (Fin d) (Fin d) ℂ))
    (h : ∀ g, (ρ g * X * ρ g⁻¹)ᴴ * H = H * (ρ g * Y * ρ g⁻¹)) :
    Xᴴ * averaged ρ H = averaged ρ H * Y := by
  unfold averaged
  rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  have e := congrArg (fun M => (ρ i)ᴴ * M * ρ i) (h i)
  rw [← Matrix.mul_assoc,← conjTranspose_mul,Matrix.mul_assoc _ (ρ i⁻¹),← map_mul,
    inv_mul_cancel,map_one,Matrix.mul_one,conjTranspose_mul] at e
  simpa only [Matrix.mul_assoc,← map_mul,inv_mul_cancel,map_one,Matrix.mul_one] using e

#print axioms averaged_pair
#print axioms averaged_pos
#print axioms averaged_inv
