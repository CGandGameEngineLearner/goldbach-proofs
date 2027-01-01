import MovedWeight141
namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}
namespace AmbientModels

open Matrix
variable {d : ℕ}


theorem phase_pair (X Y H T : (Matrix (Fin d) (Fin d) ℂ)) (c : ℂ)
    (hx : T * X = c • (X * T)) (hy : T * Y = star c • (Y * T))
    (he : Xᴴ * H = H * Y) :
    Xᴴ * (Tᴴ * H * T) = (Tᴴ * H * T) * Y := by
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← conjTranspose_mul,hx,conjTranspose_smul,
    conjTranspose_mul,smul_mul_assoc,smul_mul_assoc,Matrix.mul_assoc _ Xᴴ H,he,
    Matrix.mul_assoc _ T Y,hy,mul_smul_comm]
  simp only [Matrix.mul_assoc]

#print axioms phase_pair
