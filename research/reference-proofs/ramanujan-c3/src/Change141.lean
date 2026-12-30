import Average141
namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}
namespace AmbientModels

open Matrix
variable {d : ℕ}


theorem change_pair (P : (Matrix (Fin d) (Fin d) ℂ)ˣ) (X Y H : (Matrix (Fin d) (Fin d) ℂ))
    (hp : P.valᴴ * P.val = H) (h : Xᴴ * H = H * Y) :
    coordChange P Y = (coordChange P X)ᴴ := by
  subst H
  have e := congrArg (fun M => P.invᴴ * M * P.inv) h
  have f : P.invᴴ * P.valᴴ = 1 := by rw [← conjTranspose_mul,P.val_inv,conjTranspose_one]
  change P.val * Y * P.inv = (P.val * X * P.inv)ᴴ
  rw [conjTranspose_mul,conjTranspose_mul]
  simp only [Matrix.mul_assoc,← Matrix.mul_assoc P.invᴴ P.valᴴ,f,
    P.val_inv,Matrix.mul_one,Matrix.one_mul] at e ⊢
  exact e.symm

#print axioms change_pair
