import Mathlib

/-! Private P14 exact pure rational linear map cut. Original Hengbote/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
C05/Perm/Mixing.lean ac73600297b13ab46c56eecb63a7da00859b0d0a and C02/Sep.lean cd98b7436df9b96ffe7f671d1119c4eef29598ba.
Private namespace, no metric or separation witness. NEED-PC1. -/
noncomputable section
namespace Dot3Private.P14
abbrev Mixer (k D : ℕ) := ((Fin k × Fin D) → ℚ) ≃ₗ[ℚ] ((Fin k × Fin D) → ℚ)
def transpose (D : ℕ) : Mixer D D where
  toFun v ij := v ij.swap
  invFun v ij := v ij.swap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

variable {D k : ℕ}
abbrev Gate (D : ℕ) := (Fin D → ℚ) ≃ₗ[ℚ] (Fin D → ℚ)

def localGates (b : Fin k → Gate D) : Mixer k D where
  toFun v := fun (i,a) => b i (fun j => v (i,j)) a
  invFun v := fun (i,a) => (b i).symm (fun j => v (i,j)) a
  map_add' x _ := funext fun (i,a) => congrFun ((b i).map_add (fun j => x (i,j)) _) a
  map_smul' c x := funext fun (i,a) => congrFun ((b i).map_smul c (fun j => x (i,j))) a
  left_inv x := funext fun (i,a) => congrFun ((b i).symm_apply_apply (fun j => x (i,j))) a
  right_inv x := funext fun (i,a) => congrFun ((b i).apply_symm_apply (fun j => x (i,j))) a

def copyGate (b : Gate D) : Mixer D D :=
  (transpose D).trans ((localGates fun _ => b).trans (transpose D))

def phase (x : ZMod 2) : ℚ := if x = 0 then 1 else -1

def signGate (a : Fin D → ZMod 2) : Gate D where
  toFun v i := phase (a i) * v i
  invFun v i := phase (a i) * v i
  map_add' _ _ := funext fun _ => mul_add ..
  map_smul' _ _ := funext fun _ => mul_left_comm ..
  left_inv v := funext fun i => by dsimp [phase]; split <;> simp
  right_inv v := funext fun i => by dsimp [phase]; split <;> simp


def matrix (b : Gate D) : Matrix (Fin D) (Fin D) ℚ :=
  LinearMap.toMatrix' b.toLinearMap

theorem matrix_apply (b : Gate D) (i j) :
    matrix b i j = b (Pi.single j 1) i :=
  LinearMap.toMatrix'_apply ..

theorem matrix_unit (b : Gate D) : IsUnit (matrix b) := by
  refine ⟨⟨_, matrix b.symm, ?_, ?_⟩, rfl⟩ <;>
    simp only [matrix, ← LinearMap.toMatrix'_comp] <;> simp

end Dot3Private.P14
