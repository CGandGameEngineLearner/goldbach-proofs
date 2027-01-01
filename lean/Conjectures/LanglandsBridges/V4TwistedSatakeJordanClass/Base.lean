import Conjectures.LanglandsBridges.V4TwistedSatakeJordanClass.JordanPower
import Conjectures.LanglandsBridges.V4TwistedSatakeJordanClass.Diagonal
import Conjectures.LanglandsBridges.V4FunEffectiveFrobeniusJordanDescent

namespace TJ

theorem perm_eq (k : Type) [Field k] {Γ : Type} [Group Γ] {n : ℕ}
    (d : Γ →* Equiv.Perm (Fin n)) (g : Γ) :
    (perm k d g).val = Matrix.of fun i j => if i = d g j then (1:k) else 0 := by
  change (d g)⁻¹.permMatrix k = _
  rw [← Matrix.transpose_permMatrix]
  ext i j
  simp [eq_comm]

theorem isUnit_of_unip {k : Type} [Field k] {n : ℕ} (x : Matrix (Fin n) (Fin n) k)
    (h : (x-1)^n=0) : IsUnit x := by
  simpa only [sub_add_cancel] using (show IsNilpotent (x-1) from ⟨n,h⟩).isUnit_add_one

end TJ
