import Mathlib

namespace AC
variable {Γ k : Type} [Group Γ] [Field k] {n : ℕ}


noncomputable def perm (k : Type) [Field k] (d : Γ →* Equiv.Perm (Fin n)) : Γ →* (Matrix (Fin n) (Fin n) k)ˣ :=
  (Matrix.permMatrixHom (n := Fin n) (R := k)).toHomUnits.comp d

theorem permAct (d : Γ →* Equiv.Perm (Fin n)) (g : Γ) (x : (Matrix (Fin n) (Fin n) k)) :
    (perm k d g).val * x * (perm k d g).inv =
    Matrix.of fun i j => x (d g⁻¹ i) (d g⁻¹ j) := by
  change (d g)⁻¹.permMatrix k * x * ((d g)⁻¹)⁻¹.permMatrix k = _
  rw [inv_inv,Equiv.Perm.permMatrix,Equiv.Perm.permMatrix,PEquiv.toMatrix_toPEquiv_mul,
    PEquiv.mul_toMatrix_toPEquiv,map_inv]
  rfl

theorem permPower (d : Γ →* Equiv.Perm (Fin n)) (g : Γ) (x : (Matrix (Fin n) (Fin n) k)ˣ) (m : ℕ) :
    ((x * perm k d g)^m).val =
    ((List.range m).map fun i => Matrix.of fun a b => x.val (d (g^i)⁻¹ a) (d (g^i)⁻¹ b)).prod *
      (perm k d (g^m)).val := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ,Units.val_mul,ih,List.range_succ,List.map_append,List.prod_append]
    simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
    rw [← permAct, pow_succ g m, map_mul,Units.val_mul,Units.val_mul]
    simp only [mul_assoc]
    rw [← mul_assoc (perm k d (g ^ m)).inv (perm k d (g ^ m)).val,show (perm k d (g ^ m)).inv * (perm k d (g ^ m)).val = 1 from (perm k d (g ^ m)).inv_val,one_mul]

theorem rangePower (d : Γ →* Equiv.Perm (Fin n)) (g : Γ) (x : (Matrix (Fin n) (Fin n) k)ˣ) (m : ℕ)
    (h : d (g ^ m) = 1) :
    ((List.range m).map fun i => Matrix.of fun a b => x.val (d (g^i)⁻¹ a) (d (g^i)⁻¹ b)).prod =
      ((x * perm k d g)^m).val := by
  have hP : perm k d (g^m) = 1 := by rw [perm,MonoidHom.comp_apply,h,map_one]
  rw [permPower,hP,Units.val_one,mul_one]

end AC
