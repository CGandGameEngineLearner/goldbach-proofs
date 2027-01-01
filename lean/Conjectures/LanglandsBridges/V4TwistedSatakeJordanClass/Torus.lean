import Conjectures.LanglandsBridges.V4TwistedSatakeJordanClass.JordanPower

namespace TJ

set_option maxHeartbeats 400000 in
theorem torus : (by
  classical
  exact
    ∀ (k Γ : Type) [Field k] [IsAlgClosed k] [CharZero k] [Group Γ]
      (n : ℕ) (d : Γ →* Equiv.Perm (Fin n)) (g : Γ),
    let I := Fin n
    let M := Matrix I I k
    let act := fun (h : Γ) (a : M) => Matrix.of fun i j => a (d h⁻¹ i) (d h⁻¹ j)
    let P : M := Matrix.of fun i j => if i = d g j then 1 else 0
    let ss := fun x : M => ∃ b : Mˣ, ∀ i j, i ≠ j → (b.val * x * b.inv) i j = 0
    let norm := fun (m : ℕ) (x : M) =>
      ((List.range m).map fun i => act (g^i) x).prod
    let twistSS := fun x => ∃ m : ℕ, 0 < m ∧ d (g^m) = 1 ∧ ss (norm m x)
    let dec := fun x u s : M =>
      (u - 1)^n = 0 ∧ twistSS s ∧ u*s = s*act g u ∧ x = u*s
    let tor := fun (b : Mˣ) (z : I → kˣ) =>
      b.val * Matrix.diagonal (fun i => (z i).val) * act g b.inv
    ∀ b z, IsUnit (tor b z) ∧ twistSS (tor b z)) := by
  classical
  intro k Γ _ _ _ _ n d g I M act P ss norm twistSS dec tor b z
  let D : Mˣ := ⟨Matrix.diagonal (fun i => (z i).val),
    Matrix.diagonal (fun i => (z i).inv), by
      exact (Matrix.diagonal_mul_diagonal (fun i : Fin n => (z i).val)
        (fun i => (z i).inv)).trans (by simp only [Units.val_inv,Matrix.diagonal_one]), by
      exact (Matrix.diagonal_mul_diagonal (fun i : Fin n => (z i).inv)
        (fun i => (z i).val)).trans (by simp only [Units.inv_val,Matrix.diagonal_one])⟩
  let R := perm k d g
  let T := b * D * (R * b⁻¹ * R⁻¹)
  have ht : T.val = tor b z := by
    change b.val * D.val * (R.val * b.inv * R.inv) = b.val * D.val * act g b.inv
    exact congrArg (b.val * D.val * ·) (permAct d g b.inv)
  let m := orderOf (d g)
  have hm : d (g^m) = 1 := by rw [map_pow]; exact pow_orderOf_eq_one _
  rw [← ht]
  refine ⟨T.isUnit,m,orderOf_pos _,hm,b⁻¹,?_⟩
  have htr : T * R = b * (D * R) * b⁻¹ := by
    dsimp only [T]
    simp only [mul_assoc, inv_mul_cancel, mul_one]
  have e : b⁻¹ * (T * R)^m * b = (D * R)^m := by
    rw [htr,conj_pow,mul_assoc b⁻¹,mul_assoc _ b⁻¹ b,inv_mul_cancel,mul_one,inv_mul_cancel_left]
  have he : b⁻¹.val * norm m T.val * b⁻¹.inv = norm m D.val := by
    have hpow (x : Mˣ) : norm m x.val = ((x * R)^m).val := rangePower d g x m hm
    rw [hpow,hpow]
    exact congrArg Units.val e
  have diag (L : List ℕ) : ∀ i j : I, i ≠ j →
      ((L.map fun l => act (g^l) D.val).prod) i j = 0 := by
    induction L with
    | nil =>
      intro i j hij
      simp [hij]
    | cons l L ih =>
      intro i j hij
      rw [List.map_cons,List.prod_cons,Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro a _
      by_cases h : i = a
      · subst a
        rw [ih _ _ hij,mul_zero]
      · have ha : act (g^l) D.val i a = 0 :=
          Matrix.diagonal_apply_ne (fun j : Fin n => (z j).val) (fun ee => h ((d (g^l)⁻¹).injective ee))
        rw [ha,zero_mul]
  intro i j hij
  rw [he]
  exact diag (List.range m) i j hij

end TJ
