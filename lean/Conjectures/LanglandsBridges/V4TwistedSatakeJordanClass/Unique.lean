import Conjectures.LanglandsBridges.V4TwistedSatakeJordanClass.Base

namespace TJ

set_option maxHeartbeats 400000 in
theorem unique : (by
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
    (∀ x : Mˣ, twistSS x.val ↔ Module.End.IsSemisimple (x.val * P).toLin') →
    ∀ x u s v t : M, dec x u s → dec x v t → IsUnit t → u = v ∧ s = t) := by
  classical
  intro k Γ _ _ _ _ n d g I M act P ss norm twistSS dec tor hss x u s v t h₁ h₂ ht
  obtain ⟨hu,hs,hc,hx⟩ := h₁
  obtain ⟨hv,hts,hc',hx'⟩ := h₂
  have hU := isUnit_of_unip u hu
  have hV := isUnit_of_unip v hv
  have hS : IsUnit s := isUnit_of_mul_isUnit_right (show IsUnit (u * s) by
    rw [← hx, hx']
    exact hV.mul ht)
  let Q := perm k d g
  have hQ : Q.val = P := perm_eq k d g
  have comm (a b : Mˣ) (h : a.val * b.val = b.val * act g a.val) :
      Commute (b * Q) a := by
    change b * Q * a = a * (b * Q)
    apply Units.ext
    change b.val * Q.val * a.val = a.val * (b.val * Q.val)
    have he : act g a.val = Q.val * a.val * Q.inv := (permAct d g a.val).symm
    rw [← mul_assoc a.val, h, he, mul_assoc b.val _ Q.val, mul_assoc _ Q.inv, Q.inv_val,
      mul_one, mul_assoc]
  have sem (a : Mˣ) (h : twistSS a.val) : Module.End.IsSemisimple (a * Q).val.toLin' := by
    rw [Units.val_mul, hQ]
    exact (hss a).mp h
  obtain ⟨U,rfl⟩ := hU
  obtain ⟨V,rfl⟩ := hV
  obtain ⟨S,rfl⟩ := hS
  obtain ⟨T,rfl⟩ := ht
  have c := comm U S hc
  have c' := comm V T hc'
  have e : S * Q * U = T * Q * V := by
    rw [c.eq, c'.eq, ← mul_assoc, ← mul_assoc]
    exact congrArg (fun a : Mˣ => a * Q) (Units.ext (hx.symm.trans hx'))
  obtain ⟨e₁,e₂⟩ := FDJordan.unique c (sem S hs) ⟨n,hu⟩ c' (sem T hts) ⟨n,hv⟩ e
  exact ⟨congrArg Units.val e₂,congrArg Units.val (mul_right_cancel e₁)⟩

end TJ
