import Mathlib
namespace SU
variable {E : Type} [Field E] {n : ℕ}
abbrev G (E : Type) [Field E] (n : ℕ) := (Matrix (Fin n) (Fin n) E)ˣ
def unitary (σ : E ≃+* E) (J : Matrix (Fin n) (Fin n) E) (u : G E n) :=
  (u.val.map σ).transpose * J * u.val = J
theorem umul {σ : E ≃+* E} {J : Matrix (Fin n) (Fin n) E} {u v : G E n}
    (hu : unitary σ J u) (hv : unitary σ J v) : unitary σ J (u*v) := by
  unfold unitary at *
  rw [Units.val_mul, Matrix.map_mul, Matrix.transpose_mul]
  calc
    _ = (v.val.map σ).transpose * ((u.val.map σ).transpose * J * u.val) * v.val := by simp only [Matrix.mul_assoc]
    _ = J := by rw [hu,hv]

theorem uinv {σ : E ≃+* E} {J : Matrix (Fin n) (Fin n) E} {u : G E n}
    (hu : unitary σ J u) : unitary σ J u⁻¹ := by
  unfold unitary at *
  calc
    _ = ((u⁻¹).val.map σ).transpose * ((u.val.map σ).transpose * J * u.val) * (u⁻¹).val := by rw [hu]
    _ = J := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.transpose_mul, ← Matrix.map_mul,
        Units.mul_inv, Matrix.map_one, Matrix.transpose_one, Matrix.one_mul,
        Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one] <;> simp

theorem udiag (σ : E ≃+* E) (ϖ : Eˣ) (hϖ : σ ϖ.val = ϖ.val)
    (a : Fin n → ℤ) (d : G E n) (hr : ∀ i, a i.rev = -a i)
    (hd : d.val = Matrix.diagonal (fun i => ((ϖ ^ a i : Eˣ) : E)))
    (J : Matrix (Fin n) (Fin n) E) (hJ : ∀ i j, J i j ≠ 0 → i.val + j.val + 1 = n) :
    unitary σ J d := by
  have hs : (d.val.map σ).transpose = d.val := by
    rw [hd]
    ext i j
    by_cases h : i = j
    · subst j
      simp [Units.val_zpow_eq_zpow_val,map_zpow₀,hϖ]
    · simp [Matrix.diagonal_apply, h, Ne.symm h]
  unfold unitary
  rw [hs,hd]
  ext i j
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
  by_cases h : J i j = 0
  · simp [h]
  have eq : j = i.rev := by
    have z := hJ i j h
    apply Fin.ext
    rw [Fin.val_rev]
    omega
  rw [eq, hr, mul_right_comm, ← Units.val_mul, ← zpow_add]
  simp

theorem conj (O : ValuationSubring E) (σ : E ≃+* E) (ϖ : Eˣ)
    (hϖ : σ ϖ.val = ϖ.val) (hv : ∀ a : ℤ, ((ϖ ^ a : Eˣ) : E) ∈ O ↔ 0 ≤ a)
    (a : Fin n → ℤ) (d : G E n) (hr : ∀ i, a i.rev = -a i)
    (hd : d.val = Matrix.diagonal (fun i => ((ϖ ^ a i : Eˣ) : E)))
    (u : G E n) (J : Matrix (Fin n) (Fin n) E)
    (hJ : ∀ i j, J i j ≠ 0 → i.val + j.val + 1 = n)
    (hu : (u.val.map σ).transpose * J * u.val = J)
    (hi : ∀ i j, ((ϖ ^ (a j - a i) : Eˣ) : E) * u.val i j ∈ O ∧
      ((ϖ ^ (a j - a i) : Eˣ) : E) * (u⁻¹).val i j ∈ O) :
    (let k := d⁻¹ * u * d; (k.val.map σ).transpose * J * k.val = J ∧
      ∀ i j, k.val i j ∈ O ∧ (k⁻¹).val i j ∈ O) := by
  have ud := udiag σ ϖ hϖ a d hr hd J hJ
  have hd' : (d⁻¹).val = Matrix.diagonal (fun i => ((ϖ ^ (-a i) : Eˣ) : E)) := by
    let M := Matrix.diagonal (fun i => ((ϖ ^ (-a i) : Eˣ) : E))
    have h : d.val * M = 1 := by
      unfold M
      rw [hd, Matrix.diagonal_mul_diagonal]
      simp only [← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one]
      exact Matrix.diagonal_one
    calc
      _ = (d⁻¹).val * (d.val * M) := by rw [h,Matrix.mul_one]
      _ = M := by rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  have ee (v : G E n) (i j : Fin n) : (d⁻¹ * v * d).val i j =
      ((ϖ ^ (a j - a i) : Eˣ) : E) * v.val i j := by
    rw [Units.val_mul, Units.val_mul, hd, hd', Matrix.mul_diagonal, Matrix.diagonal_mul,
      sub_eq_neg_add, zpow_add, Units.val_mul, mul_right_comm]
  refine ⟨umul (umul (uinv ud) (show unitary σ J u from hu)) ud, ?_⟩
  intro i j
  rw [mul_inv_rev,mul_inv_rev,inv_inv,← mul_assoc,ee,ee]
  exact hi i j
end SU
