import Mathlib
namespace V4Elim
variable {k H : Type} [Field k] [Group H] {d : ℕ}
abbrev Mat (k : Type) (d : ℕ) := Matrix (Fin d) (Fin d) k

theorem full (n : ℕ) (B : Mat k (2*n+1)) (δ : H →* Mat k (2*n+1))
    (hB : IsUnit B)
    (hf : Set.Finite {u : Mat k (2*n+1) | IsUnit u ∧ u.transpose * B * u = B ∧ u.det = 1 ∧ ∀ g, u * δ g = δ g * u}) :
    Set.Finite {u : Mat k (2*n+1) | IsUnit u ∧ u.transpose * B * u = B ∧ ∀ g, u * δ g = δ g * u} := by
  apply (hf.union (hf.image (fun x => -x))).subset
  rintro u ⟨hu, he, hc⟩
  have hn := ((Matrix.isUnit_iff_isUnit_det B).mp hB).ne_zero
  have h := congrArg Matrix.det he
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at h
  have ht : u.det ^ 2 = 1 := by
    apply mul_right_cancel₀ hn
    rw [one_mul, sq, mul_right_comm]
    exact h
  rcases sq_eq_one_iff.mp ht with h1 | h1
  · exact Or.inl ⟨hu, he, h1, hc⟩
  · right
    refine ⟨-u, ⟨hu.neg, ?_, ?_, ?_⟩, neg_neg u⟩
    · simp only [Matrix.transpose_neg, neg_mul, mul_neg, neg_neg, he]
    · rw [Matrix.det_neg, Fintype.card_fin, pow_succ, pow_mul, neg_one_sq, one_pow, h1]
      simp
    · intro g
      rw [neg_mul, mul_neg, hc]

theorem prod (B x y : Mat k d) (hx : x.transpose * B * x = B) (hy : y.transpose * B * y = B) :
    (x * y).transpose * B * (x * y) = B := by
  calc
    _ = y.transpose * (x.transpose * B * x) * y := by rw [Matrix.transpose_mul]; simp only [mul_assoc]
    _ = B := by rw [hx, hy]

theorem move (B : Mat k d) (δ A : H →* Mat k d)
    (hf : Set.Finite {u : Mat k d | IsUnit u ∧ u.transpose * B * u = B ∧ ∀ g, u * δ g = δ g * u})
    (x : Mat k d) (hx : IsUnit x) (ho : x.transpose * B * x = B)
    (hi : ∀ g, x * δ g = A g * x) :
    Set.Finite {u : Mat k d | IsUnit u ∧ u.transpose * B * u = B ∧ ∀ g, u * A g = A g * u} := by
  let y := (↑(hx.unit⁻¹) : Mat k d)
  have hxy : x * y = 1 := hx.unit.val_inv
  have hyx : y * x = 1 := hx.unit.inv_val
  have hyo : y.transpose * B * y = B := by
    calc
      _ = y.transpose * (x.transpose * B * x) * y := by rw [ho]
      _ = (x*y).transpose * B * (x*y) := by rw [Matrix.transpose_mul]; simp only [mul_assoc]
      _ = B := by rw [hxy]; simp
  have hy (g : H) : y * A g = δ g * y := by
    calc
      _ = y * A g * (x * y) := by rw [hxy, mul_one]
      _ = y * (A g * x) * y := by simp only [mul_assoc]
      _ = _ := by rw [← hi, ← mul_assoc, hyx, one_mul]
  apply (hf.image (fun v => x * v * y)).subset
  rintro u ⟨hu, he, hc⟩
  refine ⟨y * u * x, ⟨((hx.unit⁻¹).isUnit.mul hu).mul hx, prod B _ _ (prod B _ _ hyo he) ho, ?_⟩, ?_⟩
  · intro g
    rw [mul_assoc, hi, ← mul_assoc, mul_assoc y u, hc, ← mul_assoc y, hy]
    simp only [mul_assoc]
  · change x * (y * u * x) * y = u
    rw [← mul_assoc, ← mul_assoc, hxy, one_mul, mul_assoc, hxy, mul_one]
end V4Elim
