import Mathlib

open scoped BigOperators
open DirichletCharacter

theorem unit_addchar_gauss_expansion {q : ℕ} [NeZero q]
    (ψ : AddChar (ZMod q) ℂ) (a k : ZMod q)
    (ha : IsUnit a) (hk : IsUnit k) :
    (∑ χ : DirichletCharacter ℂ q,
      gaussSum χ⁻¹ ψ * χ a * χ k) =
      (q.totient : ℂ) * ψ (a * k) := by
  classical
  let φ : ℂ := q.totient
  have horth (x : ZMod q) :
      (∑ χ : DirichletCharacter ℂ q, χ⁻¹ x * χ (a * k)) =
        if x = a * k then φ else 0 := by
    by_cases hx : IsUnit x
    · have hinv : Ring.inverse x = x⁻¹ := by
        symm
        exact ZMod.inv_eq_of_mul_eq_one q x (Ring.inverse x)
          (Ring.mul_inverse_cancel x hx)
      have ho := DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ) hx (a * k)
      simpa only [MulChar.inv_apply, hinv] using ho
    · rw [Finset.sum_eq_zero]
      · have hne : x ≠ a * k := by
          intro h
          exact hx (h ▸ ha.mul hk)
        simp [hne]
      · intro χ hχ
        rw [MulChar.map_nonunit (χ⁻¹) hx]
        simp
  calc
    _ = ∑ χ : DirichletCharacter ℂ q,
        (∑ x : ZMod q, χ⁻¹ x * ψ x) * χ a * χ k := by
          apply Finset.sum_congr rfl
          intro χ hχ
          simp only [gaussSum]
    _ = ∑ x : ZMod q, ∑ χ : DirichletCharacter ℂ q,
        (χ⁻¹ x * ψ x) * χ a * χ k := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
    _ = ∑ x : ZMod q, ψ x *
        (∑ χ : DirichletCharacter ℂ q, χ⁻¹ x * χ (a * k)) := by
          apply Finset.sum_congr rfl
          intro x hx
          calc
            (∑ χ : DirichletCharacter ℂ q,
                (χ⁻¹ x * ψ x) * χ a * χ k) =
              ∑ χ : DirichletCharacter ℂ q, ψ x * (χ⁻¹ x * χ (a * k)) := by
                apply Finset.sum_congr rfl
                intro χ hχ
                rw [map_mul]
                ring
            _ = ψ x * (∑ χ : DirichletCharacter ℂ q, χ⁻¹ x * χ (a * k)) := by
                rw [← Finset.mul_sum]
    _ = φ * ψ (a * k) := by
          simp_rw [horth]
          rw [show (∑ x : ZMod q, ψ x * (if x = a * k then φ else 0)) =
              ∑ x : ZMod q, (if x = a * k then φ * ψ x else 0) by
                apply Finset.sum_congr rfl
                intro x hx
                by_cases hxa : x = a * k <;> simp [hxa] <;> ring]
          rw [Finset.sum_ite_eq']
          simp
