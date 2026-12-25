import Mathlib

open Polynomial Finset

theorem Conjectures.Goldbach.RoughChar2ParallelDenomAndCubicVanishing : (by
  classical
  exact
    (∀ {K : Type} [Field K] [Fintype K] [CharP K 2], Fintype.card K = 4 →
      let psi : K → ℤ := fun a => if a + a ^ 2 = 0 then 1 else -1
      (∀ x : K, x ≠ 0 → x ^ 3 = 1) ∧
      (∀ x : K, x ≠ 0 → x ≠ 1 → x * (x + 1) = 1 ∧ x⁻¹ + (x + 1)⁻¹ = 1) ∧
      (∀ a : K, a + a ^ 2 = 0 ∨ a + a ^ 2 = 1) ∧
      (∀ a b : K, psi (a + b) = psi a * psi b) ∧
      (∑ X ∈ Finset.univ.filter (fun x : K => x ≠ 0 ∧ x ≠ 1),
        ∑ Y : K, psi (Y ^ 3 * (X⁻¹ + (X + 1)⁻¹))) = 8) ∧
    (∀ {K : Type} [Field K] [CharP K 2] {ι : Type} (I : Finset ι) (c v : ι → K),
      (∑ j ∈ I, Polynomial.C (c j) * (Polynomial.X + Polynomial.C (v j)) ^ 3 = 0) ↔
        ((∑ j ∈ I, c j) = 0 ∧ (∑ j ∈ I, c j * v j) = 0 ∧
         (∑ j ∈ I, c j * (v j) ^ 2) = 0 ∧ (∑ j ∈ I, c j * (v j) ^ 3) = 0)) ∧
    (∀ {K : Type} [Field K] [CharP K 2] (s b t : K),
      s ^ 2 * t ^ 2 + b * t = ((s * t) ^ 2 + s * t) + (s + b) * t) ∧
    ((∀ D : ℕ, 2 ≤ D → 2 * D + 1 < 3 * D ∧ 2 * D + 1 < 4 * D - 2) ∧
      3 * (1 : ℕ) = 2 * 1 + 1 ∧ 4 * (1 : ℕ) - 2 < 2 * 1 + 1)) := by
  classical
  refine ⟨?_,?_,?_,⟨fun D h => by omega,by decide⟩⟩
  · intro K _ _ _ h ψ
    have cube (x : K) (hx : x ≠ 0) : x^3 = 1 := by
      simpa [h] using FiniteField.pow_card_sub_one_eq_one x hx
    have root (x : K) (hx : x ≠ 0) (ne : x ≠ 1) : x + x^2 = 1 := by
      apply CharTwo.add_eq_zero.mp
      apply (mul_eq_zero.mp (show (x-1)*(x+x^2+1) = 0 by
        linear_combination cube x hx)).resolve_left (sub_ne_zero.mpr ne)
    have pair (x : K) (hx : x ≠ 0) (ne : x ≠ 1) :
        x*(x+1) = 1 ∧ x⁻¹+(x+1)⁻¹ = 1 := by
      have h₁ : x*(x+1) = 1 := by linear_combination root x hx ne
      exact ⟨h₁, by rw [inv_eq_of_mul_eq_one_right h₁, inv_eq_of_mul_eq_one_left h₁, add_right_comm,CharTwo.add_self_eq_zero,zero_add]⟩
    have dich (a : K) : a+a^2 = 0 ∨ a+a^2 = 1 := by
      by_cases az : a = 0
      · simp [az]
      by_cases ao : a = 1
      · simp [ao,CharTwo.add_self_eq_zero]
      exact .inr (root _ az ao)
    refine ⟨cube,pair,dich,?_,?_⟩
    · intro a b
      have e : a+b+(a+b)^2 = (a+a^2)+(b+b^2) := by rw [CharTwo.add_sq]; ring
      unfold ψ
      rw [e]
      rcases dich a with ha|ha <;> rcases dich b with hb|hb <;>
        simp [ha,hb,CharTwo.add_self_eq_zero]
    · let D := univ.filter (fun x : K => x ≠ 0 ∧ x ≠ 1)
      have card : D.card = 2 := by
        have d : D = (univ.erase 0).erase 1 := by ext; simp [D,and_comm]
        rw [d,card_erase_of_mem (by simp),card_erase_of_mem (mem_univ _),card_univ,h]
      have one (Y : K) : ψ (Y^3) = 1 := by
        by_cases e : Y = 0
        · simp [ψ,e]
        simp [ψ,cube Y e,CharTwo.add_self_eq_zero]
      have row (X : K) (hx : X ∈ D) :
          (∑ Y : K, ψ (Y^3*(X⁻¹+(X+1)⁻¹))) = 4 := by
        obtain ⟨_,hn,ho⟩ := mem_filter.mp hx
        simp [(pair _ hn ho).2,one,h]
      rw [sum_congr (s₂ := D) rfl row,sum_const,card]
      norm_num
  · intro K _ _ ι I c v
    have term (j : ι) : C (c j)*(X+C (v j))^3 =
        C (c j)*X^3 + C (c j*v j)*X^2 + C (c j*v j^2)*X + C (c j*v j^3) := by
      rw [pow_succ (X + C (v j)) 2,CharTwo.add_sq]
      simp only [map_mul,map_pow]
      ring
    simp only [term,sum_add_distrib,← Finset.sum_mul,← map_sum]
    constructor
    · intro e
      refine ⟨?_,?_,?_,?_⟩
      · have h := congrArg (fun p : K[X] => p.coeff 3) e
        simp only [coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C,coeff_zero] at h
        simpa using h
      · have h := congrArg (fun p : K[X] => p.coeff 2) e
        simp only [coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C,coeff_zero] at h
        simpa using h
      · have h := congrArg (fun p : K[X] => p.coeff 1) e
        simp only [coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C,coeff_zero] at h
        simpa using h
      · have h := congrArg (fun p : K[X] => p.coeff 0) e
        simp only [coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C,coeff_zero] at h
        simpa using h
    · rintro ⟨h₁,h₂,h₃,h₄⟩
      simp [h₁,h₂,h₃,h₄]
  · intro K _ _ s b t
    rw [mul_pow,add_mul]
    linear_combination -(CharTwo.add_self_eq_zero (s*t))
