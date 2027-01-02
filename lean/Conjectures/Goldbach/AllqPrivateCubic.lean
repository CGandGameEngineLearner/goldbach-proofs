import Mathlib

private theorem shifts {K : Type} [Field K] [Fintype K] [CharP K 2]
    (ψ : K → ℝ) (hψ : ∀ x y, ψ (x+y) = ψ x * ψ y) (hz : ∃ z, ψ z ≠ 1)
    (A : K) (ha : A ≠ 0) (Q : K → K → K)
    (hq : ∀ t x, Q t x = A*t*x^2+A*t^2*x) :
    ∃ S : Finset K, S.card ≤ 4 ∧ ∀ t, (∀ x, ψ (Q t x) = 1) → t ∈ S := by
  classical
  have two : (2 : K) = 0 := by simpa using CharP.cast_eq_zero K 2
  by_cases he : ∃ s, s ≠ 0 ∧ ∀ x, ψ (Q s x) = 1
  · obtain ⟨s, hs, h⟩ := he
    let p : Polynomial K := Polynomial.X ^ 3 - Polynomial.C (s^3)
    have hp : p ≠ 0 := Polynomial.X_pow_sub_C_ne_zero (by decide) _
    refine ⟨insert 0 p.roots.toFinset, ?_, ?_⟩
    · have hd : p.natDegree = 3 := Polynomial.natDegree_X_pow_sub_C _
      have hn := p.card_roots'
      have hu := p.roots.toFinset_card_le
      have hv := Finset.card_insert_le (0 : K) p.roots.toFinset
      omega
    intro t ht
    by_cases h0 : t = 0
    · simp [h0]
    apply Finset.mem_insert_of_mem
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp]
    suffices e : t^3 = s^3 by simp [Polynomial.IsRoot, p, e]
    by_contra ne
    let a := A * t * s * (s^3 - t^3)
    have na : a ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero ha h0) hs) (sub_ne_zero.mpr (Ne.symm ne))
    have inj : Function.Injective (fun x : K => x^2) := by
      intro x y eq
      have hzero : (x-y)^2 = 0 := by
        change x^2 = y^2 at eq
        linear_combination eq + (y^2-x*y)*two
      exact sub_eq_zero.mp (by_contra fun hn => pow_ne_zero 2 hn hzero)
    obtain ⟨z, hz'⟩ := hz
    obtain ⟨u, hu⟩ := (Finite.injective_iff_surjective.mp inj) (z/a)
    change u^2 = z/a at hu
    apply hz'
    have eu : z = Q t (s^2*u) + Q s (t^2*u) := by
      rw [hq, hq, ← mul_div_cancel₀ z na, ← hu]
      dsimp [a]
      linear_combination -(A*s*t^4*u^2 + A*t^2*s^2*u)*two
    rw [eu, hψ, ht, h, one_mul]
  · refine ⟨{0}, by simp, fun t ht => Finset.mem_singleton.mpr ?_⟩
    exact by_contra fun nt => he ⟨t, nt, ht⟩


theorem Conjectures.Goldbach.AllqPrivateCubic : (∀ (K : Type) [Field K] [Fintype K] [CharP K 2], ∀ (ψ : K → ℝ), ψ 0 = 1 → (∀ x y, ψ (x+y) = ψ x * ψ y) → (∃ z, ψ z ≠ 1) → ∀ A B C D : K, A ≠ 0 → (∑ w : K, ψ (A*w^3+B*w^2+C*w+D))^2 ≤ 4 * (Fintype.card K : ℝ)) := by
  classical
  intro K _ _ _ ψ ho hψ hz A B C D ha
  let f (x : K) := A*x^3+B*x^2+C*x+D
  let Q (t x : K) := A*t*x^2+A*t^2*x
  let g (t x : K) := ψ (f x + f (x+t))
  have two : (2 : K) = 0 := by simpa using CharP.cast_eq_zero K 2
  obtain ⟨S, hS, hmem⟩ := shifts ψ hψ hz A ha Q (by intros; rfl)
  have hv (t : K) (ht : t ∉ S) : ∑ x, g t x = 0 := by
    have hn := mt (hmem t) ht
    push Not at hn
    obtain ⟨y, hy⟩ := hn
    have he : (∑ x, g t x) * ψ (Q t y) = ∑ x, g t x := by
      rw [Finset.sum_mul, ← Equiv.sum_comp (Equiv.addRight y) (g t)]
      apply Finset.sum_congr rfl
      intro x _
      change ψ (f x + f (x+t)) * ψ (Q t y) = ψ (f (x+y) + f (x+y+t))
      rw [← hψ]
      congr 1
      dsimp [f,Q]
      linear_combination -(A*(3*x^2*y+3*x*y^2+y^3+3*x*t*y+t*y^2+t^2*y)+B*(2*x*y+y^2+t*y)+C*y)*two
    exact (mul_eq_zero.mp (show (∑ x, g t x) * (ψ (Q t y)-1) = 0 by rw [mul_sub, he, mul_one, sub_self])).resolve_right (sub_ne_zero.mpr hy)
  change (∑ x, ψ (f x))^2 ≤ _
  calc
    _ = ∑ t, ∑ x, g t x := by
      rw [sq, Finset.sum_mul, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
      apply Finset.sum_congr rfl
      intro x _
      rw [← Equiv.sum_comp (Equiv.addLeft x) (fun w => ψ (f w)), Finset.mul_sum]
      simp [g, hψ]
    _ = ∑ t ∈ S, ∑ x, g t x := (Finset.sum_subset (Finset.subset_univ S) (fun t _ ht => hv t ht)).symm
    _ ≤ ∑ _t ∈ S, ∑ _x : K, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro t _
      apply Finset.sum_le_sum
      intro x _
      have h (z : K) : ψ z ≤ 1 := by
        have e : z + z = 0 := by rw [← two_mul, two, zero_mul]
        have hh := hψ z z
        rw [e, ho] at hh
        nlinarith
      exact h _
    _ ≤ _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hS) (by positivity)
