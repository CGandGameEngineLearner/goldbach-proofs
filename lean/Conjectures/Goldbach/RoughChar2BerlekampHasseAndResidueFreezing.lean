import Mathlib

open Polynomial Finset

private lemma hasse_square (p : (ZMod 2)[X]) :
    hasseDeriv 1 (p^2) = 0 ∧ hasseDeriv 2 (p^2) = (hasseDeriv 1 p)^2 ∧
      hasseDeriv 3 (p^2) = 0 := by
  rw [sq p]
  simp only [hasseDeriv_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    sum_range_succ, sum_range_zero, hasseDeriv_zero']
  norm_num [-hasseDeriv_one, -hasseDeriv_one']
  refine ⟨?_,?_,?_⟩
  · linear_combination CharTwo.add_self_eq_zero (p * hasseDeriv 1 p)
  · linear_combination CharTwo.add_self_eq_zero (p * hasseDeriv 2 p)
  · linear_combination CharTwo.add_self_eq_zero (p * hasseDeriv 3 p) +
      CharTwo.add_self_eq_zero (hasseDeriv 1 p * hasseDeriv 2 p)

theorem Conjectures.Goldbach.RoughChar2BerlekampHasseAndResidueFreezing : (by
  classical
  let hasse (n : ℕ) (p : Polynomial (ZMod 2)) : Polynomial (ZMod 2) :=
    ∑ k ∈ Finset.Icc n p.natDegree,
      Polynomial.C ((Nat.choose k n : ZMod 2) * p.coeff k) * Polynomial.X ^ (k - n)
  exact
    (∀ {K : Type} [Field K] [CharP K 2] (x y : K), x ≠ y →
      let wp : K → K := fun z => z ^ 2 + z
      x + y ≠ 0 ∧
      (x ^ 3 + y ^ 3) / (x + y) ^ 3 = 1 + x * y / (x + y) ^ 2 ∧
      wp (x / (x + y)) = x * y / (x + y) ^ 2 ∧
      x / (x + y) + y / (y + x) = 1) ∧
    (∀ f0 M s : Polynomial (ZMod 2),
      let P0 : Polynomial (ZMod 2) := f0 * M ^ 3
      let P : Polynomial (ZMod 2) := (f0 + M * s ^ 2) * M ^ 3
      P = P0 + M ^ 4 * s ^ 2 ∧
      hasse 1 P = hasse 1 P0 ∧
      hasse 2 P = hasse 2 P0 + M ^ 4 * (hasse 1 s) ^ 2 ∧
      hasse 3 P = hasse 3 P0) ∧
    (∀ e l vP vP1 vK vDK vDP4 vDinvP : ℤ,
      (e = 0 ∨ 2 ≤ e) → 1 ≤ l →
      let b : ℤ := 2 * l
      vP = 3 * e → vP1 = 2 * e + b → 6 * e ≤ vK → 8 * e + 2 * b ≤ vDK →
      4 * e + 2 * b - 4 ≤ vDP4 → 2 * b - 2 * e ≤ vDinvP →
      e ≤ vDK - (vP + 2 * vP1) ∧ 0 ≤ e ∧
      0 ≤ vK + vDinvP - 2 * vP1 ∧
      e + 2 * b - 4 ≤ vDP4 - vP ∧ 0 ≤ e + 2 * b - 4 ∧
      e + 2 * b - 4 ≤ (3 * e - 4) + vDinvP) ∧
    ((∀ {K : Type} [Field K] [CharP K 2] (b h j tau : K), b ≠ 0 → j ≠ 0 →
      h ^ 3 / (j ^ 2 * b) + ((tau * h ^ 2 / (j * b)) ^ 2 + tau * h ^ 2 / (j * b)) =
        (h ^ 3 * b + tau ^ 2 * h ^ 4 + tau * h ^ 2 * j * b) / (j ^ 2 * b ^ 2)) ∧
      (∀ {K : Type} [Field K] [CharP K 2] (M A B u v tau P3 : K),
        M ≠ 0 → A + tau * B + u ≠ 0 → P3 ≠ 0 →
        let b : K := M ^ 4 * (A + tau * B + u) ^ 2
        let h : K := M ^ 4 * (B + v) ^ 2
        h ^ 3 / (P3 ^ 2 * b) = (M ^ 4 / P3 * (B + v) ^ 3 / (A + tau * B + u)) ^ 2))) := by
  classical
  intro H
  have eq (n : ℕ) (p : (ZMod 2)[X]) : H n p = hasseDeriv n p := by
    ext m
    unfold H
    rw [finsetSum_coeff, hasseDeriv_coeff,sum_eq_single (m+n)]
    · rw [coeff_C_mul_X_pow, Nat.add_sub_cancel, if_pos rfl]
    · intro k hk ne
      rw [coeff_C_mul_X_pow]
      have := (mem_Icc.mp hk).1
      split <;> first | rfl | omega
    · intro hn
      have hi : p.natDegree < m+n := by simp at hn; omega
      rw [coeff_eq_zero_of_natDegree_lt hi,mul_zero,map_zero,zero_mul,coeff_zero]
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro K _ _ x y ne wp
    have nz : x+y ≠ 0 := fun e => ne (CharTwo.add_eq_zero.mp e)
    refine ⟨nz,?_,?_,?_⟩
    · field_simp
      linear_combination -(CharTwo.add_self_eq_zero (x*y*(x+y))) * 2
    · unfold wp
      field_simp
      linear_combination CharTwo.add_self_eq_zero (x^2)
    · rw [add_comm y,← add_div,div_self nz]
  · intro f M s P Q
    have e : Q = P + M^4*s^2 := by unfold Q P; ring
    have x := hasse_square (M^2*s)
    have t : M^4*s^2 = (M^2*s)^2 := by ring
    have a : hasseDeriv 1 (M^2*s) = M^2*hasseDeriv 1 s := by
      rw [hasseDeriv_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp [sum_range_succ,hasseDeriv_zero',(hasse_square M).1,-hasseDeriv_one,-hasseDeriv_one']
    rw [e,t]
    simp only [eq,map_add,x.1,x.2.1,x.2.2,add_zero,a]
    ring_nf
    simp
  · intro e l vp vp1 vk dk dp di he hl b h1 h2 h3 h4 h5 h6
    omega
  · intro K _ _ b h j τ hb hj
    field_simp
    ring
  · intro K _ _ M A B u v τ p hM hA hp b h
    unfold h b
    field_simp
    <;> ring
