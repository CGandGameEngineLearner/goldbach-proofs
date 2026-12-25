import Mathlib

open Polynomial

private theorem nonzeroDerivSmall (k : Type) [Field k] (p : ℕ)
    [Fact (Nat.Prime p)] [CharP k p] (F : Polynomial k)
    (h : 1 ≤ F.natDegree) (hp : F.natDegree < p) : derivative F ≠ 0 := by
  have hF : F ≠ 0 := by rintro rfl; simp at h
  have hn : (F.natDegree : k) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff k p]
    exact Nat.not_dvd_of_pos_of_lt h hp
  intro hd
  have e := coeff_derivative F (F.natDegree - 1)
  rw [hd, coeff_zero, ← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel h, coeff_natDegree] at e
  exact (mul_ne_zero (leadingCoeff_ne_zero.mpr hF) hn) e.symm

theorem Conjectures.Goldbach.RoughEigenspaceProjectionAndSquarefreeSplit : (by
  classical
  exact
    (∀ (k V : Type) [Field k] [AddCommGroup V] [Module k V] (T : Module.End k V) (q : ℕ),
      1 ≤ q → (q : k) ≠ 0 → T ^ q = 1 →
      let P : Module.End k V := (1 / (q : k)) • (∑ j ∈ Finset.range q, T ^ j);
      T * P = P ∧ P * P = P ∧ ∀ v : V, T v = v → P v = v) ∧
    (∀ (R : Type) [CommRing R] (p m : ℕ) [Fact (Nat.Prime p)] [CharP R p]
      (a b : Polynomial R),
      (a + b) ^ (p ^ m) = a ^ (p ^ m) + b ^ (p ^ m) ∧
      Polynomial.derivative (a ^ p) = 0) ∧
    (∀ (k : Type) [Field k] (p : ℕ) [Fact (Nat.Prime p)] [CharP k p] (F : Polynomial k),
      1 ≤ F.natDegree → F.natDegree < p → Polynomial.derivative F ≠ 0) ∧
    (∀ (k : Type) [Field k] (p : ℕ) [Fact (Nat.Prime p)] [CharP k p] (g : Polynomial k),
      Irreducible g → g.natDegree < p → IsCoprime g (Polynomial.derivative g))) := by
  refine ⟨?_, ?_, nonzeroDerivSmall, ?_⟩
  · intro k V _ _ _ T q _ hq ht P
    have hT : T * P = P := by
      have e := mul_geom_sum T q
      rw [ht, sub_self, sub_mul, one_mul, sub_eq_zero] at e
      dsimp only [P]
      rw [mul_smul_comm, e]
    have hP (v : V) (hv : T v = v) : P v = v := by
      have h (i : ℕ) : (T ^ i) v = v := by
        rw [pow_apply_eq_iterate, Function.iterate_fixed hv]
      dsimp only [P]
      rw [LinearMap.smul_apply, LinearMap.sum_apply]
      simp only [h, Finset.sum_const, Finset.card_range]
      rw [← Nat.cast_smul_eq_nsmul k, smul_smul, one_div, inv_mul_cancel₀ hq, one_smul]
    refine ⟨hT, ?_, hP⟩
    apply LinearMap.ext
    intro v
    apply hP
    exact DFunLike.congr_fun hT v
  · intro R _ p m _ _ a b
    refine ⟨add_pow_expChar_pow a b p m, ?_⟩
    rw [derivative_pow, CharP.cast_eq_zero R p, map_zero, zero_mul, zero_mul]
  · intro k _ p _ _ g hg hp
    rw [hg.coprime_iff_not_dvd]
    intro h
    exact (natDegree_derivative_lt hg.natDegree_pos.ne').not_ge
      (natDegree_le_of_dvd h (nonzeroDerivSmall k p g hg.natDegree_pos hp))
