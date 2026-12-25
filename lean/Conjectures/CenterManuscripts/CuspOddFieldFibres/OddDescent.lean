import Mathlib

/-! Odd degree descent: an irreducible rational polynomial of degree a power of two stays
irreducible over a field of odd degree over the rationals. -/

open Polynomial Module

namespace COF

theorem odd_descent {K : Type*} [Field K] [CharZero K] [FiniteDimensional ℚ K]
    (hK : Odd (finrank ℚ K)) (f : ℚ[X]) (hf : Irreducible f) (b : ℕ)
    (hd : f.natDegree = 2 ^ b) : Irreducible (f.map (algebraMap ℚ K)) := by
  set p := f.map (algebraMap ℚ K) with hp
  have hpdeg : p.natDegree = 2 ^ b := by rw [hp, natDegree_map]; exact hd
  have hp0 : p ≠ 0 := by
    intro h; rw [h, natDegree_zero] at hpdeg; exact absurd hpdeg.symm (by positivity)
  have hpu : ¬ IsUnit p := by
    intro h; have := natDegree_eq_zero_of_isUnit h; rw [hpdeg] at this
    exact absurd this (by positivity)
  obtain ⟨q, hq, hqp⟩ := WfDvdMonoid.exists_irreducible_factor hpu hp0
  have : Fact (Irreducible q) := ⟨hq⟩
  let L := AdjoinRoot q
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  have hq0 : q ≠ 0 := hq.ne_zero
  have : FiniteDimensional K L := (AdjoinRoot.powerBasis hq0).finite
  have : FiniteDimensional ℚ L := Module.Finite.trans K L
  have hKL : finrank K L = q.natDegree := by
    rw [(AdjoinRoot.powerBasis hq0).finrank, AdjoinRoot.powerBasis_dim]
  let α : L := AdjoinRoot.root q
  have hroot : aeval α f = 0 := by
    obtain ⟨r, hr⟩ := hqp
    have h1 : aeval α p = 0 := by
      rw [hr, map_mul, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, zero_mul]
    rw [hp, aeval_map_algebraMap] at h1
    exact h1
  have hint : IsIntegral ℚ α := Algebra.IsIntegral.isIntegral α
  have hmin := minpoly.eq_of_irreducible hf hroot
  have hmdeg : (minpoly ℚ α).natDegree = 2 ^ b := by
    have h2 := congrArg natDegree hmin
    rw [natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.mpr hf.ne_zero))] at h2
    rw [← hd, h2]
  have hdvd := minpoly.degree_dvd hint
  rw [hmdeg, ← Module.finrank_mul_finrank ℚ K L, hKL] at hdvd
  have hcop : Nat.Coprime (2 ^ b) (finrank ℚ K) :=
    Nat.Coprime.pow_left _ ((Nat.coprime_two_left).mpr hK)
  have hdq : 2 ^ b ∣ q.natDegree := hcop.dvd_of_dvd_mul_left hdvd
  have hle : q.natDegree ≤ p.natDegree := natDegree_le_of_dvd hqp hp0
  have heq : q.natDegree = p.natDegree := by
    rw [hpdeg] at hle ⊢
    have hqpos : 0 < q.natDegree := by
      rcases Nat.eq_zero_or_pos q.natDegree with h0 | h0
      · exfalso; apply hq.not_isUnit
        rw [eq_C_of_natDegree_eq_zero h0]
        exact isUnit_C.mpr (IsUnit.mk0 _ (by
          intro h; apply hq0; rw [eq_C_of_natDegree_eq_zero h0, h, C_0]))
      · exact h0
    exact le_antisymm hle (Nat.le_of_dvd hqpos hdq)
  obtain ⟨r, hr⟩ := hqp
  have hr0 : r ≠ 0 := by rintro rfl; rw [mul_zero] at hr; exact hp0 hr
  have hrdeg : r.natDegree = 0 := by
    have := congrArg natDegree hr
    rw [natDegree_mul hq0 hr0, heq] at this
    omega
  have hru : IsUnit r := by
    rw [eq_C_of_natDegree_eq_zero hrdeg]
    exact isUnit_C.mpr (IsUnit.mk0 _ (by
      intro h; apply hr0; rw [eq_C_of_natDegree_eq_zero hrdeg, h, C_0]))
  rw [hr]
  exact (irreducible_mul_isUnit hru).mpr hq

end COF
