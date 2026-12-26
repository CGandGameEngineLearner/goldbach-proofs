import Mathlib

theorem Conjectures.GeneralizedRamanujan.MonomialShift : (by
  classical
  exact ∀ (T : Module.End ℂ (ℕ → ℂ)), (∀ f n, T f n=f (n+1)) → ∀ (z : ℂ) (k : ℕ), ((T-z • 1)^(k+1)) (fun n : ℕ => (n:ℂ)^k*z^n)=0) := by
  intro T hT z k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero =>
      ext n
      simp [Module.End.mul_apply, hT, pow_succ]
      ring
    | succ k =>
      have hstep : (T - z • 1) (fun n : ℕ => (n : ℂ) ^ (k + 1) * z ^ n) =
          ∑ j ∈ Finset.range (k + 1),
            (z * ((k + 1).choose j : ℂ)) • (fun n : ℕ => (n : ℂ) ^ j * z ^ n) := by
        ext n
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
          Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hT, Finset.sum_apply, Nat.cast_add,
          Nat.cast_one]
        have hbin : ((n : ℂ) + 1) ^ (k + 1) =
            (∑ j ∈ Finset.range (k + 1), (n : ℂ) ^ j * ((k + 1).choose j : ℂ)) +
              (n : ℂ) ^ (k + 1) := by
          rw [add_pow, Finset.sum_range_succ]
          simp
        rw [hbin]
        have hz : z ^ (n + 1) = z * z ^ n := by rw [pow_succ, mul_comm]
        rw [hz, add_mul, mul_comm _ (z * z ^ n), Finset.mul_sum]
        rw [show (∑ i ∈ Finset.range (k + 1), z * z ^ n * ((n : ℂ) ^ i * ((k + 1).choose i : ℂ))) +
            (n : ℂ) ^ (k + 1) * (z * z ^ n) - z * ((n : ℂ) ^ (k + 1) * z ^ n) =
            ∑ i ∈ Finset.range (k + 1), z * z ^ n * ((n : ℂ) ^ i * ((k + 1).choose i : ℂ)) by
          ring]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      change ((T - z • 1) ^ ((k + 1) + 1)) (fun n : ℕ => (n : ℂ) ^ (k + 1) * z ^ n) = 0
      rw [pow_succ, Module.End.mul_apply, hstep, map_sum]
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [Finset.mem_range] at hj
      rw [map_smul]
      have hpow : (T - z • 1) ^ (k + 1) =
          (T - z • 1) ^ (k - j) * (T - z • 1) ^ (j + 1) := by
        rw [← pow_add]
        congr 1
        omega
      rw [hpow, Module.End.mul_apply, ih j hj, map_zero, smul_zero]
