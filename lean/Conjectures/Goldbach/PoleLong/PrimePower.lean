import Conjectures.Goldbach.PoleLong.HeckeShadowBase
import Conjectures.Goldbach.Anon06Mobius.Transfer
import Conjectures.Goldbach.Deligne1974RamanujanPeterssonTauBound

/-! An arithmetic formulation of the remaining signed trace estimate. -/
noncomputable section
namespace HeckeShadow
open Finset Filter

theorem coeffTau_eq {n : ℕ} (hn : 0 < n) : coeffTau n = DeltaMean.tau n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact Polynomial.coeff_X_mul _ k

theorem prime_value_bound {p : ℕ} (hp : p.Prime) : |value p| ≤ 1 := by
  apply HeckeNormalization.normalized_abs_le_one p hp
  change coeffTau p ^ 2 ≤ _
  rw [coeffTau_eq hp.pos]
  exact Conjectures.Goldbach.Deligne1974RamanujanPeterssonTauBound p hp

theorem twice_cos_angle {p : ℕ} (hp : p.Prime) :
    2 * Real.cos (angle p) = DeltaMean.a p := by
  obtain ⟨hl, hr⟩ := abs_le.mp (prime_value_bound hp)
  rw [angle, Real.cos_arccos hl hr, value, coeffTau_eq hp.pos, DeltaMean.a]
  ring

-- The corresponding cosine expansion in the Vaaler file is private.
theorem trace_expansion (m : ℕ) (t : ℝ) :
    Vaaler.U m t = ∑ j ∈ range (m+1), Real.cos ((2*(j:ℝ)-m)*t) := by
  have h : Icc 0 m = range (m+1) := by ext; simp
  simp only [Vaaler.U, h, Complex.re_sum, Complex.exp_ofReal_mul_I_re]
  push_cast
  rfl

-- Pair adjacent frequencies, including when sin t vanishes.
theorem trace_rec (m : ℕ) (t : ℝ) :
    Vaaler.U (m+2) t = 2 * Real.cos t * Vaaler.U (m+1) t - Vaaler.U m t := by
  let f (j : ℕ) := Real.cos ((2*(j:ℝ)-((m+2:ℕ):ℝ))*t)
  have hs (j : ℕ) : 2 * Real.cos t * Real.cos ((2*(j:ℝ)-((m+1:ℕ):ℝ))*t) =
      f j + f (j+1) := by
    unfold f
    rw [show (2*(j:ℝ)-((m+2:ℕ):ℝ))*t = (2*(j:ℝ)-((m+1:ℕ):ℝ))*t - t by push_cast; ring,
        show (2*((j+1:ℕ):ℝ)-((m+2:ℕ):ℝ))*t = (2*(j:ℝ)-((m+1:ℕ):ℝ))*t + t by push_cast; ring,
        Real.cos_sub, Real.cos_add]
    ring
  have hm : Vaaler.U m t = ∑ j ∈ range (m+1), f (j+1) := by
    rw [trace_expansion]
    refine sum_congr rfl fun j _ => ?_
    unfold f
    push_cast
    ring_nf
  rw [hm, trace_expansion, trace_expansion, mul_sum]
  simp_rw [hs, sum_add_distrib]
  change ∑ j ∈ range (m+2+1), f j = (∑ j ∈ range (m+2), f j) +
    (∑ j ∈ range (m+2), f (j+1)) - _
  rw [sum_range_succ' f (m+2), sum_range_succ' f (m+1)]
  ring

theorem trace_prime_power {p : ℕ} (hp : p.Prime) (m : ℕ) :
    Vaaler.U m (angle p) = DeltaMean.a (p^m) := by
  induction m using Nat.twoStepInduction with
  | zero => simp [trace_expansion, DeltaMean.a, DeltaMean.tau_one]
  | one =>
    rw [pow_one, ← twice_cos_angle hp, trace_expansion]
    norm_num [sum_range_succ]
    ring
  | more k ih ih' =>
    rw [trace_rec, twice_cos_angle hp, ih', ih, DeltaMean.normalized_rec hp]

theorem theta_prime_power (n m : ℕ) :
    thetaTrace n m = ∑ p ∈ n.primesLE, DeltaMean.a (p^m) * Real.log p := by
  refine sum_congr rfl fun p hp => ?_
  rw [trace_prime_power (Nat.mem_primesLE.mp hp).2]

theorem thetaSaving_iff_primePower : ThetaSaving ↔
    ∀ A : ℕ, 2 ≤ A → ∀ᶠ n : ℕ in atTop, ∀ m ∈ Icc 1 (orderCap A n),
      |∑ p ∈ n.primesLE, DeltaMean.a (p^m) * Real.log p| * Real.sqrt (Real.log n) ≤ n := by
  simp only [ThetaSaving, theta_prime_power]

end HeckeShadow
