import Mathlib

namespace PowerSumJacLiftAux
open Finset

theorem translate (R : Type) [CommRing R] (s k : ℕ) (a : R) (z z1 : Fin s → R)
    (h : ∀ j : Fin k, (∑ i : Fin s, (z i) ^ (j.val + 1)) = ∑ i : Fin s, (z1 i) ^ (j.val + 1))
    (j : Fin k) : (∑ i : Fin s, (z i - a) ^ (j.val + 1)) = ∑ i : Fin s, (z1 i - a) ^ (j.val + 1) := by
  classical
  have hp (m : ℕ) (hm : m ≤ k) : (∑ i : Fin s, z i ^ m) = ∑ i : Fin s, z1 i ^ m := by
    cases m with
    | zero => simp
    | succ m => exact h ⟨m, by omega⟩
  simp only [sub_pow]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ)]
  apply Finset.sum_congr rfl
  intro m hm
  have hmk : m ≤ k := by have := Finset.mem_range.mp hm; omega
  simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
  rw [hp m hmk]

theorem triangle (k r : ℕ) :
      (∑ j ∈ Finset.Icc 1 k, (k - j)) = k * (k - 1) / 2 ∧
      (∏ j ∈ Finset.Icc 1 k, r ^ (k - j)) = r ^ (k * (k - 1) / 2) := by
  have h : (∑ j ∈ Finset.Icc 1 k, (k - j)) = ∑ j ∈ Finset.range k, j := by
    apply Finset.sum_bij (fun j _ => k-j)
    · intro j hj
      obtain ⟨_,_⟩ := Finset.mem_Icc.mp hj
      exact Finset.mem_range.mpr (by omega)
    · intro a ha b hb he
      obtain ⟨_,_⟩ := Finset.mem_Icc.mp ha
      obtain ⟨_,_⟩ := Finset.mem_Icc.mp hb
      omega
    · intro b hb
      have hbk := Finset.mem_range.mp hb
      refine ⟨k-b, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intros; rfl
  rw [Finset.sum_range_id] at h
  exact ⟨h, by rw [Finset.prod_pow_eq_pow_sum, h]⟩

theorem vander (r k : ℕ) [Fact (Nat.Prime r)] (hk : k < r) (z : Fin k → ZMod r)
    (hz : Function.Injective z) :
      (Matrix.vandermonde z).det ≠ 0 ∧
      ((Nat.factorial k : ZMod r) *
        ∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j : Fin k => i < j), (z j - z i)) ≠ 0 := by
  classical
  have hi (i : Fin k) : Finset.Ioi i = Finset.univ.filter (fun j : Fin k => i < j) := by
    ext j
    simp
  have hp : (∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j : Fin k => i < j), (z j - z i)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    exact sub_ne_zero.mpr (fun h => (ne_of_gt (Finset.mem_filter.mp hj).2) (hz h))
  have hf : (Nat.factorial k : ZMod r) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff, (Nat.Prime.dvd_factorial (Fact.out : Nat.Prime r))]
    omega
  exact ⟨by rw [Matrix.det_vandermonde]; simpa only [hi] using hp,
    mul_ne_zero hf hp⟩

theorem holder (r s : ℕ) (f : Fin r → ℂ) (hr : 1 ≤ r) (hs : 1 ≤ s) :
    ‖∑ a : Fin r, f a‖ ^ (2 * s) ≤ (r : ℝ) ^ (2 * s - 1) * ∑ a : Fin r, ‖f a‖ ^ (2 * s) := by
  have hr' : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hw : (∑ _i : Fin r, (r:ℝ)⁻¹) = 1 := by
    simp [Finset.sum_const, nsmul_eq_mul, hr'.ne']
  have hh := (convexOn_pow (𝕜 := ℝ) (2*s)).map_sum_le
    (t := (Finset.univ : Finset (Fin r))) (w := fun _ => (r:ℝ)⁻¹) (p := fun i => ‖f i‖)
    (fun _ _ => by positivity) hw (fun _ _ => norm_nonneg _)
  have hh' : ((∑ i : Fin r, ‖f i‖)/(r:ℝ))^(2*s) ≤
      (∑ i : Fin r, ‖f i‖^(2*s))/(r:ℝ) := by
    simpa only [smul_eq_mul, mul_comm ((r:ℝ)⁻¹), ← div_eq_mul_inv, ← Finset.sum_div] using hh
  rw [div_pow] at hh'
  have ht := (div_le_div_iff₀ (pow_pos hr' _) hr').mp hh'
  have hp : (r:ℝ)^(2*s) = (r:ℝ)^(2*s-1)*(r:ℝ) := by
    rw [← pow_succ]
    congr 1
    omega
  rw [hp] at ht
  have h := (mul_le_mul_iff_left₀ hr').mp (show (∑ i : Fin r, ‖f i‖)^(2*s)*(r:ℝ) ≤
      ((r:ℝ)^(2*s-1) * ∑ i : Fin r, ‖f i‖^(2*s)) * (r:ℝ) by simpa [mul_assoc, mul_comm, mul_left_comm] using ht)
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _).trans h

end PowerSumJacLiftAux

theorem Conjectures.Goldbach.RoughEvenPredPowerSumJacobianAndLift : (by
  classical
  exact
    (∀ (R : Type) [CommRing R] (s k : ℕ) (a : R) (z z1 : Fin s → R),
      (∀ j : Fin k, (∑ i : Fin s, (z i) ^ (j.val + 1)) = ∑ i : Fin s, (z1 i) ^ (j.val + 1)) →
      ∀ j : Fin k, (∑ i : Fin s, (z i - a) ^ (j.val + 1)) = ∑ i : Fin s, (z1 i - a) ^ (j.val + 1)) ∧
    (∀ k r : ℕ,
      (∑ j ∈ Finset.Icc 1 k, (k - j)) = k * (k - 1) / 2 ∧
      (∏ j ∈ Finset.Icc 1 k, r ^ (k - j)) = r ^ (k * (k - 1) / 2)) ∧
    (∀ (r k : ℕ) [Fact (Nat.Prime r)], k < r → ∀ z : Fin k → ZMod r, Function.Injective z →
      (Matrix.vandermonde z).det ≠ 0 ∧
      ((Nat.factorial k : ZMod r) *
        ∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j : Fin k => i < j), (z j - z i)) ≠ 0) ∧
    (∀ (r s : ℕ) (f : Fin r → ℂ), 1 ≤ r → 1 ≤ s →
      ‖∑ a : Fin r, f a‖ ^ (2 * s) ≤ (r : ℝ) ^ (2 * s - 1) * ∑ a : Fin r, ‖f a‖ ^ (2 * s))) := by
  exact ⟨PowerSumJacLiftAux.translate, PowerSumJacLiftAux.triangle,
    PowerSumJacLiftAux.vander, PowerSumJacLiftAux.holder⟩

