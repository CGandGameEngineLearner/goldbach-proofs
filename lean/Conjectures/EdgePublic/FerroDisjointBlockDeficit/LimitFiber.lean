import Conjectures.EdgePublic.FerroDisjointBlockDeficit.Single

noncomputable section

namespace FTOD.EndWindow
open Finset Matrix Equiv Filter
open scoped Classical Topology

variable {l : ℕ} {β p : ℝ}

/- The Casimir trace normalization follows FTOD.pauli_casimir.
   Use the tilted coefficients directly, without an invariance condition. -/
theorem radius_pauli (B : Finset (X l)) (β a : ℝ) (k q : ℕ) :
    pauliMean B (law l β a k) q 0 = radius B β a k q := by
  rw [pauliMean, pauliSum, Nat.add_zero (2*q), Finset.sum_div, radius]
  refine sum_congr rfl fun σ _ => ?_
  rw [pauliRaw, pow_zero, one_mul, trace_mul_comm, casimir, smul_pow,
    Matrix.smul_mul, trace_smul, smul_eq_mul, inv_pow, ← pow_mul]
  ring

private theorem spin_pow_bound {x y u : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hy : 0 ≤ y) (hy' : y ≤ 1) (hu : 0 ≤ u) (he : x ≤ y + u) (d : ℕ) :
    x^d ≤ y^d + (d:ℝ)*u := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, pow_succ, Nat.cast_succ]
    calc
      _ ≤ x^d * (y+u) := mul_le_mul_of_nonneg_left he (pow_nonneg hx d)
      _ = x^d * y + x^d * u := mul_add _ _ _
      _ ≤ (y^d + (d:ℝ)*u) * y + 1*u := by
        exact add_le_add (mul_le_mul_of_nonneg_right ih hy)
          (mul_le_mul_of_nonneg_right (pow_le_one₀ hx hx') hu)
      _ ≤ _ := by
        linarith only [mul_le_mul_of_nonneg_left hy' (mul_nonneg (Nat.cast_nonneg d) hu)]

private theorem moment_point (B : Finset (X l)) (k d : ℕ) (σ : Perm (X l)) (u : X l → Bool)
    (hp : 0 ≤ p) (hp' : p ≤ 1) {η : ℝ} (hη : 0 < η) :
    meanSpin B (σ,u) ^ d ≤ (p/2)^d +
      (d:ℝ) * (|cnt B k σ / B.card - p| + η + shortSpin B k (σ,u)^2 / η) := by
  refine (le_abs_self _).trans ?_
  rw [abs_pow]
  refine spin_pow_bound (abs_nonneg _) ((meanSpin_bound _ _).trans (by norm_num))
    (by positivity) (by linarith) (by positivity) ?_ d
  have hs := spin_split B k (σ,u)
  change |meanSpin B (σ,u)| ≤ cnt B k σ / B.card / 2 + |shortSpin B k (σ,u)| at hs
  have hshort (z : ℝ) : |z| ≤ η + z^2/η := by
    rw [← sub_le_iff_le_add', le_div_iff₀ hη]
    nlinarith only [sq_abs z, sq_nonneg (|z| - η), mul_nonneg (abs_nonneg z) hη.le]
  linarith only [hs, hshort (shortSpin B k (σ,u)), le_abs_self (cnt B k σ / B.card - p),
    abs_nonneg (cnt B k σ / B.card - p)]

private theorem fiber_second (B : Finset (X l)) (hB : 0 < (B.card:ℝ))
    (k : ℕ) (σ : Perm (X l)) :
    (∑ u ∈ ShortCycle.colors σ, shortSpin B k (σ,u)^2) ≤
      weight 0 σ * ((k:ℝ) / (4*B.card)) := by
  change (∑ u ∈ ShortCycle.colors σ,
    ((∑ x ∈ B, ShortCycle.sign σ k u x) / (B.card:ℝ))^2) ≤ _
  simp only [div_pow, ← Finset.sum_div]
  refine (div_le_div_of_nonneg_right (ShortCycle.sq_sum σ k B) (sq_nonneg _)).trans_eq ?_
  field_simp

private theorem fiber_bound (B : Finset (X l)) (hB : 0 < (B.card:ℝ))
    (k d : ℕ) (σ : Perm (X l)) (hp : 0 ≤ p) (hp' : p ≤ 1) {η : ℝ} (hη : 0 < η) :
    pauliRaw B σ 0 d / (B.card:ℝ)^d ≤
      weight 0 σ * ((p/2)^d + (d:ℝ) * (η + ((k:ℝ) / (4*B.card))/η)) +
      (d:ℝ) * (weight 0 σ * |cnt B k σ / B.card - p|) := by
  rw [pauli_zero, ← sum_filter, Finset.sum_div]
  simp only [← div_pow]
  refine (sum_le_sum (s:=ShortCycle.colors σ) fun u _ =>
    moment_point B k d σ u hp hp' hη).trans ?_
  rw [sum_add_distrib, ← Finset.mul_sum, sum_add_distrib, ← Finset.sum_div,
    sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, ShortCycle.colors_card]
  have ht := div_le_div_of_nonneg_right (fiber_second B hB k σ) hη.le
  rw [mul_div_assoc] at ht
  linarith only [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg d : (0:ℝ) ≤ d)]

theorem spin_coordinate_bound (B : Finset (X l)) (hB : 0 < (B.card:ℝ))
    (hb : 0 < β) (a : ℝ) (k d : ℕ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    {η : ℝ} (hη : 0 < η) {b : ℝ}
    (hbnd : (∑ σ, law l β a k σ * (weight 0 σ * |cnt B k σ / B.card - p|)) ≤ b) :
    pauliMean B (law l β a k) 0 d ≤
      (p/2)^d + (d:ℝ) * (η + ((k:ℝ) / (4*B.card))/η) + (d:ℝ)*b := by
  rw [pauliMean, pauliSum, Nat.mul_zero, Nat.zero_add, Finset.sum_div]
  simp only [mul_div_assoc]
  refine (sum_le_sum (s:=univ) fun σ _ =>
    mul_le_mul_of_nonneg_left (fiber_bound B hB k d σ hp hp' hη)
      (law_nonneg l hb a k σ)).trans ?_
  simp only [mul_add (law l β a k _), ← mul_assoc (law l β a k _) (weight 0 _),
    mul_left_comm (law l β a k _) (d:ℝ), sum_add_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, law_sum l hb, one_mul]
  simp only [← mul_assoc] at hbnd
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hbnd (Nat.cast_nonneg _))

end FTOD.EndWindow
