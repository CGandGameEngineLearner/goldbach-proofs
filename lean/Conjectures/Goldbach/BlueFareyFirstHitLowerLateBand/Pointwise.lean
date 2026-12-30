import Mathlib

namespace Conjectures.Goldbach.BlueFareyPointwise

theorem max_zero_add_le (x y : ℝ) :
    max 0 (x + y) ≤ max 0 x + max 0 y := by
  refine max_le ?_ ?_
  · positivity
  · exact add_le_add (le_max_right 0 x) (le_max_right 0 y)

theorem max_zero_sub_le_of_le_add {x y e : ℝ}
    (he : 0 ≤ e) (h : x ≤ y + e) :
    max 0 (x - y) ≤ e := by
  refine max_le he ?_
  linarith

theorem sum_max_zero_sub_le_of_le_add {ι : Type*} (s : Finset ι)
    (x y e : ι → ℝ)
    (he : ∀ i ∈ s, 0 ≤ e i)
    (h : ∀ i ∈ s, x i ≤ y i + e i) :
    ∑ i ∈ s, max 0 (x i - y i) ≤ ∑ i ∈ s, e i := by
  apply Finset.sum_le_sum
  intro i hi
  exact max_zero_sub_le_of_le_add (he i hi) (h i hi)

theorem max_zero_two_mul_le_of_le_add {R B e d : ℝ}
    (he : 0 ≤ e) (h : R ≤ B + e) :
    max 0 (2 * R - d) ≤ max 0 (2 * B - d) + 2 * e := by
  have hxy : 2 * R - d ≤ (2 * B - d) + 2 * e := by linarith
  calc
    max 0 (2 * R - d)
        ≤ max 0 ((2 * B - d) + 2 * e) := max_le_max le_rfl hxy
    _ ≤ max 0 (2 * B - d) + max 0 (2 * e) :=
          max_zero_add_le (2 * B - d) (2 * e)
    _ = max 0 (2 * B - d) + 2 * e := by
          have h2e : max 0 (2 * e) = 2 * e := max_eq_right (by linarith)
          rw [h2e]

theorem sum_max_zero_two_mul_le_of_le_add (s : Finset ℕ)
    (R B e d : ℕ → ℝ)
    (he : ∀ p ∈ s, 0 ≤ e p) (h : ∀ p ∈ s, R p ≤ B p + e p) :
    ∑ p ∈ s, max 0 (2 * R p - d p) ≤
      ∑ p ∈ s, max 0 (2 * B p - d p) + 2 * ∑ p ∈ s, e p := by
  calc
    ∑ p ∈ s, max 0 (2 * R p - d p)
        ≤ ∑ p ∈ s, (max 0 (2 * B p - d p) + 2 * e p) := by
          apply Finset.sum_le_sum
          intro p hp
          exact max_zero_two_mul_le_of_le_add (he p hp) (h p hp)
    _ = ∑ p ∈ s, max 0 (2 * B p - d p) + 2 * ∑ p ∈ s, e p := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]

theorem max_zero_mul_le_of_le_add {c R B e d : ℝ}
    (hc : 0 ≤ c) (he : 0 ≤ e) (h : R ≤ B + e) :
    max 0 (c * R - d) ≤ max 0 (c * B - d) + c * e := by
  have hmul : c * R ≤ c * (B + e) :=
    mul_le_mul_of_nonneg_left h hc
  rw [mul_add] at hmul
  have hxy : c * R - d ≤ (c * B - d) + c * e := by
    linarith
  have hce : max 0 (c * e) = c * e :=
    max_eq_right (mul_nonneg hc he)
  calc
    max 0 (c * R - d)
        ≤ max 0 ((c * B - d) + c * e) := max_le_max le_rfl hxy
    _ ≤ max 0 (c * B - d) + max 0 (c * e) :=
          max_zero_add_le (c * B - d) (c * e)
    _ = max 0 (c * B - d) + c * e := by rw [hce]

theorem max_zero_mul_le_of_abs_le {c R B e d : ℝ}
    (hc : 0 ≤ c) (he : 0 ≤ e) (h : |R - B| ≤ e) :
    max 0 (c * R - d) ≤ max 0 (c * B - d) + c * e :=
  max_zero_mul_le_of_le_add hc he (by
    have hR : R - B ≤ e := (abs_le.mp h).2
    linarith)

theorem sum_max_zero_mul_le_of_le_add {ι : Type*} (s : Finset ι)
    (c R B e d : ι → ℝ)
    (hc : ∀ i ∈ s, 0 ≤ c i) (he : ∀ i ∈ s, 0 ≤ e i)
    (h : ∀ i ∈ s, R i ≤ B i + e i) :
    ∑ i ∈ s, max 0 (c i * R i - d i) ≤
      ∑ i ∈ s, max 0 (c i * B i - d i) + ∑ i ∈ s, c i * e i := by
  calc
    ∑ i ∈ s, max 0 (c i * R i - d i)
        ≤ ∑ i ∈ s, (max 0 (c i * B i - d i) + c i * e i) := by
          apply Finset.sum_le_sum
          intro i hi
          exact max_zero_mul_le_of_le_add (hc i hi) (he i hi) (h i hi)
    _ = ∑ i ∈ s, max 0 (c i * B i - d i) + ∑ i ∈ s, c i * e i := by
          rw [Finset.sum_add_distrib]

theorem calc_upper {L x s c K ε δ y b w t : ℝ} (hL : 0 < L)
    (hx : 0 < x) (hc : 0 < c) (hs : c ≤ s) (hd : 0 < δ)
    (hk : 2 * δ * (K + 1) = ε) (hb : L * b / x ≤ K)
    (hy : y ≤ w + t) (ht : L * t ≤ c * (δ * x / L))
    (hw : L / s * w ≤ (4 + δ + δ) * b + δ * x / L) :
    y - 4 * s * b / L ≤ ε * (s * x / L ^ 2) := by
  have hs' : 0 < s := lt_of_lt_of_le hc hs
  have hb' : b ≤ K * x / L := by
    apply (le_div_iff₀ hL).2
    rw [mul_comm b]
    exact (div_le_iff₀ hx).mp hb
  have ht' : L / s * t ≤ δ * x / L := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hs', mul_comm (δ * x / L)]
    exact ht.trans (mul_le_mul_of_nonneg_right hs (by positivity))
  have hmain : L / s * y ≤ 4 * b + ε * x / L := by
    calc
      L / s * y ≤ L / s * (w + t) :=
        mul_le_mul_of_nonneg_left hy (by positivity)
      _ ≤ (4 + δ + δ) * b + δ * x / L + δ * x / L := by
        rw [mul_add]
        exact add_le_add hw ht'
      _ = 4 * b + 2 * δ * b + 2 * δ * x / L := by ring
      _ ≤ 4 * b + 2 * δ * (K * x / L) + 2 * δ * x / L := by
        exact add_le_add_left
          (add_le_add_right
            (mul_le_mul_of_nonneg_left hb' (by positivity)) _) _
      _ = 4 * b + ε * x / L := by
        rw [← hk]
        field_simp
        ring
  rw [sub_le_iff_le_add]
  apply le_of_mul_le_mul_left _ (show 0 < L / s by positivity)
  exact hmain.trans_eq (by field_simp; ring)

theorem prime_product_unique_of_lt
    {p q p' q' : ℕ} (hp : p.Prime) (_hq : q.Prime)
    (hp' : p'.Prime) (hq' : q'.Prime)
    (hpq : p < q) (hp'q' : p' < q') (hmul : p * q = p' * q') :
    p = p' ∧ q = q' := by
  have hpdiv : p ∣ p' * q' := by
    rw [← hmul]
    exact dvd_mul_right p q
  rcases hp.dvd_or_dvd hpdiv with hpp | hpq
  · have hpeq : p = p' := (Nat.prime_dvd_prime_iff_eq hp hp').mp hpp
    subst p'
    exact ⟨rfl, Nat.eq_of_mul_eq_mul_left hp.pos hmul⟩
  · have hpeq : p = q' := (Nat.prime_dvd_prime_iff_eq hp hq').mp hpq
    subst q'
    have hmul' : p * q = p * p' := by
      rw [hmul, mul_comm p' p]
    have hqp : q = p' := Nat.eq_of_mul_eq_mul_left hp.pos hmul'
    omega

end Conjectures.Goldbach.BlueFareyPointwise
