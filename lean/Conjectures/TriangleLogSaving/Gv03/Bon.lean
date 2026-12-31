import Conjectures.TriangleLogSaving.Gv03.BonAlt

open Finset Filter
open scoped BigOperators Topology
noncomputable section
namespace CellP

private theorem point (c j K : ℕ) :
    |(∑ r ∈ range K, (-1:ℝ)^r * ((j+r).choose j * (c.choose (j+r) : ℝ))) -
      (if c=j then 1 else 0)| ≤ (j+K).choose j * (c.choose (j+K) : ℝ) := by
  have hh (r : ℕ) : ((j+r).choose j : ℝ) * c.choose (j+r) =
      (c.choose j : ℝ) * (c-j).choose r := by
    rw [mul_comm]
    exact_mod_cast (show c.choose (j+r) * (j+r).choose j = c.choose j * (c-j).choose r by
      rw [Nat.choose_mul (Nat.le_add_right j r), Nat.add_sub_cancel_left])
  have ht : (if c=j then (1:ℝ) else 0) =
      (c.choose j : ℝ) * (if c-j=0 then 1 else 0) := by
    rcases lt_trichotomy c j with h|h|h
    · simp [Nat.choose_eq_zero_of_lt h, h.ne]
    · simp [h]
    · simp [h.ne', show c-j ≠ 0 by omega]
  simp_rw [hh, mul_left_comm ((-1:ℝ)^_) (c.choose j : ℝ)]
  rw [ht, ← mul_sum, ← mul_sub, abs_mul, Nat.abs_cast]
  exact mul_le_mul_of_nonneg_left (altErr _ _) (by positivity)

private theorem exprod (u : ℝ) (j r : ℕ) :
    ((j+r).choose j : ℝ) * expo u (j+r) = expo u j * expo u r := by
  have h : ((j+r).choose j : ℝ) * r.factorial * j.factorial = ((j+r).factorial : ℝ) := by
    exact_mod_cast (show (j+r).choose j * r.factorial * j.factorial = (j+r).factorial by
      rw [add_comm j r, Nat.add_choose_mul_factorial_mul_factorial])
  unfold expo
  rw [pow_add]
  have hj : (0:ℝ) < j.factorial := by positivity
  have hr : (0:ℝ) < r.factorial := by positivity
  have hjr : (0:ℝ) < (j+r).factorial := by positivity
  field_simp
  rw [← h]
  ring

private theorem expTail (K : ℕ) (hk : 48 ≤ K) (u : ℝ) (hu : 0 ≤ u) (hv : u ≤ 24) :
    |(∑ r ∈ range K, (-1:ℝ)^r * expo u r) - Real.exp (-u)| ≤ expo u K * 2 := by
  have hx : ‖(((-u) : ℝ) : ℂ)‖ / K.succ ≤ 1 / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg hu,
      div_le_iff₀ (by positivity)]
    have : (48:ℝ) ≤ K := by exact_mod_cast hk
    push_cast
    linarith
  have h := Complex.exp_bound' hx
  rw [← Complex.ofReal_exp] at h
  have eq : (∑ r ∈ range K, (((-u) : ℝ) : ℂ)^r / r.factorial) =
      ((∑ r ∈ range K, (-1:ℝ)^r * expo u r : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← Complex.ofReal_pow, ← Complex.ofReal_natCast, ← Complex.ofReal_div]
    congr 1
    rw [neg_pow, expo, mul_div_assoc]
  rw [eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm,
    Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg hu] at h
  exact h

private theorem empirical (B : Finset ℕ) (c : ℕ → ℕ) (w : ℕ → ℝ)
    (hw : ∀ x ∈ B, 0 ≤ w x) (j K : ℕ) :
    let A := fun r : ℕ => ((j+r).choose j : ℝ) * ∑ x ∈ B, w x * (c x).choose (j+r)
    |(∑ r ∈ range K, (-1:ℝ)^r * A r) - ∑ x ∈ B.filter (fun x => c x = j), w x| ≤ A K := by
  dsimp only
  simp_rw [mul_sum]
  rw [sum_comm, sum_filter, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x hx => ?_)
  have h := mul_le_mul_of_nonneg_left (point (c x) j K) (hw x hx)
  rw [← abs_of_nonneg (hw x hx), ← abs_mul, mul_sub, mul_sum] at h
  simp only [abs_of_nonneg (hw x hx), mul_ite, mul_one, mul_zero] at h
  convert h using 1
  · congr 2
    refine sum_congr rfl fun r _ => ?_
    ring
  · ring

private theorem finiteApprox (A : ℕ → ℝ) (m u t : ℝ) (j K : ℕ)
    (hk : 48 ≤ K) (hm : 0 ≤ m) (hu : 0 ≤ u) (hv : u ≤ 24)
    (δ : ℝ) (h : ∀ r ∈ range (K+1), |A r - m * expo u j * expo u r| ≤ δ * m)
    (ht : |(∑ r ∈ range K, (-1:ℝ)^r * A r) - t| ≤ A K) :
    |t - m * (Real.exp (-u) * expo u j)| ≤
      ((K+1:ℝ)*δ + 3 * (expo u j * expo u K)) * m := by
  let S := ∑ r ∈ range K, (-1:ℝ)^r * A r
  let T := ∑ r ∈ range K, (-1:ℝ)^r * expo u r
  have hj : 0 ≤ expo u j := by unfold expo; positivity
  have h₁ : |S - m * expo u j * T| ≤ (K:ℝ) * (δ * m) := by
    unfold S T
    rw [mul_sum, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _r ∈ range K, δ * m := by
        refine sum_le_sum fun r hr => ?_
        rw [mul_left_comm (m * expo u j), ← mul_sub, abs_mul, abs_pow, abs_neg,
          abs_one, one_pow, one_mul]
        exact h r (mem_range.mpr (by have := mem_range.mp hr; omega))
      _ = _ := by simp
  have h₂ := mul_le_mul_of_nonneg_left (expTail K hk u hu hv) (mul_nonneg hm hj)
  rw [← abs_of_nonneg (mul_nonneg hm hj), ← abs_mul, mul_sub, abs_of_nonneg (mul_nonneg hm hj)] at h₂
  have h₃ := (abs_le.mp (h K (by simp))).2
  change |S - t| ≤ A K at ht
  change |m * expo u j * T - _| ≤ _ at h₂
  rw [abs_le] at ht h₁ h₂ ⊢
  constructor <;> linarith

private theorem major (u : ℝ) (hu : 0 ≤ u) (hv : u ≤ 24) (j : ℕ) :
    expo u j ≤ expo 24 j := by
  unfold expo
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hu hv _) (by positivity)

theorem bon (B : ℕ → Finset ℕ) (c : ℕ → ℕ → ℕ) (w : ℕ → ℕ → ℝ) (m μ : ℕ → ℝ)
    (hp : ∀ᶠ n in atTop, 0 ≤ m n ∧ 0 ≤ μ n ∧ μ n ≤ 24 ∧ ∀ x ∈ B n, 0 ≤ w n x)
    (hm : ∀ (k : ℕ) (δ : ℝ), 0 < δ → ∀ᶠ n in atTop,
      |(∑ x ∈ B n, w n x * ((c n x).choose k : ℝ)) - m n * expo (μ n) k| ≤ δ * m n)
    (j : ℕ) (ε : ℝ) (he : 0 < ε) : ∀ᶠ n in atTop,
      |(∑ x ∈ (B n).filter (fun x => c n x = j), w n x) -
        m n * (Real.exp (-μ n) * expo (μ n) j)| ≤ ε * m n := by
  have lim : Tendsto (fun K => 3 * (expo 24 j * expo 24 K)) atTop (𝓝 0) := by
    simpa only [expo, mul_zero] using
      (((FloorSemiring.tendsto_pow_div_factorial_atTop (24:ℝ)).const_mul (expo 24 j)).const_mul 3)
  obtain ⟨K, hk, hK⟩ := ((eventually_ge_atTop (48:ℕ)).and
    (lim.eventually_lt_const (half_pos he))).exists
  let δ := (ε/2) / (K+1:ℝ)
  have hd : 0 < δ := by unfold δ; positivity
  let A := fun n r : ℕ => ((j+r).choose j : ℝ) *
    ∑ x ∈ B n, w n x * (c n x).choose (j+r)
  have hr (r : ℕ) : ∀ᶠ n in atTop,
      |A n r - m n * expo (μ n) j * expo (μ n) r| ≤ δ * m n := by
    let D : ℝ := (j+r).choose j
    have hD : 0 < D := by
      unfold D
      exact_mod_cast Nat.choose_pos (Nat.le_add_right j r)
    filter_upwards [hm (j+r) (δ/D) (by positivity)] with n hn
    rw [mul_assoc (m n), ← exprod, mul_left_comm (m n)]
    unfold A
    rw [← mul_sub, abs_mul, Nat.abs_cast]
    refine (mul_le_mul_of_nonneg_left hn hD.le).trans_eq ?_
    field_simp
  filter_upwards [hp, (eventually_all_finset (range (K+1))).mpr (fun r _ => hr r)]
    with n hn ha
  obtain ⟨hmn, hu, hv, hw⟩ := hn
  refine (finiteApprox (A n) (m n) (μ n) _ j K hk hmn hu hv δ ha
    (empirical (B n) (c n) (w n) hw j K)).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ hmn
  have hmul := mul_le_mul (major _ hu hv j) (major _ hu hv K)
    (by unfold expo; positivity) (by unfold expo; positivity)
  have heq : (K+1:ℝ) * δ = ε / 2 := by unfold δ; field_simp
  linarith

end CellP
