import Mathlib

open Filter Finset

private theorem weightedTail {m : ℕ} (h : ℕ) {a : ℕ → ℝ} {x : ℝ}
    (W : Fin m → ℝ) (K : ℕ → Fin m → ℝ)
    (hx : 0 ≤ x) (ha : ∀ s, 0 ≤ a s) (hs : Summable a)
    (hK : ∀ s k, 0 ≤ K s k ∧ K s k ≤ 1)
    (step : ∀ s, a (s + h) ≤ x * a (s + (h - 1)) +
      x ^ h * ∑ k, W k * (a s * K s k)) :
    (1 - x) * (∑' s, a s) ≤ (∑ s ∈ range h, a s) +
      x ^ h * ∑ k, W k * (∑' s, a s * K s k) := by
  have hks (k : Fin m) : Summable fun s => a s * K s k :=
    Summable.of_nonneg_of_le (fun s => mul_nonneg (ha s) (hK s k).1)
      (fun s => mul_le_of_le_one_right (ha s) (hK s k).2) hs
  have hw := hasSum_sum (s := univ) fun k _ => (hks k).hasSum.mul_left (W k)
  have hb := hasSum_le step ((hasSum_nat_add_iff' h).2 hs.hasSum)
    ((((hasSum_nat_add_iff' (h - 1)).2 hs.hasSum).mul_left x).add (hw.mul_left (x ^ h)))
  linarith only [hb, mul_nonneg hx (sum_nonneg (s := range (h - 1)) fun i _ => ha i)]

private theorem normalizedBound {h m : ℕ} {C : ℕ → ℝ} {W : Fin m → ℝ}
    {K : ℕ → Fin m → ℝ} {x L : ℝ}
    (hh : 1 ≤ h) (hL : 0 < L) (hC : ∀ n, L ^ n ≤ C n)
    (hx : 0 < x ∧ x < 1 / L) (hs : Summable fun s : ℕ => x ^ s * C s)
    (hK : ∀ s k, 0 ≤ K s k ∧ K s k ≤ 1)
    (step : ∀ s, C (s + h) - C (s + h - 1) ≤ C s * ∑ k, W k * K s k) :
    1 - x ≤ (∑ s ∈ range h, x ^ s * C s) * (1 - x * L) +
      x ^ h * ∑ k, W k * ((∑' s : ℕ, x ^ s * C s * K s k) / (∑' s : ℕ, x ^ s * C s)) := by
  have ha (s : ℕ) : 0 ≤ x ^ s * C s :=
    mul_nonneg (pow_nonneg hx.1.le _) ((pow_nonneg hL.le s).trans (hC s))
  have hrec (s : ℕ) :
      x ^ (s + h) * C (s + h) ≤ x * (x ^ (s + (h - 1)) * C (s + (h - 1))) +
        x ^ h * ∑ k, W k * (x ^ s * C s * K s k) := by
    rw [← mul_assoc, ← pow_succ', show s + (h - 1) + 1 = s + h by omega,
      show s + (h - 1) = s + h - 1 by omega, ← sub_le_iff_le_add', ← mul_sub]
    refine (mul_le_mul_of_nonneg_left (step s) (pow_nonneg hx.1.le (s + h))).trans_eq ?_
    simp only [pow_add, Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]
  have htail := weightedTail h W K hx.1.le ha hs hK hrec
  have hxl := (lt_div_iff₀ hL).mp hx.2
  have hlower := hasSum_le (fun n => (mul_pow x L n).le.trans
      (mul_le_mul_of_nonneg_left (hC n) (pow_nonneg hx.1.le n)))
    (hasSum_geometric_of_lt_one (mul_nonneg hx.1.le hL.le) hxl) hs.hasSum
  have hD := (inv_pos.mpr (sub_pos.mpr hxl)).trans_le hlower
  refine ((le_div_iff₀ hD).2 htail).trans ?_
  simp only [add_div, ← mul_div_assoc, ← Finset.sum_div, add_le_add_iff_right]
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left ((inv_le_comm₀ hD (sub_pos.mpr hxl)).mpr hlower)
    (sum_nonneg fun s _ => ha s)

theorem Conjectures.Collatz.MomentAbelTransfer : (by
  classical
  exact ∀ (h m : ℕ) (C x : ℕ → ℝ) (W R : Fin m → ℝ)
      (K : ℕ → Fin m → ℝ) (L : ℝ), 1 ≤ h → 1 < L →
      (∀ n, L ^ n ≤ C n) → (∀ i, 0 < x i ∧ x i < 1 / L) →
      Filter.Tendsto x Filter.atTop (nhds (1 / L)) →
      (∀ i, Summable (fun s : ℕ => x i ^ s * C s)) →
      (∀ k, 0 ≤ W k) → (∀ s k, 0 ≤ K s k ∧ K s k ≤ 1) →
      (∀ s, C (s + h) - C (s + h - 1) ≤ C s * ∑ k, W k * K s k) →
      (∀ k, Filter.Tendsto (fun i =>
        (∑' s : ℕ, x i ^ s * C s * K s k) / (∑' s : ℕ, x i ^ s * C s))
          Filter.atTop (nhds (R k))) →
      (1 - 1 / L) * L ^ h ≤ ∑ k, W k * R k) := by
  intro h m C x W R K L hh hL hC hx hlim hs _hW hK hstep hR
  have hL0 : 0 < L := zero_lt_one.trans hL
  have hp := tendsto_finsetSum (range h) fun s _ => (hlim.pow s).mul_const (C s)
  have hw := tendsto_finsetSum univ fun k _ => (hR k).const_mul (W k)
  have hbound := le_of_tendsto_of_tendsto'
    (tendsto_const_nhds (x := (1 : ℝ)) |>.sub hlim)
    ((hp.mul (tendsto_const_nhds (x := (1 : ℝ)) |>.sub (hlim.mul_const L))).add
      ((hlim.pow h).mul hw))
    (fun i => normalizedBound hh hL0 hC (hx i) (hs i) hK hstep)
  rw [div_mul_cancel₀ _ hL0.ne', sub_self, mul_zero, zero_add, div_pow, one_pow,
    one_div (L ^ h), inv_mul_eq_div] at hbound
  exact (le_div_iff₀ (pow_pos hL0 h)).mp hbound
