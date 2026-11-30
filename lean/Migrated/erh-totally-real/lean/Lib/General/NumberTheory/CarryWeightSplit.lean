import Lib.General.NumberTheory.CarryWeightCoupling

/-!
# The first weight on a split pair: lower bound for every `p`, and equality only for the couplings

A split pair is two Frobenius orbits of length `h` with complementary marks: `b` on the first orbit and `1 - b` on
the second. An exponent vector is a pair `e, e'` with values `N = ∑ e i · p ^ i`, `N' = ∑ e' i · p ^ i` and weight
`∑ e i · r i + ∑ e' i · r' i`, where `r = radius p h b` and `r' = radius p h (1 - b)`. Triviality on the local
norm-one subgroup is `N ≡ N'` modulo `p ^ h - 1`.

With the cyclic values `M j`, `M' j` of `Lib.General.NumberTheory.CarryWeightCoupling` write
`M j = φ j + (p ^ h - 1) · n j`, `1 ≤ φ j ≤ p ^ h - 1` (`rem`, `quo`), and `g j = e j + n j - p · n (j + 1)` (`dig`).
If `N ≡ N'` then `e` and `e'` have the same remainders and digits, and
`(p - 1) · weight = ∑ j < h, g j + (p - 1) · ∑ j, (b j · n j + (1 - b j) · n' j)`.

* `New.CarryWeight.weight_split_eq`: this formula.
* `New.CarryWeight.inv_le_weight_split_of_dvd`: if `N ≡ N'` modulo `p ^ h - 1` and `N, N' ≠ 0`, the weight is at
  least `1 / (p - 1)`; every `p ≥ 2`.
* `New.CarryWeight.eq_coupling_of_weight_eq_split`: if moreover `e` and `e'` are supported on the marks of their
  orbits and the weight equals `1 / (p - 1)`, then the pair is a coupling across the two orbits:
  `p ^ a · [i]` on the orbit where `i` is marked and `[i + a]` on the other, the `a` indices after `i` being
  unmarked on the orbit of `i`. The converse is `New.CarryWeight.pow_mul_radius_add_radius_compl`.

For `p = 2` the hypothesis `N, N' ≠ 0` cannot be dropped: for `h = 1`, `b 0 = 1`, the vector `e = [0]`, `e' = 0`
has `N - N' = 1`, divisible by `p ^ h - 1 = 1`, and weight `1 = 1 / (p - 1)`.
-/

open Finset

namespace New.CarryWeight

variable {p : ℕ}

/-- The quotient of the cyclic value: `M j = rem j + (p ^ h - 1) · quo j` with `1 ≤ rem j ≤ p ^ h - 1`. -/
private def quo (p h : ℕ) (e : ℕ → ℕ) (j : ℕ) : ℤ := (cyc p h e j - 1) / ((p : ℤ) ^ h - 1)

/-- The remainder of the cyclic value in `[1, p ^ h - 1]`. -/
private def rem (p h : ℕ) (e : ℕ → ℕ) (j : ℕ) : ℤ := (cyc p h e j - 1) % ((p : ℤ) ^ h - 1) + 1

/-- The digit at `j`: `e j + quo j - p · quo (j + 1)`. -/
private def dig (p h : ℕ) (e : ℕ → ℕ) (j : ℕ) : ℤ :=
  (e (j % h) : ℤ) + quo p h e j - p * quo p h e (j + 1)

theorem pow_sub_one_pos (hp : 2 ≤ p) {h : ℕ} (hh : 0 < h) : (0 : ℤ) < (p : ℤ) ^ h - 1 := by
  have hpZ : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp
  have h1 : (1 : ℤ) < (p : ℤ) ^ h := one_lt_pow₀ (by linarith) (by omega)
  linarith

private theorem cyc_eq_rem_add (p h : ℕ) (e : ℕ → ℕ) (j : ℕ) :
    cyc p h e j = rem p h e j + ((p : ℤ) ^ h - 1) * quo p h e j := by
  have h1 := Int.emod_add_mul_ediv (cyc p h e j - 1) ((p : ℤ) ^ h - 1)
  unfold rem quo
  linarith

private theorem one_le_rem (hp : 2 ≤ p) {h : ℕ} (hh : 0 < h) (e : ℕ → ℕ) (j : ℕ) : 1 ≤ rem p h e j := by
  have h1 := Int.emod_nonneg (cyc p h e j - 1) (pow_sub_one_pos hp hh).ne'
  unfold rem
  linarith

private theorem rem_le (hp : 2 ≤ p) {h : ℕ} (hh : 0 < h) (e : ℕ → ℕ) (j : ℕ) :
    rem p h e j ≤ (p : ℤ) ^ h - 1 :=
  Int.add_one_le_iff.mpr (Int.emod_lt_of_pos (cyc p h e j - 1) (pow_sub_one_pos hp hh))

private theorem mul_dig {h : ℕ} (hh : 0 < h) (e : ℕ → ℕ) (j : ℕ) :
    ((p : ℤ) ^ h - 1) * dig p h e j = p * rem p h e (j + 1) - rem p h e j := by
  unfold dig
  linear_combination (-1 : ℤ) * mul_cyc_succ (p := p) hh e j + (p : ℤ) * cyc_eq_rem_add p h e (j + 1) -
    cyc_eq_rem_add p h e j

private theorem dig_nonneg (hp : 2 ≤ p) {h : ℕ} (hh : 0 < h) (e : ℕ → ℕ) (j : ℕ) : 0 ≤ dig p h e j := by
  have hP := pow_sub_one_pos hp hh
  have hpZ : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp
  by_contra hneg
  have h1 : ((p : ℤ) ^ h - 1) * dig p h e j ≤ ((p : ℤ) ^ h - 1) * (-1) :=
    mul_le_mul_of_nonneg_left (by omega) hP.le
  have h2 : 0 < (p : ℤ) * rem p h e (j + 1) :=
    mul_pos (by linarith) (by linarith [one_le_rem hp hh e (j + 1)])
  linarith [mul_dig (p := p) hh e j, rem_le hp hh e j]

private theorem quo_mod (h : ℕ) (e : ℕ → ℕ) (j : ℕ) : quo p h e (j % h) = quo p h e j := by
  unfold quo
  rw [cyc_mod]

private theorem rem_mod (h : ℕ) (e : ℕ → ℕ) (j : ℕ) : rem p h e (j % h) = rem p h e j := by
  unfold rem
  rw [cyc_mod]

/-- The digits against the remainders over a period: `(p ^ h - 1) · ∑ g j = (p - 1) · ∑ φ j`. -/
private theorem sum_dig {h : ℕ} (hh : 0 < h) (e : ℕ → ℕ) :
    ((p : ℤ) ^ h - 1) * ∑ j ∈ range h, dig p h e j = ((p : ℤ) - 1) * ∑ j ∈ range h, rem p h e j := by
  have hper : rem p h e h = rem p h e 0 := by rw [← rem_mod h e h, Nat.mod_self]
  rw [Finset.mul_sum, Finset.sum_congr rfl fun j _ ↦ mul_dig (p := p) hh e j, Finset.sum_sub_distrib,
    ← Finset.mul_sum, sum_range_succ_of_periodic (rem p h e) h hper]
  ring

theorem cyc_pos (hp : 2 ≤ p) {h : ℕ} (hh : 0 < h) (e : ℕ → ℕ)
    (hne : ∑ i ∈ range h, (e i : ℤ) * (p : ℤ) ^ i ≠ 0) (j : ℕ) : 0 < cyc p h e j := by
  have hP := pow_sub_one_pos hp hh
  have hz : ∀ j, cyc p h e j = 0 → cyc p h e 0 = 0 := by
    intro j
    induction j with
    | zero => exact id
    | succ j ih =>
      intro hj
      have h1 := mul_cyc_succ (p := p) hh e j
      rw [hj, mul_zero] at h1
      have h2 : 0 ≤ (e (j % h) : ℤ) * ((p : ℤ) ^ h - 1) := mul_nonneg (Int.natCast_nonneg _) hP.le
      exact ih (le_antisymm (by linarith) (cyc_nonneg h e j))
  rcases (cyc_nonneg (p := p) h e j).lt_or_eq with h1 | h1
  · exact h1
  · exact absurd (cyc_zero (p := p) h e ▸ hz j h1.symm) hne

private theorem quo_nonneg (hp : 2 ≤ p) {h : ℕ} (hh : 0 < h) (e : ℕ → ℕ)
    (hne : ∑ i ∈ range h, (e i : ℤ) * (p : ℤ) ^ i ≠ 0) (j : ℕ) : 0 ≤ quo p h e j :=
  Int.ediv_nonneg (by linarith [cyc_pos hp hh e hne j]) (pow_sub_one_pos hp hh).le

/-- Congruent values have congruent cyclic values. -/
theorem dvd_cyc_sub_cyc {h : ℕ} (hh : 0 < h) (e e' : ℕ → ℕ)
    (hd : ((p : ℤ) ^ h - 1) ∣
      ∑ i ∈ range h, (e i : ℤ) * (p : ℤ) ^ i - ∑ i ∈ range h, (e' i : ℤ) * (p : ℤ) ^ i) (j : ℕ) :
    ((p : ℤ) ^ h - 1) ∣ cyc p h e j - cyc p h e' j := by
  have hstep : ∀ (f : ℕ → ℕ) (t : ℕ), ((p : ℤ) ^ h - 1) ∣ (p : ℤ) ^ t * cyc p h f t - cyc p h f 0 := by
    intro f t
    induction t with
    | zero => simp
    | succ t ih =>
      obtain ⟨c, hc⟩ := ih
      refine ⟨c + (p : ℤ) ^ t * (f (t % h) : ℤ), ?_⟩
      have h1 := mul_cyc_succ (p := p) hh f t
      rw [pow_succ]
      linear_combination hc + (p : ℤ) ^ t * h1
  have hph : (p : ℤ) ^ h = (p : ℤ) ^ (h - 1) * p := by
    rw [← pow_succ]
    congr 1
    omega
  have hcop : IsCoprime ((p : ℤ) ^ h - 1) ((p : ℤ) ^ j) :=
    IsCoprime.pow_right ⟨-1, (p : ℤ) ^ (h - 1), by linear_combination (-1 : ℤ) * hph⟩
  refine hcop.dvd_of_dvd_mul_left ?_
  have h1 : (p : ℤ) ^ j * (cyc p h e j - cyc p h e' j) =
      ((p : ℤ) ^ j * cyc p h e j - cyc p h e 0) - ((p : ℤ) ^ j * cyc p h e' j - cyc p h e' 0) +
        (cyc p h e 0 - cyc p h e' 0) := by ring
  rw [h1, cyc_zero, cyc_zero]
  have h2 := hstep e j
  have h3 := hstep e' j
  rw [cyc_zero] at h2 h3
  exact dvd_add (dvd_sub h2 h3) hd

private theorem rem_eq_of_dvd {h : ℕ} (e e' : ℕ → ℕ) (j : ℕ)
    (hd : ((p : ℤ) ^ h - 1) ∣ cyc p h e j - cyc p h e' j) : rem p h e j = rem p h e' j := by
  have h1 : (cyc p h e j - 1 - (cyc p h e' j - 1)) % ((p : ℤ) ^ h - 1) = 0 := by
    rw [show cyc p h e j - 1 - (cyc p h e' j - 1) = cyc p h e j - cyc p h e' j by ring]
    exact Int.emod_eq_zero_of_dvd hd
  have h2 := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr h1
  unfold rem
  rw [h2]

private theorem dig_eq_of_dvd (hp : 2 ≤ p) {h : ℕ} (hh : 0 < h) (e e' : ℕ → ℕ)
    (hd : ((p : ℤ) ^ h - 1) ∣
      ∑ i ∈ range h, (e i : ℤ) * (p : ℤ) ^ i - ∑ i ∈ range h, (e' i : ℤ) * (p : ℤ) ^ i) (j : ℕ) :
    dig p h e' j = dig p h e j := by
  have h1 := mul_dig (p := p) hh e j
  have h2 := mul_dig (p := p) hh e' j
  rw [← rem_eq_of_dvd e e' j (dvd_cyc_sub_cyc hh e e' hd j),
    ← rem_eq_of_dvd e e' (j + 1) (dvd_cyc_sub_cyc hh e e' hd (j + 1)), ← h1] at h2
  exact mul_left_cancel₀ (pow_sub_one_pos hp hh).ne' h2

/-- **The weight on a split pair through digits and quotients.** If `N ≡ N'` modulo `p ^ h - 1`, then
`(p - 1) · weight = ∑ j < h, g j + (p - 1) · ∑ j, (b j · n j + (1 - b j) · n' j)`. -/
private theorem weight_split_eq (hp : 2 ≤ p) {h : ℕ} (hh : 0 < h) (b : ℕ → ℚ) (bZ : ℕ → ℤ)
    (hbZ : ∀ k, b k = (bZ k : ℚ)) (e e' : ℕ → ℕ)
    (hd : ((p : ℤ) ^ h - 1) ∣
      ∑ i ∈ range h, (e i : ℤ) * (p : ℤ) ^ i - ∑ i ∈ range h, (e' i : ℤ) * (p : ℤ) ^ i) :
    ((p : ℚ) - 1) * (∑ i ∈ range h, (e i : ℚ) * radius p h b i +
        ∑ i ∈ range h, (e' i : ℚ) * radius p h (fun k ↦ 1 - b k) i) =
      ((∑ j ∈ range h, dig p h e j : ℤ) : ℚ) + ((p : ℚ) - 1) *
        ((∑ j ∈ range h, (bZ j * quo p h e j + (1 - bZ j) * quo p h e' j) : ℤ) : ℚ) := by
  have hP := pow_sub_one_pos hp hh
  have hw := weight_radius_eq hp hh b e
  have hw' := weight_radius_eq hp hh (fun k ↦ 1 - b k) e'
  have hZ : ((p : ℤ) - 1) * (∑ j ∈ range h, bZ j * cyc p h e j +
        ∑ j ∈ range h, (1 - bZ j) * cyc p h e' j) =
      ((p : ℤ) ^ h - 1) * (∑ j ∈ range h, dig p h e j + ((p : ℤ) - 1) *
        ∑ j ∈ range h, (bZ j * quo p h e j + (1 - bZ j) * quo p h e' j)) := by
    have h1 : ∑ j ∈ range h, bZ j * cyc p h e j + ∑ j ∈ range h, (1 - bZ j) * cyc p h e' j =
        ∑ j ∈ range h, rem p h e j + ((p : ℤ) ^ h - 1) *
          ∑ j ∈ range h, (bZ j * quo p h e j + (1 - bZ j) * quo p h e' j) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [cyc_eq_rem_add p h e j, cyc_eq_rem_add p h e' j,
        ← rem_eq_of_dvd e e' j (dvd_cyc_sub_cyc hh e e' hd j)]
      ring
    rw [h1]
    linear_combination (-1 : ℤ) * sum_dig (p := p) hh e
  have hbM : ∑ j ∈ range h, b j * (cyc p h e j : ℚ) =
      ((∑ j ∈ range h, bZ j * cyc p h e j : ℤ) : ℚ) := by
    rw [Int.cast_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hbZ, Int.cast_mul]
  have hbM' : ∑ j ∈ range h, (1 - b j) * (cyc p h e' j : ℚ) =
      ((∑ j ∈ range h, (1 - bZ j) * cyc p h e' j : ℤ) : ℚ) := by
    rw [Int.cast_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hbZ]
    push_cast
    ring
  have hZq := congrArg (Int.cast : ℤ → ℚ) hZ
  have hPq : ((p : ℚ) ^ h - 1) ≠ 0 := by
    have h1 : (((p : ℤ) ^ h - 1 : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hP.ne'
    push_cast at h1
    exact h1
  apply mul_left_cancel₀ hPq
  rw [hbM] at hw
  rw [hbM'] at hw'
  push_cast at hZq hw hw' ⊢
  linear_combination ((p : ℚ) - 1) * hw + ((p : ℚ) - 1) * hw' + hZq

private theorem sum_dig_pos (hp : 2 ≤ p) {h : ℕ} (hh : 0 < h) (e : ℕ → ℕ) :
    0 < ∑ j ∈ range h, dig p h e j := by
  have hP := pow_sub_one_pos hp hh
  have hpZ : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp
  have hφpos : 0 < ∑ j ∈ range h, rem p h e j :=
    Finset.sum_pos (fun j _ ↦ by linarith [one_le_rem hp hh e j]) ⟨0, Finset.mem_range.mpr hh⟩
  by_contra hneg
  have h1 := mul_nonpos_of_nonneg_of_nonpos hP.le (not_lt.mp hneg)
  have h2 : 0 < ((p : ℤ) - 1) * ∑ j ∈ range h, rem p h e j := mul_pos (by linarith) hφpos
  linarith [sum_dig (p := p) hh e]

/-- **The first weight on a split pair, every `p ≥ 2`.** If `N ≡ N'` modulo `p ^ h - 1` and `N, N' ≠ 0`, the
weight is at least `1 / (p - 1)`. -/
theorem inv_le_weight_split_of_dvd (hp : 2 ≤ p) {h : ℕ} (hh : 0 < h) (b : ℕ → ℚ) (bZ : ℕ → ℤ)
    (hbZ : ∀ k, b k = (bZ k : ℚ)) (hb : ∀ k, 0 ≤ bZ k) (hb1 : ∀ k, bZ k ≤ 1) (e e' : ℕ → ℕ)
    (hd : ((p : ℤ) ^ h - 1) ∣
      ∑ i ∈ range h, (e i : ℤ) * (p : ℤ) ^ i - ∑ i ∈ range h, (e' i : ℤ) * (p : ℤ) ^ i)
    (hne : ∑ i ∈ range h, (e i : ℤ) * (p : ℤ) ^ i ≠ 0)
    (hne' : ∑ i ∈ range h, (e' i : ℤ) * (p : ℤ) ^ i ≠ 0) :
    1 / ((p : ℚ) - 1) ≤ ∑ i ∈ range h, (e i : ℚ) * radius p h b i +
      ∑ i ∈ range h, (e' i : ℚ) * radius p h (fun k ↦ 1 - b k) i := by
  have hw := weight_split_eq hp hh b bZ hbZ e e' hd
  have hp1 : (0 : ℚ) < (p : ℚ) - 1 := by
    have : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
    linarith
  have h1 : (1 : ℚ) ≤ ((∑ j ∈ range h, dig p h e j : ℤ) : ℚ) := by
    exact_mod_cast sum_dig_pos hp hh e
  have h2 : (0 : ℚ) ≤
      ((∑ j ∈ range h, (bZ j * quo p h e j + (1 - bZ j) * quo p h e' j) : ℤ) : ℚ) := by
    exact_mod_cast Finset.sum_nonneg fun j _ ↦ add_nonneg
      (mul_nonneg (hb j) (quo_nonneg hp hh e hne j))
      (mul_nonneg (by linarith [hb1 j]) (quo_nonneg hp hh e' hne' j))
  rw [div_le_iff₀ hp1, mul_comm]
  nlinarith

/-- The combinatorial core on one orbit `ℤ / h`: marks `B`, quotients `n` vanishing on the marks, exponents `E`
vanishing off the marks, `E j = g j + p · n (j + 1) - n j`, and one digit `g u = 1`. If `u` is marked, `E` is the
single index `u`; if not, `E` is `p ^ a` at the last mark before `u`. -/
private theorem run_core {h : ℕ} [NeZero h] (B g n E : ZMod h → ℤ)
    (hB : ∀ j, B j = 0 ∨ B j = 1) (hn : ∀ j, B j = 1 → n j = 0) (hE : ∀ j, B j = 0 → E j = 0)
    (hrec : ∀ j, E j = g j + p * n (j + 1) - n j) (u : ZMod h) (hgu : g u = 1)
    (hgv : ∀ v, v ≠ u → g v = 0) (hmark : ∃ j, B j = 1) :
    (B u = 1 → ∀ k, E k = if k = u then 1 else 0) ∧
    (B u = 0 → ∃ a : ℕ, 1 ≤ a ∧ a < h ∧ B (u - (a : ZMod h)) = 1 ∧
      (∀ t : ℕ, t < a → B (u - (t : ZMod h)) = 0) ∧
      ∀ k, E k = if k = u - (a : ZMod h) then (p : ℤ) ^ a else 0) := by
  classical
  obtain ⟨jm, hjm⟩ := hmark
  have hcast0 : ∀ x : ℕ, 0 < x → x < h → (x : ZMod h) ≠ 0 := by
    intro x h0 hx hx0
    rw [ZMod.natCast_eq_zero_iff] at hx0
    exact absurd (Nat.le_of_dvd h0 hx0) (by omega)
  have hZ : ∀ d : ℕ, ∀ j, B (j + (d : ZMod h)) = 1 →
      (∀ s : ℕ, s < d → B (j + (s : ZMod h)) = 0 ∧ g (j + (s : ZMod h)) = 0) → n j = 0 := by
    intro d
    induction d with
    | zero =>
      intro j hj _
      rw [Nat.cast_zero, add_zero] at hj
      exact hn j hj
    | succ d ih =>
      intro j hj hs
      have h0 := hs 0 (by omega)
      rw [Nat.cast_zero, add_zero] at h0
      have hn1 : n (j + 1) = 0 := by
        refine ih (j + 1) ?_ fun s hsd ↦ ?_
        · rw [show j + 1 + (d : ZMod h) = j + ((d + 1 : ℕ) : ZMod h) by push_cast; ring]
          exact hj
        · rw [show j + 1 + (s : ZMod h) = j + ((s + 1 : ℕ) : ZMod h) by push_cast; ring]
          exact hs (s + 1) (by omega)
      have h1 := hrec j
      rw [hE j h0.1, h0.2, hn1] at h1
      linarith
  -- the next mark after an index
  have hnext : ∀ k, ∃ d : ℕ, d < h ∧ B (k + 1 + (d : ZMod h)) = 1 ∧
      ∀ d' < d, B (k + 1 + (d' : ZMod h)) = 0 := by
    intro k
    have hwit : B (k + 1 + (((jm - k - 1).val : ℕ) : ZMod h)) = 1 := by
      rw [ZMod.natCast_zmod_val, show k + 1 + (jm - k - 1) = jm by ring]
      exact hjm
    have hex : ∃ d : ℕ, B (k + 1 + (d : ZMod h)) = 1 := ⟨_, hwit⟩
    refine ⟨Nat.find hex, lt_of_le_of_lt (Nat.find_min' hex hwit) (ZMod.val_lt _),
      Nat.find_spec hex, fun d' hd' ↦ ?_⟩
    rcases hB (k + 1 + (d' : ZMod h)) with h0 | h1
    · exact h0
    · exact absurd h1 (Nat.find_min hex hd')
  refine ⟨fun hBu k ↦ ?_, fun hBu ↦ ?_⟩
  · rcases hB k with hBk | hBk
    · have hku : k ≠ u := by
        rintro rfl
        rw [hBk] at hBu
        exact absurd hBu (by norm_num)
      rw [hE k hBk]
      simp [hku]
    · obtain ⟨d, -, hd, hdmin⟩ := hnext k
      have hn1 : n (k + 1) = 0 := by
        refine hZ d (k + 1) hd fun s hs ↦ ⟨hdmin s hs, hgv _ fun hv ↦ ?_⟩
        have h1 := hdmin s hs
        rw [hv, hBu] at h1
        exact absurd h1 (by norm_num)
      have h1 := hrec k
      rw [hn1, hn k hBk] at h1
      by_cases hk : k = u
      · rw [h1, hk, hgu]
        simp
      · rw [h1, hgv k hk]
        simp [hk]
  · have hwit : 1 ≤ (u - jm).val ∧ B (u - (((u - jm).val : ℕ) : ZMod h)) = 1 := by
      refine ⟨?_, ?_⟩
      · have h1 : (u - jm).val ≠ 0 := by
          rw [Ne, ZMod.val_eq_zero, sub_eq_zero]
          rintro rfl
          rw [hBu] at hjm
          exact absurd hjm (by norm_num)
        omega
      · rw [ZMod.natCast_zmod_val, sub_sub_cancel]
        exact hjm
    have hex : ∃ a : ℕ, 1 ≤ a ∧ B (u - (a : ZMod h)) = 1 := ⟨_, hwit⟩
    obtain ⟨a, ⟨ha1, haB⟩, hmin, hah⟩ : ∃ a : ℕ, (1 ≤ a ∧ B (u - (a : ZMod h)) = 1) ∧
        (∀ a' < a, ¬ (1 ≤ a' ∧ B (u - (a' : ZMod h)) = 1)) ∧ a < h :=
      ⟨Nat.find hex, Nat.find_spec hex, fun a' h' ↦ Nat.find_min hex h',
        lt_of_le_of_lt (Nat.find_min' hex hwit) (ZMod.val_lt _)⟩
    have hun : ∀ t : ℕ, t < a → B (u - (t : ZMod h)) = 0 := by
      intro t ht
      rcases Nat.eq_zero_or_pos t with h0 | h0
      · rw [h0, Nat.cast_zero, sub_zero]
        exact hBu
      · rcases hB (u - (t : ZMod h)) with h1 | h1
        · exact h1
        · exact absurd ⟨h0, h1⟩ (hmin t ht)
    have hnu1 : n (u + 1) = 0 := by
      obtain ⟨d, hdh, hd, hdmin⟩ := hnext u
      refine hZ d (u + 1) hd fun s hs ↦ ⟨hdmin s hs, hgv _ fun hv ↦ ?_⟩
      refine hcast0 (s + 1) (by omega) (by omega) ?_
      push_cast
      linear_combination hv
    have hnu : n u = 1 := by
      have h1 := hrec u
      rw [hE u hBu, hgu, hnu1] at h1
      linarith
    have hpow : ∀ t : ℕ, t < a → n (u - (t : ZMod h)) = (p : ℤ) ^ t := by
      intro t
      induction t with
      | zero =>
        intro _
        rw [Nat.cast_zero, sub_zero, pow_zero]
        exact hnu
      | succ t ih =>
        intro ht
        have hB0 := hun (t + 1) ht
        have hg0 : g (u - ((t + 1 : ℕ) : ZMod h)) = 0 :=
          hgv _ fun hv ↦ hcast0 (t + 1) (by omega) (by omega) (sub_eq_self.mp hv)
        have h1 := hrec (u - ((t + 1 : ℕ) : ZMod h))
        rw [show u - ((t + 1 : ℕ) : ZMod h) + 1 = u - (t : ZMod h) by push_cast; ring,
          hE _ hB0, hg0, ih (by omega)] at h1
        rw [pow_succ]
        linarith
    have hni1 : n (u - (a : ZMod h) + 1) = (p : ℤ) ^ (a - 1) := by
      rw [show u - (a : ZMod h) + 1 = u - ((a - 1 : ℕ) : ZMod h) by
        rw [Nat.cast_sub ha1]; push_cast; ring]
      exact hpow (a - 1) (by omega)
    have hpa : (p : ℤ) * (p : ℤ) ^ (a - 1) = (p : ℤ) ^ a := by
      rw [← pow_succ']
      congr 1
      omega
    have hga : g (u - (a : ZMod h)) = 0 :=
      hgv _ fun hv ↦ hcast0 a (by omega) hah (sub_eq_self.mp hv)
    refine ⟨a, ha1, hah, haB, hun, fun k ↦ ?_⟩
    rcases hB k with hBk | hBk
    · have hk1 : k ≠ u - (a : ZMod h) := by
        rintro rfl
        rw [haB] at hBk
        exact absurd hBk (by norm_num)
      rw [hE k hBk]
      simp [hk1]
    · by_cases hki : k = u - (a : ZMod h)
      · have h1 := hrec (u - (a : ZMod h))
        rw [hga, hni1, hn _ haB, hpa] at h1
        rw [hki, h1]
        simp
      · have hgk : g k = 0 := by
          refine hgv k ?_
          rintro rfl
          rw [hBu] at hBk
          exact absurd hBk (by norm_num)
        have hnk1 : n (k + 1) = 0 := by
          obtain ⟨d, hdh, hd, hdmin⟩ := hnext k
          refine hZ d (k + 1) hd fun s hs ↦ ⟨hdmin s hs, ?_⟩
          by_contra hgs
          have hv : k + 1 + (s : ZMod h) = u := by
            by_contra hvu
            exact hgs (hgv _ hvu)
          rcases lt_trichotomy (s + 1) a with hlt | heq | hgt
          · have h1 := hun (s + 1) hlt
            rw [show u - ((s + 1 : ℕ) : ZMod h) = k by rw [← hv]; push_cast; ring, hBk] at h1
            exact absurd h1 (by norm_num)
          · apply hki
            rw [← hv, ← heq]
            push_cast
            ring
          · have h1 := hdmin (s - a) (by omega)
            rw [show k + 1 + ((s - a : ℕ) : ZMod h) = u - (a : ZMod h) by
              rw [← hv, Nat.cast_sub (by omega : a ≤ s)]; ring, haB] at h1
            exact absurd h1 (by norm_num)
        have h1 := hrec k
        rw [hgk, hnk1, hn k hBk] at h1
        rw [h1]
        simp [hki]

/-- The core for a split pair with indices below `h`: marks `c` and `c' = 1 - c`, exponents `f`, `f'` on the
marks, quotients `q`, `q'` vanishing on the marks, the same digits `g` for both orbits, one digit at `j0`, and `j0`
marked for `c`. Then `f = [j0]` and `f' = p ^ a · [i]` with `i + a = j0`. -/
private theorem split_core {h : ℕ} (hh : 0 < h) (c c' g q q' : ℕ → ℤ) (f f' : ℕ → ℕ)
    (hc : ∀ k, c k = 0 ∨ c k = 1) (hc' : ∀ k, c' k = 1 - c k)
    (hq : ∀ j, q (j % h) = q j) (hq' : ∀ j, q' (j % h) = q' j)
    (hq0 : ∀ j < h, c j = 1 → q j = 0) (hq0' : ∀ j < h, c' j = 1 → q' j = 0)
    (hf : ∀ j < h, c j = 0 → f j = 0) (hf' : ∀ j < h, c' j = 0 → f' j = 0)
    (hrec : ∀ j < h, (f j : ℤ) = g j + p * q (j + 1) - q j)
    (hrec' : ∀ j < h, (f' j : ℤ) = g j + p * q' (j + 1) - q' j)
    (j0 : ℕ) (hj0 : j0 < h) (hg1 : g j0 = 1) (hg0 : ∀ j < h, j ≠ j0 → g j = 0)
    (hm' : ∃ j < h, c' j = 1) (hcj0 : c j0 = 1) :
    ∃ i < h, ∃ a : ℕ, 1 ≤ a ∧ a < h ∧ c' i = 1 ∧ (∀ s, 1 ≤ s → s ≤ a → c' ((i + s) % h) = 0) ∧
      ∀ j < h, f' j = (if j = i then p ^ a else 0) ∧ f j = if j = (i + a) % h then 1 else 0 := by
  have : NeZero h := ⟨by omega⟩
  have hlt : ∀ k : ZMod h, k.val < h := fun k ↦ ZMod.val_lt k
  have hval1 : ∀ k : ZMod h, (k + 1).val = (k.val + 1) % h := by
    intro k
    rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod]
  have hvaln : ∀ (k : ZMod h) (x : ℕ), (k + (x : ZMod h)).val = (k.val + x) % h := by
    intro k x
    rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
  have hvalc : ∀ x : ℕ, x < h → ((x : ℕ) : ZMod h).val = x := by
    intro x hx
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hx]
  have hcv : ∀ (j : ℕ), j < h → ∀ v : ZMod h, ((j : ZMod h) = v ↔ j = v.val) := by
    intro j hj v
    constructor
    · intro hv
      rw [← hv, hvalc j hj]
    · intro hv
      rw [hv, ZMod.natCast_zmod_val]
  have hc'01 : ∀ k, c' k = 0 ∨ c' k = 1 := by
    intro k
    rcases hc k with h0 | h1
    · right
      rw [hc', h0]
      ring
    · left
      rw [hc', h1]
      ring
  have hgv : ∀ v : ZMod h, v ≠ (j0 : ZMod h) → g v.val = 0 := by
    intro v hv
    refine hg0 _ (hlt v) fun hvj ↦ hv ?_
    rw [← hvj, ZMod.natCast_zmod_val]
  have hgu : g ((j0 : ℕ) : ZMod h).val = 1 := by rw [hvalc j0 hj0]; exact hg1
  have hBu : c ((j0 : ℕ) : ZMod h).val = 1 := by rw [hvalc j0 hj0]; exact hcj0
  have hB'u : c' ((j0 : ℕ) : ZMod h).val = 0 := by rw [hc', hBu]; ring
  obtain ⟨jm, hjm, hjm1⟩ := hm'
  have R1 := (run_core (p := p) (fun k : ZMod h ↦ c k.val) (fun k ↦ g k.val) (fun k ↦ q k.val)
    (fun k ↦ (f k.val : ℤ)) (fun k ↦ hc _) (fun k hk ↦ hq0 _ (hlt k) hk)
    (fun k hk ↦ by
      show (f k.val : ℤ) = 0
      rw [hf _ (hlt k) hk, Nat.cast_zero])
    (fun k ↦ by
      show (f k.val : ℤ) = g k.val + p * q (k + 1).val - q k.val
      rw [hval1, hq]
      exact hrec _ (hlt k))
    (j0 : ZMod h) hgu hgv ⟨(j0 : ZMod h), hBu⟩).1 hBu
  obtain ⟨a, ha1, hah, haB, hun, hE'⟩ := (run_core (p := p) (fun k : ZMod h ↦ c' k.val)
    (fun k ↦ g k.val) (fun k ↦ q' k.val)
    (fun k ↦ (f' k.val : ℤ)) (fun k ↦ hc'01 _) (fun k hk ↦ hq0' _ (hlt k) hk)
    (fun k hk ↦ by
      show (f' k.val : ℤ) = 0
      rw [hf' _ (hlt k) hk, Nat.cast_zero])
    (fun k ↦ by
      show (f' k.val : ℤ) = g k.val + p * q' (k + 1).val - q' k.val
      rw [hval1, hq']
      exact hrec' _ (hlt k))
    (j0 : ZMod h) hgu hgv ⟨(jm : ZMod h), by
      show c' ((jm : ℕ) : ZMod h).val = 1
      rw [hvalc jm hjm]
      exact hjm1⟩).2 hB'u
  have hia : (((j0 : ZMod h) - (a : ZMod h)).val + a) % h = j0 := by
    rw [← hvaln, sub_add_cancel, hvalc j0 hj0]
  refine ⟨((j0 : ZMod h) - (a : ZMod h)).val, hlt _, a, ha1, hah, haB, ?_, ?_⟩
  · intro s hs1 hsa
    have h1 := hun (a - s) (by omega)
    rw [show (j0 : ZMod h) - ((a - s : ℕ) : ZMod h) = (j0 : ZMod h) - (a : ZMod h) + (s : ZMod h) by
      rw [Nat.cast_sub hsa]; ring] at h1
    rw [← hvaln]
    exact h1
  · intro j hj
    have h1 := hE' (j : ZMod h)
    have h2 := R1 (j : ZMod h)
    simp only [hvalc j hj, hcv j hj] at h1 h2
    rw [hia]
    refine ⟨?_, ?_⟩
    · have h3 : ((f' j : ℕ) : ℤ) =
          (((if j = ((j0 : ZMod h) - (a : ZMod h)).val then p ^ a else 0 : ℕ)) : ℤ) := by
        rw [h1]
        push_cast
        rfl
      exact_mod_cast h3
    · rw [hvalc j0 hj0] at h2
      have h3 : ((f j : ℕ) : ℤ) = (((if j = j0 then 1 else 0 : ℕ)) : ℤ) := by
        rw [h2]
        push_cast
        rfl
      exact_mod_cast h3

theorem exists_ne_zero_of_sum_ne_zero {h : ℕ} (e : ℕ → ℕ)
    (hne : ∑ i ∈ range h, (e i : ℤ) * (p : ℤ) ^ i ≠ 0) : ∃ i < h, e i ≠ 0 := by
  by_contra hc
  refine hne (Finset.sum_eq_zero fun i hi ↦ ?_)
  have h0 : e i = 0 := by
    by_contra h1
    exact hc ⟨i, Finset.mem_range.mp hi, h1⟩
  rw [h0, Nat.cast_zero, zero_mul]

/-- **Equality at the first weight on a split pair: only the couplings.** Marks `0, 1` on the first orbit and
their complements on the second, `e` and `e'` supported on the marks of their orbits, `N ≡ N'` modulo `p ^ h - 1`,
`N, N' ≠ 0`, and weight `1 / (p - 1)`. Then there are an index `i` and `1 ≤ a < h` such that either `i` is marked
on the first orbit, the `a` indices after it are not, `e = p ^ a · [i]` and `e' = [i + a]`; or the same with the
two orbits exchanged. -/
theorem eq_coupling_of_weight_eq_split (hp : 2 ≤ p) {h : ℕ} (hh : 0 < h) (b : ℕ → ℚ) (bZ : ℕ → ℤ)
    (hbZ : ∀ k, b k = (bZ k : ℚ)) (hb : ∀ k, bZ k = 0 ∨ bZ k = 1) (e e' : ℕ → ℕ)
    (hsupp : ∀ i < h, bZ i = 0 → e i = 0) (hsupp' : ∀ i < h, bZ i = 1 → e' i = 0)
    (hd : ((p : ℤ) ^ h - 1) ∣
      ∑ i ∈ range h, (e i : ℤ) * (p : ℤ) ^ i - ∑ i ∈ range h, (e' i : ℤ) * (p : ℤ) ^ i)
    (hne : ∑ i ∈ range h, (e i : ℤ) * (p : ℤ) ^ i ≠ 0)
    (hne' : ∑ i ∈ range h, (e' i : ℤ) * (p : ℤ) ^ i ≠ 0)
    (hW : ∑ i ∈ range h, (e i : ℚ) * radius p h b i +
      ∑ i ∈ range h, (e' i : ℚ) * radius p h (fun k ↦ 1 - b k) i = 1 / ((p : ℚ) - 1)) :
    ∃ i < h, ∃ a : ℕ, 1 ≤ a ∧ a < h ∧
      ((bZ i = 1 ∧ (∀ s, 1 ≤ s → s ≤ a → bZ ((i + s) % h) = 0) ∧
          ∀ j < h, e j = (if j = i then p ^ a else 0) ∧ e' j = if j = (i + a) % h then 1 else 0) ∨
        (bZ i = 0 ∧ (∀ s, 1 ≤ s → s ≤ a → bZ ((i + s) % h) = 1) ∧
          ∀ j < h, e' j = (if j = i then p ^ a else 0) ∧ e j = if j = (i + a) % h then 1 else 0)) := by
  have hp1 : (0 : ℚ) < (p : ℚ) - 1 := by
    have : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
    linarith
  have hpZ : (1 : ℤ) ≤ (p : ℤ) - 1 := by
    have : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp
    linarith
  have hb0 : ∀ k, 0 ≤ bZ k := fun k ↦ by rcases hb k with h0 | h0 <;> omega
  have hb1 : ∀ k, 0 ≤ 1 - bZ k := fun k ↦ by rcases hb k with h0 | h0 <;> omega
  have hw := weight_split_eq hp hh b bZ hbZ e e' hd
  rw [hW, mul_one_div_cancel (ne_of_gt hp1)] at hw
  have hwZ : (1 : ℤ) = ∑ j ∈ range h, dig p h e j + ((p : ℤ) - 1) *
      ∑ j ∈ range h, (bZ j * quo p h e j + (1 - bZ j) * quo p h e' j) := by
    exact_mod_cast hw
  have hterm : ∀ j, 0 ≤ bZ j * quo p h e j + (1 - bZ j) * quo p h e' j := fun j ↦ add_nonneg
    (mul_nonneg (hb0 j) (quo_nonneg hp hh e hne j)) (mul_nonneg (hb1 j) (quo_nonneg hp hh e' hne' j))
  have hS0 : 0 ≤ ∑ j ∈ range h, (bZ j * quo p h e j + (1 - bZ j) * quo p h e' j) :=
    Finset.sum_nonneg fun j _ ↦ hterm j
  have hGpos := sum_dig_pos hp hh e
  have hS : ∑ j ∈ range h, (bZ j * quo p h e j + (1 - bZ j) * quo p h e' j) = 0 := by nlinarith
  have hG : ∑ j ∈ range h, dig p h e j = 1 := by
    rw [hS, mul_zero, add_zero] at hwZ
    exact hwZ.symm
  have hbn : ∀ j < h, bZ j * quo p h e j + (1 - bZ j) * quo p h e' j = 0 := fun j hj ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hterm j).mp hS j (Finset.mem_range.mpr hj)
  -- the one digit
  obtain ⟨j0, hj0h, hgj0, hgother⟩ : ∃ j0 < h, dig p h e j0 = 1 ∧ ∀ j < h, j ≠ j0 → dig p h e j = 0 := by
    have hex : ∃ j0 ∈ range h, dig p h e j0 ≠ 0 := by
      by_contra hc
      have hc' : ∀ j ∈ range h, dig p h e j = 0 := fun j hj ↦ by
        by_contra h1
        exact hc ⟨j, hj, h1⟩
      rw [Finset.sum_eq_zero hc'] at hG
      omega
    obtain ⟨j0, hj0, hne0⟩ := hex
    have h1 := Finset.add_sum_erase (range h) (dig p h e) hj0
    have h2 : 0 ≤ ∑ j ∈ (range h).erase j0, dig p h e j :=
      Finset.sum_nonneg fun j _ ↦ dig_nonneg hp hh e j
    have h3 : 1 ≤ dig p h e j0 := by
      have := dig_nonneg hp hh e j0
      omega
    have h4 : ∑ j ∈ (range h).erase j0, dig p h e j = 0 := by omega
    refine ⟨j0, Finset.mem_range.mp hj0, by omega, fun j hj hjne ↦ ?_⟩
    exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ dig_nonneg hp hh e j).mp h4 j
      (Finset.mem_erase.mpr ⟨hjne, Finset.mem_range.mpr hj⟩)
  -- the facts on the two orbits
  have hq0 : ∀ j < h, bZ j = 1 → quo p h e j = 0 := by
    intro j hj h1
    have h2 := hbn j hj
    rw [h1] at h2
    linarith
  have hq0' : ∀ j < h, bZ j = 0 → quo p h e' j = 0 := by
    intro j hj h1
    have h2 := hbn j hj
    rw [h1] at h2
    linarith
  have hrec : ∀ j < h, (e j : ℤ) = dig p h e j + p * quo p h e (j + 1) - quo p h e j := by
    intro j hj
    unfold dig
    rw [Nat.mod_eq_of_lt hj]
    ring
  have hrec' : ∀ j < h, (e' j : ℤ) = dig p h e j + p * quo p h e' (j + 1) - quo p h e' j := by
    intro j hj
    rw [← dig_eq_of_dvd hp hh e e' hd j]
    unfold dig
    rw [Nat.mod_eq_of_lt hj]
    ring
  obtain ⟨i1, hi1, hei1⟩ := exists_ne_zero_of_sum_ne_zero e hne
  obtain ⟨i2, hi2, hei2⟩ := exists_ne_zero_of_sum_ne_zero e' hne'
  have hm1 : bZ i1 = 1 := by
    rcases hb i1 with h0 | h0
    · exact absurd (hsupp i1 hi1 h0) hei1
    · exact h0
  have hm2 : bZ i2 = 0 := by
    rcases hb i2 with h0 | h0
    · exact h0
    · exact absurd (hsupp' i2 hi2 h0) hei2
  rcases hb j0 with hbj0 | hbj0
  · -- the digit sits at an index unmarked on the first orbit: exchange the orbits
    obtain ⟨i, hi, a, ha1, hah, hci, hrun, hform⟩ := split_core (p := p) hh (fun k ↦ 1 - bZ k) bZ
      (dig p h e) (quo p h e') (quo p h e) e' e
      (fun k ↦ by rcases hb k with h0 | h0 <;> simp [h0])
      (fun k ↦ by ring) (quo_mod h e') (quo_mod h e)
      (fun j hj hc ↦ hq0' j hj (by linarith)) hq0
      (fun j hj hc ↦ hsupp' j hj (by linarith)) hsupp hrec' hrec j0 hj0h hgj0 hgother
      ⟨i1, hi1, hm1⟩ (by rw [hbj0]; ring)
    exact ⟨i, hi, a, ha1, hah, Or.inl ⟨hci, hrun, hform⟩⟩
  · obtain ⟨i, hi, a, ha1, hah, hci, hrun, hform⟩ := split_core (p := p) hh bZ (fun k ↦ 1 - bZ k)
      (dig p h e) (quo p h e) (quo p h e') e e' hb (fun k ↦ rfl) (quo_mod h e) (quo_mod h e')
      hq0 (fun j hj hc ↦ hq0' j hj (by linarith))
      hsupp (fun j hj hc ↦ hsupp' j hj (by linarith)) hrec hrec' j0 hj0h hgj0 hgother
      ⟨i2, hi2, by rw [hm2]; ring⟩ hbj0
    refine ⟨i, hi, a, ha1, hah, Or.inr ⟨by linarith, fun s hs1 hsa ↦ ?_, hform⟩⟩
    have h1 := hrun s hs1 hsa
    linarith

end New.CarryWeight
