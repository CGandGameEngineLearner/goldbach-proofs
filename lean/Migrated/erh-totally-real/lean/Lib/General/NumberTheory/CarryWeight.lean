import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-!
# The weight of a monomial under carrying in base `p`

Let `p ≥ 2`, `h ≥ 1`, and let `r, b` be rational functions of an index `i < h`, read cyclically, with
`p · r i = r (i + 1) + b (i + 1)` and `b ≥ 0`. (Example: `b` the indicator of a set of marked indices of a
Frobenius orbit of length `h` and `r i = ∑_{a ≥ 1} b (i + a) / p ^ a`, the valuation of the `i`-th Raynaud coordinate
of a torsion point.) A vector of exponents `e` has the *character* `∑ e i · p ^ i` modulo `p ^ h - 1` and the
*weight* `∑ e i · r i`. Replacing `p` copies of `i` by one copy of `i + 1` keeps the character and lowers the
weight by `b (i + 1)`.

* `New.CarryWeight.sum_eq_one_of_sum_mul_pow_eq_pow`: digits below `p` with `∑ e i · p ^ i = p ^ j` are the single
  digit at `j`.
* `New.CarryWeight.add_one_le_weight`: if `e` has the character of the single index `j`, has at least two
  entries, and `b j = 1`, then its weight is at least `r j + 1`.
* `New.CarryWeight.radius`, `New.CarryWeight.mul_radius`, `New.CarryWeight.add_one_le_weight_radius`: the radii of a
  marking satisfy the recursion, so the lemma holds for them with no hypothesis left.
* `New.CarryWeight.pow_mul_radius`, `New.CarryWeight.radius_shift_add_radius`,
  `New.CarryWeight.pow_mul_radius_add_radius_shift`: `E` steps of the recursion; `r (i + c) + r i = 1 / (p - 1)` when
  the shift by `c` exchanges marked and unmarked indices (complex conjugation on an inert orbit); and the weight
  `1 / (p - 1)` of a coupling `x_i ^ (p ^ a) · x_{c F^a i}` when the `a` indices after `i` are unmarked.
* `New.CarryWeight.exists_int_weight_eq`: on an inert orbit of length `2 m` every exponent vector with the
  multiplier character has weight in `1 / (p - 1) + ℤ`.
* `New.CarryWeight.radius_add_radius_compl`, `New.CarryWeight.exists_int_weight_eq_split`: the same on a split pair
  (two orbits with complementary marks).
* `New.CarryWeight.inv_le_weight`, `New.CarryWeight.inv_le_weight_split`: hence, for `p ≥ 3`, the weight of an
  exponent vector with the multiplier character is at least `1 / (p - 1)` (the first radius).

This is the combinatorial step in the expansion of multiplication by `p` on the formal group of a CM abelian
variety at an unramified prime (the non-linear monomials of the character of the `j`-th coordinate have radius
weight at least `r j + 1`); design page `erh/designs/target1-route2-second-reading-erh-11.md`, §1 item 3.
-/

open Finset

namespace New.CarryWeight

variable {p : ℕ}

/-- Digits below `p`: `∑ i < h, e i · p ^ i < p ^ h`. -/
private theorem sum_mul_pow_lt (hp : 2 ≤ p) :
    ∀ (h : ℕ) (e : ℕ → ℕ), (∀ i < h, e i < p) → ∑ i ∈ range h, e i * p ^ i < p ^ h := by
  intro h
  induction h with
  | zero => intro e _; simp
  | succ h ih =>
    intro e hdig
    rw [Finset.sum_range_succ, pow_succ]
    have h1 := ih e (fun i hi ↦ hdig i (by omega))
    have h2 : e h * p ^ h ≤ (p - 1) * p ^ h :=
      Nat.mul_le_mul_right _ (by have := hdig h (by omega); omega)
    have h3 : (p - 1) * p ^ h + p ^ h = p ^ h * p := by
      have hp1 : p - 1 + 1 = p := by omega
      calc (p - 1) * p ^ h + p ^ h = (p - 1 + 1) * p ^ h := by ring
        _ = p ^ h * p := by rw [hp1]; ring
    linarith

/-- Digits below `p` whose value is `p ^ j`, `j < h`, are the single digit `1` at `j`: their sum is `1`. -/
theorem sum_eq_one_of_sum_mul_pow_eq_pow (hp : 2 ≤ p) :
    ∀ (h : ℕ) (e : ℕ → ℕ) (j : ℕ), j < h → (∀ i < h, e i < p) →
      ∑ i ∈ range h, e i * p ^ i = p ^ j → ∑ i ∈ range h, e i = 1 := by
  intro h
  induction h with
  | zero => intro e j hj; omega
  | succ h ih =>
    intro e j hj hdig hsum
    rw [Finset.sum_range_succ'] at hsum ⊢
    simp only [pow_zero, mul_one] at hsum
    have hfac : ∑ i ∈ range h, e (i + 1) * p ^ (i + 1) =
        p * ∑ i ∈ range h, e (i + 1) * p ^ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hfac] at hsum
    have h0 := hdig 0 (Nat.succ_pos h)
    rcases j with _ | j
    · simp only [pow_zero] at hsum
      have hM : ∑ i ∈ range h, e (i + 1) * p ^ i = 0 := by
        by_contra hne
        have h1 : 1 ≤ ∑ i ∈ range h, e (i + 1) * p ^ i := Nat.one_le_iff_ne_zero.mpr hne
        have h2 : p * 1 ≤ p * ∑ i ∈ range h, e (i + 1) * p ^ i := Nat.mul_le_mul_left p h1
        omega
      have he0 : e 0 = 1 := by
        rw [hM] at hsum
        omega
      have hz : ∀ i ∈ range h, e (i + 1) = 0 := by
        intro i hi
        have h1 := (Finset.sum_eq_zero_iff.mp hM) i hi
        exact (Nat.mul_eq_zero.mp h1).resolve_right (pow_ne_zero _ (by omega))
      rw [Finset.sum_eq_zero hz, he0]
    · have hdvd : p ∣ e 0 := by
        have h1 : p ∣ p ^ (j + 1) := dvd_pow_self p (Nat.succ_ne_zero j)
        rw [← hsum] at h1
        exact (Nat.dvd_add_right (dvd_mul_right p _)).mp h1
      have he0 : e 0 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd h0
      rw [he0, add_zero, pow_succ'] at hsum
      have hM : ∑ i ∈ range h, e (i + 1) * p ^ i = p ^ j :=
        Nat.eq_of_mul_eq_mul_left (by omega) hsum
      rw [ih (fun i ↦ e (i + 1)) j (by omega) (fun i hi ↦ hdig (i + 1) (by omega)) hM, he0]

/-- Two powers of `p` with exponents below `h` that are congruent modulo `p ^ h - 1` are equal. -/
private theorem eq_of_dvd_pow_sub_pow (hp : 2 ≤ p) {h a b : ℕ} (ha : a < h) (hb : b < h)
    (hd : ((p : ℤ) ^ h - 1) ∣ (p : ℤ) ^ a - (p : ℤ) ^ b) : a = b := by
  have key : ∀ c < h, (1 : ℤ) ≤ (p : ℤ) ^ c ∧ 2 * (p : ℤ) ^ c ≤ (p : ℤ) ^ h := by
    intro c hc
    have h1 : 1 ≤ p ^ c := Nat.one_le_pow _ _ (by omega)
    have h2 : p ^ c * p ≤ p ^ h := by
      rw [← pow_succ]
      exact Nat.pow_le_pow_right (by omega) hc
    have h3 : 2 * p ^ c ≤ p ^ c * p := by
      rw [mul_comm]
      exact Nat.mul_le_mul_left _ hp
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h3.trans h2⟩
  obtain ⟨ha1, ha2⟩ := key a ha
  obtain ⟨hb1, hb2⟩ := key b hb
  have h0 : (p : ℤ) ^ a - (p : ℤ) ^ b = 0 :=
    Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; constructor <;> linarith)
  have h1 : p ^ a = p ^ b := by exact_mod_cast sub_eq_zero.mp h0
  exact Nat.pow_right_injective hp h1

/-- The effect of a carry on a weighted sum: replacing `p` copies of `i` by one copy of `i'`. -/
private theorem sum_carry {R : Type} [CommRing R] {h i i' : ℕ} (e : ℕ → ℕ) (hi : i < h) (hi' : i' < h)
    (hpi : p ≤ e i) (w : ℕ → R) :
    ∑ k ∈ range h, (((if k = i then e k - p else e k) + (if k = i' then 1 else 0) : ℕ) : R) * w k =
      ∑ k ∈ range h, (e k : R) * w k - p * w i + w i' := by
  have hcast : ∀ k, (((if k = i then e k - p else e k) + (if k = i' then 1 else 0) : ℕ) : R) =
      (e k : R) - (if k = i then (p : R) else 0) + (if k = i' then 1 else 0) := by
    intro k
    by_cases hk : k = i
    · have h1 : ((e k - p : ℕ) : R) = (e k : R) - p := by
        rw [hk]
        exact Nat.cast_sub hpi
      by_cases hk' : k = i'
      · simp only [eq_true hk, eq_true hk', ite_true, Nat.cast_add, Nat.cast_one, h1]
      · simp only [eq_true hk, eq_false hk', ite_true, ite_false, add_zero, h1]
    · by_cases hk' : k = i'
      · simp only [eq_false hk, eq_true hk', ite_true, ite_false, Nat.cast_add, Nat.cast_one,
          sub_zero]
      · simp only [eq_false hk, eq_false hk', ite_false, add_zero, sub_zero]
  simp only [hcast, sub_mul, add_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, ite_mul,
    zero_mul, one_mul, Finset.sum_ite_eq', Finset.mem_range, hi, hi', ite_true]

/-- **The weight lemma.** Let `p ≥ 2`, `h ≥ 1`, `p · r i = r (i + 1) + b (i + 1)` cyclically on the indices below
`h`, `b ≥ 0` and `b j = 1`. If `e` has at least two entries and `∑ e i · p ^ i ≡ p ^ j` modulo `p ^ h - 1`, then
`∑ e i · r i ≥ r j + 1`. -/
theorem add_one_le_weight (hp : 2 ≤ p) {h : ℕ} (hh : 0 < h) (r b : ℕ → ℚ)
    (hrec : ∀ i < h, (p : ℚ) * r i = r ((i + 1) % h) + b ((i + 1) % h))
    (hb : ∀ i < h, 0 ≤ b i) {j : ℕ} (hj : j < h) (hbj : b j = 1) :
    ∀ (n : ℕ) (e : ℕ → ℕ), ∑ i ∈ range h, e i = n → 2 ≤ n →
      ((p : ℤ) ^ h - 1) ∣ (∑ i ∈ range h, (e i : ℤ) * (p : ℤ) ^ i) - (p : ℤ) ^ j →
      r j + 1 ≤ ∑ i ∈ range h, (e i : ℚ) * r i := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro e hn h2 hdvd
  by_cases hdig : ∀ i < h, e i < p
  · -- all digits are below `p`: the value is `p ^ j`, so `e` is a single digit
    exfalso
    have hNlt : ∑ i ∈ range h, e i * p ^ i < p ^ h := sum_mul_pow_lt hp h e hdig
    obtain ⟨c, hc⟩ := hdvd
    have hcast : (∑ i ∈ range h, (e i : ℤ) * (p : ℤ) ^ i) =
        ((∑ i ∈ range h, e i * p ^ i : ℕ) : ℤ) := by push_cast; rfl
    rw [hcast] at hc
    have hP1 : 1 ≤ p ^ j := Nat.one_le_pow _ _ (by omega)
    have hPh : p ^ j * p ≤ p ^ h := by
      rw [← pow_succ]
      exact Nat.pow_le_pow_right (by omega) hj
    have hP2 : 2 * p ^ j ≤ p ^ j * p := by
      rw [mul_comm]
      exact Nat.mul_le_mul_left _ hp
    have hNltZ : ((∑ i ∈ range h, e i * p ^ i : ℕ) : ℤ) < (p : ℤ) ^ h := by exact_mod_cast hNlt
    have hP1Z : (1 : ℤ) ≤ (p : ℤ) ^ j := by exact_mod_cast hP1
    have hP2Z : 2 * (p : ℤ) ^ j ≤ (p : ℤ) ^ h := by exact_mod_cast hP2.trans hPh
    have hN0 : (0 : ℤ) ≤ ((∑ i ∈ range h, e i * p ^ i : ℕ) : ℤ) := Int.natCast_nonneg _
    have hcases : ∑ i ∈ range h, e i * p ^ i = 0 ∨ ∑ i ∈ range h, e i * p ^ i = p ^ j := by
      rcases lt_trichotomy c 0 with hc0 | hc0 | hc0
      · left
        have h3 : ((p : ℤ) ^ h - 1) * (c + 1) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
        have h4 : ((∑ i ∈ range h, e i * p ^ i : ℕ) : ℤ) ≤ 0 := by nlinarith
        exact_mod_cast le_antisymm h4 hN0
      · right
        rw [hc0, mul_zero] at hc
        exact_mod_cast sub_eq_zero.mp hc
      · exfalso
        have h3 : 0 ≤ ((p : ℤ) ^ h - 1) * (c - 1) := mul_nonneg (by linarith) (by linarith)
        nlinarith
    rcases hcases with h0 | hP
    · have hz : ∀ i ∈ range h, e i = 0 := by
        intro i hi
        have h1 := (Finset.sum_eq_zero_iff.mp h0) i hi
        exact (Nat.mul_eq_zero.mp h1).resolve_right (pow_ne_zero _ (by omega))
      rw [Finset.sum_eq_zero hz] at hn
      omega
    · have h1 := sum_eq_one_of_sum_mul_pow_eq_pow hp h e j hj hdig hP
      omega
  · -- a carry at an index `i` with `e i ≥ p`
    simp only [not_forall, not_lt, exists_prop] at hdig
    obtain ⟨i, hi, hpi⟩ := hdig
    obtain ⟨i', hi'eq⟩ : ∃ i', i' = (i + 1) % h := ⟨_, rfl⟩
    have hi' : i' < h := hi'eq ▸ Nat.mod_lt _ hh
    obtain ⟨e', he'⟩ : ∃ e' : ℕ → ℕ,
        ∀ k, e' k = (if k = i then e k - p else e k) + (if k = i' then 1 else 0) := ⟨_, fun _ ↦ rfl⟩
    have key : ∀ {R : Type} [CommRing R] (w : ℕ → R),
        ∑ k ∈ range h, (e' k : R) * w k = ∑ k ∈ range h, (e k : R) * w k - p * w i + w i' := by
      intro R _ w
      simp only [he']
      exact sum_carry e hi hi' hpi w
    have hr := hrec i hi
    rw [← hi'eq] at hr
    -- the number of entries
    have hcount : ((∑ k ∈ range h, e' k : ℕ) : ℤ) = (n : ℤ) - p + 1 := by
      have h1 := key (R := ℤ) (fun _ ↦ 1)
      simp only [mul_one] at h1
      rw [← hn]
      push_cast
      linarith
    have hlt : ∑ k ∈ range h, e' k < n := by
      have hpZ : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp
      have h1 : ((∑ k ∈ range h, e' k : ℕ) : ℤ) < (n : ℤ) := by linarith
      exact_mod_cast h1
    -- the character
    have hdvd' : ((p : ℤ) ^ h - 1) ∣ (∑ k ∈ range h, (e' k : ℤ) * (p : ℤ) ^ k) - (p : ℤ) ^ j := by
      have h1 := key (R := ℤ) (fun k ↦ (p : ℤ) ^ k)
      have h2 : ((p : ℤ) ^ h - 1) ∣ (p : ℤ) ^ i' - (p : ℤ) * (p : ℤ) ^ i := by
        rcases Nat.lt_or_ge (i + 1) h with hlt' | hge
        · rw [hi'eq, Nat.mod_eq_of_lt hlt', pow_succ]
          simp [mul_comm]
        · have hih : i + 1 = h := by omega
          rw [hi'eq, hih, Nat.mod_self, pow_zero, ← pow_succ', hih]
          exact ⟨-1, by ring⟩
      have h3 : (∑ k ∈ range h, (e' k : ℤ) * (p : ℤ) ^ k) - (p : ℤ) ^ j =
          ((∑ k ∈ range h, (e k : ℤ) * (p : ℤ) ^ k) - (p : ℤ) ^ j) +
            ((p : ℤ) ^ i' - (p : ℤ) * (p : ℤ) ^ i) := by
        rw [h1]
        ring
      rw [h3]
      exact dvd_add hdvd h2
    -- the weight
    have hW : ∑ k ∈ range h, (e' k : ℚ) * r k = ∑ k ∈ range h, (e k : ℚ) * r k - b i' := by
      rw [key (R := ℚ) r]
      linarith
    by_cases h2' : 2 ≤ ∑ k ∈ range h, e' k
    · have h1 := ih _ hlt e' rfl h2' hdvd'
      have h3 := hb i' hi'
      linarith
    · -- one entry is left, at `i'`, and `i' = j`
      have hi'pos : 1 ≤ e' i' := by
        rw [he']
        simp
      have hsplit := Finset.add_sum_erase (range h) e' (Finset.mem_range.mpr hi')
      have herase : ∑ k ∈ (range h).erase i', e' k = 0 := by omega
      have hone : e' i' = 1 := by omega
      have hzero : ∀ k ∈ range h, k ≠ i' → e' k = 0 := fun k hk hne ↦
        (Finset.sum_eq_zero_iff.mp herase) k (Finset.mem_erase.mpr ⟨hne, hk⟩)
      have hN' : ∑ k ∈ range h, (e' k : ℤ) * (p : ℤ) ^ k = (p : ℤ) ^ i' := by
        rw [Finset.sum_eq_single i' (fun k hk hne ↦ by rw [hzero k hk hne]; simp)
          (fun hnot ↦ absurd (Finset.mem_range.mpr hi') hnot), hone]
        simp
      have hW' : ∑ k ∈ range h, (e' k : ℚ) * r k = r i' := by
        rw [Finset.sum_eq_single i' (fun k hk hne ↦ by rw [hzero k hk hne]; simp)
          (fun hnot ↦ absurd (Finset.mem_range.mpr hi') hnot), hone]
        simp
      rw [hN'] at hdvd'
      have hij : i' = j := eq_of_dvd_pow_sub_pow hp hi' hj hdvd'
      rw [hW', hij, hbj] at hW
      linarith

/-- The radii of a marking `b` of the indices below `h`, read cyclically:
`radius p h b i = (∑ a < h, p ^ (h - 1 - a) · b (i + a + 1)) / (p ^ h - 1)`, which is `∑ a ≥ 1, b (i + a) / p ^ a`. -/
noncomputable def radius (p h : ℕ) (b : ℕ → ℚ) (i : ℕ) : ℚ :=
  (∑ a ∈ range h, (p : ℚ) ^ (h - 1 - a) * b ((i + a + 1) % h)) / ((p : ℚ) ^ h - 1)

/-- The radii satisfy the recursion of the carry: `p · r i = r (i + 1) + b (i + 1)`. -/
theorem mul_radius (hp : 2 ≤ p) {h : ℕ} (hh : 0 < h) (b : ℕ → ℚ) (i : ℕ) :
    (p : ℚ) * radius p h b i = radius p h b ((i + 1) % h) + b ((i + 1) % h) := by
  obtain ⟨m, rfl⟩ : ∃ m, h = m + 1 := ⟨h - 1, by omega⟩
  have hden : ((p : ℚ) ^ (m + 1) - 1) ≠ 0 := by
    have h1 : (1 : ℚ) < (p : ℚ) ^ (m + 1) := one_lt_pow₀ (by exact_mod_cast hp) (by omega)
    exact ne_of_gt (by linarith)
  have hnum : (p : ℚ) * ∑ a ∈ range (m + 1), (p : ℚ) ^ (m + 1 - 1 - a) * b ((i + a + 1) % (m + 1)) =
      ∑ a ∈ range (m + 1),
          (p : ℚ) ^ (m + 1 - 1 - a) * b (((i + 1) % (m + 1) + a + 1) % (m + 1)) +
        ((p : ℚ) ^ (m + 1) - 1) * b ((i + 1) % (m + 1)) := by
    have hterm : ∀ a ∈ range m,
        (p : ℚ) * ((p : ℚ) ^ (m + 1 - 1 - (a + 1)) * b ((i + (a + 1) + 1) % (m + 1))) =
          (p : ℚ) ^ (m + 1 - 1 - a) * b (((i + 1) % (m + 1) + a + 1) % (m + 1)) := by
      intro a ha
      have ha' : a < m := Finset.mem_range.mp ha
      have e1 : m + 1 - 1 - a = (m + 1 - 1 - (a + 1)) + 1 := by omega
      have e2 : ((i + 1) % (m + 1) + a + 1) % (m + 1) = (i + (a + 1) + 1) % (m + 1) := by
        rw [add_assoc, Nat.mod_add_mod]
        congr 1
        omega
      rw [e1, e2, pow_succ]
      ring
    have hlast : ((i + 1) % (m + 1) + m + 1) % (m + 1) = (i + 1) % (m + 1) := by
      rw [add_assoc, Nat.add_mod_right, Nat.mod_mod]
    have e3 : m + 1 - 1 - m = 0 := by omega
    have e4 : m + 1 - 1 - 0 = m := by omega
    rw [Finset.sum_range_succ', Finset.sum_range_succ, mul_add, Finset.mul_sum,
      Finset.sum_congr rfl hterm, hlast, e3, e4, pow_zero, pow_succ]
    simp only [add_zero]
    ring
  rw [radius, radius, mul_div_assoc', hnum, add_div, mul_div_cancel_left₀ _ hden]

/-- **The weight lemma for the radii of a marking.** Let `b ≥ 0` on the indices below `h` and `b j = 1`. An
exponent vector with at least two entries and the character of the single index `j` has weight at least
`radius p h b j + 1`. -/
theorem add_one_le_weight_radius (hp : 2 ≤ p) {h : ℕ} (hh : 0 < h) (b : ℕ → ℚ)
    (hb : ∀ i < h, 0 ≤ b i) {j : ℕ} (hj : j < h) (hbj : b j = 1) (e : ℕ → ℕ)
    (h2 : 2 ≤ ∑ i ∈ range h, e i)
    (hdvd : ((p : ℤ) ^ h - 1) ∣ (∑ i ∈ range h, (e i : ℤ) * (p : ℤ) ^ i) - (p : ℤ) ^ j) :
    radius p h b j + 1 ≤ ∑ i ∈ range h, (e i : ℚ) * radius p h b i :=
  add_one_le_weight hp hh (radius p h b) b (fun i _ ↦ mul_radius hp hh b i) hb hj hbj _ e rfl h2 hdvd

/-- The radius depends on the index modulo `h`. -/
theorem radius_mod (h : ℕ) (b : ℕ → ℚ) (i : ℕ) : radius p h b (i % h) = radius p h b i := by
  simp only [radius, add_assoc, Nat.mod_add_mod]

/-- `E` steps of the recursion: `p ^ E · r i = r (i + E) + ∑ e < E, p ^ (E - 1 - e) · b (i + e + 1)`. -/
theorem pow_mul_radius (hp : 2 ≤ p) {h : ℕ} (hh : 0 < h) (b : ℕ → ℚ) (i : ℕ) :
    ∀ E : ℕ, (p : ℚ) ^ E * radius p h b i =
      radius p h b ((i + E) % h) + ∑ e ∈ range E, (p : ℚ) ^ (E - 1 - e) * b ((i + e + 1) % h) := by
  intro E
  induction E with
  | zero => simp [radius_mod]
  | succ E ih =>
    have hstep := mul_radius hp hh b ((i + E) % h)
    have hidx : ((i + E) % h + 1) % h = (i + E + 1) % h := Nat.mod_add_mod _ _ _
    rw [hidx] at hstep
    have hidx' : (i + (E + 1)) % h = (i + E + 1) % h := rfl
    have hsum : (p : ℚ) * ∑ e ∈ range E, (p : ℚ) ^ (E - 1 - e) * b ((i + e + 1) % h) =
        ∑ e ∈ range E, (p : ℚ) ^ (E + 1 - 1 - e) * b ((i + e + 1) % h) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      have he' : e < E := Finset.mem_range.mp he
      have e1 : E + 1 - 1 - e = (E - 1 - e) + 1 := by omega
      rw [e1, pow_succ]
      ring
    have e2 : E + 1 - 1 - E = 0 := by omega
    rw [Finset.sum_range_succ, ← hsum, pow_succ, e2, pow_zero, one_mul, hidx']
    linear_combination (p : ℚ) * ih + hstep

/-- If the next `a` indices after `i` are unmarked, then `p ^ a · r i = r (i + a)`. -/
private theorem pow_mul_radius_of_unmarked (hp : 2 ≤ p) {h : ℕ} (hh : 0 < h) (b : ℕ → ℚ) (i a : ℕ)
    (hun : ∀ e < a, b ((i + e + 1) % h) = 0) :
    (p : ℚ) ^ a * radius p h b i = radius p h b ((i + a) % h) := by
  rw [pow_mul_radius hp hh b i a, Finset.sum_eq_zero, add_zero]
  intro e he
  rw [hun e (Finset.mem_range.mp he), mul_zero]

/-- **Conjugate indices.** If the shift by `c` exchanges marked and unmarked indices, then
`r (i + c) + r i = 1 / (p - 1)`. -/
theorem radius_shift_add_radius (hp : 2 ≤ p) {h : ℕ} (hh : 0 < h) (b : ℕ → ℚ) (c : ℕ)
    (hbc : ∀ k, b ((k + c) % h) = 1 - b (k % h)) (i : ℕ) :
    radius p h b (i + c) + radius p h b i = 1 / ((p : ℚ) - 1) := by
  have hp1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast hp
  have hpne : (p : ℚ) ≠ 1 := ne_of_gt hp1
  have hden : ((p : ℚ) ^ h - 1) ≠ 0 := by
    have h1 : (1 : ℚ) < (p : ℚ) ^ h := one_lt_pow₀ hp1 (by omega)
    exact ne_of_gt (by linarith)
  have hsum : ∑ a ∈ range h, (p : ℚ) ^ (h - 1 - a) * b ((i + c + a + 1) % h) +
      ∑ a ∈ range h, (p : ℚ) ^ (h - 1 - a) * b ((i + a + 1) % h) =
        ((p : ℚ) ^ h - 1) / ((p : ℚ) - 1) := by
    rw [← Finset.sum_add_distrib, ← geom_sum_eq hpne h,
      ← Finset.sum_range_reflect (fun k ↦ (p : ℚ) ^ k) h]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hidx : (i + c + a + 1) % h = (i + a + 1 + c) % h := by
      congr 1
      omega
    rw [hidx, hbc]
    ring
  rw [radius, radius, ← add_div, hsum, div_div, mul_comm, ← div_div, div_self hden]

/-- **The weight of a coupling.** If the shift by `c` exchanges marked and unmarked indices and the next `a`
indices after `i` are unmarked, then `p ^ a · r i + r (i + a + c) = 1 / (p - 1)`: the monomial
`x_i ^ (p ^ a) · x_{c F^a i}` has the first weight. -/
theorem pow_mul_radius_add_radius_shift (hp : 2 ≤ p) {h : ℕ} (hh : 0 < h) (b : ℕ → ℚ) (c : ℕ)
    (hbc : ∀ k, b ((k + c) % h) = 1 - b (k % h)) (i a : ℕ)
    (hun : ∀ e < a, b ((i + e + 1) % h) = 0) :
    (p : ℚ) ^ a * radius p h b i + radius p h b (i + a + c) = 1 / ((p : ℚ) - 1) := by
  rw [pow_mul_radius_of_unmarked hp hh b i a hun, radius_mod, add_comm]
  exact radius_shift_add_radius hp hh b c hbc (i + a)

/-- **The weights of the multiplier character on an inert orbit lie in `1 / (p - 1) + ℤ`.** Let the orbit have
length `2 m`, let the marks be integers exchanged with their complements by the shift by `m`
(`b (k + m) = 1 - b k`), and let `e` have the multiplier character: `∑ e i · p ^ i = (p ^ m + 1) · (1 + (p - 1) · k)`
for an integer `k`. Then the weight `∑ e i · r i` differs from `1 / (p - 1)` by an integer. -/
theorem exists_int_weight_eq (hp : 2 ≤ p) {m : ℕ} (hm : 0 < m) (b : ℕ → ℚ) (bZ : ℕ → ℤ)
    (hbZ : ∀ k, b k = (bZ k : ℚ))
    (hbc : ∀ k, b ((k + m) % (2 * m)) = 1 - b (k % (2 * m))) (e : ℕ → ℕ) (k : ℤ)
    (hN : ∑ i ∈ range (2 * m), (e i : ℤ) * (p : ℤ) ^ i = ((p : ℤ) ^ m + 1) * (1 + ((p : ℤ) - 1) * k)) :
    ∃ z : ℤ, ∑ i ∈ range (2 * m), (e i : ℚ) * radius p (2 * m) b i = 1 / ((p : ℚ) - 1) + z := by
  have hh : 0 < 2 * m := by omega
  have hp1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast hp
  have hu : 1 / ((p : ℚ) - 1) * ((p : ℚ) - 1) = 1 := div_mul_cancel₀ 1 (ne_of_gt (by linarith))
  -- every radius in terms of the radius at `0`
  have hr : ∀ i, radius p (2 * m) b i = (p : ℚ) ^ i * radius p (2 * m) b 0 -
      ∑ a ∈ range i, (p : ℚ) ^ (i - 1 - a) * (bZ ((a + 1) % (2 * m)) : ℚ) := by
    intro i
    have h1 := pow_mul_radius hp hh b 0 i
    simp only [zero_add, radius_mod, hbZ] at h1
    linarith
  -- the conjugate of the index `0`
  have hpair := radius_shift_add_radius hp hh b m hbc 0
  rw [zero_add, hr m] at hpair
  have hA : radius p (2 * m) b 0 * ((p : ℚ) ^ m + 1) = 1 / ((p : ℚ) - 1) +
      ∑ a ∈ range m, (p : ℚ) ^ (m - 1 - a) * (bZ ((a + 1) % (2 * m)) : ℚ) := by linarith
  -- the weight
  have hNQ : ∑ i ∈ range (2 * m), (e i : ℚ) * (p : ℚ) ^ i =
      ((p : ℚ) ^ m + 1) * (1 + ((p : ℚ) - 1) * k) := by
    have h1 := congrArg (Int.cast : ℤ → ℚ) hN
    push_cast at h1
    exact h1
  have hterm : ∀ i ∈ range (2 * m), (e i : ℚ) * radius p (2 * m) b i =
      radius p (2 * m) b 0 * ((e i : ℚ) * (p : ℚ) ^ i) -
        (e i : ℚ) * ∑ a ∈ range i, (p : ℚ) ^ (i - 1 - a) * (bZ ((a + 1) % (2 * m)) : ℚ) := by
    intro i _
    rw [hr i]
    ring
  have hW : ∑ i ∈ range (2 * m), (e i : ℚ) * radius p (2 * m) b i =
      radius p (2 * m) b 0 * (((p : ℚ) ^ m + 1) * (1 + ((p : ℚ) - 1) * k)) -
        ∑ i ∈ range (2 * m),
          (e i : ℚ) * ∑ a ∈ range i, (p : ℚ) ^ (i - 1 - a) * (bZ ((a + 1) % (2 * m)) : ℚ) := by
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, hNQ]
  refine ⟨k + (∑ a ∈ range m, (p : ℤ) ^ (m - 1 - a) * bZ ((a + 1) % (2 * m))) *
      (1 + ((p : ℤ) - 1) * k) -
    ∑ i ∈ range (2 * m), (e i : ℤ) * ∑ a ∈ range i, (p : ℤ) ^ (i - 1 - a) * bZ ((a + 1) % (2 * m)), ?_⟩
  rw [hW]
  push_cast
  linear_combination (1 + ((p : ℚ) - 1) * (k : ℚ)) * hA + (k : ℚ) * hu

/-- **A split pair.** The radii of a marking and of the complementary marking add up to `1 / (p - 1)`. -/
theorem radius_add_radius_compl (hp : 2 ≤ p) {h : ℕ} (hh : 0 < h) (b : ℕ → ℚ) (i : ℕ) :
    radius p h b i + radius p h (fun k ↦ 1 - b k) i = 1 / ((p : ℚ) - 1) := by
  have hp1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast hp
  have hpne : (p : ℚ) ≠ 1 := ne_of_gt hp1
  have hden : ((p : ℚ) ^ h - 1) ≠ 0 := by
    have h1 : (1 : ℚ) < (p : ℚ) ^ h := one_lt_pow₀ hp1 (by omega)
    exact ne_of_gt (by linarith)
  have hsum : ∑ a ∈ range h, (p : ℚ) ^ (h - 1 - a) * b ((i + a + 1) % h) +
      ∑ a ∈ range h, (p : ℚ) ^ (h - 1 - a) * (1 - b ((i + a + 1) % h)) =
        ((p : ℚ) ^ h - 1) / ((p : ℚ) - 1) := by
    rw [← Finset.sum_add_distrib, ← geom_sum_eq hpne h,
      ← Finset.sum_range_reflect (fun k ↦ (p : ℚ) ^ k) h]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    ring
  simp only [radius]
  rw [← add_div, hsum, div_div, mul_comm, ← div_div, div_self hden]

/-- **The weights of the multiplier character on a split pair lie in `1 / (p - 1) + ℤ`.** Two orbits of length
`h` with complementary integer marks; exponents `e` on the first and `e'` on the second with
`∑ e i · p ^ i - ∑ e' i · p ^ i = (p ^ h - 1) · k` and `∑ e' i · p ^ i = 1 + (p - 1) · l` (the character of the
multiplier on the pairs `(x, y)` with `x y ∈ 𝔽_p^×`). Then the weight differs from `1 / (p - 1)` by an integer. -/
theorem exists_int_weight_eq_split (hp : 2 ≤ p) {h : ℕ} (hh : 0 < h) (b : ℕ → ℚ) (bZ : ℕ → ℤ)
    (hbZ : ∀ k, b k = (bZ k : ℚ)) (e e' : ℕ → ℕ) (k l : ℤ)
    (hN : ∑ i ∈ range h, (e i : ℤ) * (p : ℤ) ^ i - ∑ i ∈ range h, (e' i : ℤ) * (p : ℤ) ^ i =
      ((p : ℤ) ^ h - 1) * k)
    (hN' : ∑ i ∈ range h, (e' i : ℤ) * (p : ℤ) ^ i = 1 + ((p : ℤ) - 1) * l) :
    ∃ z : ℤ, ∑ i ∈ range h, (e i : ℚ) * radius p h b i +
      ∑ i ∈ range h, (e' i : ℚ) * radius p h (fun k ↦ 1 - b k) i = 1 / ((p : ℚ) - 1) + z := by
  have hp1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast hp
  have hu : 1 / ((p : ℚ) - 1) * ((p : ℚ) - 1) = 1 := div_mul_cancel₀ 1 (ne_of_gt (by linarith))
  have hr : ∀ i, radius p h b i = (p : ℚ) ^ i * radius p h b 0 -
      ∑ a ∈ range i, (p : ℚ) ^ (i - 1 - a) * (bZ ((a + 1) % h) : ℚ) := by
    intro i
    have h1 := pow_mul_radius hp hh b 0 i
    simp only [zero_add, radius_mod, hbZ] at h1
    linarith
  have hr' : ∀ i, radius p h (fun k ↦ 1 - b k) i =
      (p : ℚ) ^ i * radius p h (fun k ↦ 1 - b k) 0 -
        ∑ a ∈ range i, (p : ℚ) ^ (i - 1 - a) * ((1 - bZ ((a + 1) % h) : ℤ) : ℚ) := by
    intro i
    have h1 := pow_mul_radius hp hh (fun k ↦ 1 - b k) 0 i
    simp only [zero_add, radius_mod] at h1
    have h2 : ∑ a ∈ range i, (p : ℚ) ^ (i - 1 - a) * (1 - b ((a + 1) % h)) =
        ∑ a ∈ range i, (p : ℚ) ^ (i - 1 - a) * ((1 - bZ ((a + 1) % h) : ℤ) : ℚ) := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp only [hbZ, Int.cast_sub, Int.cast_one]
    rw [h2] at h1
    linarith
  have hsumA := radius_add_radius_compl hp hh b 0
  -- `(p ^ h - 1) · r 0` is an integer
  have hAh : ((p : ℚ) ^ h - 1) * radius p h b 0 =
      ∑ a ∈ range h, (p : ℚ) ^ (h - 1 - a) * (bZ ((a + 1) % h) : ℚ) := by
    have h1 := hr h
    have h2 : radius p h b h = radius p h b 0 := by
      rw [← radius_mod h b h, Nat.mod_self]
    rw [h2] at h1
    linarith
  have hNQ : ∑ i ∈ range h, (e i : ℚ) * (p : ℚ) ^ i - ∑ i ∈ range h, (e' i : ℚ) * (p : ℚ) ^ i =
      ((p : ℚ) ^ h - 1) * k := by
    have h1 := congrArg (Int.cast : ℤ → ℚ) hN
    push_cast at h1
    exact h1
  have hNQ' : ∑ i ∈ range h, (e' i : ℚ) * (p : ℚ) ^ i = 1 + ((p : ℚ) - 1) * l := by
    have h1 := congrArg (Int.cast : ℤ → ℚ) hN'
    push_cast at h1
    exact h1
  have hW : ∑ i ∈ range h, (e i : ℚ) * radius p h b i =
      radius p h b 0 * ∑ i ∈ range h, (e i : ℚ) * (p : ℚ) ^ i -
        ∑ i ∈ range h, (e i : ℚ) * ∑ a ∈ range i, (p : ℚ) ^ (i - 1 - a) * (bZ ((a + 1) % h) : ℚ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hr i]
    ring
  have hW' : ∑ i ∈ range h, (e' i : ℚ) * radius p h (fun k ↦ 1 - b k) i =
      radius p h (fun k ↦ 1 - b k) 0 * ∑ i ∈ range h, (e' i : ℚ) * (p : ℚ) ^ i -
        ∑ i ∈ range h,
          (e' i : ℚ) * ∑ a ∈ range i, (p : ℚ) ^ (i - 1 - a) * ((1 - bZ ((a + 1) % h) : ℤ) : ℚ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hr' i]
    ring
  refine ⟨(∑ a ∈ range h, (p : ℤ) ^ (h - 1 - a) * bZ ((a + 1) % h)) * k + l -
      ∑ i ∈ range h, (e i : ℤ) * ∑ a ∈ range i, (p : ℤ) ^ (i - 1 - a) * bZ ((a + 1) % h) -
      ∑ i ∈ range h, (e' i : ℤ) * ∑ a ∈ range i, (p : ℤ) ^ (i - 1 - a) * (1 - bZ ((a + 1) % h)), ?_⟩
  rw [hW, hW']
  push_cast
  linear_combination radius p h b 0 * hNQ +
    (∑ i ∈ range h, (e' i : ℚ) * (p : ℚ) ^ i) * hsumA + (k : ℚ) * hAh +
    1 / ((p : ℚ) - 1) * hNQ' + (l : ℚ) * hu

/-- **The weight of a coupling on a split pair.** If the next `a` indices after `i` are unmarked on the first
orbit, then `p ^ a · r i + r' (i + a) = 1 / (p - 1)`, `r'` the radii of the complementary marking. -/
theorem pow_mul_radius_add_radius_compl (hp : 2 ≤ p) {h : ℕ} (hh : 0 < h) (b : ℕ → ℚ) (i a : ℕ)
    (hun : ∀ e < a, b ((i + e + 1) % h) = 0) :
    (p : ℚ) ^ a * radius p h b i + radius p h (fun k ↦ 1 - b k) (i + a) = 1 / ((p : ℚ) - 1) := by
  rw [pow_mul_radius_of_unmarked hp hh b i a hun, radius_mod]
  exact radius_add_radius_compl hp hh b (i + a)

/-- The radii of a non-negative marking are non-negative. -/
theorem radius_nonneg (hp : 2 ≤ p) (h : ℕ) (b : ℕ → ℚ) (hb : ∀ k, 0 ≤ b k) (i : ℕ) :
    0 ≤ radius p h b i := by
  have hp1 : (1 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (by omega : 1 ≤ p)
  refine div_nonneg (Finset.sum_nonneg fun a _ ↦ mul_nonneg (pow_nonneg (by linarith) _) (hb _)) ?_
  linarith [one_le_pow₀ hp1 (n := h)]

/-- **The first radius on an inert orbit.** For `p ≥ 3`, integer marks `b ≥ 0` exchanged with their complements
by the shift by `m`, and an exponent vector with the multiplier character, the weight is at least `1 / (p - 1)`. -/
theorem inv_le_weight (hp : 3 ≤ p) {m : ℕ} (hm : 0 < m) (b : ℕ → ℚ) (bZ : ℕ → ℤ)
    (hbZ : ∀ k, b k = (bZ k : ℚ)) (hb : ∀ k, 0 ≤ b k)
    (hbc : ∀ k, b ((k + m) % (2 * m)) = 1 - b (k % (2 * m))) (e : ℕ → ℕ) (k : ℤ)
    (hN : ∑ i ∈ range (2 * m), (e i : ℤ) * (p : ℤ) ^ i = ((p : ℤ) ^ m + 1) * (1 + ((p : ℤ) - 1) * k)) :
    1 / ((p : ℚ) - 1) ≤ ∑ i ∈ range (2 * m), (e i : ℚ) * radius p (2 * m) b i := by
  obtain ⟨z, hz⟩ := exists_int_weight_eq (by omega) hm b bZ hbZ hbc e k hN
  have hW : 0 ≤ ∑ i ∈ range (2 * m), (e i : ℚ) * radius p (2 * m) b i :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (radius_nonneg (by omega) _ b hb i)
  have hp3 : (3 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
  have hlt : 1 / ((p : ℚ) - 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hz0 : 0 ≤ z := by
    by_contra hneg
    have h1 : (z : ℚ) ≤ -1 := by exact_mod_cast (by omega : z ≤ -1)
    linarith
  have hz0' : (0 : ℚ) ≤ (z : ℚ) := by exact_mod_cast hz0
  linarith

/-- **The first radius on a split pair.** For `p ≥ 3`, complementary integer marks with values in `[0, 1]` and
exponents with the multiplier character, the weight is at least `1 / (p - 1)`. -/
theorem inv_le_weight_split (hp : 3 ≤ p) {h : ℕ} (hh : 0 < h) (b : ℕ → ℚ) (bZ : ℕ → ℤ)
    (hbZ : ∀ k, b k = (bZ k : ℚ)) (hb : ∀ k, 0 ≤ b k) (hb1 : ∀ k, b k ≤ 1) (e e' : ℕ → ℕ) (k l : ℤ)
    (hN : ∑ i ∈ range h, (e i : ℤ) * (p : ℤ) ^ i - ∑ i ∈ range h, (e' i : ℤ) * (p : ℤ) ^ i =
      ((p : ℤ) ^ h - 1) * k)
    (hN' : ∑ i ∈ range h, (e' i : ℤ) * (p : ℤ) ^ i = 1 + ((p : ℤ) - 1) * l) :
    1 / ((p : ℚ) - 1) ≤ ∑ i ∈ range h, (e i : ℚ) * radius p h b i +
      ∑ i ∈ range h, (e' i : ℚ) * radius p h (fun k ↦ 1 - b k) i := by
  obtain ⟨z, hz⟩ := exists_int_weight_eq_split (by omega) hh b bZ hbZ e e' k l hN hN'
  have hW : 0 ≤ ∑ i ∈ range h, (e i : ℚ) * radius p h b i :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (radius_nonneg (by omega) _ b hb i)
  have hW' : 0 ≤ ∑ i ∈ range h, (e' i : ℚ) * radius p h (fun k ↦ 1 - b k) i :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _)
      (radius_nonneg (by omega) _ _ (fun k ↦ by linarith [hb1 k]) i)
  have hp3 : (3 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
  have hlt : 1 / ((p : ℚ) - 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hz0 : 0 ≤ z := by
    by_contra hneg
    have h1 : (z : ℚ) ≤ -1 := by exact_mod_cast (by omega : z ≤ -1)
    linarith
  have hz0' : (0 : ℚ) ≤ (z : ℚ) := by exact_mod_cast hz0
  linarith

end New.CarryWeight
