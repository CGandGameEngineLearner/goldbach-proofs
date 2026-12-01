import Lib.General.NumberTheory.CarryWeightSplit

/-!
# The weights of the multiplier character over all the places above `p`

The local torus at `p` is the group of tuples `(x_v)` of Teichmüller elements, one for each place `v` of the
totally real field above `p`, with the same norm `r ∈ 𝔽_pˣ` at every place; the multiplier character is
`(x_v) ↦ r`. A monomial in the marked coordinates has this character exactly when

* at an inert place (orbit of length `2 m`), its value is `(p ^ m + 1) · c`;
* at a split place (two orbits of length `h`), its values satisfy `N - N' = (p ^ h - 1) · k`;
* `∑ c + ∑ N' ≡ 1` modulo `p - 1`.

* `New.CarryWeight.exists_int_weight_eq_mul`, `New.CarryWeight.exists_int_weight_eq_split_mul`: the weight of the
  part at an inert place lies in `c / (p - 1) + ℤ`, at a split place in `N' / (p - 1) + ℤ`.
* `New.CarryWeight.one_le_weight_of_dvd`: a non-zero vector on the marks of one orbit with value divisible by
  `p ^ h - 1` has weight at least `1`.
* `New.CarryWeight.eq_pure_of_weight_eq_one`: such a vector of weight exactly `1` is `(p ^ h - 1) · [i]` on an
  orbit whose only mark is `i`.
* `New.CarryWeight.family_single`: every `p ≥ 2`, local conditions only: a monomial other than `1` has total
  weight at least `1 / (p - 1)`, and weight `1 / (p - 1)` only if it lives at one place.
* `New.CarryWeight.weight_family`: for `p ≥ 3`, a monomial with the multiplier character has total weight
  `1 / (p - 1) + Z` with an integer `Z ≥ 0`; and if `Z = 0`, the monomial lives at one place, where its weight is
  `1 / (p - 1)` (so it is a coupling, by `eq_coupling_of_weight_eq` or `eq_coupling_of_weight_eq_split`).
  In particular every monomial of the multiplier character that is not a coupling has weight at least
  `1 / (p - 1) + 1`.
-/

open Finset

namespace New.CarryWeight

variable {p : ℕ}

/-- On an inert orbit of length `2 m`, with integer marks exchanged with their complements by the shift by `m`,
an exponent vector of value `(p ^ m + 1) · c` has weight in `c / (p - 1) + ℤ`. -/
private theorem exists_int_weight_eq_mul (hp : 2 ≤ p) {m : ℕ} (hm : 0 < m) (b : ℕ → ℚ) (bZ : ℕ → ℤ)
    (hbZ : ∀ k, b k = (bZ k : ℚ))
    (hbc : ∀ k, b ((k + m) % (2 * m)) = 1 - b (k % (2 * m))) (e : ℕ → ℕ) (c : ℤ)
    (hN : ∑ i ∈ range (2 * m), (e i : ℤ) * (p : ℤ) ^ i = ((p : ℤ) ^ m + 1) * c) :
    ∃ z : ℤ, ∑ i ∈ range (2 * m), (e i : ℚ) * radius p (2 * m) b i = (c : ℚ) / ((p : ℚ) - 1) + z := by
  have hh : 0 < 2 * m := by omega
  have hr : ∀ i, radius p (2 * m) b i = (p : ℚ) ^ i * radius p (2 * m) b 0 -
      ∑ a ∈ range i, (p : ℚ) ^ (i - 1 - a) * (bZ ((a + 1) % (2 * m)) : ℚ) := by
    intro i
    have h1 := pow_mul_radius hp hh b 0 i
    simp only [zero_add, radius_mod, hbZ] at h1
    linarith
  have hpair := radius_shift_add_radius hp hh b m hbc 0
  rw [zero_add, hr m] at hpair
  have hA : radius p (2 * m) b 0 * ((p : ℚ) ^ m + 1) = 1 / ((p : ℚ) - 1) +
      ∑ a ∈ range m, (p : ℚ) ^ (m - 1 - a) * (bZ ((a + 1) % (2 * m)) : ℚ) := by linarith
  have hNQ : ∑ i ∈ range (2 * m), (e i : ℚ) * (p : ℚ) ^ i = ((p : ℚ) ^ m + 1) * c := by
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
      radius p (2 * m) b 0 * (((p : ℚ) ^ m + 1) * c) -
        ∑ i ∈ range (2 * m),
          (e i : ℚ) * ∑ a ∈ range i, (p : ℚ) ^ (i - 1 - a) * (bZ ((a + 1) % (2 * m)) : ℚ) := by
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, hNQ]
  refine ⟨(∑ a ∈ range m, (p : ℤ) ^ (m - 1 - a) * bZ ((a + 1) % (2 * m))) * c -
    ∑ i ∈ range (2 * m), (e i : ℤ) * ∑ a ∈ range i, (p : ℤ) ^ (i - 1 - a) * bZ ((a + 1) % (2 * m)), ?_⟩
  rw [hW]
  push_cast
  linear_combination (c : ℚ) * hA

/-- On a split pair, exponent vectors with `N - N' = (p ^ h - 1) · k` have weight in `N' / (p - 1) + ℤ`. -/
private theorem exists_int_weight_eq_split_mul (hp : 2 ≤ p) {h : ℕ} (hh : 0 < h) (b : ℕ → ℚ) (bZ : ℕ → ℤ)
    (hbZ : ∀ k, b k = (bZ k : ℚ)) (e e' : ℕ → ℕ) (k : ℤ)
    (hN : ∑ i ∈ range h, (e i : ℤ) * (p : ℤ) ^ i - ∑ i ∈ range h, (e' i : ℤ) * (p : ℤ) ^ i =
      ((p : ℤ) ^ h - 1) * k) :
    ∃ z : ℤ, ∑ i ∈ range h, (e i : ℚ) * radius p h b i +
      ∑ i ∈ range h, (e' i : ℚ) * radius p h (fun k ↦ 1 - b k) i =
        (∑ i ∈ range h, (e' i : ℚ) * (p : ℚ) ^ i) / ((p : ℚ) - 1) + z := by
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
  refine ⟨(∑ a ∈ range h, (p : ℤ) ^ (h - 1 - a) * bZ ((a + 1) % h)) * k -
      ∑ i ∈ range h, (e i : ℤ) * ∑ a ∈ range i, (p : ℤ) ^ (i - 1 - a) * bZ ((a + 1) % h) -
      ∑ i ∈ range h, (e' i : ℤ) * ∑ a ∈ range i, (p : ℤ) ^ (i - 1 - a) * (1 - bZ ((a + 1) % h)), ?_⟩
  rw [hW, hW']
  push_cast
  linear_combination radius p h b 0 * hNQ +
    (∑ i ∈ range h, (e' i : ℚ) * (p : ℚ) ^ i) * hsumA + (k : ℚ) * hAh

private theorem eq_zero_of_sum_eq_zero (hp : 2 ≤ p) {h : ℕ} (e : ℕ → ℕ)
    (h0 : ∑ i ∈ range h, (e i : ℤ) * (p : ℤ) ^ i = 0) {i : ℕ} (hi : i < h) : e i = 0 := by
  have hz := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    mul_nonneg (Int.natCast_nonneg (e i)) (pow_nonneg (Int.natCast_nonneg p) i)).mp h0 i
      (Finset.mem_range.mpr hi)
  have h2 : ((p : ℤ) ^ i) ≠ 0 := pow_ne_zero _ (by exact_mod_cast (by omega : p ≠ 0))
  have h3 : (e i : ℤ) = 0 := (mul_eq_zero.mp hz).resolve_right h2
  exact_mod_cast h3

theorem weight_eq_zero_of_sum_eq_zero (hp : 2 ≤ p) {h : ℕ} (b : ℕ → ℚ) (e : ℕ → ℕ)
    (h0 : ∑ i ∈ range h, (e i : ℤ) * (p : ℤ) ^ i = 0) :
    ∑ i ∈ range h, (e i : ℚ) * radius p h b i = 0 :=
  Finset.sum_eq_zero fun i hi ↦ by
    rw [eq_zero_of_sum_eq_zero hp e h0 (Finset.mem_range.mp hi), Nat.cast_zero, zero_mul]

private theorem weight_nonneg (hp : 2 ≤ p) (h : ℕ) (b : ℕ → ℚ) (hb : ∀ k, 0 ≤ b k) (e : ℕ → ℕ) :
    0 ≤ ∑ i ∈ range h, (e i : ℚ) * radius p h b i :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (radius_nonneg hp h b hb i)

/-- A non-zero vector on the marks of one orbit whose value is divisible by `p ^ h - 1` has weight at least
`1`. -/
theorem one_le_weight_of_dvd (hp : 2 ≤ p) {h : ℕ} (hh : 0 < h) (b : ℕ → ℚ) (bZ : ℕ → ℤ)
    (hbZ : ∀ k, b k = (bZ k : ℚ)) (hb : ∀ k, bZ k = 0 ∨ bZ k = 1) (e : ℕ → ℕ)
    (hsupp : ∀ i < h, bZ i = 0 → e i = 0)
    (hd : ((p : ℤ) ^ h - 1) ∣ ∑ i ∈ range h, (e i : ℤ) * (p : ℤ) ^ i)
    (hne : ∑ i ∈ range h, (e i : ℤ) * (p : ℤ) ^ i ≠ 0) :
    1 ≤ ∑ i ∈ range h, (e i : ℚ) * radius p h b i := by
  have hP := pow_sub_one_pos hp hh
  obtain ⟨i, hi, hei⟩ := exists_ne_zero_of_sum_ne_zero e hne
  have hbi : bZ i = 1 := by
    rcases hb i with h0 | h0
    · exact absurd (hsupp i hi h0) hei
    · exact h0
  have hzero : ∀ j, cyc p h (fun _ ↦ 0) j = 0 := fun j ↦ by simp [cyc]
  have hdvd : ((p : ℤ) ^ h - 1) ∣ cyc p h e i := by
    have h1 := dvd_cyc_sub_cyc (p := p) hh e (fun _ ↦ 0)
      (by simpa using hd) i
    rwa [hzero, sub_zero] at h1
  have hge : (p : ℤ) ^ h - 1 ≤ cyc p h e i := Int.le_of_dvd (cyc_pos hp hh e hne i) hdvd
  have hw := weight_radius_eq hp hh b e
  have hb0 : ∀ k, 0 ≤ b k := fun k ↦ by
    rw [hbZ]
    rcases hb k with h0 | h0 <;> rw [h0] <;> norm_num
  have hsingle : b i * (cyc p h e i : ℚ) ≤ ∑ j ∈ range h, b j * (cyc p h e j : ℚ) :=
    Finset.single_le_sum (f := fun j ↦ b j * (cyc p h e j : ℚ))
      (fun j _ ↦ mul_nonneg (hb0 j) (by exact_mod_cast cyc_nonneg h e j)) (Finset.mem_range.mpr hi)
  have hbi' : b i = 1 := by rw [hbZ, hbi]; norm_num
  rw [hbi', one_mul] at hsingle
  have hgeq : ((p : ℚ) ^ h - 1) ≤ (cyc p h e i : ℚ) := by exact_mod_cast hge
  have hPq : (0 : ℚ) < (p : ℚ) ^ h - 1 := by exact_mod_cast hP
  by_contra hlt
  have h1 : ((p : ℚ) ^ h - 1) * ∑ i ∈ range h, (e i : ℚ) * radius p h b i < ((p : ℚ) ^ h - 1) * 1 :=
    mul_lt_mul_of_pos_left (not_le.mp hlt) hPq
  linarith

/-- Among non-negative numbers that are either `0` or at least `t > 0`, with sum `t`, exactly one is not `0`. -/
private theorem exists_unique_active {α : Type*} [Fintype α] (w : α → ℚ) (act : α → Prop) {t : ℚ}
    (ht : 0 < t) (hw0 : ∀ a, 0 ≤ w a) (hact : ∀ a, act a → t ≤ w a) (hin : ∀ a, ¬ act a → w a = 0)
    (hsum : ∑ a, w a = t) : ∃ a0, act a0 ∧ w a0 = t ∧ ∀ a, a ≠ a0 → ¬ act a := by
  classical
  have hex : ∃ a0, act a0 := by
    by_contra hc
    have h1 : ∀ a ∈ (Finset.univ : Finset α), w a = 0 := fun a _ ↦ hin a fun ha ↦ hc ⟨a, ha⟩
    rw [Finset.sum_eq_zero h1] at hsum
    linarith
  obtain ⟨a0, ha0⟩ := hex
  have h1 := Finset.add_sum_erase Finset.univ w (Finset.mem_univ a0)
  have h2 : 0 ≤ ∑ a ∈ (Finset.univ : Finset α).erase a0, w a := Finset.sum_nonneg fun a _ ↦ hw0 a
  have h3 := hact a0 ha0
  have h4 : ∑ a ∈ (Finset.univ : Finset α).erase a0, w a = 0 := by linarith
  refine ⟨a0, ha0, by linarith, fun a hne ha ↦ ?_⟩
  have h5 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ hw0 a).mp h4 a
    (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ a⟩)
  have h6 := hact a ha
  linarith

/-- **The pure monomial.** A non-zero vector on the marks of one orbit whose value is divisible by `p ^ h - 1` and
whose weight is `1`: the orbit has exactly one mark `i` and the vector is `(p ^ h - 1) · [i]`. (For `p = 2` this
is the one first-weight monomial on a split pair that is not a coupling.) -/
theorem eq_pure_of_weight_eq_one (hp : 2 ≤ p) {h : ℕ} (hh : 0 < h) (b : ℕ → ℚ) (bZ : ℕ → ℤ)
    (hbZ : ∀ k, b k = (bZ k : ℚ)) (hb : ∀ k, bZ k = 0 ∨ bZ k = 1) (e : ℕ → ℕ)
    (hsupp : ∀ i < h, bZ i = 0 → e i = 0)
    (hd : ((p : ℤ) ^ h - 1) ∣ ∑ i ∈ range h, (e i : ℤ) * (p : ℤ) ^ i)
    (hne : ∑ i ∈ range h, (e i : ℤ) * (p : ℤ) ^ i ≠ 0)
    (hW : ∑ i ∈ range h, (e i : ℚ) * radius p h b i = 1) :
    ∃ i < h, bZ i = 1 ∧ (∀ j < h, j ≠ i → bZ j = 0) ∧
      ∀ j < h, e j = if j = i then p ^ h - 1 else 0 := by
  have hP := pow_sub_one_pos hp hh
  obtain ⟨i, hi, hei⟩ := exists_ne_zero_of_sum_ne_zero e hne
  have hbi : bZ i = 1 := by
    rcases hb i with h0 | h0
    · exact absurd (hsupp i hi h0) hei
    · exact h0
  have hzero : ∀ j, cyc p h (fun _ ↦ 0) j = 0 := fun j ↦ by simp [cyc]
  have hdvd : ((p : ℤ) ^ h - 1) ∣ cyc p h e i := by
    have h1 := dvd_cyc_sub_cyc (p := p) hh e (fun _ ↦ 0) (by simpa using hd) i
    rwa [hzero, sub_zero] at h1
  have hge : (p : ℤ) ^ h - 1 ≤ cyc p h e i := Int.le_of_dvd (cyc_pos hp hh e hne i) hdvd
  have hw := weight_radius_eq hp hh b e
  rw [hW, mul_one] at hw
  have hsumZ : ∑ j ∈ range h, bZ j * cyc p h e j = (p : ℤ) ^ h - 1 := by
    have h1 : ((∑ j ∈ range h, bZ j * cyc p h e j : ℤ) : ℚ) = (((p : ℤ) ^ h - 1 : ℤ) : ℚ) := by
      push_cast
      rw [hw]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hbZ]
    exact_mod_cast h1
  have hb0 : ∀ k, 0 ≤ bZ k := fun k ↦ by rcases hb k with h0 | h0 <;> omega
  have hterm : ∀ j, 0 ≤ bZ j * cyc p h e j := fun j ↦ mul_nonneg (hb0 j) (cyc_nonneg h e j)
  have h1 := Finset.add_sum_erase (range h) (fun j ↦ bZ j * cyc p h e j) (Finset.mem_range.mpr hi)
  have h2 : 0 ≤ ∑ j ∈ (range h).erase i, bZ j * cyc p h e j := Finset.sum_nonneg fun j _ ↦ hterm j
  simp only [hbi, one_mul] at h1
  have hcyc : cyc p h e i = (p : ℤ) ^ h - 1 := by linarith
  have hrest : ∑ j ∈ (range h).erase i, bZ j * cyc p h e j = 0 := by linarith
  have hunique : ∀ j < h, j ≠ i → bZ j = 0 := by
    intro j hj hji
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hterm j).mp hrest j
      (Finset.mem_erase.mpr ⟨hji, Finset.mem_range.mpr hj⟩)
    exact (mul_eq_zero.mp h3).resolve_right (cyc_pos hp hh e hne j).ne'
  have hcyci : cyc p h e i = (e i : ℤ) := by
    unfold cyc
    rw [Finset.sum_eq_single 0]
    · rw [add_zero, Nat.mod_eq_of_lt hi, pow_zero, mul_one]
    · intro a ha ha0
      have ha' : a < h := Finset.mem_range.mp ha
      have hidx : (i + a) % h < h := Nat.mod_lt _ hh
      have hne' : (i + a) % h ≠ i := by
        by_cases hlt : i + a < h
        · rw [Nat.mod_eq_of_lt hlt]
          omega
        · rw [Nat.mod_eq_sub_mod (by omega : h ≤ i + a), Nat.mod_eq_of_lt (by omega)]
          omega
      rw [hsupp _ hidx (hunique _ hidx hne'), Nat.cast_zero, zero_mul]
    · intro h0
      exact absurd (Finset.mem_range.mpr hh) h0
  refine ⟨i, hi, hbi, hunique, fun j hj ↦ ?_⟩
  by_cases hji : j = i
  · rw [hji]
    simp only [↓reduceIte]
    have h3 : ((e i : ℕ) : ℤ) = ((p ^ h - 1 : ℕ) : ℤ) := by
      rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega)), ← hcyci, hcyc]
      push_cast
      rfl
    exact_mod_cast h3
  · simp only [hji, ↓reduceIte]
    exact hsupp j hj (hunique j hj hji)

/-- **The first weight over all the places above `p`, every `p ≥ 2`.** Inert places with value divisible by
`p ^ m + 1` and split places with `N ≡ N'` modulo `p ^ h - 1` and exponents on the marks. If the monomial is not
`1`, its total weight is at least `1 / (p - 1)`; and if the total weight is `1 / (p - 1)`, all the exponents
vanish except at one place, where the weight is `1 / (p - 1)`. -/
private theorem family_single (hp : 2 ≤ p) {ι κ : Type*} [Fintype ι] [Fintype κ]
    (m : ι → ℕ) (hm : ∀ i, 0 < m i) (b : ι → ℕ → ℚ) (bZ : ι → ℕ → ℤ)
    (hbZ : ∀ i x, b i x = (bZ i x : ℚ)) (hb : ∀ i x, 0 ≤ bZ i x)
    (hbc : ∀ i x, b i ((x + m i) % (2 * m i)) = 1 - b i (x % (2 * m i)))
    (e : ι → ℕ → ℕ)
    (hN : ∀ i, ((p : ℤ) ^ m i + 1) ∣ ∑ x ∈ range (2 * m i), (e i x : ℤ) * (p : ℤ) ^ x)
    (h : κ → ℕ) (hh : ∀ j, 0 < h j) (b' : κ → ℕ → ℚ) (bZ' : κ → ℕ → ℤ)
    (hbZ' : ∀ j x, b' j x = (bZ' j x : ℚ)) (hb' : ∀ j x, bZ' j x = 0 ∨ bZ' j x = 1)
    (f f' : κ → ℕ → ℕ) (hsupp : ∀ j, ∀ x < h j, bZ' j x = 0 → f j x = 0)
    (hsupp' : ∀ j, ∀ x < h j, bZ' j x = 1 → f' j x = 0)
    (hNs : ∀ j, ((p : ℤ) ^ h j - 1) ∣ ∑ x ∈ range (h j), (f j x : ℤ) * (p : ℤ) ^ x -
      ∑ x ∈ range (h j), (f' j x : ℤ) * (p : ℤ) ^ x) :
    (((∃ i, ∑ x ∈ range (2 * m i), (e i x : ℤ) * (p : ℤ) ^ x ≠ 0) ∨
        ∃ j, ∑ x ∈ range (h j), (f j x : ℤ) * (p : ℤ) ^ x ≠ 0 ∨
          ∑ x ∈ range (h j), (f' j x : ℤ) * (p : ℤ) ^ x ≠ 0) →
      1 / ((p : ℚ) - 1) ≤
        ∑ i, ∑ x ∈ range (2 * m i), (e i x : ℚ) * radius p (2 * m i) (b i) x +
          ∑ j, (∑ x ∈ range (h j), (f j x : ℚ) * radius p (h j) (b' j) x +
            ∑ x ∈ range (h j), (f' j x : ℚ) * radius p (h j) (fun y ↦ 1 - b' j y) x)) ∧
    (∑ i, ∑ x ∈ range (2 * m i), (e i x : ℚ) * radius p (2 * m i) (b i) x +
        ∑ j, (∑ x ∈ range (h j), (f j x : ℚ) * radius p (h j) (b' j) x +
          ∑ x ∈ range (h j), (f' j x : ℚ) * radius p (h j) (fun y ↦ 1 - b' j y) x) =
        1 / ((p : ℚ) - 1) →
      (∃ i0, ∑ x ∈ range (2 * m i0), (e i0 x : ℚ) * radius p (2 * m i0) (b i0) x = 1 / ((p : ℚ) - 1) ∧
          (∀ i, i ≠ i0 → ∀ x < 2 * m i, e i x = 0) ∧ ∀ j, ∀ x < h j, f j x = 0 ∧ f' j x = 0) ∨
      (∃ j0, ∑ x ∈ range (h j0), (f j0 x : ℚ) * radius p (h j0) (b' j0) x +
            ∑ x ∈ range (h j0), (f' j0 x : ℚ) * radius p (h j0) (fun y ↦ 1 - b' j0 y) x =
              1 / ((p : ℚ) - 1) ∧
          (∀ i, ∀ x < 2 * m i, e i x = 0) ∧ ∀ j, j ≠ j0 → ∀ x < h j, f j x = 0 ∧ f' j x = 0)) := by
  classical
  have hp2 : 2 ≤ p := hp
  have hp1 : (0 : ℚ) < (p : ℚ) - 1 := by
    have : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
    linarith
  have ht : (0 : ℚ) < 1 / ((p : ℚ) - 1) := one_div_pos.mpr hp1
  have hle1 : 1 / ((p : ℚ) - 1) ≤ 1 := by
    rw [div_le_one hp1]
    have : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
    linarith
  -- names
  obtain ⟨W, hWdef⟩ : ∃ W : ι → ℚ,
      W = fun i ↦ ∑ x ∈ range (2 * m i), (e i x : ℚ) * radius p (2 * m i) (b i) x := ⟨_, rfl⟩
  obtain ⟨V, hVdef⟩ : ∃ V : κ → ℚ,
      V = fun j ↦ ∑ x ∈ range (h j), (f j x : ℚ) * radius p (h j) (b' j) x +
        ∑ x ∈ range (h j), (f' j x : ℚ) * radius p (h j) (fun y ↦ 1 - b' j y) x := ⟨_, rfl⟩
  have hb0 : ∀ i x, 0 ≤ b i x := fun i x ↦ by rw [hbZ]; exact_mod_cast hb i x
  have hb'0 : ∀ j x, 0 ≤ b' j x := fun j x ↦ by
    rw [hbZ']
    rcases hb' j x with h0 | h0 <;> rw [h0] <;> norm_num
  have hb'1 : ∀ j x, 0 ≤ 1 - b' j x := fun j x ↦ by
    rw [hbZ']
    rcases hb' j x with h0 | h0 <;> rw [h0] <;> norm_num
  -- the inert parts
  have hW0 : ∀ i, 0 ≤ W i := fun i ↦ by
    rw [hWdef]
    exact weight_nonneg hp2 _ (b i) (hb0 i) (e i)
  have hWact : ∀ i, ∑ x ∈ range (2 * m i), (e i x : ℤ) * (p : ℤ) ^ x ≠ 0 → 1 / ((p : ℚ) - 1) ≤ W i :=
    fun i hne ↦ by
      rw [hWdef]
      exact inv_le_weight_of_dvd hp2 (hm i) (b i) (bZ i) (hbZ i) (hb i) (hbc i) (e i)
        (hN i) hne
  have hWin : ∀ i, ¬ ∑ x ∈ range (2 * m i), (e i x : ℤ) * (p : ℤ) ^ x ≠ 0 → W i = 0 := fun i h0 ↦ by
    rw [hWdef]
    exact weight_eq_zero_of_sum_eq_zero hp2 (b i) (e i) (not_not.mp h0)
  -- the split parts
  have hV0 : ∀ j, 0 ≤ V j := fun j ↦ by
    rw [hVdef]
    exact add_nonneg (weight_nonneg hp2 _ (b' j) (hb'0 j) (f j))
      (weight_nonneg hp2 _ _ (hb'1 j) (f' j))
  have hVact : ∀ j, (∑ x ∈ range (h j), (f j x : ℤ) * (p : ℤ) ^ x ≠ 0 ∨
      ∑ x ∈ range (h j), (f' j x : ℤ) * (p : ℤ) ^ x ≠ 0) → 1 / ((p : ℚ) - 1) ≤ V j := by
    intro j hor
    rw [hVdef]
    have hd : ((p : ℤ) ^ h j - 1) ∣ ∑ x ∈ range (h j), (f j x : ℤ) * (p : ℤ) ^ x -
        ∑ x ∈ range (h j), (f' j x : ℤ) * (p : ℤ) ^ x := hNs j
    by_cases h1 : ∑ x ∈ range (h j), (f j x : ℤ) * (p : ℤ) ^ x = 0
    · have h2 : ∑ x ∈ range (h j), (f' j x : ℤ) * (p : ℤ) ^ x ≠ 0 := hor.resolve_left (not_not.mpr h1)
      have hd' : ((p : ℤ) ^ h j - 1) ∣ ∑ x ∈ range (h j), (f' j x : ℤ) * (p : ℤ) ^ x := by
        rw [h1, zero_sub] at hd
        exact (dvd_neg.mp hd)
      have h3 := one_le_weight_of_dvd hp2 (hh j) (fun y ↦ 1 - b' j y) (fun y ↦ 1 - bZ' j y)
        (fun y ↦ by rw [hbZ']; push_cast; ring)
        (fun y ↦ by rcases hb' j y with h0 | h0 <;> simp [h0]) (f' j)
        (fun x hx hx0 ↦ hsupp' j x hx (by linarith)) hd' h2
      have h4 := weight_nonneg hp2 (h j) (b' j) (hb'0 j) (f j)
      linarith
    · by_cases h2 : ∑ x ∈ range (h j), (f' j x : ℤ) * (p : ℤ) ^ x = 0
      · have hd' : ((p : ℤ) ^ h j - 1) ∣ ∑ x ∈ range (h j), (f j x : ℤ) * (p : ℤ) ^ x := by
          rwa [h2, sub_zero] at hd
        have h3 := one_le_weight_of_dvd hp2 (hh j) (b' j) (bZ' j) (hbZ' j) (hb' j) (f j)
          (hsupp j) hd' h1
        have h4 := weight_nonneg hp2 (h j) (fun y ↦ 1 - b' j y) (hb'1 j) (f' j)
        linarith
      · exact inv_le_weight_split_of_dvd hp2 (hh j) (b' j) (bZ' j) (hbZ' j)
          (fun y ↦ by rcases hb' j y with h0 | h0 <;> omega)
          (fun y ↦ by rcases hb' j y with h0 | h0 <;> omega) (f j) (f' j) hd h1 h2
  have hVin : ∀ j, ¬ (∑ x ∈ range (h j), (f j x : ℤ) * (p : ℤ) ^ x ≠ 0 ∨
      ∑ x ∈ range (h j), (f' j x : ℤ) * (p : ℤ) ^ x ≠ 0) → V j = 0 := by
    intro j hnot
    rw [not_or, not_not, not_not] at hnot
    rw [hVdef]
    show _ + _ = (0 : ℚ)
    rw [weight_eq_zero_of_sum_eq_zero hp2 (b' j) (f j) hnot.1,
      weight_eq_zero_of_sum_eq_zero hp2 _ (f' j) hnot.2, add_zero]
  have hgoal : ∑ i, ∑ x ∈ range (2 * m i), (e i x : ℚ) * radius p (2 * m i) (b i) x +
        ∑ j, (∑ x ∈ range (h j), (f j x : ℚ) * radius p (h j) (b' j) x +
          ∑ x ∈ range (h j), (f' j x : ℚ) * radius p (h j) (fun y ↦ 1 - b' j y) x) =
      ∑ a : ι ⊕ κ, Sum.elim W V a := by rw [Fintype.sum_sum_type, hWdef, hVdef]; rfl
  have hw0 : ∀ a : ι ⊕ κ, 0 ≤ Sum.elim W V a := fun a ↦ by
    rcases a with i | j
    exacts [hW0 i, hV0 j]
  refine ⟨fun hne ↦ ?_, fun htot ↦ ?_⟩
  · rw [hgoal]
    rcases hne with ⟨i, hi⟩ | ⟨j, hj⟩
    · exact (hWact i hi).trans
        (Finset.single_le_sum (f := Sum.elim W V) (fun a _ ↦ hw0 a) (Finset.mem_univ (Sum.inl i)))
    · exact (hVact j hj).trans
        (Finset.single_le_sum (f := Sum.elim W V) (fun a _ ↦ hw0 a) (Finset.mem_univ (Sum.inr j)))
  rw [hgoal] at htot
  obtain ⟨a0, ha0, hwa0, hothers⟩ := exists_unique_active (Sum.elim W V)
    (Sum.elim (fun i ↦ ∑ x ∈ range (2 * m i), (e i x : ℤ) * (p : ℤ) ^ x ≠ 0)
      (fun j ↦ ∑ x ∈ range (h j), (f j x : ℤ) * (p : ℤ) ^ x ≠ 0 ∨
        ∑ x ∈ range (h j), (f' j x : ℤ) * (p : ℤ) ^ x ≠ 0)) ht hw0
    (fun a ha ↦ by rcases a with i | j; exacts [hWact i ha, hVact j ha])
    (fun a ha ↦ by rcases a with i | j; exacts [hWin i ha, hVin j ha]) htot
  have hinert : ∀ i, ¬ ∑ x ∈ range (2 * m i), (e i x : ℤ) * (p : ℤ) ^ x ≠ 0 →
      ∀ x < 2 * m i, e i x = 0 := fun i h0 x hx ↦
    eq_zero_of_sum_eq_zero hp2 (e i) (not_not.mp h0) hx
  have hsplit : ∀ j, ¬ (∑ x ∈ range (h j), (f j x : ℤ) * (p : ℤ) ^ x ≠ 0 ∨
      ∑ x ∈ range (h j), (f' j x : ℤ) * (p : ℤ) ^ x ≠ 0) → ∀ x < h j, f j x = 0 ∧ f' j x = 0 := by
    intro j hnot x hx
    rw [not_or, not_not, not_not] at hnot
    exact ⟨eq_zero_of_sum_eq_zero hp2 (f j) hnot.1 hx, eq_zero_of_sum_eq_zero hp2 (f' j) hnot.2 hx⟩
  rcases a0 with i0 | j0
  · left
    refine ⟨i0, ?_, fun i hi ↦ hinert i (hothers (Sum.inl i) (by simpa using hi)),
      fun j ↦ hsplit j (hothers (Sum.inr j) (by simp))⟩
    have h1 : W i0 = 1 / ((p : ℚ) - 1) := hwa0
    rw [hWdef] at h1
    exact h1
  · right
    refine ⟨j0, ?_, fun i ↦ hinert i (hothers (Sum.inl i) (by simp)),
      fun j hj ↦ hsplit j (hothers (Sum.inr j) (by simpa using hj))⟩
    have h1 : V j0 = 1 / ((p : ℚ) - 1) := hwa0
    rw [hVdef] at h1
    exact h1


/-- **The weights of the multiplier character over all the places above `p ≥ 3`.** Inert places `i` (orbit of
length `2 · m i`, exponents `e i` of value `(p ^ m i + 1) · c i`) and split places `j` (two orbits of length `h j`,
exponents `f j`, `f' j` on the marks with `N - N' = (p ^ h j - 1) · k j`), with `∑ c + ∑ N' = 1 + (p - 1) · l`.
The total weight is `1 / (p - 1) + Z` with an integer `Z ≥ 0`, and if `Z = 0` all the exponents vanish except at
one place, where the weight is `1 / (p - 1)`. -/
theorem weight_family (hp : 3 ≤ p) {ι κ : Type*} [Fintype ι] [Fintype κ]
    (m : ι → ℕ) (hm : ∀ i, 0 < m i) (b : ι → ℕ → ℚ) (bZ : ι → ℕ → ℤ)
    (hbZ : ∀ i x, b i x = (bZ i x : ℚ)) (hb : ∀ i x, 0 ≤ bZ i x)
    (hbc : ∀ i x, b i ((x + m i) % (2 * m i)) = 1 - b i (x % (2 * m i)))
    (e : ι → ℕ → ℕ) (c : ι → ℤ)
    (hN : ∀ i, ∑ x ∈ range (2 * m i), (e i x : ℤ) * (p : ℤ) ^ x = ((p : ℤ) ^ m i + 1) * c i)
    (h : κ → ℕ) (hh : ∀ j, 0 < h j) (b' : κ → ℕ → ℚ) (bZ' : κ → ℕ → ℤ)
    (hbZ' : ∀ j x, b' j x = (bZ' j x : ℚ)) (hb' : ∀ j x, bZ' j x = 0 ∨ bZ' j x = 1)
    (f f' : κ → ℕ → ℕ) (hsupp : ∀ j, ∀ x < h j, bZ' j x = 0 → f j x = 0)
    (hsupp' : ∀ j, ∀ x < h j, bZ' j x = 1 → f' j x = 0) (k : κ → ℤ)
    (hNs : ∀ j, ∑ x ∈ range (h j), (f j x : ℤ) * (p : ℤ) ^ x -
      ∑ x ∈ range (h j), (f' j x : ℤ) * (p : ℤ) ^ x = ((p : ℤ) ^ h j - 1) * k j)
    (l : ℤ)
    (hchar : ∑ i, c i + ∑ j, ∑ x ∈ range (h j), (f' j x : ℤ) * (p : ℤ) ^ x = 1 + ((p : ℤ) - 1) * l) :
    ∃ Z : ℤ, 0 ≤ Z ∧
      ∑ i, ∑ x ∈ range (2 * m i), (e i x : ℚ) * radius p (2 * m i) (b i) x +
        ∑ j, (∑ x ∈ range (h j), (f j x : ℚ) * radius p (h j) (b' j) x +
          ∑ x ∈ range (h j), (f' j x : ℚ) * radius p (h j) (fun y ↦ 1 - b' j y) x) =
        1 / ((p : ℚ) - 1) + Z ∧
      (Z = 0 →
        (∃ i0, ∑ x ∈ range (2 * m i0), (e i0 x : ℚ) * radius p (2 * m i0) (b i0) x = 1 / ((p : ℚ) - 1) ∧
            (∀ i, i ≠ i0 → ∀ x < 2 * m i, e i x = 0) ∧ ∀ j, ∀ x < h j, f j x = 0 ∧ f' j x = 0) ∨
        (∃ j0, ∑ x ∈ range (h j0), (f j0 x : ℚ) * radius p (h j0) (b' j0) x +
              ∑ x ∈ range (h j0), (f' j0 x : ℚ) * radius p (h j0) (fun y ↦ 1 - b' j0 y) x =
                1 / ((p : ℚ) - 1) ∧
            (∀ i, ∀ x < 2 * m i, e i x = 0) ∧ ∀ j, j ≠ j0 → ∀ x < h j, f j x = 0 ∧ f' j x = 0)) := by
  classical
  have hp2 : 2 ≤ p := by omega
  have hp3 : (3 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
  have hp1 : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  have hlt1 : 1 / ((p : ℚ) - 1) < 1 := (div_lt_one hp1).mpr (by linarith)
  have hb0 : ∀ i x, 0 ≤ b i x := fun i x ↦ by rw [hbZ]; exact_mod_cast hb i x
  have hb'0 : ∀ j x, 0 ≤ b' j x := fun j x ↦ by
    rw [hbZ']
    rcases hb' j x with h0 | h0 <;> rw [h0] <;> norm_num
  have hb'1 : ∀ j x, 0 ≤ 1 - b' j x := fun j x ↦ by
    rw [hbZ']
    rcases hb' j x with h0 | h0 <;> rw [h0] <;> norm_num
  have hWint := fun i ↦
    exists_int_weight_eq_mul hp2 (hm i) (b i) (bZ i) (hbZ i) (hbc i) (e i) (c i) (hN i)
  have hVint := fun j ↦
    exists_int_weight_eq_split_mul hp2 (hh j) (b' j) (bZ' j) (hbZ' j) (f j) (f' j) (k j) (hNs j)
  choose z hz using hWint
  choose z' hz' using hVint
  have hcharQ : ∑ i, (c i : ℚ) + ∑ j, ∑ x ∈ range (h j), (f' j x : ℚ) * (p : ℚ) ^ x =
      1 + ((p : ℚ) - 1) * l := by
    have h1 := congrArg (Int.cast : ℤ → ℚ) hchar
    push_cast at h1
    exact h1
  have e1 : ∑ i, ∑ x ∈ range (2 * m i), (e i x : ℚ) * radius p (2 * m i) (b i) x =
      (∑ i, (c i : ℚ)) / ((p : ℚ) - 1) + ∑ i, (z i : ℚ) := by
    rw [Finset.sum_congr rfl fun i _ ↦ hz i, Finset.sum_add_distrib, Finset.sum_div]
  have e2 : ∑ j, (∑ x ∈ range (h j), (f j x : ℚ) * radius p (h j) (b' j) x +
        ∑ x ∈ range (h j), (f' j x : ℚ) * radius p (h j) (fun y ↦ 1 - b' j y) x) =
      (∑ j, ∑ x ∈ range (h j), (f' j x : ℚ) * (p : ℚ) ^ x) / ((p : ℚ) - 1) + ∑ j, (z' j : ℚ) := by
    rw [Finset.sum_congr rfl fun j _ ↦ hz' j, Finset.sum_add_distrib, Finset.sum_div]
  have e3 : (∑ i, (c i : ℚ)) / ((p : ℚ) - 1) +
      (∑ j, ∑ x ∈ range (h j), (f' j x : ℚ) * (p : ℚ) ^ x) / ((p : ℚ) - 1) =
        1 / ((p : ℚ) - 1) + l := by
    rw [← add_div, hcharQ]
    field_simp
  have htot : ∑ i, ∑ x ∈ range (2 * m i), (e i x : ℚ) * radius p (2 * m i) (b i) x +
        ∑ j, (∑ x ∈ range (h j), (f j x : ℚ) * radius p (h j) (b' j) x +
          ∑ x ∈ range (h j), (f' j x : ℚ) * radius p (h j) (fun y ↦ 1 - b' j y) x) =
      1 / ((p : ℚ) - 1) + ((l + ∑ i, z i + ∑ j, z' j : ℤ) : ℚ) := by
    rw [e1, e2]
    push_cast
    linear_combination e3
  have hZ0 : 0 ≤ l + ∑ i, z i + ∑ j, z' j := by
    by_contra hneg
    have h1 : ((l + ∑ i, z i + ∑ j, z' j : ℤ) : ℚ) ≤ -1 := by
      exact_mod_cast (by omega : l + ∑ i, z i + ∑ j, z' j ≤ -1)
    have h2 : 0 ≤ ∑ i, ∑ x ∈ range (2 * m i), (e i x : ℚ) * radius p (2 * m i) (b i) x +
        ∑ j, (∑ x ∈ range (h j), (f j x : ℚ) * radius p (h j) (b' j) x +
          ∑ x ∈ range (h j), (f' j x : ℚ) * radius p (h j) (fun y ↦ 1 - b' j y) x) :=
      add_nonneg (Finset.sum_nonneg fun i _ ↦ weight_nonneg hp2 _ (b i) (hb0 i) (e i))
        (Finset.sum_nonneg fun j _ ↦ add_nonneg (weight_nonneg hp2 _ (b' j) (hb'0 j) (f j))
          (weight_nonneg hp2 _ _ (hb'1 j) (f' j)))
    linarith
  refine ⟨l + ∑ i, z i + ∑ j, z' j, hZ0, htot, fun hZ ↦ ?_⟩
  rw [hZ, Int.cast_zero, add_zero] at htot
  exact (family_single hp2 m hm b bZ hbZ hb hbc e (fun i ↦ hN i ▸ Dvd.intro _ rfl) h hh b' bZ' hbZ' hb'
    f f' hsupp hsupp' (fun j ↦ hNs j ▸ Dvd.intro _ rfl)).2 htot

end New.CarryWeight
