import Lib.General.NumberTheory.CarryWeight
import Mathlib.Tactic

/-!
# The minimum weight of a carry, for general row lengths

Source: `h1-full-proof-audit.md`, §3, lines 103–110: "Assign weight `rho_s + i/e`. For a nonlinear
monomial of the `s`-character, carrying `p` factors from row `y` to row `y+1` decreases its weight
by `d_(y+1)/e`. The final carry into the occupied row `s` costs `d_s/e`. Thus the minimum nonlinear
weight is `rho_s + d_s/e`, attained only by `X_(prev(s),0)^(p^g_s)`, where `g_s` is the distance
from the previous occupied row."

Setting, as in `Lib.General.NumberTheory.CarryWeight`: `p ≥ 2`, `h ≥ 1`, and `r, b : ℕ → ℚ` on the
indices below `h`, read cyclically, with `p · r i = r (i + 1) + b (i + 1)` and `b ≥ 0`. An exponent
vector `e` has the character `∑ e i · p ^ i` modulo `p ^ h - 1` and the weight `∑ e i · r i`.

The proof does not use an induction on carries. Put `q i = (i - j) mod h` (`codist`), so that the
index `i` is `h - q i` steps before `j`, and `V = ∑ e i · p ^ (q i)` (`charValue`). Then
`p ^ h · weight = V · (r j + b j) + ∑ e i · p ^ (q i) · excess i`, where `excess i ≥ 0` is a
combination with positive coefficients of the `b` strictly between `i` and `j` (`pow_mul_weight`).
The character of `j` gives `V ≡ 1` modulo `p ^ h - 1`, hence `V ≥ p ^ h` when `e` has at least two
entries (`pow_le_charValue`).

* `add_le_weight` (W1): the weight is at least `r j + b j`.
* `weight_pow_prev` (W2′): `p ^ g` copies of the index `g` steps before `j` attain it when the rows
  strictly between are unoccupied.
* `charValue_eq_and_unoccupied`, `eq_pow_prev_of_weight_eq` (W2): the equality case.
* `add_le_coordWeight`, `coordWeight_eq_iff` (W3): the same with the coordinates `(s, i)`,
  `i < d s`, of weight `r s + i · c`.
* `radius_add_le_weight`, `radius_weight_pow_prev`, `radius_eq_pow_prev_of_weight_eq`,
  `radius_add_le_coordWeight`, `radius_coordWeight_eq_iff` (W4): the instance for the radii of the
  marking `b s = d s / e`.
-/

open Finset

namespace Tate.CarryWeightMinimum

variable {p h : ℕ}

/-! ### Indices -/

/-- `codist h j i` is `(i - j) mod h`: the index `i` lies `h - codist h j i` steps before `j`,
cyclically (so `j` itself lies `h` steps before `j`). -/
def codist (h j i : ℕ) : ℕ := (i + h - j) % h

/-- `codist h j i < h`. -/
theorem codist_lt (hh : 0 < h) (j i : ℕ) : codist h j i < h := Nat.mod_lt _ hh

/-- The two cases of `codist h j i` for `i, j < h`. -/
theorem codist_cases {i j : ℕ} (hi : i < h) (hj : j < h) :
    (i < j ∧ codist h j i = i + h - j) ∨ (j ≤ i ∧ codist h j i = i - j) := by
  unfold codist
  rcases Nat.lt_or_ge i j with hlt | hge
  · exact Or.inl ⟨hlt, Nat.mod_eq_of_lt (by omega)⟩
  · refine Or.inr ⟨hge, ?_⟩
    have h1 : i + h - j = (i - j) + h := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- `i` is `j + codist h j i` modulo `h`. -/
theorem add_codist_mod {i j : ℕ} (hi : i < h) (hj : j < h) : (j + codist h j i) % h = i := by
  rcases codist_cases hi hj with ⟨hlt, hc⟩ | ⟨hge, hc⟩
  · have h1 : j + (i + h - j) = i + h := by omega
    rw [hc, h1, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  · have h1 : j + (i - j) = i := by omega
    rw [hc, h1, Nat.mod_eq_of_lt hi]

/-- `h - codist h j i` steps after `i` is `j`. -/
theorem add_sub_codist_mod {i j : ℕ} (hi : i < h) (hj : j < h) :
    (i + (h - codist h j i - 1 + 1)) % h = j := by
  rcases codist_cases hi hj with ⟨hlt, hc⟩ | ⟨hge, hc⟩
  · have h1 : i + (h - (i + h - j) - 1 + 1) = j := by omega
    rw [hc, h1, Nat.mod_eq_of_lt hj]
  · have h1 : i + (h - (i - j) - 1 + 1) = j + h := by omega
    rw [hc, h1, Nat.add_mod_right, Nat.mod_eq_of_lt hj]

/-- If `i` is further from `j` than `i'`, then `i'` lies strictly between `i` and `j`. -/
theorem exists_between {i i' j : ℕ} (hi : i < h) (hi' : i' < h) (hj : j < h)
    (hlt : codist h j i < codist h j i') :
    ∃ k, k + 1 < h - codist h j i ∧ (i + k + 1) % h = i' := by
  have hq' := codist_lt (Nat.zero_lt_of_lt hi) j i'
  refine ⟨codist h j i' - codist h j i - 1, by omega, ?_⟩
  calc (i + (codist h j i' - codist h j i - 1) + 1) % h
      = ((j + codist h j i) % h + (codist h j i' - codist h j i)) % h := by
        rw [add_codist_mod hi hj]
        congr 1
        omega
    _ = (j + codist h j i + (codist h j i' - codist h j i)) % h := Nat.mod_add_mod _ _ _
    _ = (j + codist h j i') % h := by
        congr 1
        omega
    _ = i' := add_codist_mod hi' hj

/-- The index `g` steps before `j`, for `g ≤ h`, is `(j + h - g % h) % h`; `g` steps after it
is `j`. -/
theorem prev_add_mod {j g : ℕ} (hj : j < h) (hgh : g ≤ h) :
    ((j + h - g % h) % h + g) % h = j := by
  rw [Nat.mod_add_mod]
  rcases Nat.lt_or_ge g h with hlt | hge
  · have h1 : j + h - g + g = j + h := by omega
    rw [Nat.mod_eq_of_lt hlt, h1, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  · have h1 : g = h := by omega
    rw [h1, Nat.mod_self, Nat.sub_zero, Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt hj]

/-! ### The character -/

/-- `p ^ n ≡ p ^ (n % h)` modulo `p ^ h - 1`. -/
theorem dvd_pow_sub_pow_mod (p h n : ℕ) :
    ((p : ℤ) ^ h - 1) ∣ (p : ℤ) ^ n - (p : ℤ) ^ (n % h) := by
  have h1 : (p : ℤ) ^ n = ((p : ℤ) ^ h) ^ (n / h) * (p : ℤ) ^ (n % h) := by
    rw [← pow_mul, ← pow_add, Nat.div_add_mod]
  have h2 : ((p : ℤ) ^ h - 1) ∣ ((p : ℤ) ^ h) ^ (n / h) - 1 := by
    simpa using sub_dvd_pow_sub_pow ((p : ℤ) ^ h) 1 (n / h)
  have h3 : ((p : ℤ) ^ h) ^ (n / h) * (p : ℤ) ^ (n % h) - (p : ℤ) ^ (n % h) =
      (((p : ℤ) ^ h) ^ (n / h) - 1) * (p : ℤ) ^ (n % h) := by ring
  rw [h1, h3]
  exact Dvd.dvd.mul_right h2 _

/-- The character of `e` divided by `p ^ j`, with exponents reduced modulo `h`:
`charValue p h j e = ∑ i < h, e i · p ^ ((i - j) mod h)`. -/
def charValue (p h j : ℕ) (e : ℕ → ℕ) : ℕ := ∑ i ∈ range h, e i * p ^ codist h j i

/-- If `e` has the character of `j`, then `charValue p h j e ≡ 1` modulo `p ^ h - 1`. -/
theorem dvd_charValue_sub_one {j : ℕ} (hj : j < h) (e : ℕ → ℕ)
    (hdvd : ((p : ℤ) ^ h - 1) ∣ (∑ i ∈ range h, (e i : ℤ) * (p : ℤ) ^ i) - (p : ℤ) ^ j) :
    ((p : ℤ) ^ h - 1) ∣ (charValue p h j e : ℤ) - 1 := by
  have hsum : (p : ℤ) ^ (h - j) * ∑ i ∈ range h, (e i : ℤ) * (p : ℤ) ^ i =
      ∑ i ∈ range h, (e i : ℤ) * (p : ℤ) ^ (i + h - j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 : i + h - j = i + (h - j) := by omega
    rw [h1, pow_add]
    ring
  have hpj : (p : ℤ) ^ (h - j) * (p : ℤ) ^ j = (p : ℤ) ^ h := by
    rw [← pow_add]
    congr 1
    omega
  have hsplit : ∑ i ∈ range h, (e i : ℤ) * ((p : ℤ) ^ (i + h - j) - (p : ℤ) ^ codist h j i) =
      ∑ i ∈ range h, (e i : ℤ) * (p : ℤ) ^ (i + h - j) -
        ∑ i ∈ range h, (e i : ℤ) * (p : ℤ) ^ codist h j i := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  have hcast : (charValue p h j e : ℤ) = ∑ i ∈ range h, (e i : ℤ) * (p : ℤ) ^ codist h j i := by
    unfold charValue
    push_cast
    rfl
  have key : (charValue p h j e : ℤ) - 1 =
      (p : ℤ) ^ (h - j) * ((∑ i ∈ range h, (e i : ℤ) * (p : ℤ) ^ i) - (p : ℤ) ^ j) +
        ((p : ℤ) ^ h - 1) -
        ∑ i ∈ range h, (e i : ℤ) * ((p : ℤ) ^ (i + h - j) - (p : ℤ) ^ codist h j i) := by
    rw [hcast]
    linear_combination (-1 : ℤ) * hsum + hpj + hsplit
  rw [key]
  exact dvd_sub (dvd_add (Dvd.dvd.mul_left hdvd _) dvd_rfl)
    (Finset.dvd_sum fun i _ ↦ Dvd.dvd.mul_left (dvd_pow_sub_pow_mod p h (i + h - j)) _)

/-- If `e` has at least two entries and the character of `j`, then `p ^ h ≤ charValue p h j e`. -/
theorem pow_le_charValue (hp : 2 ≤ p) (hh : 0 < h) {j : ℕ} (hj : j < h) (e : ℕ → ℕ)
    (h2 : 2 ≤ ∑ i ∈ range h, e i)
    (hdvd : ((p : ℤ) ^ h - 1) ∣ (∑ i ∈ range h, (e i : ℤ) * (p : ℤ) ^ i) - (p : ℤ) ^ j) :
    p ^ h ≤ charValue p h j e := by
  have hV2 : 2 ≤ charValue p h j e :=
    le_trans h2 (Finset.sum_le_sum fun i _ ↦ Nat.le_mul_of_pos_right _ (pow_pos (by omega) _))
  obtain ⟨c, hc⟩ := dvd_charValue_sub_one hj e hdvd
  have hph : p ^ 1 ≤ p ^ h := Nat.pow_le_pow_right (by omega) hh
  rw [pow_one] at hph
  have hD : (1 : ℤ) ≤ (p : ℤ) ^ h - 1 := by
    have h1 : (2 : ℤ) ≤ (p : ℤ) ^ h := by exact_mod_cast (by omega : 2 ≤ p ^ h)
    linarith
  have hV2Z : (2 : ℤ) ≤ (charValue p h j e : ℤ) := by exact_mod_cast hV2
  have hc1 : 1 ≤ c := by
    by_contra hneg
    have h1 : c ≤ 0 := by omega
    have h3 := mul_nonpos_of_nonneg_of_nonpos (by linarith : (0 : ℤ) ≤ (p : ℤ) ^ h - 1) h1
    linarith
  have h3 : 0 ≤ ((p : ℤ) ^ h - 1) * (c - 1) := mul_nonneg (by linarith) (by linarith)
  have h4 : (p : ℤ) ^ h ≤ (charValue p h j e : ℤ) := by nlinarith
  exact_mod_cast h4

/-! ### The recursion, iterated -/

/-- The cost of the carries from `i` through the next `g` rows:
`excess p h b i g = ∑ k < g, p ^ (g - k) · b (i + k + 1)`. -/
noncomputable def excess (p h : ℕ) (b : ℕ → ℚ) (i g : ℕ) : ℚ :=
  ∑ k ∈ range g, (p : ℚ) ^ (g - k) * b ((i + k + 1) % h)

/-- The excess is non-negative. -/
theorem excess_nonneg (hh : 0 < h) (b : ℕ → ℚ) (hb : ∀ i < h, 0 ≤ b i) (i g : ℕ) :
    0 ≤ excess p h b i g :=
  Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (hb _ (Nat.mod_lt _ hh))

/-- `g` steps of the recursion:
`p ^ g · r i = r (i + g) + ∑ k < g, p ^ (g - 1 - k) · b (i + k + 1)`. -/
theorem pow_mul_eq (hh : 0 < h) (r b : ℕ → ℚ)
    (hrec : ∀ i < h, (p : ℚ) * r i = r ((i + 1) % h) + b ((i + 1) % h)) {i : ℕ} (hi : i < h) :
    ∀ g : ℕ, (p : ℚ) ^ g * r i =
      r ((i + g) % h) + ∑ k ∈ range g, (p : ℚ) ^ (g - 1 - k) * b ((i + k + 1) % h) := by
  intro g
  induction g with
  | zero => simp [Nat.mod_eq_of_lt hi]
  | succ g ih =>
    have hstep := hrec ((i + g) % h) (Nat.mod_lt _ hh)
    have hidx : ((i + g) % h + 1) % h = (i + g + 1) % h := Nat.mod_add_mod _ _ _
    rw [hidx] at hstep
    have hidx' : (i + (g + 1)) % h = (i + g + 1) % h := rfl
    have hsum : (p : ℚ) * ∑ k ∈ range g, (p : ℚ) ^ (g - 1 - k) * b ((i + k + 1) % h) =
        ∑ k ∈ range g, (p : ℚ) ^ (g + 1 - 1 - k) * b ((i + k + 1) % h) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' : k < g := Finset.mem_range.mp hk
      have e1 : g + 1 - 1 - k = (g - 1 - k) + 1 := by omega
      rw [e1, pow_succ]
      ring
    have e2 : g + 1 - 1 - g = 0 := by omega
    rw [Finset.sum_range_succ, ← hsum, pow_succ, e2, pow_zero, one_mul, hidx']
    linear_combination (p : ℚ) * ih + hstep

/-- If `j` is `g + 1` steps after `i`, then `p ^ (g + 1) · r i = r j + b j + excess p h b i g`. -/
theorem pow_mul_eq_add (hh : 0 < h) (r b : ℕ → ℚ)
    (hrec : ∀ i < h, (p : ℚ) * r i = r ((i + 1) % h) + b ((i + 1) % h)) {i j g : ℕ} (hi : i < h)
    (hg : (i + (g + 1)) % h = j) :
    (p : ℚ) ^ (g + 1) * r i = r j + b j + excess p h b i g := by
  have h1 := pow_mul_eq hh r b hrec hi (g + 1)
  have e1 : ∀ k, g + 1 - 1 - k = g - k := fun k ↦ by omega
  have e2 : i + g + 1 = i + (g + 1) := by omega
  rw [Finset.sum_range_succ, hg] at h1
  simp only [e1, e2, Nat.sub_self, pow_zero, one_mul, hg] at h1
  rw [h1, excess]
  ring

/-- The solution of the recursion is non-negative. -/
theorem nonneg_of_rec (hp : 2 ≤ p) (hh : 0 < h) (r b : ℕ → ℚ)
    (hrec : ∀ i < h, (p : ℚ) * r i = r ((i + 1) % h) + b ((i + 1) % h))
    (hb : ∀ i < h, 0 ≤ b i) {j : ℕ} (hj : j < h) : 0 ≤ r j := by
  have hidx : (j + (h - 1 + 1)) % h = j := by
    have h1 : j + (h - 1 + 1) = j + h := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  have h1 := pow_mul_eq_add hh r b hrec hj hidx
  have hE := excess_nonneg (p := p) hh b hb j (h - 1)
  have hbj := hb j hj
  have hph : (1 : ℚ) < (p : ℚ) ^ (h - 1 + 1) := one_lt_pow₀ (by exact_mod_cast hp) (by omega)
  by_contra hneg
  have hneg' : r j < 0 := not_le.mp hneg
  nlinarith [mul_pos (sub_pos.mpr hph) (neg_pos.mpr hneg')]

/-- **The weight in terms of the character value.**
`p ^ h · ∑ e i · r i = charValue · (r j + b j) + ∑ e i · p ^ (codist i) · excess i`. -/
theorem pow_mul_weight (hh : 0 < h) (r b : ℕ → ℚ)
    (hrec : ∀ i < h, (p : ℚ) * r i = r ((i + 1) % h) + b ((i + 1) % h)) {j : ℕ} (hj : j < h)
    (e : ℕ → ℕ) :
    (p : ℚ) ^ h * ∑ i ∈ range h, (e i : ℚ) * r i =
      (charValue p h j e : ℚ) * (r j + b j) +
        ∑ i ∈ range h,
          (e i : ℚ) * (p : ℚ) ^ codist h j i * excess p h b i (h - codist h j i - 1) := by
  unfold charValue
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' := Finset.mem_range.mp hi
  have hq := codist_lt hh j i
  have hform := pow_mul_eq_add hh r b hrec hi' (add_sub_codist_mod hi' hj)
  have hpow : (p : ℚ) ^ h = (p : ℚ) ^ codist h j i * (p : ℚ) ^ (h - codist h j i - 1 + 1) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hpow]
  linear_combination (e i : ℚ) * (p : ℚ) ^ codist h j i * hform

/-! ### (W1) The inequality -/

/-- **(W1) The weight minimum.** Audit §3, lines 104–107. Let `p ≥ 2`, `h ≥ 1`,
`p · r i = r (i + 1) + b (i + 1)` cyclically on the indices below `h`, and `b ≥ 0`. If `e` has at
least two entries and the character of the single index `j`, then its weight is at least
`r j + b j`. -/
theorem add_le_weight (hp : 2 ≤ p) (hh : 0 < h) (r b : ℕ → ℚ)
    (hrec : ∀ i < h, (p : ℚ) * r i = r ((i + 1) % h) + b ((i + 1) % h))
    (hb : ∀ i < h, 0 ≤ b i) {j : ℕ} (hj : j < h) (e : ℕ → ℕ)
    (h2 : 2 ≤ ∑ i ∈ range h, e i)
    (hdvd : ((p : ℤ) ^ h - 1) ∣ (∑ i ∈ range h, (e i : ℤ) * (p : ℤ) ^ i) - (p : ℤ) ^ j) :
    r j + b j ≤ ∑ i ∈ range h, (e i : ℚ) * r i := by
  have hV := pow_le_charValue hp hh hj e h2 hdvd
  have hid := pow_mul_weight hh r b hrec hj e
  have hE : 0 ≤ ∑ i ∈ range h,
      (e i : ℚ) * (p : ℚ) ^ codist h j i * excess p h b i (h - codist h j i - 1) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _))
      (excess_nonneg hh b hb _ _)
  have hrj : 0 ≤ r j + b j := add_nonneg (nonneg_of_rec hp hh r b hrec hb hj) (hb j hj)
  have hph : (0 : ℚ) < (p : ℚ) ^ h := pow_pos (by exact_mod_cast (by omega : 0 < p)) _
  have hVQ : (p : ℚ) ^ h ≤ (charValue p h j e : ℚ) := by exact_mod_cast hV
  have h1 := mul_le_mul_of_nonneg_right hVQ hrj
  have h3 : (p : ℚ) ^ h * (r j + b j) ≤ (p : ℚ) ^ h * ∑ i ∈ range h, (e i : ℚ) * r i := by
    rw [hid]
    linarith
  exact le_of_mul_le_mul_left h3 hph

/-! ### (W2′) The minimum is attained -/

/-- If the rows strictly between the index `g` steps before `j` and `j` are unoccupied, then
`p ^ g · r (j - g) = r j + b j`. -/
theorem pow_mul_prev (hh : 0 < h) (r b : ℕ → ℚ)
    (hrec : ∀ i < h, (p : ℚ) * r i = r ((i + 1) % h) + b ((i + 1) % h)) {j : ℕ} (hj : j < h)
    {g : ℕ} (hg1 : 1 ≤ g) (hgh : g ≤ h)
    (hun : ∀ k, 0 < k → k < g → b (((j + h - g % h) % h + k) % h) = 0) :
    (p : ℚ) ^ g * r ((j + h - g % h) % h) = r j + b j := by
  obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
  have h1 := pow_mul_eq_add hh r b hrec (Nat.mod_lt _ hh) (prev_add_mod hj hgh)
  rw [h1, excess, Finset.sum_eq_zero, add_zero]
  intro k hk
  have hk' := Finset.mem_range.mp hk
  have h3 := hun (k + 1) (by omega) (by omega)
  rw [← add_assoc] at h3
  rw [h3, mul_zero]

/-- **(W2′) The minimum is attained.** Audit §3, lines 107–109. Let `1 ≤ g ≤ h` and let the rows
strictly between `i₀ = (j + h - g % h) % h` (the index `g` steps before `j`) and `j` be unoccupied.
Then `p ^ g` copies of `i₀` have at least two entries, the character of `j`, and weight exactly
`r j + b j`. -/
theorem weight_pow_prev (hp : 2 ≤ p) (hh : 0 < h) (r b : ℕ → ℚ)
    (hrec : ∀ i < h, (p : ℚ) * r i = r ((i + 1) % h) + b ((i + 1) % h)) {j : ℕ} (hj : j < h)
    {g : ℕ} (hg1 : 1 ≤ g) (hgh : g ≤ h)
    (hun : ∀ k, 0 < k → k < g → b (((j + h - g % h) % h + k) % h) = 0) (e : ℕ → ℕ)
    (he : e ((j + h - g % h) % h) = p ^ g)
    (hz : ∀ i < h, i ≠ (j + h - g % h) % h → e i = 0) :
    2 ≤ ∑ i ∈ range h, e i ∧
      ((p : ℤ) ^ h - 1) ∣ (∑ i ∈ range h, (e i : ℤ) * (p : ℤ) ^ i) - (p : ℤ) ^ j ∧
      ∑ i ∈ range h, (e i : ℚ) * r i = r j + b j := by
  have hi₀ : (j + h - g % h) % h < h := Nat.mod_lt _ hh
  have hsingle : ∀ {R : Type} [CommSemiring R] (w : ℕ → R),
      ∑ i ∈ range h, (e i : R) * w i = (p : R) ^ g * w ((j + h - g % h) % h) := by
    intro R _ w
    rw [Finset.sum_eq_single ((j + h - g % h) % h)
      (fun k hk hne ↦ by rw [hz k (Finset.mem_range.mp hk) hne]; simp)
      (fun hnot ↦ absurd (Finset.mem_range.mpr hi₀) hnot), he, Nat.cast_pow]
  refine ⟨?_, ?_, ?_⟩
  · have h1 : ∑ i ∈ range h, e i = p ^ g := by
      rw [Finset.sum_eq_single ((j + h - g % h) % h)
        (fun k hk hne ↦ hz k (Finset.mem_range.mp hk) hne)
        (fun hnot ↦ absurd (Finset.mem_range.mpr hi₀) hnot), he]
    have h3 : p ^ 1 ≤ p ^ g := Nat.pow_le_pow_right (by omega) hg1
    rw [pow_one] at h3
    rw [h1]
    omega
  · have h1 := hsingle (R := ℤ) (fun i ↦ (p : ℤ) ^ i)
    have h3 := dvd_pow_sub_pow_mod p h ((j + h - g % h) % h + g)
    rw [prev_add_mod hj hgh] at h3
    rw [h1, ← pow_add, add_comm g]
    exact h3
  · have h1 := hsingle (R := ℚ) r
    rw [h1]
    exact pow_mul_prev hh r b hrec hj hg1 hgh hun

/-! ### (W2) The equality case -/

/-- **The equality case for an arbitrary exponent vector.** If `b j > 0` and `e` (at least two
entries, character of `j`) has weight exactly `r j + b j`, then `charValue p h j e = p ^ h` and
every index `i` in the support of `e` has only unoccupied rows strictly between `i` and `j`. -/
theorem charValue_eq_and_unoccupied (hp : 2 ≤ p) (hh : 0 < h) (r b : ℕ → ℚ)
    (hrec : ∀ i < h, (p : ℚ) * r i = r ((i + 1) % h) + b ((i + 1) % h))
    (hb : ∀ i < h, 0 ≤ b i) {j : ℕ} (hj : j < h) (hbj : 0 < b j) (e : ℕ → ℕ)
    (h2 : 2 ≤ ∑ i ∈ range h, e i)
    (hdvd : ((p : ℤ) ^ h - 1) ∣ (∑ i ∈ range h, (e i : ℤ) * (p : ℤ) ^ i) - (p : ℤ) ^ j)
    (heq : ∑ i ∈ range h, (e i : ℚ) * r i = r j + b j) :
    charValue p h j e = p ^ h ∧
      ∀ i < h, e i ≠ 0 → ∀ k, k + 1 < h - codist h j i → b ((i + k + 1) % h) = 0 := by
  have hV := pow_le_charValue hp hh hj e h2 hdvd
  have hid := pow_mul_weight hh r b hrec hj e
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hterm : ∀ i ∈ range h,
      0 ≤ (e i : ℚ) * (p : ℚ) ^ codist h j i * excess p h b i (h - codist h j i - 1) :=
    fun i _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _))
      (excess_nonneg hh b hb _ _)
  have hE := Finset.sum_nonneg hterm
  have hrj : 0 < r j + b j := add_pos_of_nonneg_of_pos (nonneg_of_rec hp hh r b hrec hb hj) hbj
  have hVQ : (p : ℚ) ^ h ≤ (charValue p h j e : ℚ) := by exact_mod_cast hV
  rw [heq] at hid
  have h1 : 0 ≤ ((charValue p h j e : ℚ) - (p : ℚ) ^ h) * (r j + b j) :=
    mul_nonneg (by linarith) hrj.le
  have hE0 : ∑ i ∈ range h,
      (e i : ℚ) * (p : ℚ) ^ codist h j i * excess p h b i (h - codist h j i - 1) = 0 := by
    nlinarith
  have h10 : ((charValue p h j e : ℚ) - (p : ℚ) ^ h) * (r j + b j) = 0 := by nlinarith
  have hVeq : (charValue p h j e : ℚ) = (p : ℚ) ^ h := by
    rcases mul_eq_zero.mp h10 with h3 | h3
    · linarith
    · exact absurd h3 hrj.ne'
  refine ⟨by exact_mod_cast hVeq, fun i hi hei k hk ↦ ?_⟩
  have ht := (Finset.sum_eq_zero_iff_of_nonneg hterm).mp hE0 i (Finset.mem_range.mpr hi)
  have hex : excess p h b i (h - codist h j i - 1) = 0 := by
    rcases mul_eq_zero.mp ht with h3 | h3
    · rcases mul_eq_zero.mp h3 with h4 | h4
      · exact absurd (by exact_mod_cast h4) hei
      · exact absurd h4 (pow_ne_zero _ hp0)
    · exact h3
  unfold excess at hex
  have h5 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦
    mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (hb _ (Nat.mod_lt _ hh)))).mp hex k
    (Finset.mem_range.mpr (by omega))
  rcases mul_eq_zero.mp h5 with h6 | h6
  · exact absurd h6 (pow_ne_zero _ hp0)
  · exact h6

/-- **(W2) The minimum is attained only by `p ^ g` copies of the previous occupied row.** Audit
§3, lines 107–109. Let `b j > 0`, and let `e` be supported on occupied rows (`b i > 0`), have at
least two entries, the character of `j`, and weight exactly `r j + b j`. Then there is `g` with
`1 ≤ g ≤ h` such that the index `i₀ = (j + h - g % h) % h`, `g` steps before `j`, is occupied, the
rows strictly between `i₀` and `j` are unoccupied, `e i₀ = p ^ g`, and `e` vanishes elsewhere. -/
theorem eq_pow_prev_of_weight_eq (hp : 2 ≤ p) (hh : 0 < h) (r b : ℕ → ℚ)
    (hrec : ∀ i < h, (p : ℚ) * r i = r ((i + 1) % h) + b ((i + 1) % h))
    (hb : ∀ i < h, 0 ≤ b i) {j : ℕ} (hj : j < h) (hbj : 0 < b j) (e : ℕ → ℕ)
    (hocc : ∀ i < h, e i ≠ 0 → 0 < b i) (h2 : 2 ≤ ∑ i ∈ range h, e i)
    (hdvd : ((p : ℤ) ^ h - 1) ∣ (∑ i ∈ range h, (e i : ℤ) * (p : ℤ) ^ i) - (p : ℤ) ^ j)
    (heq : ∑ i ∈ range h, (e i : ℚ) * r i = r j + b j) :
    ∃ g, 1 ≤ g ∧ g ≤ h ∧ 0 < b ((j + h - g % h) % h) ∧
      (∀ k, 0 < k → k < g → b (((j + h - g % h) % h + k) % h) = 0) ∧
      e ((j + h - g % h) % h) = p ^ g ∧ ∀ i < h, i ≠ (j + h - g % h) % h → e i = 0 := by
  obtain ⟨hV, hun⟩ := charValue_eq_and_unoccupied hp hh r b hrec hb hj hbj e h2 hdvd heq
  obtain ⟨i₀, hi₀, hei₀⟩ : ∃ i < h, e i ≠ 0 := by
    by_contra hne
    simp only [not_exists, not_and, ne_eq, not_not] at hne
    rw [Finset.sum_eq_zero fun i hi ↦ hne i (Finset.mem_range.mp hi)] at h2
    omega
  have hz : ∀ i < h, i ≠ i₀ → e i = 0 := by
    intro i hi hne
    by_contra hei
    rcases lt_trichotomy (codist h j i) (codist h j i₀) with hlt | heq' | hgt
    · obtain ⟨k, hk, hki⟩ := exists_between hi hi₀ hj hlt
      have h1 := hun i hi hei k hk
      rw [hki] at h1
      exact absurd h1 (hocc i₀ hi₀ hei₀).ne'
    · apply hne
      calc i = (j + codist h j i) % h := (add_codist_mod hi hj).symm
        _ = (j + codist h j i₀) % h := by rw [heq']
        _ = i₀ := add_codist_mod hi₀ hj
    · obtain ⟨k, hk, hki⟩ := exists_between hi₀ hi hj hgt
      have h1 := hun i₀ hi₀ hei₀ k hk
      rw [hki] at h1
      exact absurd h1 (hocc i hi hei).ne'
  have hq₀ := codist_lt hh j i₀
  have hVal : e i₀ * p ^ codist h j i₀ = p ^ h := by
    rw [← hV]
    unfold charValue
    rw [Finset.sum_eq_single i₀
      (fun k hk hne ↦ by rw [hz k (Finset.mem_range.mp hk) hne, zero_mul])
      (fun hnot ↦ absurd (Finset.mem_range.mpr hi₀) hnot)]
  have he₀ : e i₀ = p ^ (h - codist h j i₀) := by
    have h1 : p ^ h = p ^ (h - codist h j i₀) * p ^ codist h j i₀ := by
      rw [← pow_add]
      congr 1
      omega
    rw [h1] at hVal
    exact Nat.eq_of_mul_eq_mul_right (pow_pos (by omega) _) hVal
  have hidx : i₀ = (j + h - (h - codist h j i₀) % h) % h := by
    have h1 := add_codist_mod hi₀ hj
    rcases Nat.eq_zero_or_pos (codist h j i₀) with h0 | hpos
    · rw [h0, add_zero] at h1
      rw [h0, Nat.sub_zero, Nat.mod_self, Nat.sub_zero, Nat.add_mod_right]
      exact h1.symm
    · have h3 : j + h - (h - codist h j i₀) = j + codist h j i₀ := by omega
      rw [Nat.mod_eq_of_lt (by omega : h - codist h j i₀ < h), h3]
      exact h1.symm
  refine ⟨h - codist h j i₀, by omega, by omega, ?_, ?_, ?_, ?_⟩
  · rw [← hidx]
    exact hocc i₀ hi₀ hei₀
  · rw [← hidx]
    intro k hk0 hkg
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have h1 := hun i₀ hi₀ hei₀ k' (by omega)
    rwa [add_assoc] at h1
  · rw [← hidx]
    exact he₀
  · rw [← hidx]
    exact hz

/-! ### (W3) Coordinates `(s, i)`, `i < d s`, of weight `r s + i · c` -/

/-- The number of factors of a monomial in the row `s`: `rowSum d a s = ∑ i < d s, a s i`, for an
exponent family `a s i` on the coordinates `(s, i)`, `i < d s`. -/
def rowSum (d : ℕ → ℕ) (a : ℕ → ℕ → ℕ) (s : ℕ) : ℕ := ∑ i ∈ range (d s), a s i

/-- The weight of a monomial in the coordinates `(s, i)`, `s < h`, `i < d s`, where the coordinate
`(s, i)` has weight `r s + i · c` (audit §3, line 104: "Assign weight `rho_s + i/e`"). -/
noncomputable def coordWeight (h : ℕ) (d : ℕ → ℕ) (r : ℕ → ℚ) (c : ℚ) (a : ℕ → ℕ → ℕ) : ℚ :=
  ∑ s ∈ range h, ∑ i ∈ range (d s), (a s i : ℚ) * (r s + (i : ℚ) * c)

/-- The weight of a monomial is the weight of its row sums plus `c` times its total second
index. -/
theorem coordWeight_eq (h : ℕ) (d : ℕ → ℕ) (r : ℕ → ℚ) (c : ℚ) (a : ℕ → ℕ → ℕ) :
    coordWeight h d r c a = ∑ s ∈ range h, (rowSum d a s : ℚ) * r s +
      c * ∑ s ∈ range h, ∑ i ∈ range (d s), (a s i : ℚ) * (i : ℚ) := by
  unfold coordWeight rowSum
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Nat.cast_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- **(W3) The weight minimum with coordinates.** Audit §3, lines 104–107. If the row sums of `a`
have at least two entries and the character of `j`, and `c ≥ 0`, then the weight of `a` is at
least `r j + b j`. -/
theorem add_le_coordWeight (hp : 2 ≤ p) (hh : 0 < h) (r b : ℕ → ℚ)
    (hrec : ∀ i < h, (p : ℚ) * r i = r ((i + 1) % h) + b ((i + 1) % h))
    (hb : ∀ i < h, 0 ≤ b i) {j : ℕ} (hj : j < h) (d : ℕ → ℕ) {c : ℚ} (hc : 0 ≤ c)
    (a : ℕ → ℕ → ℕ) (h2 : 2 ≤ ∑ s ∈ range h, rowSum d a s)
    (hdvd : ((p : ℤ) ^ h - 1) ∣
      (∑ s ∈ range h, (rowSum d a s : ℤ) * (p : ℤ) ^ s) - (p : ℤ) ^ j) :
    r j + b j ≤ coordWeight h d r c a := by
  rw [coordWeight_eq]
  have h1 := add_le_weight hp hh r b hrec hb hj (rowSum d a) h2 hdvd
  have h3 : 0 ≤ c * ∑ s ∈ range h, ∑ i ∈ range (d s), (a s i : ℚ) * (i : ℚ) :=
    mul_nonneg hc (Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun i _ ↦
      mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  linarith

/-- **(W3) The minimum is attained only by `X_(prev(j),0) ^ (p ^ g)`.** Audit §3, lines 107–109.
Let `b j > 0`, `c > 0`, and let the rows with coordinates (`d s > 0`) be the occupied rows
(`b s > 0`). For an exponent family `a` whose row sums have at least two entries and the character
of `j`, the weight is exactly `r j + b j` if and only if there is `g` with `1 ≤ g ≤ h` such that
the index `i₀ = (j + h - g % h) % h`, `g` steps before `j`, is occupied, the rows strictly between
`i₀` and `j` are unoccupied, `a i₀ 0 = p ^ g`, and `a` vanishes on every other coordinate. -/
theorem coordWeight_eq_iff (hp : 2 ≤ p) (hh : 0 < h) (r b : ℕ → ℚ)
    (hrec : ∀ i < h, (p : ℚ) * r i = r ((i + 1) % h) + b ((i + 1) % h))
    (hb : ∀ i < h, 0 ≤ b i) {j : ℕ} (hj : j < h) (hbj : 0 < b j) (d : ℕ → ℕ)
    (hd : ∀ s < h, 0 < d s ↔ 0 < b s) {c : ℚ} (hc : 0 < c)
    (a : ℕ → ℕ → ℕ) (h2 : 2 ≤ ∑ s ∈ range h, rowSum d a s)
    (hdvd : ((p : ℤ) ^ h - 1) ∣
      (∑ s ∈ range h, (rowSum d a s : ℤ) * (p : ℤ) ^ s) - (p : ℤ) ^ j) :
    coordWeight h d r c a = r j + b j ↔
      ∃ g, 1 ≤ g ∧ g ≤ h ∧ 0 < b ((j + h - g % h) % h) ∧
        (∀ k, 0 < k → k < g → b (((j + h - g % h) % h + k) % h) = 0) ∧
        a ((j + h - g % h) % h) 0 = p ^ g ∧
        ∀ s < h, ∀ i < d s, (s ≠ (j + h - g % h) % h ∨ i ≠ 0) → a s i = 0 := by
  constructor
  · intro heq
    rw [coordWeight_eq] at heq
    have h1 := add_le_weight hp hh r b hrec hb hj (rowSum d a) h2 hdvd
    have hterm : ∀ s ∈ range h, 0 ≤ ∑ i ∈ range (d s), (a s i : ℚ) * (i : ℚ) :=
      fun s _ ↦ Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hY := Finset.sum_nonneg hterm
    have hcY := mul_nonneg hc.le hY
    have hX : ∑ s ∈ range h, (rowSum d a s : ℚ) * r s = r j + b j := by linarith
    have hY0 : ∑ s ∈ range h, ∑ i ∈ range (d s), (a s i : ℚ) * (i : ℚ) = 0 := by
      have h3 : c * ∑ s ∈ range h, ∑ i ∈ range (d s), (a s i : ℚ) * (i : ℚ) = 0 := by linarith
      rcases mul_eq_zero.mp h3 with h4 | h4
      · exact absurd h4 hc.ne'
      · exact h4
    have hpos : ∀ s < h, ∀ i < d s, i ≠ 0 → a s i = 0 := by
      intro s hs i hi hi0
      have h3 := (Finset.sum_eq_zero_iff_of_nonneg hterm).mp hY0 s (Finset.mem_range.mpr hs)
      have h4 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦
        mul_nonneg (Nat.cast_nonneg (α := ℚ) (a s i)) (Nat.cast_nonneg i))).mp h3 i
        (Finset.mem_range.mpr hi)
      rcases mul_eq_zero.mp h4 with h5 | h5
      · exact_mod_cast h5
      · exact absurd (by exact_mod_cast h5) hi0
    have hocc : ∀ s < h, rowSum d a s ≠ 0 → 0 < b s := by
      intro s hs hne
      apply (hd s hs).mp
      by_contra h0
      have h3 : d s = 0 := by omega
      apply hne
      unfold rowSum
      rw [h3]
      simp
    obtain ⟨g, hg1, hgh, hb0, hun, he0, hz⟩ :=
      eq_pow_prev_of_weight_eq hp hh r b hrec hb hj hbj (rowSum d a) hocc h2 hdvd hX
    have hi₀ : (j + h - g % h) % h < h := Nat.mod_lt _ hh
    have hd0 : 0 < d ((j + h - g % h) % h) := (hd _ hi₀).mpr hb0
    refine ⟨g, hg1, hgh, hb0, hun, ?_, ?_⟩
    · rw [← he0]
      unfold rowSum
      rw [Finset.sum_eq_single 0
        (fun i hi hne ↦ hpos _ hi₀ i (Finset.mem_range.mp hi) hne)
        (fun hnot ↦ absurd (Finset.mem_range.mpr hd0) hnot)]
    · intro s hs i hi hor
      by_cases hs0 : s = (j + h - g % h) % h
      · have hi0 : i ≠ 0 := by
          rcases hor with h3 | h3
          · exact absurd hs0 h3
          · exact h3
        exact hpos s hs i hi hi0
      · have h3 := hz s hs hs0
        unfold rowSum at h3
        exact (Finset.sum_eq_zero_iff.mp h3) i (Finset.mem_range.mpr hi)
  · rintro ⟨g, hg1, hgh, hb0, hun, ha0, hz⟩
    have hi₀ : (j + h - g % h) % h < h := Nat.mod_lt _ hh
    have hd0 : 0 < d ((j + h - g % h) % h) := (hd _ hi₀).mpr hb0
    rw [← pow_mul_prev hh r b hrec hj hg1 hgh hun]
    unfold coordWeight
    rw [Finset.sum_eq_single ((j + h - g % h) % h)
      (fun s hs hne ↦ Finset.sum_eq_zero fun i hi ↦ by
        rw [hz s (Finset.mem_range.mp hs) i (Finset.mem_range.mp hi) (Or.inl hne)]; simp)
      (fun hnot ↦ absurd (Finset.mem_range.mpr hi₀) hnot),
      Finset.sum_eq_single 0
      (fun i hi hne ↦ by rw [hz _ hi₀ i (Finset.mem_range.mp hi) (Or.inr hne)]; simp)
      (fun hnot ↦ absurd (Finset.mem_range.mpr hd0) hnot), ha0]
    push_cast
    ring

/-! ### (W4) The radii of the marking `b s = d s / e` -/

/-- The cost of a carry into the row `s`: `rowCost d ram s = d s / ram`, for row lengths `d` and
ramification index `ram` (audit §3, line 106: "decreases its weight by `d_(y+1)/e`"). -/
def rowCost (d : ℕ → ℕ) (ram : ℕ) (s : ℕ) : ℚ := (d s : ℚ) / (ram : ℚ)

/-- The cost of a carry is non-negative. -/
theorem rowCost_nonneg (d : ℕ → ℕ) (ram : ℕ) (s : ℕ) : 0 ≤ rowCost d ram s :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- A row is occupied (`rowCost > 0`) exactly when it has coordinates (`d s > 0`). -/
theorem rowCost_pos_iff (d : ℕ → ℕ) {ram : ℕ} (hram : 0 < ram) (s : ℕ) :
    0 < d s ↔ 0 < rowCost d ram s := by
  have hr : (0 : ℚ) < (ram : ℚ) := by exact_mod_cast hram
  unfold rowCost
  constructor
  · intro hds
    exact div_pos (by exact_mod_cast hds) hr
  · intro hpos
    by_contra h0
    have h3 : d s = 0 := by omega
    rw [h3] at hpos
    simp at hpos

/-- A row is unoccupied (`rowCost = 0`) exactly when it has no coordinates (`d s = 0`). -/
theorem rowCost_eq_zero_iff (d : ℕ → ℕ) {ram : ℕ} (hram : 0 < ram) (s : ℕ) :
    rowCost d ram s = 0 ↔ d s = 0 := by
  have h1 := rowCost_pos_iff d hram s
  have h3 := rowCost_nonneg d ram s
  constructor
  · intro h0
    by_contra hne
    have h4 := h1.mp (by omega)
    linarith
  · intro h0
    by_contra hne
    have h4 := h1.mpr (lt_of_le_of_ne h3 (Ne.symm hne))
    omega

/-- **(W4), inequality.** Audit §3, lines 104–107, for the radii `ρ = radius p h (d / e)`: an
exponent vector with at least two entries and the character of `j` has weight at least
`ρ j + d j / e`. -/
theorem radius_add_le_weight (hp : 2 ≤ p) (hh : 0 < h) (d : ℕ → ℕ) (ram : ℕ) {j : ℕ}
    (hj : j < h) (e : ℕ → ℕ) (h2 : 2 ≤ ∑ i ∈ range h, e i)
    (hdvd : ((p : ℤ) ^ h - 1) ∣ (∑ i ∈ range h, (e i : ℤ) * (p : ℤ) ^ i) - (p : ℤ) ^ j) :
    New.CarryWeight.radius p h (rowCost d ram) j + rowCost d ram j ≤
      ∑ i ∈ range h, (e i : ℚ) * New.CarryWeight.radius p h (rowCost d ram) i :=
  add_le_weight hp hh _ (rowCost d ram) (fun i _ ↦ New.CarryWeight.mul_radius hp hh _ i)
    (fun i _ ↦ rowCost_nonneg d ram i) hj e h2 hdvd

/-- **(W4), the minimum is attained.** For the radii `ρ = radius p h (d / e)`: if the rows
strictly between `i₀ = (j + h - g % h) % h` and `j` are unoccupied, then `p ^ g` copies of `i₀`
have at least two entries, the character of `j`, and weight exactly `ρ j + d j / e`. -/
theorem radius_weight_pow_prev (hp : 2 ≤ p) (hh : 0 < h) (d : ℕ → ℕ) (ram : ℕ) {j : ℕ}
    (hj : j < h) {g : ℕ} (hg1 : 1 ≤ g) (hgh : g ≤ h)
    (hun : ∀ k, 0 < k → k < g → rowCost d ram (((j + h - g % h) % h + k) % h) = 0) (e : ℕ → ℕ)
    (he : e ((j + h - g % h) % h) = p ^ g)
    (hz : ∀ i < h, i ≠ (j + h - g % h) % h → e i = 0) :
    2 ≤ ∑ i ∈ range h, e i ∧
      ((p : ℤ) ^ h - 1) ∣ (∑ i ∈ range h, (e i : ℤ) * (p : ℤ) ^ i) - (p : ℤ) ^ j ∧
      ∑ i ∈ range h, (e i : ℚ) * New.CarryWeight.radius p h (rowCost d ram) i =
        New.CarryWeight.radius p h (rowCost d ram) j + rowCost d ram j :=
  weight_pow_prev hp hh _ (rowCost d ram) (fun i _ ↦ New.CarryWeight.mul_radius hp hh _ i) hj
    hg1 hgh hun e he hz

/-- **(W4), the equality case.** For the radii `ρ = radius p h (d / e)`: if the row `j` is
occupied and `e` (supported on occupied rows, at least two entries, character of `j`) has weight
exactly `ρ j + d j / e`, then `e` is `p ^ g` copies of the previous occupied row. -/
theorem radius_eq_pow_prev_of_weight_eq (hp : 2 ≤ p) (hh : 0 < h) (d : ℕ → ℕ) (ram : ℕ)
    {j : ℕ} (hj : j < h) (hbj : 0 < rowCost d ram j) (e : ℕ → ℕ)
    (hocc : ∀ i < h, e i ≠ 0 → 0 < rowCost d ram i) (h2 : 2 ≤ ∑ i ∈ range h, e i)
    (hdvd : ((p : ℤ) ^ h - 1) ∣ (∑ i ∈ range h, (e i : ℤ) * (p : ℤ) ^ i) - (p : ℤ) ^ j)
    (heq : ∑ i ∈ range h, (e i : ℚ) * New.CarryWeight.radius p h (rowCost d ram) i =
      New.CarryWeight.radius p h (rowCost d ram) j + rowCost d ram j) :
    ∃ g, 1 ≤ g ∧ g ≤ h ∧ 0 < rowCost d ram ((j + h - g % h) % h) ∧
      (∀ k, 0 < k → k < g → rowCost d ram (((j + h - g % h) % h + k) % h) = 0) ∧
      e ((j + h - g % h) % h) = p ^ g ∧ ∀ i < h, i ≠ (j + h - g % h) % h → e i = 0 :=
  eq_pow_prev_of_weight_eq hp hh _ (rowCost d ram)
    (fun i _ ↦ New.CarryWeight.mul_radius hp hh _ i) (fun i _ ↦ rowCost_nonneg d ram i) hj hbj e
    hocc h2 hdvd heq

/-- **(W4), inequality with coordinates.** Audit §3, lines 104–107: with the coordinate `(s, i)`,
`i < d s`, of weight `ρ s + i / e`, a monomial whose row sums have at least two entries and the
character of `j` has weight at least `ρ j + d j / e`. -/
theorem radius_add_le_coordWeight (hp : 2 ≤ p) (hh : 0 < h) (d : ℕ → ℕ) (ram : ℕ) {j : ℕ}
    (hj : j < h) (a : ℕ → ℕ → ℕ) (h2 : 2 ≤ ∑ s ∈ range h, rowSum d a s)
    (hdvd : ((p : ℤ) ^ h - 1) ∣
      (∑ s ∈ range h, (rowSum d a s : ℤ) * (p : ℤ) ^ s) - (p : ℤ) ^ j) :
    New.CarryWeight.radius p h (rowCost d ram) j + rowCost d ram j ≤
      coordWeight h d (New.CarryWeight.radius p h (rowCost d ram)) (1 / (ram : ℚ)) a :=
  add_le_coordWeight hp hh _ (rowCost d ram) (fun i _ ↦ New.CarryWeight.mul_radius hp hh _ i)
    (fun i _ ↦ rowCost_nonneg d ram i) hj d (div_nonneg zero_le_one (Nat.cast_nonneg _)) a h2 hdvd

/-- **(W4), the minimum nonlinear weight is attained only by `X_(prev(j),0) ^ (p ^ g)`.** Audit
§3, lines 107–109: with the coordinate `(s, i)`, `i < d s`, of weight `ρ s + i / e`, and `d j > 0`,
a monomial whose row sums have at least two entries and the character of `j` has weight exactly
`ρ j + d j / e` if and only if it is `p ^ g` copies of the coordinate `(i₀, 0)`, where
`i₀ = (j + h - g % h) % h` is the previous occupied row and `g` its distance to `j`. -/
theorem radius_coordWeight_eq_iff (hp : 2 ≤ p) (hh : 0 < h) (d : ℕ → ℕ) {ram : ℕ}
    (hram : 0 < ram) {j : ℕ} (hj : j < h) (hdj : 0 < d j) (a : ℕ → ℕ → ℕ)
    (h2 : 2 ≤ ∑ s ∈ range h, rowSum d a s)
    (hdvd : ((p : ℤ) ^ h - 1) ∣
      (∑ s ∈ range h, (rowSum d a s : ℤ) * (p : ℤ) ^ s) - (p : ℤ) ^ j) :
    coordWeight h d (New.CarryWeight.radius p h (rowCost d ram)) (1 / (ram : ℚ)) a =
        New.CarryWeight.radius p h (rowCost d ram) j + rowCost d ram j ↔
      ∃ g, 1 ≤ g ∧ g ≤ h ∧ 0 < d ((j + h - g % h) % h) ∧
        (∀ k, 0 < k → k < g → d (((j + h - g % h) % h + k) % h) = 0) ∧
        a ((j + h - g % h) % h) 0 = p ^ g ∧
        ∀ s < h, ∀ i < d s, (s ≠ (j + h - g % h) % h ∨ i ≠ 0) → a s i = 0 := by
  have hr : (0 : ℚ) < 1 / (ram : ℚ) := one_div_pos.mpr (by exact_mod_cast hram)
  rw [coordWeight_eq_iff hp hh _ (rowCost d ram)
    (fun i _ ↦ New.CarryWeight.mul_radius hp hh _ i) (fun i _ ↦ rowCost_nonneg d ram i) hj
    ((rowCost_pos_iff d hram j).mp hdj) d (fun s _ ↦ rowCost_pos_iff d hram s) hr a h2 hdvd]
  simp only [← rowCost_pos_iff d hram, rowCost_eq_zero_iff d hram]

end Tate.CarryWeightMinimum
