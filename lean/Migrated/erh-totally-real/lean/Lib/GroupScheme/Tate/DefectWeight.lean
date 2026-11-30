import Lib.General.NumberTheory.CarryWeight
import Lib.GroupScheme.Tate.CarryWeightMinimum
import Lib.GroupScheme.Tate.LeadingCoefficient
import Lib.GroupScheme.Tate.OccupiedRows
import Lib.GroupScheme.Tate.ScaledMulPi
import Lib.GroupScheme.Tate.RescaleSubst
import Lib.GroupScheme.Tate.MarkedUnitCoupling
import Lib.GroupScheme.Tate.CharacterValuation
import Lib.GroupScheme.Tate.Evaluation
import Lib.GroupScheme.Tate.MarkedParameters
import Lib.GroupScheme.Tate.MarkedCharacterValuation
import Mathlib

/-!
# The scaled defect has at most one unit monomial (node H1.G4, step A, by weights)

The scaled defect `c_j · D_j(λY)` is integral and its only possible unit monomial is the pure
power `Y_(s₀,0) ^ p ^ dd`: from the integrality of `D_j` in the marked parameters and its
character alone, by the weights of the monomials. This replaces the kernel congruence (8) of
`h1-full-proof-audit.md` §5: no kernel algebra, no unramified model, no additivity.

Setting: `p ≥ 2`, `h` rows of lengths `d s`, ramification index `ram`, radii
`ρ = radius p h (d / ram)`, the coordinates `(s, i)`, `i < d s`, of weight `ρ s + i / ram`. An
exponent `a` on the coordinates *has the character of the row `c`* if
`∑ x, a x · p ^ (row of x) ≡ p ^ c` modulo `p ^ h - 1`. Let `s₀` be an occupied row whose next
`dd ≥ 1` rows are unoccupied, and `c = s₀ + dd` (an unoccupied row).

## Part 1 (arithmetic)

* `charValue_eq_and_unoccupied_of_pos`, `eq_pow_prev_of_weight_eq_of_pos`,
  `eq_pow_prev_of_coordWeight_eq`: the equality case of `Tate.CarryWeightMinimum` for a target
  row `j` with `r j + b j > 0` (the row `j` itself need not be occupied).
* `radius_le_coordWeight_of_free`: an exponent with the character of `c` has weight at least
  `ρ c`.
* `coordWeight_eq_radius_iff_of_free`: its weight is `ρ c` exactly when it is the exponent of
  `X_(s₀,0) ^ p ^ dd`.
* `character_single`, `coordWeight_single`: that exponent has the character of `c` and the
  weight `ρ c`.

## Part 2

* `norm_coeff_scaled_defect_of_character`: let `Dt` be integral, `‖cj‖ · ‖lam (s₀,0)‖ ^ p ^ dd = 1`
  and let the coefficients of `Ds = cj · Dt(lam · Y)` at the exponents which do not have the
  character of `c` have norm below one. Then `Ds` is integral and every coefficient of `Ds` other
  than the one at `Y_(s₀,0) ^ p ^ dd` has norm below one.

## Part 3

* `norm_one_sub_pow_eq_one`, `norm_pow_sub_pow_eq_one`: two distinct powers of a primitive
  `n`-th root of unity, `‖n‖ = 1`, differ by a unit.
* `norm_coeff_subst_C_mul_le`: the coefficients of `g ∘ (c · W)` have norm at most `‖c‖`.
* `norm_coeff_scaled_defect_of_equivariance`: the hypothesis on the character in Part 2 follows
  from the identity `D_j ∘ ε − ζ^(p^c) · D_j = p · g − g ∘ [p]`.
-/

open Finset MvPowerSeries

open Tate.CarryWeightMinimum Tate.LeadingCoefficient Tate.OccupiedRows Tate.ScaledMulPi

namespace Tate.DefectWeight

/-! ### The equality case for a target row of positive weight -/

section General

variable {p h : ℕ}

/-- The equality case for an arbitrary exponent vector, for a target row `j` with
`r j + b j > 0`: if `e` (at least two entries, character of `j`) has weight exactly `r j + b j`,
then `charValue p h j e = p ^ h` and every index `i` in the support of `e` has only unoccupied
rows strictly between `i` and `j`. (In `Tate.CarryWeightMinimum.charValue_eq_and_unoccupied` the
row `j` is occupied; only `r j + b j > 0` is used.) -/
theorem charValue_eq_and_unoccupied_of_pos (hp : 2 ≤ p) (hh : 0 < h) (r b : ℕ → ℚ)
    (hrec : ∀ i < h, (p : ℚ) * r i = r ((i + 1) % h) + b ((i + 1) % h))
    (hb : ∀ i < h, 0 ≤ b i) {j : ℕ} (hj : j < h) (hrj : 0 < r j + b j) (e : ℕ → ℕ)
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

/-- The minimum is attained only by `p ^ g` copies of the previous occupied row, for a target row
`j` with `r j + b j > 0`: let `e` be supported on occupied rows (`b i > 0`), have at least two
entries, the character of `j`, and weight exactly `r j + b j`. Then there is `g` with
`1 ≤ g ≤ h` such that the index `i₀ = (j + h - g % h) % h`, `g` steps before `j`, is occupied,
the rows strictly between `i₀` and `j` are unoccupied, `e i₀ = p ^ g`, and `e` vanishes
elsewhere. -/
theorem eq_pow_prev_of_weight_eq_of_pos (hp : 2 ≤ p) (hh : 0 < h) (r b : ℕ → ℚ)
    (hrec : ∀ i < h, (p : ℚ) * r i = r ((i + 1) % h) + b ((i + 1) % h))
    (hb : ∀ i < h, 0 ≤ b i) {j : ℕ} (hj : j < h) (hrj : 0 < r j + b j) (e : ℕ → ℕ)
    (hocc : ∀ i < h, e i ≠ 0 → 0 < b i) (h2 : 2 ≤ ∑ i ∈ range h, e i)
    (hdvd : ((p : ℤ) ^ h - 1) ∣ (∑ i ∈ range h, (e i : ℤ) * (p : ℤ) ^ i) - (p : ℤ) ^ j)
    (heq : ∑ i ∈ range h, (e i : ℚ) * r i = r j + b j) :
    ∃ g, 1 ≤ g ∧ g ≤ h ∧ 0 < b ((j + h - g % h) % h) ∧
      (∀ k, 0 < k → k < g → b (((j + h - g % h) % h + k) % h) = 0) ∧
      e ((j + h - g % h) % h) = p ^ g ∧ ∀ i < h, i ≠ (j + h - g % h) % h → e i = 0 := by
  obtain ⟨hV, hun⟩ := charValue_eq_and_unoccupied_of_pos hp hh r b hrec hb hj hrj e h2 hdvd heq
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

/-- The minimum is attained only by `X_(prev(j),0) ^ (p ^ g)`, for a target row `j` with
`r j + b j > 0`: let `c > 0` and let the rows with coordinates (`d s > 0`) be the occupied rows
(`b s > 0`). If an exponent family `a`, whose row sums have at least two entries and the
character of `j`, has weight exactly `r j + b j`, then there is `g` with `1 ≤ g ≤ h` such that the
index `i₀ = (j + h - g % h) % h` is occupied, the rows strictly between `i₀` and `j` are
unoccupied, `a i₀ 0 = p ^ g`, and `a` vanishes on every other coordinate. -/
theorem eq_pow_prev_of_coordWeight_eq (hp : 2 ≤ p) (hh : 0 < h) (r b : ℕ → ℚ)
    (hrec : ∀ i < h, (p : ℚ) * r i = r ((i + 1) % h) + b ((i + 1) % h))
    (hb : ∀ i < h, 0 ≤ b i) {j : ℕ} (hj : j < h) (hrj : 0 < r j + b j) (d : ℕ → ℕ)
    (hd : ∀ s < h, 0 < d s ↔ 0 < b s) {c : ℚ} (hc : 0 < c)
    (a : ℕ → ℕ → ℕ) (h2 : 2 ≤ ∑ s ∈ range h, rowSum d a s)
    (hdvd : ((p : ℤ) ^ h - 1) ∣
      (∑ s ∈ range h, (rowSum d a s : ℤ) * (p : ℤ) ^ s) - (p : ℤ) ^ j)
    (heq : coordWeight h d r c a = r j + b j) :
    ∃ g, 1 ≤ g ∧ g ≤ h ∧ 0 < b ((j + h - g % h) % h) ∧
      (∀ k, 0 < k → k < g → b (((j + h - g % h) % h + k) % h) = 0) ∧
      a ((j + h - g % h) % h) 0 = p ^ g ∧
      ∀ s < h, ∀ i < d s, (s ≠ (j + h - g % h) % h ∨ i ≠ 0) → a s i = 0 := by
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
    rw [h3, Finset.range_zero, Finset.sum_empty]
  obtain ⟨g, hg1, hgh, hb0, hun, he0, hz⟩ :=
    eq_pow_prev_of_weight_eq_of_pos hp hh r b hrec hb hj hrj (rowSum d a) hocc h2 hdvd hX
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

end General

/-! ### Part 1: the weights of the exponents with the character of an unoccupied row -/

section Arithmetic

variable {p h : ℕ} {d : ℕ → ℕ}

/-- If the `dd` rows after an occupied row `s₀` are unoccupied, then `dd < h` (the row `h` steps
after `s₀` is `s₀` itself). -/
theorem lt_of_free (s₀ : Occ h d) {dd : ℕ}
    (hfree : ∀ n, 1 ≤ n → n ≤ dd → d (((s₀.1 : ℕ) + n) % h) = 0) : dd < h := by
  by_contra hge
  have h1 := hfree h (Fin.pos s₀.1) (by omega)
  rw [Nat.add_mod_right, Nat.mod_eq_of_lt s₀.1.isLt] at h1
  exact absurd h1 s₀.2.ne'

/-- The row `dd` steps before the row `(s + dd) % h` is the row `s`, for `s, dd < h`. -/
theorem prev_add_mod_eq {s dd : ℕ} (hs : s < h) (hd : dd < h) :
    ((s + dd) % h + h - dd % h) % h = s := by
  have e1 := mod_cases (h := h) (x := s + dd) (by omega)
  have e2 := prev_cases (j := (s + dd) % h) (g := dd) (Nat.mod_lt _ (by omega)) hd.le
  omega

/-- If the `E` rows after the row `i` are unoccupied, then `p ^ E · ρ i = ρ (i + E)`. -/
theorem pow_mul_radius_of_free (hp : 2 ≤ p) (hh : 0 < h) (ram : ℕ) {i E : ℕ}
    (hfree : ∀ n, 1 ≤ n → n ≤ E → d ((i + n) % h) = 0) :
    (p : ℚ) ^ E * New.CarryWeight.radius p h (rowCost d ram) i =
      New.CarryWeight.radius p h (rowCost d ram) ((i + E) % h) := by
  rw [New.CarryWeight.pow_mul_radius hp hh (rowCost d ram) i E, Finset.sum_eq_zero, add_zero]
  intro e he
  have he' : e < E := Finset.mem_range.mp he
  have h0 : d ((i + e + 1) % h) = 0 := hfree (e + 1) (by omega) (by omega)
  unfold rowCost
  rw [h0, Nat.cast_zero, zero_div, mul_zero]

/-- If the `dd` rows after an occupied row `s₀` are unoccupied, then the radius of the row
`s₀ + dd` is positive. -/
theorem radius_pos_of_free (hp : 2 ≤ p) {ram : ℕ} (hram : 0 < ram) (s₀ : Occ h d) {dd : ℕ}
    (hfree : ∀ n, 1 ≤ n → n ≤ dd → d (((s₀.1 : ℕ) + n) % h) = 0) :
    0 < New.CarryWeight.radius p h (rowCost d ram) (((s₀.1 : ℕ) + dd) % h) := by
  rw [← pow_mul_radius_of_free hp (Fin.pos s₀.1) ram hfree]
  exact mul_pos (pow_pos (by exact_mod_cast (by omega : 0 < p)) _)
    (Tate.CharacterValuation.radius_pos hp _ (rowCost_nonneg d ram) s₀.1.isLt
      ((rowCost_pos_iff d hram _).mp s₀.2))

/-- The exponent of `X_(s₀,0) ^ p ^ dd` has the character of the row `s₀ + dd`. -/
theorem character_single (p : ℕ) (s₀ : Occ h d) (dd : ℕ) :
    ((p : ℤ) ^ h - 1) ∣
      (∑ x : Coord h d, ((Finsupp.single (top s₀) (p ^ dd) : Coord h d →₀ ℕ) x : ℤ) *
        (p : ℤ) ^ (x.1 : ℕ)) - (p : ℤ) ^ (((s₀.1 : ℕ) + dd) % h) := by
  classical
  have hc1 : ((top s₀ : Coord h d).1 : ℕ) = (s₀.1 : ℕ) := rfl
  rw [Finset.sum_eq_single (top s₀) (fun y _ hy ↦ by
      rw [Finsupp.single_apply, ite_eq_right (Ne.symm hy), Nat.cast_zero, zero_mul])
    (fun hnot ↦ absurd (Finset.mem_univ _) hnot), Finsupp.single_eq_same, hc1, Nat.cast_pow,
    ← pow_add, add_comm dd]
  exact dvd_pow_sub_pow_mod p h _

/-- If the `dd` rows after an occupied row `s₀` are unoccupied, then the exponent of
`X_(s₀,0) ^ p ^ dd` has the weight `ρ (s₀ + dd)`. -/
theorem coordWeight_single (hp : 2 ≤ p) (ram : ℕ) (s₀ : Occ h d) {dd : ℕ}
    (hfree : ∀ n, 1 ≤ n → n ≤ dd → d (((s₀.1 : ℕ) + n) % h) = 0) :
    coordWeight h d (New.CarryWeight.radius p h (rowCost d ram)) (1 / (ram : ℚ))
        (toFamily d (Finsupp.single (top s₀) (p ^ dd))) =
      New.CarryWeight.radius p h (rowCost d ram) (((s₀.1 : ℕ) + dd) % h) := by
  classical
  have hc1 : ((top s₀ : Coord h d).1 : ℕ) = (s₀.1 : ℕ) := rfl
  have hc2 : ((top s₀ : Coord h d).2 : ℕ) = 0 := rfl
  rw [coordWeight_toFamily, Finset.sum_eq_single (top s₀) (fun y _ hy ↦ by
      rw [Finsupp.single_apply, ite_eq_right (Ne.symm hy), Nat.cast_zero, zero_mul])
    (fun hnot ↦ absurd (Finset.mem_univ _) hnot), Finsupp.single_eq_same, hc2, hc1,
    ← pow_mul_radius_of_free hp (Fin.pos s₀.1) ram hfree]
  push_cast
  ring

/-- If the `dd ≥ 1` rows after an occupied row `s₀` are unoccupied, then an exponent with the
character of the row `s₀ + dd` has at least two factors: it is not zero (`p ^ h - 1` does not
divide a power of `p`, as `h ≥ 2`) and it is not a single coordinate (that coordinate would lie in
the unoccupied row `s₀ + dd`). -/
theorem two_le_sum_of_character (hp : 2 ≤ p) (s₀ : Occ h d) {dd : ℕ} (hdd : 1 ≤ dd)
    (hfree : ∀ n, 1 ≤ n → n ≤ dd → d (((s₀.1 : ℕ) + n) % h) = 0) (a : Coord h d →₀ ℕ)
    (hchar : ((p : ℤ) ^ h - 1) ∣
      (∑ x : Coord h d, (a x : ℤ) * (p : ℤ) ^ (x.1 : ℕ)) - (p : ℤ) ^ (((s₀.1 : ℕ) + dd) % h)) :
    2 ≤ ∑ s ∈ range h, rowSum d (toFamily d a) s := by
  classical
  have hddh := lt_of_free s₀ hfree
  have hc : ((s₀.1 : ℕ) + dd) % h < h := Nat.mod_lt _ (Fin.pos s₀.1)
  by_contra hlt
  rw [sum_rowSum_toFamily] at hlt
  by_cases ha0 : a = 0
  · rw [ha0] at hchar
    simp only [Finsupp.coe_zero, Pi.zero_apply, Nat.cast_zero, zero_mul, Finset.sum_const_zero,
      zero_sub] at hchar
    have h1 : ((p : ℤ) ^ h - 1) ∣ (p : ℤ) ^ h := by
      have h3 : (p : ℤ) ^ h = -(-(p : ℤ) ^ (((s₀.1 : ℕ) + dd) % h)) *
          (p : ℤ) ^ (h - ((s₀.1 : ℕ) + dd) % h) := by
        rw [neg_neg, ← pow_add]
        congr 1
        omega
      have h4 : ((p : ℤ) ^ h - 1) ∣ -(-(p : ℤ) ^ (((s₀.1 : ℕ) + dd) % h)) *
          (p : ℤ) ^ (h - ((s₀.1 : ℕ) + dd) % h) := Dvd.dvd.mul_right (dvd_neg.mpr hchar) _
      rwa [← h3] at h4
    have h4 : ((p : ℤ) ^ h - 1) ∣ 1 := by
      have h5 := dvd_sub h1 (dvd_refl ((p : ℤ) ^ h - 1))
      rwa [sub_sub_cancel] at h5
    have h5 := Int.le_of_dvd one_pos h4
    have h6 : 2 ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hp 2
    have h7 : p ^ 2 ≤ p ^ h := Nat.pow_le_pow_right (by omega) (by omega)
    have h8 : (2 : ℤ) ^ 2 ≤ (p : ℤ) ^ h := by exact_mod_cast h6.trans h7
    linarith
  · obtain ⟨x, hx⟩ := eq_single_of_sum_le_one a (by omega) ha0
    have hchr : ∑ y : Coord h d, (a y : ℤ) * (p : ℤ) ^ (y.1 : ℕ) = (p : ℤ) ^ (x.1 : ℕ) := by
      rw [Finset.sum_eq_single x (fun y _ hy ↦ by
        rw [hx, Finsupp.single_apply, ite_eq_right (Ne.symm hy), Nat.cast_zero, zero_mul])
        (fun hnot ↦ absurd (Finset.mem_univ x) hnot), hx, Finsupp.single_eq_same, Nat.cast_one,
        one_mul]
    rw [hchr] at hchar
    have hxc := eq_of_dvd_pow_sub_pow hp x.1.isLt hc hchar
    have h0 := hfree dd hdd le_rfl
    have hpos : 0 < d (x.1 : ℕ) := Fin.pos x.2
    rw [hxc] at hpos
    omega

/-- **The weight minimum for an unoccupied target row.** Let `s₀` be an occupied row whose next
`dd ≥ 1` rows are unoccupied. An exponent with the character of the row `c = s₀ + dd` has weight
at least `ρ c`. -/
theorem radius_le_coordWeight_of_free (hp : 2 ≤ p) (ram : ℕ) (s₀ : Occ h d) {dd : ℕ}
    (hdd : 1 ≤ dd) (hfree : ∀ n, 1 ≤ n → n ≤ dd → d (((s₀.1 : ℕ) + n) % h) = 0)
    (a : Coord h d →₀ ℕ)
    (hchar : ((p : ℤ) ^ h - 1) ∣
      (∑ x : Coord h d, (a x : ℤ) * (p : ℤ) ^ (x.1 : ℕ)) - (p : ℤ) ^ (((s₀.1 : ℕ) + dd) % h)) :
    New.CarryWeight.radius p h (rowCost d ram) (((s₀.1 : ℕ) + dd) % h) ≤
      coordWeight h d (New.CarryWeight.radius p h (rowCost d ram)) (1 / (ram : ℚ))
        (toFamily d a) := by
  have hh : 0 < h := Fin.pos s₀.1
  have h2 := two_le_sum_of_character hp s₀ hdd hfree a hchar
  have hW := radius_add_le_coordWeight hp hh d ram (Nat.mod_lt ((s₀.1 : ℕ) + dd) hh)
    (toFamily d a) h2 (by rw [character_toFamily]; exact hchar)
  have h0 : rowCost d ram (((s₀.1 : ℕ) + dd) % h) = 0 := by
    unfold rowCost
    rw [hfree dd hdd le_rfl, Nat.cast_zero, zero_div]
  rw [h0, add_zero] at hW
  exact hW

/-- **The minimum is attained only by `X_(s₀,0) ^ p ^ dd`.** Let `s₀` be an occupied row whose
next `dd ≥ 1` rows are unoccupied. An exponent with the character of the row `c = s₀ + dd` has
weight exactly `ρ c` if and only if it is the exponent of `X_(s₀,0) ^ p ^ dd`. -/
theorem coordWeight_eq_radius_iff_of_free (hp : 2 ≤ p) {ram : ℕ} (hram : 0 < ram)
    (s₀ : Occ h d) {dd : ℕ} (hdd : 1 ≤ dd)
    (hfree : ∀ n, 1 ≤ n → n ≤ dd → d (((s₀.1 : ℕ) + n) % h) = 0) (a : Coord h d →₀ ℕ)
    (hchar : ((p : ℤ) ^ h - 1) ∣
      (∑ x : Coord h d, (a x : ℤ) * (p : ℤ) ^ (x.1 : ℕ)) - (p : ℤ) ^ (((s₀.1 : ℕ) + dd) % h)) :
    coordWeight h d (New.CarryWeight.radius p h (rowCost d ram)) (1 / (ram : ℚ))
        (toFamily d a) =
      New.CarryWeight.radius p h (rowCost d ram) (((s₀.1 : ℕ) + dd) % h) ↔
      a = Finsupp.single (top s₀) (p ^ dd) := by
  classical
  constructor
  swap
  · rintro rfl
    exact coordWeight_single hp ram s₀ hfree
  intro heq
  have hh : 0 < h := Fin.pos s₀.1
  have hddh := lt_of_free s₀ hfree
  have hj : ((s₀.1 : ℕ) + dd) % h < h := Nat.mod_lt _ hh
  have h2 := two_le_sum_of_character hp s₀ hdd hfree a hchar
  have h0 : rowCost d ram (((s₀.1 : ℕ) + dd) % h) = 0 := by
    unfold rowCost
    rw [hfree dd hdd le_rfl, Nat.cast_zero, zero_div]
  have hpos := radius_pos_of_free hp hram s₀ hfree
  have hr : (0 : ℚ) < 1 / (ram : ℚ) := one_div_pos.mpr (by exact_mod_cast hram)
  obtain ⟨g, hg1, hgh, hb0, hun, hpow, hz⟩ :=
    eq_pow_prev_of_coordWeight_eq hp hh _ (rowCost d ram)
      (fun i _ ↦ New.CarryWeight.mul_radius hp hh _ i) (fun i _ ↦ rowCost_nonneg d ram i) hj
      (by rw [h0, add_zero]; exact hpos) d (fun s _ ↦ rowCost_pos_iff d hram s) hr
      (toFamily d a) h2 (by rw [character_toFamily]; exact hchar)
      (by rw [h0, add_zero]; exact heq)
  have hd0 : 0 < d ((((s₀.1 : ℕ) + dd) % h + h - g % h) % h) :=
    (rowCost_pos_iff d hram _).mpr hb0
  have hun' : ∀ k, 0 < k → k < g →
      d (((((s₀.1 : ℕ) + dd) % h + h - g % h) % h + k) % h) = 0 := fun k hk0 hkg ↦
    (rowCost_eq_zero_iff d hram _).mp (hun k hk0 hkg)
  have hidx : (((s₀.1 : ℕ) + dd) % h + h - dd % h) % h = (s₀.1 : ℕ) :=
    prev_add_mod_eq s₀.1.isLt hddh
  have hgd : g = dd := by
    refine le_antisymm (prev_le hj hdd hddh.le hgh (by rw [hidx]; exact s₀.2) hun')
      (prev_le hj hg1 hgh hddh.le hd0 fun k hk0 hkd ↦ ?_)
    rw [hidx]
    exact hfree k hk0 hkd.le
  rw [hgd, hidx] at hpow hz
  refine Finsupp.ext fun x ↦ ?_
  by_cases hx : (x.1 : ℕ) = (s₀.1 : ℕ) ∧ (x.2 : ℕ) = 0
  · have hxc : x = top s₀ := coord_ext hx.1 hx.2
    rw [hxc, Finsupp.single_eq_same, ← hpow]
    exact (toFamily_apply a (top s₀)).symm
  · have hxne : ¬ top s₀ = x := by
      intro hc
      apply hx
      rw [← hc]
      exact ⟨rfl, rfl⟩
    rw [Finsupp.single_apply, ite_eq_right hxne, ← toFamily_apply a x]
    refine hz _ x.1.isLt _ x.2.isLt ?_
    by_contra hcon
    exact hx ⟨not_not.mp fun h1 ↦ hcon (Or.inl h1), not_not.mp fun h3 ↦ hcon (Or.inr h3)⟩

end Arithmetic

/-! ### Part 2: the scaled defect, given its character -/

section Defect

variable {p h : ℕ} {d : ℕ → ℕ} {K : Type*} [NormedField K]

/-- **The scaled defect has at most one unit monomial, given its character.** Let `s₀` be an
occupied row whose next `dd ≥ 1` rows are unoccupied and `c = s₀ + dd`. Let `Dt` be an integral
series in the marked parameters, `cj` a scalar with `‖cj‖ · ‖lam (s₀,0)‖ ^ p ^ dd = 1`, and
`Ds = cj · Dt(lam · Y)`. If the coefficients of `Ds` at the exponents which do not have the
character of the row `c` have norm below one, then `Ds` is integral and every coefficient of `Ds`
other than the one at `Y_(s₀,0) ^ p ^ dd` has norm below one.

Indeed the coefficient of `Ds` at `a` has norm at most `‖cj‖ · p ^ (-weight a)`, and
`‖cj‖ = p ^ (ρ c)`; for `a` with the character of `c` the weight is at least `ρ c`, with equality
only for the exponent of `Y_(s₀,0) ^ p ^ dd`. -/
theorem norm_coeff_scaled_defect_of_character (hp : 2 ≤ p) {ram : ℕ} (hram : 0 < ram)
    {t : ℕ → K} {π0 : K} (hπ : ‖π0‖ = (p : ℝ) ^ (-(1 / (ram : ℝ))))
    (ht : ∀ s < h, 0 < d s →
      ‖t s‖ = (p : ℝ) ^ (-((New.CarryWeight.radius p h (rowCost d ram) s : ℚ) : ℝ)))
    (s₀ : Occ h d) {dd : ℕ} (hdd : 1 ≤ dd)
    (hfree : ∀ n, 1 ≤ n → n ≤ dd → d (((s₀.1 : ℕ) + n) % h) = 0)
    {Dt : MvPowerSeries (Coord h d) K} (hDt : ∀ a, ‖coeff a Dt‖ ≤ 1) {cj : K}
    (hcj : ‖cj‖ * ‖lam t π0 (top s₀)‖ ^ p ^ dd = 1)
    (hchar : ∀ a : Coord h d →₀ ℕ, ¬ (((p : ℤ) ^ h - 1) ∣
      (∑ x : Coord h d, (a x : ℤ) * (p : ℤ) ^ (x.1 : ℕ)) - (p : ℤ) ^ (((s₀.1 : ℕ) + dd) % h)) →
      ‖coeff a (C cj * rescale (lam t π0) Dt)‖ < 1) :
    (∀ a, ‖coeff a (C cj * rescale (lam t π0) Dt)‖ ≤ 1) ∧
      ∀ a, a ≠ Finsupp.single (top s₀) (p ^ dd) →
        ‖coeff a (C cj * rescale (lam t π0) Dt)‖ < 1 := by
  classical
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
  have hcj' : ‖cj‖ * (p : ℝ) ^
      (-((New.CarryWeight.radius p h (rowCost d ram) (((s₀.1 : ℕ) + dd) % h) : ℚ) : ℝ)) = 1 := by
    have h1 := norm_prod_lam hp hπ ht (Finsupp.single (top s₀) (p ^ dd))
    rw [Finsupp.prod_single_index (h := fun (y : Coord h d) (n : ℕ) ↦ lam t π0 y ^ n)
      (pow_zero _), norm_pow, coordWeight_single hp ram s₀ hfree] at h1
    rw [← h1]
    exact hcj
  have hcjpos : 0 < ‖cj‖ := by
    by_contra h0
    have h1 : ‖cj‖ = 0 := le_antisymm (not_lt.mp h0) (norm_nonneg _)
    rw [h1, zero_mul] at hcj'
    exact zero_ne_one hcj'
  have key : ∀ a : Coord h d →₀ ℕ, ‖coeff a (C cj * rescale (lam t π0) Dt)‖ ≤
      ‖cj‖ * (p : ℝ) ^ (-((coordWeight h d (New.CarryWeight.radius p h (rowCost d ram))
        (1 / (ram : ℚ)) (toFamily d a) : ℚ) : ℝ)) := fun a ↦ by
    rw [coeff_C_mul, coeff_rescale, norm_mul, norm_mul, norm_prod_lam hp hπ ht a]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (Real.rpow_nonneg hp0.le _) (hDt a)) (norm_nonneg _)
  refine ⟨fun a ↦ ?_, fun a ha ↦ ?_⟩
  · by_cases hc : ((p : ℤ) ^ h - 1) ∣
      (∑ x : Coord h d, (a x : ℤ) * (p : ℤ) ^ (x.1 : ℕ)) - (p : ℤ) ^ (((s₀.1 : ℕ) + dd) % h)
    · have hW := radius_le_coordWeight_of_free hp ram s₀ hdd hfree a hc
      exact (key a).trans ((mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hp1.le (neg_le_neg (Rat.cast_le.mpr hW)))
        (norm_nonneg _)).trans_eq hcj')
    · exact (hchar a hc).le
  · by_cases hc : ((p : ℤ) ^ h - 1) ∣
      (∑ x : Coord h d, (a x : ℤ) * (p : ℤ) ^ (x.1 : ℕ)) - (p : ℤ) ^ (((s₀.1 : ℕ) + dd) % h)
    · have hW := radius_le_coordWeight_of_free hp ram s₀ hdd hfree a hc
      have hlt := lt_of_le_of_ne hW fun heq ↦
        ha ((coordWeight_eq_radius_iff_of_free hp hram s₀ hdd hfree a hc).mp heq.symm)
      exact (key a).trans_lt ((mul_lt_mul_of_pos_left
        ((Real.rpow_lt_rpow_left_iff hp1).mpr (neg_lt_neg (Rat.cast_lt.mpr hlt)))
        hcjpos).trans_eq hcj')
    · exact hchar a hc

end Defect

/-! ### Part 3: the character of the defect from an equivariance identity -/

section Roots

variable {K : Type*} [NormedField K]

/-- A primitive `n`-th root of unity, `n ≠ 0`, in a normed field has norm one. -/
theorem norm_eq_one_of_isPrimitiveRoot {n : ℕ} {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (hn0 : n ≠ 0) : ‖ζ‖ = 1 := by
  have h1 : ‖ζ‖ ^ n = 1 := by rw [← norm_pow, hζ.pow_eq_one, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn0).mp h1

variable [IsUltrametricDist K]

/-- Let `ζ` be a primitive `n`-th root of unity in an ultrametric normed field in which `n` has
norm one. If `ζ ^ k ≠ 1` then `1 - ζ ^ k` has norm one: the product of the `1 - ζ ^ l`,
`1 ≤ l < n`, is `n`, and every factor has norm at most one. -/
theorem norm_one_sub_pow_eq_one {n : ℕ} {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (hn : ‖(n : K)‖ = 1) {k : ℕ} (hk : ζ ^ k ≠ 1) : ‖1 - ζ ^ k‖ = 1 := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    rw [Nat.cast_zero, norm_zero] at hn
    exact zero_ne_one hn
  have hζ1 := norm_eq_one_of_isPrimitiveRoot hζ hn0
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hfac : ∀ l : ℕ, ‖1 - ζ ^ l‖ ≤ 1 := fun l ↦ by
    rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le norm_one.le ?_)
    rw [norm_neg, norm_pow, hζ1, one_pow]
  have hmod : ζ ^ k = ζ ^ (k % (m + 1)) := by
    conv_lhs => rw [← Nat.div_add_mod k (m + 1), pow_add, pow_mul, hζ.pow_eq_one, one_pow,
      one_mul]
  have hk0 : k % (m + 1) ≠ 0 := fun h0 ↦ hk (by rw [hmod, h0, pow_zero])
  obtain ⟨l, hl⟩ : ∃ l, k % (m + 1) = l + 1 := ⟨k % (m + 1) - 1, by omega⟩
  have hlm : l ∈ Finset.range m :=
    Finset.mem_range.mpr (by have := Nat.mod_lt k (by omega : 0 < m + 1); omega)
  have hprod := hζ.prod_one_sub_pow_eq_order
  have hsplit := Finset.mul_prod_erase (Finset.range m) (fun i ↦ 1 - ζ ^ (i + 1)) hlm
  have hrest : ‖∏ i ∈ (Finset.range m).erase l, (1 - ζ ^ (i + 1))‖ ≤ 1 := by
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun i _ ↦ norm_nonneg _) fun i _ ↦ hfac (i + 1)
  have hone : ‖1 - ζ ^ (l + 1)‖ * ‖∏ i ∈ (Finset.range m).erase l, (1 - ζ ^ (i + 1))‖ = 1 := by
    rw [← norm_mul, hsplit, hprod]
    exact_mod_cast hn
  rw [hmod, hl]
  refine le_antisymm (hfac _) ?_
  calc (1 : ℝ) = ‖1 - ζ ^ (l + 1)‖ * ‖∏ i ∈ (Finset.range m).erase l, (1 - ζ ^ (i + 1))‖ :=
        hone.symm
    _ ≤ ‖1 - ζ ^ (l + 1)‖ * 1 := mul_le_mul_of_nonneg_left hrest (norm_nonneg _)
    _ = ‖1 - ζ ^ (l + 1)‖ := mul_one _

/-- Let `ζ` be a primitive `n`-th root of unity in an ultrametric normed field in which `n` has
norm one. Two distinct powers of `ζ` differ by an element of norm one. -/
theorem norm_pow_sub_pow_eq_one {n : ℕ} {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (hn : ‖(n : K)‖ = 1) {i j : ℕ} (hij : ζ ^ i ≠ ζ ^ j) : ‖ζ ^ i - ζ ^ j‖ = 1 := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    rw [Nat.cast_zero, norm_zero] at hn
    exact zero_ne_one hn
  have hζ1 := norm_eq_one_of_isPrimitiveRoot hζ hn0
  have hmul : ζ ^ i = ζ ^ j * ζ ^ (i + (n - 1) * j) := by
    have h1 : j + (i + (n - 1) * j) = i + n * j := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [Nat.add_sub_cancel]
      ring
    rw [← pow_add, h1, pow_add, pow_mul, hζ.pow_eq_one, one_pow, mul_one]
  have hne : ζ ^ (i + (n - 1) * j) ≠ 1 := fun h1 ↦ hij (by rw [hmul, h1, mul_one])
  have h1 := norm_one_sub_pow_eq_one hζ hn hne
  have h3 : ζ ^ i - ζ ^ j = -(ζ ^ j * (1 - ζ ^ (i + (n - 1) * j))) := by
    linear_combination hmul
  rw [h3, norm_neg, norm_mul, h1, mul_one, norm_pow, hζ1, one_pow]

end Roots

section Substitution

variable {σ τ : Type*}

/-- Substituting `w y · X y` for every variable `X y` is the rescaling of the variables by the
family `w`. -/
theorem subst_C_mul_X_fam {R : Type*} [CommRing R] (w : σ → R) (f : MvPowerSeries σ R) :
    f.subst (fun y ↦ C (w y) * (X y : MvPowerSeries σ R)) = rescale w f := by
  rw [rescale_eq_subst]
  refine congrArg (fun a ↦ subst a f) (funext fun y ↦ ?_)
  rw [Pi.smul_apply', smul_eq_C_mul]

/-- Let `g` be an integral series with zero constant term, `W` an integral family and `c` a
scalar of norm at most one. Then the coefficients of `g ∘ (c · W)` have norm at most `‖c‖`: the
term of `g` at an exponent `e ≠ 0` contributes `c ^ |e|` times an integral series. -/
theorem norm_coeff_subst_C_mul_le {K : Type*} [NormedField K] [IsUltrametricDist K] [Finite τ]
    {c : K} (hc : ‖c‖ ≤ 1) {W : τ → MvPowerSeries σ K} (hW : ∀ x a, ‖coeff a (W x)‖ ≤ 1)
    (hs : HasSubst fun x ↦ C c * W x) {g : MvPowerSeries τ K} (hg : ∀ e, ‖coeff e g‖ ≤ 1)
    (hg0 : constantCoeff g = 0) (a : σ →₀ ℕ) :
    ‖coeff a (g.subst fun x ↦ C c * W x)‖ ≤ ‖c‖ := by
  classical
  rw [coeff_subst hs, finsum_eq_sum _ (coeff_subst_finite hs g a)]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun e _ ↦ ?_
  by_cases he : e = 0
  · rw [he, coeff_zero_eq_constantCoeff_apply, hg0, zero_smul, norm_zero]
    exact norm_nonneg _
  · have hprod : (e.prod fun s k ↦ (C c * W s) ^ k) =
        C (c ^ e.degree) * e.prod fun s k ↦ W s ^ k := by
      unfold Finsupp.prod
      simp_rw [mul_pow]
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_apply, map_pow]
    have hdeg : 1 ≤ e.degree :=
      Nat.one_le_iff_ne_zero.mpr fun h0 ↦ he ((Finsupp.degree_eq_zero_iff e).mp h0)
    have h1 : ‖c‖ ^ e.degree ≤ ‖c‖ := pow_le_of_le_one (norm_nonneg c) hc (by omega)
    have h2 := Tate.Evaluation.norm_coeff_finsupp_prod_le hW e a
    rw [hprod, smul_eq_mul, coeff_C_mul, norm_mul, norm_mul, norm_pow]
    calc ‖coeff e g‖ * (‖c‖ ^ e.degree * ‖coeff a (e.prod fun s k ↦ W s ^ k)‖)
        ≤ 1 * (‖c‖ * 1) := mul_le_mul (hg e)
          (mul_le_mul h1 h2 (norm_nonneg _) (norm_nonneg _))
          (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)) zero_le_one
      _ = ‖c‖ := by rw [one_mul, mul_one]

end Substitution

section Equivariance

variable {p h : ℕ} {d : ℕ → ℕ} {K : Type*} [NormedField K] [IsUltrametricDist K]

/-- **The scaled defect has at most one unit monomial, from an equivariance identity.** Let
`s₀` be an occupied row whose next `dd ≥ 1` rows are unoccupied and `c = s₀ + dd`. Let `G` be
the family of coordinate series of `[p]` in the marked parameters, whose scaled family is `p`
times an integral family `Wp`. Let `Dt` and `g` be integral series, `g` with zero constant term,
`ζ` a primitive `(p ^ h - 1)`-th root of unity, and suppose

`Dt ∘ (ζ ^ p ^ (row of x) · X_x) − ζ ^ p ^ c · Dt = p · g − g ∘ G`.

Let `cj` be a scalar with `‖cj‖ · ‖lam (s₀,0)‖ ^ p ^ dd = 1` and `‖cj · p‖ < 1`. Then
`Ds = cj · Dt(lam · Y)` is integral and every coefficient of `Ds` other than the one at
`Y_(s₀,0) ^ p ^ dd` has norm below one.

Indeed at an exponent `a` which does not have the character of the row `c` the left side has
the coefficient `u · coeff a Dt` with `u = ζ ^ N − ζ ^ p ^ c` of norm one, and the right side,
read in the scaled variables and multiplied by `cj`, has coefficients of norm at most
`‖cj · p‖`. -/
theorem norm_coeff_scaled_defect_of_equivariance [hpf : Fact p.Prime] {ram : ℕ}
    (hram : 0 < ram) {t : ℕ → K} {π0 : K} (hπ : ‖π0‖ = (p : ℝ) ^ (-(1 / (ram : ℝ))))
    (ht : ∀ s < h, 0 < d s →
      ‖t s‖ = (p : ℝ) ^ (-((New.CarryWeight.radius p h (rowCost d ram) s : ℚ) : ℝ)))
    (hpK : ‖(p : K)‖ < 1) {ζ : K} (hζ : IsPrimitiveRoot ζ (p ^ h - 1))
    {G Wp : Coord h d → MvPowerSeries (Coord h d) K} (hGconst : ∀ x, constantCoeff (G x) = 0)
    (hWp : ∀ x a, ‖coeff a (Wp x)‖ ≤ 1) (hGW : ∀ x, scaled t π0 G x = C (p : K) * Wp x)
    (s₀ : Occ h d) {dd : ℕ} (hdd : 1 ≤ dd)
    (hfree : ∀ n, 1 ≤ n → n ≤ dd → d (((s₀.1 : ℕ) + n) % h) = 0)
    {Dt : MvPowerSeries (Coord h d) K} (hDt : ∀ a, ‖coeff a Dt‖ ≤ 1) {cj : K}
    (hcj : ‖cj‖ * ‖lam t π0 (top s₀)‖ ^ p ^ dd = 1) (hcjp : ‖cj * (p : K)‖ < 1)
    {g : MvPowerSeries (Coord h d) K} (hg : ∀ a, ‖coeff a g‖ ≤ 1) (hg0 : constantCoeff g = 0)
    (hDε : Dt.subst (fun x : Coord h d ↦ C (ζ ^ p ^ (x.1 : ℕ)) * X x) -
        C (ζ ^ p ^ (((s₀.1 : ℕ) + dd) % h)) * Dt = C (p : K) * g - g.subst G) :
    (∀ a, ‖coeff a (C cj * rescale (lam t π0) Dt)‖ ≤ 1) ∧
      ∀ a, a ≠ Finsupp.single (top s₀) (p ^ dd) →
        ‖coeff a (C cj * rescale (lam t π0) Dt)‖ < 1 := by
  classical
  have hp : 2 ≤ p := hpf.out.two_le
  have hh : 0 < h := Fin.pos s₀.1
  refine norm_coeff_scaled_defect_of_character hp hram hπ ht s₀ hdd hfree hDt hcj fun a ha ↦ ?_
  have hl0 : ∀ x : Coord h d, lam t π0 x ≠ 0 := lam_ne_zero hp hπ ht
  have hl1 : ∀ x : Coord h d, ‖lam t π0 x‖ ≤ 1 := fun x ↦
    (Tate.CharacterValuation.norm_lam_lt_one hp hram hπ ht x).le
  have hpn : 1 ≤ p ^ h := Nat.one_le_pow _ _ (by omega)
  -- the character of the monomial `a` under `ε`
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ∑ x : Coord h d, p ^ (x.1 : ℕ) * a x := ⟨_, rfl⟩
  have hprod : (a.prod fun (s : Coord h d) (m : ℕ) ↦ (ζ ^ p ^ (s.1 : ℕ)) ^ m) = ζ ^ N := by
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), hN, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl fun x _ ↦ (pow_mul _ _ _).symm
  have hcoeff : coeff a (Dt.subst fun x : Coord h d ↦ C (ζ ^ p ^ (x.1 : ℕ)) * X x) =
      ζ ^ N * coeff a Dt := by
    rw [subst_C_mul_X_fam, coeff_rescale, hprod]
  have hNint : ((N : ℕ) : ℤ) = ∑ x : Coord h d, (a x : ℤ) * (p : ℤ) ^ (x.1 : ℕ) := by
    rw [hN]
    push_cast
    exact Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
  have hk0 : p ^ h - 1 ≠ 0 := by
    have h1 : p ^ 1 ≤ p ^ h := Nat.pow_le_pow_right (by omega) hh
    rw [pow_one] at h1
    omega
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hk0
  have hne : ζ ^ N ≠ ζ ^ p ^ (((s₀.1 : ℕ) + dd) % h) := by
    intro heq
    apply ha
    have h1 : ζ ^ ((N : ℤ) - ((p ^ (((s₀.1 : ℕ) + dd) % h) : ℕ) : ℤ)) = 1 := by
      rw [zpow_sub₀ hζ0, zpow_natCast, zpow_natCast, heq, div_self (pow_ne_zero _ hζ0)]
    have h3 := (hζ.zpow_eq_one_iff_dvd _).mp h1
    rw [hNint, Nat.cast_sub hpn] at h3
    push_cast at h3
    exact h3
  have hu : ‖ζ ^ N - ζ ^ p ^ (((s₀.1 : ℕ) + dd) % h)‖ = 1 :=
    norm_pow_sub_pow_eq_one hζ
      (Tate.MarkedCharacterValuation.norm_natCast_pow_sub_one (by omega) hh hpK) hne
  -- the identity at the exponent `a`
  have hid := congrArg (coeff a) hDε
  rw [map_sub, map_sub, hcoeff, coeff_C_mul, coeff_C_mul] at hid
  -- the right side in the scaled variables
  have hGs : rescale (lam t π0) (g.subst G) =
      (rescale (lam t π0) g).subst fun x ↦ C (p : K) * Wp x := by
    rw [Tate.RescaleSubst.rescale_subst_eq hl0 hGconst]
    exact congrArg (fun F ↦ subst F (rescale (lam t π0) g)) (funext hGW)
  have hs : HasSubst fun x ↦ C (p : K) * Wp x := by
    have h1 := hasSubst_of_constantCoeff_zero
      (Tate.RescaleSubst.constantCoeff_scaledFam (lam t π0) hGconst)
    rwa [show Tate.RescaleSubst.scaledFam (lam t π0) G = fun x ↦ C (p : K) * Wp x from
      funext hGW] at h1
  have hrg : ∀ e, ‖coeff e (rescale (lam t π0) g)‖ ≤ 1 :=
    Tate.MarkedUnitCoupling.norm_coeff_rescale_le hl1 hg
  have hrg0 : constantCoeff (rescale (lam t π0) g) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, coeff_zero_eq_constantCoeff_apply,
      hg0, mul_zero]
  have hB := norm_coeff_subst_C_mul_le hpK.le hWp hs hrg hrg0 a
  have hkey : (ζ ^ N - ζ ^ p ^ (((s₀.1 : ℕ) + dd) % h)) *
      coeff a (C cj * rescale (lam t π0) Dt) =
      cj * (p : K) * coeff a (rescale (lam t π0) g) -
        cj * coeff a ((rescale (lam t π0) g).subst fun x ↦ C (p : K) * Wp x) := by
    rw [← hGs, coeff_C_mul, coeff_rescale, coeff_rescale, coeff_rescale]
    linear_combination (cj * a.prod fun s m ↦ lam t π0 s ^ m) * hid
  have h1 : ‖cj * (p : K) * coeff a (rescale (lam t π0) g)‖ ≤ ‖cj * (p : K)‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hrg a)
  have h2 : ‖cj * coeff a ((rescale (lam t π0) g).subst fun x ↦ C (p : K) * Wp x)‖ ≤
      ‖cj * (p : K)‖ := by
    rw [norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left hB (norm_nonneg _)
  have h3 : ‖coeff a (C cj * rescale (lam t π0) Dt)‖ =
      ‖(ζ ^ N - ζ ^ p ^ (((s₀.1 : ℕ) + dd) % h)) * coeff a (C cj * rescale (lam t π0) Dt)‖ := by
    rw [norm_mul, hu, one_mul]
  rw [h3, hkey, sub_eq_add_neg]
  exact lt_of_le_of_lt ((IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le h1 (by rw [norm_neg]; exact h2))) hcjp

end Equivariance

end Tate.DefectWeight
