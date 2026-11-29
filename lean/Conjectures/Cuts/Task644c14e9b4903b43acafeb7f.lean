import Mathlib

open Filter
open scoped Topology

/-!
# Cut `L-goldbach-cut-644c14e9b4903b43acafeb7f`

Odd shifts on the route `minor-truncation` (program `correlation`).

Statement: `∀ ε > 0, ∃ N₀, ∀ N h, N₀ ≤ N → 0 < h → h ≤ √N → ¬Even h →
# {p ≤ N : p prime, p + h ≤ N, p + h prime} ≤ ((283/50 + ε) · 𝒞 · N · 𝔖(h)) / (log N)²`,
where `𝒞 = ∏'_{p > 2} (1 − 1/(p−1)²)` and `𝔖(h) = ∏_{p | h, p > 2} (p−1)/(p−2)`.

Method (Mathlib only, no analytic input):

* Parity.  For an odd shift `h > 0` a prime `p` with `p + h` prime must be `p = 2`
  (`p ≠ 2` is odd, so `p + h` is even and `≥ 4`), hence the counted set is a subset of `{2}`
  and its cardinality is at most `1`.  The hypothesis `h ≤ √N` is never needed.
* Main term.  `𝔖(h) ≥ 1` (each Euler factor `(p−1)/(p−2) ≥ 1` for `p ≥ 3`),
  `283/50 + ε > 0`, and `𝒞 > 0`: the factors are positive and `∑_p 1/(p−1)²` converges,
  so `∏' (1 + f p) ≠ 0` by `tprod_one_add_ne_zero_of_summable`, while `tprod_nonneg`
  gives `𝒞 ≥ 0`.
* Growth.  `(log N)² / N → 0` (`tendsto_pow_log_div_mul_add_atTop`), so for `N` beyond an
  explicit threshold `(log N)² ≤ (283/50 + ε)·𝒞·N`, which makes the right-hand side `≥ 1`.
-/

namespace Conjectures.Cuts.Task644c14e9b4903b43acafeb7f_aux

/-- One Euler factor of the twin constant: `1 − 1/(p−1)²` at the odd primes, `1` elsewhere. -/
private noncomputable def twinFactor (p : ℕ) : ℝ :=
  if Nat.Prime p ∧ (2 : ℕ) < p then (1 : ℝ) - (1 : ℝ) / ((p : ℝ) - 1) ^ (2 : ℕ) else 1

private theorem factor_pos {p : ℕ} (hp : Nat.Prime p ∧ (2 : ℕ) < p) :
    (0 : ℝ) < (1 : ℝ) - (1 : ℝ) / ((p : ℝ) - 1) ^ (2 : ℕ) := by
  have hp3 : (3 : ℕ) ≤ p := by omega
  have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
  have hsq : (0 : ℝ) < ((p : ℝ) - 1) ^ (2 : ℕ) := by nlinarith
  have hgt : (1 : ℝ) < ((p : ℝ) - 1) ^ (2 : ℕ) := by nlinarith
  have hlt : (1 : ℝ) / ((p : ℝ) - 1) ^ (2 : ℕ) < 1 := by
    rw [div_lt_one hsq]
    exact hgt
  linarith

private theorem twinFactor_pos (p : ℕ) : 0 < twinFactor p := by
  unfold twinFactor
  split_ifs with h
  · exact factor_pos h
  · norm_num

/-- The summable error term of the twin constant. -/
private noncomputable def twinErr (p : ℕ) : ℝ :=
  if Nat.Prime p ∧ (2 : ℕ) < p then -(1 : ℝ) / ((p : ℝ) - 1) ^ (2 : ℕ) else 0

private theorem twinFactor_eq_one_add (p : ℕ) : twinFactor p = 1 + twinErr p := by
  unfold twinFactor twinErr
  split_ifs <;> ring

private theorem norm_twinErr (p : ℕ) :
    ‖twinErr p‖ = if Nat.Prime p ∧ (2 : ℕ) < p then (1 : ℝ) / ((p : ℝ) - 1) ^ (2 : ℕ) else 0 := by
  unfold twinErr
  split_ifs with h
  · have hpos : (0 : ℝ) < (1 : ℝ) / ((p : ℝ) - 1) ^ (2 : ℕ) := by
      have := factor_pos h
      have hsq : (0 : ℝ) < ((p : ℝ) - 1) ^ (2 : ℕ) := by
        have hp3 : (3 : ℕ) ≤ p := by omega
        have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
        nlinarith
      positivity
    rw [neg_div, norm_neg, Real.norm_eq_abs, abs_of_pos hpos]
  · simp

private theorem summable_twinErr : Summable (fun p : ℕ => ‖twinErr p‖) := by
  have hsum : Summable (fun p : ℕ => (4 : ℝ) / ((p : ℝ)) ^ (2 : ℕ)) :=
    ((Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).mul_left 4).congr fun _ => by ring
  have hmain : Summable (fun p : ℕ => if Nat.Prime p ∧ (2 : ℕ) < p then
      (1 : ℝ) / ((p : ℝ) - 1) ^ (2 : ℕ) else 0) := by
    refine Summable.of_nonneg_of_le (fun p => ?_) (fun p => ?_) hsum
    · split_ifs
      · positivity
      · norm_num
    · by_cases h : Nat.Prime p ∧ (2 : ℕ) < p
      · have hp2 : (2 : ℕ) ≤ p := by omega
        have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
        have h1 : (0 : ℝ) < ((p : ℝ) - 1) ^ (2 : ℕ) := by nlinarith
        have h2 : (0 : ℝ) < ((p : ℝ)) ^ (2 : ℕ) := by positivity
        have h3 : ((p : ℝ)) ^ (2 : ℕ) ≤ 4 * ((p : ℝ) - 1) ^ (2 : ℕ) := by nlinarith
        have hlt : (1 : ℝ) / ((p : ℝ) - 1) ^ (2 : ℕ) ≤ 4 / ((p : ℝ)) ^ (2 : ℕ) := by
          rw [div_le_div_iff₀ h1 h2]
          linarith
        simpa [h] using hlt
      · have hpos : (0 : ℝ) ≤ (4 : ℝ) / ((p : ℝ)) ^ (2 : ℕ) := by positivity
        simpa [h] using hpos
  simpa only [norm_twinErr] using hmain

/-- The twin constant is strictly positive. -/
private theorem twinProd_pos :
    (0 : ℝ) < ∏' (p : ℕ), if Nat.Prime p ∧ (2 : ℕ) < p then
      (1 : ℝ) - (1 : ℝ) / ((p : ℝ) - 1) ^ (2 : ℕ) else 1 := by
  have hprod : (∏' (p : ℕ), if Nat.Prime p ∧ (2 : ℕ) < p then
      (1 : ℝ) - (1 : ℝ) / ((p : ℝ) - 1) ^ (2 : ℕ) else 1) = ∏' p : ℕ, (1 + twinErr p) := by
    refine tprod_congr fun p => ?_
    exact twinFactor_eq_one_add p
  have hne : (∏' p : ℕ, (1 + twinErr p)) ≠ 0 := by
    refine tprod_one_add_ne_zero_of_summable (f := twinErr) (fun p => ?_) summable_twinErr
    have := twinFactor_pos p
    rw [twinFactor_eq_one_add p] at this
    exact this.ne'
  have hnonneg : (0 : ℝ) ≤ ∏' p : ℕ, (1 + twinErr p) := by
    refine tprod_nonneg fun p => ?_
    have := twinFactor_pos p
    rw [twinFactor_eq_one_add p] at this
    exact this.le
  rw [hprod]
  exact lt_of_le_of_ne hnonneg (Ne.symm hne)

private theorem one_le_prod_of_one_le {s : Finset ℕ} {f : ℕ → ℝ} (h : ∀ p ∈ s, 1 ≤ f p) :
    (1 : ℝ) ≤ ∏ p ∈ s, f p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h1 : (1 : ℝ) ≤ f a := h a (Finset.mem_insert_self a s)
    have h2 : (1 : ℝ) ≤ ∏ p ∈ s, f p := ih fun p hp => h p (Finset.mem_insert_of_mem hp)
    nlinarith

/-- The local singular factor of an odd shift is at least `1`. -/
private theorem singular_ge_one (h : ℕ) :
    (1 : ℝ) ≤ ∏ p ∈ h.primeFactors with (2 : ℕ) < p, ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
  refine one_le_prod_of_one_le fun p hp => ?_
  rw [Finset.mem_filter] at hp
  have hpR : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp.2
  have hden : (0 : ℝ) < (p : ℝ) - 2 := by linarith
  rw [le_div_iff₀ hden]
  linarith

/-- With an odd shift, both `p` and `p + h` can be prime only for `p = 2`. -/
private theorem card_le_one {N h : ℕ} (hh : 0 < h) (hodd : ¬Even h) :
    {p ∈ Finset.range (N + 1) | Nat.Prime p ∧ p + h ≤ N ∧ Nat.Prime (p + h)}.card ≤ 1 := by
  have hOdd : Odd h := Nat.not_even_iff_odd.mp hodd
  refine Finset.card_le_one.mpr fun a ha b hb => ?_
  rw [Finset.mem_filter] at ha hb
  have ha2 : a = 2 := by
    by_contra hne
    have hpa : Nat.Prime a := ha.2.1
    have haOdd : Odd a := hpa.odd_of_ne_two hne
    have hEven : Even (a + h) := haOdd.add_odd hOdd
    have hpr : Nat.Prime (a + h) := ha.2.2.2
    have heq : a + h = 2 := hpr.even_iff.mp hEven
    have h3 : 3 ≤ a := by
      have := hpa.two_le
      omega
    omega
  have hb2 : b = 2 := by
    by_contra hne
    have hpb : Nat.Prime b := hb.2.1
    have hbOdd : Odd b := hpb.odd_of_ne_two hne
    have hEven : Even (b + h) := hbOdd.add_odd hOdd
    have hpr : Nat.Prime (b + h) := hb.2.2.2
    have heq : b + h = 2 := hpr.even_iff.mp hEven
    have h3 : 3 ≤ b := by
      have := hpb.two_le
      omega
    omega
  rw [ha2, hb2]

end Conjectures.Cuts.Task644c14e9b4903b43acafeb7f_aux

open Conjectures.Cuts.Task644c14e9b4903b43acafeb7f_aux

theorem Conjectures.Cuts.Task644c14e9b4903b43acafeb7f :
    ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℕ), ∀ (x4 x5 : ℕ), x3 ≤ x4 → (0 : ℕ) < x5 → x5 ≤ x4.sqrt → ¬Even x5 → ↑{x10 ∈ Finset.range (x4 + (1 : ℕ)) | Nat.Prime x10 ∧ x10 + x5 ≤ x4 ∧ Nat.Prime (x10 + x5)}.card ≤ ((((283 / 50 : ℝ) + x1) * ∏' (x10 : ℕ), if Nat.Prime x10 ∧ (2 : ℕ) < x10 then (1 : ℝ) - (1 : ℝ) / (↑x10 - (1 : ℝ)) ^ (2 : ℕ) else (1 : ℝ)) * ↑x4 * ∏ x10 ∈ x5.primeFactors with (2 : ℕ) < x10, (↑x10 - (1 : ℝ)) / (↑x10 - (2 : ℝ))) / Real.log ↑x4 ^ (2 : ℕ) := by
  intro x1 hx1
  have hP := twinProd_pos
  have hA : (0 : ℝ) < (283 / 50 + x1) *
      ∏' (p : ℕ), if Nat.Prime p ∧ (2 : ℕ) < p then
        (1 : ℝ) - (1 : ℝ) / ((p : ℝ) - 1) ^ (2 : ℕ) else 1 := by
    have : (0 : ℝ) < (283 / 50 + x1) := by linarith
    exact mul_pos this hP
  have hconv : Tendsto (fun x : ℝ => Real.log x ^ (2 : ℕ) / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  have hev : ∀ᶠ x : ℝ in atTop, Real.log x ^ (2 : ℕ) / x <
      (283 / 50 + x1) * ∏' (p : ℕ), if Nat.Prime p ∧ (2 : ℕ) < p then
        (1 : ℝ) - (1 : ℝ) / ((p : ℝ) - 1) ^ (2 : ℕ) else 1 :=
    hconv.eventually (Iio_mem_nhds hA)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max ⌈N⌉₊ 3, ?_⟩
  intro x4 x5 hx4 hpos hsqrt hodd
  have hx4nat : (3 : ℕ) ≤ x4 := by omega
  have hx4R : (3 : ℝ) ≤ (x4 : ℝ) := by exact_mod_cast hx4nat
  have hx4pos : (0 : ℝ) < (x4 : ℝ) := by linarith
  have hlogpos : 0 < Real.log (x4 : ℝ) := Real.log_pos (by linarith)
  have hlog2 : (0 : ℝ) < Real.log (x4 : ℝ) ^ (2 : ℕ) := by positivity
  have hNle : N ≤ (x4 : ℝ) := by
    have h1 : ⌈N⌉₊ ≤ x4 := by omega
    exact le_trans (Nat.le_ceil N) (by exact_mod_cast h1)
  have hlt := hN (x4 : ℝ) hNle
  rw [div_lt_iff₀ hx4pos] at hlt
  have hQ := singular_ge_one x5
  have hstep : (283 / 50 + x1) *
      (∏' (p : ℕ), if Nat.Prime p ∧ (2 : ℕ) < p then
        (1 : ℝ) - (1 : ℝ) / ((p : ℝ) - 1) ^ (2 : ℕ) else 1) * (x4 : ℝ) ≤
      (283 / 50 + x1) *
      (∏' (p : ℕ), if Nat.Prime p ∧ (2 : ℕ) < p then
        (1 : ℝ) - (1 : ℝ) / ((p : ℝ) - 1) ^ (2 : ℕ) else 1) * (x4 : ℝ) *
      ∏ p ∈ x5.primeFactors with (2 : ℕ) < p, ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
    calc _ = (283 / 50 + x1) *
        (∏' (p : ℕ), if Nat.Prime p ∧ (2 : ℕ) < p then
          (1 : ℝ) - (1 : ℝ) / ((p : ℝ) - 1) ^ (2 : ℕ) else 1) * (x4 : ℝ) * 1 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hQ (by positivity)
  have hRHS : (1 : ℝ) ≤ ((((283 / 50 : ℝ) + x1) * ∏' (x10 : ℕ), if Nat.Prime x10 ∧ (2 : ℕ) < x10 then (1 : ℝ) - (1 : ℝ) / (↑x10 - (1 : ℝ)) ^ (2 : ℕ) else (1 : ℝ)) * ↑x4 * ∏ x10 ∈ x5.primeFactors with (2 : ℕ) < x10, (↑x10 - (1 : ℝ)) / (↑x10 - (2 : ℝ))) / Real.log ↑x4 ^ (2 : ℕ) := by
    rw [le_div_iff₀ hlog2]
    linarith
  have hcard : {p ∈ Finset.range (x4 + 1) | Nat.Prime p ∧ p + x5 ≤ x4 ∧ Nat.Prime (p + x5)}.card ≤ 1 :=
    card_le_one hpos hodd
  exact le_trans (by exact_mod_cast hcard) hRHS
