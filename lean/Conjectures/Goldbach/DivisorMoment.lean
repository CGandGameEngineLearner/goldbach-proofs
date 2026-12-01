/-
Divisor second moment: `Σ_{n ≤ x} τ(n)² ≪ x (log x)³`.

The proof follows the elementary gcd/totient route:

1. `τ(n)²` counts ordered pairs `(d, e)` of divisors of `n`.
2. Exchange the order of summation: each pair `(d, e)` contributes the number
   of multiples of `lcm(d, e)` up to `x`, namely `⌊x / lcm(d, e)⌋`.
3. Using `gcd(d, e) * lcm(d, e) = d * e`, this is bounded by
   `x · gcd(d, e) / (d · e)`.
4. The totient identity `gcd(d, e) = Σ_{g | gcd(d, e)} φ(g)` reduces the
   remaining double sum to harmonic-number bounds.

The constants are deliberately not optimized; only the growth order matters.
-/

import Mathlib

namespace Conjectures.Goldbach.DivisorMoment

open Finset

/-! ## Harmonic numbers -/

/-- The harmonic sum `H_N = Σ_{k ≤ N} 1/k` is at most `1 + log N`.

This is the standard integral-comparison bound, reused from Mathlib's
`harmonic_le_one_add_log` after casting the rational harmonic number to `ℝ`.
-/
theorem harmonic_le (N : ℕ) :
    ∑ k ∈ Icc 1 N, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (N : ℝ) := by
  have h := harmonic_le_one_add_log N
  simpa [harmonic_eq_sum_Icc, Nat.cast_sum, Rat.cast_inv, Rat.cast_natCast,
    one_div] using h

/-! ## Reindexing multiples of a fixed integer -/

/-- The reciprocal sum over the multiples of `g` up to `x` reindexes by `d = g · k`:
`Σ_{g | d ≤ x} 1/d = (1/g) · Σ_{k ≤ x/g} 1/k`. -/
lemma sum_multiples_reciprocal (x g : ℕ) (hg : 0 < g) :
    ∑ d ∈ (Icc 1 x).filter (fun d => g ∣ d), (1 : ℝ) / (d : ℝ)
      = (1 : ℝ) / (g : ℝ) * ∑ k ∈ Icc 1 (x / g), (1 : ℝ) / (k : ℝ) := by
  set s : Finset ℕ := (Icc 1 x).filter (fun d => g ∣ d) with hs
  set t : Finset ℕ := Icc 1 (x / g) with ht
  have h_main : ∑ d ∈ s, (1 : ℝ) / (d : ℝ)
      = ∑ k ∈ t, (1 : ℝ) / (g : ℝ) * ((1 : ℝ) / (k : ℝ)) := by
    exact Finset.sum_nbij' (fun d => d / g) (fun k => g * k)
      (by
        intro d hd
        have hgd : g ∣ d := (mem_filter.mp hd).2
        have hd1 : 0 < d := by
          have h1 : 1 ≤ d := (mem_Icc.mp (mem_filter.mp hd).1).1
          omega
        have hgd' : g ≤ d := Nat.le_of_dvd hd1 hgd
        have h1 : 1 ≤ d / g := Nat.div_pos hgd' hg
        have h2 : d / g ≤ x / g :=
          Nat.div_le_div_right (mem_Icc.mp (mem_filter.mp hd).1).2
        exact mem_Icc.mpr ⟨h1, h2⟩)
      (by
        intro k hk
        have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
        have hk2 : k ≤ x / g := (mem_Icc.mp hk).2
        have hle : g * k ≤ x := by
          calc g * k ≤ g * (x / g) := by gcongr
               _ ≤ x := Nat.mul_div_le x g
        have hpos : 0 < g * k := mul_pos hg (by omega : 0 < k)
        have hgk1 : 1 ≤ g * k := by omega
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hgk1, hle⟩, dvd_mul_right g k⟩)
      (by intro d hd; exact Nat.mul_div_cancel' (mem_filter.mp hd).2)
      (by intro k _; exact Nat.mul_div_cancel_left k hg)
      (by
        intro d hd
        have hgd : g ∣ d := (mem_filter.mp hd).2
        set k := d / g with hkdef
        have hdeq : d = g * k := (Nat.mul_div_cancel' hgd).symm
        rw [hdeq]
        simp only [Nat.cast_mul, div_eq_mul_inv, mul_inv, one_mul])
  rw [h_main, Finset.mul_sum]

/-! ## Reordering a triple sum over divisibility -/

/-- Swap the divisor index `g` to the outside of the `d, e` sums:
`Σ_{d,e} Σ_{g | d, g | e} w(d,e,g) = Σ_{g} Σ_{d | g} Σ_{e | g} w(d,e,g)`. -/
lemma triple_swap (x : ℕ) (w : ℕ → ℕ → ℕ → ℝ) :
    ∑ d ∈ Icc 1 x, ∑ e ∈ Icc 1 x,
      ∑ g ∈ (Icc 1 x).filter (fun g => g ∣ d ∧ g ∣ e), w d e g
  = ∑ g ∈ Icc 1 x,
      ∑ d ∈ (Icc 1 x).filter (fun d => g ∣ d),
        ∑ e ∈ (Icc 1 x).filter (fun e => g ∣ e), w d e g := by
  set D : Finset ℕ := Icc 1 x with hD
  let F (d e : ℕ) : Finset ℕ := D.filter fun g => g ∣ d ∧ g ∣ e
  let P (g : ℕ) : Finset (ℕ × ℕ) :=
    (D.filter fun d => g ∣ d) ×ˢ (D.filter fun e => g ∣ e)
  have h1 : ∑ d ∈ D, ∑ e ∈ D, ∑ g ∈ F d e, w d e g
      = ∑ p ∈ D ×ˢ D, ∑ g ∈ F p.1 p.2, w p.1 p.2 g := by
    rw [← Finset.sum_product']
  rw [h1]
  have hcomm : ∑ p ∈ D ×ˢ D, ∑ g ∈ F p.1 p.2, w p.1 p.2 g
      = ∑ g ∈ D, ∑ p ∈ P g, w p.1 p.2 g := by
    apply Finset.sum_comm' (s := D ×ˢ D) (t := fun p => F p.1 p.2) (t' := D)
      (s' := P)
    intro p g
    dsimp only [F, P]
    simp only [mem_product, mem_filter, and_assoc, and_comm, and_left_comm]
  rw [hcomm]
  apply Finset.sum_congr rfl
  intro g _
  let F_d := D.filter fun d => g ∣ d
  let F_e := D.filter fun e => g ∣ e
  dsimp only [P]
  exact Finset.sum_product' (s := F_d) (t := F_e) (f := fun d e => w d e g)

/-! ## The gcd-over-product double sum -/

/-- Sharp bound for `Σ_{d,e ≤ x} gcd(d,e)/(d·e)`, before the loose constant:
the double sum is at most `(1 + log x)³`.

Using `gcd(d,e) = Σ_{g | d, g | e} φ(g)` and reindexing the multiples of `g`,
each `g` contributes `φ(g)/g² · H(x/g)²`. Since `φ(g) ≤ g`, this is at most
`(1/g) · (1 + log x)²`; summing `g ≤ x` with the harmonic bound gives
`(1 + log x)³`.
-/
theorem gcd_div_sum_raw (x : ℕ) :
    ∑ d ∈ Icc 1 x, ∑ e ∈ Icc 1 x,
      (Nat.gcd d e : ℝ) / ((d : ℝ) * (e : ℝ))
    ≤ (1 + Real.log (x : ℝ)) ^ 3 := by
  classical
  set D : Finset ℕ := Icc 1 x with hD
  set X : ℝ := 1 + Real.log (x : ℝ) with hXdef
  -- Step 1: expand `gcd(d,e)` through the totient divisor identity.
  have h_expand : ∀ d ∈ D, ∀ e ∈ D,
      (Nat.gcd d e : ℝ) / ((d : ℝ) * (e : ℝ))
        = ∑ g ∈ D.filter (fun g => g ∣ d ∧ g ∣ e),
            (Nat.totient g : ℝ) / ((d : ℝ) * (e : ℝ)) := by
    intro d hd e he
    have ⟨hd1, hd2⟩ := mem_Icc.mp hd
    have ⟨he1, he2⟩ := mem_Icc.mp he
    have hd0 : d ≠ 0 := by omega
    have he0 : e ≠ 0 := by omega
    have h_gcd : (Nat.gcd d e : ℝ) =
        ∑ g ∈ Nat.divisors (Nat.gcd d e), (Nat.totient g : ℝ) := by
      have h := Nat.sum_totient (Nat.gcd d e)
      exact_mod_cast h.symm
    have hset : Nat.divisors (Nat.gcd d e) =
        D.filter (fun g => g ∣ d ∧ g ∣ e) := by
      ext g
      simp only [Nat.mem_divisors, mem_filter, mem_Icc, hD]
      constructor
      · rintro ⟨hgd, hg0⟩
        have h1 : g ∣ d := dvd_trans hgd (Nat.gcd_dvd_left d e)
        have h2 : g ∣ e := dvd_trans hgd (Nat.gcd_dvd_right d e)
        have hne : g ≠ 0 := ne_zero_of_dvd_ne_zero hg0 hgd
        have hg1 : 1 ≤ g := Nat.pos_iff_ne_zero.mpr hne
        have hd1' : 0 < d := by omega
        have hgd' : g ≤ d := Nat.le_of_dvd hd1' h1
        have hg2 : g ≤ x := hgd'.trans hd2
        exact ⟨⟨hg1, hg2⟩, h1, h2⟩
      · rintro ⟨⟨hg1, hg2⟩, h1, h2⟩
        exact ⟨Nat.dvd_gcd h1 h2, Nat.gcd_ne_zero_left hd0⟩
    rw [h_gcd, hset, Finset.sum_div]
  -- Step 2: pull the divisor index `g` outside the `d, e` sums.
  have h_swap :
      ∑ d ∈ D, ∑ e ∈ D, ∑ g ∈ D.filter (fun g => g ∣ d ∧ g ∣ e),
          (Nat.totient g : ℝ) / ((d : ℝ) * (e : ℝ))
    = ∑ g ∈ D, ∑ d ∈ D.filter (fun d => g ∣ d),
        ∑ e ∈ D.filter (fun e => g ∣ e),
          (Nat.totient g : ℝ) / ((d : ℝ) * (e : ℝ)) :=
    triple_swap x (fun d e g => (Nat.totient g : ℝ) / ((d : ℝ) * (e : ℝ)))
  calc
    ∑ d ∈ D, ∑ e ∈ D, (Nat.gcd d e : ℝ) / ((d : ℝ) * (e : ℝ))
      = ∑ d ∈ D, ∑ e ∈ D, ∑ g ∈ D.filter (fun g => g ∣ d ∧ g ∣ e),
          (Nat.totient g : ℝ) / ((d : ℝ) * (e : ℝ)) := by
        apply Finset.sum_congr rfl
        intro d hd
        apply Finset.sum_congr rfl
        intro e he
        exact h_expand d hd e he
    _ = ∑ g ∈ D, ∑ d ∈ D.filter (fun d => g ∣ d),
          ∑ e ∈ D.filter (fun e => g ∣ e),
            (Nat.totient g : ℝ) / ((d : ℝ) * (e : ℝ)) := h_swap
    _ ≤ ∑ g ∈ D, (1 : ℝ) / (g : ℝ) * X ^ 2 := by
        apply Finset.sum_le_sum
        intro g hg
        have ⟨hg1, hg2⟩ := mem_Icc.mp hg
        have hg0 : 0 < g := by omega
        let F_d := D.filter (fun d => g ∣ d)
        let F_e := D.filter (fun e => g ∣ e)
        let A_d : ℝ := ∑ d ∈ F_d, (1 : ℝ) / (d : ℝ)
        let A_e : ℝ := ∑ e ∈ F_e, (1 : ℝ) / (e : ℝ)
        let H : ℝ := ∑ k ∈ Icc 1 (x / g), (1 : ℝ) / (k : ℝ)
        have hrec_d : A_d = (1 : ℝ) / (g : ℝ) * H :=
          sum_multiples_reciprocal x g hg0
        have hrec_e : A_e = (1 : ℝ) / (g : ℝ) * H :=
          sum_multiples_reciprocal x g hg0
        have hH : H ≤ X := by
          have h1 := harmonic_le (x / g)
          have hdiv1 : 1 ≤ x / g := Nat.div_pos hg2 hg0
          have hpos : 0 < ((x / g : ℕ) : ℝ) := by exact_mod_cast hdiv1
          have hle : ((x / g : ℕ) : ℝ) ≤ (x : ℝ) := by
            exact_mod_cast Nat.div_le_self x g
          have hlog : Real.log ((x / g : ℕ) : ℝ) ≤ Real.log (x : ℝ) :=
            Real.log_le_log hpos hle
          linarith
        have hH2 : H ^ 2 ≤ X ^ 2 := by gcongr
        have hphi : (Nat.totient g : ℝ) ≤ (g : ℝ) := by
          exact_mod_cast Nat.totient_le g
        set c : ℝ := (Nat.totient g : ℝ) with hc
        let f : ℕ → ℝ := fun d => c * ((1 : ℝ) / (d : ℝ))
        let gv : ℕ → ℝ := fun e => (1 : ℝ) / (e : ℝ)
        have hf : ∑ d ∈ F_d, f d = c * A_d := by
          have := Finset.mul_sum F_d (fun d => (1 : ℝ) / (d : ℝ)) c
          simpa [f, A_d] using this.symm
        have hg : ∑ e ∈ F_e, gv e = A_e := rfl
        have hprod :
            (∑ d ∈ F_d, ∑ e ∈ F_e, c / ((d : ℝ) * (e : ℝ)))
              = c * A_d * A_e := by
          have hS : (∑ d ∈ F_d, ∑ e ∈ F_e, c / ((d : ℝ) * (e : ℝ)))
              = ∑ d ∈ F_d, ∑ e ∈ F_e, f d * gv e := by
            apply Finset.sum_congr rfl
            intro d _
            apply Finset.sum_congr rfl
            intro e _
            simp only [f, gv]
            ring
          rw [hS, ← Finset.sum_mul_sum, hf, hg]
        have hgpos : (0 : ℝ) < g := by exact_mod_cast hg0
        have hφdiv : (Nat.totient g : ℝ) / (g : ℝ) ^ 2 ≤ (1 : ℝ) / (g : ℝ) := by
          calc (Nat.totient g : ℝ) / (g : ℝ) ^ 2
            ≤ (g : ℝ) / (g : ℝ) ^ 2 := by gcongr
          _ = (1 : ℝ) / (g : ℝ) := by field_simp [hgpos.ne']
        rw [hprod]
        calc
          (Nat.totient g : ℝ) * A_d * A_e
            = ((Nat.totient g : ℝ) / (g : ℝ) ^ 2) * H ^ 2 := by
              rw [hrec_d, hrec_e]
              ring
          _ ≤ ((Nat.totient g : ℝ) / (g : ℝ) ^ 2) * X ^ 2 :=
              mul_le_mul_of_nonneg_left hH2 (by positivity)
          _ ≤ (1 : ℝ) / (g : ℝ) * X ^ 2 :=
              mul_le_mul_of_nonneg_right hφdiv (by positivity)
    _ = X ^ 2 * ∑ g ∈ D, (1 : ℝ) / (g : ℝ) := by
        have hcomm : ∑ g ∈ D, (1 : ℝ) / (g : ℝ) * X ^ 2
            = ∑ g ∈ D, X ^ 2 * ((1 : ℝ) / (g : ℝ)) := by
          apply Finset.sum_congr rfl
          intro g _
          ring
        rw [hcomm, Finset.mul_sum]
    _ ≤ X ^ 2 * X := by
        gcongr
        exact harmonic_le x
    _ = X ^ 3 := by ring

/-- Bound for `Σ_{d,e ≤ x} gcd(d,e)/(d·e) ≤ 100 · (1 + log x)³`.

The `100` is a loose constant wrapping the sharp bound in `gcd_div_sum_raw`;
only the growth order `(log x)³` matters.
-/
theorem gcd_div_sum_le (x : ℕ) :
    ∑ d ∈ Icc 1 x, ∑ e ∈ Icc 1 x,
      (Nat.gcd d e : ℝ) / ((d : ℝ) * (e : ℝ))
    ≤ 100 * (1 + Real.log (x : ℝ)) ^ 3 := by
  have h := gcd_div_sum_raw x
  have hnonneg : 0 ≤ (1 + Real.log (x : ℝ)) ^ 3 := by positivity
  linarith

/-! ## Counting multiples of a fixed integer -/

/-- The number of positive multiples of `L` not exceeding `x` is `⌊x/L⌋`.

The multiples are bijective with `k ∈ Icc 1 (x/L)` via `n = L · k`.
-/
lemma multiples_card (x L : ℕ) (_hL : 0 < L) :
    ((Icc 1 x).filter (fun n => L ∣ n)).card = x / L := by
  have hset : (Icc 1 x).filter (fun n => L ∣ n)
      = (range (x + 1)).filter (fun k => k ≠ 0 ∧ L ∣ k) := by
    ext k
    simp only [mem_filter, mem_Icc, mem_range]
    omega
  rw [hset]
  exact Nat.card_multiples' x L

/-! ## Expanding `τ(n)²` into ordered divisor pairs -/

/-- `τ(n)²` counts ordered pairs of divisors:
`τ(n)² = Σ_{d|n} Σ_{e|n} 1`.

The square of the divisor-cardinality is the cardinality of the Cartesian
product `divisors n ×ˢ divisors n` (`Finset.card_product`), which is then
uncurried into the double divisor sum.
-/
lemma tau_sq_eq_card_prod (n : ℕ) (hn : 0 < n) :
    ((Nat.divisors n).card : ℝ) ^ 2
      = ∑ d ∈ Nat.divisors n, ∑ e ∈ Nat.divisors n, (1 : ℝ) := by
  let s := Nat.divisors n
  have hcard : (s.card : ℝ) ^ 2 = ((s ×ˢ s).card : ℝ) := by
    rw [Finset.card_product]
    simp [Nat.cast_mul]
    ring
  have h1 : ((s ×ˢ s).card : ℝ) = ∑ p ∈ s ×ˢ s, (1 : ℝ) := by
    exact_mod_cast Finset.card_eq_sum_ones (s ×ˢ s)
  have hsum : ((s ×ˢ s).card : ℝ) = ∑ d ∈ s, ∑ e ∈ s, (1 : ℝ) := by
    rw [h1, ← Finset.sum_product']
  rw [hcard, hsum]

/-- Within `D = Icc 1 x`, the divisors of `n` are exactly the members of `D`
that divide `n`. -/
lemma divisors_in_D (x n : ℕ) (hn : n ∈ Icc 1 x) :
    Nat.divisors n = (Icc 1 x).filter (fun d => d ∣ n) := by
  have hnpos : 0 < n := (mem_Icc.mp hn).1
  ext d
  simp only [Nat.mem_divisors, mem_filter, mem_Icc]
  constructor
  · rintro ⟨hdv, hn0⟩
    have hdpos : 0 < d := by
      by_contra h
      have h0 : d = 0 := by omega
      exact hn0 (Nat.zero_dvd.mp (h0 ▸ hdv))
    have hle : d ≤ n := Nat.le_of_dvd hnpos hdv
    have hdx : d ≤ x := hle.trans (mem_Icc.mp hn).2
    exact ⟨⟨by omega, hdx⟩, hdv⟩
  · rintro ⟨⟨hd1, hdx⟩, hdv⟩
    exact ⟨hdv, hnpos.ne'⟩

/-! ## Exchange: divisor pairs to multiples of the lcm -/

/-- Exchange the order of summation over divisor pairs:
`Σ_{n≤x} Σ_{d|n} Σ_{e|n} 1 = Σ_{d,e≤x} #{n≤x : lcm(d,e) ∣ n}`.

The exchange is performed on filtered finsets (no indicator `if`): after
uncurrying the inner divisor pair, `Finset.sum_comm'` swaps the `n` index to
the inside, and the membership condition `d∣n ∧ e∣n` is rewritten as
`lcm(d,e) ∣ n` via `lcm_dvd_iff`.
-/
lemma tau_pairs_to_multiples (x : ℕ) :
    ∑ n ∈ Icc 1 x, ∑ d ∈ Nat.divisors n, ∑ e ∈ Nat.divisors n, (1 : ℝ)
      = ∑ d ∈ Icc 1 x, ∑ e ∈ Icc 1 x,
          (((Icc 1 x).filter (fun n => Nat.lcm d e ∣ n)).card : ℝ) := by
  set D : Finset ℕ := Icc 1 x with hD
  have hdiv : ∀ n ∈ D, Nat.divisors n = D.filter (fun d => d ∣ n) := divisors_in_D x
  let R (n : ℕ) := D.filter (fun d => d ∣ n)
  let M (d e : ℕ) := D.filter (fun n => d ∣ n ∧ e ∣ n)
  have hstep1 : ∑ n ∈ D, ∑ d ∈ Nat.divisors n, ∑ e ∈ Nat.divisors n, (1 : ℝ)
      = ∑ n ∈ D, ∑ d ∈ R n, ∑ e ∈ R n, (1 : ℝ) := by
    apply Finset.sum_congr rfl
    intro n hn
    rw [hdiv n hn]
  rw [hstep1]
  have h_uncurry : ∑ n ∈ D, ∑ d ∈ R n, ∑ e ∈ R n, (1 : ℝ)
      = ∑ n ∈ D, ∑ p ∈ R n ×ˢ R n, (1 : ℝ) := by
    apply Finset.sum_congr rfl
    intro n _
    exact (Finset.sum_product' (s := R n) (t := R n) (f := fun _ _ => (1 : ℝ))).symm
  rw [h_uncurry]
  have hcomm : ∑ n ∈ D, ∑ p ∈ R n ×ˢ R n, (1 : ℝ)
      = ∑ p ∈ D ×ˢ D, ∑ n ∈ M p.1 p.2, (1 : ℝ) := by
    apply Finset.sum_comm' (s := D) (t := fun n => R n ×ˢ R n) (t' := D ×ˢ D)
      (s' := fun p => M p.1 p.2)
    intro n p
    simp only [mem_product, mem_filter, R, M, and_assoc, and_comm, and_left_comm]
  rw [hcomm]
  have h_split : ∑ p ∈ D ×ˢ D, ∑ n ∈ M p.1 p.2, (1 : ℝ)
      = ∑ d ∈ D, ∑ e ∈ D, ∑ n ∈ M d e, (1 : ℝ) := by
    rw [← Finset.sum_product']
  rw [h_split]
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro e _
  have hpred : ∀ n ∈ D, (d ∣ n ∧ e ∣ n) ↔ Nat.lcm d e ∣ n := by
    intro n _
    constructor
    · rintro ⟨hxz, hyz⟩
      exact Nat.lcm_dvd hxz hyz
    · intro hz
      exact ⟨(Nat.dvd_lcm_left d e).trans hz, (Nat.dvd_lcm_right d e).trans hz⟩
  have hM : M d e = D.filter (fun n => Nat.lcm d e ∣ n) :=
    Finset.filter_congr hpred
  rw [hM]
  let s : Finset ℕ := D.filter (fun n => Nat.lcm d e ∣ n)
  have h1 : s.card = ∑ n ∈ s, (1 : ℕ) := Finset.card_eq_sum_ones s
  have h2 : (s.card : ℝ) = ∑ n ∈ s, (1 : ℝ) := by exact_mod_cast h1
  exact h2.symm

/-! ## Main theorem -/

/-- Divisor second moment: `Σ_{n ≤ x} τ(n)² ≪ x (log x)³`.

We expand `τ(n)² = Σ_{d|n} Σ_{e|n} 1`, exchange the order of summation, and
count the multiples of `lcm(d,e)` up to `x`. Using `gcd·lcm = d·e`, that count
is bounded by `x · gcd(d,e)/(d·e)`, which is the quantity bounded in
`gcd_div_sum_raw`.

For `x ≥ 3`, the additive `1` in the harmonic bound is absorbed into the
logarithm: `log x ≥ log 3 ≥ 2/3`, so `1 + log x ≤ (5/2) log x`, and cubing
gives a constant `125/8 < 100`. The `100` is a loose, unoptimized constant.
-/
theorem sum_tau_sq_le (x : ℕ) (hx : 3 ≤ x) :
    ∑ n ∈ Finset.Icc 1 x, ((Nat.divisors n).card : ℝ) ^ 2
      ≤ 100 * (x : ℝ) * (Real.log x) ^ 3 := by
  classical
  set D : Finset ℕ := Icc 1 x with hD
  have h_pair : ∀ n ∈ D, ((Nat.divisors n).card : ℝ) ^ 2
      = ∑ d ∈ Nat.divisors n, ∑ e ∈ Nat.divisors n, (1 : ℝ) := by
    intro n hn
    have hnpos : 0 < n := (mem_Icc.mp hn).1
    exact tau_sq_eq_card_prod n hnpos
  have h_exch := tau_pairs_to_multiples x
  set y : ℝ := Real.log x with hy
  have hlog3 : (2 : ℝ) / 3 ≤ Real.log 3 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 3)
    linarith
  have hlogx : (2 : ℝ) / 3 ≤ y := by
    have hle : Real.log 3 ≤ y := Real.log_le_log (by norm_num) (by exact_mod_cast hx)
    linarith
  have hpos : 0 < y := by linarith
  have hinv : 1 / y ≤ (3 / 2 : ℝ) := by
    rw [div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hlin : 1 + y ≤ (5 / 2 : ℝ) * y := by linarith
  have hmul : (1 + y) ^ 3 ≤ (((5 / 2 : ℝ)) * y) ^ 3 := by gcongr
  have h2 : (1 + y) ^ 3 ≤ ((5 / 2 : ℝ)) ^ 3 * y ^ 3 := by
    rw [mul_pow] at hmul
    exact hmul
  have h3 : ((5 / 2 : ℝ)) ^ 3 ≤ 100 := by norm_num
  have hcube : (1 + y) ^ 3 ≤ 100 * y ^ 3 := by
    calc (1 + y) ^ 3
        ≤ ((5 / 2 : ℝ)) ^ 3 * y ^ 3 := h2
      _ ≤ 100 * y ^ 3 := mul_le_mul_of_nonneg_right h3 (by positivity)
  calc
    ∑ n ∈ D, ((Nat.divisors n).card : ℝ) ^ 2
      = ∑ n ∈ D, ∑ d ∈ Nat.divisors n, ∑ e ∈ Nat.divisors n, (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro n hn
        exact h_pair n hn
    _ = ∑ d ∈ D, ∑ e ∈ D,
          ((D.filter (fun n => Nat.lcm d e ∣ n)).card : ℝ) := h_exch
    _ ≤ ∑ d ∈ D, ∑ e ∈ D, (x : ℝ) / (Nat.lcm d e : ℝ) := by
        apply Finset.sum_le_sum
        intro d hd
        apply Finset.sum_le_sum
        intro e he
        have hdpos : 0 < d := by have := mem_Icc.mp hd; omega
        have hepos : 0 < e := by have := mem_Icc.mp he; omega
        have hlcm : 0 < Nat.lcm d e := Nat.lcm_pos hdpos hepos
        have hcard : (((D.filter fun n => Nat.lcm d e ∣ n)).card : ℝ)
            = ↑(x / Nat.lcm d e) := by
          exact_mod_cast multiples_card x (Nat.lcm d e) hlcm
        rw [hcard]
        exact Nat.cast_div_le
    _ = ∑ d ∈ D, ∑ e ∈ D,
          (x : ℝ) * ((Nat.gcd d e : ℝ) / ((d : ℝ) * (e : ℝ))) := by
        apply Finset.sum_congr rfl
        intro d hd
        apply Finset.sum_congr rfl
        intro e he
        have hd0 : d ≠ 0 := by
          have : 0 < d := by have := mem_Icc.mp hd; omega
          omega
        have he0 : e ≠ 0 := by
          have : 0 < e := by have := mem_Icc.mp he; omega
          omega
        set g := Nat.gcd d e with hgdef
        set L := Nat.lcm d e with hLdef
        have hgl : (g : ℝ) * (L : ℝ) = (d : ℝ) * (e : ℝ) := by
          exact_mod_cast Nat.gcd_mul_lcm d e
        have hg0 : (g : ℝ) ≠ 0 := by exact_mod_cast Nat.gcd_ne_zero_left hd0
        have heq : (x : ℝ) / (L : ℝ)
            = (x : ℝ) * ((g : ℝ) / ((d : ℝ) * (e : ℝ))) := by
          rw [show (d : ℝ) * (e : ℝ) = (g : ℝ) * (L : ℝ) from hgl.symm]
          field_simp [hg0]
        exact heq
    _ = (x : ℝ) * ∑ d ∈ D, ∑ e ∈ D,
          (Nat.gcd d e : ℝ) / ((d : ℝ) * (e : ℝ)) := by
        have hinner : ∀ d ∈ D, ∑ e ∈ D,
            (x : ℝ) * ((Nat.gcd d e : ℝ) / ((d : ℝ) * (e : ℝ)))
            = (x : ℝ) * ∑ e ∈ D, (Nat.gcd d e : ℝ) / ((d : ℝ) * (e : ℝ)) := by
          intro d _
          rw [← Finset.mul_sum]
        calc
          ∑ d ∈ D, ∑ e ∈ D, (x:ℝ) * ((Nat.gcd d e : ℝ) / ((d:ℝ)*(e:ℝ)))
            = ∑ d ∈ D, (x:ℝ) * ∑ e ∈ D, (Nat.gcd d e : ℝ) / ((d:ℝ)*(e:ℝ)) := by
              apply Finset.sum_congr rfl
              intro d hd
              exact hinner d hd
          _ = (x:ℝ) * ∑ d ∈ D, ∑ e ∈ D, (Nat.gcd d e : ℝ) / ((d:ℝ)*(e:ℝ)) := by
              rw [← Finset.mul_sum]
    _ ≤ (x : ℝ) * (1 + y) ^ 3 := by
        gcongr
        exact gcd_div_sum_raw x
    _ ≤ 100 * (x : ℝ) * y ^ 3 := by
        have hxnonneg : 0 ≤ (x : ℝ) := by exact_mod_cast Nat.zero_le x
        have h : (x : ℝ) * (1 + y) ^ 3 ≤ (x : ℝ) * (100 * y ^ 3) :=
          mul_le_mul_of_nonneg_left hcube hxnonneg
        have heq : (x : ℝ) * (100 * y ^ 3) = 100 * (x : ℝ) * y ^ 3 := by ring
        rw [heq] at h
        exact h

end Conjectures.Goldbach.DivisorMoment
