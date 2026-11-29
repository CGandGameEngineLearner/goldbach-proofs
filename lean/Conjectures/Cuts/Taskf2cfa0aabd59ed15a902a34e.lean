import Mathlib
import Conjectures.Goldbach.BeaumontOneSidedHoleCluster

/-!
# Blueprint for `Conjectures.Cuts.Taskf2cfa0aabd59ed15a902a34e`

Long windows `H ≥ √X`: the class-restricted Goldbach exceptional set in `[X - H, X]`
(even `n ≡ a + b (mod q)` with no prime `p ≤ n` such that `p ≡ a` and `n - p ≡ b (mod q)`)
has at most `C·H / (1 + log X)^A` elements, for every modulus `q` and every exponent `A`.

## Route

The accepted sibling cut `Conjectures.Cuts.Task474580c269b155c270797611` proves the *plain*
statement (no congruence classes) from `Conjectures.Goldbach.BeaumontOneSidedHoleCluster`:
a square-root window `[y, y + √X]`, `X ≤ y ≤ 2X`, is handled by the major/minor arc split of the
central prime exponential sum, and a long window is covered by such blocks.  The present lemma
adds prescribed residue classes modulo `q`; the analytic content is the same circle method with
the central prime sum restricted to one residue class (equivalently: twisted by characters mod
`q`).

Two observations shape this blueprint.

* The hypothesis `H ≥ X^{7/120 + x2}` is **not needed**: `H ≥ √X` is assumed as well and is the
  binding constraint, so the main proof never uses it.
* For `q ≥ (1 + log 2X)^A` the bound is *trivial*: there are at most `√X / q + 1` integers
  `≡ a + b (mod q)` in a square-root window.  Hence the analytic input is only ever needed for
  moduli `q ≤ (1 + log 2X)^A`, with `A` the saving exponent; the modulus exponent `x1` of the
  statement is never used.  All `φ(q)` and `q` factors of the true main term are therefore
  polylogarithmic and are absorbed by the free saving exponent.

## Helpers (proved below or imported)

* `..._majArcs_measurable` — the major arcs used below are a measurable set.
* `..._major_floor` — major arcs: an exceptional `n` has a large minor-arc coefficient.
* `..._minor_energy` — minor arcs: those coefficients have small mean square over the window.
* `..._polylog_le_sqrt` — every power of `1 + log X` is eventually at most `√X`.
* `..._global_bound` — dyadic aggregation of square-root windows: the exceptional set of `[0, X]`.

`..._window_bound` (glue of `major_floor`, `minor_energy`, `polylog_le_sqrt` and the trivial
large-modulus count) and the two covering lemmas are proved in this file; the main proof covers
`[X - H, X]` by square-root blocks when `2H ≤ X` and uses the global bound when `2H > X`.
-/

/-! ## Shared definitions -/

/-- The class-restricted Goldbach pairs of `n`: primes `p ≤ n` with `n - p` prime,
`p ≡ a` and `n - p ≡ b` modulo `q`.  This is the inner `Finset` of the frozen statement. -/
def Taskf2cfa0aabd59ed15a902a34e_pairSet (q a b n : ℕ) : Finset ℕ :=
  {p ∈ Finset.range (n + (1 : ℕ)) |
    Nat.Prime p ∧ Nat.Prime (n - p) ∧ p % q = a ∧ (n - p) % q = b}

/-- The exceptional set of the frozen statement inside `S`. -/
def Taskf2cfa0aabd59ed15a902a34e_excSet (S : Finset ℕ) (q a b : ℕ) : Finset ℕ :=
  {n ∈ S | Even n ∧ n % q = (a + b) % q ∧
    ¬(0 : ℕ) < (Taskf2cfa0aabd59ed15a902a34e_pairSet q a b n).card}

/-- Lower end of the central prime range of the window `[y, y + Nat.sqrt X]`: every
`k > centralLo X y` satisfies `3k > y + Nat.sqrt X`. -/
def Taskf2cfa0aabd59ed15a902a34e_centralLo (X y : ℕ) : ℕ := (y + Nat.sqrt X) / 3

/-- Upper end of the central prime range: every `k ≤ centralHi X y` satisfies `3k ≤ 2y`. -/
def Taskf2cfa0aabd59ed15a902a34e_centralHi (X y : ℕ) : ℕ := 2 * y / 3

/-- The additive phase `e(x)`. -/
noncomputable def Taskf2cfa0aabd59ed15a902a34e_phase (x : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

/-- The class-restricted prime exponential sum over the central range of the window
`[y, y + Nat.sqrt X]`: primes `k` with `centralLo X y < k ≤ centralHi X y` and `k ≡ a (mod q)`,
weighted by `log k`. -/
noncomputable def Taskf2cfa0aabd59ed15a902a34e_classSum (q a X y : ℕ) (t : ℝ) : ℂ :=
  ∑ k ∈ Finset.Ioc (Taskf2cfa0aabd59ed15a902a34e_centralLo X y)
      (Taskf2cfa0aabd59ed15a902a34e_centralHi X y),
    (if Nat.Prime k ∧ k % q = a then (Real.log (k : ℝ) : ℂ) else 0) *
      Taskf2cfa0aabd59ed15a902a34e_phase ((k : ℝ) * t)

/-- Denominator cutoff of the major arcs, in `log X` scale. -/
noncomputable def Taskf2cfa0aabd59ed15a902a34e_arcLevel (A X : ℕ) : ℕ :=
  ⌊(1 + Real.log (X : ℝ)) ^ (100 * (A + 1))⌋₊

/-- Width parameter of the major arcs, in `log X` scale. -/
noncomputable def Taskf2cfa0aabd59ed15a902a34e_arcWidth (A X : ℕ) : ℕ :=
  ⌊(1 + Real.log (X : ℝ)) ^ (200 * (A + 1))⌋₊

/-- Major arcs of level `arcLevel A X` and width `arcWidth A X / (q X)`: the set of `α` within
`arcWidth A X / (q X)` of a reduced fraction `a / q` with `1 ≤ q ≤ arcLevel A X`, modulo `1`. -/
def Taskf2cfa0aabd59ed15a902a34e_majArcs (A X : ℕ) : Set ℝ :=
  {α | ∃ a q : ℕ, 1 ≤ q ∧ q ≤ Taskf2cfa0aabd59ed15a902a34e_arcLevel A X ∧
      a < q ∧ Nat.Coprime a q ∧
      ∃ k : ℤ, |α - (a : ℝ) / (q : ℝ) - (k : ℝ)| ≤
        (Taskf2cfa0aabd59ed15a902a34e_arcWidth A X : ℝ) / ((q : ℝ) * (X : ℝ))}

/-- The minor-arc coefficient of `n` for the window `[y, y + Nat.sqrt X]`: the integral of
`classSum q a · classSum q b · e(-n ·)` over the complement of the major arcs. -/
noncomputable def Taskf2cfa0aabd59ed15a902a34e_minorCoeff (A X y q a b n : ℕ) : ℂ :=
  ∫ t in (0 : ℝ)..1, (Taskf2cfa0aabd59ed15a902a34e_majArcs A X)ᶜ.indicator
    (fun u => Taskf2cfa0aabd59ed15a902a34e_classSum q a X y u *
      Taskf2cfa0aabd59ed15a902a34e_classSum q b X y u *
      Taskf2cfa0aabd59ed15a902a34e_phase (-(n : ℝ) * u)) t

/-! ## Elementary lemmas (proved here) -/

/-- At most `(N - M) / q + 1` integers of `[M, N]` are congruent to `c` modulo `q`. -/
theorem Taskf2cfa0aabd59ed15a902a34e_card_residue_le (M N q c : ℕ) :
    ({n ∈ Finset.Icc M N | n % q = c}.card : ℝ) ≤ ((N - M : ℕ) : ℝ) / (q : ℝ) + 1 := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · have hsub : {n ∈ Finset.Icc M N | n % (0 : ℕ) = c} ⊆ ({c} : Finset ℕ) := by
      intro n hn
      have hn' := (Finset.mem_filter.mp hn).2
      simp only [Nat.mod_zero] at hn'
      simp [hn']
    calc ({n ∈ Finset.Icc M N | n % (0 : ℕ) = c}.card : ℝ)
        ≤ (({c} : Finset ℕ).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      _ = 1 := by simp
      _ = ((N - M : ℕ) : ℝ) / (0 : ℝ) + 1 := by simp
  · have hinj : Set.InjOn (fun n => (n - M) / q)
        ↑({n ∈ Finset.Icc M N | n % q = c} : Finset ℕ) := by
      intro n₁ hn₁ n₂ hn₂ heq
      have h1 : n₁ % q = c := (Finset.mem_filter.mp hn₁).2
      have h2 : n₂ % q = c := (Finset.mem_filter.mp hn₂).2
      have hIcc1 := Finset.mem_Icc.mp (Finset.mem_of_mem_filter n₁ hn₁)
      have hIcc2 := Finset.mem_Icc.mp (Finset.mem_of_mem_filter n₂ hn₂)
      have hmod : M + (n₁ - M) ≡ M + (n₂ - M) [MOD q] := by
        have h12 : n₁ ≡ n₂ [MOD q] := by show n₁ % q = n₂ % q; rw [h1, h2]
        rwa [Nat.add_sub_of_le hIcc1.1, Nat.add_sub_of_le hIcc2.1]
      have hr : (n₁ - M) % q = (n₂ - M) % q := Nat.ModEq.add_left_cancel' M hmod
      have hd1 : q * ((n₁ - M) / q) + (n₁ - M) % q = n₁ - M := Nat.div_add_mod _ _
      have hd2 : q * ((n₂ - M) / q) + (n₂ - M) % q = n₂ - M := Nat.div_add_mod _ _
      have heq' : (n₁ - M) / q = (n₂ - M) / q := heq
      rw [heq', hr] at hd1
      omega
    have himg : ({n ∈ Finset.Icc M N | n % q = c}).image (fun n => (n - M) / q) ⊆
        Finset.range ((N - M) / q + 1) := by
      intro k hk
      rw [Finset.mem_image] at hk
      obtain ⟨n, hn, rfl⟩ := hk
      have hIcc := Finset.mem_Icc.mp (Finset.mem_of_mem_filter n hn)
      rw [Finset.mem_range]
      have hle : (n - M) / q ≤ (N - M) / q :=
        Nat.div_le_div_right (Nat.sub_le_sub_right hIcc.2 M)
      omega
    calc ({n ∈ Finset.Icc M N | n % q = c}.card : ℝ)
        = ((({n ∈ Finset.Icc M N | n % q = c}).image (fun n => (n - M) / q)).card : ℝ) := by
            rw [Finset.card_image_of_injOn hinj]
      _ ≤ ((Finset.range ((N - M) / q + 1)).card : ℝ) := by
            exact_mod_cast Finset.card_le_card himg
      _ = (((N - M) / q + 1 : ℕ) : ℝ) := by simp
      _ ≤ ((N - M : ℕ) : ℝ) / (q : ℝ) + 1 := by
            push_cast
            have hcast : (((N - M) / q : ℕ) : ℝ) ≤ ((N - M : ℕ) : ℝ) / (q : ℝ) :=
              Nat.cast_div_le
            linarith

/-- A window `[a, b]` is covered by `(b - a) / s + 1` blocks of length `s`. -/
theorem Taskf2cfa0aabd59ed15a902a34e_card_le_sum_blocks (a b s q c d : ℕ) (hs : 0 < s) :
    (Taskf2cfa0aabd59ed15a902a34e_excSet (Finset.Icc a b) q c d).card ≤
      ∑ i ∈ Finset.range ((b - a) / s + 1),
        (Taskf2cfa0aabd59ed15a902a34e_excSet
          (Finset.Icc (a + i * s) (a + i * s + (s - 1))) q c d).card := by
  classical
  have hcov : Taskf2cfa0aabd59ed15a902a34e_excSet (Finset.Icc a b) q c d ⊆
      (Finset.range ((b - a) / s + 1)).biUnion
        (fun i => Taskf2cfa0aabd59ed15a902a34e_excSet
          (Finset.Icc (a + i * s) (a + i * s + (s - 1))) q c d) := by
    intro n hn
    have hn' := Finset.mem_filter.mp hn
    have hIcc := Finset.mem_Icc.mp hn'.1
    rw [Finset.mem_biUnion]
    refine ⟨(n - a) / s, ?_, ?_⟩
    · rw [Finset.mem_range]
      have hle : (n - a) / s ≤ (b - a) / s :=
        Nat.div_le_div_right (Nat.sub_le_sub_right hIcc.2 a)
      omega
    · refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, hn'.2⟩
      · have := Nat.div_mul_le_self (n - a) s
        omega
      · have hlt : n - a < (n - a) / s * s + s := Nat.lt_div_mul_add hs
        omega
  calc (Taskf2cfa0aabd59ed15a902a34e_excSet (Finset.Icc a b) q c d).card
      ≤ ((Finset.range ((b - a) / s + 1)).biUnion
          (fun i => Taskf2cfa0aabd59ed15a902a34e_excSet
            (Finset.Icc (a + i * s) (a + i * s + (s - 1))) q c d)).card :=
        Finset.card_le_card hcov
    _ ≤ ∑ i ∈ Finset.range ((b - a) / s + 1),
          (Taskf2cfa0aabd59ed15a902a34e_excSet
            (Finset.Icc (a + i * s) (a + i * s + (s - 1))) q c d).card :=
        Finset.card_biUnion_le


/-! ## Number-theoretic interface -/

namespace Conjectures.Cuts.Taskf2cfa0aabd59ed15a902a34e_aux

open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open Finset

noncomputable def classMean (q a q' a' : ℕ) : ℂ :=
  (∑ r ∈ (Finset.range (Nat.lcm q q')).filter (fun r => r % q = a ∧ r.Coprime q'),
      GoldbachMajorArc.phase ((r : ℝ) * ((a' : ℝ) / q'))) /
    ((Nat.lcm q q').totient : ℂ)

/-! ### Phase algebra -/

private theorem ph_add (x y : ℝ) : GoldbachMajorArc.phase (x + y) =
    GoldbachMajorArc.phase x * GoldbachMajorArc.phase y := by
  change Complex.exp (((2 * Real.pi * (x + y) : ℝ) : ℂ) * Complex.I) =
    Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) *
      Complex.exp (((2 * Real.pi * y : ℝ) : ℂ) * Complex.I)
  rw [← Complex.exp_add]; congr 1; push_cast; ring

private theorem ph_nat (k : ℕ) : GoldbachMajorArc.phase (k : ℝ) = 1 := by
  change Complex.exp (((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I) = 1
  convert Complex.exp_nat_mul_two_pi_mul_I k using 2
  push_cast; ring

private theorem ph_int (m : ℤ) : GoldbachMajorArc.phase (m : ℝ) = 1 := by
  change Complex.exp (((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) = 1
  have h : ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I =
      (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by push_cast; ring
  rw [h]
  exact Complex.exp_int_mul_two_pi_mul_I m

private theorem ph_ne_one (x : ℝ) (h : ∀ k : ℤ, x ≠ (k : ℝ)) :
    GoldbachMajorArc.phase x ≠ 1 := by
  intro h1
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h1
  apply h k
  have h2 : ((2 * Real.pi * x : ℝ) : ℂ) = ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) := by
    have hI : (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) = ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I := by
      rw [hk]; push_cast; ring
    exact mul_right_cancel₀ Complex.I_ne_zero hI
  have h3 : 2 * Real.pi * x = 2 * Real.pi * (k : ℝ) := Complex.ofReal_inj.mp h2
  have h4 : 2 * Real.pi ≠ 0 := by positivity
  exact mul_left_cancel₀ h4 h3

/-! ### Reindexing helpers -/

private theorem lcm_eq (q q' : ℕ) : Nat.lcm q q' = q * (q' / Nat.gcd q q') := by
  rw [Nat.lcm_eq_mul_div, Nat.mul_div_assoc _ (Nat.gcd_dvd_right q q')]

private theorem filter_range_eq (q a h : ℕ) (ha : a < q) :
    (range (q * h)).filter (fun r => r % q = a) = (range h).image (fun j => a + q * j) := by
  ext r
  simp only [mem_filter, mem_range, mem_image]
  constructor
  · rintro ⟨hr, hmod⟩
    refine ⟨r / q, ?_, ?_⟩
    · rw [Nat.div_lt_iff_lt_mul (by omega)]
      simpa [mul_comm] using hr
    · have h1 : r = q * (r / q) + r % q := (Nat.div_add_mod r q).symm
      rw [hmod] at h1
      exact (h1.trans (add_comm _ _)).symm
  · rintro ⟨j, hj, rfl⟩
    refine ⟨?_, by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]⟩
    calc a + q * j < q + q * j := by omega
      _ = q * (j + 1) := by ring
      _ ≤ q * h := Nat.mul_le_mul_left q (by omega)

private theorem classMean_eq (q a q' a' : ℕ) (ha : a < q) :
    classMean q a q' a' =
      (∑ j ∈ (range (q' / Nat.gcd q q')).filter (fun j => (a + q * j).Coprime q'),
        GoldbachMajorArc.phase (((a + q * j : ℕ) : ℝ) * ((a' : ℝ) / q'))) /
          (Nat.lcm q q').totient := by
  unfold classMean
  rw [lcm_eq]
  congr 1
  symm
  refine Finset.sum_bij (fun j _ => a + q * j) ?_ ?_ ?_ ?_
  · intro j hj
    have hj' := mem_filter.mp hj
    have hjlt : j < q' / Nat.gcd q q' := mem_range.mp hj'.1
    refine mem_filter.mpr ⟨mem_range.mpr ?_, by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha],
      hj'.2⟩
    calc a + q * j < q + q * j := by omega
      _ = q * (j + 1) := by ring
      _ ≤ q * (q' / Nat.gcd q q') := Nat.mul_le_mul_left q (by omega)
  · intro j₁ _ j₂ _ h
    have : q * j₁ = q * j₂ := by omega
    exact Nat.eq_of_mul_eq_mul_left (by omega) this
  · intro r hr
    have hr' := mem_filter.mp hr
    have h1 : r = q * (r / q) + a := by
      rw [← hr'.2.1]; exact (Nat.div_add_mod r q).symm
    have h2 : a + q * (r / q) = r := (h1.trans (add_comm _ _)).symm
    refine ⟨r / q, mem_filter.mpr ⟨mem_range.mpr ?_, ?_⟩, h2⟩
    · rw [Nat.div_lt_iff_lt_mul (by omega)]
      simpa [mul_comm] using hr'.1
    · rw [h2]; exact hr'.2.2
  · intro j hj
    rfl

private theorem sum_units_phase (q' x : ℕ) :
    (∑ a' ∈ (range q').filter (fun a' => a'.Coprime q'),
      GoldbachMajorArc.phase ((x : ℝ) * ((a' : ℝ) / q'))) = GoldbachMajorArc.ram q' x := by
  unfold GoldbachMajorArc.ram
  refine sum_congr rfl fun a' _ => ?_
  unfold GoldbachMajorArc.phase
  congr 1
  push_cast
  ring

private theorem ram_dvd (q x : ℕ) (hq : 0 < q) (h : q ∣ x) :
    GoldbachMajorArc.ram q x = (q.totient : ℂ) := by
  unfold GoldbachMajorArc.ram
  have hx : x = q * (x / q) := (Nat.mul_div_cancel' h).symm
  have hcard : ((range q).filter (fun a => Nat.Coprime a q)).card = q.totient := by
    rw [Nat.totient_eq_card_coprime]
    congr 1
    ext a
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, h2.symm⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, h2.symm⟩
  have h1 : ∀ a ∈ (range q).filter (fun a => Nat.Coprime a q),
      GoldbachMajorArc.phase ((x : ℝ) * (a : ℝ) / q) = 1 := by
    intro a _
    have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    have hmul : ((x / q : ℕ) : ℝ) * (a : ℝ) = ((x / q * a : ℕ) : ℝ) := by push_cast; ring
    have hxr : (x : ℝ) = (q : ℝ) * ((x / q : ℕ) : ℝ) := by
      have h1 : (x : ℝ) = ((q * (x / q) : ℕ) : ℝ) := by exact_mod_cast hx
      rw [h1, Nat.cast_mul]
    have : (x : ℝ) * (a : ℝ) / q = ((x / q : ℕ) : ℝ) * (a : ℝ) := by
      rw [hxr]; field_simp
    rw [this, hmul, ph_nat]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one, hcard]

private theorem ram_mod (q x y : ℕ) (hq : 0 < q) (h : x % q = y % q) :
    GoldbachMajorArc.ram q x = GoldbachMajorArc.ram q y := by
  unfold GoldbachMajorArc.ram
  refine sum_congr rfl fun a' _ => ?_
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hx : (x : ℝ) * (a' : ℝ) / q = ((x % q : ℕ) : ℝ) * (a' : ℝ) / q + ((x / q * a' : ℕ) : ℝ) := by
    have h1 : (x : ℝ) = ((x % q : ℕ) : ℝ) + (q : ℝ) * ((x / q : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mod_add_div x q).symm
    rw [h1]; push_cast; field_simp
  have hy : (y : ℝ) * (a' : ℝ) / q = ((y % q : ℕ) : ℝ) * (a' : ℝ) / q + ((y / q * a' : ℕ) : ℝ) := by
    have h1 : (y : ℝ) = ((y % q : ℕ) : ℝ) + (q : ℝ) * ((y / q : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mod_add_div y q).symm
    rw [h1]; push_cast; field_simp
  have hx' : GoldbachMajorArc.phase ((x : ℝ) * (a' : ℝ) / q) =
      GoldbachMajorArc.phase (((x % q : ℕ) : ℝ) * (a' : ℝ) / q) := by
    rw [hx, ph_add, ph_nat, mul_one]
  have hy' : GoldbachMajorArc.phase ((y : ℝ) * (a' : ℝ) / q) =
      GoldbachMajorArc.phase (((y % q : ℕ) : ℝ) * (a' : ℝ) / q) := by
    rw [hy, ph_add, ph_nat, mul_one]
  rw [hx', hy', h]

/-- The Ramanujan sum against a real frequency, provided it differs from an integer by an
integer multiple of the modulus. -/
private theorem ram_real (q : ℕ) (hq : 0 < q) (x : ℝ) (y : ℕ) (m : ℤ)
    (h : x = (y : ℝ) + (m : ℝ) * (q : ℝ)) :
    (∑ c ∈ (range q).filter (fun c => c.Coprime q), GoldbachMajorArc.phase (x * ((c : ℝ) / q))) =
      GoldbachMajorArc.ram q y := by
  unfold GoldbachMajorArc.ram
  refine sum_congr rfl fun c _ => ?_
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have h1 : x * ((c : ℝ) / q) = (y : ℝ) * ((c : ℝ) / q) + ((m * (c : ℤ) : ℤ) : ℝ) := by
    rw [h]; push_cast; field_simp [hq']
  rw [h1, ph_add, ph_int, mul_one]
  apply congrArg GoldbachMajorArc.phase
  ring

private theorem sum_affine (h q a : ℕ) (hcop : h.Coprime q) (f : ℕ → ℂ) :
    (∑ j ∈ (range h).filter (fun j => ((a + q * j) % h).Coprime h), f ((a + q * j) % h)) =
      ∑ u ∈ (range h).filter (fun u => u.Coprime h), f u := by
  rcases eq_or_ne h 0 with rfl | hh
  · simp
  have hmem (j : ℕ) : (a + q * j) % h ∈ range h :=
    mem_range.mpr (Nat.mod_lt _ (Nat.pos_of_ne_zero hh))
  have hinj : Set.InjOn (fun j => (a + q * j) % h) ↑(range h) := by
    intro j₁ hj₁ j₂ hj₂ heq
    have hm : (a + q * j₁) ≡ (a + q * j₂) [MOD h] := heq
    have hm2 : q * j₁ ≡ q * j₂ [MOD h] := Nat.ModEq.add_left_cancel (Nat.ModEq.refl a) hm
    have key : ∀ (i j : ℕ), i ≤ j → j < h → q * i ≡ q * j [MOD h] → i = j := by
      intro i j hij hjlt hq
      have hq12 : q * i ≤ q * j := Nat.mul_le_mul_left q hij
      have hsub : q * j - q * i ≡ 0 [MOD h] := by
        have h1 := Nat.ModEq.sub (c := q * i) (d := q * i) (by omega) (by omega) hq.symm
          (Nat.ModEq.refl (q * i))
        simpa using h1
      have hd : h ∣ q * j - q * i := (Nat.modEq_zero_iff_dvd).mp hsub
      rw [← Nat.mul_sub] at hd
      have hd' : h ∣ j - i := hcop.dvd_of_dvd_mul_left hd
      have hz : j - i = 0 := Nat.eq_zero_of_dvd_of_lt hd' (by omega)
      omega
    rcases le_total j₁ j₂ with hle | hle
    · exact key j₁ j₂ hle (mem_range.mp hj₂) hm2
    · exact (key j₂ j₁ hle (mem_range.mp hj₁) hm2.symm).symm
  have himg : (range h).image (fun j => (a + q * j) % h) = range h := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨j, _, rfl⟩ := mem_image.mp hx
      exact hmem j
    · rw [Finset.card_image_of_injOn hinj, card_range]
  have hfeq : ((range h).filter (fun j => ((a + q * j) % h).Coprime h)).image
      (fun j => (a + q * j) % h) = (range h).filter (fun u => u.Coprime h) := by
    ext u
    simp only [mem_image, mem_filter, mem_range]
    constructor
    · rintro ⟨j, ⟨_, hc⟩, rfl⟩
      exact ⟨Nat.mod_lt _ (Nat.pos_of_ne_zero hh), hc⟩
    · rintro ⟨hu, hc⟩
      have hu' : u ∈ (range h).image (fun j => (a + q * j) % h) := by
        rw [himg]; exact mem_range.mpr hu
      obtain ⟨j, hj, hju⟩ := mem_image.mp hu'
      exact ⟨j, ⟨mem_range.mp hj, by rw [hju]; exact hc⟩, hju⟩
  have hsub : (range h).filter (fun j => ((a + q * j) % h).Coprime h) ⊆ range h :=
    filter_subset _ _
  rw [← hfeq, Finset.sum_image (hinj.mono hsub)]

/-! ### Coprimality helpers -/

private theorem coprime_mul_iff (x g e : ℕ) : x.Coprime (g * e) ↔ x.Coprime g ∧ x.Coprime e :=
  ⟨fun h => ⟨h.of_dvd_right (dvd_mul_right g e), h.of_dvd_right (dvd_mul_left e g)⟩,
   fun h => h.1.mul_right h.2⟩

private theorem coprime_mod_iff (x n : ℕ) : x.Coprime n ↔ (x % n).Coprime n := by
  have h : x % n + (x / n) * n = x := by rw [mul_comm, Nat.mod_add_div]
  constructor
  · intro hc
    have hc' : (x % n + (x / n) * n).Coprime n := by rw [h]; exact hc
    exact (Nat.coprime_add_mul_right_left (x % n) n (x / n)).mp hc'
  · intro hc
    rw [← h]
    exact (Nat.coprime_add_mul_right_left (x % n) n (x / n)).mpr hc

private theorem filter_coprime_swap (q a q' : ℕ) (hca : a.Coprime q) :
    (range (q' / Nat.gcd q q')).filter (fun j => (a + q * j).Coprime q') =
      (range (q' / Nat.gcd q q')).filter
        (fun j => ((a + q * j) % (q' / Nat.gcd q q')).Coprime (q' / Nat.gcd q q')) := by
  ext j
  simp only [mem_filter, mem_range]
  refine and_congr_right fun _ => ?_
  set g := Nat.gcd q q'
  set e := q' / g
  have hgq : g ∣ q := Nat.gcd_dvd_left q q'
  have hq'e : q' = g * e := (Nat.mul_div_cancel' (Nat.gcd_dvd_right q q')).symm
  have hcopq : (a + q * j).Coprime q := by
    rw [mul_comm q j]
    exact (Nat.coprime_add_mul_right_left a q j).mpr hca
  have hcopg : (a + q * j).Coprime g := hcopq.of_dvd_right hgq
  rw [hq'e, coprime_mul_iff, ← coprime_mod_iff]
  exact ⟨fun h => h.2, fun h => ⟨hcopg, h⟩⟩

/-! ### Ramanujan sums against integer frequencies -/

private noncomputable def ramZ (q : ℕ) (m : ℤ) : ℂ :=
  ∑ c ∈ (range q).filter (fun c => c.Coprime q),
    GoldbachMajorArc.phase ((m : ℝ) * ((c : ℝ) / q))

private theorem ramZ_eq_int (q : ℕ) (hq : 0 < q) (m : ℤ) (y : ℕ) (k : ℤ)
    (h : m = (y : ℤ) + k * (q : ℤ)) : ramZ q m = GoldbachMajorArc.ram q y := by
  refine ram_real q hq (m : ℝ) y k ?_
  rw [h]; push_cast; ring

private theorem ramZ_congr (q : ℕ) (hq : 0 < q) (m m' : ℤ) (y : ℕ) (k k' : ℤ)
    (h : m = (y : ℤ) + k * (q : ℤ)) (h' : m' = (y : ℤ) + k' * (q : ℤ)) :
    ramZ q m = ramZ q m' := by
  rw [ramZ_eq_int q hq m y k h, ramZ_eq_int q hq m' y k' h']

private theorem ramZ_dvd (q : ℕ) (hq : 0 < q) (m : ℤ) (h : (q : ℤ) ∣ m) :
    ramZ q m = (q.totient : ℂ) := by
  obtain ⟨k, hk⟩ := h
  rw [ramZ_eq_int q hq m 0 k (by rw [hk]; ring), ram_dvd q 0 hq (dvd_zero q)]

private theorem exists_nat_mod (q : ℕ) (hq : 0 < q) (m : ℤ) :
    ∃ (y : ℕ) (k : ℤ), m = (y : ℤ) + k * (q : ℤ) := by
  refine ⟨(m % (q : ℤ)).toNat, m / (q : ℤ), ?_⟩
  have h1 : (q : ℤ) * (m / (q : ℤ)) + m % (q : ℤ) = m := Int.mul_ediv_add_emod m (q : ℤ)
  have h2 : ((m % (q : ℤ)).toNat : ℤ) = m % (q : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg m (by exact_mod_cast hq.ne'))
  rw [h2]
  linarith

private theorem ramZ_add_mul (q : ℕ) (hq : 0 < q) (m k : ℤ) :
    ramZ q (m + k * (q : ℤ)) = ramZ q m := by
  obtain ⟨y, j, hj⟩ := exists_nat_mod q hq m
  refine ramZ_congr q hq _ _ y (j + k) j ?_ hj
  rw [hj]; ring

private theorem ramZ_mul (g e : ℕ) (hg : 0 < g) (he : 0 < e) (hc : g.Coprime e) (m : ℤ) :
    ramZ (g * e) m = ramZ g m * ramZ e m := by
  obtain ⟨y, k, hk⟩ := exists_nat_mod (g * e) (Nat.mul_pos hg he) m
  rw [ramZ_eq_int (g * e) (Nat.mul_pos hg he) m y k hk]
  rw [GoldbachMajorArc.ram_mul hg he hc y]
  rw [← ramZ_eq_int g hg m y (k * (e : ℤ)) (by rw [hk]; push_cast; ring),
    ← ramZ_eq_int e he m y (k * (g : ℤ)) (by rw [hk]; push_cast; ring)]

private theorem sum_units_phase_int (q' x y n : ℕ) :
    (∑ a' ∈ (range q').filter (fun a' => a'.Coprime q'),
      GoldbachMajorArc.phase ((x : ℝ) * ((a' : ℝ) / q')) *
        GoldbachMajorArc.phase ((y : ℝ) * ((a' : ℝ) / q')) *
        GoldbachMajorArc.phase (-(n : ℝ) * ((a' : ℝ) / q'))) =
      ramZ q' ((x : ℤ) + (y : ℤ) - (n : ℤ)) := by
  unfold ramZ
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [← ph_add, ← ph_add]
  apply congrArg GoldbachMajorArc.phase
  push_cast; ring

private theorem sum_triple_swap {α β γ : Type*} (s : Finset α) (t : Finset β) (u : Finset γ)
    (f : α → β → γ → ℂ) :
    (∑ a ∈ s, ∑ b ∈ t, ∑ c ∈ u, f a b c) = ∑ b ∈ t, ∑ c ∈ u, ∑ a ∈ s, f a b c := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]

private theorem sum_mul_sum_mul {α β : Type*} (s : Finset α) (t : Finset β) (A : α → ℂ)
    (B : β → ℂ) (C : ℂ) :
    (∑ a ∈ s, ∑ b ∈ t, A a * C * B b) = (∑ a ∈ s, A a) * C * (∑ b ∈ t, B b) := by
  have h1 : ∀ a : α, (∑ b ∈ t, A a * C * B b) = (A a * C) * ∑ b ∈ t, B b := by
    intro a
    rw [Finset.mul_sum]
  simp_rw [h1]
  rw [(Finset.sum_mul s (fun a => A a * C) (∑ b ∈ t, B b)).symm,
    (Finset.sum_mul s A C).symm]

private theorem sum_ramZ_units (e n : ℕ) (he : 0 < e) :
    (∑ u ∈ (range e).filter (fun u => u.Coprime e),
      ∑ v ∈ (range e).filter (fun v => v.Coprime e),
        ramZ e ((u : ℤ) + (v : ℤ) - (n : ℤ))) =
      ((e.totient : ℂ)) ^ 2 * GoldbachMajorArc.coefficient e n := by
  set U := (range e).filter (fun u => u.Coprime e)
  have hinner : ∀ w ∈ U,
      (∑ u ∈ U, ∑ v ∈ U,
        GoldbachMajorArc.phase ((((u : ℤ) + (v : ℤ) - (n : ℤ) : ℤ) : ℝ) * ((w : ℝ) / e))) =
      (GoldbachMajorArc.ram e w) ^ 2 * GoldbachMajorArc.phase (-(n : ℝ) * ((w : ℝ) / e)) := by
    intro w hw
    have hterm : ∀ u v : ℕ,
        GoldbachMajorArc.phase ((((u : ℤ) + (v : ℤ) - (n : ℤ) : ℤ) : ℝ) * ((w : ℝ) / e)) =
          (GoldbachMajorArc.phase ((w : ℝ) * ((u : ℝ) / e)) *
            GoldbachMajorArc.phase (-(n : ℝ) * ((w : ℝ) / e))) *
            GoldbachMajorArc.phase ((w : ℝ) * ((v : ℝ) / e)) := by
      intro u v
      rw [← ph_add, ← ph_add]
      apply congrArg GoldbachMajorArc.phase
      push_cast; ring
    have h1 : (∑ u ∈ U, ∑ v ∈ U,
        GoldbachMajorArc.phase ((((u : ℤ) + (v : ℤ) - (n : ℤ) : ℤ) : ℝ) * ((w : ℝ) / e))) =
        (∑ u ∈ U, GoldbachMajorArc.phase ((w : ℝ) * ((u : ℝ) / e))) *
          GoldbachMajorArc.phase (-(n : ℝ) * ((w : ℝ) / e)) *
          (∑ v ∈ U, GoldbachMajorArc.phase ((w : ℝ) * ((v : ℝ) / e))) := by
      calc _ = ∑ u ∈ U, ∑ v ∈ U,
            (GoldbachMajorArc.phase ((w : ℝ) * ((u : ℝ) / e)) *
              GoldbachMajorArc.phase (-(n : ℝ) * ((w : ℝ) / e))) *
              GoldbachMajorArc.phase ((w : ℝ) * ((v : ℝ) / e)) :=
        Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => hterm u v
        _ = _ := sum_mul_sum_mul U U
          (fun u => GoldbachMajorArc.phase ((w : ℝ) * ((u : ℝ) / e)))
          (fun v => GoldbachMajorArc.phase ((w : ℝ) * ((v : ℝ) / e)))
          (GoldbachMajorArc.phase (-(n : ℝ) * ((w : ℝ) / e)))
    calc _ = (∑ u ∈ U, GoldbachMajorArc.phase ((w : ℝ) * ((u : ℝ) / e))) *
          GoldbachMajorArc.phase (-(n : ℝ) * ((w : ℝ) / e)) *
          (∑ v ∈ U, GoldbachMajorArc.phase ((w : ℝ) * ((v : ℝ) / e))) := h1
      _ = GoldbachMajorArc.ram e w ^ 2 * GoldbachMajorArc.phase (-(n : ℝ) * ((w : ℝ) / e)) := by
        rw [sum_units_phase e w]
        ring
  have hswap : (∑ u ∈ U, ∑ v ∈ U, ramZ e ((u : ℤ) + (v : ℤ) - (n : ℤ))) =
      ∑ w ∈ U, ∑ u ∈ U, ∑ v ∈ U,
        GoldbachMajorArc.phase ((((u : ℤ) + (v : ℤ) - (n : ℤ) : ℤ) : ℝ) * ((w : ℝ) / e)) := by
    unfold ramZ
    calc _ = ∑ u ∈ U, ∑ w ∈ U, ∑ v ∈ U,
        GoldbachMajorArc.phase ((((u : ℤ) + (v : ℤ) - (n : ℤ) : ℤ) : ℝ) * ((w : ℝ) / e)) :=
      Finset.sum_congr rfl fun u _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [hswap]
  refine (Finset.sum_congr rfl fun w hw => hinner w hw).trans ?_
  have hunit : ∀ w ∈ U, GoldbachMajorArc.ram e w = GoldbachMajorArc.ram e 1 :=
    fun w hw => GoldbachMajorArc.ram_unit e w (mem_filter.mp hw).2
  have hφ : ((e.totient : ℂ)) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr he).ne'
  have hstep : (∑ w ∈ U,
      (GoldbachMajorArc.ram e w) ^ 2 * GoldbachMajorArc.phase (-(n : ℝ) * ((w : ℝ) / e))) =
      ((e.totient : ℂ)) ^ 2 * ∑ w ∈ U,
        (GoldbachMajorArc.unitMean e w) ^ 2 * GoldbachMajorArc.phase (-(n : ℝ) * ((w : ℝ) / e)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [hunit w hw, GoldbachMajorArc.unitMean_eq_ram (mem_filter.mp hw).2]
    field_simp
  rw [hstep, GoldbachMajorArc.sum_centers_eq_coefficient]

/-! ### The vanishing of the class mean in the bad case -/

private theorem classMean_eq_zero_of_bad (q a q' a' : ℕ) (_hq : 0 < q) (ha : a < q)
    (hca : a.Coprime q) (hq' : 0 < q') (ha' : a'.Coprime q')
    (hbad : ¬ (q' / Nat.gcd q q').Coprime q) : classMean q a q' a' = 0 := by
  set g := Nat.gcd q q'
  set e := q' / g
  have hgq : g ∣ q := Nat.gcd_dvd_left q q'
  have hgq' : g ∣ q' := Nat.gcd_dvd_right q q'
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_right q hq'
  have hq'e : q' = g * e := (Nat.mul_div_cancel' hgq').symm
  have hepos : 0 < e := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at hq'e; omega)
  have hne : ¬ e.Coprime q := hbad
  have hgcd : Nat.gcd e q ≠ 1 := fun h => hne (Nat.coprime_iff_gcd_eq_one.mpr h)
  set ℓ := (Nat.gcd e q).minFac
  have hℓ : ℓ.Prime := Nat.minFac_prime hgcd
  have hℓe : ℓ ∣ e := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left e q)
  have hℓq : ℓ ∣ q := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right e q)
  set δ := e / ℓ
  have heℓ : e = ℓ * δ := (Nat.mul_div_cancel' hℓe).symm
  have hδpos : 0 < δ := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at heℓ; omega)
  have hcm : classMean q a q' a' =
      (∑ j ∈ (range e).filter (fun j => (a + q * j).Coprime q'),
        GoldbachMajorArc.phase (((a + q * j : ℕ) : ℝ) * ((a' : ℝ) / q'))) /
          (Nat.lcm q q').totient := classMean_eq q a q' a' ha
  have hfs : (range e).filter (fun j => (a + q * j).Coprime q') =
      (range e).filter (fun j => ((a + q * j) % e).Coprime e) :=
    filter_coprime_swap q a q' hca
  rw [hcm, hfs]
  set T := (range e).filter (fun j => ((a + q * j) % e).Coprime e)
  suffices hS : (∑ j ∈ T,
      GoldbachMajorArc.phase (((a + q * j : ℕ) : ℝ) * ((a' : ℝ) / q'))) = 0 by
    rw [hS, zero_div]
  have hmod : ∀ j : ℕ, (a + q * ((j + δ) % e)) % e = (a + q * (j + δ)) % e := by
    intro j
    have h1 : (j + δ) % e + e * ((j + δ) / e) = j + δ := Nat.mod_add_div (j + δ) e
    have h2 : (a + q * ((j + δ) % e)) + q * ((j + δ) / e) * e = a + q * (j + δ) := by
      calc (a + q * ((j + δ) % e)) + q * ((j + δ) / e) * e
        = a + q * ((j + δ) % e + e * ((j + δ) / e)) := by ring
        _ = a + q * (j + δ) := by rw [h1]
    have h3 := Nat.add_mul_mod_self_right (a + q * ((j + δ) % e)) (q * ((j + δ) / e)) e
    rw [← h3, h2]
  have hcop : ∀ j : ℕ, ((a + q * (j + δ)) % e).Coprime e ↔ ((a + q * j) % e).Coprime e := by
    intro j
    rw [← coprime_mod_iff (a + q * (j + δ)) e, ← coprime_mod_iff (a + q * j) e, heℓ,
      coprime_mul_iff (a + q * (j + δ)) ℓ δ, coprime_mul_iff (a + q * j) ℓ δ]
    have hqℓ : q = ℓ * (q / ℓ) := (Nat.mul_div_cancel' hℓq).symm
    have hq3 : q * δ = ((q / ℓ) * δ) * ℓ := by
      conv_lhs => rw [hqℓ]
      ring
    have h4 : a + q * (j + δ) = (a + q * j) + ((q / ℓ) * δ) * ℓ := by
      calc a + q * (j + δ) = a + (q * j + q * δ) := by ring
        _ = (a + q * j) + q * δ := by ring
        _ = (a + q * j) + ((q / ℓ) * δ) * ℓ := by rw [hq3]
    have h5 : a + q * (j + δ) = (a + q * j) + q * δ := by ring
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, ?_⟩
      · rw [h4] at h1
        exact (Nat.coprime_add_mul_right_left (a + q * j) ℓ ((q / ℓ) * δ)).mp h1
      · rw [h5] at h2
        exact ((Nat.coprime_add_mul_right_right δ (a + q * j) q).mp h2.symm).symm
    · rintro ⟨h1, h2⟩
      refine ⟨?_, ?_⟩
      · rw [h4]
        exact (Nat.coprime_add_mul_right_left (a + q * j) ℓ ((q / ℓ) * δ)).mpr h1
      · rw [h5]
        exact ((Nat.coprime_add_mul_right_right δ (a + q * j) q).mpr h2.symm).symm
  have hσ : ∀ j ∈ T, (j + δ) % e ∈ T := by
    intro j hj
    have hj' := mem_filter.mp hj
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hepos), ?_⟩
    rw [hmod j, hcop j]
    exact hj'.2
  have hσinj : Set.InjOn (fun j => (j + δ) % e) ↑T := by
    intro j₁ hj₁ j₂ hj₂ heq
    have h1 : (j₁ + δ) ≡ (j₂ + δ) [MOD e] := heq
    have h2 : j₁ ≡ j₂ [MOD e] := Nat.ModEq.add_right_cancel (Nat.ModEq.refl δ) h1
    have h3 : j₁ % e = j₂ % e := h2
    rw [Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hj₁).1),
      Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hj₂).1)] at h3
    exact h3
  have himg : T.image (fun j => (j + δ) % e) = T := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
      exact hσ j hj
    · rw [Finset.card_image_of_injOn hσinj]
  have hq'dvd : q' ∣ q * e := by
    refine ⟨q / g, ?_⟩
    have hq0 : q = g * (q / g) := (Nat.mul_div_cancel' hgq).symm
    rw [hq'e]
    conv_lhs => rw [hq0]
    ring
  have hph : ∀ j : ℕ,
      GoldbachMajorArc.phase (((a + q * ((j + δ) % e) : ℕ) : ℝ) * ((a' : ℝ) / q')) =
        GoldbachMajorArc.phase (((a + q * (j + δ) : ℕ) : ℝ) * ((a' : ℝ) / q')) := by
    intro j
    have h2 : (a + q * ((j + δ) % e) : ℕ) + q * e * ((j + δ) / e) = a + q * (j + δ) := by
      calc (a + q * ((j + δ) % e)) + q * e * ((j + δ) / e)
        = a + q * ((j + δ) % e + e * ((j + δ) / e)) := by ring
        _ = a + q * (j + δ) := by rw [Nat.mod_add_div]
    obtain ⟨K, hK⟩ := hq'dvd.mul_right ((j + δ) / e)
    have h3 : (a + q * (j + δ) : ℕ) = (a + q * ((j + δ) % e)) + q' * K := by
      rw [← h2, hK]
    have hq'0 : (q' : ℝ) ≠ 0 := by exact_mod_cast hq'.ne'
    have h4 : (((a + q * (j + δ) : ℕ) : ℝ) * ((a' : ℝ) / q')) =
        (((a + q * ((j + δ) % e) : ℕ) : ℝ) * ((a' : ℝ) / q')) + ((K * a' : ℕ) : ℝ) := by
      rw [h3]; push_cast
      field_simp
    rw [h4, ph_add, ph_nat, mul_one]
  have hf : ∀ j : ℕ,
      GoldbachMajorArc.phase (((a + q * ((j + δ) % e) : ℕ) : ℝ) * ((a' : ℝ) / q')) =
        GoldbachMajorArc.phase (((q * δ : ℕ) : ℝ) * ((a' : ℝ) / q')) *
          GoldbachMajorArc.phase (((a + q * j : ℕ) : ℝ) * ((a' : ℝ) / q')) := by
    intro j
    rw [hph j]
    have h5 : (((a + q * (j + δ) : ℕ) : ℝ) * ((a' : ℝ) / q')) =
        (((a + q * j : ℕ) : ℝ) * ((a' : ℝ) / q')) + (((q * δ : ℕ) : ℝ) * ((a' : ℝ) / q')) := by
      push_cast; ring
    rw [h5, ph_add, mul_comm]
  have hsum : (∑ j ∈ T, GoldbachMajorArc.phase (((a + q * j : ℕ) : ℝ) * ((a' : ℝ) / q'))) =
      ∑ j ∈ T, GoldbachMajorArc.phase (((a + q * ((j + δ) % e) : ℕ) : ℝ) * ((a' : ℝ) / q')) := by
    conv_lhs => rw [← himg]
    exact Finset.sum_image hσinj
  have hsum2 : (∑ j ∈ T, GoldbachMajorArc.phase (((a + q * j : ℕ) : ℝ) * ((a' : ℝ) / q'))) =
      GoldbachMajorArc.phase (((q * δ : ℕ) : ℝ) * ((a' : ℝ) / q')) *
        ∑ j ∈ T, GoldbachMajorArc.phase (((a + q * j : ℕ) : ℝ) * ((a' : ℝ) / q')) := by
    calc _ = ∑ j ∈ T, GoldbachMajorArc.phase (((a + q * ((j + δ) % e) : ℕ) : ℝ) * ((a' : ℝ) / q')) :=
        hsum
      _ = ∑ j ∈ T, GoldbachMajorArc.phase (((q * δ : ℕ) : ℝ) * ((a' : ℝ) / q')) *
            GoldbachMajorArc.phase (((a + q * j : ℕ) : ℝ) * ((a' : ℝ) / q')) :=
        Finset.sum_congr rfl fun j _ => hf j
      _ = _ := (Finset.mul_sum _ _ _).symm
  have hω : GoldbachMajorArc.phase (((q * δ : ℕ) : ℝ) * ((a' : ℝ) / q')) ≠ 1 := by
    refine ph_ne_one _ (fun k hk => ?_)
    have hq'0 : (q' : ℝ) ≠ 0 := by exact_mod_cast hq'.ne'
    have h1 : ((q * δ * a' : ℕ) : ℝ) / (q' : ℝ) = (k : ℝ) := by
      rw [← hk]; push_cast; ring
    have h2 : ((q * δ * a' : ℕ) : ℝ) = (k : ℝ) * (q' : ℝ) := (div_eq_iff hq'0).mp h1
    have hk0 : (0 : ℤ) ≤ k := by
      by_contra! hneg
      have hneg' : (k : ℝ) < 0 := by exact_mod_cast hneg
      have hpos : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast hq'
      have hmul : (k : ℝ) * (q' : ℝ) < 0 := mul_neg_of_neg_of_pos hneg' hpos
      have hL : (0 : ℝ) ≤ ((q * δ * a' : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    have h7 : (k : ℝ) = ((k.toNat : ℕ) : ℝ) := by
      have h7' : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg hk0]
      exact h7'.symm
    have hdvd : q' ∣ q * δ * a' := by
      have h8 : ((q * δ * a' : ℕ) : ℝ) = ((q' * k.toNat : ℕ) : ℝ) := by
        rw [h2, h7, Nat.cast_mul]
        ring
      exact ⟨k.toNat, Nat.cast_inj.mp h8⟩
    have hq'' : q' = g * ℓ * δ := by rw [hq'e, heℓ]; ring
    have h5 : (g * ℓ) * δ ∣ (q * a') * δ := by
      have hd : (g * ℓ) * δ ∣ q * δ * a' := by rw [← hq'']; exact hdvd
      have heq : q * δ * a' = (q * a') * δ := by ring
      rwa [heq] at hd
    have h6 : g * ℓ ∣ q * a' := Nat.dvd_of_mul_dvd_mul_right hδpos h5
    have hq0 : q = g * (q / g) := (Nat.mul_div_cancel' hgq).symm
    have h7 : g * ℓ ∣ g * ((q / g) * a') := by
      have heq : g * ((q / g) * a') = q * a' := by
        conv_rhs => rw [hq0]
        ring
      rwa [heq]
    have h8 : ℓ ∣ (q / g) * a' := Nat.dvd_of_mul_dvd_mul_left hgpos h7
    have hℓq' : ℓ ∣ q' := by
      rw [hq'e]
      obtain ⟨kk, hkk⟩ := hℓe
      exact ⟨g * kk, by rw [hkk]; ring⟩
    rcases (hℓ.dvd_mul).mp h8 with h9 | h9
    · have h10 : g * ℓ ∣ q := by rw [hq0]; exact Nat.mul_dvd_mul_left g h9
      have h11 : g * ℓ ∣ q' := by
        rw [hq'e]
        obtain ⟨kk, hkk⟩ := hℓe
        exact ⟨kk, by rw [hkk]; ring⟩
      have h12 : g * ℓ ∣ g := Nat.dvd_gcd h10 h11
      have h13 : g * ℓ ≤ g := Nat.le_of_dvd hgpos h12
      have h14 : g ≤ g * ℓ := by
        calc g = g * 1 := (mul_one g).symm
          _ ≤ g * ℓ := Nat.mul_le_mul_left g hℓ.pos
      have h14' : g * 1 ≤ g * ℓ := by simpa using h14
      have h16 : g * ℓ ≤ g * 1 := by simpa using h13
      exact hℓ.ne_one (Nat.eq_of_mul_eq_mul_left hgpos (le_antisymm h16 h14'))
    · have hcop' : ℓ.Coprime a' := (ha'.of_dvd_right hℓq').symm
      exact (hℓ.coprime_iff_not_dvd.mp hcop') h9
  have hzero : (1 - GoldbachMajorArc.phase (((q * δ : ℕ) : ℝ) * ((a' : ℝ) / q'))) *
      (∑ j ∈ T, GoldbachMajorArc.phase (((a + q * j : ℕ) : ℝ) * ((a' : ℝ) / q'))) = 0 := by
    linear_combination hsum2
  rcases mul_eq_zero.mp hzero with h | h
  · exact absurd h (sub_ne_zero.mpr hω.symm)
  · exact h

theorem classMean_sum (q a b q' n : ℕ) (hq : 0 < q) (ha : a < q) (hb : b < q)
    (hca : a.Coprime q) (hcb : b.Coprime q) (hq' : 0 < q') (hn : n % q = (a + b) % q) :
    (∑ a' ∈ (Finset.range q').filter (fun a' => a'.Coprime q'),
        classMean q a q' a' * classMean q b q' a' *
          GoldbachMajorArc.phase (-(n : ℝ) * ((a' : ℝ) / q'))) =
      if (q' / Nat.gcd q q').Coprime q then
        ((Nat.gcd q q').totient : ℂ) * GoldbachMajorArc.coefficient (q' / Nat.gcd q q') n /
          ((q.totient : ℂ) ^ 2)
      else 0 := by
  by_cases hgood : (q' / Nat.gcd q q').Coprime q
  · rw [ite_eq_left hgood]
    set g := Nat.gcd q q'
    set e := q' / g
    have hgq : g ∣ q := Nat.gcd_dvd_left q q'
    have hgq' : g ∣ q' := Nat.gcd_dvd_right q q'
    have hgpos : 0 < g := Nat.gcd_pos_of_pos_right q hq'
    have hq'e : q' = g * e := (Nat.mul_div_cancel' hgq').symm
    have hepos : 0 < e := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at hq'e; omega)
    have heq : e.Coprime q := hgood
    have hge : g.Coprime e := (heq.of_dvd_right hgq).symm
    have hMa : ∀ a' : ℕ, classMean q a q' a' =
        (∑ j ∈ (range e).filter (fun j => (a + q * j).Coprime q'),
          GoldbachMajorArc.phase (((a + q * j : ℕ) : ℝ) * ((a' : ℝ) / q'))) /
            (Nat.lcm q q').totient := fun a' => classMean_eq q a q' a' ha
    have hMb : ∀ a' : ℕ, classMean q b q' a' =
        (∑ k ∈ (range e).filter (fun k => (b + q * k).Coprime q'),
          GoldbachMajorArc.phase (((b + q * k : ℕ) : ℝ) * ((a' : ℝ) / q'))) /
            (Nat.lcm q q').totient := fun a' => classMean_eq q b q' a' hb
    simp_rw [hMa, hMb]
    have hring : ∀ (x y z c : ℂ), (x / c) * (y / c) * z = (x * y * z) / c ^ 2 :=
      fun x y z c => by ring
    simp_rw [hring]
    rw [← Finset.sum_div]
    have hexp : (∑ a' ∈ (range q').filter (fun a' => a'.Coprime q'),
        (∑ j ∈ (range e).filter (fun j => (a + q * j).Coprime q'),
          GoldbachMajorArc.phase (((a + q * j : ℕ) : ℝ) * ((a' : ℝ) / q'))) *
        (∑ k ∈ (range e).filter (fun k => (b + q * k).Coprime q'),
          GoldbachMajorArc.phase (((b + q * k : ℕ) : ℝ) * ((a' : ℝ) / q'))) *
        GoldbachMajorArc.phase (-(n : ℝ) * ((a' : ℝ) / q'))) =
      ∑ j ∈ (range e).filter (fun j => (a + q * j).Coprime q'),
        ∑ k ∈ (range e).filter (fun k => (b + q * k).Coprime q'),
          ∑ a' ∈ (range q').filter (fun a' => a'.Coprime q'),
            GoldbachMajorArc.phase (((a + q * j : ℕ) : ℝ) * ((a' : ℝ) / q')) *
            GoldbachMajorArc.phase (((b + q * k : ℕ) : ℝ) * ((a' : ℝ) / q')) *
            GoldbachMajorArc.phase (-(n : ℝ) * ((a' : ℝ) / q')) := by
      simp_rw [Finset.sum_mul_sum]
      simp_rw [Finset.sum_mul]
      exact sum_triple_swap _ _ _ _
    have hinner : ∀ j k : ℕ,
        (∑ a' ∈ (range q').filter (fun a' => a'.Coprime q'),
          GoldbachMajorArc.phase (((a + q * j : ℕ) : ℝ) * ((a' : ℝ) / q')) *
          GoldbachMajorArc.phase (((b + q * k : ℕ) : ℝ) * ((a' : ℝ) / q')) *
          GoldbachMajorArc.phase (-(n : ℝ) * ((a' : ℝ) / q'))) =
        ramZ q' (((a + q * j : ℕ) : ℤ) + ((b + q * k : ℕ) : ℤ) - (n : ℤ)) :=
      fun j k => sum_units_phase_int q' (a + q * j) (b + q * k) n
    have hTa : (range e).filter (fun j => (a + q * j).Coprime q') =
        (range e).filter (fun j => ((a + q * j) % e).Coprime e) :=
      filter_coprime_swap q a q' hca
    have hTb : (range e).filter (fun k => (b + q * k).Coprime q') =
        (range e).filter (fun k => ((b + q * k) % e).Coprime e) :=
      filter_coprime_swap q b q' hcb
    rw [hexp, hTa, hTb]
    simp_rw [hinner]
    have hN : ∀ j k : ℕ,
        ramZ q' (((a + q * j : ℕ) : ℤ) + ((b + q * k : ℕ) : ℤ) - (n : ℤ)) =
          ((g.totient : ℂ)) *
            ramZ e (((a + q * j : ℕ) : ℤ) + ((b + q * k : ℕ) : ℤ) - (n : ℤ)) := by
      intro j k
      have h1 : (a + b) % q + q * ((a + b) / q) = a + b := Nat.mod_add_div (a + b) q
      have h2 : n % q + q * (n / q) = n := Nat.mod_add_div n q
      have hN' : (((a + q * j : ℕ) : ℤ) + ((b + q * k : ℕ) : ℤ) - (n : ℤ)) =
          (q : ℤ) * (((a + b) / q : ℕ) + j + k : ℤ) - (q : ℤ) * ((n / q : ℕ) : ℤ) := by
        have h3 : ((a + b : ℕ) : ℤ) = ((a + b) % q : ℕ) + (q : ℤ) * ((a + b) / q : ℕ) := by
          exact_mod_cast (Nat.mod_add_div (a + b) q).symm
        have h4 : (n : ℤ) = (n % q : ℕ) + (q : ℤ) * (n / q : ℕ) := by
          exact_mod_cast (Nat.mod_add_div n q).symm
        have h6 : (((a + q * j : ℕ) : ℤ) + ((b + q * k : ℕ) : ℤ)) =
            ((a + b : ℕ) : ℤ) + (q : ℤ) * ((j : ℕ) + k : ℕ) := by
          have h6a : ((a + q * j : ℕ) : ℤ) = (a : ℤ) + (q : ℤ) * (j : ℤ) := by push_cast; ring
          have h6b : ((b + q * k : ℕ) : ℤ) = (b : ℤ) + (q : ℤ) * (k : ℤ) := by push_cast; ring
          rw [h6a, h6b]; push_cast; ring
        rw [h6, h4, h3, hn]; push_cast; ring
      have hdvd : (g : ℤ) ∣ (((a + q * j : ℕ) : ℤ) + ((b + q * k : ℕ) : ℤ) - (n : ℤ)) := by
        rw [hN']
        refine ⟨((q / g : ℕ) : ℤ) * (((a + b) / q : ℕ) + j + k : ℤ) -
          ((q / g : ℕ) : ℤ) * ((n / q : ℕ) : ℤ), ?_⟩
        have hq0 : (q : ℤ) = (g : ℤ) * ((q / g : ℕ) : ℤ) := by
          exact_mod_cast (Nat.mul_div_cancel' hgq).symm
        rw [hq0]
        ring
      rw [hq'e, ramZ_mul g e hgpos hepos hge, ramZ_dvd g hgpos _ hdvd]
    have hM : ∀ j k : ℕ,
        ramZ e (((a + q * j : ℕ) : ℤ) + ((b + q * k : ℕ) : ℤ) - (n : ℤ)) =
          ramZ e ((((a + q * j) % e : ℕ) : ℤ) + (((b + q * k) % e : ℕ) : ℤ) - (n : ℤ)) := by
      intro j k
      have h1 : (a + q * j) % e + e * ((a + q * j) / e) = a + q * j :=
        Nat.mod_add_div (a + q * j) e
      have h2 : (b + q * k) % e + e * ((b + q * k) / e) = b + q * k :=
        Nat.mod_add_div (b + q * k) e
      have h3 : (((a + q * j : ℕ) : ℤ) + ((b + q * k : ℕ) : ℤ) - (n : ℤ)) =
          ((((a + q * j) % e : ℕ) : ℤ) + (((b + q * k) % e : ℕ) : ℤ) - (n : ℤ)) +
            (((a + q * j) / e + (b + q * k) / e : ℕ) : ℤ) * (e : ℤ) := by
        have h4 : ((a + q * j : ℕ) : ℤ) =
            (((a + q * j) % e : ℕ) : ℤ) + (e : ℤ) * ((a + q * j) / e : ℕ) := by
          exact_mod_cast (Nat.mod_add_div (a + q * j) e).symm
        have h5 : ((b + q * k : ℕ) : ℤ) =
            (((b + q * k) % e : ℕ) : ℤ) + (e : ℤ) * ((b + q * k) / e : ℕ) := by
          exact_mod_cast (Nat.mod_add_div (b + q * k) e).symm
        rw [h4, h5]; push_cast; ring
      rw [h3, ramZ_add_mul e hepos]
    have hsum1 : (∑ j ∈ (range e).filter (fun j => ((a + q * j) % e).Coprime e),
        ∑ k ∈ (range e).filter (fun k => ((b + q * k) % e).Coprime e),
          ramZ q' (((a + q * j : ℕ) : ℤ) + ((b + q * k : ℕ) : ℤ) - (n : ℤ))) =
        ((g.totient : ℂ)) * ∑ j ∈ (range e).filter (fun j => ((a + q * j) % e).Coprime e),
          ∑ k ∈ (range e).filter (fun k => ((b + q * k) % e).Coprime e),
            ramZ e ((((a + q * j) % e : ℕ) : ℤ) + (((b + q * k) % e : ℕ) : ℤ) - (n : ℤ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hN j k, hM j k]
    have hinner_aff : ∀ u : ℕ,
        (∑ k ∈ (range e).filter (fun k => ((b + q * k) % e).Coprime e),
          ramZ e ((u : ℤ) + (((b + q * k) % e : ℕ) : ℤ) - (n : ℤ))) =
        ∑ v ∈ (range e).filter (fun v => v.Coprime e),
          ramZ e ((u : ℤ) + (v : ℤ) - (n : ℤ)) :=
      fun u => sum_affine e q b heq (fun v => ramZ e ((u : ℤ) + (v : ℤ) - (n : ℤ)))
    have hsum2 : (∑ j ∈ (range e).filter (fun j => ((a + q * j) % e).Coprime e),
        ∑ k ∈ (range e).filter (fun k => ((b + q * k) % e).Coprime e),
          ramZ e ((((a + q * j) % e : ℕ) : ℤ) + (((b + q * k) % e : ℕ) : ℤ) - (n : ℤ))) =
        ∑ u ∈ (range e).filter (fun u => u.Coprime e),
          ∑ v ∈ (range e).filter (fun v => v.Coprime e),
            ramZ e ((u : ℤ) + (v : ℤ) - (n : ℤ)) := by
      have h1 : ∀ j : ℕ,
          (∑ k ∈ (range e).filter (fun k => ((b + q * k) % e).Coprime e),
            ramZ e ((((a + q * j) % e : ℕ) : ℤ) + (((b + q * k) % e : ℕ) : ℤ) - (n : ℤ))) =
          ∑ v ∈ (range e).filter (fun v => v.Coprime e),
            ramZ e ((((a + q * j) % e : ℕ) : ℤ) + (v : ℤ) - (n : ℤ)) := fun j => hinner_aff _
      simp_rw [h1]
      exact sum_affine e q a heq
        (fun u => ∑ v ∈ (range e).filter (fun v => v.Coprime e),
          ramZ e ((u : ℤ) + (v : ℤ) - (n : ℤ)))
    rw [hsum1, hsum2, sum_ramZ_units e n hepos]
    have hφL : ((Nat.lcm q q').totient : ℂ) = ((q.totient : ℂ)) * ((e.totient : ℂ)) := by
      rw [lcm_eq q q', Nat.totient_mul heq.symm, Nat.cast_mul]
    have hφe : ((e.totient : ℂ)) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hepos).ne'
    have hφq : ((q.totient : ℂ)) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hq).ne'
    rw [hφL]
    field_simp
  · rw [ite_eq_right hgood]
    refine Finset.sum_eq_zero fun a' ha' => ?_
    have ha'' : a'.Coprime q' := (mem_filter.mp ha').2
    rw [classMean_eq_zero_of_bad q a q' a' hq ha hca hq' ha'' hgood,
      classMean_eq_zero_of_bad q b q' a' hq hb hcb hq' ha'' hgood]
    ring


/-! ### The restricted arithmetic floor -/

private theorem aux_coefficient_not_squarefree {q : ℕ} (n : ℕ) (hq : 0 < q)
    (hs : ¬ Squarefree q) : GoldbachMajorArc.coefficient q n = 0 := by
  induction q using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => exact (hs squarefree_one).elim
  | prime_pow p k hp hk =>
    cases k with
    | zero => omega
    | succ k =>
      cases k with
      | zero => exact (hs (by simpa using hp.squarefree)).elim
      | succ j => exact GoldbachMajorArc.coefficient_higher_power hp j n
  | coprime a b ha hb hab ia ib =>
    rw [GoldbachMajorArc.coefficient_mul (by omega) (by omega) hab]
    by_cases h : Squarefree a
    · rw [ib (by omega) (fun h' => hs ((Nat.squarefree_mul hab).mpr ⟨h, h'⟩)), mul_zero]
    · rw [ia (by omega) h, zero_mul]

private theorem aux_coefficient_prime_product (n : ℕ) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime) :
    GoldbachMajorArc.coefficient (∏ p ∈ s, p) n =
      ((∏ p ∈ s, GoldbachMajorArc.localCoefficient p n : ℝ) : ℂ) := by
  induction s using Finset.induction_on with
  | empty => simp [GoldbachMajorArc.coefficient_one]
  | @insert p s hp ih =>
    have hprime := hs p (mem_insert_self _ _)
    have hs' : ∀ r ∈ s, r.Prime := fun r hr => hs r (mem_insert_of_mem hr)
    have hcop : p.Coprime (∏ r ∈ s, r) := Nat.coprime_prod_right_iff.mpr fun r hr =>
      (Nat.coprime_primes hprime (hs' r hr)).mpr fun he => hp (he ▸ hr)
    rw [prod_insert hp, prod_insert hp,
      GoldbachMajorArc.coefficient_mul hprime.pos (prod_pos fun r hr => (hs' r hr).pos) hcop,
      GoldbachMajorArc.coefficient_prime hprime, ih hs', Complex.ofReal_mul]

private theorem aux_reindex_denominators (Q q n : ℕ) (W : ℕ → ℝ) (hcut : ∀ k, Q < k → W k = 0) :
    (∑ e ∈ (Icc 1 Q).filter (fun e => e.Coprime q),
        (GoldbachMajorArc.coefficient e n).re * W e) =
    ∑ t ∈ ((range (Q + 1)).filter (fun p => p.Prime ∧ ¬ p ∣ q)).powerset,
      (∏ p ∈ t, GoldbachMajorArc.localCoefficient p n) * W (∏ p ∈ t, p) := by
  classical
  let P := (range (Q + 1)).filter (fun p => p.Prime ∧ ¬ p ∣ q)
  have hprime {t : Finset ℕ} (ht : t ∈ P.powerset) : ∀ p ∈ t, p.Prime :=
    fun p hp => (mem_filter.mp (mem_powerset.mp ht hp)).2.1
  have hnodvd {t : Finset ℕ} (ht : t ∈ P.powerset) : ∀ p ∈ t, ¬ p ∣ q :=
    fun p hp => (mem_filter.mp (mem_powerset.mp ht hp)).2.2
  have hsq_prod : ∀ t : Finset ℕ, (∀ p ∈ t, p.Prime) → Squarefree (∏ p ∈ t, p) := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _; simp
    | @insert p s hp ih =>
      intro hpr
      rw [prod_insert hp]
      have hcop : p.Coprime (∏ r ∈ s, r) := Nat.coprime_prod_right_iff.mpr fun r hr =>
        (Nat.coprime_primes (hpr p (mem_insert_self _ _))
          (hpr r (mem_insert_of_mem hr))).mpr fun he => hp (he ▸ hr)
      exact (Nat.squarefree_mul hcop).mpr
        ⟨(hpr p (mem_insert_self _ _)).squarefree,
          ih fun r hr => hpr r (mem_insert_of_mem hr)⟩
  have hL : (∑ e ∈ (Icc 1 Q).filter (fun e => e.Coprime q),
      (GoldbachMajorArc.coefficient e n).re * W e) =
      ∑ e ∈ ((Icc 1 Q).filter (fun e => e.Coprime q)).filter Squarefree,
        (GoldbachMajorArc.coefficient e n).re * W e := by
    simp only [Finset.sum_filter]
    refine Finset.sum_congr rfl fun e he => ?_
    by_cases hsq : Squarefree e
    · simp [hsq]
    · have he0 : 0 < e := (mem_Icc.mp he).1
      rw [aux_coefficient_not_squarefree n he0 hsq]
      simp [hsq]
  have hR : (∑ t ∈ P.powerset,
      (∏ p ∈ t, GoldbachMajorArc.localCoefficient p n) * W (∏ p ∈ t, p)) =
      ∑ t ∈ (P.powerset).filter (fun t => ∏ p ∈ t, p ≤ Q),
        (∏ p ∈ t, GoldbachMajorArc.localCoefficient p n) * W (∏ p ∈ t, p) := by
    simp only [Finset.sum_filter]
    refine Finset.sum_congr rfl fun t ht => ?_
    by_cases hle : ∏ p ∈ t, p ≤ Q
    · simp [hle]
    · have hW : W (∏ p ∈ t, p) = 0 := hcut _ (lt_of_not_ge hle)
      simp [hle, hW]
  rw [hL, hR]
  symm
  refine Finset.sum_bij (fun t _ => ∏ p ∈ t, p) ?_ ?_ ?_ ?_
  · intro t ht
    have ht' := mem_filter.mp ht
    have hpr : ∀ p ∈ t, p.Prime := hprime ht'.1
    have hnd : ∀ p ∈ t, ¬ p ∣ q := hnodvd ht'.1
    have hpos : 0 < ∏ p ∈ t, p := prod_pos fun p hp => (hpr p hp).pos
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hpos, ht'.2⟩, ?_⟩, hsq_prod t hpr⟩
    rw [Nat.coprime_comm]
    exact Nat.coprime_prod_right_iff.mpr fun p hp =>
      ((hpr p hp).coprime_iff_not_dvd.mpr (hnd p hp)).symm
  · intro t₁ ht₁ t₂ ht₂ heq
    have h1 : ∀ p ∈ t₁, p.Prime := hprime (mem_filter.mp ht₁).1
    have h2 : ∀ p ∈ t₂, p.Prime := hprime (mem_filter.mp ht₂).1
    calc t₁ = (∏ p ∈ t₁, p).primeFactors := (Nat.primeFactors_prod h1).symm
      _ = (∏ p ∈ t₂, p).primeFactors := by rw [heq]
      _ = t₂ := Nat.primeFactors_prod h2
  · intro e he
    have he' := mem_filter.mp he
    have he'' := mem_filter.mp he'.1
    have hIcc := mem_Icc.mp he''.1
    have hsq : Squarefree e := he'.2
    have hcop : e.Coprime q := he''.2
    have hprod : ∏ p ∈ e.primeFactors, p = e := Nat.prod_primeFactors_of_squarefree hsq
    have hsub : e.primeFactors ∈ P.powerset := by
      apply mem_powerset.mpr
      intro p hp
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
      refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ?_), hpp, ?_⟩
      · exact (Nat.le_of_mem_primeFactors hp).trans hIcc.2
      · intro hpd
        have hd : p ∣ Nat.gcd e q := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) hpd
        rw [hcop.gcd_eq_one] at hd
        exact hpp.ne_one (Nat.eq_one_of_dvd_one hd)
    refine ⟨e.primeFactors, mem_filter.mpr ⟨hsub, by rw [hprod]; exact hIcc.2⟩, hprod⟩
  · intro t ht
    have hpr : ∀ p ∈ t, p.Prime := hprime (mem_filter.mp ht).1
    rw [aux_coefficient_prime_product n t hpr, Complex.ofReal_re]

private theorem aux_signed_powerset_floor (n : ℕ) (W : ℕ → ℝ) (hnonneg : ∀ k, 0 ≤ W k)
    (hmono : ∀ i j, 0 < i → i ≤ j → W j ≤ W i)
    (B G : Finset ℕ) (hB : ∀ p ∈ B, (p.Prime ∧ 2 < p) ∧ ¬ p ∣ n)
    (hG : ∀ p ∈ G, p.Prime ∧ p ∣ n) (d : ℕ) (hd : 0 < d) :
    W d / 3 ≤ ∑ t ∈ (G ∪ B).powerset,
      (∏ p ∈ t, GoldbachMajorArc.localCoefficient p n) * W (d * ∏ p ∈ t, p) := by
  classical
  induction G using Finset.induction_on generalizing d with
  | empty =>
    rw [empty_union]
    apply (GoldbachMajorArc.negative_factors_lower (fun p hp => (hB p hp).1) W hnonneg hmono hd).trans
    apply le_of_eq
    apply sum_congr rfl
    intro t ht
    congr 1
    apply prod_congr rfl
    intro p hp
    simp [GoldbachMajorArc.localCoefficient, GoldbachMajorArc.badFactor,
      (hB p (mem_powerset.mp ht hp)).2]
  | @insert p G hp ih =>
    have hp' := hG p (mem_insert_self _ _)
    have hG' : ∀ r ∈ G, r.Prime ∧ r ∣ n := fun r hr => hG _ (mem_insert_of_mem hr)
    have hpB : p ∉ B := fun h => (hB p h).2 hp'.2
    have hpGB : p ∉ G ∪ B := by simp [hp, hpB]
    have hsign : 0 ≤ GoldbachMajorArc.localCoefficient p n := by
      have h : (1 : ℝ) < p := by exact_mod_cast hp'.1.one_lt
      simp [GoldbachMajorArc.localCoefficient, hp'.2, le_of_lt h]
    rw [insert_union, sum_powerset_insert hpGB]
    have hsecond : 0 ≤ ∑ t ∈ (G ∪ B).powerset,
        (∏ r ∈ insert p t, GoldbachMajorArc.localCoefficient r n) *
          W (d * ∏ r ∈ insert p t, r) := by
      calc
        0 ≤ GoldbachMajorArc.localCoefficient p n * (∑ t ∈ (G ∪ B).powerset,
            (∏ r ∈ t, GoldbachMajorArc.localCoefficient r n) * W (d * p * ∏ r ∈ t, r)) :=
          mul_nonneg hsign ((div_nonneg (hnonneg _) (by norm_num)).trans
            (ih hG' _ (Nat.mul_pos hd hp'.1.pos)))
        _ = _ := by
          rw [mul_sum]
          apply sum_congr rfl
          intro t ht
          have hpt : p ∉ t := fun h => hpGB (mem_powerset.mp ht h)
          rw [prod_insert hpt, prod_insert hpt, ← mul_assoc d,
            mul_assoc (GoldbachMajorArc.localCoefficient p n)]
    linarith [ih hG' d hd]

theorem restricted_floor (Q q n : ℕ) (hn : Even n) (W : ℕ → ℝ) (hnonneg : ∀ k, 0 ≤ W k)
    (hanti : Antitone W) (hcut : ∀ k, Q < k → W k = 0) :
    W 1 / 3 ≤ ∑ e ∈ (Finset.Icc 1 Q).filter (fun e => e.Coprime q),
      (GoldbachMajorArc.coefficient e n).re * W e := by
  classical
  let P := (range (Q+1)).filter (fun p => p.Prime ∧ ¬ p ∣ q)
  let G := P.filter (fun p => p ∣ n)
  let B := P.filter (fun p => ¬ p ∣ n)
  have hGB : G ∪ B = P := by ext p; simp [G, B]; tauto
  have hB (p : ℕ) (hp : p ∈ B) : (p.Prime ∧ 2 < p) ∧ ¬ p ∣ n := by
    have hp' := (mem_filter.mp hp)
    have hpr := (mem_filter.mp hp'.1).2.1
    have hne : p ≠ 2 := fun e => hp'.2 (e ▸ even_iff_two_dvd.mp hn)
    exact ⟨⟨hpr, lt_of_le_of_ne hpr.two_le (Ne.symm hne)⟩, hp'.2⟩
  have hG (p : ℕ) (hp : p ∈ G) : p.Prime ∧ p ∣ n :=
    ⟨(mem_filter.mp (mem_filter.mp hp).1).2.1, (mem_filter.mp hp).2⟩
  have h := aux_signed_powerset_floor n W hnonneg (fun i j _ hij => hanti hij) B G hB hG 1
    zero_lt_one
  rw [hGB] at h
  rw [aux_reindex_denominators Q q n W hcut]
  simpa only [one_mul] using h


/-! ### The class series floor -/

private theorem classMean_sum_re (q a b q' n : ℕ) (hq : 0 < q) (ha : a < q) (hb : b < q)
    (hca : a.Coprime q) (hcb : b.Coprime q) (hq' : 0 < q') (hnq : n % q = (a + b) % q) :
    (∑ a' ∈ (range q').filter (fun a' => a'.Coprime q'),
        (classMean q a q' a' * classMean q b q' a' *
          GoldbachMajorArc.phase (-(n : ℝ) * ((a' : ℝ) / q'))).re) =
      if (q' / Nat.gcd q q').Coprime q then
        ((Nat.gcd q q').totient : ℝ) * (GoldbachMajorArc.coefficient (q' / Nat.gcd q q') n).re /
          ((q.totient : ℝ) ^ 2)
      else 0 := by
  rw [← Complex.re_sum]
  rw [classMean_sum q a b q' n hq ha hb hca hcb hq' hnq]
  by_cases h : (q' / Nat.gcd q q').Coprime q
  · rw [ite_eq_left h, ite_eq_left h]
    have he : 0 < q' / Nat.gcd q q' :=
      Nat.div_pos (Nat.le_of_dvd hq' (Nat.gcd_dvd_right q q')) (Nat.gcd_pos_of_pos_right q hq')
    have him : (GoldbachMajorArc.coefficient (q' / Nat.gcd q q') n).im = 0 :=
      GoldbachMajorArc.coefficient_im_zero n he
    have hz : GoldbachMajorArc.coefficient (q' / Nat.gcd q q') n =
        ((GoldbachMajorArc.coefficient (q' / Nat.gcd q q') n).re : ℂ) := by
      apply Complex.ext
      · rfl
      · simpa using him
    have hkey : ((Nat.gcd q q').totient : ℂ) *
        ((GoldbachMajorArc.coefficient (q' / Nat.gcd q q') n).re : ℂ) =
        ((((Nat.gcd q q').totient : ℝ) *
          (GoldbachMajorArc.coefficient (q' / Nat.gcd q q') n).re : ℝ) : ℂ) := by
      push_cast; ring
    have hkey2 : ((q.totient : ℂ)) ^ 2 = ((((q.totient : ℝ) ^ 2) : ℝ) : ℂ) := by
      push_cast; ring
    conv_lhs => rw [hz, hkey, hkey2, ← Complex.ofReal_div, Complex.ofReal_re]
  · rw [ite_eq_right h, ite_eq_right h]
    simp

theorem class_series_floor (Q q a b n : ℕ) (hq : 0 < q) (ha : a < q) (hb : b < q)
    (hca : a.Coprime q) (hcb : b.Coprime q) (hnq : n % q = (a + b) % q) (hn : Even n)
    (K : ℕ → ℝ) (hK0 : ∀ k, 0 ≤ K k) (hKanti : Antitone K) (hKcut : ∀ k, Q < k → K k = 0) :
    (∑ g ∈ q.divisors, (g.totient : ℝ) * K g) / (3 * (q.totient : ℝ) ^ 2) ≤
      ∑ q' ∈ Finset.Icc 1 Q,
        (∑ a' ∈ (Finset.range q').filter (fun a' => a'.Coprime q'),
          (classMean q a q' a' * classMean q b q' a' *
            GoldbachMajorArc.phase (-(n : ℝ) * ((a' : ℝ) / q'))).re) * K q' := by
  classical
  have hstep1 : (∑ q' ∈ Icc 1 Q,
        (∑ a' ∈ (range q').filter (fun a' => a'.Coprime q'),
          (classMean q a q' a' * classMean q b q' a' *
            GoldbachMajorArc.phase (-(n : ℝ) * ((a' : ℝ) / q'))).re) * K q') =
      ∑ q' ∈ (Icc 1 Q).filter (fun q' => (q' / Nat.gcd q q').Coprime q),
        ((Nat.gcd q q').totient : ℝ) * (GoldbachMajorArc.coefficient (q' / Nat.gcd q q') n).re /
          ((q.totient : ℝ) ^ 2) * K q' := by
    conv_rhs => rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun q' hq'mem => ?_
    have hq' : 0 < q' := by have := (mem_Icc.mp hq'mem).1; omega
    rw [classMean_sum_re q a b q' n hq ha hb hca hcb hq' hnq]
    by_cases hP : (q' / Nat.gcd q q').Coprime q
    · rw [ite_eq_left hP, ite_eq_left hP]
    · rw [ite_eq_right hP, ite_eq_right hP, zero_mul]
  rw [hstep1]
  have hstep2 : (∑ q' ∈ (Icc 1 Q).filter (fun q' => (q' / Nat.gcd q q').Coprime q),
        ((Nat.gcd q q').totient : ℝ) * (GoldbachMajorArc.coefficient (q' / Nat.gcd q q') n).re /
          ((q.totient : ℝ) ^ 2) * K q') =
      ∑ g ∈ q.divisors, ∑ e ∈ (Icc 1 (Q / g)).filter (fun e => e.Coprime q),
        ((g.totient : ℝ) * (GoldbachMajorArc.coefficient e n).re / ((q.totient : ℝ) ^ 2)) *
          K (g * e) := by
    rw [Finset.sum_sigma']
    symm
    have hgcd_of : ∀ p ∈ q.divisors.sigma
        (fun g => (Icc 1 (Q / g)).filter (fun e => e.Coprime q)),
        Nat.gcd q (p.1 * p.2) = p.1 := by
      intro p hp
      obtain ⟨hg, he⟩ := Finset.mem_sigma.mp hp
      have hgq : p.1 ∣ q := (Nat.mem_divisors.mp hg).1
      have hcop : p.2.Coprime q := (mem_filter.mp he).2
      have hd1 : p.1 ∣ Nat.gcd q (p.1 * p.2) := Nat.dvd_gcd hgq (dvd_mul_right p.1 p.2)
      have hd2 : Nat.gcd q (p.1 * p.2) ∣ p.1 := by
        have hcopd : (Nat.gcd q (p.1 * p.2)).Coprime p.2 :=
          (hcop.of_dvd_right (Nat.gcd_dvd_left q (p.1 * p.2))).symm
        exact hcopd.dvd_of_dvd_mul_right (Nat.gcd_dvd_right q (p.1 * p.2))
      exact Nat.dvd_antisymm hd2 hd1
    refine Finset.sum_bij (fun p _ => p.1 * p.2) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨hg, he⟩ := Finset.mem_sigma.mp hp
      have hgpos : 0 < p.1 := Nat.pos_of_mem_divisors hg
      have he' := mem_filter.mp he
      have heIcc := mem_Icc.mp he'.1
      have he1 : 1 ≤ p.2 := heIcc.1
      have hge : p.1 * p.2 ≤ Q :=
        le_trans (Nat.mul_le_mul_left p.1 heIcc.2) (Nat.mul_div_le Q p.1)
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hgpos (by omega), hge⟩, ?_⟩
      rw [hgcd_of p hp, Nat.mul_div_cancel_left _ hgpos]
      exact he'.2
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 := hgcd_of p₁ hp₁
      have h2 := hgcd_of p₂ hp₂
      have h12 : p₁.1 = p₂.1 := by
        calc p₁.1 = Nat.gcd q (p₁.1 * p₁.2) := h1.symm
          _ = Nat.gcd q (p₂.1 * p₂.2) := by rw [heq]
          _ = p₂.1 := h2
      have hgpos : 0 < p₁.1 := Nat.pos_of_mem_divisors (Finset.mem_sigma.mp hp₁).1
      have h22 : p₁.2 = p₂.2 := by
        have hmul : p₁.1 * p₁.2 = p₁.1 * p₂.2 := by
          calc p₁.1 * p₁.2 = p₂.1 * p₂.2 := heq
            _ = p₁.1 * p₂.2 := by rw [← h12]
        exact Nat.eq_of_mul_eq_mul_left hgpos hmul
      exact Sigma.ext h12 (heq_of_eq h22)
    · intro q' hq'T
      have hq'I := mem_filter.mp hq'T
      have hIcc := mem_Icc.mp hq'I.1
      have hq'pos : 0 < q' := by have := hIcc.1; omega
      have hgpos : 0 < Nat.gcd q q' := Nat.gcd_pos_of_pos_right q hq'pos
      refine ⟨⟨Nat.gcd q q', q' / Nat.gcd q q'⟩, ?_, ?_⟩
      · rw [Finset.mem_sigma]
        refine ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left q q', hq.ne'⟩, ?_⟩
        refine mem_filter.mpr ⟨mem_Icc.mpr ⟨?_, Nat.div_le_div_right hIcc.2⟩, hq'I.2⟩
        exact Nat.div_pos (Nat.le_of_dvd hq'pos (Nat.gcd_dvd_right q q')) hgpos
      · exact Nat.mul_div_cancel' (Nat.gcd_dvd_right q q')
    · intro p hp
      have hgpos : 0 < p.1 := Nat.pos_of_mem_divisors (Finset.mem_sigma.mp hp).1
      rw [hgcd_of p hp, Nat.mul_div_cancel_left _ hgpos]
  rw [hstep2]
  have hmain : ∀ g ∈ q.divisors, (g.totient : ℝ) * (K g / 3) ≤
      (g.totient : ℝ) * ∑ e ∈ (Icc 1 (Q / g)).filter (fun e => e.Coprime q),
        (GoldbachMajorArc.coefficient e n).re * K (g * e) := by
    intro g hg
    have hgpos : 0 < g := Nat.pos_of_mem_divisors hg
    have h := restricted_floor (Q / g) q n hn (fun e => K (g * e)) (fun k => hK0 _)
      (fun i j hij => hKanti (Nat.mul_le_mul_left g hij))
      (fun k hk => hKcut (g * k) (by rw [mul_comm]; exact (Nat.div_lt_iff_lt_mul hgpos).mp hk))
    have h' := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (g.totient))
    simpa only [mul_one] using h'
  have hsum : (∑ g ∈ q.divisors, (g.totient : ℝ) * K g / 3) ≤
      ∑ g ∈ q.divisors, (g.totient : ℝ) * ∑ e ∈ (Icc 1 (Q / g)).filter (fun e => e.Coprime q),
        (GoldbachMajorArc.coefficient e n).re * K (g * e) := by
    refine Finset.sum_le_sum fun g hg => ?_
    rw [mul_div_assoc]
    exact hmain g hg
  have h1 : (∑ g ∈ q.divisors, (g.totient : ℝ) * K g) / (3 * (q.totient : ℝ) ^ 2) =
      ((∑ g ∈ q.divisors, (g.totient : ℝ) * K g / 3)) / (q.totient : ℝ) ^ 2 := by
    have hdiv : (∑ g ∈ q.divisors, (g.totient : ℝ) * K g / 3) =
        (∑ g ∈ q.divisors, (g.totient : ℝ) * K g) / 3 := by rw [Finset.sum_div]
    rw [hdiv]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  have h2 : (∑ g ∈ q.divisors, ∑ e ∈ (Icc 1 (Q / g)).filter (fun e => e.Coprime q),
        ((g.totient : ℝ) * (GoldbachMajorArc.coefficient e n).re / (q.totient : ℝ) ^ 2) *
          K (g * e)) =
      ((∑ g ∈ q.divisors, (g.totient : ℝ) *
        ∑ e ∈ (Icc 1 (Q / g)).filter (fun e => e.Coprime q),
          (GoldbachMajorArc.coefficient e n).re * K (g * e))) / (q.totient : ℝ) ^ 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [div_eq_mul_inv]
    ring
  rw [h1, h2]
  exact div_le_div_of_nonneg_right hsum (sq_nonneg _)

end Conjectures.Cuts.Taskf2cfa0aabd59ed15a902a34e_aux

/-! ## Helpers -/

-- @helper Taskf2cfa0aabd59ed15a902a34e_majArcs_measurable
/-- The major arcs are a countable union of closed intervals, hence measurable. -/
theorem Taskf2cfa0aabd59ed15a902a34e_majArcs_measurable (A X : ℕ) :
    MeasurableSet (Taskf2cfa0aabd59ed15a902a34e_majArcs A X) := by
  classical
  have h : Taskf2cfa0aabd59ed15a902a34e_majArcs A X =
      ⋃ t : ℕ × ℕ × ℤ,
        if 1 ≤ t.2.1 ∧ t.2.1 ≤ Taskf2cfa0aabd59ed15a902a34e_arcLevel A X ∧
            t.1 < t.2.1 ∧ Nat.Coprime t.1 t.2.1 then
          Set.Icc ((t.1 : ℝ) / (t.2.1 : ℝ) + (t.2.2 : ℝ) -
              (Taskf2cfa0aabd59ed15a902a34e_arcWidth A X : ℝ) / ((t.2.1 : ℝ) * (X : ℝ)))
            ((t.1 : ℝ) / (t.2.1 : ℝ) + (t.2.2 : ℝ) +
              (Taskf2cfa0aabd59ed15a902a34e_arcWidth A X : ℝ) / ((t.2.1 : ℝ) * (X : ℝ)))
        else ∅ := by
    ext α
    simp only [Taskf2cfa0aabd59ed15a902a34e_majArcs, Set.mem_iUnion]
    constructor
    · rintro ⟨a, q, h1, h2, h3, h4, k, hk⟩
      refine ⟨(a, q, k), ?_⟩
      have hP : 1 ≤ q ∧ q ≤ Taskf2cfa0aabd59ed15a902a34e_arcLevel A X ∧ a < q ∧
          Nat.Coprime a q := ⟨h1, h2, h3, h4⟩
      split_ifs with hP'
      · rw [Set.mem_Icc]
        have hk' := abs_le.mp hk
        constructor <;> linarith
      · exact absurd hP hP'
    · rintro ⟨⟨a, q, k⟩, h⟩
      split_ifs at h with hP
      · obtain ⟨h1, h2, h3, h4⟩ := hP
        refine ⟨a, q, h1, h2, h3, h4, k, ?_⟩
        rw [Set.mem_Icc] at h
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      · exact absurd h (Set.notMem_empty α)
  rw [h]
  refine MeasurableSet.iUnion (fun t => ?_)
  split_ifs with hP
  · exact measurableSet_Icc
  · exact MeasurableSet.empty
-- @end Taskf2cfa0aabd59ed15a902a34e_majArcs_measurable


/-! ## Private helpers for the major-arc floor -/

section MajorFloorHelpers

open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open Conjectures.Cuts.Taskf2cfa0aabd59ed15a902a34e_aux
open Finset MeasureTheory
open scoped ComplexConjugate

private theorem mf_phase_add (x y : ℝ) :
    GoldbachMajorArc.phase (x + y) = GoldbachMajorArc.phase x * GoldbachMajorArc.phase y := by
  unfold GoldbachMajorArc.phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem mf_norm_phase (x : ℝ) : ‖GoldbachMajorArc.phase x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private theorem mf_task_phase (x : ℝ) :
    Taskf2cfa0aabd59ed15a902a34e_phase x = GoldbachMajorArc.phase x := rfl

private theorem mf_norm_phase_task (x : ℝ) : ‖Taskf2cfa0aabd59ed15a902a34e_phase x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private theorem mf_phase_int (j : ℤ) : GoldbachMajorArc.phase (j : ℝ) = 1 := by
  unfold GoldbachMajorArc.phase
  convert Complex.exp_int_mul_two_pi_mul_I j using 2
  push_cast
  ring

private theorem mf_phase_nat (k : ℕ) : GoldbachMajorArc.phase (k : ℝ) = 1 :=
  mf_phase_int (k : ℤ)

/-- `e(x)` is `1`-periodic. -/
private theorem mf_phase_add_int (x : ℝ) (j : ℤ) :
    GoldbachMajorArc.phase (x + (j : ℝ)) = GoldbachMajorArc.phase x := by
  rw [mf_phase_add, mf_phase_int, mul_one]

private theorem mf_phase_step (k : ℕ) (β : ℝ) :
    ‖GoldbachMajorArc.phase (((k + 1 : ℕ) : ℝ) * β) - GoldbachMajorArc.phase ((k : ℝ) * β)‖ ≤
      2 * Real.pi * |β| := by
  have shift : ((k + 1 : ℕ) : ℝ) * β = (k : ℝ) * β + β := by push_cast; ring
  rw [shift, mf_phase_add, ← mul_sub_one, norm_mul, mf_norm_phase, one_mul]
  unfold GoldbachMajorArc.phase
  rw [mul_comm _ Complex.I]
  calc
    _ ≤ ‖2 * Real.pi * β‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
    _ = _ := by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]

/-- Abel summation with an abstract initial-segment discrepancy bound. -/
private theorem mf_abel {g : ℕ → ℂ} {N : ℕ} {β E : ℝ} (hE : 0 ≤ E)
    (hg : ∀ m ≤ N + 1, ‖∑ k ∈ range m, g k‖ ≤ E) :
    ‖∑ k ∈ range (N + 1), GoldbachMajorArc.phase ((k : ℝ) * β) * g k‖ ≤
      E * (1 + 2 * Real.pi * (N : ℝ) * |β|) := by
  let v := fun k : ℕ => GoldbachMajorArc.phase ((k : ℝ) * β)
  have habel := Finset.sum_range_by_parts (M := ℂ) v g (N + 1)
  simp only [Nat.add_sub_cancel, smul_eq_mul] at habel
  have hfirst : ‖v N * ∑ k ∈ range (N + 1), g k‖ ≤ E := by
    rw [norm_mul, show ‖v N‖ = 1 from mf_norm_phase _, one_mul]
    exact hg (N + 1) le_rfl
  have htail : ‖∑ i ∈ range N, (v (i + 1) - v i) * ∑ k ∈ range (i + 1), g k‖ ≤
      (N : ℝ) * (2 * Real.pi * |β| * E) := by
    calc
      _ ≤ ∑ i ∈ range N, ‖(v (i + 1) - v i) * ∑ k ∈ range (i + 1), g k‖ := norm_sum_le _ _
      _ ≤ ∑ _i ∈ range N, 2 * Real.pi * |β| * E := by
        refine sum_le_sum fun i hi => ?_
        rw [norm_mul]
        exact mul_le_mul (mf_phase_step i β) (hg (i + 1) (by have := mem_range.mp hi; omega))
          (norm_nonneg _) (by positivity)
      _ = _ := by simp
  rw [habel]
  calc
    _ ≤ _ := norm_sub_le _ _
    _ ≤ E + (N : ℝ) * (2 * Real.pi * |β| * E) := add_le_add hfirst htail
    _ = _ := by ring

/-- The class-restricted logarithmic prime sum of the initial segment `k ≤ N`. -/
private noncomputable def mfCS (M c N : ℕ) (β : ℝ) : ℂ :=
  ∑ k ∈ range (N + 1),
    (if k % M = c then (GoldbachMajorArc.primeWeight k : ℂ) else 0) *
      GoldbachMajorArc.phase ((k : ℝ) * β)

/-- Siegel--Walfisz in one class, transported to a nearby frequency by Abel summation. -/
private theorem mf_class_approx {M c N : ℕ} {β E : ℝ} (hM : 0 < M) (hE : 0 ≤ E)
    (hg : ∀ m ≤ N + 1, |GoldbachMajorArc.classError m M c| ≤ E) :
    ‖mfCS M c N β -
      (if c.Coprime M then ((M.totient : ℂ))⁻¹ else 0) * GoldbachMajorArc.kernel N β‖ ≤
      E * (1 + 2 * Real.pi * (N : ℝ) * |β|) := by
  let A : ℂ := if c.Coprime M then ((M.totient : ℂ))⁻¹ else 0
  let g : ℕ → ℂ := fun k =>
    (if k % M = c then (GoldbachMajorArc.primeWeight k : ℂ) else 0) - A
  have hexpand : mfCS M c N β - A * GoldbachMajorArc.kernel N β =
      ∑ k ∈ range (N + 1), GoldbachMajorArc.phase ((k : ℝ) * β) * g k := by
    dsimp [mfCS, A, g]
    unfold GoldbachMajorArc.kernel
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    ring
  have hprefix : ∀ m ≤ N + 1, ‖∑ k ∈ range m, g k‖ ≤ E := by
    intro m hm
    have hval : (∑ k ∈ range m, g k) = ((GoldbachMajorArc.classError m M c : ℝ) : ℂ) := by
      dsimp [g, A]
      rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
      have hmass : (∑ k ∈ range m,
          (if k % M = c then (GoldbachMajorArc.primeWeight k : ℂ) else 0)) =
          ((GoldbachMajorArc.classMass m M c : ℝ) : ℂ) := by
        unfold GoldbachMajorArc.classMass
        rw [Complex.ofReal_sum, ← Finset.sum_filter]
      rw [hmass]
      unfold GoldbachMajorArc.classError
      by_cases h : c.Coprime M
      · have h1 : (if c.Coprime M then ((M.totient : ℂ))⁻¹ else 0) = ((M.totient : ℂ))⁻¹ :=
          ite_eq_left h
        have h2 : (if c.Coprime M then (m : ℝ) / (M.totient : ℝ) else 0) =
            (m : ℝ) / (M.totient : ℝ) := ite_eq_left h
        rw [h1, h2, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_natCast,
          Complex.ofReal_natCast, div_eq_mul_inv]
      · have h1 : (if c.Coprime M then ((M.totient : ℂ))⁻¹ else 0) = 0 := ite_eq_right h
        have h2 : (if c.Coprime M then (m : ℝ) / (M.totient : ℝ) else 0) = 0 := ite_eq_right h
        rw [h1, h2, Complex.ofReal_sub, Complex.ofReal_zero, sub_zero]
        ring
    rw [hval, Complex.norm_real, Real.norm_eq_abs]
    exact hg m hm
  rw [hexpand]
  exact mf_abel hE hprefix

/-- The mode integral on one period. -/
private theorem mf_fourier_mode (m : ℤ) :
    (∫ t in (0 : ℝ)..1, GoldbachMajorArc.phase ((m : ℝ) * t)) = if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst m
    simp [GoldbachMajorArc.phase]
  let c : ℂ := (m : ℂ) * (2 * Real.pi * Complex.I)
  have he (t : ℝ) : GoldbachMajorArc.phase ((m : ℝ) * t) = Complex.exp (c * (t : ℂ)) := by
    unfold GoldbachMajorArc.phase c
    congr 1
    push_cast
    ring
  have hc : c ≠ 0 := by
    dsimp [c]
    exact mul_ne_zero (by exact_mod_cast hm)
      (mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero)
  simp_rw [he]
  rw [integral_exp_mul_complex hc]
  simp [hm, c, Complex.exp_int_mul_two_pi_mul_I]

/-- The class sum over the central range as a sum over `range (H + 1)`. -/
private theorem mf_classSum_range (q c X y : ℕ) (t : ℝ) :
    Taskf2cfa0aabd59ed15a902a34e_classSum q c X y t =
      ∑ k ∈ range (Taskf2cfa0aabd59ed15a902a34e_centralHi X y + 1),
        ((if (Taskf2cfa0aabd59ed15a902a34e_centralLo X y < k ∧
              k ≤ Taskf2cfa0aabd59ed15a902a34e_centralHi X y) then
            (if Nat.Prime k ∧ k % q = c then Real.log (k : ℝ) else 0) else 0 : ℝ) : ℂ) *
          Taskf2cfa0aabd59ed15a902a34e_phase ((k : ℝ) * t) := by
  unfold Taskf2cfa0aabd59ed15a902a34e_classSum
  have hsum : (∑ k ∈ Ioc (Taskf2cfa0aabd59ed15a902a34e_centralLo X y)
        (Taskf2cfa0aabd59ed15a902a34e_centralHi X y),
      (if Nat.Prime k ∧ k % q = c then (Real.log (k : ℝ) : ℂ) else 0) *
        Taskf2cfa0aabd59ed15a902a34e_phase ((k : ℝ) * t)) =
      ∑ k ∈ range (Taskf2cfa0aabd59ed15a902a34e_centralHi X y + 1),
        if Taskf2cfa0aabd59ed15a902a34e_centralLo X y < k then
          (if Nat.Prime k ∧ k % q = c then (Real.log (k : ℝ) : ℂ) else 0) *
            Taskf2cfa0aabd59ed15a902a34e_phase ((k : ℝ) * t) else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext k
    simp only [mem_filter, mem_range, mem_Ioc]
    omega
  rw [hsum]
  refine sum_congr rfl fun k hk => ?_
  have hkH : k ≤ Taskf2cfa0aabd59ed15a902a34e_centralHi X y := by
    have := mem_range.mp hk; omega
  by_cases hk' : Taskf2cfa0aabd59ed15a902a34e_centralLo X y < k
  · have h3 : Taskf2cfa0aabd59ed15a902a34e_centralLo X y < k ∧
        k ≤ Taskf2cfa0aabd59ed15a902a34e_centralHi X y := ⟨hk', hkH⟩
    by_cases h2 : Nat.Prime k ∧ k % q = c
    · rw [ite_eq_left hk', ite_eq_left h3, ite_eq_left h2, ite_eq_left h2]
    · rw [ite_eq_left hk', ite_eq_left h3, ite_eq_right h2, ite_eq_right h2]; simp
  · rw [ite_eq_right hk', ite_eq_right (fun h3 => hk' h3.1)]; simp

/-- Two-weight version of `WindowBessel.ExceptionalCoefficients.zero_from_pairs`. -/
private theorem mf_zero_from_pairs (wa wb : ℕ → ℝ) (n Y1 Y2 : ℕ)
    (h : ∀ k j : ℕ, k + j = n → wa k * wb j = 0) :
    (∫ t in (0 : ℝ)..1,
      (∑ k ∈ range (Y1 + 1), (wa k : ℂ) * GoldbachMajorArc.phase ((k : ℝ) * t)) *
      (∑ j ∈ range (Y2 + 1), (wb j : ℂ) * GoldbachMajorArc.phase ((j : ℝ) * t)) *
      GoldbachMajorArc.phase (-(n : ℝ) * t)) = 0 := by
  let I := range (Y1 + 1)
  let J := range (Y2 + 1)
  let term := fun (k j : ℕ) (t : ℝ) =>
    ((wa k : ℂ) * (wb j : ℂ)) * GoldbachMajorArc.phase (((((k : ℤ) + (j : ℤ) - (n : ℤ)) : ℤ) : ℝ) * t)
  have hcont (k j : ℕ) : Continuous (term k j) := by
    dsimp [term, GoldbachMajorArc.phase]; fun_prop
  have hpoint (t : ℝ) :
      (∑ k ∈ I, (wa k : ℂ) * GoldbachMajorArc.phase ((k : ℝ) * t)) *
        (∑ j ∈ J, (wb j : ℂ) * GoldbachMajorArc.phase ((j : ℝ) * t)) *
        GoldbachMajorArc.phase (-(n : ℝ) * t) = ∑ k ∈ I, ∑ j ∈ J, term k j t := by
    have h1 : (∑ k ∈ I, (wa k : ℂ) * GoldbachMajorArc.phase ((k : ℝ) * t)) *
        (∑ j ∈ J, (wb j : ℂ) * GoldbachMajorArc.phase ((j : ℝ) * t)) =
        ∑ k ∈ I, ∑ j ∈ J, ((wa k : ℂ) * GoldbachMajorArc.phase ((k : ℝ) * t)) *
          ((wb j : ℂ) * GoldbachMajorArc.phase ((j : ℝ) * t)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
    rw [h1, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp [term]
    push_cast
    rw [show ((k : ℝ) + (j : ℝ) - (n : ℝ)) * t = ((k : ℝ) * t + (j : ℝ) * t) + -(n : ℝ) * t by ring,
      mf_phase_add, mf_phase_add]
    ring
  have hcongr : (∫ t in (0 : ℝ)..1,
      (∑ k ∈ range (Y1 + 1), (wa k : ℂ) * GoldbachMajorArc.phase ((k : ℝ) * t)) *
      (∑ j ∈ range (Y2 + 1), (wb j : ℂ) * GoldbachMajorArc.phase ((j : ℝ) * t)) *
      GoldbachMajorArc.phase (-(n : ℝ) * t)) =
      ∫ t in (0 : ℝ)..1, ∑ k ∈ I, ∑ j ∈ J, term k j t :=
    intervalIntegral.integral_congr fun t _ => hpoint t
  have hprod : ∀ t : ℝ, (∑ k ∈ I, ∑ j ∈ J, term k j t) = ∑ p ∈ I ×ˢ J, term p.1 p.2 t := by
    intro t
    rw [Finset.sum_product]
  have hcongr2 : (∫ t in (0 : ℝ)..1, ∑ k ∈ I, ∑ j ∈ J, term k j t) =
      ∫ t in (0 : ℝ)..1, ∑ p ∈ I ×ˢ J, term p.1 p.2 t :=
    intervalIntegral.integral_congr fun t _ => hprod t
  rw [hcongr, hcongr2]
  rw [intervalIntegral.integral_finsetSum
    (fun p _ => (hcont p.1 p.2).intervalIntegrable _ _)]
  apply Finset.sum_eq_zero
  intro p _
  dsimp only [term]
  rw [intervalIntegral.integral_const_mul, mf_fourier_mode]
  by_cases heq : (p.1 : ℤ) + (p.2 : ℤ) - (n : ℤ) = 0
  · have hz : wa p.1 * wb p.2 = 0 := h p.1 p.2 (by omega)
    rw [if_pos heq, mul_one]
    exact_mod_cast hz
  · rw [if_neg heq, mul_zero]

/-- An exceptional `n` has vanishing full-circle coefficient. -/
private theorem mf_full_integral_zero (q a b X y n : ℕ)
    (hn : n ∈ Taskf2cfa0aabd59ed15a902a34e_excSet
      (Finset.Icc y (y + Nat.sqrt X)) q a b) :
    (∫ t in (0 : ℝ)..1, Taskf2cfa0aabd59ed15a902a34e_classSum q a X y t *
      Taskf2cfa0aabd59ed15a902a34e_classSum q b X y t *
      Taskf2cfa0aabd59ed15a902a34e_phase (-(n : ℝ) * t)) = 0 := by
  let L0 := Taskf2cfa0aabd59ed15a902a34e_centralLo X y
  let H0 := Taskf2cfa0aabd59ed15a902a34e_centralHi X y
  let w : ℕ → ℕ → ℝ := fun c k =>
    if (L0 < k ∧ k ≤ H0) then (if Nat.Prime k ∧ k % q = c then Real.log (k : ℝ) else 0) else 0
  have hpairs : ∀ k j : ℕ, k + j = n → w a k * w b j = 0 := by
    intro k j hkj
    by_cases hk : (L0 < k ∧ k ≤ H0) ∧ (Nat.Prime k ∧ k % q = a)
    · by_cases hj : (L0 < j ∧ j ≤ H0) ∧ (Nat.Prime j ∧ j % q = b)
      · exfalso
        have hnk : n - k = j := by omega
        have hmem : k ∈ Taskf2cfa0aabd59ed15a902a34e_pairSet q a b n := by
          refine mem_filter.mpr ⟨mem_range.mpr (by omega), hk.2.1, ?_, hk.2.2, ?_⟩
          · rw [hnk]; exact hj.2.1
          · rw [hnk]; exact hj.2.2
        have hcard : 0 < (Taskf2cfa0aabd59ed15a902a34e_pairSet q a b n).card :=
          Finset.card_pos.mpr ⟨k, hmem⟩
        exact (Finset.mem_filter.mp hn).2.2.2 hcard
      · have hw : w b j = 0 := by
          dsimp [w]
          by_cases h1 : L0 < j ∧ j ≤ H0
          · rw [ite_eq_left h1, ite_eq_right (fun h2 => hj ⟨h1, h2⟩)]
          · rw [ite_eq_right h1]
        rw [hw, mul_zero]
    · have hw : w a k = 0 := by
        dsimp [w]
        by_cases h1 : L0 < k ∧ k ≤ H0
        · rw [ite_eq_left h1, ite_eq_right (fun h2 => hk ⟨h1, h2⟩)]
        · rw [ite_eq_right h1]
      rw [hw, zero_mul]
  have hzero := mf_zero_from_pairs (w a) (w b) n H0 H0 hpairs
  refine (intervalIntegral.integral_congr (fun t _ => ?_)).trans hzero
  rw [mf_classSum_range q a X y t, mf_classSum_range q b X y t]
  rfl

/-- Size of the class sum on the central range. -/
private theorem mf_classSum_norm (q a X y : ℕ) (t : ℝ)
    (hH : 1 ≤ Taskf2cfa0aabd59ed15a902a34e_centralHi X y) :
    ‖Taskf2cfa0aabd59ed15a902a34e_classSum q a X y t‖ ≤
      (Taskf2cfa0aabd59ed15a902a34e_centralHi X y : ℝ) *
        Real.log (Taskf2cfa0aabd59ed15a902a34e_centralHi X y : ℝ) := by
  unfold Taskf2cfa0aabd59ed15a902a34e_classSum
  have hlog : 0 ≤ Real.log (Taskf2cfa0aabd59ed15a902a34e_centralHi X y : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hH)
  calc
    _ ≤ ∑ k ∈ Ioc (Taskf2cfa0aabd59ed15a902a34e_centralLo X y)
          (Taskf2cfa0aabd59ed15a902a34e_centralHi X y),
        ‖(if Nat.Prime k ∧ k % q = a then (Real.log (k : ℝ) : ℂ) else 0) *
          Taskf2cfa0aabd59ed15a902a34e_phase ((k : ℝ) * t)‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ Ioc (Taskf2cfa0aabd59ed15a902a34e_centralLo X y)
          (Taskf2cfa0aabd59ed15a902a34e_centralHi X y),
        Real.log (Taskf2cfa0aabd59ed15a902a34e_centralHi X y : ℝ) := by
      refine sum_le_sum fun k hk => ?_
      have hkH : k ≤ Taskf2cfa0aabd59ed15a902a34e_centralHi X y := (mem_Ioc.mp hk).2
      rw [norm_mul, mf_norm_phase_task, mul_one]
      by_cases hp : Nat.Prime k ∧ k % q = a
      · rw [ite_eq_left hp, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hp.1.one_le))]
        exact Real.log_le_log (by exact_mod_cast hp.1.one_le) (by exact_mod_cast hkH)
      · rw [ite_eq_right hp, norm_zero]
        exact hlog
    _ = ((Taskf2cfa0aabd59ed15a902a34e_centralHi X y -
          Taskf2cfa0aabd59ed15a902a34e_centralLo X y : ℕ) : ℝ) *
        Real.log (Taskf2cfa0aabd59ed15a902a34e_centralHi X y : ℝ) := by
      rw [sum_const, Nat.card_Ioc, nsmul_eq_mul]
    _ ≤ _ := by
      have hle : (Taskf2cfa0aabd59ed15a902a34e_centralHi X y -
          Taskf2cfa0aabd59ed15a902a34e_centralLo X y : ℕ) ≤
          Taskf2cfa0aabd59ed15a902a34e_centralHi X y := Nat.sub_le _ _
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle) hlog

/-- The difference of two initial-segment class sums is the class sum over the central range. -/
private theorem mfCS_Ioc (M c L H : ℕ) (β : ℝ) (hLH : L ≤ H) :
    (∑ k ∈ (Ioc L H).filter (fun k => k % M = c),
        (GoldbachMajorArc.primeWeight k : ℂ) * GoldbachMajorArc.phase ((k : ℝ) * β)) =
      mfCS M c H β - mfCS M c L β := by
  have hbridge : ∀ N : ℕ, (∑ k ∈ range (N + 1),
      (if k % M = c then (GoldbachMajorArc.primeWeight k : ℂ) else 0) *
        GoldbachMajorArc.phase ((k : ℝ) * β)) =
      ∑ k ∈ (range (N + 1)).filter (fun k => k % M = c),
        (GoldbachMajorArc.primeWeight k : ℂ) * GoldbachMajorArc.phase ((k : ℝ) * β) := by
    intro N
    rw [Finset.sum_filter]
    refine sum_congr rfl fun k _ => ?_
    split_ifs <;> ring
  dsimp [mfCS]
  rw [hbridge H, hbridge L]
  have hsub : (range (L + 1)).filter (fun k => k % M = c) ⊆
      (range (H + 1)).filter (fun k => k % M = c) := by
    intro k hk
    exact mem_filter.mpr ⟨mem_range.mpr
      (by have := mem_range.mp (mem_filter.mp hk).1; omega), (mem_filter.mp hk).2⟩
  have hsdiff : (range (H + 1)).filter (fun k => k % M = c) \
      (range (L + 1)).filter (fun k => k % M = c) = (Ioc L H).filter (fun k => k % M = c) := by
    ext k
    simp only [mem_sdiff, mem_filter, mem_range, mem_Ioc]
    omega
  have hsum := Finset.sum_sdiff hsub
    (f := fun k => (GoldbachMajorArc.primeWeight k : ℂ) * GoldbachMajorArc.phase ((k : ℝ) * β))
  rw [hsdiff] at hsum
  exact eq_sub_of_add_eq hsum

/-- Residue-class decomposition of the class sum at a nearby rational frequency. -/
private theorem mf_classSum_eq (q a q' a' X y : ℕ) (β : ℝ) (hq : 0 < q) (hq' : 0 < q')
    (hLH : Taskf2cfa0aabd59ed15a902a34e_centralLo X y ≤
      Taskf2cfa0aabd59ed15a902a34e_centralHi X y) :
    Taskf2cfa0aabd59ed15a902a34e_classSum q a X y ((a' : ℝ) / (q' : ℝ) + β) =
      ∑ c ∈ (range (Nat.lcm q q')).filter (fun c => c % q = a),
        GoldbachMajorArc.phase ((c : ℝ) * ((a' : ℝ) / (q' : ℝ))) *
          (mfCS (Nat.lcm q q') c (Taskf2cfa0aabd59ed15a902a34e_centralHi X y) β -
            mfCS (Nat.lcm q q') c (Taskf2cfa0aabd59ed15a902a34e_centralLo X y) β) := by
  set M := Nat.lcm q q'
  set L0 := Taskf2cfa0aabd59ed15a902a34e_centralLo X y
  set H0 := Taskf2cfa0aabd59ed15a902a34e_centralHi X y
  have hqM : q ∣ M := Nat.dvd_lcm_left q q'
  have hq'M : q' ∣ M := Nat.dvd_lcm_right q q'
  have hMpos : 0 < M := Nat.pos_of_dvd_of_pos
    (Nat.lcm_dvd (m := q) (n := q') (k := q * q') (dvd_mul_right q q') (dvd_mul_left q' q))
    (mul_pos hq hq')
  have hpt : ∀ k : ℕ, (if Nat.Prime k ∧ k % q = a then (Real.log (k : ℝ) : ℂ) else 0) =
      (if k % q = a then (GoldbachMajorArc.primeWeight k : ℂ) else 0) := by
    intro k
    unfold GoldbachMajorArc.primeWeight
    by_cases h1 : Nat.Prime k <;> by_cases h2 : k % q = a <;> simp [h1, h2]
  have hph : ∀ k : ℕ, GoldbachMajorArc.phase ((k : ℝ) * ((a' : ℝ) / (q' : ℝ) + β)) =
      GoldbachMajorArc.phase ((k : ℝ) * ((a' : ℝ) / (q' : ℝ))) *
        GoldbachMajorArc.phase ((k : ℝ) * β) := by
    intro k
    rw [mul_add, mf_phase_add]
  have hmod : ∀ k : ℕ, GoldbachMajorArc.phase ((k : ℝ) * ((a' : ℝ) / (q' : ℝ))) =
      GoldbachMajorArc.phase (((k % M : ℕ) : ℝ) * ((a' : ℝ) / (q' : ℝ))) := by
    intro k
    have hk : (k : ℝ) = ((k % M : ℕ) : ℝ) + (M : ℝ) * ((k / M : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mod_add_div k M).symm
    have hM : (M : ℝ) = ((M / q' : ℕ) : ℝ) * (q' : ℝ) := by
      exact_mod_cast (Nat.div_mul_cancel hq'M).symm
    have hq'0 : (q' : ℝ) ≠ 0 := by exact_mod_cast hq'.ne'
    have harg : (k : ℝ) * ((a' : ℝ) / (q' : ℝ)) =
        ((k % M : ℕ) : ℝ) * ((a' : ℝ) / (q' : ℝ)) +
          ((k / M : ℕ) : ℝ) * ((M / q' : ℕ) : ℝ) * (a' : ℝ) := by
      rw [hk, hM]
      field_simp
    have harg2 : (k : ℝ) * ((a' : ℝ) / (q' : ℝ)) =
        ((k % M : ℕ) : ℝ) * ((a' : ℝ) / (q' : ℝ)) +
          (((k / M * (M / q') * a' : ℕ) : ℤ) : ℝ) := by
      rw [harg, Int.cast_natCast, Nat.cast_mul, Nat.cast_mul]
    rw [harg2, mf_phase_add_int]
  have hmodq : ∀ k : ℕ, k % q = (k % M) % q := by
    intro k
    have h1 : k ≡ k % M [MOD M] := (Nat.mod_modEq k M).symm
    exact h1.of_dvd hqM
  have hA : Taskf2cfa0aabd59ed15a902a34e_classSum q a X y ((a' : ℝ) / (q' : ℝ) + β) =
      ∑ k ∈ Ioc L0 H0, (if k % q = a then (GoldbachMajorArc.primeWeight k : ℂ) else 0) *
        GoldbachMajorArc.phase ((k : ℝ) * ((a' : ℝ) / (q' : ℝ) + β)) := by
    unfold Taskf2cfa0aabd59ed15a902a34e_classSum
    refine sum_congr rfl fun k _ => ?_
    rw [hpt k]
    rfl
  have hfib : (∑ k ∈ Ioc L0 H0,
      (if k % q = a then (GoldbachMajorArc.primeWeight k : ℂ) else 0) *
        GoldbachMajorArc.phase ((k : ℝ) * ((a' : ℝ) / (q' : ℝ) + β))) =
      ∑ c ∈ range M, ∑ k ∈ (Ioc L0 H0).filter (fun k => k % M = c),
        (if k % q = a then (GoldbachMajorArc.primeWeight k : ℂ) else 0) *
          GoldbachMajorArc.phase ((k : ℝ) * ((a' : ℝ) / (q' : ℝ) + β)) := by
    symm
    exact sum_fiberwise_of_maps_to (fun k _ => mem_range.mpr (Nat.mod_lt k hMpos)) _
  have hinner : ∀ c ∈ range M,
      (∑ k ∈ (Ioc L0 H0).filter (fun k => k % M = c),
        (if k % q = a then (GoldbachMajorArc.primeWeight k : ℂ) else 0) *
          GoldbachMajorArc.phase ((k : ℝ) * ((a' : ℝ) / (q' : ℝ) + β))) =
      if c % q = a then GoldbachMajorArc.phase ((c : ℝ) * ((a' : ℝ) / (q' : ℝ))) *
        (∑ k ∈ (Ioc L0 H0).filter (fun k => k % M = c),
          (GoldbachMajorArc.primeWeight k : ℂ) * GoldbachMajorArc.phase ((k : ℝ) * β)) else 0 := by
    intro c _
    by_cases hca : c % q = a
    · rw [ite_eq_left hca, mul_sum]
      refine sum_congr rfl fun k hk => ?_
      have hkc : k % M = c := (mem_filter.mp hk).2
      have hqeq : k % q = a := by rw [hmodq k, hkc]; exact hca
      rw [ite_eq_left hqeq, hph k, hmod k, hkc]
      ring
    · rw [ite_eq_right hca]
      refine sum_eq_zero fun k hk => ?_
      have hkc : k % M = c := (mem_filter.mp hk).2
      have hqne : k % q ≠ a := by rw [hmodq k, hkc]; exact hca
      rw [ite_eq_right hqne]
      ring
  rw [hA, hfib]
  rw [Finset.sum_filter]
  refine sum_congr rfl fun c hc => ?_
  rw [hinner c hc, mfCS_Ioc M c L0 H0 β hLH]

private theorem mf_conj_phase (x : ℝ) :
    conj (GoldbachMajorArc.phase x) = GoldbachMajorArc.phase (-x) := by
  unfold GoldbachMajorArc.phase
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  push_cast
  ring

private theorem mf_kernel_conj (D : ℕ) (β : ℝ) :
    GoldbachMajorArc.kernel D β * GoldbachMajorArc.phase (-(D : ℝ) * β) =
      conj (GoldbachMajorArc.kernel D β) := by
  unfold GoldbachMajorArc.kernel
  rw [sum_mul, map_sum]
  calc
    _ = ∑ k ∈ range (D + 1), conj (GoldbachMajorArc.phase (((D - k : ℕ) : ℝ) * β)) := by
      apply sum_congr rfl
      intro k hk
      rw [mf_conj_phase, ← mf_phase_add, Nat.cast_sub (Nat.lt_succ_iff.mp (mem_range.mp hk))]
      congr 1
      ring
    _ = _ := by
      simpa only [Nat.add_sub_cancel] using
        (Finset.sum_range_reflect (fun k => conj (GoldbachMajorArc.phase ((k : ℝ) * β))) (D + 1))

/-- The squared kernel at a shifted target is the squared norm times a phase. -/
private theorem mf_twisted_eq (D m : ℕ) (β : ℝ) :
    GoldbachEstermannKernel.twisted D m β =
      ((‖GoldbachMajorArc.kernel D β‖ ^ 2 : ℝ) : ℂ) *
        GoldbachMajorArc.phase ((((D : ℤ) - (m : ℤ) : ℤ) : ℝ) * β) := by
  have h1 : GoldbachEstermannKernel.twisted D m β =
      GoldbachMajorArc.kernel D β ^ 2 * GoldbachMajorArc.phase (-(m : ℝ) * β) := rfl
  have h2 : GoldbachMajorArc.phase (-(D : ℝ) * β) *
      GoldbachMajorArc.phase ((((D : ℤ) - (m : ℤ) : ℤ) : ℝ) * β) =
      GoldbachMajorArc.phase (-(m : ℝ) * β) := by
    rw [← mf_phase_add]
    congr 1
    push_cast
    ring
  have h3 : GoldbachMajorArc.kernel D β ^ 2 * GoldbachMajorArc.phase (-(m : ℝ) * β) =
      (GoldbachMajorArc.kernel D β * GoldbachMajorArc.phase (-(D : ℝ) * β)) *
        (GoldbachMajorArc.kernel D β *
          GoldbachMajorArc.phase ((((D : ℤ) - (m : ℤ) : ℤ) : ℝ) * β)) := by
    calc GoldbachMajorArc.kernel D β ^ 2 * GoldbachMajorArc.phase (-(m : ℝ) * β)
        = GoldbachMajorArc.kernel D β ^ 2 *
            (GoldbachMajorArc.phase (-(D : ℝ) * β) *
              GoldbachMajorArc.phase ((((D : ℤ) - (m : ℤ) : ℤ) : ℝ) * β)) := by
          rw [h2]
      _ = _ := by ring
  rw [h1, h3, mf_kernel_conj]
  have hk : conj (GoldbachMajorArc.kernel D β) * GoldbachMajorArc.kernel D β =
      ((‖GoldbachMajorArc.kernel D β‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [← mul_assoc, hk]

private theorem mf_cont_kernel (D : ℕ) : Continuous (GoldbachMajorArc.kernel D) := by
  unfold GoldbachMajorArc.kernel GoldbachMajorArc.phase
  fun_prop

private theorem mf_cont_twisted (D m : ℕ) : Continuous (GoldbachEstermannKernel.twisted D m) := by
  unfold GoldbachEstermannKernel.twisted GoldbachEstermannKernel.kernel GoldbachEstermannKernel.phase
  fun_prop

/-- The real part of the model integral is a cosine transform of the squared norm. -/
private theorem mf_twisted_re_integral (D m : ℕ) (w : ℝ) :
    (∫ β in -w..w, GoldbachEstermannKernel.twisted D m β).re =
      ∫ β in -w..w, ‖GoldbachMajorArc.kernel D β‖ ^ 2 *
        Real.cos (2 * Real.pi * (((D : ℤ) - (m : ℤ) : ℤ) : ℝ) * β) := by
  have hre' : (∫ β in -w..w, GoldbachEstermannKernel.twisted D m β).re =
      ∫ β in -w..w, (GoldbachEstermannKernel.twisted D m β).re :=
    (intervalIntegral.intervalIntegral_re (𝕜 := ℂ)
      ((mf_cont_twisted D m).intervalIntegrable _ _)).symm
  rw [hre']
  refine intervalIntegral.integral_congr fun β _ => ?_
  rw [mf_twisted_eq]
  have hre : (((‖GoldbachMajorArc.kernel D β‖ ^ 2 : ℝ) : ℂ) *
      GoldbachMajorArc.phase ((((D : ℤ) - (m : ℤ) : ℤ) : ℝ) * β)).re =
      ‖GoldbachMajorArc.kernel D β‖ ^ 2 *
        Real.cos (2 * Real.pi * (((D : ℤ) - (m : ℤ) : ℤ) : ℝ) * β) := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    unfold GoldbachMajorArc.phase
    rw [Complex.exp_ofReal_mul_I_re]
    ring_nf
  rw [hre]

/-- The model integral is within a small relative error of the kernel mass. -/
private theorem mf_twisted_re_bounds (D m : ℕ) {w : ℝ} (hw : 0 ≤ w) :
    (1 - 2 * Real.pi ^ 2 * (((D : ℤ) - (m : ℤ) : ℤ) : ℝ) ^ 2 * w ^ 2) *
        GoldbachMajorArc.kernelMass D w ≤
      (∫ β in -w..w, GoldbachEstermannKernel.twisted D m β).re ∧
    (∫ β in -w..w, GoldbachEstermannKernel.twisted D m β).re ≤
      (1 + 2 * Real.pi ^ 2 * (((D : ℤ) - (m : ℤ) : ℤ) : ℝ) ^ 2 * w ^ 2) *
        GoldbachMajorArc.kernelMass D w := by
  rw [mf_twisted_re_integral]
  have hcont : Continuous (fun β : ℝ => ‖GoldbachMajorArc.kernel D β‖ ^ 2) :=
    (continuous_norm.comp (mf_cont_kernel D)).pow 2
  have hmass : GoldbachMajorArc.kernelMass D w = ∫ β in -w..w, ‖GoldbachMajorArc.kernel D β‖ ^ 2 := rfl
  have hcoscont : Continuous (fun β : ℝ => ‖GoldbachMajorArc.kernel D β‖ ^ 2 *
      Real.cos (2 * Real.pi * (((D : ℤ) - (m : ℤ) : ℤ) : ℝ) * β)) :=
    hcont.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have hsq : ∀ β : ℝ, |β| ≤ w → β ^ 2 ≤ w ^ 2 := by
    intro β hβ
    nlinarith [abs_le.mp hβ, abs_nonneg β, abs_nonneg w]
  have hlo : ∀ β : ℝ, |β| ≤ w →
      (1 - 2 * Real.pi ^ 2 * (((D : ℤ) - (m : ℤ) : ℤ) : ℝ) ^ 2 * w ^ 2) *
          ‖GoldbachMajorArc.kernel D β‖ ^ 2 ≤
        ‖GoldbachMajorArc.kernel D β‖ ^ 2 *
          Real.cos (2 * Real.pi * (((D : ℤ) - (m : ℤ) : ℤ) : ℝ) * β) := by
    intro β hβ
    have hsqβ := hsq β hβ
    have harg : (2 * Real.pi * (((D : ℤ) - (m : ℤ) : ℤ) : ℝ) * β) ^ 2 / 2 ≤
        2 * Real.pi ^ 2 * (((D : ℤ) - (m : ℤ) : ℤ) : ℝ) ^ 2 * w ^ 2 := by
      have h1 : (2 * Real.pi * (((D : ℤ) - (m : ℤ) : ℤ) : ℝ) * β) ^ 2 / 2 =
          2 * Real.pi ^ 2 * (((D : ℤ) - (m : ℤ) : ℤ) : ℝ) ^ 2 * β ^ 2 := by ring
      rw [h1]
      exact mul_le_mul_of_nonneg_left hsqβ (by positivity)
    have hcosine : 1 - (2 * Real.pi * (((D : ℤ) - (m : ℤ) : ℤ) : ℝ) * β) ^ 2 / 2 ≤
        Real.cos (2 * Real.pi * (((D : ℤ) - (m : ℤ) : ℤ) : ℝ) * β) := by
      have := Real.one_sub_sq_div_two_le_cos
        (x := 2 * Real.pi * (((D : ℤ) - (m : ℤ) : ℤ) : ℝ) * β)
      linarith
    have hnn : 0 ≤ ‖GoldbachMajorArc.kernel D β‖ ^ 2 := sq_nonneg _
    nlinarith
  have hhi : ∀ β : ℝ, |β| ≤ w →
      ‖GoldbachMajorArc.kernel D β‖ ^ 2 *
          Real.cos (2 * Real.pi * (((D : ℤ) - (m : ℤ) : ℤ) : ℝ) * β) ≤
        (1 + 2 * Real.pi ^ 2 * (((D : ℤ) - (m : ℤ) : ℤ) : ℝ) ^ 2 * w ^ 2) *
          ‖GoldbachMajorArc.kernel D β‖ ^ 2 := by
    intro β _
    have hnn : 0 ≤ ‖GoldbachMajorArc.kernel D β‖ ^ 2 := sq_nonneg _
    have hcos : Real.cos (2 * Real.pi * (((D : ℤ) - (m : ℤ) : ℤ) : ℝ) * β) ≤ 1 :=
      Real.cos_le_one _
    have hε : 0 ≤ 2 * Real.pi ^ 2 * (((D : ℤ) - (m : ℤ) : ℤ) : ℝ) ^ 2 * w ^ 2 := by positivity
    nlinarith
  constructor
  · have hmono : (∫ β in -w..w,
        (1 - 2 * Real.pi ^ 2 * (((D : ℤ) - (m : ℤ) : ℤ) : ℝ) ^ 2 * w ^ 2) *
          ‖GoldbachMajorArc.kernel D β‖ ^ 2) ≤
        ∫ β in -w..w, ‖GoldbachMajorArc.kernel D β‖ ^ 2 *
          Real.cos (2 * Real.pi * (((D : ℤ) - (m : ℤ) : ℤ) : ℝ) * β) :=
      intervalIntegral.integral_mono_on (by linarith : -w ≤ w)
        ((hcont.const_mul _).intervalIntegrable _ _) (hcoscont.intervalIntegrable _ _)
        (fun β hβ => hlo β (abs_le.mpr ⟨hβ.1, hβ.2⟩))
    rw [intervalIntegral.integral_const_mul] at hmono
    rwa [hmass]
  · have hmono : (∫ β in -w..w, ‖GoldbachMajorArc.kernel D β‖ ^ 2 *
          Real.cos (2 * Real.pi * (((D : ℤ) - (m : ℤ) : ℤ) : ℝ) * β)) ≤
        ∫ β in -w..w,
          (1 + 2 * Real.pi ^ 2 * (((D : ℤ) - (m : ℤ) : ℤ) : ℝ) ^ 2 * w ^ 2) *
            ‖GoldbachMajorArc.kernel D β‖ ^ 2 :=
      intervalIntegral.integral_mono_on (by linarith : -w ≤ w)
        (hcoscont.intervalIntegrable _ _) ((hcont.const_mul _).intervalIntegrable _ _)
        (fun β hβ => hhi β (abs_le.mpr ⟨hβ.1, hβ.2⟩))
    rw [intervalIntegral.integral_const_mul] at hmono
    rwa [hmass]

/-- The kernel mass on a short arc is at most the arc length times the trivial bound. -/
private theorem mf_kernelMass_le (D : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    GoldbachMajorArc.kernelMass D b ≤ 2 * b * ((D : ℝ) + 1) ^ 2 := by
  have hcont : Continuous (fun β : ℝ => ‖GoldbachMajorArc.kernel D β‖ ^ 2) :=
    (continuous_norm.comp (mf_cont_kernel D)).pow 2
  unfold GoldbachMajorArc.kernelMass
  have hmono : (∫ β in -b..b, ‖GoldbachMajorArc.kernel D β‖ ^ 2) ≤
      ∫ β in -b..b, ((D : ℝ) + 1) ^ 2 := by
    refine intervalIntegral.integral_mono_on (by linarith) (hcont.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _) (fun β _ => ?_)
    have := BulkCircle.norm_kernel_le D β
    nlinarith [norm_nonneg (GoldbachMajorArc.kernel D β)]
  refine hmono.trans ?_
  rw [intervalIntegral.integral_const]
  simp only [sub_neg_eq_add, smul_eq_mul]
  linarith

/-- Crude size of the class mean. -/
private theorem mf_classMean_norm (q a q' a' : ℕ) (hq : 0 < q) (hq' : 0 < q') :
    ‖classMean q a q' a'‖ ≤ (Nat.lcm q q' : ℝ) := by
  unfold classMean
  have hMpos : 0 < Nat.lcm q q' := Nat.pos_of_dvd_of_pos
    (Nat.lcm_dvd (m := q) (n := q') (k := q * q') (dvd_mul_right q q') (dvd_mul_left q' q))
    (mul_pos hq hq')
  have h1 : ‖∑ r ∈ (range (Nat.lcm q q')).filter (fun r => r % q = a ∧ r.Coprime q'),
      GoldbachMajorArc.phase ((r : ℝ) * ((a' : ℝ) / (q' : ℝ)))‖ ≤ (Nat.lcm q q' : ℝ) := by
    calc
      _ ≤ ∑ r ∈ (range (Nat.lcm q q')).filter (fun r => r % q = a ∧ r.Coprime q'),
          ‖GoldbachMajorArc.phase ((r : ℝ) * ((a' : ℝ) / (q' : ℝ)))‖ := norm_sum_le _ _
      _ = (((range (Nat.lcm q q')).filter (fun r => r % q = a ∧ r.Coprime q')).card : ℝ) := by
        simp only [mf_norm_phase]
        simp
      _ ≤ ((range (Nat.lcm q q')).card : ℝ) := by
        exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
      _ = (Nat.lcm q q' : ℝ) := by simp
  have hφ : (1 : ℝ) ≤ (Nat.lcm q q').totient := by
    exact_mod_cast Nat.totient_pos.mpr hMpos
  rw [norm_div, Complex.norm_natCast]
  calc
    _ ≤ (Nat.lcm q q' : ℝ) / ((Nat.lcm q q').totient : ℝ) :=
      div_le_div_of_nonneg_right h1 (by positivity)
    _ ≤ (Nat.lcm q q' : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith

/-- The class sum at a nearby rational frequency is the class mean times the model kernel. -/
private theorem mf_arc_approx (q a q' a' X y : ℕ) (β E : ℝ)
    (hq : 0 < q) (hq' : 0 < q') (hca : a.Coprime q)
    (hLH : Taskf2cfa0aabd59ed15a902a34e_centralLo X y <
      Taskf2cfa0aabd59ed15a902a34e_centralHi X y)
    (hE : 0 ≤ E)
    (hSW : ∀ c ∈ range (Nat.lcm q q'), ∀ m ≤
        Taskf2cfa0aabd59ed15a902a34e_centralHi X y + 1,
      |GoldbachMajorArc.classError m (Nat.lcm q q') c| ≤ E) :
    ‖Taskf2cfa0aabd59ed15a902a34e_classSum q a X y ((a' : ℝ) / (q' : ℝ) + β) -
      classMean q a q' a' * BulkCircle.U (Taskf2cfa0aabd59ed15a902a34e_centralLo X y)
        (Taskf2cfa0aabd59ed15a902a34e_centralHi X y -
          Taskf2cfa0aabd59ed15a902a34e_centralLo X y - 1) β‖ ≤
      2 * (Nat.lcm q q' : ℝ) * E *
        (1 + 2 * Real.pi * (Taskf2cfa0aabd59ed15a902a34e_centralHi X y : ℝ) * |β|) := by
  set M := Nat.lcm q q'
  set L0 := Taskf2cfa0aabd59ed15a902a34e_centralLo X y
  set H0 := Taskf2cfa0aabd59ed15a902a34e_centralHi X y
  set D := H0 - L0 - 1
  have hD : D = H0 - L0 - 1 := rfl
  have hqM : q ∣ M := Nat.dvd_lcm_left q q'
  have hq'M : q' ∣ M := Nat.dvd_lcm_right q q'
  have hMpos : 0 < M := Nat.pos_of_dvd_of_pos
    (Nat.lcm_dvd (m := q) (n := q') (k := q * q') (dvd_mul_right q q') (dvd_mul_left q' q))
    (mul_pos hq hq')
  have hDU : BulkCircle.U L0 D β =
      GoldbachMajorArc.kernel H0 β - GoldbachMajorArc.kernel L0 β := by
    unfold BulkCircle.U
    have hL : L0 + D + 1 = H0 := by rw [hD]; omega
    rw [hL]
  have hA : ∀ c ∈ range M, c % q = a → (c.Coprime M ↔ c.Coprime q') := by
    intro c _ hceq
    have hcq : c.Coprime q := by
      have h1 : Nat.gcd q c = 1 := by
        rw [Nat.gcd_rec, hceq]
        exact hca
      exact (Nat.coprime_iff_gcd_eq_one.mpr h1).symm
    constructor
    · intro h
      exact Nat.Coprime.of_dvd_right hq'M h
    · intro h
      exact Nat.Coprime.of_dvd_right
        (Nat.lcm_dvd (m := q) (n := q') (k := q * q') (dvd_mul_right q q') (dvd_mul_left q' q))
        (Nat.Coprime.mul_right hcq h)
  have hpt : ∀ c ∈ range M, c % q = a →
      ‖mfCS M c H0 β - mfCS M c L0 β -
        (if c.Coprime M then ((M.totient : ℂ))⁻¹ else 0) *
          (GoldbachMajorArc.kernel H0 β - GoldbachMajorArc.kernel L0 β)‖ ≤
        2 * E * (1 + 2 * Real.pi * (H0 : ℝ) * |β|) := by
    intro c hc hceq
    set Ac : ℂ := if c.Coprime M then ((M.totient : ℂ))⁻¹ else 0
    have h1 := mf_class_approx (M := M) (c := c) (N := H0) (β := β) (E := E) hMpos hE
      (fun m hm => hSW c hc m hm)
    have h2 := mf_class_approx (M := M) (c := c) (N := L0) (β := β) (E := E) hMpos hE
      (fun m hm => hSW c hc m (by omega))
    have hrw : (if c.Coprime M then ((M.totient : ℂ))⁻¹ else 0) = Ac := rfl
    rw [hrw] at h1 h2
    have hL0 : (L0 : ℝ) ≤ (H0 : ℝ) := by exact_mod_cast hLH.le
    have hnn : 0 ≤ 2 * Real.pi * (L0 : ℝ) * |β| := by positivity
    have hpi : 0 ≤ 2 * Real.pi * (H0 : ℝ) * |β| := by positivity
    calc
      ‖mfCS M c H0 β - mfCS M c L0 β -
          Ac * (GoldbachMajorArc.kernel H0 β - GoldbachMajorArc.kernel L0 β)‖
        = ‖(mfCS M c H0 β - Ac * GoldbachMajorArc.kernel H0 β) -
            (mfCS M c L0 β - Ac * GoldbachMajorArc.kernel L0 β)‖ := by ring_nf
      _ ≤ ‖mfCS M c H0 β - Ac * GoldbachMajorArc.kernel H0 β‖ +
            ‖mfCS M c L0 β - Ac * GoldbachMajorArc.kernel L0 β‖ := norm_sub_le _ _
      _ ≤ E * (1 + 2 * Real.pi * (H0 : ℝ) * |β|) +
            E * (1 + 2 * Real.pi * (L0 : ℝ) * |β|) := add_le_add h1 h2
      _ ≤ E * (1 + 2 * Real.pi * (H0 : ℝ) * |β|) +
            E * (1 + 2 * Real.pi * (H0 : ℝ) * |β|) := by
        refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hE)
        have hstep : 2 * Real.pi * (L0 : ℝ) * |β| ≤ 2 * Real.pi * (H0 : ℝ) * |β| :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hL0 (by positivity : (0 : ℝ) ≤ 2 * Real.pi)) (abs_nonneg β)
        linarith
      _ = 2 * E * (1 + 2 * Real.pi * (H0 : ℝ) * |β|) := by ring
  have hsum : (∑ c ∈ (range M).filter (fun c => c % q = a),
      GoldbachMajorArc.phase ((c : ℝ) * ((a' : ℝ) / (q' : ℝ))) *
        (if c.Coprime M then ((M.totient : ℂ))⁻¹ else 0)) = classMean q a q' a' := by
    have hcm : classMean q a q' a' =
        (∑ r ∈ (range M).filter (fun r => r % q = a ∧ r.Coprime q'),
          GoldbachMajorArc.phase ((r : ℝ) * ((a' : ℝ) / (q' : ℝ)))) * ((M.totient : ℂ))⁻¹ := by
      unfold classMean
      rw [div_eq_mul_inv]
    have hsub : ∀ c ∈ (range M).filter (fun c => c % q = a),
        GoldbachMajorArc.phase ((c : ℝ) * ((a' : ℝ) / (q' : ℝ))) *
          (if c.Coprime M then ((M.totient : ℂ))⁻¹ else 0) =
        if c.Coprime q' then
          GoldbachMajorArc.phase ((c : ℝ) * ((a' : ℝ) / (q' : ℝ))) * ((M.totient : ℂ))⁻¹ else 0 := by
      intro c hc
      have hceq : c % q = a := (mem_filter.mp hc).2
      have hcr : c ∈ range M := (mem_filter.mp hc).1
      by_cases h2 : c.Coprime M
      · have h2' : c.Coprime q' := (hA c hcr hceq).mp h2
        rw [if_pos h2, if_pos h2']
      · have h2' : ¬ c.Coprime q' := fun h => h2 ((hA c hcr hceq).mpr h)
        rw [if_neg h2, if_neg h2']
        ring
    rw [hcm, Finset.sum_mul, Finset.sum_congr rfl hsub]
    rw [Finset.sum_filter, Finset.sum_filter]
    refine sum_congr rfl fun c _ => ?_
    by_cases h1 : c % q = a <;> by_cases h2 : c.Coprime q' <;> simp [h1, h2]
  rw [mf_classSum_eq q a q' a' X y β hq hq' hLH.le]
  have hmain : classMean q a q' a' * BulkCircle.U L0 D β =
      ∑ c ∈ (range M).filter (fun c => c % q = a),
        GoldbachMajorArc.phase ((c : ℝ) * ((a' : ℝ) / (q' : ℝ))) *
          ((if c.Coprime M then ((M.totient : ℂ))⁻¹ else 0) *
            (GoldbachMajorArc.kernel H0 β - GoldbachMajorArc.kernel L0 β)) := by
    rw [hDU, ← hsum, Finset.sum_mul]
    refine sum_congr rfl fun c _ => by ring
  rw [hmain, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ c ∈ (range M).filter (fun c => c % q = a),
      ‖GoldbachMajorArc.phase ((c : ℝ) * ((a' : ℝ) / (q' : ℝ))) *
          (mfCS M c H0 β - mfCS M c L0 β) -
        GoldbachMajorArc.phase ((c : ℝ) * ((a' : ℝ) / (q' : ℝ))) *
          ((if c.Coprime M then ((M.totient : ℂ))⁻¹ else 0) *
            (GoldbachMajorArc.kernel H0 β - GoldbachMajorArc.kernel L0 β))‖ ≤
        2 * E * (1 + 2 * Real.pi * (H0 : ℝ) * |β|) := by
    intro c hc
    have hceq : c % q = a := (mem_filter.mp hc).2
    have hcr : c ∈ range M := (mem_filter.mp hc).1
    have hrew : GoldbachMajorArc.phase ((c : ℝ) * ((a' : ℝ) / (q' : ℝ))) *
          (mfCS M c H0 β - mfCS M c L0 β) -
        GoldbachMajorArc.phase ((c : ℝ) * ((a' : ℝ) / (q' : ℝ))) *
          ((if c.Coprime M then ((M.totient : ℂ))⁻¹ else 0) *
            (GoldbachMajorArc.kernel H0 β - GoldbachMajorArc.kernel L0 β)) =
        GoldbachMajorArc.phase ((c : ℝ) * ((a' : ℝ) / (q' : ℝ))) *
          (mfCS M c H0 β - mfCS M c L0 β -
            (if c.Coprime M then ((M.totient : ℂ))⁻¹ else 0) *
              (GoldbachMajorArc.kernel H0 β - GoldbachMajorArc.kernel L0 β)) := by ring
    rw [hrew, norm_mul, mf_norm_phase, one_mul]
    exact hpt c hcr hceq
  calc
    _ ≤ ∑ c ∈ (range M).filter (fun c => c % q = a),
        2 * E * (1 + 2 * Real.pi * (H0 : ℝ) * |β|) := sum_le_sum hterm
    _ = (((range M).filter (fun c => c % q = a)).card : ℝ) *
        (2 * E * (1 + 2 * Real.pi * (H0 : ℝ) * |β|)) := by
      rw [sum_const, nsmul_eq_mul]
    _ ≤ (M : ℝ) * (2 * E * (1 + 2 * Real.pi * (H0 : ℝ) * |β|)) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      calc
        _ ≤ ((range M).card : ℝ) := by
          exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
        _ = (M : ℝ) := by simp
    _ = 2 * (M : ℝ) * E * (1 + 2 * Real.pi * (H0 : ℝ) * |β|) := by ring

/-- The integral of the indicator of an interval over `[0, 1]`. -/
private theorem mf_int_ind_Icc (u v : ℝ) (huv : u ≤ v) :
    ∫ t in (0 : ℝ)..1, (Set.Icc u v).indicator (fun _ : ℝ => (1 : ℝ)) t ≤ v - u := by
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
    integral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
    Set.Icc_inter_Icc, integral_const, smul_eq_mul, mul_one]
  rw [Measure.real, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc]
  rcases le_or_gt (max u 0) (min v 1) with h | h
  · have hnn : 0 ≤ min v 1 - max u 0 := by linarith
    rw [ENNReal.toReal_ofReal hnn]
    have h1 : min v 1 ≤ v := min_le_left v 1
    have h2 : u ≤ max u 0 := le_max_left u 0
    linarith
  · have hz : ENNReal.ofReal (min v 1 - max u 0) = 0 :=
      ENNReal.ofReal_eq_zero.mpr (by linarith)
    rw [hz, ENNReal.toReal_zero]
    linarith

private theorem mf_ii_Icc (u v : ℝ) :
    IntervalIntegrable ((Set.Icc u v).indicator (fun _ : ℝ => (1 : ℝ))) volume 0 1 :=
  ⟨(intervalIntegrable_const (μ := volume) (a := (0 : ℝ)) (b := 1)).1.indicator measurableSet_Icc,
    (intervalIntegrable_const (μ := volume) (a := (0 : ℝ)) (b := 1)).2.indicator measurableSet_Icc⟩

/-- On `[0, 1]` a major arc is an arc of a reduced fraction of denominator at most the level. -/
private theorem mf_majArcs_mem (A X : ℕ) (t : ℝ)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hm : t ∈ Taskf2cfa0aabd59ed15a902a34e_majArcs A X)
    (hWdX : (Taskf2cfa0aabd59ed15a902a34e_arcWidth A X : ℝ) < (X : ℝ)) :
    ∃ q ∈ Finset.Icc 1 (Taskf2cfa0aabd59ed15a902a34e_arcLevel A X),
      ∃ a ∈ GoldbachBlockGeometry.numerators q,
        |t - (a : ℝ) / (q : ℝ)| ≤
          (Taskf2cfa0aabd59ed15a902a34e_arcWidth A X : ℝ) / ((q : ℝ) * (X : ℝ)) := by
  set Q1 := Taskf2cfa0aabd59ed15a902a34e_arcLevel A X
  set Wd := Taskf2cfa0aabd59ed15a902a34e_arcWidth A X
  obtain ⟨a, q, hq1, hqQ, haq, hcop, k, hk⟩ := hm
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hq1r : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hX0 : (0 : ℝ) < X := by
    by_contra hle
    have : (Wd : ℝ) < 0 := lt_of_lt_of_le hWdX (by linarith)
    have : (0 : ℝ) ≤ (Wd : ℝ) := Nat.cast_nonneg _
    linarith
  have hw : (Wd : ℝ) / ((q : ℝ) * (X : ℝ)) < 1 / (q : ℝ) := by
    rw [div_lt_div_iff₀ (by positivity) hq0]
    nlinarith
  have hw1 : (Wd : ℝ) / ((q : ℝ) * (X : ℝ)) < 1 := by
    have : (1 : ℝ) / (q : ℝ) ≤ 1 := (div_le_one hq0).mpr hq1r
    linarith
  have hkey : k = 0 ∨ (k = 1 ∧ a = 0 ∧ q = 1) := by
    by_cases hk0 : k = 0
    · exact Or.inl hk0
    · right
      have hsplit : (1 ≤ k ∧ k ≠ 1) ∨ k = 1 ∨ k ≤ -1 := by omega
      rcases hsplit with ⟨hk1, hkne⟩ | rfl | hkm
      · exfalso
        have hupper : t - (a : ℝ) / (q : ℝ) - (k : ℝ) ≤ 0 := by
          have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : (2 : ℤ) ≤ k)
          have : (0 : ℝ) ≤ (a : ℝ) / (q : ℝ) := by positivity
          linarith [ht.2]
        have habs' : |t - (a : ℝ) / (q : ℝ) - (k : ℝ)| = (a : ℝ) / (q : ℝ) + (k : ℝ) - t := by
          rw [abs_of_nonpos hupper]; ring
        have hlow : (1 : ℝ) ≤ (a : ℝ) / (q : ℝ) + (k : ℝ) - t := by
          have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : (2 : ℤ) ≤ k)
          have : (0 : ℝ) ≤ (a : ℝ) / (q : ℝ) := by positivity
          linarith [ht.2]
        linarith
      · have ha0 : a = 0 := by
          by_contra hne
          have ha1 : 1 ≤ a := by omega
          have hupper : t - (a : ℝ) / (q : ℝ) - (1 : ℝ) ≤ 0 := by
            have : (0 : ℝ) ≤ (a : ℝ) / (q : ℝ) := by positivity
            linarith [ht.2]
          have habs' : |t - (a : ℝ) / (q : ℝ) - (1 : ℝ)| = (a : ℝ) / (q : ℝ) + 1 - t := by
            rw [abs_of_nonpos hupper]; ring
          have hlow : 1 / (q : ℝ) ≤ (a : ℝ) / (q : ℝ) + 1 - t := by
            have hdiv : 1 / (q : ℝ) ≤ (a : ℝ) / (q : ℝ) :=
              div_le_div_of_nonneg_right (by exact_mod_cast ha1) hq0.le
            linarith [ht.2]
          linarith
        refine ⟨rfl, ha0, ?_⟩
        have h1 : Nat.gcd a q = 1 := Nat.coprime_iff_gcd_eq_one.mp hcop
        rw [ha0, Nat.gcd_zero_left] at h1
        exact h1
      · exfalso
        have hlow : 1 / (q : ℝ) ≤ t - (a : ℝ) / (q : ℝ) - (k : ℝ) := by
          have : (a : ℝ) / (q : ℝ) ≤ 1 - 1 / (q : ℝ) := by
            have hq1' : (a : ℝ) ≤ (q : ℝ) - 1 := by exact_mod_cast (by omega : a ≤ q - 1)
            have : (a : ℝ) / (q : ℝ) ≤ ((q : ℝ) - 1) / (q : ℝ) :=
              div_le_div_of_nonneg_right hq1' hq0.le
            have hsplit : ((q : ℝ) - 1) / (q : ℝ) = 1 - 1 / (q : ℝ) := by
              field_simp
            linarith
          have : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ (-1 : ℤ) by omega)
          linarith [ht.1]
        have habs' : |t - (a : ℝ) / (q : ℝ) - (k : ℝ)| = t - (a : ℝ) / (q : ℝ) - (k : ℝ) := by
          rw [abs_of_nonneg (by linarith [div_pos one_pos hq0])]
        linarith
  rcases hkey with rfl | ⟨rfl, rfl, rfl⟩
  · refine ⟨q, Finset.mem_Icc.mpr ⟨hq1, hqQ⟩, a, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hcop⟩
    · simpa using hk
  · refine ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, 1, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by decide⟩
    · have hk' : |t - ((0 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) - ((1 : ℤ) : ℝ)| ≤
          (Wd : ℝ) / (((1 : ℕ) : ℝ) * (X : ℝ)) := hk
      have hrew : |t - ((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)| =
          |t - ((0 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) - ((1 : ℤ) : ℝ)| := by
        congr 1
        push_cast
        ring
      rw [hrew]
      exact hk'

/-- The narrow block arcs of the same level are contained in the major arcs. -/
private theorem mf_arcs_mem (A X N : ℕ) (t : ℝ)
    (ha : t ∈ GoldbachBlockGeometry.arcs
      (Taskf2cfa0aabd59ed15a902a34e_arcLevel A X) N)
    (hwidth : ∀ q : ℕ, 1 ≤ q →
      (Taskf2cfa0aabd59ed15a902a34e_arcLevel A X : ℝ) / ((q : ℝ) * (N : ℝ)) ≤
        (Taskf2cfa0aabd59ed15a902a34e_arcWidth A X : ℝ) / ((q : ℝ) * (X : ℝ))) :
    t ∈ Taskf2cfa0aabd59ed15a902a34e_majArcs A X := by
  obtain ⟨q, a, hq1, hqQ, haq, hcop, habs⟩ := ha
  have hw := hwidth q hq1
  have habs' : |t - (a : ℝ) / (q : ℝ)| ≤
      (Taskf2cfa0aabd59ed15a902a34e_arcLevel A X : ℝ) / ((q : ℝ) * (N : ℝ)) := habs
  by_cases heq : a = q
  · have hq_eq : q = 1 := by
      have h1 : Nat.gcd a q = 1 := Nat.coprime_iff_gcd_eq_one.mp hcop
      rw [heq] at h1
      have h2 : Nat.gcd q q = q := Nat.gcd_self q
      omega
    subst hq_eq
    have ha1 : a = 1 := heq
    subst ha1
    refine ⟨0, 1, le_rfl, by simpa using hqQ, by omega, by decide, 1, ?_⟩
    have hrew : |t - ((0 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) - ((1 : ℤ) : ℝ)| =
        |t - ((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)| := by
      congr 1
      push_cast
      ring
    rw [hrew]
    exact habs'.trans hw
  · refine ⟨a, q, hq1, hqQ, by omega, hcop, 0, ?_⟩
    simpa using habs'.trans hw

/-- The gap between the major arcs and the narrower block arcs is small. -/
private theorem mf_correction (A N X : ℕ) (F : ℝ → ℂ) (M : ℝ)
    (hX : 1 ≤ X)
    (hQ1 : 1 ≤ Taskf2cfa0aabd59ed15a902a34e_arcLevel A X)
    (hWd : 1 ≤ Taskf2cfa0aabd59ed15a902a34e_arcWidth A X)
    (hWdX : (Taskf2cfa0aabd59ed15a902a34e_arcWidth A X : ℝ) ≤ (X : ℝ))
    (hN1 : (Taskf2cfa0aabd59ed15a902a34e_arcLevel A X : ℝ) * (X : ℝ) /
        (Taskf2cfa0aabd59ed15a902a34e_arcWidth A X : ℝ) ≤ (N : ℝ))
    (hN2 : (N : ℝ) ≤ (Taskf2cfa0aabd59ed15a902a34e_arcLevel A X : ℝ) * (X : ℝ) /
        (Taskf2cfa0aabd59ed15a902a34e_arcWidth A X : ℝ) + 1)
    (hM0 : 0 ≤ M) (hF : ∀ t : ℝ, ‖F t‖ ≤ M) (hFcont : Continuous F)
    (harc : ∀ t ∈ Set.Icc (0 : ℝ) 1, t ∈ GoldbachBlockGeometry.arcs
      (Taskf2cfa0aabd59ed15a902a34e_arcLevel A X) N →
      t ∈ Taskf2cfa0aabd59ed15a902a34e_majArcs A X)
    (hmaj : ∀ t ∈ Set.Icc (0 : ℝ) 1, t ∈ Taskf2cfa0aabd59ed15a902a34e_majArcs A X →
      ∃ q ∈ Finset.Icc 1 (Taskf2cfa0aabd59ed15a902a34e_arcLevel A X),
        ∃ a ∈ GoldbachBlockGeometry.numerators q,
          |t - (a : ℝ) / (q : ℝ)| ≤
            (Taskf2cfa0aabd59ed15a902a34e_arcWidth A X : ℝ) / ((q : ℝ) * (X : ℝ))) :
    ‖(∫ t in (0 : ℝ)..1, (Taskf2cfa0aabd59ed15a902a34e_majArcs A X).indicator F t) -
      (∫ t in (0 : ℝ)..1, (GoldbachBlockGeometry.arcs
        (Taskf2cfa0aabd59ed15a902a34e_arcLevel A X) N).indicator F t)‖ ≤
      M * (4 * (Taskf2cfa0aabd59ed15a902a34e_arcWidth A X : ℝ) ^ 2 / (X : ℝ) ^ 2) := by
  set Q1 := Taskf2cfa0aabd59ed15a902a34e_arcLevel A X
  set Wd := Taskf2cfa0aabd59ed15a902a34e_arcWidth A X
  have hX0 : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have hWd0 : (0 : ℝ) < Wd := by exact_mod_cast (by omega : 0 < Wd)
  have hQ10 : (0 : ℝ) < Q1 := by exact_mod_cast (by omega : 0 < Q1)
  have hN0 : (0 : ℝ) < N := by
    have : (0 : ℝ) < Q1 * X / Wd := by positivity
    linarith
  let w : ℕ → ℝ := fun q => (Wd : ℝ) / ((q : ℝ) * (X : ℝ))
  let w' : ℕ → ℝ := fun q => (Q1 : ℝ) / ((q : ℝ) * (N : ℝ))
  have hww : ∀ q : ℕ, 1 ≤ q → w' q ≤ w q := by
    intro q hq
    have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    dsimp only [w, w']
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (Q1 : ℝ) * (X : ℝ) ≤ (Wd : ℝ) * (N : ℝ) := by
      have := hN1
      rw [div_le_iff₀ hWd0] at this
      linarith
    nlinarith
  have hgap : ∀ q : ℕ, 1 ≤ q → w q - w' q ≤ (Wd : ℝ) ^ 2 / ((q : ℝ) * Q1 * (X : ℝ) ^ 2) := by
    intro q hq
    have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    have hlow : (Q1 : ℝ) / ((q : ℝ) * (N : ℝ)) ≥
        (Q1 : ℝ) / ((q : ℝ) * ((Q1 : ℝ) * (X : ℝ) / (Wd : ℝ) + 1)) := by
      have hpos : (0 : ℝ) < (q : ℝ) * ((Q1 : ℝ) * (X : ℝ) / (Wd : ℝ) + 1) := by positivity
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hN2 hq0.le)
    have hkey : (Q1 : ℝ) / ((q : ℝ) * ((Q1 : ℝ) * (X : ℝ) / (Wd : ℝ) + 1)) =
        (Q1 : ℝ) * (Wd : ℝ) / ((q : ℝ) * ((Q1 : ℝ) * (X : ℝ) + (Wd : ℝ))) := by
      field_simp
    have hcalc : (Wd : ℝ) / ((q : ℝ) * (X : ℝ)) -
        (Q1 : ℝ) * (Wd : ℝ) / ((q : ℝ) * ((Q1 : ℝ) * (X : ℝ) + (Wd : ℝ))) =
        (Wd : ℝ) ^ 2 / ((q : ℝ) * (X : ℝ) * ((Q1 : ℝ) * (X : ℝ) + (Wd : ℝ))) := by
      field_simp <;> ring
    have hden : (q : ℝ) * (X : ℝ) * ((Q1 : ℝ) * (X : ℝ) + (Wd : ℝ)) ≥
        (q : ℝ) * Q1 * (X : ℝ) ^ 2 := by
      have hsplit : (q : ℝ) * (X : ℝ) * ((Q1 : ℝ) * (X : ℝ) + (Wd : ℝ)) =
          (q : ℝ) * Q1 * (X : ℝ) ^ 2 + (q : ℝ) * (X : ℝ) * (Wd : ℝ) := by ring
      rw [hsplit]
      linarith [mul_nonneg (mul_nonneg hq0.le hX0.le) hWd0.le]
    have hpos1 : (0 : ℝ) < (q : ℝ) * (X : ℝ) * ((Q1 : ℝ) * (X : ℝ) + (Wd : ℝ)) := by positivity
    have hpos2 : (0 : ℝ) < (q : ℝ) * Q1 * (X : ℝ) ^ 2 := by positivity
    have hstep : (Wd : ℝ) ^ 2 / ((q : ℝ) * (X : ℝ) * ((Q1 : ℝ) * (X : ℝ) + (Wd : ℝ))) ≤
        (Wd : ℝ) ^ 2 / ((q : ℝ) * Q1 * (X : ℝ) ^ 2) :=
      div_le_div_of_nonneg_left (by positivity) hpos2 hden
    dsimp only [w, w']
    linarith
  let J : ℕ → ℕ → ℝ := fun q a =>
    ((a : ℝ) / (q : ℝ) - w q) * 0 + 0
  let ind1 : ℕ → ℕ → ℝ → ℝ := fun q a t =>
    (Set.Icc ((a : ℝ) / (q : ℝ) - w q) ((a : ℝ) / (q : ℝ) - w' q)).indicator
      (fun _ : ℝ => (1 : ℝ)) t
  let ind2 : ℕ → ℕ → ℝ → ℝ := fun q a t =>
    (Set.Icc ((a : ℝ) / (q : ℝ) + w' q) ((a : ℝ) / (q : ℝ) + w q)).indicator
      (fun _ : ℝ => (1 : ℝ)) t
  have hind : ∀ q ∈ Finset.Icc 1 Q1, ∀ a ∈ GoldbachBlockGeometry.numerators q,
      IntervalIntegrable (fun t => ind1 q a t + ind2 q a t) volume 0 1 :=
    fun q _ a _ => (mf_ii_Icc _ _).add (mf_ii_Icc _ _)
  have hsumii : ∀ q ∈ Finset.Icc 1 Q1, ∀ a ∈ GoldbachBlockGeometry.numerators q,
      (∫ t in (0 : ℝ)..1, ind1 q a t + ind2 q a t) ≤ 2 * (w q - w' q) := by
    intro q hq a ha
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hle := hww q hq1
    rw [intervalIntegral.integral_add (mf_ii_Icc _ _) (mf_ii_Icc _ _)]
    have h1 := mf_int_ind_Icc ((a : ℝ) / (q : ℝ) - w q) ((a : ℝ) / (q : ℝ) - w' q) (by linarith)
    have h2 := mf_int_ind_Icc ((a : ℝ) / (q : ℝ) + w' q) ((a : ℝ) / (q : ℝ) + w q) (by linarith)
    linarith
  have hsumint_q : ∀ q ∈ Finset.Icc 1 Q1, IntervalIntegrable
      (fun t => ∑ a ∈ GoldbachBlockGeometry.numerators q, (ind1 q a t + ind2 q a t)) volume 0 1 := by
    intro q hq
    refine ⟨?_, ?_⟩
    · exact integrable_finsetSum _ fun a ha => (hind q hq a ha).1
    · exact integrable_finsetSum _ fun a ha => (hind q hq a ha).2
  have hsumint : IntervalIntegrable
      (fun t => ∑ q ∈ Finset.Icc 1 Q1, ∑ a ∈ GoldbachBlockGeometry.numerators q,
        (ind1 q a t + ind2 q a t)) volume 0 1 := by
    refine ⟨?_, ?_⟩
    · exact integrable_finsetSum _ fun q hq => (hsumint_q q hq).1
    · exact integrable_finsetSum _ fun q hq => (hsumint_q q hq).2
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖(Taskf2cfa0aabd59ed15a902a34e_majArcs A X).indicator F t -
        (GoldbachBlockGeometry.arcs Q1 N).indicator F t‖ ≤
        M * ∑ q ∈ Finset.Icc 1 Q1, ∑ a ∈ GoldbachBlockGeometry.numerators q,
          (ind1 q a t + ind2 q a t) := by
    intro t ht
    by_cases hm : t ∈ Taskf2cfa0aabd59ed15a902a34e_majArcs A X
    · by_cases ha : t ∈ GoldbachBlockGeometry.arcs Q1 N
      · rw [Set.indicator_of_mem hm, Set.indicator_of_mem ha, sub_self, norm_zero]
        exact mul_nonneg hM0 (Finset.sum_nonneg fun q _ =>
          Finset.sum_nonneg fun a _ => add_nonneg
            (Set.indicator_nonneg (fun _ _ => zero_le_one) t)
            (Set.indicator_nonneg (fun _ _ => zero_le_one) t))
      · rw [Set.indicator_of_mem hm, Set.indicator_of_notMem ha]
        obtain ⟨q, hq, a, ha', habs⟩ := hmaj t ht hm
        have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
        have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
        have hnot : ¬ (|t - (a : ℝ) / (q : ℝ)| ≤ w' q) := by
          intro hle
          exact ha ⟨q, a, hq1, (Finset.mem_Icc.mp hq).2,
            Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp ha').1),
            (Finset.mem_filter.mp ha').2, hle⟩
        have hgt : w' q < |t - (a : ℝ) / (q : ℝ)| := lt_of_not_ge hnot
        have hle : |t - (a : ℝ) / (q : ℝ)| ≤ w q := habs
        have hmem : ind1 q a t + ind2 q a t ≥ 1 := by
          rcases le_or_gt 0 (t - (a : ℝ) / (q : ℝ)) with hpos | hneg
          · have h2 : t ∈ Set.Icc ((a : ℝ) / (q : ℝ) + w' q) ((a : ℝ) / (q : ℝ) + w q) := by
              have : |t - (a : ℝ) / (q : ℝ)| = t - (a : ℝ) / (q : ℝ) := abs_of_nonneg hpos
              constructor <;> linarith
            have : ind2 q a t = 1 := Set.indicator_of_mem h2 _
            have : 0 ≤ ind1 q a t := Set.indicator_nonneg (fun _ _ => zero_le_one) t
            linarith
          · have h1 : t ∈ Set.Icc ((a : ℝ) / (q : ℝ) - w q) ((a : ℝ) / (q : ℝ) - w' q) := by
              have : |t - (a : ℝ) / (q : ℝ)| = (a : ℝ) / (q : ℝ) - t := by
                rw [abs_of_neg hneg]; ring
              constructor <;> linarith
            have : ind1 q a t = 1 := Set.indicator_of_mem h1 _
            have : 0 ≤ ind2 q a t := Set.indicator_nonneg (fun _ _ => zero_le_one) t
            linarith
        have hnonneg : ∀ q' ∈ Finset.Icc 1 Q1, 0 ≤ ∑ a' ∈ GoldbachBlockGeometry.numerators q',
            (ind1 q' a' t + ind2 q' a' t) := by
          intro q' _
          exact Finset.sum_nonneg fun a' _ => add_nonneg
            (Set.indicator_nonneg (fun _ _ => zero_le_one) t)
            (Set.indicator_nonneg (fun _ _ => zero_le_one) t)
        have h1 : (∑ a' ∈ GoldbachBlockGeometry.numerators q, (ind1 q a' t + ind2 q a' t)) ≤
            ∑ q' ∈ Finset.Icc 1 Q1, ∑ a' ∈ GoldbachBlockGeometry.numerators q',
              (ind1 q' a' t + ind2 q' a' t) := by
          have hs : (∑ a' ∈ GoldbachBlockGeometry.numerators q, (ind1 q a' t + ind2 q a' t)) =
              ∑ q' ∈ ({q} : Finset ℕ), ∑ a' ∈ GoldbachBlockGeometry.numerators q',
                (ind1 q' a' t + ind2 q' a' t) := by simp
          rw [hs]
          refine Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.singleton_subset_iff.mpr hq : ({q} : Finset ℕ) ⊆ Finset.Icc 1 Q1) ?_
          intro q' hq' _
          exact hnonneg q' hq' 
        have h2 : ind1 q a t + ind2 q a t ≤
            ∑ a' ∈ GoldbachBlockGeometry.numerators q, (ind1 q a' t + ind2 q a' t) :=
          Finset.single_le_sum
            (f := fun a' => ind1 q a' t + ind2 q a' t)
            (fun a' _ => add_nonneg
              (Set.indicator_nonneg (fun _ _ => zero_le_one) t)
              (Set.indicator_nonneg (fun _ _ => zero_le_one) t)) ha'
        have h3 : (1 : ℝ) ≤ ∑ q' ∈ Finset.Icc 1 Q1, ∑ a' ∈ GoldbachBlockGeometry.numerators q',
            (ind1 q' a' t + ind2 q' a' t) := by linarith
        calc
          ‖F t - 0‖ ≤ M := by simpa using hF t
          _ = M * 1 := by ring
          _ ≤ M * ∑ q' ∈ Finset.Icc 1 Q1, ∑ a' ∈ GoldbachBlockGeometry.numerators q',
              (ind1 q' a' t + ind2 q' a' t) :=
            mul_le_mul_of_nonneg_left h3 hM0
    · rw [Set.indicator_of_notMem hm]
      by_cases ha : t ∈ GoldbachBlockGeometry.arcs Q1 N
      · exact absurd (harc t ht ha) hm
      · rw [Set.indicator_of_notMem ha, sub_self, norm_zero]
        exact mul_nonneg hM0 (Finset.sum_nonneg fun q _ =>
          Finset.sum_nonneg fun a _ => add_nonneg
            (Set.indicator_nonneg (fun _ _ => zero_le_one) t)
            (Set.indicator_nonneg (fun _ _ => zero_le_one) t))
  have hFint : IntervalIntegrable
      ((Taskf2cfa0aabd59ed15a902a34e_majArcs A X).indicator F) volume 0 1 := by
    refine ⟨?_, ?_⟩
    · exact (hFcont.intervalIntegrable (μ := volume) (a := (0 : ℝ)) (b := 1)).1.indicator
        (Taskf2cfa0aabd59ed15a902a34e_majArcs_measurable A X)
    · exact (hFcont.intervalIntegrable (μ := volume) (a := (0 : ℝ)) (b := 1)).2.indicator
        (Taskf2cfa0aabd59ed15a902a34e_majArcs_measurable A X)
  have hAint : IntervalIntegrable
      ((GoldbachBlockGeometry.arcs Q1 N).indicator F) volume 0 1 := by
    have hmeas : MeasurableSet (GoldbachBlockGeometry.arcs Q1 N) := by
      simpa [GoldbachBlockGeometry.arcs, GoldbachBlockGeometry.width] using
        GoldbachEstermann.measurable_block_arcs Q1 N
    refine ⟨?_, ?_⟩
    · exact (hFcont.intervalIntegrable (μ := volume) (a := (0 : ℝ)) (b := 1)).1.indicator hmeas
    · exact (hFcont.intervalIntegrable (μ := volume) (a := (0 : ℝ)) (b := 1)).2.indicator hmeas
  calc
    ‖(∫ t in (0 : ℝ)..1, (Taskf2cfa0aabd59ed15a902a34e_majArcs A X).indicator F t) -
        (∫ t in (0 : ℝ)..1, (GoldbachBlockGeometry.arcs Q1 N).indicator F t)‖
      = ‖∫ t in (0 : ℝ)..1, ((Taskf2cfa0aabd59ed15a902a34e_majArcs A X).indicator F t -
          (GoldbachBlockGeometry.arcs Q1 N).indicator F t)‖ := by
        rw [intervalIntegral.integral_sub hFint hAint]
    _ ≤ ∫ t in (0 : ℝ)..1,
        ‖(Taskf2cfa0aabd59ed15a902a34e_majArcs A X).indicator F t -
          (GoldbachBlockGeometry.arcs Q1 N).indicator F t‖ := by
        exact intervalIntegral.norm_integral_le_integral_norm (by norm_num)
    _ ≤ ∫ t in (0 : ℝ)..1, M * ∑ q ∈ Finset.Icc 1 Q1,
        ∑ a ∈ GoldbachBlockGeometry.numerators q, (ind1 q a t + ind2 q a t) := by
        refine intervalIntegral.integral_mono_on (by norm_num) ?_ ?_ (fun t ht => hpt t ⟨ht.1, ht.2⟩)
        · exact (hFint.sub hAint).norm
        · exact hsumint.const_mul M
    _ ≤ M * ∑ q ∈ Finset.Icc 1 Q1, ∑ a ∈ GoldbachBlockGeometry.numerators q,
        (2 * (w q - w' q)) := by
        rw [intervalIntegral.integral_const_mul]
        rw [intervalIntegral.integral_finsetSum (fun q hq => hsumint_q q hq)]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q hq => ?_) hM0
        rw [intervalIntegral.integral_finsetSum (fun a ha => hind q hq a ha)]
        exact Finset.sum_le_sum fun a ha => hsumii q hq a ha
    _ ≤ M * ∑ q ∈ Finset.Icc 1 Q1,
        ∑ _a ∈ GoldbachBlockGeometry.numerators q,
          (2 * ((Wd : ℝ) ^ 2 / ((q : ℝ) * Q1 * (X : ℝ) ^ 2))) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q hq => ?_) hM0
        refine Finset.sum_le_sum fun a ha => ?_
        exact mul_le_mul_of_nonneg_left (hgap q (Finset.mem_Icc.mp hq).1) (by norm_num)
    _ ≤ M * ∑ q ∈ Finset.Icc 1 Q1, 4 * ((Wd : ℝ) ^ 2 / (Q1 * (X : ℝ) ^ 2)) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q hq => ?_) hM0
        have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
        have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
        have hcard : ((GoldbachBlockGeometry.numerators q).card : ℝ) ≤ 2 * (q : ℝ) := by
          calc
            _ ≤ (((range (q + 1)).card : ℕ) : ℝ) := by
              exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
            _ = ((q : ℝ) + 1) := by simp
            _ ≤ 2 * (q : ℝ) := by
              have hq1r : (1 : ℝ) ≤ q := by exact_mod_cast hq1
              linarith
        calc
          _ = ((GoldbachBlockGeometry.numerators q).card : ℝ) *
              (2 * ((Wd : ℝ) ^ 2 / ((q : ℝ) * Q1 * (X : ℝ) ^ 2))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (2 * (q : ℝ)) * (2 * ((Wd : ℝ) ^ 2 / ((q : ℝ) * Q1 * (X : ℝ) ^ 2))) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
          _ = 2 * ((Wd : ℝ) ^ 2 / (Q1 * (X : ℝ) ^ 2)) * 2 := by
            field_simp
          _ = 4 * ((Wd : ℝ) ^ 2 / (Q1 * (X : ℝ) ^ 2)) := by ring
    _ ≤ M * (4 * (Wd : ℝ) ^ 2 / (X : ℝ) ^ 2) := by
        have hcard : ((Finset.Icc 1 Q1).card : ℝ) = (Q1 : ℝ) := by simp
        have hsum : (∑ _q ∈ Finset.Icc 1 Q1, 4 * ((Wd : ℝ) ^ 2 / (Q1 * (X : ℝ) ^ 2))) =
            4 * ((Wd : ℝ) ^ 2 / (X : ℝ) ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard]
          have hQ0 : (Q1 : ℝ) ≠ 0 := by exact_mod_cast (by omega : Q1 ≠ 0)
          field_simp <;> ring
        rw [hsum]
        exact le_of_eq (by ring)

/-- Every power of `1 + log 2X` is eventually at most `√X`. -/
private theorem mf_polylog_le (k : ℕ) :
    ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
      (1 + Real.log (2 * (X : ℝ))) ^ k ≤ (X : ℝ) ^ (1 / 2 : ℝ) := by
  let K : ℕ := k + 1
  let B : ℝ := (4 * (K : ℝ) + 2) ^ (4 * (K : ℝ))
  refine ⟨⌈B⌉₊, fun X hX => ?_⟩
  have hK : (0 : ℝ) < K := by positivity
  have hB0 : 0 ≤ B := by positivity
  have hBX : B ≤ (X : ℝ) := (Nat.le_ceil B).trans (by exact_mod_cast hX)
  have hX0 : (0 : ℝ) ≤ X := hB0.trans hBX
  have hX1 : (1 : ℝ) ≤ X := by
    have hB1 : 1 ≤ B := by
      dsimp [B]
      exact Real.one_le_rpow (by linarith) (by linarith)
    linarith
  have ht : 4 * (K : ℝ) + 2 ≤ (X : ℝ) ^ (1 / (4 * (K : ℝ))) := by
    have h1 : B ^ (1 / (4 * (K : ℝ))) ≤ (X : ℝ) ^ (1 / (4 * (K : ℝ))) :=
      Real.rpow_le_rpow hB0 hBX (by positivity)
    have h2 : B ^ (1 / (4 * (K : ℝ))) = 4 * (K : ℝ) + 2 := by
      dsimp [B]
      rw [← Real.rpow_mul (by positivity), show 4 * (K : ℝ) * (1 / (4 * (K : ℝ))) = 1 by
        field_simp <;> ring, Real.rpow_one]
    linarith
  have ht0 : (0 : ℝ) < (X : ℝ) ^ (1 / (4 * (K : ℝ))) := by positivity
  have ht1 : (1 : ℝ) ≤ (X : ℝ) ^ (1 / (4 * (K : ℝ))) := by
    have h1 : (1 : ℝ) ≤ 4 * (K : ℝ) + 2 := by linarith
    exact le_trans h1 ht
  have hlogt : Real.log ((X : ℝ) ^ (1 / (4 * (K : ℝ)))) ≤
      (X : ℝ) ^ (1 / (4 * (K : ℝ))) - 1 := Real.log_le_sub_one_of_pos ht0
  have hxp : ((X : ℝ) ^ (1 / (4 * (K : ℝ)))) ^ (4 * (K : ℝ)) = (X : ℝ) := by
    rw [← Real.rpow_mul hX0, show 1 / (4 * (K : ℝ)) * (4 * (K : ℝ)) = 1 by field_simp <;> ring,
      Real.rpow_one]
  have hlogX : Real.log (X : ℝ) =
      4 * (K : ℝ) * Real.log ((X : ℝ) ^ (1 / (4 * (K : ℝ)))) := by
    have h := Real.log_rpow ht0 (4 * (K : ℝ))
    rw [hxp] at h
    linarith
  have hlog2X : Real.log (2 * (X : ℝ)) = Real.log 2 + Real.log (X : ℝ) := by
    rw [Real.log_mul (by linarith) (by linarith)]
  have hkey : 1 + Real.log (2 * (X : ℝ)) ≤ ((X : ℝ) ^ (1 / (4 * (K : ℝ)))) ^ 2 := by
    rw [hlog2X, hlogX]
    have hlog2 : Real.log 2 ≤ 1 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    set t : ℝ := (X : ℝ) ^ (1 / (4 * (K : ℝ)))
    have htge : 4 * (K : ℝ) + 2 ≤ t := ht
    have hmul : 4 * (K : ℝ) * Real.log t ≤ 4 * (K : ℝ) * (t - 1) :=
      mul_le_mul_of_nonneg_left hlogt (by positivity)
    have hsq : 0 ≤ t * (t - (4 * (K : ℝ) + 2)) := mul_nonneg (by linarith) (by linarith)
    nlinarith [hmul, hlog2, htge, hsq]
  have h1le : 1 ≤ 1 + Real.log (2 * (X : ℝ)) := by
    have : 0 ≤ Real.log (2 * (X : ℝ)) := Real.log_nonneg (by linarith)
    linarith
  calc
    (1 + Real.log (2 * (X : ℝ))) ^ k ≤ (1 + Real.log (2 * (X : ℝ))) ^ K :=
      pow_le_pow_right₀ h1le (by omega)
    _ ≤ (((X : ℝ) ^ (1 / (4 * (K : ℝ)))) ^ 2) ^ K := pow_le_pow_left₀ (by linarith) hkey K
    _ = ((X : ℝ) ^ (1 / (4 * (K : ℝ)))) ^ (2 * K) := by rw [← pow_mul]
    _ = (X : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hX0]
      congr 1
      have hK0 : (K : ℝ) ≠ 0 := hK.ne'
      push_cast
      field_simp <;> ring

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
set_option maxHeartbeats 8000000 in
private theorem mfce_trivial (u q b : ℕ) (hq : 0 < q) :
    |GoldbachMajorArc.classError (u + 1) q b| ≤ (Real.log 4 + 1) * ((u : ℝ) + 1) := by
  have hw (k : ℕ) : 0 ≤ GoldbachMajorArc.primeWeight k := by
    unfold GoldbachMajorArc.primeWeight
    split_ifs with h
    · exact Real.log_nonneg (by exact_mod_cast h.one_le)
    · exact le_rfl
  have hmass : GoldbachMajorArc.classMass (u + 1) q b ≤ Real.log 4 * u := by
    unfold GoldbachMajorArc.classMass
    calc
      _ ≤ ∑ k ∈ range (u + 1), GoldbachMajorArc.primeWeight k :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun k _ _ => hw k)
      _ = Chebyshev.theta u := by
        rw [Chebyshev.theta_eq_sum_primesLE_log, Nat.primesLE_eq_filter_range, sum_filter]; rfl
      _ ≤ _ := Chebyshev.theta_le_log4_mul_x (by positivity)
  have hφ : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hfrac : ((u + 1 : ℕ) : ℝ) / q.totient ≤ (u : ℝ) + 1 := by
    push_cast
    exact div_le_self (by positivity) hφ
  push_cast at hfrac
  have hm : 0 ≤ GoldbachMajorArc.classMass (u + 1) q b := sum_nonneg (fun k _ => hw k)
  have hlog : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  unfold GoldbachMajorArc.classError
  split_ifs
  · apply abs_le.mpr
    constructor <;> push_cast <;> nlinarith [show 0 ≤ ((u : ℝ) + 1) / q.totient by positivity,
      mul_nonneg hlog (Nat.cast_nonneg (α := ℝ) u)]
  · rw [sub_zero, abs_of_nonneg hm]
    linarith [Nat.cast_nonneg (α := ℝ) u]

private theorem mfce_natlog {u : ℕ} (hu : 1 ≤ u) :
    (Nat.log 2 u : ℝ) ≤ 2 * Real.log u := by
  have hL : 0 ≤ Real.log u := Real.log_nonneg (by exact_mod_cast hu)
  have h₂ := Real.log_two_gt_d9
  have h := Real.natLog_le_logb u 2
  simp only [Nat.cast_ofNat, Real.logb] at h
  refine h.trans ((div_le_iff₀ (by linarith : 0 < Real.log 2)).mpr ?_)
  nlinarith only [mul_nonneg hL (show 0 ≤ 2 * Real.log 2 - 1 by linarith)]

private theorem mfce_zero (q b : ℕ) : GoldbachMajorArc.classError 0 q b = 0 := by
  unfold GoldbachMajorArc.classError GoldbachMajorArc.classMass
  simp

private theorem mfce_log_lower (X : ℕ) (hX : 16 ≤ X) :
    (1 + Real.log (2 * (X : ℝ))) / 4 ≤ Real.log (Real.sqrt (X : ℝ)) := by
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hlog2' : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hmul : Real.log (2 * (X : ℝ)) = Real.log 2 + Real.log (X : ℝ) :=
    Real.log_mul (by norm_num) (by linarith)
  have h16 : Real.log (16 : ℝ) ≤ Real.log (X : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hX)
  have h16' : Real.log (16 : ℝ) = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
    norm_num
  rw [Real.log_sqrt (by linarith : (0 : ℝ) ≤ X)]
  linarith

private theorem mfce_log_upper {N X : ℕ} (hN : 1 ≤ N) (hNX : N ≤ 2 * X) :
    Real.log (N : ℝ) ≤ 1 + Real.log (2 * (X : ℝ)) := by
  have h1 : Real.log (N : ℝ) ≤ Real.log (2 * (X : ℝ)) :=
    Real.log_le_log (by exact_mod_cast hN) (by exact_mod_cast hNX)
  linarith

private theorem mfce_sqrt_upper {N X : ℕ} (hN : 1 ≤ N) (hNX : N ≤ 2 * X) :
    Real.sqrt (N : ℝ) ≤ 2 * Real.sqrt (X : ℝ) := by
  have hX0 : (0 : ℝ) ≤ X := by exact_mod_cast (by omega : 0 ≤ X)
  have h1 : Real.sqrt (N : ℝ) ≤ Real.sqrt (2 * (X : ℝ)) :=
    Real.sqrt_le_sqrt (by exact_mod_cast hNX)
  have h2 : Real.sqrt (2 * (X : ℝ)) ≤ 2 * Real.sqrt (X : ℝ) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    nlinarith [Real.mul_self_sqrt hX0]
  linarith

private theorem mfce_s_ge_one (X : ℕ) (hX : 1 ≤ X) : 1 ≤ 1 + Real.log (2 * (X : ℝ)) := by
  have h1 : (1 : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * X)
  have h2 := Real.log_nonneg h1
  linarith

private theorem mfce_s_ge_16 (X : ℕ) (hX : 2 ^ 22 ≤ X) : 16 ≤ 1 + Real.log (2 * (X : ℝ)) := by
  have h1 : (2 : ℝ) ^ 22 ≤ 2 * (X : ℝ) := by exact_mod_cast (by omega : 2 ^ 22 ≤ 2 * X)
  have h2 : Real.log ((2 : ℝ) ^ 22) ≤ Real.log (2 * (X : ℝ)) := Real.log_le_log (by positivity) h1
  rw [Real.log_pow] at h2
  push_cast at h2
  have h3 := Real.log_two_gt_d9
  linarith

private theorem mfce_arcLevel_le (A X q' : ℕ) (hX : 1 ≤ X)
    (hq' : q' ≤ Taskf2cfa0aabd59ed15a902a34e_arcLevel A X) :
    (q' : ℝ) ≤ (1 + Real.log (2 * (X : ℝ))) ^ (100 * (A + 1)) := by
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hlogX : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hX1
  have h1 : (q' : ℝ) ≤ (Taskf2cfa0aabd59ed15a902a34e_arcLevel A X : ℝ) := by exact_mod_cast hq'
  refine h1.trans ?_
  unfold Taskf2cfa0aabd59ed15a902a34e_arcLevel
  refine le_trans (Nat.floor_le (pow_nonneg (by linarith : (0 : ℝ) ≤ 1 + Real.log (X : ℝ)) _)) ?_
  have h2 : 1 + Real.log (X : ℝ) ≤ 1 + Real.log (2 * (X : ℝ)) := by
    have h3 := Real.log_le_log (by linarith : (0 : ℝ) < X) (by linarith : (X : ℝ) ≤ 2 * (X : ℝ))
    linarith
  exact pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ 1 + Real.log (X : ℝ)) h2 (100 * (A + 1))

private theorem mfce_lcm_le (A : ℕ) (s : ℝ) (q q' : ℕ) (hs : 1 ≤ s) (hq : 1 ≤ q) (hq' : 1 ≤ q')
    (hqA : (q : ℝ) ≤ s ^ A) (hq'A : (q' : ℝ) ≤ s ^ (100 * (A + 1))) :
    (Nat.lcm q q' : ℝ) ≤ s ^ (101 * (A + 1)) := by
  have hdvd : Nat.lcm q q' ∣ q * q' := Nat.lcm_dvd (dvd_mul_right q q') (dvd_mul_left q' q)
  have h1 : Nat.lcm q q' ≤ q * q' :=
    Nat.le_of_dvd (Nat.mul_pos (by omega : 0 < q) (by omega : 0 < q')) hdvd
  have h2 : (Nat.lcm q q' : ℝ) ≤ (q : ℝ) * (q' : ℝ) := by exact_mod_cast h1
  have hqA1 : (q : ℝ) ≤ s ^ (A + 1) := hqA.trans (pow_le_pow_right₀ hs (by omega))
  refine h2.trans ?_
  calc
    (q : ℝ) * (q' : ℝ) ≤ s ^ (A + 1) * s ^ (100 * (A + 1)) :=
      mul_le_mul hqA1 hq'A (Nat.cast_nonneg q') (pow_nonneg (by linarith : (0 : ℝ) ≤ s) _)
    _ = s ^ (101 * (A + 1)) := by rw [← pow_add]; congr 1; omega

private theorem mfce_modulus (s t : ℝ) (n : ℕ) (hs : 16 ≤ s) (ht : s / 4 ≤ t) :
    s ^ (101 * n) ≤ t ^ (300 * n) := by
  have hs0 : 0 ≤ s := by linarith
  have h4 : (4 : ℝ) ^ (300 * n) ≤ s ^ (199 * n) := by
    have h16 : (16 : ℝ) ^ (199 * n) ≤ s ^ (199 * n) := pow_le_pow_left₀ (by norm_num) hs _
    have he : (16 : ℝ) ^ (199 * n) = (4 : ℝ) ^ (398 * n) := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, ← pow_mul]
      congr 1
      omega
    have hle : (4 : ℝ) ^ (300 * n) ≤ (4 : ℝ) ^ (398 * n) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have h5 : s ^ (101 * n) * 4 ^ (300 * n) ≤ s ^ (101 * n) * s ^ (199 * n) :=
    mul_le_mul_of_nonneg_left h4 (pow_nonneg hs0 _)
  have h6 : s ^ (101 * n) * s ^ (199 * n) = s ^ (300 * n) := by
    rw [← pow_add]; congr 1; omega
  have h7 : s ^ (101 * n) * 4 ^ (300 * n) ≤ s ^ (300 * n) := h5.trans_eq h6
  have h8 : (s / 4) ^ (300 * n) ≤ t ^ (300 * n) := pow_le_pow_left₀ (by linarith) ht _
  rw [div_pow _ _ _] at h8
  have h9 : s ^ (101 * n) ≤ s ^ (300 * n) / 4 ^ (300 * n) := (le_div_iff₀ (by positivity)).mpr h7
  exact h9.trans h8

private theorem mfce_neg_rpow (s t : ℝ) (K : ℕ) (hs : 0 < s) (ht : s / 4 ≤ t) :
    t ^ (-((K + 4 : ℕ) : ℝ)) ≤ (4 : ℝ) ^ (K + 4) / s ^ (K + 4) := by
  have h1 : t ^ (-((K + 4 : ℕ) : ℝ)) ≤ (s / 4) ^ (-((K + 4 : ℕ) : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) ht
      (by linarith [Nat.cast_nonneg (α := ℝ) (K + 4)])
  have h2 : (s / 4) ^ (-((K + 4 : ℕ) : ℝ)) = (4 : ℝ) ^ (K + 4) / s ^ (K + 4) := by
    rw [Real.rpow_neg (by linarith : (0 : ℝ) ≤ s / 4),
      Real.div_rpow (by linarith : (0 : ℝ) ≤ s) (by norm_num), inv_div,
      Real.rpow_natCast, Real.rpow_natCast]
  exact h1.trans_eq h2

private theorem mfce_pow_cancel (s : ℝ) (K : ℕ) (hs : 0 < s) :
    s ^ K / s ^ (K + 4) = 1 / s ^ 4 := by
  have h : s ^ (K + 4) = s ^ K * s ^ 4 := by rw [pow_add]
  rw [h, div_mul_eq_div_div, div_self (pow_ne_zero K hs.ne'), one_div]

private theorem mfce_log_lcm (s : ℝ) (n l : ℕ) (hs : 1 ≤ s) (hl : 0 < l)
    (hlle : (l : ℝ) ≤ s ^ (101 * n)) :
    Real.log (l : ℝ) ≤ 101 * (n : ℝ) * s := by
  have h1 : Real.log (l : ℝ) ≤ Real.log (s ^ (101 * n)) :=
    Real.log_le_log (by exact_mod_cast hl) hlle
  have h2 : Real.log s ≤ s := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < s)
    linarith
  have h3 : (0 : ℝ) ≤ 101 * (n : ℝ) := by positivity
  have h4 : 101 * (n : ℝ) * Real.log s ≤ 101 * (n : ℝ) * s := mul_le_mul_of_nonneg_left h2 h3
  have h1' : Real.log (l : ℝ) ≤ 101 * (n : ℝ) * Real.log s := by
    rw [Real.log_pow] at h1
    push_cast at h1
    exact h1
  exact h1'.trans h4

private theorem mfce_terms (A K N l X : ℕ) (M s : ℝ)
    (hM : 0 < M) (hs : 16 ≤ s)
    (ht : s / 4 ≤ Real.log (N : ℝ)) (hts : Real.log (N : ℝ) ≤ s)
    (hN1 : 1 ≤ N) (hNX : N ≤ 2 * X) (hX1 : 1 ≤ X)
    (hl : 0 < l) (hlle : (l : ℝ) ≤ s ^ (101 * (A + 1)))
    (hpol : s ^ (K + 2) ≤ Real.sqrt (X : ℝ)) :
    (M * (N : ℝ) * (Real.log (N : ℝ)) ^ (-((K + 4 : ℕ) : ℝ)) +
        (Nat.log 2 N : ℝ) * Real.log (l : ℝ) +
        2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) + 1) * s ^ K ≤
      (2 * M * 4 ^ (K + 4) + 202 * ((A + 1 : ℕ) : ℝ) + 5) * (X : ℝ) := by
  have hs1 : 1 ≤ s := by linarith
  have hs0 : 0 < s := by linarith
  have hX1r : (1 : ℝ) ≤ X := by exact_mod_cast hX1
  have hX0 : (0 : ℝ) ≤ X := by linarith
  have hsq : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) := Real.mul_self_sqrt hX0
  have hsqrtX : Real.sqrt (X : ℝ) ≤ (X : ℝ) := Real.sqrt_le_self_iff.mpr (Or.inr hX1r)
  have hNXr : (N : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hNX
  have hsk : 0 ≤ s ^ K := pow_nonneg hs0.le K
  have hneg := mfce_neg_rpow s (Real.log (N : ℝ)) K hs0 ht
  have h1a : M * (N : ℝ) * (Real.log (N : ℝ)) ^ (-((K + 4 : ℕ) : ℝ)) ≤
      M * (2 * (X : ℝ)) * (4 ^ (K + 4) / s ^ (K + 4)) := by
    have hNN : M * (N : ℝ) ≤ M * (2 * (X : ℝ)) := mul_le_mul_of_nonneg_left hNXr hM.le
    have hpos : 0 ≤ 4 ^ (K + 4) / s ^ (K + 4) := by positivity
    calc
      M * (N : ℝ) * (Real.log (N : ℝ)) ^ (-((K + 4 : ℕ) : ℝ)) ≤
          M * (N : ℝ) * (4 ^ (K + 4) / s ^ (K + 4)) :=
        mul_le_mul_of_nonneg_left hneg (mul_nonneg hM.le (Nat.cast_nonneg N))
      _ ≤ M * (2 * (X : ℝ)) * (4 ^ (K + 4) / s ^ (K + 4)) :=
        mul_le_mul_of_nonneg_right hNN hpos
  have h1b : M * (2 * (X : ℝ)) * (4 ^ (K + 4) / s ^ (K + 4)) * s ^ K ≤
      2 * M * 4 ^ (K + 4) * (X : ℝ) := by
    have hc := mfce_pow_cancel s K hs0
    have h1s : (1 : ℝ) / s ^ 4 ≤ 1 := (div_le_one (pow_pos hs0 4)).mpr (one_le_pow₀ hs1)
    have hA : 0 ≤ 2 * M * 4 ^ (K + 4) * (X : ℝ) := by positivity
    have heq : M * (2 * (X : ℝ)) * (4 ^ (K + 4) / s ^ (K + 4)) * s ^ K =
        2 * M * 4 ^ (K + 4) * (X : ℝ) * (s ^ K / s ^ (K + 4)) := by ring
    rw [heq, hc]
    calc
      2 * M * 4 ^ (K + 4) * (X : ℝ) * (1 / s ^ 4) ≤ 2 * M * 4 ^ (K + 4) * (X : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left h1s hA
      _ = 2 * M * 4 ^ (K + 4) * (X : ℝ) := by ring
  have h1c : M * (N : ℝ) * (Real.log (N : ℝ)) ^ (-((K + 4 : ℕ) : ℝ)) * s ^ K ≤
      2 * M * 4 ^ (K + 4) * (X : ℝ) :=
    (mul_le_mul_of_nonneg_right h1a hsk).trans h1b
  have hlogl := mfce_log_lcm s (A + 1) l hs1 hl hlle
  have hnat := mfce_natlog hN1
  have h2a : (Nat.log 2 N : ℝ) * Real.log (l : ℝ) ≤
      2 * s * (101 * ((A + 1 : ℕ) : ℝ) * s) := by
    have hlogl0 : 0 ≤ Real.log (l : ℝ) := Real.log_nonneg (by exact_mod_cast hl)
    exact mul_le_mul (hnat.trans (by linarith : 2 * Real.log (N : ℝ) ≤ 2 * s)) hlogl hlogl0
      (by linarith)
  have h2b : 2 * s * (101 * ((A + 1 : ℕ) : ℝ) * s) * s ^ K ≤
      202 * ((A + 1 : ℕ) : ℝ) * Real.sqrt (X : ℝ) := by
    have hsp : s ^ (K + 2) = s ^ K * s ^ 2 := by rw [pow_add]
    have heq : 2 * s * (101 * ((A + 1 : ℕ) : ℝ) * s) * s ^ K =
        202 * ((A + 1 : ℕ) : ℝ) * s ^ (K + 2) := by rw [hsp]; ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left hpol (by positivity)
  have h2c : (Nat.log 2 N : ℝ) * Real.log (l : ℝ) * s ^ K ≤
      202 * ((A + 1 : ℕ) : ℝ) * (X : ℝ) :=
    (mul_le_mul_of_nonneg_right h2a hsk).trans
      (h2b.trans (mul_le_mul_of_nonneg_left hsqrtX (by positivity)))
  have h3a : 2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ≤ 2 * (2 * Real.sqrt (X : ℝ)) * s := by
    have hsqN := mfce_sqrt_upper hN1 hNX
    exact mul_le_mul (by linarith) hts (by linarith) (by positivity)
  have h3b : 2 * (2 * Real.sqrt (X : ℝ)) * s * s ^ K ≤ 4 * (X : ℝ) := by
    have hK1 : s ^ (K + 1) ≤ Real.sqrt (X : ℝ) :=
      le_trans (pow_le_pow_right₀ hs1 (by omega)) hpol
    have hsp : s ^ (K + 1) = s ^ K * s := by rw [pow_add, pow_one]
    have heq : 2 * (2 * Real.sqrt (X : ℝ)) * s * s ^ K =
        4 * Real.sqrt (X : ℝ) * s ^ (K + 1) := by rw [hsp]; ring
    rw [heq]
    calc
      4 * Real.sqrt (X : ℝ) * s ^ (K + 1) ≤ 4 * Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) :=
        mul_le_mul_of_nonneg_left hK1 (by positivity)
      _ = 4 * (X : ℝ) := by
        have hh : 4 * Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) =
            4 * (Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ)) := by ring
        rw [hh, hsq]
  have h3c : 2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) * s ^ K ≤ 4 * (X : ℝ) :=
    (mul_le_mul_of_nonneg_right h3a hsk).trans h3b
  have h4 : (1 : ℝ) * s ^ K ≤ (X : ℝ) := by
    have hK0 : s ^ K ≤ Real.sqrt (X : ℝ) :=
      le_trans (pow_le_pow_right₀ hs1 (by omega)) hpol
    linarith [hK0.trans hsqrtX]
  calc
    (M * (N : ℝ) * (Real.log (N : ℝ)) ^ (-((K + 4 : ℕ) : ℝ)) +
        (Nat.log 2 N : ℝ) * Real.log (l : ℝ) +
        2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) + 1) * s ^ K
      = M * (N : ℝ) * (Real.log (N : ℝ)) ^ (-((K + 4 : ℕ) : ℝ)) * s ^ K +
          (Nat.log 2 N : ℝ) * Real.log (l : ℝ) * s ^ K +
          2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) * s ^ K + 1 * s ^ K := by ring
    _ ≤ 2 * M * 4 ^ (K + 4) * (X : ℝ) + 202 * ((A + 1 : ℕ) : ℝ) * (X : ℝ) +
          4 * (X : ℝ) + (X : ℝ) := by linarith [h1c, h2c, h3c, h4]
    _ = (2 * M * 4 ^ (K + 4) + 202 * ((A + 1 : ℕ) : ℝ) + 5) * (X : ℝ) := by ring

private theorem mfce_small (K X m l r : ℕ) (hX : 1 ≤ X) (hm : 1 ≤ m) (hl : 0 < l)
    (hpol : (1 + Real.log (2 * (X : ℝ))) ^ K ≤ Real.sqrt (X : ℝ))
    (hsmall : (m : ℝ) ≤ Real.sqrt (X : ℝ) + 1) :
    |GoldbachMajorArc.classError m l r| * (1 + Real.log (2 * (X : ℝ))) ^ K ≤
      2 * (Real.log 4 + 1) * (X : ℝ) := by
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hsqrt1 : 1 ≤ Real.sqrt (X : ℝ) := Real.one_le_sqrt.mpr hX1
  have htriv := mfce_trivial (m - 1) l r hl
  rw [show m - 1 + 1 = m by omega] at htriv
  have hcast : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
    rw [Nat.cast_sub hm]; push_cast; ring
  rw [hcast] at htriv
  have hlog4 : 0 ≤ Real.log 4 + 1 := by
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)
    linarith
  have hm2 : (m : ℝ) ≤ 2 * Real.sqrt (X : ℝ) := by linarith
  have hstep : |GoldbachMajorArc.classError m l r| ≤
      (Real.log 4 + 1) * (2 * Real.sqrt (X : ℝ)) :=
    htriv.trans (mul_le_mul_of_nonneg_left hm2 hlog4)
  have hs0 : 0 ≤ (1 + Real.log (2 * (X : ℝ))) ^ K :=
    pow_nonneg (by linarith [mfce_s_ge_one X hX]) K
  have hmul := mul_le_mul_of_nonneg_right hstep hs0
  have hsq : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) :=
    Real.mul_self_sqrt (by linarith)
  calc
    |GoldbachMajorArc.classError m l r| * (1 + Real.log (2 * (X : ℝ))) ^ K
      ≤ (Real.log 4 + 1) * (2 * Real.sqrt (X : ℝ)) * (1 + Real.log (2 * (X : ℝ))) ^ K := hmul
    _ ≤ (Real.log 4 + 1) * (2 * Real.sqrt (X : ℝ)) * Real.sqrt (X : ℝ) :=
        mul_le_mul_of_nonneg_left hpol (mul_nonneg hlog4 (by positivity))
    _ = 2 * (Real.log 4 + 1) * (X : ℝ) := by
        have hh : (Real.log 4 + 1) * (2 * Real.sqrt (X : ℝ)) * Real.sqrt (X : ℝ) =
            2 * (Real.log 4 + 1) * (Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ)) := by ring
        rw [hh, hsq]

private theorem mfce_sw (A K : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∃ x₀ : ℝ, 1 < x₀ ∧ ∀ (N q b : ℕ), x₀ ≤ (N : ℝ) → 0 < q →
      (q : ℝ) ≤ (Real.log (N : ℝ)) ^ (300 * (A + 1)) → b < q →
      |GoldbachMajorArc.classError (N + 1) q b| ≤
        M * (N : ℝ) * (Real.log (N : ℝ)) ^ (-((K + 4 : ℕ) : ℝ)) +
          (Nat.log 2 N : ℝ) * Real.log (q : ℝ) +
          2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) + 1 := by
  obtain ⟨M, hM, x₀, hx₀, h⟩ := GoldbachMajorArc.all_class_error
    ((K + 4 : ℕ) : ℝ) ((300 * (A + 1) : ℕ) : ℝ) (by positivity) (by positivity)
  refine ⟨M, hM, x₀, hx₀, fun N q b hN hq hq' hb => ?_⟩
  have hq'' : (q : ℝ) ≤ (Real.log (N : ℝ)) ^ ((300 * (A + 1) : ℕ) : ℝ) := by
    rwa [Real.rpow_natCast]
  exact h N q b hN hq hq'' hb

private theorem mfce_large (A K : ℕ) (M x₀ : ℝ) (hM : 0 < M) (hx₀ : 1 < x₀)
    (hSW : ∀ (N q b : ℕ), x₀ ≤ (N : ℝ) → 0 < q →
      (q : ℝ) ≤ (Real.log (N : ℝ)) ^ (300 * (A + 1)) → b < q →
      |GoldbachMajorArc.classError (N + 1) q b| ≤
        M * (N : ℝ) * (Real.log (N : ℝ)) ^ (-((K + 4 : ℕ) : ℝ)) +
          (Nat.log 2 N : ℝ) * Real.log (q : ℝ) +
          2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) + 1)
    (X y q q' r m : ℕ)
    (hX : 2 ^ 22 ≤ X) (hXx : ⌈x₀ ^ 2⌉₊ ≤ X) (hyX : y ≤ 2 * X)
    (hq : 1 ≤ q) (hqA : (q : ℝ) ≤ (1 + Real.log (2 * (X : ℝ))) ^ A)
    (hq' : 1 ≤ q') (hq'Q : q' ≤ Taskf2cfa0aabd59ed15a902a34e_arcLevel A X)
    (hr : r < Nat.lcm q q') (hm : m ≤ Taskf2cfa0aabd59ed15a902a34e_centralHi X y + 1)
    (hbig : Real.sqrt (X : ℝ) + 1 < (m : ℝ))
    (hpol : (1 + Real.log (2 * (X : ℝ))) ^ (K + 2) ≤ Real.sqrt (X : ℝ)) :
    |GoldbachMajorArc.classError m (Nat.lcm q q') r| * (1 + Real.log (2 * (X : ℝ))) ^ K ≤
      (2 * M * 4 ^ (K + 4) + 202 * ((A + 1 : ℕ) : ℝ) + 5) * (X : ℝ) := by
  have hX1 : 1 ≤ X := by omega
  have hX1r : (1 : ℝ) ≤ X := by exact_mod_cast hX1
  have hs16 : 16 ≤ 1 + Real.log (2 * (X : ℝ)) := mfce_s_ge_16 X hX
  have hs1 : 1 ≤ 1 + Real.log (2 * (X : ℝ)) := mfce_s_ge_one X hX1
  have hm1 : 1 ≤ m := by
    have hsqrt1 : 1 ≤ Real.sqrt (X : ℝ) := Real.one_le_sqrt.mpr hX1r
    have h2 : (1 : ℝ) ≤ (m : ℝ) := by linarith
    exact_mod_cast h2
  obtain ⟨N, rfl⟩ : ∃ N : ℕ, N + 1 = m := ⟨m - 1, by omega⟩
  have hcast : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
  rw [hcast] at hbig
  have hNlo : Real.sqrt (X : ℝ) < (N : ℝ) := by linarith
  have hN1 : 1 ≤ N := by
    have hsqrt1 : 1 ≤ Real.sqrt (X : ℝ) := Real.one_le_sqrt.mpr hX1r
    have : (1 : ℝ) ≤ (N : ℝ) := by linarith
    exact_mod_cast this
  have hm' : N ≤ Taskf2cfa0aabd59ed15a902a34e_centralHi X y := by omega
  have hcentral : (Taskf2cfa0aabd59ed15a902a34e_centralHi X y : ℝ) ≤ 2 * (y : ℝ) / 3 := by
    unfold Taskf2cfa0aabd59ed15a902a34e_centralHi
    have h := Nat.div_mul_le_self (2 * y) 3
    have h' : (((2 * y) / 3 : ℕ) : ℝ) * 3 ≤ 2 * (y : ℝ) := by exact_mod_cast h
    linarith
  have hNr : (N : ℝ) ≤ 2 * (y : ℝ) / 3 := by
    have h1 : (N : ℝ) ≤ (Taskf2cfa0aabd59ed15a902a34e_centralHi X y : ℝ) := by exact_mod_cast hm'
    linarith
  have hy : (y : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hyX
  have hNhi : (N : ℝ) ≤ 2 * (X : ℝ) := by
    have hX0 : (0 : ℝ) ≤ X := by linarith
    linarith
  have hNhiN : N ≤ 2 * X := by exact_mod_cast hNhi
  have hlogN : Real.log (N : ℝ) ≤ 1 + Real.log (2 * (X : ℝ)) := mfce_log_upper hN1 hNhiN
  have hlogNlo : (1 + Real.log (2 * (X : ℝ))) / 4 ≤ Real.log (N : ℝ) := by
    have h1 := mfce_log_lower X (by omega : 16 ≤ X)
    have h2 : Real.log (Real.sqrt (X : ℝ)) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by positivity) hNlo.le
    linarith
  have hq's : (q' : ℝ) ≤ (1 + Real.log (2 * (X : ℝ))) ^ (100 * (A + 1)) :=
    mfce_arcLevel_le A X q' hX1 hq'Q
  have hlcm : (Nat.lcm q q' : ℝ) ≤ (1 + Real.log (2 * (X : ℝ))) ^ (101 * (A + 1)) :=
    mfce_lcm_le A (1 + Real.log (2 * (X : ℝ))) q q' hs1 hq hq' hqA hq's
  have hlcmpos : 0 < Nat.lcm q q' := Nat.lcm_pos (by omega : 0 < q) (by omega : 0 < q')
  have hmod : (Nat.lcm q q' : ℝ) ≤ (Real.log (N : ℝ)) ^ (300 * (A + 1)) :=
    hlcm.trans (mfce_modulus _ _ (A + 1) hs16 hlogNlo)
  have hx₀N : x₀ ≤ (N : ℝ) := by
    have h1 : x₀ ^ 2 ≤ (X : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hXx)
    have h2 : x₀ ≤ Real.sqrt (X : ℝ) := Real.le_sqrt_of_sq_le h1
    linarith
  have hsw := hSW N (Nat.lcm q q') r hx₀N hlcmpos hmod hr
  have hterms := mfce_terms A K N (Nat.lcm q q') X M (1 + Real.log (2 * (X : ℝ)))
    hM hs16 hlogNlo hlogN hN1 hNhiN hX1 hlcmpos hlcm hpol
  have hsk : 0 ≤ (1 + Real.log (2 * (X : ℝ))) ^ K := pow_nonneg (by linarith) K
  exact (mul_le_mul_of_nonneg_right hsw hsk).trans hterms

private theorem mfce_final (A K : ℕ) :
    ∃ (C : ℝ) (X₀ : ℕ), 0 < C ∧ ∀ X : ℕ, X₀ ≤ X → ∀ y : ℕ, X ≤ y → y ≤ 2 * X →
      ∀ q q' r m : ℕ, 1 ≤ q → (q : ℝ) ≤ (1 + Real.log (2 * (X : ℝ))) ^ A →
        1 ≤ q' → q' ≤ Taskf2cfa0aabd59ed15a902a34e_arcLevel A X →
        r < Nat.lcm q q' → m ≤ Taskf2cfa0aabd59ed15a902a34e_centralHi X y + 1 →
        |GoldbachMajorArc.classError m (Nat.lcm q q') r| ≤
          C * (X : ℝ) / (1 + Real.log (2 * (X : ℝ))) ^ K := by
  obtain ⟨M, hM, x₀, hx₀, hSW⟩ := mfce_sw A K
  obtain ⟨Np, hp⟩ := mf_polylog_le (K + 2)
  have h1 : 0 ≤ 2 * M * 4 ^ (K + 4) + 202 * ((A + 1 : ℕ) : ℝ) := by positivity
  have h2 : 0 ≤ 2 * (Real.log 4 + 1) := by
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)
    linarith
  have hD7 : 0 ≤ 2 * M * 4 ^ (K + 4) + 202 * ((A + 1 : ℕ) : ℝ) + 7 := by linarith
  have hCpos : 0 < 2 * (Real.log 4 + 1) +
      (2 * M * 4 ^ (K + 4) + 202 * ((A + 1 : ℕ) : ℝ) + 7) := by linarith
  refine ⟨2 * (Real.log 4 + 1) + (2 * M * 4 ^ (K + 4) + 202 * ((A + 1 : ℕ) : ℝ) + 7),
    max (max Np (2 ^ 22)) ⌈x₀ ^ 2⌉₊, hCpos, ?_⟩
  intro X hX y hXy hyX q q' r m hq hqA hq' hq'Q hr hm
  have hXp : Np ≤ X := le_trans (Nat.le_max_left _ _) (le_trans (Nat.le_max_left _ _) hX)
  have hX22 : 2 ^ 22 ≤ X := le_trans (Nat.le_max_right _ _) (le_trans (Nat.le_max_left _ _) hX)
  have hXx : ⌈x₀ ^ 2⌉₊ ≤ X := le_trans (Nat.le_max_right _ _) hX
  have hX1 : 1 ≤ X := by omega
  have hs1 : 1 ≤ 1 + Real.log (2 * (X : ℝ)) := mfce_s_ge_one X hX1
  have hpol : (1 + Real.log (2 * (X : ℝ))) ^ (K + 2) ≤ Real.sqrt (X : ℝ) := by
    have h := hp X hXp
    rwa [← Real.sqrt_eq_rpow] at h
  have hspos : 0 < (1 + Real.log (2 * (X : ℝ))) ^ K := pow_pos (by linarith) _
  rw [le_div_iff₀ hspos]
  by_cases hsmall : (m : ℝ) ≤ Real.sqrt (X : ℝ) + 1
  · rcases Nat.eq_zero_or_pos m with rfl | hm0
    · have hz := mfce_zero (Nat.lcm q q') r
      rw [hz, abs_zero, zero_mul]
      exact mul_nonneg (le_of_lt hCpos) (Nat.cast_nonneg X)
    · have hpolK : (1 + Real.log (2 * (X : ℝ))) ^ K ≤ Real.sqrt (X : ℝ) :=
        le_trans (pow_le_pow_right₀ hs1 (by omega)) hpol
      have hbound := mfce_small K X m (Nat.lcm q q') r hX1 hm0
        (Nat.lcm_pos (by omega : 0 < q) (by omega : 0 < q')) hpolK hsmall
      have hle : 2 * (Real.log 4 + 1) ≤ 2 * (Real.log 4 + 1) +
          (2 * M * 4 ^ (K + 4) + 202 * ((A + 1 : ℕ) : ℝ) + 7) := by linarith
      exact hbound.trans (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg X))
  · have hbound := mfce_large A K M x₀ hM hx₀ hSW X y q q' r m hX22 hXx hyX
        hq hqA hq' hq'Q hr hm (lt_of_not_ge hsmall) hpol
    have hle : 2 * M * 4 ^ (K + 4) + 202 * ((A + 1 : ℕ) : ℝ) + 5 ≤
        2 * (Real.log 4 + 1) + (2 * M * 4 ^ (K + 4) + 202 * ((A + 1 : ℕ) : ℝ) + 7) := by
      linarith
    exact hbound.trans (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg X))

private theorem mf_classError_le (A : ℕ) :
    ∃ (C : ℝ) (X₀ : ℕ), 0 < C ∧ ∀ X : ℕ, X₀ ≤ X → ∀ y : ℕ, X ≤ y → y ≤ 2 * X →
      ∀ q q' r m : ℕ, 1 ≤ q → (q : ℝ) ≤ (1 + Real.log (2 * (X : ℝ))) ^ A →
        1 ≤ q' → q' ≤ Taskf2cfa0aabd59ed15a902a34e_arcLevel A X →
        r < Nat.lcm q q' → m ≤ Taskf2cfa0aabd59ed15a902a34e_centralHi X y + 1 →
        |GoldbachMajorArc.classError m (Nat.lcm q q') r| ≤
          C * (X : ℝ) / (1 + Real.log (2 * (X : ℝ))) ^ (1200 * (A + 1)) := by
  obtain ⟨C, X₀, hC, h⟩ := mfce_final A (1200 * (A + 1))
  exact ⟨C, X₀, hC, h⟩
private theorem mf_pow_split (s : ℝ) (A e : ℕ) (hs1 : 1 ≤ s) (hs2 : 2 ≤ s) (he : A + 2 ≤ e) :
    2 ^ A * s ^ A * 2 + 1 ≤ s ^ (A + e) := by
  have h2 : (2 : ℝ) ^ (A + 2) ≤ 2 ^ e := pow_le_pow_right₀ (by norm_num) he
  have h3 : (2 : ℝ) ^ e ≤ s ^ e := pow_le_pow_left₀ (by norm_num) hs2 _
  have h4 : (1 : ℝ) ≤ s ^ A := one_le_pow₀ hs1
  have h5 : (1 : ℝ) ≤ 2 ^ A := one_le_pow₀ (by norm_num)
  have h6 : (2 : ℝ) ^ (A + 2) = 4 * 2 ^ A := by ring
  have h8 : 1 ≤ 2 ^ A * s ^ A := by simpa using mul_le_mul h5 h4 (by linarith) (by positivity)
  have h9 : (2 : ℝ) ^ (A + 2) * s ^ A ≤ s ^ e * s ^ A :=
    mul_le_mul_of_nonneg_right (h2.trans h3) (by positivity)
  rw [pow_add]
  nlinarith

private theorem mff_log2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by
  have h1 : Real.log (1 / 2 : ℝ) ≤ 1 / 2 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have h2 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
  linarith

private theorem mff_log2_le : Real.log 2 ≤ 1 := by
  have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  linarith

private theorem mff_logX_ge {X : ℕ} (hX : 2 ^ 200 ≤ X) : 100 ≤ Real.log (X : ℝ) := by
  have h1 : Real.log ((2 : ℝ) ^ 200) ≤ Real.log (X : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast hX)
  rw [Real.log_pow] at h1
  push_cast at h1
  have h2 := mff_log2_ge
  linarith

private theorem mff_s_ge2 {X : ℕ} (hX : 2 ^ 200 ≤ X) : 2 ≤ 1 + Real.log (X : ℝ) := by
  have h1 := mff_logX_ge hX
  linarith

private theorem mff_Lq_ge16 {X : ℕ} (hX : 2 ^ 200 ≤ X) :
    16 ≤ 1 + Real.log (2 * (X : ℝ)) := by
  have h1 := mff_logX_ge hX
  have h2 : (X : ℝ) ≠ 0 := by
    have h3 : (2 : ℝ) ≤ X := by exact_mod_cast (by omega : 2 ≤ X)
    linarith
  have h3 : Real.log (2 * (X : ℝ)) = Real.log 2 + Real.log (X : ℝ) :=
    Real.log_mul (by norm_num) h2
  have h4 := mff_log2_ge
  linarith

private theorem mff_s_le_Lq {X : ℕ} (hX : 1 ≤ X) :
    1 + Real.log (X : ℝ) ≤ 1 + Real.log (2 * (X : ℝ)) := by
  have h1 : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have h2 : (0 : ℝ) < X := by linarith
  have h3 := Real.log_le_log h2 (by linarith : (X : ℝ) ≤ 2 * (X : ℝ))
  linarith

private theorem mff_Lq_le {X : ℕ} (hX : 1 ≤ X) :
    1 + Real.log (2 * (X : ℝ)) ≤ 2 * (1 + Real.log (X : ℝ)) := by
  have h1 : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have h2 : (X : ℝ) ≠ 0 := by linarith
  have h3 : Real.log (2 * (X : ℝ)) = Real.log 2 + Real.log (X : ℝ) :=
    Real.log_mul (by norm_num) h2
  have h4 := mff_log2_le
  have h5 : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg h1
  linarith

private theorem mff_B_le {B : ℝ} {X : ℕ} (hX : ⌈Real.exp B⌉₊ ≤ X) :
    B ≤ 1 + Real.log (2 * (X : ℝ)) := by
  have h1 : Real.exp B ≤ (X : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hX)
  have h2 : (0 : ℝ) < X := by
    have h3 : (0 : ℝ) < Real.exp B := Real.exp_pos B
    linarith
  have h4 : B ≤ Real.log (X : ℝ) := (Real.le_log_iff_exp_le h2).mpr h1
  have h5 := Real.log_le_log h2 (by linarith : (X : ℝ) ≤ 2 * (X : ℝ))
  linarith

private theorem mff_sqrt_growth {X : ℕ} (hX : 64 ≤ X) :
    2 * Real.sqrt X + 12 ≤ (X : ℝ) := by
  have h0 : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  have h1 : (8 : ℝ) ^ 2 ≤ (X : ℝ) := by
    have h2 : (8 : ℝ) ^ 2 = 64 := by norm_num
    rw [h2]
    exact_mod_cast hX
  have h3 : (8 : ℝ) ≤ Real.sqrt X := (Real.le_sqrt (by norm_num) h0).mpr h1
  have h4 : 8 * Real.sqrt X ≤ Real.sqrt X * Real.sqrt X :=
    mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg X)
  have h5 : Real.sqrt X * Real.sqrt X = (X : ℝ) := Real.mul_self_sqrt h0
  linarith

private theorem mff_natsqrt_le {X : ℕ} : (Nat.sqrt X : ℝ) ≤ Real.sqrt X := by
  have h1 : ((Nat.sqrt X : ℝ)) ^ 2 ≤ (X : ℝ) := by exact_mod_cast Nat.sqrt_le' X
  have h2 := Real.sqrt_le_sqrt h1
  rwa [Real.sqrt_sq (Nat.cast_nonneg _)] at h2

private theorem mff_two_mul_pow {s : ℝ} (hs : 2 ≤ s) (m : ℕ) : 2 * s ^ m ≤ s ^ (m + 1) := by
  have h1 : 2 * s ^ m ≤ s * s ^ m := mul_le_mul_of_nonneg_right hs (pow_nonneg (by linarith) m)
  have h2 : s * s ^ m = s ^ m * s := mul_comm _ _
  rw [h2] at h1
  rw [pow_succ]
  exact h1

private theorem mff_pow_add_one {s : ℝ} (hs : 2 ≤ s) {m n : ℕ} (h : m + 1 ≤ n) :
    s ^ m + 1 ≤ s ^ n := by
  have h1 : 1 ≤ s ^ m := one_le_pow₀ (by linarith)
  have h2 : 2 * s ^ m ≤ s ^ (m + 1) := mff_two_mul_pow hs m
  have h3 : s ^ (m + 1) ≤ s ^ n := pow_le_pow_right₀ (by linarith) h
  linarith

private theorem mff_floor_lb {t u : ℝ} (h : u + 1 ≤ t) : u ≤ (⌊t⌋₊ : ℝ) := by
  have h1 : t < (⌊t⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one t
  linarith

private theorem mff_Lq_pow_le {A X : ℕ} (hs : 2 ≤ 1 + Real.log (X : ℝ))
    (hsLq : 1 + Real.log (X : ℝ) ≤ 1 + Real.log (2 * (X : ℝ)))
    (hLq : 1 + Real.log (2 * (X : ℝ)) ≤ 2 * (1 + Real.log (X : ℝ))) :
    (1 + Real.log (2 * (X : ℝ))) ^ A ≤ (1 + Real.log (X : ℝ)) ^ (2 * A) := by
  have hs0 : 0 ≤ 1 + Real.log (X : ℝ) := by linarith
  have hLq0 : 0 ≤ 1 + Real.log (2 * (X : ℝ)) := by linarith
  have h1 : (1 + Real.log (2 * (X : ℝ))) ^ A ≤
      2 ^ A * (1 + Real.log (X : ℝ)) ^ A := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hLq0 hLq A
  have h2 : 2 ^ A ≤ (1 + Real.log (X : ℝ)) ^ A := pow_le_pow_left₀ (by norm_num) hs A
  have h3 : 2 ^ A * (1 + Real.log (X : ℝ)) ^ A ≤
      (1 + Real.log (X : ℝ)) ^ A * (1 + Real.log (X : ℝ)) ^ A :=
    mul_le_mul_of_nonneg_right h2 (pow_nonneg hs0 A)
  have h4 : (1 + Real.log (X : ℝ)) ^ A * (1 + Real.log (X : ℝ)) ^ A =
      (1 + Real.log (X : ℝ)) ^ (2 * A) := by
    rw [← pow_add, show A + A = 2 * A by omega]
  linarith

private theorem mff_arcLevel_pos {A X : ℕ} (hs : 2 ≤ 1 + Real.log (X : ℝ)) :
    1 ≤ Taskf2cfa0aabd59ed15a902a34e_arcLevel A X := by
  unfold Taskf2cfa0aabd59ed15a902a34e_arcLevel
  exact Nat.le_floor (one_le_pow₀ (by linarith))

private theorem mff_arcWidth_pos {A X : ℕ} (hs : 2 ≤ 1 + Real.log (X : ℝ)) :
    1 ≤ Taskf2cfa0aabd59ed15a902a34e_arcWidth A X := by
  unfold Taskf2cfa0aabd59ed15a902a34e_arcWidth
  exact Nat.le_floor (one_le_pow₀ (by linarith))

private theorem mff_arcLevel_lb {A X : ℕ} (hs : 2 ≤ 1 + Real.log (X : ℝ))
    (hsLq : 1 + Real.log (X : ℝ) ≤ 1 + Real.log (2 * (X : ℝ)))
    (hLq : 1 + Real.log (2 * (X : ℝ)) ≤ 2 * (1 + Real.log (X : ℝ))) :
    (1 + Real.log (2 * (X : ℝ))) ^ A ≤
      (Taskf2cfa0aabd59ed15a902a34e_arcLevel A X : ℝ) := by
  unfold Taskf2cfa0aabd59ed15a902a34e_arcLevel
  have hA : (1 + Real.log (2 * (X : ℝ))) ^ A ≤
      (1 + Real.log (X : ℝ)) ^ (2 * A) := mff_Lq_pow_le hs hsLq hLq
  refine mff_floor_lb ?_
  have hlow : (1 + Real.log (X : ℝ)) ^ (2 * A) + 1 ≤
      (1 + Real.log (X : ℝ)) ^ (100 * (A + 1)) := mff_pow_add_one hs (by omega)
  linarith

private theorem mff_arcWidth_lb {A X : ℕ} (hs : 2 ≤ 1 + Real.log (X : ℝ))
    (hsLq : 1 + Real.log (X : ℝ) ≤ 1 + Real.log (2 * (X : ℝ)))
    (hLq : 1 + Real.log (2 * (X : ℝ)) ≤ 2 * (1 + Real.log (X : ℝ))) :
    2 * (1 + Real.log (2 * (X : ℝ))) ^ A ≤
      (Taskf2cfa0aabd59ed15a902a34e_arcWidth A X : ℝ) := by
  unfold Taskf2cfa0aabd59ed15a902a34e_arcWidth
  have hA : (1 + Real.log (2 * (X : ℝ))) ^ A ≤
      (1 + Real.log (X : ℝ)) ^ (2 * A) := mff_Lq_pow_le hs hsLq hLq
  have h1 : 2 * (1 + Real.log (2 * (X : ℝ))) ^ A ≤
      2 * (1 + Real.log (X : ℝ)) ^ (2 * A) :=
    mul_le_mul_of_nonneg_left hA (by norm_num)
  have h2 : 2 * (1 + Real.log (X : ℝ)) ^ (2 * A) ≤
      (1 + Real.log (X : ℝ)) ^ (2 * A + 1) := mff_two_mul_pow hs (2 * A)
  have h3 : (1 + Real.log (X : ℝ)) ^ (2 * A + 1) + 1 ≤
      (1 + Real.log (X : ℝ)) ^ (200 * (A + 1)) := mff_pow_add_one hs (by omega)
  refine mff_floor_lb ?_
  linarith

private theorem mff_arcWidth_lt {A X : ℕ} (hs : 2 ≤ 1 + Real.log (X : ℝ))
    (hLq : 16 ≤ 1 + Real.log (2 * (X : ℝ)))
    (hsLq : 1 + Real.log (X : ℝ) ≤ 1 + Real.log (2 * (X : ℝ)))
    (hX : 1 < (X : ℝ))
    (hq : (1 + Real.log (2 * (X : ℝ))) ^ (300 * (A + 1) + 1) ≤ (X : ℝ) ^ (1 / 2 : ℝ)) :
    (Taskf2cfa0aabd59ed15a902a34e_arcWidth A X : ℝ) < (X : ℝ) := by
  have hfl : (Taskf2cfa0aabd59ed15a902a34e_arcWidth A X : ℝ) ≤
      (1 + Real.log (X : ℝ)) ^ (200 * (A + 1)) := by
    unfold Taskf2cfa0aabd59ed15a902a34e_arcWidth
    exact Nat.floor_le (pow_nonneg (by linarith) _)
  have hp1 : (1 + Real.log (X : ℝ)) ^ (200 * (A + 1)) ≤
      (1 + Real.log (2 * (X : ℝ))) ^ (200 * (A + 1)) :=
    pow_le_pow_left₀ (by linarith) hsLq _
  have hp2 : (1 + Real.log (2 * (X : ℝ))) ^ (200 * (A + 1)) ≤
      (1 + Real.log (2 * (X : ℝ))) ^ (300 * (A + 1) + 1) :=
    pow_le_pow_right₀ (by linarith) (by omega)
  have h3 : (X : ℝ) ^ (1 / 2 : ℝ) < (X : ℝ) := Real.rpow_lt_self_of_one_lt hX (by norm_num)
  exact lt_of_le_of_lt (le_trans hfl (le_trans hp1 (le_trans hp2 hq))) h3

private theorem mff_arc_prod_lt {A X : ℕ} (hs : 2 ≤ 1 + Real.log (X : ℝ))
    (hLq : 16 ≤ 1 + Real.log (2 * (X : ℝ)))
    (hsLq : 1 + Real.log (X : ℝ) ≤ 1 + Real.log (2 * (X : ℝ)))
    (hX : 1 < (X : ℝ))
    (hq : (1 + Real.log (2 * (X : ℝ))) ^ (300 * (A + 1) + 1) ≤ (X : ℝ) ^ (1 / 2 : ℝ)) :
    2 * (Taskf2cfa0aabd59ed15a902a34e_arcLevel A X : ℝ) *
      (Taskf2cfa0aabd59ed15a902a34e_arcWidth A X : ℝ) < (X : ℝ) := by
  have hQ : (Taskf2cfa0aabd59ed15a902a34e_arcLevel A X : ℝ) ≤
      (1 + Real.log (2 * (X : ℝ))) ^ (100 * (A + 1)) := by
    unfold Taskf2cfa0aabd59ed15a902a34e_arcLevel
    exact le_trans (Nat.floor_le (pow_nonneg (by linarith) _))
      (pow_le_pow_left₀ (by linarith) hsLq _)
  have hW : (Taskf2cfa0aabd59ed15a902a34e_arcWidth A X : ℝ) ≤
      (1 + Real.log (2 * (X : ℝ))) ^ (200 * (A + 1)) := by
    unfold Taskf2cfa0aabd59ed15a902a34e_arcWidth
    exact le_trans (Nat.floor_le (pow_nonneg (by linarith) _))
      (pow_le_pow_left₀ (by linarith) hsLq _)
  have hm : (Taskf2cfa0aabd59ed15a902a34e_arcLevel A X : ℝ) *
      (Taskf2cfa0aabd59ed15a902a34e_arcWidth A X : ℝ) ≤
      (1 + Real.log (2 * (X : ℝ))) ^ (300 * (A + 1)) := by
    refine le_trans (mul_le_mul hQ hW (Nat.cast_nonneg _) (pow_nonneg (by linarith) _)) ?_
    rw [← pow_add, show 100 * (A + 1) + 200 * (A + 1) = 300 * (A + 1) by omega]
  have htwo : 2 * (1 + Real.log (2 * (X : ℝ))) ^ (300 * (A + 1)) ≤
      (1 + Real.log (2 * (X : ℝ))) ^ (300 * (A + 1) + 1) := by
    have hp : 0 ≤ (1 + Real.log (2 * (X : ℝ))) ^ (300 * (A + 1)) :=
      pow_nonneg (by linarith) _
    have h1 : 2 * (1 + Real.log (2 * (X : ℝ))) ^ (300 * (A + 1)) ≤
        (1 + Real.log (2 * (X : ℝ))) * (1 + Real.log (2 * (X : ℝ))) ^ (300 * (A + 1)) :=
      mul_le_mul_of_nonneg_right (by linarith : 2 ≤ 1 + Real.log (2 * (X : ℝ))) hp
    have h2 : (1 + Real.log (2 * (X : ℝ))) *
        (1 + Real.log (2 * (X : ℝ))) ^ (300 * (A + 1)) =
        (1 + Real.log (2 * (X : ℝ))) ^ (300 * (A + 1)) * (1 + Real.log (2 * (X : ℝ))) :=
      mul_comm _ _
    rw [h2] at h1
    rw [pow_succ]
    exact h1
  have h4 : 2 * (Taskf2cfa0aabd59ed15a902a34e_arcLevel A X : ℝ) *
      (Taskf2cfa0aabd59ed15a902a34e_arcWidth A X : ℝ) ≤
      2 * (1 + Real.log (2 * (X : ℝ))) ^ (300 * (A + 1)) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hm (by norm_num)
  have h3 : (X : ℝ) ^ (1 / 2 : ℝ) < (X : ℝ) := Real.rpow_lt_self_of_one_lt hX (by norm_num)
  exact lt_of_le_of_lt (le_trans h4 (le_trans htwo hq)) h3

private theorem mff_centralLo_le {X y : ℕ} (hsq : (Nat.sqrt X : ℝ) ≤ Real.sqrt X) :
    (Taskf2cfa0aabd59ed15a902a34e_centralLo X y : ℝ) ≤ ((y : ℝ) + Real.sqrt X) / 3 := by
  have h1 : (3 : ℝ) * ((Taskf2cfa0aabd59ed15a902a34e_centralLo X y : ℕ) : ℝ) +
      (((y + Nat.sqrt X) % 3 : ℕ) : ℝ) = (y : ℝ) + (Nat.sqrt X : ℝ) := by
    unfold Taskf2cfa0aabd59ed15a902a34e_centralLo
    exact_mod_cast Nat.div_add_mod (y + Nat.sqrt X) 3
  have h2 : (((y + Nat.sqrt X) % 3 : ℕ) : ℝ) < 3 := by
    exact_mod_cast Nat.mod_lt _ (by omega)
  linarith

private theorem mff_centralHi_lo {y : ℕ} :
    2 * (y : ℝ) / 3 - 1 ≤ ((2 * y / 3 : ℕ) : ℝ) := by
  have h1 : 2 * y ≤ 3 * (2 * y / 3) + 2 := by omega
  have h2 : (2 : ℝ) * (y : ℝ) ≤ 3 * ((2 * y / 3 : ℕ) : ℝ) + 2 := by exact_mod_cast h1
  linarith

private theorem mff_fact11 {X y : ℕ} (hsq : (Nat.sqrt X : ℝ) ≤ Real.sqrt X)
    (hsx : 2 * Real.sqrt X + 12 ≤ (X : ℝ)) (hy : (X : ℝ) ≤ (y : ℝ)) :
    2 * (Taskf2cfa0aabd59ed15a902a34e_centralLo X y + 1) ≤ y := by
  have hlo : (Taskf2cfa0aabd59ed15a902a34e_centralLo X y : ℝ) ≤
      ((y : ℝ) + Real.sqrt X) / 3 := mff_centralLo_le hsq
  have h1 : 2 * ((Taskf2cfa0aabd59ed15a902a34e_centralLo X y : ℝ) + 1) ≤ (y : ℝ) := by
    linarith
  have h2 : (2 : ℝ) * ((Taskf2cfa0aabd59ed15a902a34e_centralLo X y + 1 : ℕ) : ℝ) ≤ (y : ℝ) := by
    push_cast
    linarith
  exact_mod_cast h2

private theorem mff_fact12 {X y : ℕ}
    (hlo : (Taskf2cfa0aabd59ed15a902a34e_centralLo X y : ℝ) ≤
      ((y : ℝ) + Real.sqrt X) / 3)
    (hhi : 2 * (y : ℝ) / 3 - 1 ≤
      (Taskf2cfa0aabd59ed15a902a34e_centralHi X y : ℝ))
    (hsx : 2 * Real.sqrt X + 12 ≤ (X : ℝ)) (hy : (X : ℝ) ≤ (y : ℝ)) :
    (X : ℝ) / 6 ≤ ((Taskf2cfa0aabd59ed15a902a34e_centralHi X y -
        Taskf2cfa0aabd59ed15a902a34e_centralLo X y - 1 : ℕ) : ℝ) := by
  have h1 : (X : ℝ) / 6 ≤ (Taskf2cfa0aabd59ed15a902a34e_centralHi X y : ℝ) -
      (Taskf2cfa0aabd59ed15a902a34e_centralLo X y : ℝ) - 1 := by
    linarith
  have h2 : (1 : ℝ) + (Taskf2cfa0aabd59ed15a902a34e_centralLo X y : ℝ) ≤
      (Taskf2cfa0aabd59ed15a902a34e_centralHi X y : ℝ) := by linarith
  have h3 : 1 + Taskf2cfa0aabd59ed15a902a34e_centralLo X y ≤
      Taskf2cfa0aabd59ed15a902a34e_centralHi X y := by exact_mod_cast h2
  have h4 : 1 ≤ Taskf2cfa0aabd59ed15a902a34e_centralHi X y -
      Taskf2cfa0aabd59ed15a902a34e_centralLo X y := by omega
  rw [Nat.cast_sub h4, Nat.cast_sub (by omega)]
  push_cast
  linarith

private theorem mff_fact13 {X y : ℕ} (hyX : y ≤ 2 * X) :
    ((Taskf2cfa0aabd59ed15a902a34e_centralHi X y -
        Taskf2cfa0aabd59ed15a902a34e_centralLo X y - 1 : ℕ) : ℝ) ≤ 2 * (X : ℝ) := by
  have h1 : Taskf2cfa0aabd59ed15a902a34e_centralHi X y -
      Taskf2cfa0aabd59ed15a902a34e_centralLo X y - 1 ≤
      Taskf2cfa0aabd59ed15a902a34e_centralHi X y := by omega
  have h2 : Taskf2cfa0aabd59ed15a902a34e_centralHi X y ≤ 2 * X := by
    unfold Taskf2cfa0aabd59ed15a902a34e_centralHi
    omega
  exact_mod_cast le_trans h1 h2

private theorem mff_fact14 {X y : ℕ} (hyX : y ≤ 2 * X) :
    (Taskf2cfa0aabd59ed15a902a34e_centralHi X y : ℝ) ≤ 2 * (X : ℝ) := by
  unfold Taskf2cfa0aabd59ed15a902a34e_centralHi
  have h1 : 2 * y / 3 ≤ 2 * X := by omega
  exact_mod_cast h1


private theorem mf_facts (A : ℕ) (B : ℝ) (hB : 0 ≤ B) :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ∀ y : ℕ, X ≤ y → y ≤ 2 * X →
      1 ≤ X ∧
      16 ≤ 1 + Real.log (2 * (X : ℝ)) ∧
      B ≤ 1 + Real.log (2 * (X : ℝ)) ∧
      1 ≤ Taskf2cfa0aabd59ed15a902a34e_arcLevel A X ∧
      1 ≤ Taskf2cfa0aabd59ed15a902a34e_arcWidth A X ∧
      (1 + Real.log (2 * (X : ℝ))) ^ A ≤
        (Taskf2cfa0aabd59ed15a902a34e_arcLevel A X : ℝ) ∧
      (Taskf2cfa0aabd59ed15a902a34e_arcWidth A X : ℝ) < (X : ℝ) ∧
      2 * (Taskf2cfa0aabd59ed15a902a34e_arcLevel A X : ℝ) *
        (Taskf2cfa0aabd59ed15a902a34e_arcWidth A X : ℝ) < (X : ℝ) ∧
      2 * (1 + Real.log (2 * (X : ℝ))) ^ A ≤
        (Taskf2cfa0aabd59ed15a902a34e_arcWidth A X : ℝ) ∧
      (1 + Real.log (2 * (X : ℝ))) ^ (600 * (A + 1) + 10) ≤ (X : ℝ) ^ (1 / 2 : ℝ) ∧
      2 * (Taskf2cfa0aabd59ed15a902a34e_centralLo X y + 1) ≤ y ∧
      (X : ℝ) / 6 ≤ ((Taskf2cfa0aabd59ed15a902a34e_centralHi X y -
          Taskf2cfa0aabd59ed15a902a34e_centralLo X y - 1 : ℕ) : ℝ) ∧
      ((Taskf2cfa0aabd59ed15a902a34e_centralHi X y -
          Taskf2cfa0aabd59ed15a902a34e_centralLo X y - 1 : ℕ) : ℝ) ≤ 2 * (X : ℝ) ∧
      (Taskf2cfa0aabd59ed15a902a34e_centralHi X y : ℝ) ≤ 2 * (X : ℝ) ∧
      2 * Real.sqrt X + 12 ≤ (X : ℝ) ∧
      2 * (y : ℝ) / 3 - 1 ≤ (Taskf2cfa0aabd59ed15a902a34e_centralHi X y : ℝ) := by
  obtain ⟨Np, hp⟩ := mf_polylog_le (600 * (A + 1) + 10)
  obtain ⟨Nq, hq⟩ := mf_polylog_le (300 * (A + 1) + 1)
  refine ⟨max (max Np Nq) (max (2 ^ 200) ⌈Real.exp B⌉₊), fun X hX y hXy hyX => ?_⟩
  have hXp : Np ≤ X := by omega
  have hXq : Nq ≤ X := by omega
  have hX2 : 2 ^ 200 ≤ X := by omega
  have hXB : ⌈Real.exp B⌉₊ ≤ X := by omega
  have hX1 : 1 ≤ X := by omega
  have hX64 : 64 ≤ X := by omega
  have hX1lt : (1 : ℝ) < (X : ℝ) := by
    have h : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 2 ≤ X)
    linarith
  refine ⟨hX1, mff_Lq_ge16 hX2, mff_B_le hXB, ?_, ?_, ?_, ?_, ?_, ?_, hp X hXp, ?_, ?_, ?_,
    ?_, mff_sqrt_growth hX64, mff_centralHi_lo⟩
  · exact mff_arcLevel_pos (mff_s_ge2 hX2)
  · exact mff_arcWidth_pos (mff_s_ge2 hX2)
  · exact mff_arcLevel_lb (mff_s_ge2 hX2) (mff_s_le_Lq hX1) (mff_Lq_le hX1)
  · exact mff_arcWidth_lt (mff_s_ge2 hX2) (mff_Lq_ge16 hX2) (mff_s_le_Lq hX1) hX1lt
      (hq X hXq)
  · exact mff_arc_prod_lt (mff_s_ge2 hX2) (mff_Lq_ge16 hX2) (mff_s_le_Lq hX1) hX1lt
      (hq X hXq)
  · exact mff_arcWidth_lb (mff_s_ge2 hX2) (mff_s_le_Lq hX1) (mff_Lq_le hX1)
  · exact mff_fact11 mff_natsqrt_le (mff_sqrt_growth hX64) (by exact_mod_cast hXy)
  · exact mff_fact12 (mff_centralLo_le mff_natsqrt_le) mff_centralHi_lo
      (mff_sqrt_growth hX64) (by exact_mod_cast hXy)
  · exact mff_fact13 hyX
  · exact mff_fact14 hyX
/-- The major arcs are a countable union of closed intervals. -/
private theorem mf_majArcs_measurable (A X : ℕ) :
    MeasurableSet (Taskf2cfa0aabd59ed15a902a34e_majArcs A X) := by
  have hset : Taskf2cfa0aabd59ed15a902a34e_majArcs A X =
      ⋃ a : ℕ, ⋃ q : ℕ, ⋃ k : ℤ,
        (if (1 ≤ q ∧ q ≤ Taskf2cfa0aabd59ed15a902a34e_arcLevel A X ∧ a < q ∧ a.Coprime q) then
          {α : ℝ | |α - (a : ℝ) / (q : ℝ) - (k : ℝ)| ≤
            (Taskf2cfa0aabd59ed15a902a34e_arcWidth A X : ℝ) / ((q : ℝ) * (X : ℝ))}
        else ∅) := by
    ext α
    simp only [Taskf2cfa0aabd59ed15a902a34e_majArcs, Set.mem_setOf_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨a, q, h1, h2, h3, h4, k, hk⟩
      exact ⟨a, q, k, by rw [if_pos ⟨h1, h2, h3, h4⟩]; exact hk⟩
    · rintro ⟨a, q, k, hk⟩
      by_cases h : (1 ≤ q ∧ q ≤ Taskf2cfa0aabd59ed15a902a34e_arcLevel A X ∧ a < q ∧ a.Coprime q)
      · rw [if_pos h] at hk
        exact ⟨a, q, h.1, h.2.1, h.2.2.1, h.2.2.2, k, hk⟩
      · rw [if_neg h] at hk
        exact False.elim (Set.notMem_empty α hk)
  rw [hset]
  refine MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun q =>
    MeasurableSet.iUnion fun k => ?_
  split_ifs
  · exact measurableSet_le (by fun_prop) measurable_const
  · exact MeasurableSet.empty

private theorem mf_twisted_re_pointwise (D m : ℕ) (β : ℝ) :
    (GoldbachEstermannKernel.twisted D m β).re =
      ‖GoldbachMajorArc.kernel D β‖ ^ 2 *
        Real.cos (2 * Real.pi * (((D : ℤ) - (m : ℤ) : ℤ) : ℝ) * β) := by
  rw [mf_twisted_eq]
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  unfold GoldbachMajorArc.phase
  rw [Complex.exp_ofReal_mul_I_re]
  ring_nf

set_option maxHeartbeats 2000000 in
private theorem mfl_hzcast (D m : ℕ) (hm : m ≤ 2 * D) :
    ((2 * D - m : ℕ) : ℤ) = 2 * (D : ℤ) - (m : ℤ) := by
  omega

private theorem mfl_cos (D m : ℕ) (hm : m ≤ 2 * D) (β : ℝ) :
    Real.cos (2 * Real.pi * (((D : ℤ) - (m : ℤ) : ℤ) : ℝ) * β) =
      Real.cos (2 * Real.pi * (((D : ℤ) - ((2 * D - m : ℕ) : ℤ) : ℤ) : ℝ) * β) := by
  have h1 : (((D : ℤ) - ((2 * D - m : ℕ) : ℤ) : ℤ) : ℝ) =
      (D : ℝ) - (2 * (D : ℝ) - (m : ℝ)) := by
    rw [mfl_hzcast D m hm]; push_cast; ring
  rw [h1]
  have h2 : 2 * Real.pi * ((D : ℝ) - (2 * (D : ℝ) - (m : ℝ))) * β =
      -(2 * Real.pi * (((D : ℤ) - (m : ℤ) : ℤ) : ℝ) * β) := by push_cast; ring
  rw [h2, Real.cos_neg]

private theorem mfl_pointwise (D m : ℕ) (hm : m ≤ 2 * D) (β : ℝ) :
    (GoldbachEstermannKernel.twisted D m β).re =
      (GoldbachEstermannKernel.twisted D (2 * D - m) β).re := by
  rw [mf_twisted_re_pointwise, mf_twisted_re_pointwise, mfl_cos D m hm β]

private theorem mfl_integral (D m : ℕ) (hm : m ≤ 2 * D) (w : ℝ) :
    (∫ β in -w..w, (GoldbachEstermannKernel.twisted D m β).re) =
      (∫ β in -w..w, (GoldbachEstermannKernel.twisted D (2 * D - m) β).re) := by
  have hfun : (fun β : ℝ => (GoldbachEstermannKernel.twisted D m β).re) =
      (fun β : ℝ => (GoldbachEstermannKernel.twisted D (2 * D - m) β).re) := by
    funext β; exact mfl_pointwise D m hm β
  rw [hfun]

private theorem mfl_re_abs (f : ℝ → ℂ) (hf : Continuous f) (w : ℝ) :
    (∫ β in -w..w, (f β).re) = (∫ β in -w..w, f β).re := by
  exact intervalIntegral.intervalIntegral_re (𝕜 := ℂ) (hf.intervalIntegrable _ _)

private theorem mfl_re (D n : ℕ) (w : ℝ) :
    (∫ β in -w..w, (GoldbachEstermannKernel.twisted D n β).re) =
      (∫ β in -w..w, GoldbachEstermannKernel.twisted D n β).re :=
  mfl_re_abs _ (mf_cont_twisted D n) w

private theorem mf_twisted_re_loss (D m : ℕ) (hm : m ≤ 2 * D) {w : ℝ} (hw0 : 0 ≤ w)
    (hw : w ≤ 1 / 2) :
    0 ≤ GoldbachMajorArc.kernelMass D w - (∫ β in -w..w,
        GoldbachEstermannKernel.twisted D m β).re ∧
    GoldbachMajorArc.kernelMass D w - (∫ β in -w..w,
        GoldbachEstermannKernel.twisted D m β).re ≤ |(D : ℝ) - (m : ℝ)| := by
  have hkm : GoldbachMajorArc.kernelMass D w =
      ∫ β in -w..w, ‖GoldbachMajorArc.kernel D β‖ ^ 2 := rfl
  have hstep : ∀ n : ℕ, n ≤ D →
      0 ≤ (∫ β in -w..w, ‖GoldbachMajorArc.kernel D β‖ ^ 2) -
        (∫ β in -w..w, (GoldbachEstermannKernel.twisted D n β).re) ∧
      (∫ β in -w..w, ‖GoldbachMajorArc.kernel D β‖ ^ 2) -
        (∫ β in -w..w, (GoldbachEstermannKernel.twisted D n β).re) ≤ (D : ℝ) - n := by
    intro n hn
    exact GoldbachEstermannKernel.loss_on_interval D n hn (a := -w) (b := w)
      (by linarith) (by linarith) hw
  by_cases h : m ≤ D
  · have h1 := hstep m h
    rw [mfl_re D m w] at h1
    rw [hkm]
    refine ⟨h1.1, h1.2.trans ?_⟩
    have hle : (m : ℝ) ≤ (D : ℝ) := by exact_mod_cast h
    rw [abs_of_nonneg (by linarith)]
  · have hD : D ≤ m := Nat.le_of_lt (Nat.lt_of_not_le h)
    have hn : 2 * D - m ≤ D := by omega
    have h2 := hstep (2 * D - m) hn
    rw [hkm, ← mfl_re D m w, mfl_integral D m hm w]
    refine ⟨h2.1, h2.2.trans ?_⟩
    have hle : (D : ℝ) ≤ (m : ℝ) := by exact_mod_cast hD
    rw [abs_of_nonpos (by linarith)]
    have h4 : ((2 * D - m : ℕ) : ℝ) = 2 * (D : ℝ) - (m : ℝ) := by
      rw [← Int.cast_natCast (2 * D - m), mfl_hzcast D m hm]; push_cast; ring
    rw [h4]
    linarith
/-- The per-arc approximation for the class-restricted central representation. -/
private theorem mf_arc_bound (q a b X y n q' a' m : ℕ) (β Esw Lq : ℝ) (Q1 N : ℕ)
    (hq : 0 < q) (hq'0 : 0 < q') (hca : a.Coprime q) (hcb : b.Coprime q)
    (hEsw0 : 0 ≤ Esw)
    (hH1 : 1 ≤ Taskf2cfa0aabd59ed15a902a34e_centralHi X y)
    (hLH : Taskf2cfa0aabd59ed15a902a34e_centralLo X y <
      Taskf2cfa0aabd59ed15a902a34e_centralHi X y)
    (hSWb : ∀ c ∈ Finset.range (Nat.lcm q q'), ∀ m' ≤
        Taskf2cfa0aabd59ed15a902a34e_centralHi X y + 1,
      |GoldbachMajorArc.classError m' (Nat.lcm q q') c| ≤ Esw)
    (hn' : (n : ℝ) = (m : ℝ) +
      2 * (((Taskf2cfa0aabd59ed15a902a34e_centralLo X y : ℕ) : ℝ) + 1))
    (hβ : |β| ≤ GoldbachBlockGeometry.width Q1 N q')
    (hH0prod : ((Taskf2cfa0aabd59ed15a902a34e_centralHi X y : ℕ) : ℝ) *
        Real.log ((Taskf2cfa0aabd59ed15a902a34e_centralHi X y : ℕ) : ℝ) ≤
        2 * (X : ℝ) * Lq) :
    ‖Taskf2cfa0aabd59ed15a902a34e_classSum q a X y
        (GoldbachBlockGeometry.center q' a' + β) *
      Taskf2cfa0aabd59ed15a902a34e_classSum q b X y
        (GoldbachBlockGeometry.center q' a' + β) *
      Taskf2cfa0aabd59ed15a902a34e_phase
        (-(n : ℝ) * (GoldbachBlockGeometry.center q' a' + β)) -
      (classMean q a q' a' * classMean q b q' a' *
        GoldbachMajorArc.phase (-(n : ℝ) * ((a' : ℝ) / (q' : ℝ)))) *
        GoldbachEstermannKernel.twisted
          (Taskf2cfa0aabd59ed15a902a34e_centralHi X y -
            Taskf2cfa0aabd59ed15a902a34e_centralLo X y - 1) m β‖ ≤
      2 * (Nat.lcm q q' : ℝ) * Esw * (1 + 2 * Real.pi *
          ((Taskf2cfa0aabd59ed15a902a34e_centralHi X y : ℕ) : ℝ) *
          GoldbachBlockGeometry.width Q1 N q') *
        (2 * (X : ℝ) * Lq + (Nat.lcm q q' : ℝ) *
          (((Taskf2cfa0aabd59ed15a902a34e_centralHi X y -
            Taskf2cfa0aabd59ed15a902a34e_centralLo X y - 1 : ℕ) : ℝ) + 1)) := by
  set L0 := Taskf2cfa0aabd59ed15a902a34e_centralLo X y
  set H0 := Taskf2cfa0aabd59ed15a902a34e_centralHi X y
  set D := H0 - L0 - 1
  let F : ℝ → ℂ := fun t => Taskf2cfa0aabd59ed15a902a34e_classSum q a X y t *
      Taskf2cfa0aabd59ed15a902a34e_classSum q b X y t *
      Taskf2cfa0aabd59ed15a902a34e_phase (-(n : ℝ) * t)
  let K : ℝ → ℂ := GoldbachEstermannKernel.twisted D m
  let C : ℕ → ℕ → ℂ := fun q' a' => classMean q a q' a' * classMean q b q' a' *
      GoldbachMajorArc.phase (-(n : ℝ) * ((a' : ℝ) / (q' : ℝ)))
  change ‖F (GoldbachBlockGeometry.center q' a' + β) - C q' a' * K β‖ ≤ _
  have ha1 := mf_arc_approx q a q' a' X y β Esw hq hq'0 hca hLH hEsw0
      (fun c hc m' hm' => hSWb c hc m' hm')
  have hb1 := mf_arc_approx q b q' a' X y β Esw hq hq'0 hcb hLH hEsw0
      (fun c hc m' hm' => hSWb c hc m' hm')
  have ha1' : ‖Taskf2cfa0aabd59ed15a902a34e_classSum q a X y
        (GoldbachBlockGeometry.center q' a' + β) -
        classMean q a q' a' * BulkCircle.U L0 D β‖ ≤
        2 * (Nat.lcm q q' : ℝ) * Esw *
          (1 + 2 * Real.pi * (H0 : ℝ) * |β|) := ha1
  have hb1' : ‖Taskf2cfa0aabd59ed15a902a34e_classSum q b X y
        (GoldbachBlockGeometry.center q' a' + β) -
        classMean q b q' a' * BulkCircle.U L0 D β‖ ≤
        2 * (Nat.lcm q q' : ℝ) * Esw *
          (1 + 2 * Real.pi * (H0 : ℝ) * |β|) := hb1
  set Sa := Taskf2cfa0aabd59ed15a902a34e_classSum q a X y
      (GoldbachBlockGeometry.center q' a' + β)
  set Sb := Taskf2cfa0aabd59ed15a902a34e_classSum q b X y
      (GoldbachBlockGeometry.center q' a' + β)
  set Ma := classMean q a q' a'
  set Mb := classMean q b q' a'
  set U := BulkCircle.U L0 D β
  have hph : GoldbachMajorArc.phase (((L0 : ℝ) + 1) * β) ^ 2 *
        GoldbachMajorArc.phase (-(n : ℝ) * (GoldbachBlockGeometry.center q' a' + β)) =
        GoldbachMajorArc.phase (-(n : ℝ) * ((a' : ℝ) / (q' : ℝ))) *
          GoldbachMajorArc.phase (-(m : ℝ) * β) := by
      calc
        _ = GoldbachMajorArc.phase (2 * (((L0 : ℝ) + 1) * β) +
            (-(n : ℝ) * (GoldbachBlockGeometry.center q' a' + β))) := by
          rw [sq, ← mf_phase_add, ← mf_phase_add]
          apply congrArg GoldbachMajorArc.phase
          ring
        _ = GoldbachMajorArc.phase (-(n : ℝ) * ((a' : ℝ) / (q' : ℝ)) +
            (-(m : ℝ) * β)) := by
          congr 1
          rw [hn']
          simp only [GoldbachBlockGeometry.center]
          ring
        _ = _ := mf_phase_add _ _
  have htw : GoldbachEstermannKernel.twisted D m β =
        GoldbachMajorArc.kernel D β ^ 2 * GoldbachMajorArc.phase (-(m : ℝ) * β) := rfl
  have hmodel : (Ma * U) * (Mb * U) * Taskf2cfa0aabd59ed15a902a34e_phase
        (-(n : ℝ) * (GoldbachBlockGeometry.center q' a' + β)) = C q' a' * K β := by
      dsimp [Ma, Mb, U, C, K]
      calc
        _ = classMean q a q' a' * classMean q b q' a' *
            (GoldbachMajorArc.kernel D β ^ 2 *
              (GoldbachMajorArc.phase (((L0 : ℝ) + 1) * β) ^ 2 *
                GoldbachMajorArc.phase
                  (-(n : ℝ) * (GoldbachBlockGeometry.center q' a' + β)))) := by
          simp only [BulkCircle.shifted_kernel, mf_task_phase, mul_pow]
          ring
        _ = classMean q a q' a' * classMean q b q' a' *
            (GoldbachMajorArc.kernel D β ^ 2 *
              (GoldbachMajorArc.phase (-(n : ℝ) * ((a' : ℝ) / (q' : ℝ))) *
                GoldbachMajorArc.phase (-(m : ℝ) * β))) := by
          rw [hph]
        _ = classMean q a q' a' * classMean q b q' a' *
              GoldbachMajorArc.phase (-(n : ℝ) * ((a' : ℝ) / (q' : ℝ))) *
              (GoldbachMajorArc.kernel D β ^ 2 *
                GoldbachMajorArc.phase (-(m : ℝ) * β)) := by ring
        _ = _ := by rw [htw]
  have hdecomp : F (GoldbachBlockGeometry.center q' a' + β) - C q' a' * K β =
        ((Sa - Ma * U) * Sb + (Ma * U) * (Sb - Mb * U)) *
        Taskf2cfa0aabd59ed15a902a34e_phase
          (-(n : ℝ) * (GoldbachBlockGeometry.center q' a' + β)) := by
      have hF : F (GoldbachBlockGeometry.center q' a' + β) = Sa * Sb *
          Taskf2cfa0aabd59ed15a902a34e_phase
            (-(n : ℝ) * (GoldbachBlockGeometry.center q' a' + β)) := rfl
      rw [hF, ← hmodel]
      ring
  have hMa : ‖Ma‖ ≤ (Nat.lcm q q' : ℝ) := mf_classMean_norm q a q' a' (by omega) hq'0
  have hMb : ‖Mb‖ ≤ (Nat.lcm q q' : ℝ) := mf_classMean_norm q b q' a' (by omega) hq'0
  have hU : ‖U‖ ≤ (D : ℝ) + 1 := by
      dsimp [U]
      rw [BulkCircle.shifted_kernel, norm_mul, mf_norm_phase, one_mul]
      exact BulkCircle.norm_kernel_le D β
  have hSa : ‖Sa‖ ≤ (H0 : ℝ) * Real.log (H0 : ℝ) :=
      mf_classSum_norm q a X y (GoldbachBlockGeometry.center q' a' + β) hH1
  have hSb : ‖Sb‖ ≤ (H0 : ℝ) * Real.log (H0 : ℝ) :=
      mf_classSum_norm q b X y (GoldbachBlockGeometry.center q' a' + β) hH1
  have hEβ : 2 * (Nat.lcm q q' : ℝ) * Esw * (1 + 2 * Real.pi * (H0 : ℝ) * |β|) ≤
        2 * (Nat.lcm q q' : ℝ) * Esw * (1 + 2 * Real.pi * (H0 : ℝ) *
          GoldbachBlockGeometry.width Q1 N q') := by
      have h2 : 2 * Real.pi * (H0 : ℝ) * |β| ≤
          2 * Real.pi * (H0 : ℝ) * GoldbachBlockGeometry.width Q1 N q' :=
        mul_le_mul_of_nonneg_left hβ (by positivity)
      have h3 : 1 + 2 * Real.pi * (H0 : ℝ) * |β| ≤
          1 + 2 * Real.pi * (H0 : ℝ) * GoldbachBlockGeometry.width Q1 N q' := by linarith
      exact mul_le_mul_of_nonneg_left h3 (by positivity)
  have hmain : ‖(Sa - Ma * U) * Sb + (Ma * U) * (Sb - Mb * U)‖ ≤
        2 * (Nat.lcm q q' : ℝ) * Esw * (1 + 2 * Real.pi * (H0 : ℝ) * |β|) *
          ((H0 : ℝ) * Real.log (H0 : ℝ)) +
        ((Nat.lcm q q' : ℝ) * ((D : ℝ) + 1)) *
          (2 * (Nat.lcm q q' : ℝ) * Esw *
            (1 + 2 * Real.pi * (H0 : ℝ) * |β|)) := by
      calc
        ‖(Sa - Ma * U) * Sb + (Ma * U) * (Sb - Mb * U)‖ ≤
            ‖(Sa - Ma * U) * Sb‖ + ‖(Ma * U) * (Sb - Mb * U)‖ := norm_add_le _ _
        _ = ‖Sa - Ma * U‖ * ‖Sb‖ + (‖Ma‖ * ‖U‖) * ‖Sb - Mb * U‖ := by
            rw [norm_mul, norm_mul, norm_mul]
        _ ≤ _ := by
          have h1 : ‖Sa - Ma * U‖ * ‖Sb‖ ≤
              (2 * (Nat.lcm q q' : ℝ) * Esw *
                (1 + 2 * Real.pi * (H0 : ℝ) * |β|)) * ((H0 : ℝ) * Real.log (H0 : ℝ)) :=
            mul_le_mul ha1' hSb (norm_nonneg _) (by positivity)
          have h2 : (‖Ma‖ * ‖U‖) * ‖Sb - Mb * U‖ ≤
              ((Nat.lcm q q' : ℝ) * ((D : ℝ) + 1)) *
                (2 * (Nat.lcm q q' : ℝ) * Esw *
                  (1 + 2 * Real.pi * (H0 : ℝ) * |β|)) := by
            have h3 : ‖Ma‖ * ‖U‖ ≤ (Nat.lcm q q' : ℝ) * ((D : ℝ) + 1) :=
              mul_le_mul hMa hU (norm_nonneg _) (by positivity)
            exact mul_le_mul h3 hb1' (norm_nonneg _) (by positivity)
          linarith
  rw [hdecomp, norm_mul, mf_norm_phase_task, mul_one]
  have hfinal : 2 * (Nat.lcm q q' : ℝ) * Esw * (1 + 2 * Real.pi * (H0 : ℝ) * |β|) *
        ((H0 : ℝ) * Real.log (H0 : ℝ)) +
        ((Nat.lcm q q' : ℝ) * ((D : ℝ) + 1)) *
          (2 * (Nat.lcm q q' : ℝ) * Esw *
            (1 + 2 * Real.pi * (H0 : ℝ) * |β|)) ≤
        2 * (Nat.lcm q q' : ℝ) * Esw * (1 + 2 * Real.pi * (H0 : ℝ) *
          GoldbachBlockGeometry.width Q1 N q') *
          (2 * (X : ℝ) * Lq + (Nat.lcm q q' : ℝ) * ((D : ℝ) + 1)) := by
      set E0 := 2 * (Nat.lcm q q' : ℝ) * Esw *
        (1 + 2 * Real.pi * (H0 : ℝ) * |β|)
      set E1 := 2 * (Nat.lcm q q' : ℝ) * Esw * (1 + 2 * Real.pi * (H0 : ℝ) *
        GoldbachBlockGeometry.width Q1 N q')
      have hE0 : E0 ≤ E1 := hEβ
      have hE0' : 0 ≤ E0 := by
        dsimp [E0]
        exact mul_nonneg (mul_nonneg (by norm_num) hEsw0)
          (add_nonneg (by norm_num) (mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg _))
            (abs_nonneg β)))
      have hE1' : 0 ≤ E1 := by
        dsimp [E1]
        exact mul_nonneg (mul_nonneg (by norm_num) hEsw0)
          (add_nonneg (by norm_num) (mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg _))
            (GoldbachBlockGeometry.width_nonneg N q')))
      have h1 : E0 * ((H0 : ℝ) * Real.log (H0 : ℝ)) ≤ E1 * (2 * (X : ℝ) * Lq) :=
        mul_le_mul hE0 hH0prod (by positivity) hE1'
      have h2 : ((Nat.lcm q q' : ℝ) * ((D : ℝ) + 1)) * E0 ≤
          ((Nat.lcm q q' : ℝ) * ((D : ℝ) + 1)) * E1 :=
        mul_le_mul_of_nonneg_left hE0 (by positivity)
      calc
        E0 * ((H0 : ℝ) * Real.log (H0 : ℝ)) +
            ((Nat.lcm q q' : ℝ) * ((D : ℝ) + 1)) * E0 ≤
          E1 * (2 * (X : ℝ) * Lq) + ((Nat.lcm q q' : ℝ) * ((D : ℝ) + 1)) * E1 :=
          by exact add_le_add h1 h2
        _ = E1 * (2 * (X : ℝ) * Lq + (Nat.lcm q q' : ℝ) * ((D : ℝ) + 1)) := by ring
  exact hmain.trans hfinal

end MajorFloorHelpers
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open Conjectures.Cuts.Taskf2cfa0aabd59ed15a902a34e_aux
open Finset MeasureTheory
open scoped ComplexConjugate
/-- The integral of a continuous nonnegative error over a symmetric arc. -/
private theorem mf_arcInt (Q1 N q' a' : ℕ) (F K : ℝ → ℂ) (C : ℂ) (c w : ℝ)
    (hw0 : 0 ≤ w) (hFcont : Continuous F) (hKcont : Continuous K)
    (hpt : ∀ β ∈ Set.Icc (-w) w,
      ‖F (GoldbachBlockGeometry.center q' a' + β) - C * K β‖ ≤ c) :
    (∫ β in -w..w, ‖F (GoldbachBlockGeometry.center q' a' + β) - C * K β‖) ≤ 2 * w * c := by
  have hcont : Continuous (fun β => ‖F (GoldbachBlockGeometry.center q' a' + β) - C * K β‖) :=
    ((hFcont.comp (continuous_const.add continuous_id)).sub
      (continuous_const.mul hKcont)).norm
  calc
    _ ≤ ∫ β in -w..w, c :=
      intervalIntegral.integral_mono_on (by linarith) (hcont.intervalIntegrable _ _)
        intervalIntegrable_const fun β hβ => hpt β hβ
    _ = 2 * w * c := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring

/-- The arc level and width are bounded by powers of `1 + log 2X`. -/

private theorem mf_arc_up (A X : ℕ) (Lq : ℝ) (hLq : Lq = 1 + Real.log (2 * (X : ℝ)))
    (hX1 : (1 : ℝ) ≤ X) :
    (Taskf2cfa0aabd59ed15a902a34e_arcLevel A X : ℝ) ≤ Lq ^ (100 * (A + 1)) ∧
      (Taskf2cfa0aabd59ed15a902a34e_arcWidth A X : ℝ) ≤ Lq ^ (200 * (A + 1)) := by
  have hX0 : (0 : ℝ) < X := by linarith
  have hlogX : 1 + Real.log (X : ℝ) ≤ Lq := by
    have h1 : Real.log (X : ℝ) ≤ Real.log (2 * (X : ℝ)) :=
      Real.log_le_log hX0 (by linarith)
    linarith
  have h0 : 0 ≤ 1 + Real.log (X : ℝ) := by linarith [Real.log_nonneg hX1]
  constructor
  · unfold Taskf2cfa0aabd59ed15a902a34e_arcLevel
    refine le_trans (Nat.floor_le (pow_nonneg h0 _)) ?_
    exact pow_le_pow_left₀ h0 hlogX (100 * (A + 1))
  · unfold Taskf2cfa0aabd59ed15a902a34e_arcWidth
    refine le_trans (Nat.floor_le (pow_nonneg h0 _)) ?_
    exact pow_le_pow_left₀ h0 hlogX (200 * (A + 1))

set_option maxRecDepth 4000 in
/-- The per-arc error of the class-restricted approximation, in terms of the arc parameters. -/
private theorem mf_Bbound (A : ℕ) (q q' X Q1 N H0 D : ℕ) (Lq Esw Csw Wd : ℝ)
    (hEsw : Esw = Csw * (X : ℝ) / Lq ^ (1200 * (A + 1)))
    (hq'1 : 1 ≤ q') (hX0 : (0 : ℝ) < X) (hX1 : (1 : ℝ) ≤ X) (hLq1 : 1 ≤ Lq)
    (hWd1 : 1 ≤ Wd) (hWd0 : 0 ≤ Wd) (hEsw0 : 0 ≤ Esw)
    (hwidth : GoldbachBlockGeometry.width Q1 N q' ≤ Wd / ((q' : ℝ) * (X : ℝ)))
    (hlcm : (Nat.lcm q q' : ℝ) ≤ Lq ^ (101 * (A + 1)))
    (hH0le : (H0 : ℝ) ≤ 2 * (X : ℝ)) (hDhi : (D : ℝ) ≤ 2 * (X : ℝ)) :
    2 * (Nat.lcm q q' : ℝ) * Esw * (1 + 2 * Real.pi * (H0 : ℝ) *
        GoldbachBlockGeometry.width Q1 N q') *
      (2 * (X : ℝ) * Lq + (Nat.lcm q q' : ℝ) * ((D : ℝ) + 1)) ≤
    170 * Csw * (X : ℝ) ^ 2 * Wd / Lq ^ (998 * (A + 1)) := by
  have hLq0 : (0 : ℝ) < Lq := by linarith
  have hq'0 : (0 : ℝ) < q' := by exact_mod_cast (by omega : 0 < q')
  have h1 : 1 + 2 * Real.pi * (H0 : ℝ) * GoldbachBlockGeometry.width Q1 N q' ≤
      17 * Wd := by
    have h2 : GoldbachBlockGeometry.width Q1 N q' ≤ Wd / ((q' : ℝ) * (X : ℝ)) := hwidth
    have h3 : Wd / ((q' : ℝ) * (X : ℝ)) ≤ Wd / (X : ℝ) := by
      have : (1 : ℝ) ≤ q' := by exact_mod_cast hq'1
      exact div_le_div_of_nonneg_left hWd0 hX0 (by nlinarith only [this])
    have h4 : 2 * Real.pi * (H0 : ℝ) * GoldbachBlockGeometry.width Q1 N q' ≤
        2 * Real.pi * (H0 : ℝ) * (Wd / (X : ℝ)) :=
      mul_le_mul_of_nonneg_left (h2.trans h3) (by positivity)
    have h5 : 2 * Real.pi * (H0 : ℝ) * (Wd / (X : ℝ)) ≤ 16 * Wd := by
      have hpi : Real.pi ≤ 4 := by linarith [Real.pi_lt_d2]
      have h6 : 2 * Real.pi * (H0 : ℝ) * (Wd / (X : ℝ)) =
          2 * Real.pi * ((H0 : ℝ) / (X : ℝ)) * Wd := by ring
      have h7 : (H0 : ℝ) / (X : ℝ) ≤ 2 := by
        rw [div_le_iff₀ hX0]; linarith
      have h8 : 2 * Real.pi * ((H0 : ℝ) / (X : ℝ)) ≤ 16 := by nlinarith only [hpi, h7, Real.pi_pos]
      rw [h6]
      exact mul_le_mul_of_nonneg_right h8 hWd0
    linarith
  have h2 : 2 * (X : ℝ) * Lq + (Nat.lcm q q' : ℝ) * ((D : ℝ) + 1) ≤
      5 * (X : ℝ) * Lq ^ (101 * (A + 1)) := by
    have h4 : (D : ℝ) + 1 ≤ 3 * (X : ℝ) := by linarith
    have h5 : 2 * (X : ℝ) * Lq ≤ 2 * (X : ℝ) * Lq ^ (101 * (A + 1)) := by
      have : Lq ≤ Lq ^ (101 * (A + 1)) := by
        calc
          Lq = Lq ^ (1 : ℕ) := (pow_one Lq).symm
          _ ≤ Lq ^ (101 * (A + 1)) := pow_le_pow_right₀ hLq1 (by omega)
      exact mul_le_mul_of_nonneg_left this (by positivity)
    have h6 : (Nat.lcm q q' : ℝ) * ((D : ℝ) + 1) ≤ 3 * (X : ℝ) * Lq ^ (101 * (A + 1)) := by
      calc _ ≤ Lq ^ (101 * (A + 1)) * (3 * (X : ℝ)) :=
            mul_le_mul hlcm h4 (by positivity) (pow_nonneg hLq0.le _)
        _ = 3 * (X : ℝ) * Lq ^ (101 * (A + 1)) := by ring
    linarith
  have h3 : 2 * (Nat.lcm q q' : ℝ) * Esw *
      (1 + 2 * Real.pi * (H0 : ℝ) * GoldbachBlockGeometry.width Q1 N q') *
      (2 * (X : ℝ) * Lq + (Nat.lcm q q' : ℝ) * ((D : ℝ) + 1)) ≤
      2 * Lq ^ (101 * (A + 1)) * Esw * (17 * Wd) *
        (5 * (X : ℝ) * Lq ^ (101 * (A + 1))) := by
    have h4 : 2 * (Nat.lcm q q' : ℝ) * Esw ≤ 2 * Lq ^ (101 * (A + 1)) * Esw :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlcm (by norm_num)) hEsw0
    have hA : 2 * (Nat.lcm q q' : ℝ) * Esw *
        (1 + 2 * Real.pi * (H0 : ℝ) * GoldbachBlockGeometry.width Q1 N q') ≤
        2 * Lq ^ (101 * (A + 1)) * Esw * (17 * Wd) :=
      mul_le_mul h4 h1
        (add_nonneg (by norm_num) (mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg _))
          (GoldbachBlockGeometry.width_nonneg N q')))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hLq0.le _)) hEsw0)
    exact mul_le_mul hA h2 (by positivity)
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hLq0.le _)) hEsw0) (by positivity))
  have h4 : 2 * Lq ^ (101 * (A + 1)) * Esw * (17 * Wd) *
      (5 * (X : ℝ) * Lq ^ (101 * (A + 1))) =
      170 * Csw * (X : ℝ) ^ 2 * Wd * Lq ^ (202 * (A + 1)) / Lq ^ (1200 * (A + 1)) := by
    have hLqne : Lq ^ (1200 * (A + 1)) ≠ 0 := pow_ne_zero _ hLq0.ne'
    have hLqne2 : Lq ^ (998 * (A + 1)) ≠ 0 := pow_ne_zero _ hLq0.ne'
    rw [hEsw]
    field_simp
    ring
  have h5 : Lq ^ (1200 * (A + 1)) = Lq ^ (998 * (A + 1)) * Lq ^ (202 * (A + 1)) := by
    rw [← pow_add, show 998 * (A + 1) + 202 * (A + 1) = 1200 * (A + 1) by omega]
  have h6 : 170 * Csw * (X : ℝ) ^ 2 * Wd * Lq ^ (202 * (A + 1)) /
      Lq ^ (1200 * (A + 1)) = 170 * Csw * (X : ℝ) ^ 2 * Wd / Lq ^ (998 * (A + 1)) := by
    rw [h5]
    field_simp
  linarith

/-- Nonnegativity of the per-arc error bound. -/
private theorem mf_arcb_nonneg (lcmq H0 D X Lq Esw w : ℝ) (h1 : 0 ≤ lcmq) (h2 : 0 ≤ Esw)
    (h3 : 0 ≤ H0) (h4 : 0 ≤ D) (h5 : 0 ≤ X) (h6 : 0 ≤ Lq) (h7 : 0 ≤ w) :
    0 ≤ 2 * lcmq * Esw * (1 + 2 * Real.pi * H0 * w) *
      (2 * X * Lq + lcmq * (D + 1)) := by
  have h8 : 0 ≤ 1 + 2 * Real.pi * H0 * w :=
    (add_nonneg (by norm_num) (mul_nonneg (mul_nonneg (by positivity) h3) h7))
  have h9 : 0 ≤ 2 * X * Lq + lcmq * (D + 1) :=
    (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) h5) h6) (mul_nonneg h1 (by linarith)))
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) h1) h2) h8) h9

/-- A double sum over the arc denominators and numerators, with a per-term bound. -/
private theorem mf_sum_arc (Q1 : ℕ) (Wd X B : ℝ) (g : ℕ → ℕ → ℝ)
    (hX0 : 0 < X) (hWd0 : 0 ≤ Wd) (hB0 : 0 ≤ B)
    (hg : ∀ q' ∈ Finset.Icc 1 Q1, ∀ a' ∈ Finset.range (q' + 1),
      g q' a' ≤ 2 * Wd / ((q' : ℝ) * X) * B) :
    (∑ q' ∈ Finset.Icc 1 Q1, ∑ a' ∈ Finset.range (q' + 1), g q' a') ≤
      4 * (Q1 : ℝ) * (Wd / X) * B := by
  have hterm : ∀ q' ∈ Finset.Icc 1 Q1,
      ((q' : ℝ) + 1) * ((2 * Wd / ((q' : ℝ) * X)) * B) ≤ 4 * (Wd / X) * B := by
    intro q' hq'
    have hq'1 : (1 : ℝ) ≤ q' := by exact_mod_cast (Finset.mem_Icc.mp hq').1
    have hq'0 : (0 : ℝ) < q' := by linarith
    have hkey : ((q' : ℝ) + 1) * (2 * (Wd / ((q' : ℝ) * X))) ≤ 4 * (Wd / X) := by
      have h5 : ((q' : ℝ) + 1) ≤ 2 * (q' : ℝ) := by linarith
      calc
        ((q' : ℝ) + 1) * (2 * (Wd / ((q' : ℝ) * X))) =
            2 * (((q' : ℝ) + 1) * (Wd / ((q' : ℝ) * X))) := by ring
        _ ≤ 2 * ((2 * (q' : ℝ)) * (Wd / ((q' : ℝ) * X))) := by
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right h5 (by positivity)) (by norm_num)
        _ = 4 * (Wd / X) := by
            have h6 : (q' : ℝ) * (Wd / ((q' : ℝ) * X)) = Wd / X := by field_simp
            linarith
    calc
      ((q' : ℝ) + 1) * ((2 * Wd / ((q' : ℝ) * X)) * B) =
          (((q' : ℝ) + 1) * (2 * (Wd / ((q' : ℝ) * X)))) * B := by ring
      _ ≤ (4 * (Wd / X)) * B := mul_le_mul_of_nonneg_right hkey hB0
  calc
    (∑ q' ∈ Finset.Icc 1 Q1, ∑ a' ∈ Finset.range (q' + 1), g q' a') ≤
        ∑ q' ∈ Finset.Icc 1 Q1, ∑ a' ∈ Finset.range (q' + 1),
          ((2 * Wd / ((q' : ℝ) * X)) * B) :=
      Finset.sum_le_sum fun q' hq' => Finset.sum_le_sum fun a' ha' => hg q' hq' a' ha'
    _ = ∑ q' ∈ Finset.Icc 1 Q1,
        (((Finset.range (q' + 1)).card : ℝ) * ((2 * Wd / ((q' : ℝ) * X)) * B)) := by
      refine Finset.sum_congr rfl fun q' hq' => ?_
      rw [Finset.sum_const, nsmul_eq_mul]
    _ = ∑ q' ∈ Finset.Icc 1 Q1,
        (((q' : ℝ) + 1) * ((2 * Wd / ((q' : ℝ) * X)) * B)) := by
      refine Finset.sum_congr rfl fun q' hq' => ?_
      have hcard : ((Finset.range (q' + 1)).card : ℝ) = (q' : ℝ) + 1 := by simp
      rw [hcard]
    _ ≤ ∑ _q' ∈ Finset.Icc 1 Q1, (4 * (Wd / X) * B) :=
      Finset.sum_le_sum fun q' hq' => hterm q' hq'
    _ = ((Finset.Icc 1 Q1).card : ℝ) * (4 * (Wd / X) * B) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ = (Q1 : ℝ) * (4 * (Wd / X) * B) := by simp
    _ = 4 * (Q1 : ℝ) * (Wd / X) * B := by ring

/-- Rescaling of the summed arc error. -/
private theorem mf_err_scale (A : ℕ) (X Q1 : ℕ) (Csw Lq Wd : ℝ) (hLq0 : 0 < Lq) :
    4 * (Q1 : ℝ) * (Wd / (X : ℝ)) *
        (170 * Csw * (X : ℝ) ^ 2 * Wd / Lq ^ (998 * (A + 1))) =
      680 * Csw * (X : ℝ) * Wd ^ 2 * (Q1 : ℝ) / Lq ^ (998 * (A + 1)) := by
  field_simp
  ring

/-- The summed arc error is `X / (4000 (1 + log 2X)^A)`. -/
private theorem mf_err_final (A X Q1 : ℕ) (Csw Lq Wd : ℝ)
    (hLq1 : 1 ≤ Lq) (hLqB : 3200000 * Csw ≤ Lq) (hCsw : 0 ≤ Csw) (hX0 : 0 ≤ (X : ℝ))
    (hWQ : Wd ^ 2 * (Q1 : ℝ) ≤ Lq ^ (500 * (A + 1))) :
    680 * Csw * (X : ℝ) * Wd ^ 2 * (Q1 : ℝ) / Lq ^ (998 * (A + 1)) ≤
      (X : ℝ) / (4000 * Lq ^ A) := by
  have hLq0 : (0 : ℝ) < Lq := by linarith
  have h1 : 680 * Csw * (X : ℝ) * Wd ^ 2 * (Q1 : ℝ) / Lq ^ (998 * (A + 1)) ≤
      680 * Csw * (X : ℝ) * Lq ^ (500 * (A + 1)) / Lq ^ (998 * (A + 1)) := by
    have hC : 0 ≤ 680 * Csw * (X : ℝ) := mul_nonneg (mul_nonneg (by norm_num) hCsw) hX0
    have h2 : 680 * Csw * (X : ℝ) * Wd ^ 2 * (Q1 : ℝ) ≤
        680 * Csw * (X : ℝ) * Lq ^ (500 * (A + 1)) := by
      calc
        680 * Csw * (X : ℝ) * Wd ^ 2 * (Q1 : ℝ) =
            (Wd ^ 2 * (Q1 : ℝ)) * (680 * Csw * (X : ℝ)) := by ring
        _ ≤ Lq ^ (500 * (A + 1)) * (680 * Csw * (X : ℝ)) := by
          have hstep : (Wd ^ 2 * (Q1 : ℝ)) * (680 * Csw * (X : ℝ)) ≤
              Lq ^ (500 * (A + 1)) * (680 * Csw * (X : ℝ)) :=
            by nlinarith only [hWQ, hC]
          exact hstep
        _ = 680 * Csw * (X : ℝ) * Lq ^ (500 * (A + 1)) := by ring
    exact div_le_div_of_nonneg_right h2 (pow_nonneg hLq0.le _)
  have h3 : 680 * Csw * (X : ℝ) * Lq ^ (500 * (A + 1)) / Lq ^ (998 * (A + 1)) =
      680 * Csw * (X : ℝ) / Lq ^ (498 * (A + 1)) := by
    have h4 : Lq ^ (998 * (A + 1)) = Lq ^ (498 * (A + 1)) * Lq ^ (500 * (A + 1)) := by
      rw [← pow_add, show 498 * (A + 1) + 500 * (A + 1) = 998 * (A + 1) by omega]
    have hne : Lq ^ (498 * (A + 1)) ≠ 0 := pow_ne_zero _ hLq0.ne'
    rw [h4]
    field_simp <;> ring
  have h5 : Lq ^ (498 * (A + 1)) = Lq ^ A * Lq ^ (497 * A + 498) := by
    rw [← pow_add, show A + (497 * A + 498) = 498 * (A + 1) by omega]
  have h6 : 3200000 * Csw ≤ Lq ^ (497 * A + 498) := by
    have h7 : Lq ≤ Lq ^ (497 * A + 498) := by
      calc
        Lq = Lq ^ (1 : ℕ) := (pow_one Lq).symm
        _ ≤ Lq ^ (497 * A + 498) := pow_le_pow_right₀ hLq1 (by omega)
    linarith
  have h8 : 680 * Csw * (X : ℝ) / Lq ^ (498 * (A + 1)) ≤ (X : ℝ) / (4000 * Lq ^ A) := by
    have hmon : 0 ≤ Csw * (X : ℝ) * Lq ^ A := mul_nonneg (mul_nonneg hCsw hX0) (pow_nonneg hLq0.le _)
    refine (div_le_div_iff₀ (pow_pos hLq0 _) (mul_pos (by norm_num) (pow_pos hLq0 _))).mpr ?_
    calc
      680 * Csw * (X : ℝ) * (4000 * Lq ^ A) = 2720000 * (Csw * (X : ℝ) * Lq ^ A) := by ring
      _ ≤ 3200000 * (Csw * (X : ℝ) * Lq ^ A) := by nlinarith only [hmon]
      _ = (X : ℝ) * Lq ^ A * (3200000 * Csw) := by ring
      _ ≤ (X : ℝ) * Lq ^ A * Lq ^ (497 * A + 498) :=
        mul_le_mul_of_nonneg_left h6 (mul_nonneg hX0 (pow_nonneg hLq0.le _))
      _ = (X : ℝ) * (Lq ^ A * Lq ^ (497 * A + 498)) := by ring
      _ = (X : ℝ) * Lq ^ (498 * (A + 1)) := by rw [h5]
  linarith

/-- `C 1 0 = C 1 1`. -/
private theorem mf_C10 (q a b n : ℕ) :
    classMean q a 1 0 * classMean q b 1 0 *
        GoldbachMajorArc.phase (-(n : ℝ) * (((0 : ℕ) : ℝ) / ((1 : ℕ) : ℝ))) =
      classMean q a 1 1 * classMean q b 1 1 *
        GoldbachMajorArc.phase (-(n : ℝ) * (((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ))) := by
  have hcm (c : ℕ) : classMean q c 1 0 = classMean q c 1 1 := by
    unfold classMean
    have hsum : (∑ r ∈ (Finset.range (Nat.lcm q 1)).filter
        (fun r => r % q = c ∧ r.Coprime 1),
        GoldbachMajorArc.phase ((r : ℝ) * (((0 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)))) =
        (∑ r ∈ (Finset.range (Nat.lcm q 1)).filter
        (fun r => r % q = c ∧ r.Coprime 1),
        GoldbachMajorArc.phase ((r : ℝ) * (((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)))) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      have h0 : ((0 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) = 0 := by norm_num
      have h1 : ((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) = 1 := by norm_num
      have e0 : ((r : ℝ) * (((0 : ℕ) : ℝ) / ((1 : ℕ) : ℝ))) = 0 := by norm_num
      have e1 : ((r : ℝ) * (((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ))) = (r : ℝ) := by norm_num
      rw [e0, e1]
      have hz : GoldbachMajorArc.phase (0 : ℝ) = 1 := by simpa using mf_phase_nat 0
      rw [hz, mf_phase_nat r]
    rw [hsum]
  have h0 : ((0 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) = 0 := by norm_num
  have h1 : ((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) = 1 := by norm_num
  have hph0 : GoldbachMajorArc.phase 0 = 1 := mf_phase_nat 0
  have hph1 : GoldbachMajorArc.phase (-(n : ℝ)) = 1 := by
    have h2 := mf_phase_int (-(n : ℤ))
    push_cast at h2
    exact h2
  rw [hcm a, hcm b, h0, h1, mul_zero, mul_one, hph0, hph1]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
/-- The gap between the major arcs and the block arcs is small. -/
private theorem mf_corBd (A X Wd : ℕ) (Lq : ℝ) (hLq1 : 1 ≤ Lq) (hLqB : 6912 ≤ Lq)
    (hWdup : (Wd : ℝ) ≤ Lq ^ (200 * (A + 1)))
    (hpol' : Lq ^ (600 * (A + 1) + 10) ≤ (X : ℝ) ^ (1 / 2 : ℝ)) (hX0 : (0 : ℝ) < X) :
    4 * (X : ℝ) ^ 2 * Lq ^ 2 * (4 * (Wd : ℝ) ^ 2 / (X : ℝ) ^ 2) ≤
      (X : ℝ) / (4000 * Lq ^ A) := by
  have h1 : 4 * (X : ℝ) ^ 2 * Lq ^ 2 * (4 * (Wd : ℝ) ^ 2 / (X : ℝ) ^ 2) =
      16 * (Wd : ℝ) ^ 2 * Lq ^ 2 := by
    field_simp <;> ring
  have h2 : (Wd : ℝ) ^ 2 ≤ Lq ^ (400 * (A + 1)) := by
    calc
      _ ≤ (Lq ^ (200 * (A + 1))) ^ 2 := pow_le_pow_left₀ (by positivity) hWdup 2
      _ = _ := by rw [← pow_mul, show 200 * (A + 1) * 2 = 400 * (A + 1) by omega]
  have h3 : 16 * (Wd : ℝ) ^ 2 * Lq ^ 2 ≤ Lq ^ (400 * (A + 1) + 3) := by
    have h4 : 16 * (Wd : ℝ) ^ 2 * Lq ^ 2 ≤ 16 * Lq ^ (400 * (A + 1)) * Lq ^ 2 := by
      have : (Wd : ℝ) ^ 2 * Lq ^ 2 ≤ Lq ^ (400 * (A + 1)) * Lq ^ 2 :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
      linarith
    have h5 : (16 : ℝ) ≤ Lq := by linarith
    calc
      16 * (Wd : ℝ) ^ 2 * Lq ^ 2 ≤ 16 * Lq ^ (400 * (A + 1)) * Lq ^ 2 := h4
      _ = 16 * Lq ^ (400 * (A + 1) + 2) := by rw [mul_assoc, ← pow_add]
      _ ≤ Lq * Lq ^ (400 * (A + 1) + 2) :=
        mul_le_mul_of_nonneg_right h5 (by positivity)
      _ = Lq ^ (400 * (A + 1) + 3) := by
        rw [show 400 * (A + 1) + 3 = (400 * (A + 1) + 2) + 1 by ring, pow_succ]
        ring
  have h6 : 16 * (Wd : ℝ) ^ 2 * Lq ^ 2 ≤ (X : ℝ) ^ (1 / 2 : ℝ) :=
    le_trans h3 (le_trans (pow_le_pow_right₀ hLq1 (by omega)) hpol')
  have h7 : 4000 * Lq ^ A ≤ (X : ℝ) ^ (1 / 2 : ℝ) := by
    calc
      4000 * Lq ^ A ≤ Lq * Lq ^ A :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = Lq ^ (A + 1) := by
        rw [pow_succ]
        ring
      _ ≤ Lq ^ (600 * (A + 1) + 10) := pow_le_pow_right₀ hLq1 (by omega)
      _ ≤ (X : ℝ) ^ (1 / 2 : ℝ) := hpol'
  have h8 : (16 * (Wd : ℝ) ^ 2 * Lq ^ 2) * (4000 * Lq ^ A) ≤ (X : ℝ) := by
    have h9 := mul_le_mul h6 h7 (by positivity) (by positivity)
    have h10 : (X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) = (X : ℝ) := by
      rw [← Real.rpow_add hX0, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
    linarith
  rw [h1, le_div_iff₀ (by positivity)]
  linarith

/-- The main term is at least `X / (432 (1 + log 2X)^A)`. -/
private theorem mf_mainfinal (A q X D : ℕ) (Lq : ℝ) (hq : 1 ≤ q) (hqA : (q : ℝ) ≤ Lq ^ A)
    (hDlo : (X : ℝ) / 6 ≤ (D : ℝ)) :
    (X : ℝ) / (432 * Lq ^ A) ≤ (q : ℝ) * (D : ℝ) / (72 * (q.totient : ℝ) ^ 2) := by
  have hφ : (1 : ℝ) ≤ (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hφle : (q.totient : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.totient_le q
  have h1 : (q : ℝ) * (D : ℝ) / (72 * (q.totient : ℝ) ^ 2) ≥
      (q : ℝ) * ((X : ℝ) / 6) / (72 * (q.totient : ℝ) ^ 2) := by
    have h2 : (q : ℝ) * (D : ℝ) ≥ (q : ℝ) * ((X : ℝ) / 6) :=
      mul_le_mul_of_nonneg_left hDlo (by positivity)
    exact div_le_div_of_nonneg_right h2 (by positivity)
  have h2 : (q : ℝ) * ((X : ℝ) / 6) / (72 * (q.totient : ℝ) ^ 2) =
      (X : ℝ) * (q : ℝ) / (432 * (q.totient : ℝ) ^ 2) := by ring
  have h3 : (X : ℝ) * (q : ℝ) / (432 * (q.totient : ℝ) ^ 2) ≥
      (X : ℝ) / (432 * (q.totient : ℝ)) := by
    have h4 : (X : ℝ) * (q : ℝ) / (432 * (q.totient : ℝ) ^ 2) =
        ((X : ℝ) / (432 * (q.totient : ℝ))) * ((q : ℝ) / (q.totient : ℝ)) := by
      field_simp
    rw [h4, mul_comm]
    have h5 : (1 : ℝ) ≤ (q : ℝ) / (q.totient : ℝ) := (one_le_div (by positivity)).mpr hφle
    exact le_mul_of_one_le_left
      (div_nonneg (Nat.cast_nonneg X)
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 432) (Nat.cast_nonneg (q.totient)))) h5
  have h4 : (X : ℝ) / (432 * (q.totient : ℝ)) ≥ (X : ℝ) / (432 * Lq ^ A) := by
    refine div_le_div_of_nonneg_left (Nat.cast_nonneg X)
      (mul_pos (by norm_num) (by linarith)) ?_
    nlinarith only [hφle, hqA]
  linarith

/-- The loss term `q X / (864 φ(q)^2)` is at least `X / (864 (1 + log 2X)^A)`. -/
private theorem mf_loss2 (A q X : ℕ) (Lq : ℝ) (hq : 1 ≤ q) (hqA : (q : ℝ) ≤ Lq ^ A) :
    (X : ℝ) / (864 * Lq ^ A) ≤ (q : ℝ) * (X : ℝ) / (864 * (q.totient : ℝ) ^ 2) := by
  have hφle : (q.totient : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.totient_le q
  have hφ : (1 : ℝ) ≤ (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hX0 : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  have hLqA : (1 : ℝ) ≤ Lq ^ A := le_trans (by exact_mod_cast hq) hqA
  have hφ2 : (q.totient : ℝ) ^ 2 ≤ (q : ℝ) * Lq ^ A := by nlinarith only [hφle, hqA, hq0, hφ]
  have hφpos : (0 : ℝ) < (q.totient : ℝ) ^ 2 := by positivity
  have hφne : (q.totient : ℝ) ^ 2 ≠ 0 := hφpos.ne'
  have hLqAne : Lq ^ A ≠ 0 := by linarith
  have h1 : (1 : ℝ) ≤ (q : ℝ) * Lq ^ A / (q.totient : ℝ) ^ 2 :=
    (one_le_div hφpos).mpr hφ2
  calc
    (X : ℝ) / (864 * Lq ^ A) ≤
        ((q : ℝ) * Lq ^ A / (q.totient : ℝ) ^ 2) * ((X : ℝ) / (864 * Lq ^ A)) :=
      le_mul_of_one_le_left
        (div_nonneg hX0 (by linarith : (0 : ℝ) ≤ 864 * Lq ^ A)) h1
    _ = (X : ℝ) / (864 * Lq ^ A) * ((q : ℝ) * Lq ^ A / (q.totient : ℝ) ^ 2) := by ring
    _ = (q : ℝ) * (X : ℝ) / (864 * (q.totient : ℝ) ^ 2) := by
      field_simp <;> ring

set_option maxHeartbeats 2000000 in
/-- The final assembly of the major-arc floor. -/
private theorem mf_assemble (A X y q a b n N Q1 D m : ℕ) (Lq : ℝ) (F K : ℝ → ℂ)
    (T : ℕ → ℂ) (Kw : ℕ → ℝ) (E1 E2 : ℝ) (hLq0 : 0 < Lq)
    (hminor : Taskf2cfa0aabd59ed15a902a34e_minorCoeff A X y q a b n =
      -(∫ t in (0 : ℝ)..1, (Taskf2cfa0aabd59ed15a902a34e_majArcs A X).indicator F t))
    (hme : ‖GoldbachBlockGeometry.majorContribution Q1 N F -
        (∑ q' ∈ Finset.Icc 1 Q1, T q' *
          ∫ β in -(GoldbachBlockGeometry.width Q1 N q')..(GoldbachBlockGeometry.width Q1 N q'),
            K β)‖ ≤ E1)
    (hcor : ‖(∫ t in (0 : ℝ)..1, (Taskf2cfa0aabd59ed15a902a34e_majArcs A X).indicator F t) -
        GoldbachBlockGeometry.majorContribution Q1 N F‖ ≤ E2)
    (hS : (∑ q' ∈ Finset.Icc 1 Q1, T q' *
        ∫ β in -(GoldbachBlockGeometry.width Q1 N q')..(GoldbachBlockGeometry.width Q1 N q'),
          K β).re =
      ∑ q' ∈ Finset.Icc 1 Q1, (T q').re *
        (∫ β in -(GoldbachBlockGeometry.width Q1 N q')..(GoldbachBlockGeometry.width Q1 N q'),
          K β).re)
    (hmainlo : (q : ℝ) * (D : ℝ) / (72 * (q.totient : ℝ) ^ 2) ≤
      ∑ q' ∈ Finset.Icc 1 Q1, (T q').re * Kw q')
    (hdiff : (∑ q' ∈ Finset.Icc 1 Q1, (T q').re * Kw q') -
        (∑ q' ∈ Finset.Icc 1 Q1, (T q').re *
          (∫ β in -(GoldbachBlockGeometry.width Q1 N q')..(GoldbachBlockGeometry.width Q1 N q'),
            K β).re) ≤ |(D : ℝ) - (m : ℝ)| * (∑ q' ∈ Finset.Icc 1 Q1, |(T q').re|))
    (hloss : |(D : ℝ) - (m : ℝ)| * (∑ q' ∈ Finset.Icc 1 Q1, |(T q').re|) ≤
      (q : ℝ) * (X : ℝ) / (864 * (q.totient : ℝ) ^ 2))
    (hE1 : E1 ≤ (X : ℝ) / (4000 * Lq ^ A))
    (hE2 : E2 ≤ (X : ℝ) / (4000 * Lq ^ A))
    (hmainD : (q : ℝ) * (X : ℝ) / (432 * (q.totient : ℝ) ^ 2) ≤
      (q : ℝ) * (D : ℝ) / (72 * (q.totient : ℝ) ^ 2))
    (hloss2 : (X : ℝ) / (864 * Lq ^ A) ≤ (q : ℝ) * (X : ℝ) / (864 * (q.totient : ℝ) ^ 2)) :
    ‖Taskf2cfa0aabd59ed15a902a34e_minorCoeff A X y q a b n‖ ≥ (X : ℝ) / (2000 * Lq ^ A) := by
  have hB1 : (GoldbachBlockGeometry.majorContribution Q1 N F).re ≥
      (∑ q' ∈ Finset.Icc 1 Q1, T q' *
        ∫ β in -(GoldbachBlockGeometry.width Q1 N q')..(GoldbachBlockGeometry.width Q1 N q'),
          K β).re - E1 := by
    have h2 : (GoldbachBlockGeometry.majorContribution Q1 N F -
        (∑ q' ∈ Finset.Icc 1 Q1, T q' *
          ∫ β in -(GoldbachBlockGeometry.width Q1 N q')..(GoldbachBlockGeometry.width Q1 N q'),
            K β)).re ≥ -E1 := by
      have h3 := Complex.re_le_norm (-(GoldbachBlockGeometry.majorContribution Q1 N F -
        (∑ q' ∈ Finset.Icc 1 Q1, T q' *
          ∫ β in -(GoldbachBlockGeometry.width Q1 N q')..(GoldbachBlockGeometry.width Q1 N q'),
            K β)))
      rw [Complex.neg_re, norm_neg] at h3
      linarith
    have h4 : (GoldbachBlockGeometry.majorContribution Q1 N F).re =
        (∑ q' ∈ Finset.Icc 1 Q1, T q' *
          ∫ β in -(GoldbachBlockGeometry.width Q1 N q')..(GoldbachBlockGeometry.width Q1 N q'),
            K β).re +
        (GoldbachBlockGeometry.majorContribution Q1 N F -
          (∑ q' ∈ Finset.Icc 1 Q1, T q' *
            ∫ β in -(GoldbachBlockGeometry.width Q1 N q')..(GoldbachBlockGeometry.width Q1 N q'),
              K β)).re := by
      have h5 : GoldbachBlockGeometry.majorContribution Q1 N F =
          (∑ q' ∈ Finset.Icc 1 Q1, T q' *
            ∫ β in -(GoldbachBlockGeometry.width Q1 N q')..(GoldbachBlockGeometry.width Q1 N q'),
              K β) +
          (GoldbachBlockGeometry.majorContribution Q1 N F -
            (∑ q' ∈ Finset.Icc 1 Q1, T q' *
              ∫ β in -(GoldbachBlockGeometry.width Q1 N q')..(GoldbachBlockGeometry.width Q1 N q'),
                K β)) := by ring
      calc
        (GoldbachBlockGeometry.majorContribution Q1 N F).re =
            ((∑ q' ∈ Finset.Icc 1 Q1, T q' *
              ∫ β in -(GoldbachBlockGeometry.width Q1 N q')..(GoldbachBlockGeometry.width Q1 N q'),
                K β) +
            (GoldbachBlockGeometry.majorContribution Q1 N F -
              (∑ q' ∈ Finset.Icc 1 Q1, T q' *
                ∫ β in -(GoldbachBlockGeometry.width Q1 N q')..(GoldbachBlockGeometry.width Q1 N q'),
                  K β))).re := by conv_lhs => rw [h5]
        _ = (∑ q' ∈ Finset.Icc 1 Q1, T q' *
              ∫ β in -(GoldbachBlockGeometry.width Q1 N q')..(GoldbachBlockGeometry.width Q1 N q'),
                K β).re +
            (GoldbachBlockGeometry.majorContribution Q1 N F -
              (∑ q' ∈ Finset.Icc 1 Q1, T q' *
                ∫ β in -(GoldbachBlockGeometry.width Q1 N q')..(GoldbachBlockGeometry.width Q1 N q'),
                  K β)).re := Complex.add_re _ _
    linarith
  have hIre : (∫ t in (0 : ℝ)..1, (Taskf2cfa0aabd59ed15a902a34e_majArcs A X).indicator F t).re ≥
      (GoldbachBlockGeometry.majorContribution Q1 N F).re - E2 := by
    have h2 : ((∫ t in (0 : ℝ)..1, (Taskf2cfa0aabd59ed15a902a34e_majArcs A X).indicator F t) -
        GoldbachBlockGeometry.majorContribution Q1 N F).re ≥ -E2 := by
      have h3 := Complex.re_le_norm
        (-((∫ t in (0 : ℝ)..1, (Taskf2cfa0aabd59ed15a902a34e_majArcs A X).indicator F t) -
          GoldbachBlockGeometry.majorContribution Q1 N F))
      rw [Complex.neg_re, norm_neg] at h3
      linarith
    have h4 : (∫ t in (0 : ℝ)..1, (Taskf2cfa0aabd59ed15a902a34e_majArcs A X).indicator F t).re =
        (GoldbachBlockGeometry.majorContribution Q1 N F).re +
        ((∫ t in (0 : ℝ)..1, (Taskf2cfa0aabd59ed15a902a34e_majArcs A X).indicator F t) -
          GoldbachBlockGeometry.majorContribution Q1 N F).re := by
      have h5 : (∫ t in (0 : ℝ)..1, (Taskf2cfa0aabd59ed15a902a34e_majArcs A X).indicator F t) =
          GoldbachBlockGeometry.majorContribution Q1 N F +
          ((∫ t in (0 : ℝ)..1, (Taskf2cfa0aabd59ed15a902a34e_majArcs A X).indicator F t) -
            GoldbachBlockGeometry.majorContribution Q1 N F) := by ring
      calc
        (∫ t in (0 : ℝ)..1, (Taskf2cfa0aabd59ed15a902a34e_majArcs A X).indicator F t).re =
            (GoldbachBlockGeometry.majorContribution Q1 N F +
            ((∫ t in (0 : ℝ)..1, (Taskf2cfa0aabd59ed15a902a34e_majArcs A X).indicator F t) -
              GoldbachBlockGeometry.majorContribution Q1 N F)).re := by conv_lhs => rw [h5]
        _ = (GoldbachBlockGeometry.majorContribution Q1 N F).re +
            ((∫ t in (0 : ℝ)..1, (Taskf2cfa0aabd59ed15a902a34e_majArcs A X).indicator F t) -
              GoldbachBlockGeometry.majorContribution Q1 N F).re := Complex.add_re _ _
    linarith
  have h1 := Complex.re_le_norm (∫ t in (0 : ℝ)..1,
    (Taskf2cfa0aabd59ed15a902a34e_majArcs A X).indicator F t)
  rw [hminor, norm_neg]
  have h2 : (∫ t in (0 : ℝ)..1, (Taskf2cfa0aabd59ed15a902a34e_majArcs A X).indicator F t).re ≥
      (X : ℝ) / (864 * Lq ^ A) - (X : ℝ) / (4000 * Lq ^ A) - (X : ℝ) / (4000 * Lq ^ A) := by
    have h5 : (∑ q' ∈ Finset.Icc 1 Q1, T q' *
        ∫ β in -(GoldbachBlockGeometry.width Q1 N q')..(GoldbachBlockGeometry.width Q1 N q'),
          K β).re ≥
        (q : ℝ) * (X : ℝ) / (432 * (q.totient : ℝ) ^ 2) -
          |(D : ℝ) - (m : ℝ)| * (∑ q' ∈ Finset.Icc 1 Q1, |(T q').re|) := by
      rw [hS]
      linarith [hmainlo, hdiff, hmainD]
    have h6 : (q : ℝ) * (X : ℝ) / (432 * (q.totient : ℝ) ^ 2) -
        (q : ℝ) * (X : ℝ) / (864 * (q.totient : ℝ) ^ 2) =
        (q : ℝ) * (X : ℝ) / (864 * (q.totient : ℝ) ^ 2) := by ring
    linarith [hE1, hE2, hloss, hloss2]
  have h7 : (X : ℝ) / (864 * Lq ^ A) - (X : ℝ) / (4000 * Lq ^ A) -
      (X : ℝ) / (4000 * Lq ^ A) ≥ (X : ℝ) / (2000 * Lq ^ A) := by
    have h10 : (X : ℝ) / (864 * Lq ^ A) - (X : ℝ) / (4000 * Lq ^ A) -
        (X : ℝ) / (4000 * Lq ^ A) ≥
        (X : ℝ) / (2000 * Lq ^ A) := by
      have hu : 0 ≤ (X : ℝ) / Lq ^ A := div_nonneg (Nat.cast_nonneg X) (pow_nonneg hLq0.le _)
      have h8 : (X : ℝ) / (864 * Lq ^ A) - (X : ℝ) / (4000 * Lq ^ A) -
          (X : ℝ) / (4000 * Lq ^ A) = (1136 / 1728000 : ℝ) * ((X : ℝ) / Lq ^ A) := by
        field_simp
        ring
      have h9 : (X : ℝ) / (2000 * Lq ^ A) = (864 / 1728000 : ℝ) * ((X : ℝ) / Lq ^ A) := by
        field_simp
        ring
      rw [h8, h9]
      nlinarith only [hu]
    exact h10
  linarith

-- @helper Taskf2cfa0aabd59ed15a902a34e_major_floor
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
  Conjectures.Cuts.Taskf2cfa0aabd59ed15a902a34e_aux Finset MeasureTheory in
open scoped ComplexConjugate in
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
theorem Taskf2cfa0aabd59ed15a902a34e_major_floor (A : ℕ) :
    ∃ (c : ℝ) (X₀ : ℕ), 0 < c ∧
      ∀ X : ℕ, X₀ ≤ X → ∀ y : ℕ, X ≤ y → y ≤ 2 * X →
      ∀ q a b : ℕ, 1 ≤ q →
        (q : ℝ) ≤ (1 + Real.log (2 * (X : ℝ))) ^ A →
        a < q → b < q → a.Coprime q → b.Coprime q →
      ∀ n ∈ Taskf2cfa0aabd59ed15a902a34e_excSet (Finset.Icc y (y + Nat.sqrt X)) q a b,
        ‖Taskf2cfa0aabd59ed15a902a34e_minorCoeff A X y q a b n‖ ≥
          c * (X : ℝ) / (1 + Real.log (2 * (X : ℝ))) ^ A := by
  obtain ⟨Csw, Nsw, hCsw, hSW⟩ := mf_classError_le A
  obtain ⟨Nfac, hfac⟩ := mf_facts A (3200000 * Csw + 10 ^ 6) (by positivity)
  refine ⟨1 / 2000, max Nsw Nfac, by norm_num, ?_⟩
  intro X hX y hXy hyX q a b hq hqA ha hb hca hcb n hn
  have hXN : Nsw ≤ X := le_trans (Nat.le_max_left _ _) hX
  have hXF : Nfac ≤ X := le_trans (Nat.le_max_right _ _) hX
  have hSWX := hSW X hXN y hXy hyX
  obtain ⟨hX1n, hLq16, hLqB, hQ1, hWd, hQ1lo, hWdX, hQW, hWd2, hpol, h2L0, hDlo, hDhi,
    hH0le, hsx, hH0lo⟩ := hfac X hXF y hXy hyX
  clear hfac
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast hX1n
  have hX0 : (0 : ℝ) < X := by linarith
  set Lq : ℝ := 1 + Real.log (2 * (X : ℝ))
  set Q1 := Taskf2cfa0aabd59ed15a902a34e_arcLevel A X
  set Wd := Taskf2cfa0aabd59ed15a902a34e_arcWidth A X
  set L0 := Taskf2cfa0aabd59ed15a902a34e_centralLo X y
  set H0 := Taskf2cfa0aabd59ed15a902a34e_centralHi X y
  set D := H0 - L0 - 1
  set N := ⌈(Q1 : ℝ) * (X : ℝ) / (Wd : ℝ)⌉₊
  set m := n - 2 * (L0 + 1)
  have hQ1' : 1 ≤ Q1 := hQ1
  have hWd' : 1 ≤ Wd := hWd
  have hQ1lo' : Lq ^ A ≤ (Q1 : ℝ) := hQ1lo
  have hWdX' : (Wd : ℝ) < (X : ℝ) := hWdX
  have hQW' : 2 * (Q1 : ℝ) * (Wd : ℝ) < (X : ℝ) := hQW
  have hWd2' : 2 * Lq ^ A ≤ (Wd : ℝ) := hWd2
  have hpol' : Lq ^ (600 * (A + 1) + 10) ≤ (X : ℝ) ^ (1 / 2 : ℝ) := hpol
  have h2L0' : 2 * (L0 + 1) ≤ y := h2L0
  have hDlo' : (X : ℝ) / 6 ≤ (D : ℝ) := hDlo
  have hH0le' : (H0 : ℝ) ≤ 2 * (X : ℝ) := hH0le
  have hH0lo' : 2 * (y : ℝ) / 3 - 1 ≤ (H0 : ℝ) := hH0lo
  have hsx' : 2 * Real.sqrt X + 12 ≤ (X : ℝ) := hsx
  have hLq1 : 1 ≤ Lq := by linarith
  have hQ10 : (0 : ℝ) < Q1 := by exact_mod_cast (by omega : 0 < Q1)
  have hWd0 : (0 : ℝ) < Wd := by exact_mod_cast (by omega : 0 < Wd)
  have hD0 : 0 < D := by
    have : (0 : ℝ) < (D : ℝ) := by linarith
    exact_mod_cast this
  have hH0L0 : L0 + 1 ≤ H0 := by
    by_contra hlt
    have hD0' : D = 0 := by dsimp [D]; omega
    have : (0 : ℝ) < (D : ℝ) := by linarith
    rw [hD0'] at this
    norm_num at this
  have hDcast : (D : ℝ) = (H0 : ℝ) - (L0 : ℝ) - 1 := by
    dsimp [D]
    rw [Nat.cast_sub (by omega : 1 ≤ H0 - L0), Nat.cast_sub (by omega : L0 ≤ H0)]
    push_cast
    ring
  have hH1 : 1 ≤ H0 := by omega
  have hnIcc : n ∈ Finset.Icc y (y + Nat.sqrt X) := (Finset.mem_filter.mp hn).1
  have hEven : Even n := (Finset.mem_filter.mp hn).2.1
  have hnmod : n % q = (a + b) % q := (Finset.mem_filter.mp hn).2.2.1
  have hnlo : y ≤ n := (Finset.mem_Icc.mp hnIcc).1
  have hnhi : n ≤ y + Nat.sqrt X := (Finset.mem_Icc.mp hnIcc).2
  have hm : n = m + 2 * (L0 + 1) := by
    have : 2 * (L0 + 1) ≤ n := le_trans h2L0' hnlo
    dsimp [m]; omega
  have hn' : (n : ℝ) = (m : ℝ) + 2 * ((L0 : ℝ) + 1) := by exact_mod_cast hm
  -- elementary real bounds
  have hsqX : Real.sqrt X * Real.sqrt X = (X : ℝ) := Real.mul_self_sqrt hX0.le
  have hsqrt : (Nat.sqrt X : ℝ) ≤ Real.sqrt X := by
    have h1 : ((Nat.sqrt X : ℝ)) ^ 2 ≤ (X : ℝ) := by exact_mod_cast Nat.sqrt_le' X
    have h2 := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (by positivity)] at h2
  have hsqrt2 : Real.sqrt X ≤ (Nat.sqrt X : ℝ) + 1 := by
    have h1 : (X : ℝ) ≤ ((Nat.sqrt X : ℝ) + 1) ^ 2 := by
      have hnat : X ≤ (Nat.sqrt X + 1) ^ 2 := (Nat.lt_succ_sqrt' X).le
      have hcast : (X : ℝ) ≤ (((Nat.sqrt X + 1 : ℕ) : ℝ)) ^ 2 := by exact_mod_cast hnat
      simpa using hcast
    have h2 : Real.sqrt X ≤ Real.sqrt (((Nat.sqrt X : ℝ) + 1) ^ 2) := Real.sqrt_le_sqrt h1
    have h3 : Real.sqrt (((Nat.sqrt X : ℝ) + 1) ^ 2) = (Nat.sqrt X : ℝ) + 1 :=
      Real.sqrt_sq (by positivity)
    linarith
  have hsqrt1 : 1 ≤ Real.sqrt X := Real.one_le_sqrt.mpr hX1
  have hXbig : 3 * Real.sqrt X ≤ (X : ℝ) := by
    have h14 : (14 : ℝ) ≤ X := by linarith [hsqrt1]
    have h3 : (3 : ℝ) ≤ Real.sqrt X := by
      have hsq9 : Real.sqrt ((3 : ℝ) ^ 2) ≤ Real.sqrt (X : ℝ) := Real.sqrt_le_sqrt (by linarith)
      rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)] at hsq9
    have h4 : 3 * Real.sqrt X ≤ Real.sqrt X * Real.sqrt X :=
      mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg X)
    linarith [hsqX]
  have hL0up : (L0 : ℝ) ≤ ((y : ℝ) + Real.sqrt X) / 3 := by
    have h' : (3 : ℝ) * ((L0 : ℕ) : ℝ) + (((y + Nat.sqrt X) % 3 : ℕ) : ℝ) =
        (y : ℝ) + (Nat.sqrt X : ℝ) := by
      dsimp [L0]
      exact_mod_cast Nat.div_add_mod (y + Nat.sqrt X) 3
    have hmod : (((y + Nat.sqrt X) % 3 : ℕ) : ℝ) < 3 := by
      exact_mod_cast Nat.mod_lt _ (by omega)
    linarith [hsqrt]
  have hL0lo : ((y : ℝ) + Real.sqrt X) / 3 - 1 ≤ (L0 : ℝ) := by
    have h' : (3 : ℝ) * ((L0 : ℕ) : ℝ) + (((y + Nat.sqrt X) % 3 : ℕ) : ℝ) =
        (y : ℝ) + (Nat.sqrt X : ℝ) := by
      dsimp [L0]
      exact_mod_cast Nat.div_add_mod (y + Nat.sqrt X) 3
    have hmod : (((y + Nat.sqrt X) % 3 : ℕ) : ℝ) ≤ 2 := by
      have h1 := Nat.mod_lt (y + Nat.sqrt X) (by omega : 0 < 3)
      exact_mod_cast (Nat.le_of_lt_succ h1)
    linarith [hsqrt, hsqrt2]
  have hH0up : (H0 : ℝ) ≤ 2 * (y : ℝ) / 3 := by
    have h := Nat.div_mul_le_self (2 * y) 3
    have h' : (((2 * y) / 3 : ℕ) : ℝ) * 3 ≤ 2 * (y : ℝ) := by exact_mod_cast h
    have h'' : (H0 : ℝ) = (((2 * y) / 3 : ℕ) : ℝ) := rfl
    linarith
  have hnhi' : (n : ℝ) ≤ (y : ℝ) + Real.sqrt X := by
    have : (n : ℝ) ≤ (y : ℝ) + (Nat.sqrt X : ℝ) := by exact_mod_cast hnhi
    linarith [hsqrt]
  have hnlo' : (y : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnlo
  have hyX' : (X : ℝ) ≤ (y : ℝ) := by exact_mod_cast hXy
  have hm2D : m ≤ 2 * D := by
    have hmcast : (m : ℝ) = (n : ℝ) - 2 * ((L0 : ℝ) + 1) := by
      dsimp [m]
      rw [Nat.cast_sub (le_trans h2L0' hnlo)]
      push_cast
      ring
    have h1 : (n : ℝ) - 2 * ((L0 : ℝ) + 1) ≤ 2 * ((H0 : ℝ) - (L0 : ℝ) - 1) := by
      have hkey : 3 * Real.sqrt X + 6 ≤ (y : ℝ) := by
        nlinarith only [hsx', hyX', hsqX]
      linarith [hnhi', hH0lo', hkey]
    have h2 : (m : ℝ) ≤ 2 * (D : ℝ) := by linarith [hmcast, hDcast]
    exact_mod_cast h2
  have hDm : |(D : ℝ) - (m : ℝ)| ≤ 2 * Real.sqrt X := by
    have hmcast : (m : ℝ) = (n : ℝ) - 2 * ((L0 : ℝ) + 1) := by
      dsimp [m]
      rw [Nat.cast_sub (le_trans h2L0' hnlo)]
      push_cast
      ring
    rw [abs_le]
    constructor
    · linarith [hDcast, hmcast, hnhi', hL0lo, hH0up, hnlo', hsqrt1]
    · linarith [hDcast, hmcast, hnhi', hL0up, hH0lo', hnlo', hsqrt1]
  -- the integrand
  let F : ℝ → ℂ := fun t => Taskf2cfa0aabd59ed15a902a34e_classSum q a X y t *
      Taskf2cfa0aabd59ed15a902a34e_classSum q b X y t *
      Taskf2cfa0aabd59ed15a902a34e_phase (-(n : ℝ) * t)
  have hFcont : Continuous F := by
    have hcs (c : ℕ) : Continuous (fun t => Taskf2cfa0aabd59ed15a902a34e_classSum q c X y t) := by
      unfold Taskf2cfa0aabd59ed15a902a34e_classSum
      refine continuous_finsetSum _ fun k _ => ?_
      exact continuous_const.mul (by unfold Taskf2cfa0aabd59ed15a902a34e_phase; fun_prop)
    have hph : Continuous (fun t : ℝ => Taskf2cfa0aabd59ed15a902a34e_phase (-(n : ℝ) * t)) := by
      unfold Taskf2cfa0aabd59ed15a902a34e_phase
      fun_prop
    exact ((hcs a).mul (hcs b)).mul hph
  have hFint : IntervalIntegrable F volume 0 1 := hFcont.intervalIntegrable _ _
  have hfull : (∫ t in (0 : ℝ)..1, F t) = 0 := mf_full_integral_zero q a b X y n hn
  have hminor : Taskf2cfa0aabd59ed15a902a34e_minorCoeff A X y q a b n =
      -(∫ t in (0 : ℝ)..1, (Taskf2cfa0aabd59ed15a902a34e_majArcs A X).indicator F t) := by
    unfold Taskf2cfa0aabd59ed15a902a34e_minorCoeff
    have hsplit := WindowBessel.ExceptionalCoefficients.indicator_integral_split
      (mf_majArcs_measurable A X) hFint
    rw [hfull] at hsplit
    exact eq_neg_of_add_eq_zero_right hsplit
  -- sizes
  have hH0log : Real.log (H0 : ℝ) ≤ Lq := by
    have h1 : Real.log (H0 : ℝ) ≤ Real.log (2 * (X : ℝ)) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < H0)) (by linarith [hH0le'])
    have h2 : Lq = 1 + Real.log (2 * (X : ℝ)) := rfl
    linarith
  have hH0log0 : 0 ≤ Real.log (H0 : ℝ) := Real.log_nonneg (by exact_mod_cast hH1)
  have hH0prod : (H0 : ℝ) * Real.log (H0 : ℝ) ≤ 2 * (X : ℝ) * Lq := by
    have h1 := mul_le_mul hH0le' hH0log hH0log0 (by positivity)
    linarith
  have hFbound : ∀ t : ℝ, ‖F t‖ ≤ 4 * (X : ℝ) ^ 2 * Lq ^ 2 := by
    intro t
    have h1 : ‖Taskf2cfa0aabd59ed15a902a34e_classSum q a X y t‖ ≤
        (H0 : ℝ) * Real.log (H0 : ℝ) := mf_classSum_norm q a X y t hH1
    have h2 : ‖Taskf2cfa0aabd59ed15a902a34e_classSum q b X y t‖ ≤
        (H0 : ℝ) * Real.log (H0 : ℝ) := mf_classSum_norm q b X y t hH1
    have h3 : ‖F t‖ ≤ (H0 : ℝ) * Real.log (H0 : ℝ) * ((H0 : ℝ) * Real.log (H0 : ℝ)) := by
      dsimp [F]
      rw [norm_mul, norm_mul, mf_norm_phase_task, mul_one]
      exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    calc
      ‖F t‖ ≤ (H0 : ℝ) * Real.log (H0 : ℝ) * ((H0 : ℝ) * Real.log (H0 : ℝ)) := h3
      _ ≤ (2 * (X : ℝ) * Lq) * (2 * (X : ℝ) * Lq) :=
          mul_le_mul hH0prod hH0prod (by positivity) (by positivity)
      _ = 4 * (X : ℝ) ^ 2 * Lq ^ 2 := by ring
  -- the narrow block arcs
  have hN1 : (Q1 : ℝ) * (X : ℝ) / (Wd : ℝ) ≤ (N : ℝ) := Nat.le_ceil _
  have hN2 : (N : ℝ) ≤ (Q1 : ℝ) * (X : ℝ) / (Wd : ℝ) + 1 := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ (Q1 : ℝ) * (X : ℝ) / (Wd : ℝ) by positivity)
    linarith
  have hNsep : 2 * Q1 ^ 2 < N := by
    have h1 : (2 : ℝ) * (Q1 : ℝ) ^ 2 < (Q1 : ℝ) * (X : ℝ) / (Wd : ℝ) := by
      have h2 : 2 * (Q1 : ℝ) ^ 2 * (Wd : ℝ) < (Q1 : ℝ) * (X : ℝ) := by
        have h3 : 2 * (Q1 : ℝ) * (Wd : ℝ) * (Q1 : ℝ) < (X : ℝ) * (Q1 : ℝ) :=
          mul_lt_mul_of_pos_right hQW' hQ10
        linarith
      rw [lt_div_iff₀ hWd0]
      linarith
    have h2 : (2 : ℝ) * (Q1 : ℝ) ^ 2 < (N : ℝ) := lt_of_lt_of_le h1 hN1
    exact_mod_cast h2
  have hwidth : ∀ q' : ℕ, 1 ≤ q' →
      (Q1 : ℝ) / ((q' : ℝ) * (N : ℝ)) ≤ (Wd : ℝ) / ((q' : ℝ) * (X : ℝ)) := by
    intro q' hq'
    have hq'0 : (0 : ℝ) < q' := by exact_mod_cast (by omega : 0 < q')
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : (Q1 : ℝ) * (X : ℝ) ≤ (Wd : ℝ) * (N : ℝ) := by
      have := hN1
      rw [div_le_iff₀ hWd0] at this
      linarith
    calc
      (Q1 : ℝ) * ((q' : ℝ) * (X : ℝ)) = (q' : ℝ) * ((Q1 : ℝ) * (X : ℝ)) := by ring
      _ ≤ (q' : ℝ) * ((Wd : ℝ) * (N : ℝ)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (Wd : ℝ) * ((q' : ℝ) * (N : ℝ)) := by ring
  -- the model
  let K : ℝ → ℂ := GoldbachEstermannKernel.twisted D m
  let C : ℕ → ℕ → ℂ := fun q' a' => classMean q a q' a' * classMean q b q' a' *
      GoldbachMajorArc.phase (-(n : ℝ) * ((a' : ℝ) / (q' : ℝ)))
  -- the per-arc approximation
  let Esw : ℝ := Csw * (X : ℝ) / Lq ^ (1200 * (A + 1))
  have hEsw0 : 0 ≤ Esw := by positivity
  have hSWb : ∀ q' ∈ Finset.Icc 1 Q1, ∀ c ∈ Finset.range (Nat.lcm q q'),
      ∀ m' ≤ H0 + 1, |GoldbachMajorArc.classError m' (Nat.lcm q q') c| ≤ Esw := by
    intro q' hq' c hc m' hm'
    exact hSWX q q' c m' hq hqA (Finset.mem_Icc.mp hq').1 (Finset.mem_Icc.mp hq').2
      (Finset.mem_range.mp hc) hm'
  clear hSWX hSW
  have hlcm : ∀ q' ∈ Finset.Icc 1 Q1, (Nat.lcm q q' : ℝ) ≤ Lq ^ (101 * (A + 1)) := by
    intro q' hq'
    have hdvd : Nat.lcm q q' ∣ q * q' := Nat.lcm_dvd (dvd_mul_right q q') (dvd_mul_left q' q)
    have h1 : Nat.lcm q q' ≤ q * q' :=
      Nat.le_of_dvd (Nat.mul_pos (by omega)
        (by have := (Finset.mem_Icc.mp hq').1; omega)) hdvd
    have h2 : (Nat.lcm q q' : ℝ) ≤ (q : ℝ) * (q' : ℝ) := by exact_mod_cast h1
    have h3 : (q' : ℝ) ≤ Lq ^ (100 * (A + 1)) := by
      have h4 : (q' : ℝ) ≤ (Q1 : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hq').2
      refine h4.trans ?_
      unfold Q1 Taskf2cfa0aabd59ed15a902a34e_arcLevel
      refine le_trans (Nat.floor_le (pow_nonneg (by linarith [Real.log_nonneg hX1]) _)) ?_
      have h5 : 1 + Real.log (X : ℝ) ≤ Lq := by
        have : Real.log (X : ℝ) ≤ Real.log (2 * (X : ℝ)) :=
          Real.log_le_log hX0 (by linarith)
        have : Lq = 1 + Real.log (2 * (X : ℝ)) := rfl
        linarith
      exact pow_le_pow_left₀ (by linarith [Real.log_nonneg hX1]) h5 (100 * (A + 1))
    refine h2.trans ?_
    calc
      (q : ℝ) * (q' : ℝ) ≤ Lq ^ A * Lq ^ (100 * (A + 1)) :=
        mul_le_mul hqA h3 (by positivity) (by positivity)
      _ ≤ Lq ^ (101 * (A + 1)) := by
        rw [← pow_add]
        exact pow_le_pow_right₀ hLq1 (by omega)
  have hArc : ∀ q' ∈ Finset.Icc 1 Q1, ∀ a' ∈ Finset.range (q' + 1),
      ∀ β ∈ Set.Icc (-(GoldbachBlockGeometry.width Q1 N q'))
        (GoldbachBlockGeometry.width Q1 N q'),
      ‖F (GoldbachBlockGeometry.center q' a' + β) - C q' a' * K β‖ ≤
        2 * (Nat.lcm q q' : ℝ) * Esw * (1 + 2 * Real.pi * (H0 : ℝ) *
          GoldbachBlockGeometry.width Q1 N q') *
          (2 * (X : ℝ) * Lq + (Nat.lcm q q' : ℝ) * ((D : ℝ) + 1)) := by
    intro q' hq' a' ha' β hβ
    have hβ' : |β| ≤ GoldbachBlockGeometry.width Q1 N q' := by
      rw [abs_le]; exact ⟨by linarith [hβ.1], hβ.2⟩
    exact mf_arc_bound q a b X y n q' a' m β Esw Lq Q1 N (by omega) (by have := (Finset.mem_Icc.mp hq').1; omega) hca hcb hEsw0 hH1
      (by omega : L0 < H0)
      (fun c hc m' hm' => hSWb q' hq' c hc m' hm') hn' hβ' hH0prod

  have hArcInt : ∀ q' ∈ Finset.Icc 1 Q1, ∀ a' ∈ Finset.range (q' + 1),
      (∫ β in -(GoldbachBlockGeometry.width Q1 N q')..(GoldbachBlockGeometry.width Q1 N q'),
        ‖F (GoldbachBlockGeometry.center q' a' + β) - C q' a' * K β‖) ≤
      2 * GoldbachBlockGeometry.width Q1 N q' *
        (2 * (Nat.lcm q q' : ℝ) * Esw * (1 + 2 * Real.pi * (H0 : ℝ) *
          GoldbachBlockGeometry.width Q1 N q') *
          (2 * (X : ℝ) * Lq + (Nat.lcm q q' : ℝ) * ((D : ℝ) + 1))) := by
    intro q' hq' a' ha'
    exact mf_arcInt Q1 N q' a' F K (C q' a')
      (2 * (Nat.lcm q q' : ℝ) * Esw * (1 + 2 * Real.pi * (H0 : ℝ) *
        GoldbachBlockGeometry.width Q1 N q') *
        (2 * (X : ℝ) * Lq + (Nat.lcm q q' : ℝ) * ((D : ℝ) + 1)))
      (GoldbachBlockGeometry.width Q1 N q') (GoldbachBlockGeometry.width_nonneg N q')
      hFcont (mf_cont_twisted D m) (fun β hβ => hArc q' hq' a' ha' β hβ)
  -- the sum of the arc errors
  clear hArc hSWb
  obtain ⟨hQ1up, hWdup⟩ := mf_arc_up A X Lq rfl hX1
  have hBbound : ∀ q' ∈ Finset.Icc 1 Q1,
      2 * (Nat.lcm q q' : ℝ) * Esw * (1 + 2 * Real.pi * (H0 : ℝ) *
        GoldbachBlockGeometry.width Q1 N q') *
        (2 * (X : ℝ) * Lq + (Nat.lcm q q' : ℝ) * ((D : ℝ) + 1)) ≤
      170 * Csw * (X : ℝ) ^ 2 * (Wd : ℝ) / Lq ^ (998 * (A + 1)) := by
    intro q' hq'
    exact mf_Bbound A q q' X Q1 N H0 D Lq Esw Csw (Wd : ℝ) rfl
      (Finset.mem_Icc.mp hq').1 hX0 hX1 hLq1 (by exact_mod_cast hWd') (by exact_mod_cast (Nat.zero_le Wd)) hEsw0
      (hwidth q' (Finset.mem_Icc.mp hq').1) (hlcm q' hq') hH0le' hDhi
  have hwle' : ∀ q' ∈ Finset.Icc 1 Q1,
      2 * GoldbachBlockGeometry.width Q1 N q' ≤ 2 * (Wd : ℝ) / ((q' : ℝ) * (X : ℝ)) := by
    intro q' hq'
    have hw := hwidth q' (Finset.mem_Icc.mp hq').1
    calc
      2 * GoldbachBlockGeometry.width Q1 N q' =
          2 * ((Q1 : ℝ) / ((q' : ℝ) * (N : ℝ))) := by
        unfold GoldbachBlockGeometry.width; ring
      _ ≤ 2 * ((Wd : ℝ) / ((q' : ℝ) * (X : ℝ))) :=
        mul_le_mul_of_nonneg_left hw (by norm_num : (0 : ℝ) ≤ 2)
      _ = 2 * (Wd : ℝ) / ((q' : ℝ) * (X : ℝ)) := by ring
  have hsumErr : (∑ q' ∈ Finset.Icc 1 Q1, ∑ a' ∈ Finset.range (q' + 1),
      ∫ β in -(GoldbachBlockGeometry.width Q1 N q')..
        (GoldbachBlockGeometry.width Q1 N q'),
        ‖F (GoldbachBlockGeometry.center q' a' + β) - C q' a' * K β‖) ≤
      680 * Csw * (X : ℝ) * (Wd : ℝ) ^ 2 * (Q1 : ℝ) / Lq ^ (998 * (A + 1)) := by
    have h1 := mf_sum_arc Q1 (Wd : ℝ) (X : ℝ)
      (170 * Csw * (X : ℝ) ^ 2 * (Wd : ℝ) / Lq ^ (998 * (A + 1)))
      (fun q' a' => ∫ β in -(GoldbachBlockGeometry.width Q1 N q')..
        (GoldbachBlockGeometry.width Q1 N q'),
        ‖F (GoldbachBlockGeometry.center q' a' + β) - C q' a' * K β‖)
      hX0 (by exact_mod_cast (Nat.zero_le Wd)) (by positivity)
      (fun q' hq' a' ha' => (hArcInt q' hq' a' ha').trans
        (mul_le_mul (hwle' q' hq')
          (hBbound q' hq')
          (mf_arcb_nonneg _ _ _ _ _ _ _ (Nat.cast_nonneg _) hEsw0 (Nat.cast_nonneg _)
            (Nat.cast_nonneg _) hX0.le (by linarith : (0 : ℝ) ≤ Lq)
            (GoldbachBlockGeometry.width_nonneg (Q := Q1) N q'))
          (div_nonneg (mul_nonneg (by norm_num) hWd0.le)
            (mul_nonneg (by exact_mod_cast (by omega : 0 ≤ q')) hX0.le))))
    exact h1.trans_eq (mf_err_scale A X Q1 Csw Lq (Wd : ℝ) (by linarith))
  clear hArcInt hBbound
  have hWQ : (Wd : ℝ) ^ 2 * (Q1 : ℝ) ≤ Lq ^ (500 * (A + 1)) := by
    calc
      _ ≤ (Lq ^ (200 * (A + 1))) ^ 2 * Lq ^ (100 * (A + 1)) := by
        have h1 : (Wd : ℝ) ^ 2 ≤ (Lq ^ (200 * (A + 1))) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hWdup 2
        exact mul_le_mul h1 hQ1up (by positivity) (by positivity)
      _ = _ := by
        rw [← pow_mul, ← pow_add, show 200 * (A + 1) * 2 + 100 * (A + 1) = 500 * (A + 1) by ring]
  have hErrFinal : 680 * Csw * (X : ℝ) * (Wd : ℝ) ^ 2 * (Q1 : ℝ) / Lq ^ (998 * (A + 1)) ≤
      (X : ℝ) / (4000 * Lq ^ A) :=
    mf_err_final A X Q1 Csw Lq (Wd : ℝ) hLq1 (by linarith [hLqB]) hCsw.le hX0.le hWQ
  -- the coefficients
  let T : ℕ → ℂ := fun q' => ∑ a' ∈ (Finset.range q').filter (fun a' => a'.Coprime q'), C q' a'
  have hTval : ∀ q' ∈ Finset.Icc 1 Q1, T q' =
      if (q' / Nat.gcd q q').Coprime q then
        ((Nat.gcd q q').totient : ℂ) * GoldbachMajorArc.coefficient (q' / Nat.gcd q q') n /
          ((q.totient : ℂ) ^ 2)
      else 0 := by
    intro q' hq'
    dsimp [T, C]
    exact classMean_sum q a b q' n hq ha hb hca hcb
      (by have := (Finset.mem_Icc.mp hq').1; omega) hnmod
  have hTim : ∀ q' ∈ Finset.Icc 1 Q1, (T q').im = 0 := by
    intro q' hq'
    rw [hTval q' hq']
    split_ifs
    · have hcoe : GoldbachMajorArc.coefficient (q' / Nat.gcd q q') n =
          ((GoldbachMajorArc.coefficient (q' / Nat.gcd q q') n).re : ℂ) := by
        apply Complex.ext
        · simp
        · have hgcd : 0 < q' / Nat.gcd q q' :=
            Nat.div_pos (Nat.le_of_dvd (by have := (Finset.mem_Icc.mp hq').1; omega)
              (Nat.gcd_dvd_right q q'))
              (Nat.gcd_pos_of_pos_left q' (by have := (Finset.mem_Icc.mp hq').1; omega))
          rw [GoldbachMajorArc.coefficient_im_zero _ hgcd, Complex.ofReal_im]
      rw [hcoe]
      have h2 : ((Nat.gcd q q').totient : ℂ) *
          ((GoldbachMajorArc.coefficient (q' / Nat.gcd q q') n).re : ℂ) /
          ((q.totient : ℂ) ^ 2) =
          ((((Nat.gcd q q').totient : ℝ) *
            (GoldbachMajorArc.coefficient (q' / Nat.gcd q q') n).re /
            ((q.totient : ℝ) ^ 2) : ℝ) : ℂ) := by
        push_cast
        ring
      rw [h2]
      exact Complex.ofReal_im _
    · simp
  have hcoe : ∀ e : ℕ, 1 ≤ e →
      ‖GoldbachMajorArc.coefficient e n‖ ≤ 4 * Real.sqrt e := by
    intro e he
    have h1 := GoldbachMajorArc.sum_norm_coefficient_le_sqrt e n
    have h2 : ‖GoldbachMajorArc.coefficient e n‖ ≤
        ∑ q' ∈ Finset.Icc 1 e, ‖GoldbachMajorArc.coefficient q' n‖ :=
      Finset.single_le_sum (f := fun q' => ‖GoldbachMajorArc.coefficient q' n‖)
        (fun q' _ => norm_nonneg _) (Finset.mem_Icc.mpr ⟨he, le_rfl⟩)
    exact h2.trans h1
  have hTabs : ∀ q' ∈ Finset.Icc 1 Q1, |(T q').re| ≤
      4 * Real.sqrt Q1 * (q : ℝ) / (q.totient : ℝ) ^ 2 := by
    intro q' hq'
    have h1 : |(T q').re| ≤ ‖T q'‖ := Complex.abs_re_le_norm _
    rw [hTval q' hq'] at h1 ⊢
    split_ifs at h1 ⊢
    · have h3 : 0 < Nat.gcd q q' :=
        Nat.gcd_pos_of_pos_left q' (by have := (Finset.mem_Icc.mp hq').1; omega)
      have h2 : 1 ≤ q' / Nat.gcd q q' :=
        Nat.div_pos (Nat.le_of_dvd (by have := (Finset.mem_Icc.mp hq').1; omega)
          (Nat.gcd_dvd_right q q')) h3
      have h4 := hcoe (q' / Nat.gcd q q') h2
      have h5 : Real.sqrt ((q' / Nat.gcd q q' : ℕ) : ℝ) ≤ Real.sqrt Q1 := by
        refine Real.sqrt_le_sqrt ?_
        have hdiv : q' / Nat.gcd q q' ≤ q' := Nat.div_le_self q' (Nat.gcd q q')
        exact_mod_cast Nat.le_trans hdiv (Finset.mem_Icc.mp hq').2
      have h6 : ((Nat.gcd q q').totient : ℝ) ≤ (q : ℝ) := by
        exact_mod_cast (Nat.totient_le _).trans (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left q q'))
      refine h1.trans ?_
      rw [norm_div, norm_mul, Complex.norm_natCast, norm_pow, Complex.norm_natCast]
      have h7 : ‖GoldbachMajorArc.coefficient (q' / Nat.gcd q q') n‖ ≤ 4 * Real.sqrt Q1 :=
        h4.trans (by linarith)
      calc
        ((Nat.gcd q q').totient : ℝ) * ‖GoldbachMajorArc.coefficient (q' / Nat.gcd q q') n‖ /
            (q.totient : ℝ) ^ 2 ≤
            (q : ℝ) * (4 * Real.sqrt Q1) / (q.totient : ℝ) ^ 2 := by
          exact div_le_div_of_nonneg_right
            (mul_le_mul h6 h7 (norm_nonneg _) (by positivity)) (by positivity)
        _ = 4 * Real.sqrt Q1 * (q : ℝ) / (q.totient : ℝ) ^ 2 := by ring
    · have h0 : (0 : ℝ) ≤ 4 * Real.sqrt Q1 * (q : ℝ) / (q.totient : ℝ) ^ 2 :=
        div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg Q1)) (Nat.cast_nonneg q))
          (sq_nonneg _)
      simpa using h0
  have hTsum : (∑ q' ∈ Finset.Icc 1 Q1, |(T q').re|) ≤
      (Q1 : ℝ) * (4 * Real.sqrt Q1 * (q : ℝ) / (q.totient : ℝ) ^ 2) := by
    calc
      _ ≤ ∑ _q' ∈ Finset.Icc 1 Q1, (4 * Real.sqrt Q1 * (q : ℝ) / (q.totient : ℝ) ^ 2) :=
        Finset.sum_le_sum fun q' hq' => hTabs q' hq'
      _ = ((Finset.Icc 1 Q1).card : ℝ) *
          (4 * Real.sqrt Q1 * (q : ℝ) / (q.totient : ℝ) ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ = _ := by simp
  -- the model term
  have hQ1sqrt : Real.sqrt Q1 ≤ Lq ^ (50 * (A + 1)) := by
    have h1 : Real.sqrt (Q1 : ℝ) ≤ Real.sqrt (Lq ^ (100 * (A + 1))) :=
      Real.sqrt_le_sqrt hQ1up
    have h2 : Real.sqrt (Lq ^ (100 * (A + 1))) = Lq ^ (50 * (A + 1)) := by
      rw [show Lq ^ (100 * (A + 1)) = (Lq ^ (50 * (A + 1))) ^ 2 by
            rw [← pow_mul, show 50 * (A + 1) * 2 = 100 * (A + 1) by ring],
          Real.sqrt_sq (pow_nonneg (by linarith : (0 : ℝ) ≤ Lq) _)]
    linarith
  have hQ15 : (Q1 : ℝ) * Real.sqrt Q1 ≤ Lq ^ (150 * (A + 1)) := by
    calc
      _ ≤ Lq ^ (100 * (A + 1)) * Lq ^ (50 * (A + 1)) :=
        mul_le_mul hQ1up hQ1sqrt (by positivity) (by positivity)
      _ = _ := by rw [← pow_add, show 100 * (A + 1) + 50 * (A + 1) = 150 * (A + 1) by ring]
  have hlossBd : 6912 * ((Q1 : ℝ) * Real.sqrt Q1) ≤ Real.sqrt X := by
    calc
      6912 * ((Q1 : ℝ) * Real.sqrt Q1) ≤ 6912 * Lq ^ (150 * (A + 1)) := by
        exact mul_le_mul_of_nonneg_left hQ15 (by norm_num)
      _ ≤ Lq ^ (150 * (A + 1) + 1) := by
        have h1 : (6912 : ℝ) ≤ Lq := by linarith [hLqB]
        calc
          6912 * Lq ^ (150 * (A + 1)) ≤ Lq * Lq ^ (150 * (A + 1)) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = Lq ^ (150 * (A + 1) + 1) := by
            rw [pow_succ]
            ring
      _ ≤ Lq ^ (600 * (A + 1) + 10) := pow_le_pow_right₀ hLq1 (by omega)
      _ ≤ (X : ℝ) ^ (1 / 2 : ℝ) := hpol'
      _ = Real.sqrt X := (Real.sqrt_eq_rpow X).symm
  have hwle : ∀ q' ∈ Finset.Icc 1 Q1,
      GoldbachBlockGeometry.width Q1 N q' ≤ 1 / 2 := by
    intro q' hq'
    have hq'1 : 1 ≤ q' := (Finset.mem_Icc.mp hq').1
    have h1 : GoldbachBlockGeometry.width Q1 N q' ≤ (Wd : ℝ) / ((q' : ℝ) * (X : ℝ)) :=
      hwidth q' hq'1
    have hq'0 : (0 : ℝ) < q' := by exact_mod_cast (by omega : 0 < q')
    have h2 : (Wd : ℝ) / ((q' : ℝ) * (X : ℝ)) ≤ (Wd : ℝ) / (X : ℝ) := by
      have : (1 : ℝ) ≤ q' := by exact_mod_cast hq'1
      exact div_le_div_of_nonneg_left (by positivity) hX0 (by nlinarith only [this])
    have h3 : (Wd : ℝ) / (X : ℝ) < 1 / 2 := by
      rw [div_lt_iff₀ hX0]
      have hQ11 : (1 : ℝ) ≤ Q1 := by exact_mod_cast hQ1'
      have h4 : 2 * (Wd : ℝ) ≤ 2 * (Q1 : ℝ) * (Wd : ℝ) := by nlinarith only [hQ11, hWd0]
      linarith [hQW', h4]
    linarith
  have hN0 : (0 : ℝ) < N := by
    have : (0 : ℝ) < (Q1 : ℝ) * (X : ℝ) / (Wd : ℝ) := div_pos (mul_pos hQ10 hX0) hWd0
    linarith [hN1]
  let Kw : ℕ → ℝ := fun q' =>
    if q' ≤ Q1 then GoldbachMajorArc.kernelMass D
      (GoldbachBlockGeometry.width Q1 N (max q' 1)) else 0
  have hKw0 : ∀ q' : ℕ, 0 ≤ Kw q' := by
    intro q'
    dsimp [Kw]; split_ifs
    · exact intervalIntegral.integral_nonneg
        (by linarith [GoldbachBlockGeometry.width_nonneg (Q := Q1) N (max q' 1)])
        (fun _ _ => sq_nonneg _)
    · exact le_rfl
  have hKwanti : Antitone Kw := by
    intro i j hij
    dsimp [Kw]
    by_cases hj : j ≤ Q1
    · rw [if_pos hj, if_pos (hij.trans hj)]
      have hm : max i 1 ≤ max j 1 := by omega
      have hw : GoldbachBlockGeometry.width Q1 N (max j 1) ≤
          GoldbachBlockGeometry.width Q1 N (max i 1) := by
        unfold GoldbachBlockGeometry.width
        have hmi : (0 : ℝ) < (max i 1 : ℕ) := by
          exact_mod_cast (by omega : 0 < max i 1)
        have hmj : (0 : ℝ) < (max j 1 : ℕ) := by
          exact_mod_cast (by omega : 0 < max j 1)
        refine (div_le_div_iff₀ (mul_pos hmj hN0) (mul_pos hmi hN0)).mpr ?_
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hN0.le) (Nat.cast_nonneg Q1)
      exact GoldbachMajorArc.kernelMass_mono
        (GoldbachBlockGeometry.width_nonneg (Q := Q1) N (max j 1)) hw D
    · rw [if_neg hj]
      exact hKw0 i
  have hJ : ∀ q' ∈ Finset.Icc 1 Q1,
      0 ≤ Kw q' - (∫ β in -(GoldbachBlockGeometry.width Q1 N q')..
        (GoldbachBlockGeometry.width Q1 N q'), K β).re ∧
      Kw q' - (∫ β in -(GoldbachBlockGeometry.width Q1 N q')..
        (GoldbachBlockGeometry.width Q1 N q'), K β).re ≤ |(D : ℝ) - (m : ℝ)| := by
    intro q' hq'
    have hq'2 : q' ≤ Q1 := (Finset.mem_Icc.mp hq').2
    have h1 := mf_twisted_re_loss D m hm2D
      (GoldbachBlockGeometry.width_nonneg (Q := Q1) N q') (hwle q' hq')
    dsimp [Kw]
    rw [if_pos hq'2, Nat.max_eq_left (Finset.mem_Icc.mp hq').1]
    exact h1
  have hS : (∑ q' ∈ Finset.Icc 1 Q1, T q' *
      ∫ β in -(GoldbachBlockGeometry.width Q1 N q')..
        (GoldbachBlockGeometry.width Q1 N q'), K β).re =
      ∑ q' ∈ Finset.Icc 1 Q1, (T q').re *
        (∫ β in -(GoldbachBlockGeometry.width Q1 N q')..
          (GoldbachBlockGeometry.width Q1 N q'), K β).re := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun q' hq' => ?_
    rw [Complex.mul_re, hTim q' hq', zero_mul, sub_zero]
  have hcs := class_series_floor Q1 q a b n hq ha hb hca hcb hnmod hEven Kw hKw0 hKwanti
    (by intro k hk; dsimp [Kw]; rw [if_neg (by omega)])
  have hdiv : ∀ g ∈ q.divisors, (D : ℝ) / 24 ≤ Kw g := by
    intro g hg
    have hgq : g ∣ q := (Nat.mem_divisors.mp hg).1
    have hg1 : 1 ≤ g := Nat.pos_of_mem_divisors hg
    have hgq' : g ≤ q := Nat.le_of_dvd hq hgq
    have hgL : (g : ℝ) ≤ Lq ^ A := le_trans (by exact_mod_cast hgq') hqA
    have hgQ : g ≤ Q1 := by
      exact_mod_cast (le_trans hgL hQ1lo')
    dsimp [Kw]
    rw [if_pos hgQ, Nat.max_eq_left hg1]
    have hNle : (N : ℝ) ≤ 2 * ((Q1 : ℝ) * (X : ℝ) / (Wd : ℝ)) := by
      have hQ11 : (1 : ℝ) ≤ Q1 := by exact_mod_cast hQ1'
      have h1 : (1 : ℝ) ≤ (Q1 : ℝ) * (X : ℝ) / (Wd : ℝ) := by
        rw [le_div_iff₀ hWd0]
        have h2 : (Wd : ℝ) ≤ 2 * (Q1 : ℝ) * (Wd : ℝ) := by nlinarith only [hQ11, hWd0]
        linarith [hQW', h2, mul_le_mul_of_nonneg_right hQ11 hX0.le]
      linarith [hN2, h1]
    have hg0 : (0 : ℝ) < g := by exact_mod_cast (by omega : 0 < g)
    have hstep : (Q1 : ℝ) / ((g : ℝ) * (N : ℝ)) ≥
        (Q1 : ℝ) / ((g : ℝ) * (2 * (Q1 : ℝ) * (X : ℝ) / (Wd : ℝ))) := by
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      have hg1' : (0 : ℝ) ≤ g := Nat.cast_nonneg g
      calc
        (g : ℝ) * (N : ℝ) ≤ (g : ℝ) * (2 * ((Q1 : ℝ) * (X : ℝ) / (Wd : ℝ))) :=
          mul_le_mul_of_nonneg_left hNle hg1'
        _ = (g : ℝ) * (2 * (Q1 : ℝ) * (X : ℝ) / (Wd : ℝ)) := by ring
    have hstep2 : (Q1 : ℝ) / ((g : ℝ) * (2 * (Q1 : ℝ) * (X : ℝ) / (Wd : ℝ))) =
        (Wd : ℝ) / (2 * (g : ℝ) * (X : ℝ)) := by
      field_simp
    have h1 : 2 * (g : ℝ) ≤ (Wd : ℝ) := le_trans (by linarith [hgL]) hWd2'
    have h2 : (1 : ℝ) / (X : ℝ) ≤ (Wd : ℝ) / (2 * (g : ℝ) * (X : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [h1]
    have h3 : (1 : ℝ) / (6 * (D : ℝ)) ≤ (1 : ℝ) / (X : ℝ) := by
      rw [one_div_le_one_div (by positivity) (by positivity)]
      linarith [hDlo']
    have hw : 1 / (6 * (D : ℝ)) ≤ GoldbachBlockGeometry.width Q1 N g := by
      unfold GoldbachBlockGeometry.width
      linarith [hstep, hstep2, h2, h3]
    exact GoldbachMajorArc.kernelMass_floor hD0 hw
  have hdivsum : (D : ℝ) / 24 * (q : ℝ) ≤ ∑ g ∈ q.divisors, (g.totient : ℝ) * Kw g := by
    calc
      _ = ∑ g ∈ q.divisors, (g.totient : ℝ) * ((D : ℝ) / 24) := by
        have h1 : (∑ g ∈ q.divisors, (g.totient : ℝ)) = (q : ℝ) := by
          exact_mod_cast Nat.sum_totient q
        rw [← Finset.sum_mul, h1]
        ring
      _ ≤ _ := Finset.sum_le_sum fun g hg => mul_le_mul_of_nonneg_left (hdiv g hg) (by positivity)
  have hmainlo : (q : ℝ) * (D : ℝ) / (72 * (q.totient : ℝ) ^ 2) ≤
      ∑ q' ∈ Finset.Icc 1 Q1, (T q').re * Kw q' := by
    have h1 : (D : ℝ) / 24 * (q : ℝ) / (3 * (q.totient : ℝ) ^ 2) ≤
        ∑ q' ∈ Finset.Icc 1 Q1, (T q').re * Kw q' :=
      le_trans (div_le_div_of_nonneg_right hdivsum (by positivity))
        (by simpa only [T, C, Complex.re_sum] using hcs)
    have h2 : (D : ℝ) / 24 * (q : ℝ) / (3 * (q.totient : ℝ) ^ 2) =
        (q : ℝ) * (D : ℝ) / (72 * (q.totient : ℝ) ^ 2) := by ring
    linarith
  have hdiff : (∑ q' ∈ Finset.Icc 1 Q1, (T q').re * Kw q') -
      (∑ q' ∈ Finset.Icc 1 Q1, (T q').re *
        (∫ β in -(GoldbachBlockGeometry.width Q1 N q')..
          (GoldbachBlockGeometry.width Q1 N q'), K β).re) ≤
      |(D : ℝ) - (m : ℝ)| * (∑ q' ∈ Finset.Icc 1 Q1, |(T q').re|) := by
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ q' ∈ Finset.Icc 1 Q1, (|(T q').re| * |(D : ℝ) - (m : ℝ)|) := by
        refine Finset.sum_le_sum fun q' hq' => ?_
        have h1 := hJ q' hq'
        have h2 : (T q').re * (Kw q' - (∫ β in -(GoldbachBlockGeometry.width Q1 N q')..
            (GoldbachBlockGeometry.width Q1 N q'), K β).re) ≤
            |(T q').re| * (Kw q' - (∫ β in -(GoldbachBlockGeometry.width Q1 N q')..
              (GoldbachBlockGeometry.width Q1 N q'), K β).re) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) h1.1
        have h3 : |(T q').re| * (Kw q' - (∫ β in -(GoldbachBlockGeometry.width Q1 N q')..
            (GoldbachBlockGeometry.width Q1 N q'), K β).re) ≤
            |(T q').re| * |(D : ℝ) - (m : ℝ)| :=
          mul_le_mul_of_nonneg_left h1.2 (abs_nonneg _)
        linarith
      _ = _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q' _ => by ring
  have hlossfinal : |(D : ℝ) - (m : ℝ)| * (∑ q' ∈ Finset.Icc 1 Q1, |(T q').re|) ≤
      (q : ℝ) * (X : ℝ) / (864 * (q.totient : ℝ) ^ 2) := by
    have h1 := hDm
    have h2 := hTsum
    have h3 : |(D : ℝ) - (m : ℝ)| * (∑ q' ∈ Finset.Icc 1 Q1, |(T q').re|) ≤
        2 * Real.sqrt X * ((Q1 : ℝ) * (4 * Real.sqrt Q1 * (q : ℝ) / (q.totient : ℝ) ^ 2)) := by
      have h4 : 0 ≤ ∑ q' ∈ Finset.Icc 1 Q1, |(T q').re| :=
        Finset.sum_nonneg fun _ _ => abs_nonneg _
      exact mul_le_mul h1 h2 h4 (by positivity)
    have h4 : 2 * Real.sqrt X * ((Q1 : ℝ) * (4 * Real.sqrt Q1 * (q : ℝ) / (q.totient : ℝ) ^ 2)) =
        8 * (Real.sqrt X * ((Q1 : ℝ) * Real.sqrt Q1)) * (q : ℝ) / (q.totient : ℝ) ^ 2 := by ring
    have h5 : Real.sqrt X * ((Q1 : ℝ) * Real.sqrt Q1) ≤ (X : ℝ) / 6912 := by
      have h6' : 6912 * (Real.sqrt X * ((Q1 : ℝ) * Real.sqrt Q1)) ≤ (X : ℝ) := by
        have h7 := mul_le_mul_of_nonneg_left hlossBd (Real.sqrt_nonneg X)
        linarith [hsqX]
      linarith
    have h6 : 8 * (Real.sqrt X * ((Q1 : ℝ) * Real.sqrt Q1)) * (q : ℝ) / (q.totient : ℝ) ^ 2 ≤
        8 * ((X : ℝ) / 6912) * (q : ℝ) / (q.totient : ℝ) ^ 2 := by
      have h7 : 8 * (Real.sqrt X * ((Q1 : ℝ) * Real.sqrt Q1)) * (q : ℝ) ≤
          8 * ((X : ℝ) / 6912) * (q : ℝ) := by
        have : 0 ≤ (q : ℝ) := Nat.cast_nonneg _
        nlinarith only [h5, this]
      exact div_le_div_of_nonneg_right h7 (by positivity)
    have h8 : 8 * ((X : ℝ) / 6912) * (q : ℝ) / (q.totient : ℝ) ^ 2 =
        (q : ℝ) * (X : ℝ) / (864 * (q.totient : ℝ) ^ 2) := by ring
    linarith
  have hcor := mf_correction A N X F (4 * (X : ℝ) ^ 2 * Lq ^ 2) hX1n hQ1 hWd
    (le_of_lt hWdX) hN1 hN2 (by positivity) hFbound hFcont
    (fun t _ ha => mf_arcs_mem A X N t ha hwidth)
    (fun t ht hm' => mf_majArcs_mem A X t ht hm' hWdX)
  have hC : C 1 0 = C 1 1 := by
    dsimp [C]
    exact mf_C10 q a b n
  have hme := GoldbachBlockGeometry.major_error (Q := Q1) (n := N) F K hFcont
    (mf_cont_twisted D m) C hC hNsep
  have hcorBd : 4 * (X : ℝ) ^ 2 * Lq ^ 2 * (4 * (Wd : ℝ) ^ 2 / (X : ℝ) ^ 2) ≤
      (X : ℝ) / (4000 * Lq ^ A) :=
    mf_corBd A X Wd Lq hLq1 (by linarith [hLqB]) hWdup hpol' hX0
  have hmainD : (q : ℝ) * (X : ℝ) / (432 * (q.totient : ℝ) ^ 2) ≤
      (q : ℝ) * (D : ℝ) / (72 * (q.totient : ℝ) ^ 2) := by
    have hφ : (0 : ℝ) < (q.totient : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr hq
    rw [div_le_div_iff₀ (mul_pos (by norm_num) (sq_pos_of_pos hφ))
      (mul_pos (by norm_num) (sq_pos_of_pos hφ))]
    have h1 : (X : ℝ) ≤ 6 * (D : ℝ) := by linarith [hDlo']
    have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    calc
      (q : ℝ) * (X : ℝ) * (72 * (q.totient : ℝ) ^ 2) ≤
          (q : ℝ) * (6 * (D : ℝ)) * (72 * (q.totient : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hq0) (by positivity)
      _ = (q : ℝ) * (D : ℝ) * (432 * (q.totient : ℝ) ^ 2) := by ring
  have hloss2 : (X : ℝ) / (864 * Lq ^ A) ≤ (q : ℝ) * (X : ℝ) / (864 * (q.totient : ℝ) ^ 2) :=
    mf_loss2 A q X Lq hq hqA
  have hfinal : ‖Taskf2cfa0aabd59ed15a902a34e_minorCoeff A X y q a b n‖ ≥
      (X : ℝ) / (2000 * Lq ^ A) :=
    mf_assemble A X y q a b n N Q1 D m Lq F K T Kw
      (680 * Csw * (X : ℝ) * (Wd : ℝ) ^ 2 * (Q1 : ℝ) / Lq ^ (998 * (A + 1)))
      (4 * (X : ℝ) ^ 2 * Lq ^ 2 * (4 * (Wd : ℝ) ^ 2 / (X : ℝ) ^ 2))
      (by linarith : (0 : ℝ) < Lq) hminor (hme.trans hsumErr)
      (by simpa [GoldbachBlockGeometry.majorContribution] using hcor)
      hS hmainlo hdiff hlossfinal hErrFinal hcorBd hmainD hloss2
  have hgoal : (1 / 2000 : ℝ) * (X : ℝ) / Lq ^ A = (X : ℝ) / (2000 * Lq ^ A) := by
    field_simp
  linarith
-- @end Taskf2cfa0aabd59ed15a902a34e_major_floor

-- @helper Taskf2cfa0aabd59ed15a902a34e_minor_energy
open Finset Filter MeasureTheory
open scoped BigOperators Topology
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open GoldbachBeaumontParameters GoldbachBeaumont GoldbachBeaumontMainArc
open GoldbachBeaumontFourier GoldbachBeaumontCompletion GoldbachBeaumontHigh
open GoldbachBeaumontSharpBoxes BeaumontHighScales GoldbachBeaumontFinish

namespace Taskf2cfa0aabd59ed15a902a34e_minor_energy_aux

/-! ### Parametric polylog margins (all polylog exponents scaled by `m ≥ 1`).
For `m = 1` these are literally the accepted module's `denominatorCutoff`,
`approximationBound`, `lowerFactor`, `upperFactor`. -/

def denCutM (m X : ℕ) : ℕ := logScale X ^ (1000 * m)
def appBoundM (m X : ℕ) : ℕ := window X / logScale X ^ (2000 * m)
def progWinM (m X : ℕ) : ℕ := appBoundM m X / 24
def lowFacM (m X : ℕ) : ℕ := logScale X ^ (101 * m)
def upFacM (m X : ℕ) : ℕ := physicalWindow X / logScale X ^ (100 * m)
def majCutM (m X : ℕ) : ℕ := logScale X ^ (18 * m)
noncomputable def pktRadM (m X : ℕ) : ℝ :=
  1 / (appBoundM m X : ℝ) + 1 / (window X : ℝ)
def majArcsM (m X : ℕ) : Set ℝ :=
  GoldbachBlockGeometry.arcs (majCutM m X) (centralWidth X)

/-! ### Interfaces -/

/-- Parametric form of `GoldbachBeaumontCompletion.eventually_typeII_cells`. -/
def typeIICellBound (m : ℕ) : Prop :=
  ∀ᶠ X : ℕ in Filter.atTop, ∀ C ≤ scale X, ∀ j < 3,
    ∀ b ∈ activeChoices (scale X) (mobiusCutoff X) j (Finset.Ioc 0 C),
    ∀ α : ℝ, ∀ a q : ℕ,
    denCutM m X < q →
    q ≤ appBoundM m X → a.Coprime q →
    |α - (a : ℝ) / q| ≤ 1 / ((q : ℝ) * (appBoundM m X : ℝ)) →
    (∃ t ⊆ (slots j).attach,
      (lowFacM m X : ℝ) ≤ ∏ i ∈ t, upper j b i ∧
      (∏ i ∈ t, upper j b i) ≤ (upFacM m X : ℝ)) →
    (∫ θ in α..(α + 1 / (window X : ℝ)),
      ‖boxPrefix (mobiusCutoff X) j b C θ‖ ^ 2) ≤
      (scale X : ℝ) / (logScale X : ℝ) ^ (30 * m)

/-- Parametric form of `GoldbachBeaumontCompletion.residualCells`. -/
def residualCellBound (m : ℕ) : Prop :=
  ∀ᶠ X : ℕ in Filter.atTop, ∀ C ≤ scale X, ∀ j < 3, ∀ b : Choice j,
    ∀ t ⊆ (slots j).attach,
    upperNat b t ≤ logScale X ^ (101 * m) →
    upperNat b t ≤ scale X →
    ((slots j).attach \ t).card ≤ 2 →
    (∀ i ∈ (slots j).attach \ t, i.1 < j + 1) →
    ∀ α : ℝ, ∀ a : ℚ,
    denCutM m X < a.den →
    a.den ≤ appBoundM m X →
    |α - (a : ℝ)| ≤ 1 / ((a.den : ℝ) * (appBoundM m X : ℝ)) →
    (∫ θ in α..(α + 1 / (window X : ℝ)),
      ‖boxPrefix (mobiusCutoff X) j b C θ‖ ^ 2) ≤
      (scale X : ℝ) / (logScale X : ℝ) ^ (30 * m)

/-- Parametric form of `GoldbachBeaumontCompletion.eventually_all_box_cells`. -/
def boxBound (m : ℕ) : Prop :=
  ∀ᶠ X : ℕ in Filter.atTop, ∀ C ≤ scale X, ∀ j < 3,
    ∀ b ∈ activeChoices (scale X) (mobiusCutoff X) j (Finset.Ioc 0 C),
    ∀ α : ℝ, ∀ a q : ℕ,
    denCutM m X < q →
    q ≤ appBoundM m X → a.Coprime q →
    |α - (a : ℝ) / q| ≤ 1 / ((q : ℝ) * (appBoundM m X : ℝ)) →
    (∫ θ in α..(α + 1 / (window X : ℝ)),
      ‖boxPrefix (mobiusCutoff X) j b C θ‖ ^ 2) ≤
      (scale X : ℝ) / (logScale X : ℝ) ^ (30 * m)

/-- Parametric form of `GoldbachBeaumontCompletion.eventually_high_band_cells`. -/
def highBound (m : ℕ) : Prop :=
  ∀ᶠ X : ℕ in Filter.atTop, ∀ L D : ℕ,
    L + D + 1 ≤ scale X →
    ∀ α : ℝ, ∀ a q : ℕ,
    denCutM m X < q →
    q ≤ appBoundM m X → a.Coprime q →
    |α - (a : ℝ) / q| ≤ 1 / ((q : ℝ) * (appBoundM m X : ℝ)) →
    (∫ θ in α..(α + 1 / (window X : ℝ)),
      ‖BulkCircle.S L D θ‖ ^ 2) ≤
      (scale X : ℝ) / (logScale X : ℝ) ^ (3 * m)

/-- Parametric form of `BeaumontLowScales.eventually_low_denominator_cell`. -/
def lowBound (m : ℕ) : Prop :=
  ∀ᶠ X : ℕ in Filter.atTop, ∀ L D q a j : ℕ,
    scale X ≤ 10 * L →
    L + D + 1 ≤ scale X →
    2 * majCutM m X ≤ D →
    0 < q → q ≤ denCutM m X → a ≤ q → a.Coprime q →
    |(j : ℝ) / (window X : ℝ) - (a : ℝ) / (q : ℝ)| ≤
      1 / ((q : ℝ) * (appBoundM m X : ℝ)) →
    (∫ t in ((j : ℝ) / (window X : ℝ))..(((j : ℝ) + 1) / (window X : ℝ)),
      (GoldbachBlockGeometry.arcs (majCutM m X) D)ᶜ.indicator
        (fun t => ‖BulkCircle.S L D t‖ ^ 2) t) ≤
      (scale X : ℝ) / (logScale X : ℝ) ^ (3 * m)

/-- Parametric form of `GoldbachBeaumontFinish.localMinorBound`. -/
def cellBound (m : ℕ) : Prop :=
  ∀ᶠ X : ℕ in Filter.atTop, ∀ y : ℕ, X ≤ y → y ≤ 2 * X → ∀ j < Nat.sqrt X,
    (∫ t in ((j : ℝ) / (Nat.sqrt X : ℝ))..(((j : ℝ) + 1) / (Nat.sqrt X : ℝ)),
      (majArcsM m X)ᶜ.indicator
        (fun u => ‖BulkCircle.S (centralStart X y) (centralWidth X) u‖ ^ 2) t) ≤
      ((3 * X : ℕ) : ℝ) / (logScale X : ℝ) ^ (3 * m)


/-- Parametric version of `BeaumontSmallModuli.energy_charge`: the same three
absorption conditions with the exponents scaled, giving the saving `N / L^K`
for an arbitrary `K`. -/
theorem energy_chargeK (A K : ℕ) (N H Q L D E : ℝ)
    (hN : 0 ≤ N) (hH : 0 < H) (hQ : 0 ≤ Q) (hL : 0 < L)
    (hsmall : 480*Q^3*H*L^(K+2) ≤ N)
    (hbulk : 96*D*Q^3*L^(K+1) ≤ L^A)
    (hdiagonal : 36*Q^2*L^(K+2) ≤ H^2)
    (hE : H^2/4*E ≤
      40*Q^3*H^3*L^2 + 8*D*Q^3*N*H^2*L/L^A + 3*Q^2*N*L^2) :
    E ≤ N/L^K := by
  rw [pow_add] at hsmall hbulk hdiagonal
  have hfirst : (12*L^K)*(40*Q^3*H^3*L^2) ≤ N*H^2 := by
    have hm := mul_le_mul_of_nonneg_right hsmall (sq_nonneg H)
    convert hm using 1 <;> ring
  have hsecond : (12*L^K)*(8*D*Q^3*N*H^2*L/L^A) ≤ N*H^2 := by
    have hm := mul_le_mul_of_nonneg_right hbulk (by positivity : 0 ≤ N*H^2)
    have he : (12*L^K)*(8*D*Q^3*N*H^2*L/L^A) =
        (96*D*Q^3*(L^K*L^1)*(N*H^2))/L^A := by ring
    rw [he]
    apply (div_le_iff₀ (by positivity : 0 < L^A)).2
    convert hm using 1 <;> ring
  have hthird : (12*L^K)*(3*Q^2*N*L^2) ≤ N*H^2 := by
    have hm := mul_le_mul_of_nonneg_right hdiagonal hN
    convert hm using 1 <;> ring
  have hmul := mul_le_mul_of_nonneg_left hE (by positivity : 0 ≤ 12*L^K)
  have hlast : (H^2/4*E)*(12*L^K) ≤ 3*(N*H^2) := by
    nlinarith only [hmul, hfirst, hsecond, hthird]
  apply (le_div_iff₀ (by positivity : 0 < L^K)).2
  apply le_of_mul_le_mul_left (a := 3*H^2) ?_ (by positivity : 0 < 3*H^2)
  nlinarith only [hlast]

/-- Parametric version of `BeaumontSmallModuliPolylog.totalError_small`. -/
theorem totalError_smallK (J A K : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ T : ℕ, ∀ n Q h : ℕ, ∀ δ : ℝ,
      2 ≤ n → 0 < h → h ≤ n → Q ≤ n → T ≤ 2*h →
      (n : ℝ) ≤ (2*(h : ℝ))^3 →
      (Q : ℝ)^2*(n : ℝ)^(4/9 : ℝ) ≤ (h : ℝ) →
      (Q : ℝ) ≤ (Real.log (2*(h : ℝ)))^J →
      0 ≤ δ → 6*(h : ℝ)*δ ≤ 1 → 16 ≤ Real.log (n : ℝ) →
      480*(Q : ℝ)^3*(h : ℝ)*(Real.log (n : ℝ))^(K+2) ≤ (n : ℝ) →
      96*(C*3^A)*(Q : ℝ)^3*(Real.log (n : ℝ))^(K+1) ≤ (Real.log (n : ℝ))^A →
      36*(Q : ℝ)^2*(Real.log (n : ℝ))^(K+2) ≤ (h : ℝ)^2 →
      BeaumontSmallModuliPolylog.totalError n Q δ ≤ (n : ℝ)/(Real.log (n : ℝ))^K := by
  obtain ⟨C,hC,T,hT⟩ := BeaumontSmallModuliPolylog.totalError_bound J A
  refine ⟨C,hC,T,?_⟩
  intro n Q h δ hn hh hhn hQn hTh hcube hscale hQ hd hw hlog hsmall hbulk hdiag
  let L := Real.log (n : ℝ)
  have hL : 16 ≤ L := hlog
  have hL0 : 0 < L := by linarith
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hh0 : 0 < (h : ℝ) := by exact_mod_cast hh
  have hn1 : ((n+1 : ℕ) : ℝ) ≤ 2*(n : ℝ) := by exact_mod_cast (by omega : n+1 ≤ 2*n)
  have hn2 : ((n+1+h : ℕ) : ℝ) ≤ 3*(n : ℝ) := by exact_mod_cast (by omega : n+1+h ≤ 3*n)
  have hlogplus : L+1 ≤ 2*L := by linarith
  have hlogfive0 : 0 ≤ Real.log (5*(n : ℝ)) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 5*n))
  have hlogfive : Real.log (5*(n : ℝ))+1 ≤ 4*L := by
    rw [Real.log_mul (by norm_num) hn0.ne']
    have hf := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5)
    dsimp [L] at *
    linarith
  apply energy_chargeK A K (n : ℝ) (h : ℝ) (Q : ℝ) L (C*3^A)
    (BeaumontSmallModuliPolylog.totalError n Q δ) hn0.le hh0 (by positivity) hL0
    hsmall hbulk hdiag
  apply (hT n Q h δ hn hh hhn hQn hTh hcube hscale hQ hd hw).trans
  calc
    _ ≤ (Q : ℝ)^2*((h : ℝ)*(2*L))*
          (4*(Q : ℝ)*(h : ℝ)^2*(4*L) +
            2*(2*(n : ℝ))*(C*(Q : ℝ)*(h : ℝ)*3^A/L^A) +
            (Q : ℝ)*2*(h : ℝ)^2*(2*L)) +
          (Q : ℝ)^2*(3*(n : ℝ))*L^2 := by
      gcongr
    _ = _ := by ring

/-- The packet radius of the parametric parameters is admissible. -/
theorem pktRadM_bounds (m X : ℕ) (hR : 4 ≤ appBoundM m X) :
    0 ≤ pktRadM m X ∧ pktRadM m X ≤ 1/2 ∧
      6*(progWinM m X : ℝ)*pktRadM m X ≤ 1 := by
  have hRH : appBoundM m X ≤ window X := Nat.div_le_self _ _
  have hRp : 0 < (appBoundM m X : ℝ) :=
    by exact_mod_cast (by omega : 0 < appBoundM m X)
  have hHp : 0 < (window X : ℝ) := by exact_mod_cast (by omega : 0 < window X)
  have hRHr : (appBoundM m X : ℝ) ≤ window X := by exact_mod_cast hRH
  have hR4 : (4 : ℝ) ≤ appBoundM m X := by exact_mod_cast hR
  have hrec : 1/(window X : ℝ) ≤ 1/(appBoundM m X : ℝ) :=
    one_div_le_one_div_of_le hRp hRHr
  have hδ : pktRadM m X ≤ 2/(appBoundM m X : ℝ) := by
    dsimp [pktRadM]
    calc
      1/(appBoundM m X : ℝ)+1/(window X : ℝ) ≤
          1/(appBoundM m X : ℝ)+1/(appBoundM m X : ℝ) := add_le_add le_rfl hrec
      _ = _ := by ring
  have hhR : 24*(progWinM m X : ℝ) ≤ (appBoundM m X : ℝ) := by
    exact_mod_cast Nat.mul_div_le (appBoundM m X) 24
  refine ⟨by unfold pktRadM; positivity, ?_, ?_⟩
  · exact hδ.trans ((div_le_iff₀ hRp).2 (by linarith))
  · calc
      _ ≤ 6*(progWinM m X : ℝ)*(2/(appBoundM m X : ℝ)) := by
        gcongr
      _ ≤ 1 := by
        rw [← mul_div_assoc]
        exact (div_le_iff₀ hRp).2 (by nlinarith)

/-- Parametric version of `BeaumontLowScales.eventually_prefix_error`. -/
theorem prefix_errorM (m : ℕ) (hm : 1 ≤ m) :
    ∀ᶠ X : ℕ in Filter.atTop, ∀ n : ℕ, scale X ≤ 10*n → n ≤ scale X →
      BeaumontSmallModuliPolylog.totalError n (denCutM m X) (pktRadM m X) ≤
        (8:ℝ)^(4*m) * (scale X : ℝ) / (logScale X : ℝ)^(4*m) := by
  obtain ⟨C,hC,T,hT⟩ := totalError_smallK (2000*m) (12000*m) (4*m)
  have hgC : ∀ᶠ X : ℕ in Filter.atTop,
      8*(96*(C*3^(12000*m))) ≤ (logScale X : ℝ) :=
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp logScale_tendsto).eventually_ge_atTop _
  have hpowM : ∀ᶠ X : ℕ in Filter.atTop,
      (X : ℝ)^(17/36 : ℝ) ≤ (progWinM m X : ℝ) := by
    simpa only [progWinM, appBoundM, Nat.div_div_eq_div_mul] using
      BeaumontLowScales.eventually_divided_window_power (2000*m)
  filter_upwards [hpowM,
      logScale_tendsto.eventually_ge_atTop (max 1000000 T),
      eventually_ge_atTop (100 : ℕ), hgC,
      eventually_mul_logScale_power_le_rpow 3 (by norm_num) (2000*m) (1/36) (by norm_num),
      eventually_mul_logScale_power_le_rpow 1600 (by norm_num) (3006*m) (1/2) (by norm_num),
      eventually_mul_logScale_power_le_rpow 6 (by norm_num) (1003*m) (17/36) (by norm_num)]
    with X hpow hg hX hgC hAP hEP hDG
  intro n hnlo hnhi
  let g : ℝ := logScale X
  let h : ℝ := progWinM m X
  let L : ℝ := Real.log (n : ℝ)
  have hgN : 1000000 ≤ logScale X := (le_max_left _ _).trans hg
  have hgT : T ≤ logScale X := (le_max_right _ _).trans hg
  have hgR : (1000000 : ℝ) ≤ g := by dsimp [g]; exact_mod_cast hgN
  have hg0 : 0 < g := by linarith only [hgR]
  have hg1 : 1 ≤ g := by linarith only [hgR]
  have hXp : 0 < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
  have hn : 2 ≤ n := by dsimp [scale] at hnlo; omega
  have hnp : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hnlor : 3*(X : ℝ) ≤ 10*(n : ℝ) := by exact_mod_cast hnlo
  have hnhir : (n : ℝ) ≤ 3*(X : ℝ) := by exact_mod_cast hnhi
  obtain ⟨hgL,hLg⟩ := BeaumontLowScales.prefix_log_bounds hX (by omega : 32 ≤ logScale X)
    hnlo hnhi
  change g ≤ 8*L at hgL
  change L ≤ g at hLg
  have hL : 16 ≤ L := by linarith only [hgR,hgL]
  have hL0 : 0 < L := by linarith only [hL]
  have hL1 : 1 ≤ L := by linarith only [hL]
  have hpow1 : 1 ≤ (X : ℝ)^(17/36 : ℝ) := Real.one_le_rpow hX1 (by norm_num)
  have hh1 : 1 ≤ h := hpow1.trans hpow
  have hh0 : 0 < h := by linarith only [hh1]
  have hh : 0 < progWinM m X := by
    have he : (0 : ℝ) < progWinM m X := hh0
    exact_mod_cast he
  have hH10 : 10 ≤ window X := Nat.le_sqrt'.mpr (by norm_num; exact hX)
  have hHsq := Nat.sqrt_le' X
  have hHn : window X ≤ n := by
    dsimp [window] at hH10 hHsq ⊢
    dsimp [scale] at hnlo
    nlinarith only [hH10,hHsq,hnlo]
  have hprogW : progWinM m X ≤ window X :=
    (Nat.div_le_self _ _).trans (Nat.div_le_self _ _)
  have hhn : progWinM m X ≤ n := hprogW.trans hHn
  have hQc : (denCutM m X : ℝ) = g^(1000*m) := by
    simp only [denCutM,Nat.cast_pow,g]
  have hQh : (denCutM m X : ℝ) ≤ h := by
    rw [hQc]
    have hmono := pow_le_pow_right₀ hg1 (by omega : 1000*m ≤ 1003*m)
    have hcap : g^(1003*m) ≤ (X : ℝ)^(17/36 : ℝ) := by
      change 6*g^(1003*m) ≤ _ at hDG
      linarith only [hDG,pow_nonneg hg0.le (1003*m)]
    exact hmono.trans (hcap.trans hpow)
  have hQhn : denCutM m X ≤ progWinM m X := by
    have he : (denCutM m X : ℝ) ≤ (progWinM m X : ℝ) := hQh
    exact_mod_cast he
  have hQn : denCutM m X ≤ n := hQhn.trans hhn
  have hgQ : logScale X ≤ denCutM m X := by
    dsimp [denCutM]
    exact Nat.le_self_pow (by omega : 1000*m ≠ 0) _
  have hTh : T ≤ 2*progWinM m X := by
    have := hgT.trans (hgQ.trans hQhn)
    omega
  have hroot := BeaumontLowScales.window_root_bounds (by omega : 1 ≤ X)
  have hhW : h ≤ (window X : ℝ) := by
    change (progWinM m X : ℝ) ≤ (window X : ℝ)
    exact_mod_cast hprogW
  have hhroot : h ≤ (X : ℝ)^(1/2 : ℝ) := hhW.trans hroot.1
  have hcubelow : (X : ℝ)^(1/3 : ℝ) ≤ h :=
    (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (1/3 : ℝ) ≤ 17/36)).trans hpow
  have hcubeX : (X : ℝ) ≤ h^3 := by
    have hp := pow_le_pow_left₀ (Real.rpow_nonneg hXp.le (1/3 : ℝ)) hcubelow 3
    have he : ((X : ℝ)^(1/3 : ℝ))^3 = (X : ℝ) := by
      simpa only [one_div,Nat.cast_ofNat] using
        Real.rpow_inv_natCast_pow hXp.le (by norm_num : (3 : ℕ) ≠ 0)
    rwa [he] at hp
  have hcube : (n : ℝ) ≤ (2*h)^3 := by
    nlinarith only [hnhir,hcubeX,pow_nonneg hh0.le 3]
  have hnpow : (n : ℝ)^(4/9 : ℝ) ≤ 3*(X : ℝ)^(4/9 : ℝ) := by
    calc
      _ ≤ (3*(X : ℝ))^(4/9 : ℝ) := Real.rpow_le_rpow hnp.le hnhir (by norm_num)
      _ = (3 : ℝ)^(4/9 : ℝ)*(X : ℝ)^(4/9 : ℝ) := Real.mul_rpow (by norm_num) hXp.le
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.rpow_le_self_of_one_le (by norm_num : (1 : ℝ) ≤ 3) (by norm_num))
        (Real.rpow_nonneg hXp.le _)
  have hAP' := mul_le_mul_of_nonneg_right hAP (Real.rpow_nonneg hXp.le (4/9 : ℝ))
  rw [← Real.rpow_add hXp] at hAP'
  norm_num only [show (1/36 : ℝ)+4/9 = 17/36 by norm_num] at hAP'
  have hg2 : (g^(1000*m))^2 = g^(2000*m) := by
    rw [← pow_mul, show (1000*m)*2 = 2000*m by ring]
  have hg3 : (g^(1000*m))^3 = g^(3000*m) := by
    rw [← pow_mul, show (1000*m)*3 = 3000*m by ring]
  have hg2' : (g^(1003*m))^2 = g^(2006*m) := by
    rw [← pow_mul, show (1003*m)*2 = 2006*m by ring]
  have hpowL : L^(4*m+2) ≤ g^(4*m+2) := pow_le_pow_left₀ hL0.le hLg (4*m+2)
  have hscale : (denCutM m X : ℝ)^2*(n : ℝ)^(4/9 : ℝ) ≤ h := by
    rw [hQc]
    calc
      _ ≤ (g^(1000*m))^2*(3*(X : ℝ)^(4/9 : ℝ)) :=
        mul_le_mul_of_nonneg_left hnpow (by positivity)
      _ = (3*g^(2000*m))*(X : ℝ)^(4/9 : ℝ) := by rw [hg2]; ring
      _ ≤ (X : ℝ)^(17/36 : ℝ) := hAP'
      _ ≤ h := hpow
  have hloghx := Real.log_le_log (Real.rpow_pos_of_pos hXp _) hcubelow
  rw [Real.log_rpow hXp] at hloghx
  have hglog := logScale_le_four_log (by omega : 4 ≤ X)
  change g ≤ _ at hglog
  have hghlog : g ≤ 12*Real.log h := by linarith only [hloghx,hglog]
  have hlogh : 12 ≤ Real.log h := by linarith only [hghlog,hgR]
  have hlog2h := Real.log_le_log hh0 (show h ≤ 2*h by linarith only [hh0])
  have hglog2sq : g ≤ (Real.log (2*h))^2 := by
    nlinarith only [hghlog,hlogh,hlog2h,sq_nonneg (Real.log (2*h)-12)]
  have hQlog : (denCutM m X : ℝ) ≤ (Real.log (2*h))^(2000*m) := by
    rw [hQc]
    have he := pow_le_pow_left₀ hg0.le hglog2sq (1000*m)
    have hkm : 2*(1000*m) = 2000*m := by ring
    simpa only [← pow_mul, hkm] using he
  have hR : 4 ≤ appBoundM m X := by
    have hd : 24*progWinM m X ≤ appBoundM m X := Nat.mul_div_le (appBoundM m X) 24
    omega
  obtain ⟨hδ,hδhalf,hw⟩ := pktRadM_bounds m X hR
  have hsmall : 480*(denCutM m X : ℝ)^3*h*L^(4*m+2) ≤ (n : ℝ) := by
    have hcap := mul_le_mul_of_nonneg_right hEP (Real.rpow_nonneg hXp.le (1/2 : ℝ))
    have hroot_sq : ((X : ℝ)^(1/2 : ℝ))^2 = (X : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.sq_sqrt hXp.le
    have hcap' : 1600*g^(3006*m)*(X : ℝ)^(1/2 : ℝ) ≤ (X : ℝ) := by
      simpa only [g, ← pow_two, hroot_sq] using hcap
    have hexp : g^(3000*m)*g^(4*m+2) ≤ g^(3006*m) := by
      rw [← pow_add]
      exact pow_le_pow_right₀ hg1 (by omega)
    have h1 : h*L^(4*m+2) ≤ ((X : ℝ)^(1/2 : ℝ))*g^(4*m+2) :=
      mul_le_mul hhroot hpowL (by positivity) (by positivity)
    calc
      _ = 480*(denCutM m X : ℝ)^3*(h*L^(4*m+2)) := by ring
      _ ≤ 480*(g^(1000*m))^3*(((X : ℝ)^(1/2 : ℝ))*g^(4*m+2)) := by
        rw [hQc]
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 480*(g^(3000*m)*g^(4*m+2))*((X : ℝ)^(1/2 : ℝ)) := by rw [hg3]; ring
      _ ≤ 480*g^(3006*m)*((X : ℝ)^(1/2 : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp (by norm_num))
          (Real.rpow_nonneg hXp.le _)
      _ ≤ (n : ℝ) := by nlinarith only [hcap',hnlor]
  have hbulk : 96*(C*3^(12000*m))*(denCutM m X : ℝ)^3*L^(4*m+1) ≤ L^(12000*m) := by
    have hgLsq : g ≤ L^2 := by nlinarith only [hgL,hL,sq_nonneg (L-8)]
    have hPcube : (denCutM m X : ℝ)^3 ≤ L^(6000*m) := by
      rw [hQc, hg3]
      have hp := pow_le_pow_left₀ hg0.le hgLsq (3000*m)
      have hkm : 2*(3000*m) = 6000*m := by ring
      simpa only [← pow_mul, hkm] using hp
    have hK : 96*(C*3^(12000*m)) ≤ L := by
      change 8*(96*(C*3^(12000*m))) ≤ g at hgC
      exact le_of_mul_le_mul_left (hgC.trans hgL) (by norm_num : (0 : ℝ) < 8)
    have h1 : 96*(C*3^(12000*m))*(denCutM m X : ℝ)^3 ≤ L*L^(6000*m) :=
      mul_le_mul hK hPcube (by positivity) hL0.le
    calc
      _ = (96*(C*3^(12000*m))*(denCutM m X : ℝ)^3)*L^(4*m+1) := by ring
      _ ≤ (L*L^(6000*m))*L^(4*m+1) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = L^(6000*m+1)*L^(4*m+1) := by rw [pow_add L (6000*m) 1, pow_one]; ring
      _ = L^((6000*m+1)+(4*m+1)) := by rw [← pow_add]
      _ ≤ _ := pow_le_pow_right₀ hL1 (by omega)
  have hdiag : 36*(denCutM m X : ℝ)^2*L^(4*m+2) ≤ h^2 := by
    have hbase : 6*g^(1003*m) ≤ h := hDG.trans hpow
    have hexp : g^(2000*m)*g^(4*m+2) ≤ g^(2006*m) := by
      rw [← pow_add]
      exact pow_le_pow_right₀ hg1 (by omega)
    calc
      _ ≤ 36*(g^(1000*m))^2*g^(4*m+2) := by
        rw [hQc]
        exact mul_le_mul_of_nonneg_left hpowL (by positivity)
      _ = 36*(g^(2000*m)*g^(4*m+2)) := by rw [hg2]; ring
      _ ≤ 36*g^(2006*m) := mul_le_mul_of_nonneg_left hexp (by norm_num)
      _ = (6*g^(1003*m))^2 := by rw [← hg2']; ring
      _ ≤ h^2 := pow_le_pow_left₀ (by positivity) hbase 2
  have herr := hT n (denCutM m X) (progWinM m X) (pktRadM m X)
    hn hh hhn hQn hTh hcube hscale hQlog hδ hw hL hsmall hbulk hdiag
  apply herr.trans
  have hgpow := pow_le_pow_left₀ hg0.le hgL (4*m)
  have hgp : 0 < g^(4*m) := by positivity
  have hLp : 0 < L^(4*m) := by positivity
  apply (div_le_div_iff₀ hLp hgp).2
  have hNn : (n : ℝ) ≤ (scale X : ℝ) := by exact_mod_cast hnhi
  change (n : ℝ)*g^(4*m) ≤ (8:ℝ)^(4*m) * (scale X : ℝ)*L^(4*m)
  calc
    _ ≤ (n : ℝ)*(8*L)^(4*m) := mul_le_mul_of_nonneg_left hgpow hnp.le
    _ ≤ (scale X : ℝ)*(8*L)^(4*m) := mul_le_mul_of_nonneg_right hNn (by positivity)
    _ = _ := by rw [mul_pow]; ring
/-! ### Parametric geometry (adapted from `BeaumontHighScales`) -/

lemma eventually_upper_powerM (m : ℕ) :
    ∀ᶠ X : ℕ in atTop, (X : ℝ)^(17/36 : ℝ) ≤ (upFacM m X : ℝ) := by
  simpa only [upFacM, physicalWindow, Nat.div_div_eq_div_mul, Nat.mul_comm] using
    BeaumontLowScales.eventually_divided_window_power (100*m)

lemma eventually_progression_powerM (m : ℕ) :
    ∀ᶠ X : ℕ in atTop, (X : ℝ)^(17/36 : ℝ) ≤ (progWinM m X : ℝ) := by
  simpa only [progWinM, appBoundM, Nat.div_div_eq_div_mul, Nat.mul_comm] using
    BeaumontLowScales.eventually_divided_window_power (2000*m)

lemma rational_separation_scaleM {X m : ℕ} (hm : 1 ≤ m) (hg : 2 ≤ logScale X) :
    4*denCutM m X*appBoundM m X ≤ window X := by
  dsimp only [denCutM, appBoundM]
  have hpow : 4 ≤ logScale X^(1000*m) := by
    calc
      _ ≤ logScale X^2 := by nlinarith
      _ ≤ _ := pow_le_pow_right₀ (by omega : 1 ≤ logScale X) (by omega : 2 ≤ 1000*m)
  have hsq : 4*logScale X^(1000*m) ≤ logScale X^(2000*m) := by
    have h2 : 4*logScale X^(1000*m) ≤ (logScale X^(1000*m))^2 := by
      rw [pow_two]; exact Nat.mul_le_mul_right _ hpow
    have h3 : (logScale X^(1000*m))^2 = logScale X^(2000*m) := by
      rw [← pow_mul]; congr 1; omega
    rwa [h3] at h2
  have hdiv : logScale X^(2000*m)*(window X/logScale X^(2000*m)) ≤ window X :=
    Nat.mul_div_le (window X) (logScale X^(2000*m))
  exact (Nat.mul_le_mul_right (window X/logScale X^(2000*m)) hsq).trans hdiv

lemma eventually_grouping_geomM (m : ℕ) (hm : 1 ≤ m) :
    ∀ᶠ X : ℕ in atTop,
      lowFacM m X ^ 2 ≤ upFacM m X ∧
      64*scale X < upFacM m X ^ 3 ∧
      2*⌊(scale X : ℝ)^(1/3 : ℝ)⌋₊ ≤ upFacM m X ∧
      4*denCutM m X*appBoundM m X ≤ window X ∧
      2*denCutM m X ≤ appBoundM m X := by
  filter_upwards [eventually_upper_powerM m,
      eventually_mul_logScale_power_le_rpow 1 (by norm_num) (202*m) (17/36) (by norm_num),
      eventually_mul_logScale_power_le_rpow 384 (by norm_num) 0 (5/12) (by norm_num),
      eventually_mul_logScale_power_le_rpow 6 (by norm_num) 0 (5/36) (by norm_num),
      eventually_mul_logScale_power_le_rpow 1 (by norm_num) (1000*m) (17/36) (by norm_num),
      eventually_progression_powerM m,
      logScale_tendsto.eventually_ge_atTop 2, eventually_ge_atTop (1 : ℕ)]
    with X hB hApow hlarge hroot hQ hprog hg hX
  have hXp : 0 < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX0 : 0 ≤ (X : ℝ) := hXp.le
  have hN : (scale X : ℝ) = 3*(X : ℝ) := by simp [scale]
  have hA' : lowFacM m X^2 ≤ upFacM m X := by
    have ha : (logScale X : ℝ)^(202*m) ≤ (upFacM m X : ℝ) := by
      simpa only [one_mul] using hApow.trans hB
    have hcast : ((lowFacM m X^2 : ℕ) : ℝ) = (logScale X : ℝ)^(202*m) := by
      simp only [lowFacM, Nat.cast_pow, ← pow_mul]
      rw [show (101*m)*2 = 202*m by omega]
    have h2 : ((lowFacM m X^2 : ℕ) : ℝ) ≤ (upFacM m X : ℝ) := by rw [hcast]; exact ha
    exact_mod_cast h2
  have hB0 : 0 ≤ (upFacM m X : ℝ) := by positivity
  have hBcube := pow_le_pow_left₀ (Real.rpow_nonneg hX0 _) hB 3
  have hBcube' : (X : ℝ)^(17/12 : ℝ) ≤ (upFacM m X : ℝ)^3 := by
    simpa only [← Real.rpow_mul_natCast hX0, Nat.cast_ofNat,
      show (17/36 : ℝ)*3 = 17/12 by norm_num] using hBcube
  have hlarge' : 384 ≤ (X : ℝ)^(5/12 : ℝ) := by simpa using hlarge
  have hlargeX := mul_le_mul_of_nonneg_right hlarge' hX0
  have hprod : (X : ℝ)^(5/12 : ℝ)*(X : ℝ) = (X : ℝ)^(17/12 : ℝ) := by
    conv_lhs => rhs; rw [← Real.rpow_one (X : ℝ)]
    rw [← Real.rpow_add hXp]
    congr 1
    norm_num
  rw [hprod] at hlargeX
  have hcube : 64*scale X < upFacM m X^3 := by
    have h : 192*(X : ℝ) < (upFacM m X : ℝ)^3 := by
      linarith [hlargeX.trans hBcube']
    have hh : 64*(scale X:ℝ)<(upFacM m X:ℝ)^3 := by rw [hN]; nlinarith only [h]
    exact_mod_cast hh
  have hroot' : 6 ≤ (X : ℝ)^(5/36 : ℝ) := by simpa using hroot
  have hrootX := mul_le_mul_of_nonneg_right hroot' (Real.rpow_nonneg hX0 (1/3 : ℝ))
  rw [← Real.rpow_add hXp] at hrootX
  norm_num only [show (5/36 : ℝ)+1/3 = 17/36 by norm_num] at hrootX
  have hcut : ((⌊(scale X : ℝ)^(1/3 : ℝ)⌋₊ : ℕ) : ℝ) ≤
      3*(X : ℝ)^(1/3 : ℝ) := by
    calc
      _ ≤ (scale X : ℝ)^(1/3 : ℝ) := Nat.floor_le (by positivity)
      _ = (3 : ℝ)^(1/3 : ℝ)*(X : ℝ)^(1/3 : ℝ) := by rw [hN,Real.mul_rpow (by norm_num) hX0]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.rpow_le_self_of_one_le (by norm_num : (1 : ℝ) ≤ 3) (by norm_num))
        (Real.rpow_nonneg hX0 _)
  have hcut' : 2*⌊(scale X : ℝ)^(1/3 : ℝ)⌋₊ ≤ upFacM m X := by
    have ht : 2*((⌊(scale X : ℝ)^(1/3 : ℝ)⌋₊ : ℕ) : ℝ) ≤ (upFacM m X : ℝ) := by
      linarith [hrootX.trans hB]
    exact_mod_cast ht
  have hQh : denCutM m X ≤ progWinM m X := by
    exact_mod_cast (by simpa only [one_mul,denCutM,Nat.cast_pow] using hQ.trans hprog :
      (denCutM m X : ℝ) ≤ (progWinM m X : ℝ))
  have hqR : 2*denCutM m X ≤ appBoundM m X := by
    have hr : 24*(appBoundM m X/24) ≤ appBoundM m X :=
      Nat.mul_div_le (appBoundM m X) 24
    dsimp only [progWinM] at hQh
    omega
  exact ⟨hA',hcube,hcut',rational_separation_scaleM hm hg,hqR⟩

lemma eventually_aux_geomM (m : ℕ) (hm : 1 ≤ m) :
    ∀ᶠ X : ℕ in atTop,
      0 < physicalWindow X ∧
      (appBoundM m X : ℝ)*(logScale X : ℝ)^(100*m) ≤ (physicalWindow X : ℝ) ∧
      4*logScale X^(12*m) ≤ window X ∧
      6*(physicalWindow X : ℝ)/(window X : ℝ) ≤ 1 := by
  filter_upwards [eventually_grouping_geomM m hm,
      eventually_auxiliary_geometry,
      logScale_tendsto.eventually_ge_atTop 24] with X hgeom haux hg
  have hg1 : 1 ≤ logScale X := (by decide : 1 ≤ 24).trans hg
  have hR1 : 1 ≤ appBoundM m X := by
    have hQpos : 0 < denCutM m X := pow_pos (logScale_pos X) _
    have h2 : denCutM m X ≤ appBoundM m X :=
      (Nat.le_mul_of_pos_left (denCutM m X) (by decide : 0 < 2)).trans hgeom.2.2.2.2
    omega
  have hQH : denCutM m X ≤ window X :=
    ((Nat.le_mul_of_pos_left (denCutM m X) (by decide : 0 < 2)).trans
      hgeom.2.2.2.2).trans (Nat.div_le_self _ _)
  have hpow : 24*logScale X^(100*m) ≤ logScale X^(2000*m) := by
    calc
      _ ≤ logScale X*logScale X^(100*m) := Nat.mul_le_mul_right _ hg
      _ = logScale X^(100*m+1) := (pow_succ' (logScale X) (100*m)).symm
      _ ≤ _ := pow_le_pow_right₀ hg1 (by omega : 100*m+1 ≤ 2000*m)
  have hdiv : logScale X^(2000*m)*appBoundM m X ≤ window X :=
    Nat.mul_div_le (window X) (logScale X^(2000*m))
  have hprod : appBoundM m X*logScale X^(100*m) ≤ physicalWindow X := by
    apply (Nat.le_div_iff_mul_le (by norm_num : 0 < 24)).2
    calc
      _ = (24*logScale X^(100*m))*appBoundM m X := by ac_rfl
      _ ≤ logScale X^(2000*m)*appBoundM m X := Nat.mul_le_mul_right _ hpow
      _ ≤ window X := hdiv
  have h12 : 4*logScale X^(12*m) ≤ window X := by
    calc
      _ ≤ logScale X*logScale X^(12*m) := Nat.mul_le_mul_right _ ((by decide : 4 ≤ 24).trans hg)
      _ = logScale X^(12*m+1) := (pow_succ' (logScale X) (12*m)).symm
      _ ≤ logScale X^(1000*m) := pow_le_pow_right₀ hg1 (by omega : 12*m+1 ≤ 1000*m)
      _ ≤ window X := by simpa only [denCutM] using hQH
  refine ⟨haux.1, by exact_mod_cast hprod, h12, haux.2.2.2⟩

lemma eventually_residual_geomM (m : ℕ) (hm : 1 ≤ m) :
    ∀ᶠ X : ℕ in atTop,
      logScale X ^ (5000*m) ≤ window X ∧
      window X^2 ≤ scale X ∧ scale X ≤ 12*window X^2 ∧
      (window X : ℝ)/(2*(logScale X : ℝ)^(2000*m)) ≤ (appBoundM m X : ℝ) ∧
      appBoundM m X ≤ window X ∧
      1+Real.log (64*(scale X : ℝ)) ≤ (logScale X : ℝ) := by
  filter_upwards [eventually_grouping_geomM m hm, eventually_logScale_power_le (10000*m),
      logScale_tendsto.eventually_ge_atTop 32, eventually_ge_atTop (1 : ℕ)]
    with X hgeom hpower hg hX
  have hgpos : 0 < logScale X := logScale_pos X
  have hgposr : (0 : ℝ) < logScale X := by exact_mod_cast hgpos
  have hH : logScale X^(5000*m) ≤ window X := by
    change logScale X^(5000*m) ≤ Nat.sqrt X
    apply Nat.le_sqrt'.2
    rw [← pow_mul, show (5000*m)*2 = 10000*m by omega]
    exact hpower
  have hH1 : 1 ≤ window X := Nat.le_sqrt'.2 (by simpa using hX)
  have hsq : window X^2 ≤ X := Nat.sqrt_le' X
  have hsuc : X < (window X+1)^2 := Nat.lt_succ_sqrt' X
  have hNlo : window X^2 ≤ scale X :=
    hsq.trans (Nat.le_mul_of_pos_left X (by decide : 0 < 3))
  have hNhi : scale X ≤ 12*window X^2 := by
    have hww : window X ≤ window X^2 := Nat.le_self_pow (by decide : 2 ≠ 0) _
    change 3*X ≤ 12*window X^2
    nlinarith only [hsuc,hH1,hww]
  have hR1 : 1 ≤ appBoundM m X := by
    have hQpos : 0 < denCutM m X := pow_pos hgpos _
    have h2 : denCutM m X ≤ appBoundM m X :=
      (Nat.le_mul_of_pos_left (denCutM m X) (by decide : 0 < 2)).trans hgeom.2.2.2.2
    omega
  have hf : (window X : ℝ) < (logScale X : ℝ)^(2000*m)*
      ((appBoundM m X : ℝ)+1) := by
    exact_mod_cast Nat.lt_mul_div_succ (window X)
      (show 0 < logScale X^(2000*m) from pow_pos hgpos (2000*m))
  have hR1r : (1 : ℝ) ≤ appBoundM m X := by exact_mod_cast hR1
  have hden : 0 < (logScale X : ℝ)^(2000*m) := pow_pos hgposr _
  have hRlo : (window X : ℝ)/(2*(logScale X : ℝ)^(2000*m)) ≤ (appBoundM m X : ℝ) := by
    apply (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hden)).2
    have hmul := mul_le_mul_of_nonneg_left
      (show (appBoundM m X : ℝ)+1 ≤ 2*(appBoundM m X : ℝ) by linarith only [hR1r]) hden.le
    calc
      (window X : ℝ) ≤ (logScale X : ℝ)^(2000*m)*(2*(appBoundM m X : ℝ)) := hf.le.trans hmul
      _ = (appBoundM m X : ℝ)*(2*(logScale X : ℝ)^(2000*m)) := by ac_rfl
  exact ⟨hH,hNlo,hNhi,hRlo,Nat.div_le_self _ _, natural_log_margin hX hg⟩

/-! ### The four interfaces -/

theorem typeII_cells (m : ℕ) (hm : 1 ≤ m) : typeIICellBound m := by
  unfold typeIICellBound
  filter_upwards [eventually_aux_geomM m hm,
    logScale_tendsto.eventually_ge_atTop 128, eventually_ge_atTop (1:ℕ)] with X haux hg hX
  intro C hCN j hj b hb α a q hqlo hqhi hc ha ht
  obtain ⟨t,ht,hlo,hhi⟩ := ht
  have hq : 0 < q := (pow_pos (logScale_pos X) (1000*m)).trans hqlo
  have hRp : 0 < (appBoundM m X : ℝ) := by exact_mod_cast hq.trans_le hqhi
  have hqr : 0 < (q:ℝ) := by exact_mod_cast hq
  have hgL : (128:ℝ) ≤ logScale X := by exact_mod_cast hg
  have hgL1 : (1:ℝ) ≤ logScale X := by linarith
  have hgmL : (logScale X : ℝ) ≤ (logScale X : ℝ)^m := by
    exact_mod_cast Nat.le_self_pow (by omega : m ≠ 0) (logScale X)
  have hgR : (128:ℝ) ≤ (logScale X : ℝ)^m := hgL.trans hgmL
  have happ : |α-(a:ℝ)/q| ≤ 1/(q:ℝ)^2 := by
    apply ha.trans
    apply one_div_le_one_div_of_le (by positivity)
    have hh : (q:ℝ) ≤ appBoundM m X := by exact_mod_cast hqhi
    nlinarith only [hh,hqr]
  have hwidth : 6*(physicalWindow X:ℝ)*(1/(window X:ℝ)) ≤ 1 := by
    simpa only [mul_one_div] using haux.2.2.2
  have hlo' : ((logScale X:ℝ)^m)^101 ≤ ∏ i ∈ t, upper j b i := by
    have h1 : ((logScale X:ℝ)^m)^101 = (logScale X:ℝ)^(101*m) := by
      rw [← pow_mul, Nat.mul_comm m 101]
    rw [h1]
    simpa only [lowFacM, Nat.cast_pow] using hlo
  have hbound : (upFacM m X : ℝ)*(logScale X : ℝ)^(100*m) ≤ (physicalWindow X : ℝ) := by
    have hh : upFacM m X*logScale X^(100*m) ≤ physicalWindow X :=
      Nat.div_mul_le_self (physicalWindow X) (logScale X^(100*m))
    exact_mod_cast hh
  have hhi' : (∏ i ∈ t,upper j b i)*((logScale X:ℝ)^m)^100 ≤ (physicalWindow X:ℝ) := by
    have h1 : ((logScale X:ℝ)^m)^100 = (logScale X:ℝ)^(100*m) := by
      rw [← pow_mul, Nat.mul_comm m 100]
    rw [h1]
    exact (mul_le_mul_of_nonneg_right hhi (by positivity)).trans hbound
  have hqlo' : ((logScale X:ℝ)^m)^100 ≤ (q:ℝ) := by
    have h1 : ((logScale X:ℝ)^m)^100 = (logScale X:ℝ)^(100*m) := by
      rw [← pow_mul, Nat.mul_comm m 100]
    rw [h1]
    have h2 : (logScale X:ℝ)^(100*m) ≤ (logScale X:ℝ)^(1000*m) :=
      pow_le_pow_right₀ hgL1 (by omega : 100*m ≤ 1000*m)
    have h3 : (logScale X:ℝ)^(1000*m) ≤ (q:ℝ) := by
      have h4 : logScale X^(1000*m) ≤ q := hqlo.le
      exact_mod_cast h4
    exact h2.trans h3
  have hqhi' : (q:ℝ)*((logScale X:ℝ)^m)^100 ≤ (physicalWindow X:ℝ) := by
    have h1 : ((logScale X:ℝ)^m)^100 = (logScale X:ℝ)^(100*m) := by
      rw [← pow_mul, Nat.mul_comm m 100]
    rw [h1]
    have h2 : (q:ℝ) ≤ appBoundM m X := by exact_mod_cast hqhi
    exact (mul_le_mul_of_nonneg_right h2 (by positivity)).trans haux.2.1
  have hlogq : 1+Real.log (2*(q:ℝ)) ≤ (logScale X:ℝ)^m := by
    have hqH : q ≤ window X := hqhi.trans (Nat.div_le_self _ _)
    have hqN : q ≤ scale X := hqH.trans
      ((Nat.sqrt_le_self X).trans (by exact Nat.le_mul_of_pos_left X (by decide : 0 < 3)))
    have hqr' : (q:ℝ) ≤ (scale X:ℝ) := by exact_mod_cast hqN
    have hn := natural_log_margin hX ((by decide : 32 ≤ 128).trans hg)
    have hN0 : (0:ℝ) ≤ scale X := Nat.cast_nonneg _
    have hl := Real.log_le_log (show 0 < 2*(q:ℝ) by positivity)
      (show 2*(q:ℝ) ≤ 64*(scale X:ℝ) by linarith [hqr'])
    linarith only [hn,hl,hgmL]
  have hlogN : 1+Real.log (64*(scale X:ℝ)) ≤ (logScale X:ℝ)^m :=
    (natural_log_margin hX ((by decide : 32 ≤ 128).trans hg)).trans hgmL
  have hlo' : ((logScale X:ℝ)^m)^101 ≤ ∏ i ∈ t, upper j b i := by
    have h1 : ((logScale X:ℝ)^m)^101 = (logScale X:ℝ)^(101*m) := by
      rw [← pow_mul, Nat.mul_comm m 101]
    have h2 : (lowFacM m X : ℝ) = (logScale X : ℝ)^(101*m) := by
      simp only [lowFacM, Nat.cast_pow]
    rw [h1]
    rw [h2] at hlo
    exact hlo
  have hres := typeII_box_cell hj b hb hCN t ht α (1/(window X:ℝ)) ((logScale X:ℝ)^m)
    hgR haux.1 hq (by positivity) hwidth (a:ℤ) hc.isCoprime
    (by simpa using happ) hlo' hhi' hqlo' hqhi' hlogq hlogN
  have h30 : ((logScale X:ℝ)^m)^30 = (logScale X:ℝ)^(30*m) := by
    rw [← pow_mul, Nat.mul_comm m 30]
  simpa only [h30] using hres

theorem residual_cells (m : ℕ) (hm : 1 ≤ m) : residualCellBound m := by
  unfold residualCellBound
  filter_upwards [eventually_grouping_geomM m hm, eventually_residual_geomM m hm,
    logScale_tendsto.eventually_ge_atTop 1000000, eventually_ge_atTop (1:ℕ)]
    with X hgeom hrgeom hg hX
  intro C hCN j hj b t ht hU hUN hcard hsmooth α a hQq hqR happ
  have hN : 1 ≤ scale X := hX.trans (Nat.le_mul_of_pos_left X (by decide : 0 < 3))
  have hRN : appBoundM m X ≤ scale X := hrgeom.2.2.2.2.1.trans
    ((Nat.sqrt_le_self X).trans (by exact Nat.le_mul_of_pos_left X (by decide : 0 < 3)))
  set g : ℕ := logScale X ^ m with hgdef
  have hg' : 1000000 ≤ g := by
    rw [hgdef]
    exact hg.trans (Nat.le_self_pow (by omega : m ≠ 0) (logScale X))
  have gpow : ∀ k : ℕ, ((g : ℝ))^k = (logScale X : ℝ)^(k*m) := by
    intro k
    rw [hgdef, Nat.cast_pow, ← pow_mul, Nat.mul_comm m k]
  have hH : (g:ℝ)^5000 ≤ (window X:ℝ) := by
    rw [gpow 5000]; exact_mod_cast hrgeom.1
  have hNlo : ((window X:ℝ))^2 ≤ (scale X:ℝ) := by exact_mod_cast hrgeom.2.1
  have hNhi : ((scale X:ℝ)) ≤ 12*((window X:ℝ))^2 := by exact_mod_cast hrgeom.2.2.1
  have hRlo : (window X:ℝ)/(2*(g:ℝ)^2000) ≤ (appBoundM m X:ℝ) := by
    rw [gpow 2000]; exact hrgeom.2.2.2.1
  have hRhi : (appBoundM m X:ℝ) ≤ (window X:ℝ) := by
    exact_mod_cast hrgeom.2.2.2.2.1
  have hQR : 2*(g:ℝ)^1000 ≤ (appBoundM m X:ℝ) := by
    rw [gpow 1000]; exact_mod_cast hgeom.2.2.2.2
  have hQH : 4*(g:ℝ)^1000*(appBoundM m X:ℝ) ≤ (window X:ℝ) := by
    rw [gpow 1000]; exact_mod_cast hgeom.2.2.2.1
  have hlog : 1+Real.log (64*(scale X:ℝ)) ≤ (g:ℝ) := by
    have hgmL : (logScale X : ℝ) ≤ (logScale X : ℝ)^m := by
      exact_mod_cast Nat.le_self_pow (by omega : m ≠ 0) (logScale X)
    rw [hgdef, Nat.cast_pow]
    exact hrgeom.2.2.2.2.2.trans hgmL
  have hU' : upperNat b t ≤ g^101 := by
    have h1 : g^101 = logScale X^(101*m) := by rw [hgdef, ← pow_mul, Nat.mul_comm m 101]
    rw [h1]; exact hU
  have hQq' : g^1000 < a.den := by
    have h1 : g^1000 = logScale X^(1000*m) := by rw [hgdef, ← pow_mul, Nat.mul_comm m 1000]
    rw [h1]; exact hQq
  have he := GoldbachBeaumontResidualSmooth.residual_box_cell
    (HC:=mobiusCutoff X) (N:=scale X) (g:=g) (H:=window X) (R:=appBoundM m X)
    hj hCN b t ht hU' hUN hcard hsmooth hg' hN hH hNlo hNhi hRlo hRhi hRN hQR hQH hlog
    a hQq' hqR happ
  have h30 : ((g : ℝ))^30 = (logScale X : ℝ)^(30*m) := gpow 30
  simpa only [boxPrefix, coefficientPolynomial, h30] using he

theorem all_box_cells (m : ℕ) (hm : 1 ≤ m)
    (htype : typeIICellBound m) (hres : residualCellBound m) : boxBound m := by
  unfold boxBound
  unfold typeIICellBound at htype
  unfold residualCellBound at hres
  filter_upwards [hres, htype, eventually_grouping_geomM m hm,
    eventually_residual_geomM m hm, eventually_ge_atTop (1:ℕ)]
    with X hres htype hgeom hrgeom hX
  intro C hCN j hj b hb α a q hqlo hqhi hc happ
  have hcut := mobiusCutoff_bounds hX
  obtain ⟨n,hn,hnz⟩ := (mem_filter.mp hb).2
  have hnN := (mem_Ioc.mp hn).2.trans hCN
  have hA : (1:ℝ) ≤ lowFacM m X := by
    exact_mod_cast one_le_pow₀ (logScale_pos X) (n:=101*m)
  have hAB : (lowFacM m X:ℝ)^2 ≤ upFacM m X := by exact_mod_cast hgeom.1
  have hN : (n:ℝ) ≤ scale X := by exact_mod_cast hnN
  have hB : 64*(scale X:ℝ) < (upFacM m X:ℝ)^3 := by exact_mod_cast hgeom.2.1
  rcases box_grouping hj b hnz hA hAB hN hB with hbalanced | hrest
  · exact htype C hCN j hj b hb α a q hqlo hqhi hc happ hbalanced
  let S := (slots j).attach
  let t := S.filter (fun i => upper j b i < (lowFacM m X:ℝ))
  have ht : t ⊆ S := filter_subset _ _
  have hts : upperNat b t ≤ logScale X^(101*m) := by
    have hh : (upperNat b t:ℝ) < (lowFacM m X:ℝ) := by
      simpa only [cast_upperNat] using hrest.1
    exact_mod_cast hh.le
  have hg1 : 1 ≤ logScale X := logScale_pos X
  have htN : upperNat b t ≤ scale X := hts.trans
    ((pow_le_pow_right₀ hg1 (by omega : 101*m ≤ 5000*m)).trans
      (hrgeom.1.trans ((Nat.sqrt_le_self X).trans
        (by exact Nat.le_mul_of_pos_left X (by decide : 0 < 3)))))
  have hcomp (i : {i // i ∈ slots j}) (hi : i ∈ S \ t) :
      (upFacM m X:ℝ) < upper j b i := by
    have hh := mem_sdiff.mp hi
    rcases hrest.2.2 i hh.1 with hs | hb'
    · exact False.elim (hh.2 (mem_filter.mpr ⟨hh.1,hs⟩))
    · exact hb'
  have hcompcard : (S \ t).card ≤ 2 := by
    apply (card_le_card (show S \ t ⊆ S.filter (fun i => (upFacM m X:ℝ) < upper j b i) from
      fun i hi => mem_filter.mpr ⟨(mem_sdiff.mp hi).1,hcomp i hi⟩)).trans hrest.2.1
  have hlarge : ∀ i ∈ S \ t, i.1 < j+1 := by
    intro i hi
    apply large_box_factor_is_smooth (mem_filter.mp hb).1 (Nat.ne_of_gt hcut.1)
      (B:=(upFacM m X:ℝ)) _ (hcomp i hi)
    have hh : 2*mobiusCutoff X ≤ upFacM m X := hgeom.2.2.1
    exact_mod_cast hh
  have hq : 0 < q := (pow_pos (logScale_pos X) (1000*m)).trans hqlo
  let r := reducedRational a q hq hc
  have hrden : r.den=q := rfl
  have hrcast : (r:ℝ)=(a:ℝ)/q := reducedRational_cast a q hq hc
  exact hres C hCN j hj b t ht hts htN hcompcard hlarge α r
    (by simpa only [hrden] using hqlo) (by simpa only [hrden] using hqhi)
    (by simpa only [hrden,hrcast] using happ)

theorem high_cells (m : ℕ) (hm : 1 ≤ m) (hbox : boxBound m) : highBound m := by
  unfold highBound
  unfold boxBound at hbox
  filter_upwards [hbox, eventually_aux_geomM m hm,
    logScale_tendsto.eventually_ge_atTop 128, eventually_ge_atTop (1:ℕ)]
    with X hboxes haux hg hX
  intro L D hupper α a q hqlo hqhi hc happ
  have hcut := mobiusCutoff_bounds hX
  have hHp : 0 < window X := haux.1.trans_le (Nat.div_le_self _ _)
  have hHpR : 0 < (window X:ℝ) := by exact_mod_cast hHp
  have hgL : (128:ℝ) ≤ logScale X := by exact_mod_cast hg
  have hgmL : (logScale X : ℝ) ≤ (logScale X : ℝ)^m := by
    exact_mod_cast Nat.le_self_pow (by omega : m ≠ 0) (logScale X)
  have hgR : (16:ℝ) ≤ (logScale X:ℝ)^m := (by linarith : (16:ℝ) ≤ logScale X).trans hgmL
  have hN : 1 ≤ scale X := hX.trans (Nat.le_mul_of_pos_left X (by decide : 0 < 3))
  have hNpos : 0 < (scale X:ℝ) := by exact_mod_cast hN
  have hlog : Real.log (scale X:ℝ) ≤ (logScale X:ℝ)^m := by
    have hn := natural_log_margin hX ((by decide : 32 ≤ 128).trans hg)
    have hh := Real.log_le_log hNpos (show (scale X:ℝ) ≤ 64*(scale X:ℝ) by linarith [hNpos])
    linarith only [hn,hh,hgmL]
  have hlarge : 4*((logScale X:ℝ)^m)^12 ≤ (window X:ℝ) := by
    have h1 : ((logScale X:ℝ)^m)^12 = (logScale X:ℝ)^(12*m) := by
      rw [← pow_mul, Nat.mul_comm m 12]
    rw [h1]
    exact_mod_cast haux.2.2.1
  have h30 : ((logScale X:ℝ)^m)^30 = (logScale X:ℝ)^(30*m) := by
    rw [← pow_mul, Nat.mul_comm m 30]
  have hlog2 : ((Nat.log 2 (scale X)+1:ℕ):ℝ) ≤ 2*((logScale X:ℝ)^m) :=
    (log2_scale_count X).trans (by linarith [hgmL])
  have hres : (∫ t in α..(α+1/(window X:ℝ)), ‖BulkCircle.S L D t‖^2) ≤
      (scale X:ℝ)/((logScale X:ℝ)^m)^3 :=
    band_cell_of_mangoldt (scale X) L D (window X) α ((logScale X:ℝ)^m)
      hN hupper hHp hgR hlog hlarge (by
        intro C hCN
        have he := mangoldt_prefix_energy (scale X) (mobiusCutoff X) C hCN hcut.2.1 hcut.2.2
          ((logScale X:ℝ)^m) α (α+1/(window X:ℝ)) hgR (by linarith [one_div_pos.mpr hHpR])
          hlog2 (fun j hj b hb =>
            by simpa only [h30] using hboxes C hCN j hj b hb α a q hqlo hqhi hc happ)
        simpa only [mangoldtPrefix_eq_prefixPoly] using he)
  have h3 : ((logScale X:ℝ)^m)^3 = (logScale X:ℝ)^(3*m) := by
    rw [← pow_mul, Nat.mul_comm m 3]
  simpa only [h3] using hres



/-! ### Parametric geometry -/

theorem geometryM (m : ℕ) (hm : 1 ≤ m) :
    ∀ᶠ X : ℕ in Filter.atTop,
      2 * denCutM m X ≤ appBoundM m X ∧
      4 * denCutM m X * appBoundM m X ≤ window X ∧
      0 < physicalWindow X ∧
      4 * majCutM m X ≤ centralWidth X ∧
      (X : ℝ) ^ (17 / 36 : ℝ) ≤ (progWinM m X : ℝ) ∧
      4 ≤ appBoundM m X ∧
      (8 : ℝ) ^ (4 * m + 1) + 8 ≤ (logScale X : ℝ) ^ m := by
  have hprog : ∀ᶠ X : ℕ in Filter.atTop,
      (X : ℝ) ^ (17 / 36 : ℝ) ≤ (progWinM m X : ℝ) := by
    simpa only [progWinM, appBoundM, Nat.div_div_eq_div_mul] using
      BeaumontLowScales.eventually_divided_window_power (2000 * m)
  have hcut : ∀ᶠ X : ℕ in Filter.atTop, 4 * majCutM m X ≤ centralWidth X := by
    filter_upwards [GoldbachBeaumontParameters.eventually_mul_logScale_power_le_rpow
        384 (by norm_num) (18 * m) 1 (by norm_num)] with X hX
    norm_num only [Real.rpow_one] at hX
    have hXN : 384 * logScale X ^ (18 * m) ≤ X := by exact_mod_cast hX
    change 4 * majCutM m X ≤ 3 * X / 32
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 32)).mpr
    calc
      4 * majCutM m X * 32 = 128 * logScale X ^ (18 * m) := by dsimp [majCutM]; ring
      _ ≤ 384 * logScale X ^ (18 * m) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ X := hXN
      _ ≤ 3 * X := by omega
  filter_upwards [GoldbachBeaumontParameters.logScale_tendsto.eventually_ge_atTop 1000000,
      GoldbachBeaumontParameters.eventually_mul_logScale_power_le_rpow
        1 (by norm_num) (1000 * m) (17 / 36) (by norm_num),
      hprog, hcut, Filter.eventually_ge_atTop (1000000 : ℕ),
      (GoldbachBeaumontParameters.logScale_tendsto.eventually_ge_atTop
        (8 ^ (4 * m + 1) + 8))] with X hg hQ hP hC hX hg8
  have hg1 : 1 ≤ logScale X := by omega
  have hQ' : (denCutM m X : ℝ) ≤ (X : ℝ) ^ (17 / 36 : ℝ) := by
    simpa only [denCutM, Nat.cast_pow, one_mul] using hQ
  have hQh : (denCutM m X : ℝ) ≤ (progWinM m X : ℝ) := hQ'.trans hP
  have hQhn : denCutM m X ≤ progWinM m X := by exact_mod_cast hQh
  have hqr : 2 * denCutM m X ≤ appBoundM m X := by
    have hr : 24 * progWinM m X ≤ appBoundM m X := Nat.mul_div_le (appBoundM m X) 24
    omega
  have hpow' : 4 ≤ logScale X ^ (1000 * m) := by
    calc 4 ≤ logScale X ^ 2 := by nlinarith
      _ ≤ logScale X ^ (1000 * m) := pow_le_pow_right₀ hg1 (by omega)
  have hpow : 4 ≤ denCutM m X := hpow'
  have hsq : 4 * denCutM m X ≤ logScale X ^ (2000 * m) := by
    dsimp [denCutM]
    have h2 : 4 * logScale X ^ (1000 * m) ≤ (logScale X ^ (1000 * m)) ^ 2 := by
      rw [pow_two]
      exact Nat.mul_le_mul_right _ hpow'
    have h3 : (logScale X ^ (1000 * m)) ^ 2 = logScale X ^ (2000 * m) := by
      rw [← pow_mul]; congr 1; omega
    rwa [h3] at h2
  have hdiv : logScale X ^ (2000 * m) * appBoundM m X ≤ window X :=
    Nat.mul_div_le (window X) (logScale X ^ (2000 * m))
  have hQH : 4 * denCutM m X * appBoundM m X ≤ window X :=
    (Nat.mul_le_mul_right (appBoundM m X) hsq).trans hdiv
  have hHp : 24 ≤ window X := Nat.le_sqrt'.mpr (by omega)
  have hphys : 0 < physicalWindow X := Nat.div_pos hHp (by norm_num)
  have hR4 : 4 ≤ appBoundM m X := by omega
  have hg8' : (8 : ℝ) ^ (4 * m + 1) + 8 ≤ (logScale X : ℝ) ^ m := by
    have h1 : (8 : ℝ) ^ (4 * m + 1) + 8 ≤ (logScale X : ℝ) := by exact_mod_cast hg8
    have h2 : (1 : ℝ) ≤ (logScale X : ℝ) := by exact_mod_cast hg1
    calc (8 : ℝ) ^ (4 * m + 1) + 8 ≤ (logScale X : ℝ) := h1
      _ ≤ (logScale X : ℝ) ^ m := le_self_pow₀ h2 (by omega)
  exact ⟨hqr, hQH, hphys, hC, hP, hR4, hg8'⟩

/-! ### Parametric major/minor package -/

theorem majCutM_eq_root (m X : ℕ) (hm : 1 ≤ m) :
    majCutM m X = BulkCircle.root (18 * m - 18) (3 * X) := by
  have h : 18 * m - 18 + 18 = 18 * m := by omega
  dsimp [majCutM, BulkCircle.root, GoldbachMajorArc.Polylog.cutoff, logScale]
  rw [h]

noncomputable def majorCoefficientM (m X y n : ℕ) : ℂ :=
  GoldbachBlockGeometry.majorContribution (majCutM m X) (centralWidth X)
    (BulkCircle.integrand (centralStart X y) (centralWidth X) n)

noncomputable def minorCoefficientM (m X y n : ℕ) : ℂ :=
  ∫ t in (0 : ℝ)..1, (majArcsM m X)ᶜ.indicator
    (BulkCircle.integrand (centralStart X y) (centralWidth X) n) t

theorem majArcsM_measurable (m X : ℕ) : MeasurableSet (majArcsM m X) :=
  GoldbachEstermann.measurable_block_arcs _ _

theorem major_add_minorM (m X y n : ℕ) :
    majorCoefficientM m X y n + minorCoefficientM m X y n =
      ∫ t in (0 : ℝ)..1, BulkCircle.integrand (centralStart X y) (centralWidth X) n t := by
  have hc : Continuous (BulkCircle.integrand (centralStart X y) (centralWidth X) n) := by
    unfold BulkCircle.integrand BulkCircle.S GoldbachMajorArc.primeSum
      GoldbachMajorArc.phase
    fun_prop
  exact WindowBessel.ExceptionalCoefficients.indicator_integral_split
    (majArcsM_measurable m X) (hc.intervalIntegrable 0 1)

theorem eventually_major_floor_rootM (m : ℕ) (hm : 1 ≤ m) :
    ∀ᶠ X : ℕ in Filter.atTop, ∀ y : ℕ, X ≤ y → y ≤ 2 * X →
      ∀ n ∈ Icc y (y + Nat.sqrt X), Even n →
      (centralWidth X : ℝ) / 288 ≤
        (GoldbachBlockGeometry.majorContribution (majCutM m X) (centralWidth X)
          (BulkCircle.integrand (centralStart X y) (centralWidth X) n)).re := by
  filter_upwards [GoldbachBeaumontMainArc.eventually_major_floor_root (18 * m - 18)] with X hX y hy hy2 n hn heven
  simpa only [majCutM_eq_root m X hm] using hX y hy hy2 n hn heven

theorem major_minor_packageM (m : ℕ) (hm : 1 ≤ m) :
    ∀ᶠ X : ℕ in Filter.atTop, 1024 ≤ X ∧ ∀ y : ℕ, X ≤ y → y ≤ 2 * X →
      ∀ n ∈ GoldbachBeaumont.centralHoles X y,
        majorCoefficientM m X y n + minorCoefficientM m X y n = 0 ∧
          (X : ℝ) / 4096 ≤ (majorCoefficientM m X y n).re := by
  filter_upwards [GoldbachBeaumontMainArc.eventually_sqrt_small,
      eventually_major_floor_rootM m hm] with X hsmall hmajor
  refine ⟨hsmall.1, ?_⟩
  intro y hy hy2 n hn
  have hnwin := (mem_filter.mp hn).1
  have heven := (mem_filter.mp hn).2.1
  have hcount := (mem_filter.mp hn).2.2
  obtain ⟨hL, hupper, hxD, hcentral, hfreq⟩ :=
    GoldbachBeaumontMainArc.fixed_window_geometry hsmall.1 hsmall.2 hy hy2
  constructor
  · rw [major_add_minorM]
    exact GoldbachBeaumontFourier.full_coefficient_zero hupper
      (fun k hk1 hk2 => (hcentral n hnwin k hk1 hk2).2) hcount
  · exact (GoldbachBeaumontMainArc.centralWidth_floor hsmall.1).trans
      (hmajor y hy hy2 n hnwin heven)

theorem minorCoefficient_eq_maskedM (m X y n : ℕ) :
    minorCoefficientM m X y n = GoldbachBeaumontLocalBessel.maskedCoeff (majArcsM m X)ᶜ
      (fun t => (BulkCircle.S (centralStart X y) (centralWidth X) t) ^ 2) n := by
  unfold minorCoefficientM GoldbachBeaumontLocalBessel.maskedCoeff BulkCircle.integrand
  simp_rw [GoldbachBeaumontLocalBessel.conj_wave]
  rfl

theorem global_band_energyM (N L D : ℕ) (hupper : L + D + 1 ≤ N)
    (W : Set ℝ) (hW : MeasurableSet W) :
    (∫ t in (0 : ℝ)..1, W.indicator (fun u => ‖BulkCircle.S L D u‖ ^ 2) t) ≤
      ((N : ℝ) + 1) * (Real.log N) ^ 2 :=
  GoldbachBeaumontFinish.global_band_energy N L D hupper W hW

theorem eventual_global_band_energyM (m : ℕ) :
    ∀ᶠ X : ℕ in Filter.atTop, ∀ y : ℕ, X ≤ y → y ≤ 2 * X →
      (∫ t in (0 : ℝ)..1, (majArcsM m X)ᶜ.indicator
        (fun u => ‖BulkCircle.S (centralStart X y) (centralWidth X) u‖ ^ 2) t) ≤
        (4 * (X : ℝ)) * (logScale X : ℝ) ^ 2 := by
  filter_upwards [GoldbachBeaumontMainArc.eventually_sqrt_small,
      GoldbachBeaumontParameters.logScale_tendsto.eventually_ge_atTop 32]
    with X hsmall hg
  intro y hy hy2
  obtain ⟨hL, hupper, hsize, hcentral, hfreq⟩ :=
    GoldbachBeaumontMainArc.fixed_window_geometry hsmall.1 hsmall.2 hy hy2
  have hX : 0 < X := by omega
  have hmargin := GoldbachBeaumontParameters.natural_log_margin hX hg
  have hN : 0 < (scale X : ℝ) := by dsimp [scale]; positivity
  have hlog : Real.log (3 * X : ℕ) ≤ (logScale X : ℝ) := by
    have hh := Real.log_le_log hN
      (show (scale X : ℝ) ≤ 64 * (scale X : ℝ) by nlinarith)
    change Real.log (3 * X : ℕ) ≤ _
    dsimp [scale] at hh hmargin
    linarith
  have hNN : ((3 * X : ℕ) : ℝ) + 1 ≤ 4 * (X : ℝ) := by
    have : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
    push_cast
    linarith
  exact (global_band_energyM (3 * X) (centralStart X y) (centralWidth X)
    hupper (majArcsM m X)ᶜ (majArcsM_measurable m X).compl).trans
    (mul_le_mul hNN (pow_le_pow_left₀ (Real.log_natCast_nonneg _) hlog 2)
      (sq_nonneg _) (by positivity))

/-! ### Parametric low-denominator branch -/

theorem low_denominator_cellM (m : ℕ) (hm : 1 ≤ m)
    (hprefix : ∀ᶠ X : ℕ in Filter.atTop, ∀ n : ℕ, scale X ≤ 10 * n → n ≤ scale X →
      BeaumontSmallModuliPolylog.totalError n (denCutM m X) (pktRadM m X) ≤
        (8 : ℝ) ^ (4 * m) * (scale X : ℝ) / (logScale X : ℝ) ^ (4 * m))
    (hpkt : ∀ X : ℕ, 4 ≤ appBoundM m X →
      0 ≤ pktRadM m X ∧ pktRadM m X ≤ 1 / 2 ∧
        6 * (progWinM m X : ℝ) * pktRadM m X ≤ 1) :
    lowBound m := by
  filter_upwards [hprefix, geometryM m hm,
      GoldbachBeaumontParameters.logScale_tendsto.eventually_ge_atTop 1000000,
      Filter.eventually_ge_atTop (1 : ℕ)] with X herror hgeom hg hX
  intro L D q a j hL hD hmajor hq hqP ha hc happrox
  obtain ⟨_hqr, _hQH, _hphys, _hcut, _hprog, hR4, hg8⟩ := hgeom
  let g : ℝ := logScale X
  let N : ℝ := scale X
  let H : ℝ := window X
  let R : ℝ := appBoundM m X
  let c : ℝ := (a : ℝ) / (q : ℝ)
  let l : ℝ := (j : ℝ) / H
  let u : ℝ := ((j : ℝ) + 1) / H
  have hgR : (1000000 : ℝ) ≤ g := by dsimp [g]; exact_mod_cast hg
  have hg0 : 0 < g := by linarith only [hgR]
  have hg1 : 1 ≤ g := by linarith only [hgR]
  have hN0 : 0 ≤ N := by positivity
  have hRp : 0 < R := by dsimp [R]; exact_mod_cast (by omega : 0 < appBoundM m X)
  have hRH : appBoundM m X ≤ window X := Nat.div_le_self _ _
  have hHp : 0 < H := by dsimp [H]; exact_mod_cast (by omega : 0 < window X)
  have hqp : 0 < (q : ℝ) := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  obtain ⟨hδ, hδhalf, hw⟩ := hpkt X hR4
  have hinv : 1 / ((q : ℝ) * R) ≤ 1 / R := by
    apply one_div_le_one_div_of_le hRp
    nlinarith only [mul_nonneg (sub_nonneg.mpr hq1) hRp.le]
  have hnear : |l - c| ≤ 1 / R := happrox.trans hinv
  have habs := abs_le.mp hnear
  have hlu : l ≤ u := by
    dsimp [l, u]
    exact div_le_div_of_nonneg_right (by linarith) hHp.le
  have hu_eq : u = l + 1 / H := by dsimp [u, l]; ring
  have hl : c - pktRadM m X ≤ l := by
    have hinvH : 0 ≤ 1 / H := by positivity
    dsimp [pktRadM] at *
    change -(1 / R) ≤ l - c ∧ l - c ≤ 1 / R at habs
    change c - (1 / R + 1 / H) ≤ l
    linarith
  have hu : u ≤ c + pktRadM m X := by
    change u ≤ c + (1 / R + 1 / H)
    rw [hu_eq]
    linarith only [habs.2]
  have hmainpos : 0 < majCutM m X := pow_pos (logScale_pos X) _
  have he := BeaumontLowPacket.cell_minor_energy L D q a (majCutM m X)
    (denCutM m X) hq hqP ha hc hmainpos hmajor (pktRadM m X) l u
    hδ hδhalf hlu hl hu
  have hLhi : L ≤ scale X := by omega
  have hLupper : scale X ≤ 10 * (L + D + 1) := by omega
  have heL := herror L hL hLhi
  have heU := herror (L + D + 1) hLupper hD
  have hDp : (D : ℝ) + 1 ≤ N := by
    dsimp [N]
    exact_mod_cast (show D + 1 ≤ scale X by omega)
  have hmaincast : ((majCutM m X : ℕ) : ℝ) = g ^ (18 * m) := by
    simp only [majCutM, Nat.cast_pow, g]
  change (∫ t in l..u, _) ≤ N / g ^ (3 * m)
  apply he.trans
  rw [hmaincast]
  change BeaumontSmallModuliPolylog.totalError L (denCutM m X) (pktRadM m X) ≤
    8 ^ (4 * m) * N / g ^ (4 * m) at heL
  change BeaumontSmallModuliPolylog.totalError (L + D + 1) (denCutM m X) (pktRadM m X) ≤
    8 ^ (4 * m) * N / g ^ (4 * m) at heU
  have hmodel : 8 * ((D : ℝ) + 1) / g ^ (18 * m) ≤ 8 * N / g ^ (4 * m) := by
    calc
      _ ≤ 8 * N / g ^ (18 * m) := div_le_div_of_nonneg_right (by linarith only [hDp]) (by positivity)
      _ ≤ 8 * N / g ^ (4 * m) := div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_right₀ hg1 (by omega : 4 * m ≤ 18 * m))
  have hconst : (8 : ℝ) * 8 ^ (4 * m) + 8 ≤ g ^ m := by
    have hg8' : (8 : ℝ) ^ (4 * m + 1) + 8 ≤ g ^ m := hg8
    have h1 : (8 : ℝ) * 8 ^ (4 * m) = 8 ^ (4 * m + 1) := by
      rw [pow_succ]; ring
    linarith [hg8']
  calc
    _ ≤ 4 * (8 ^ (4 * m) * N / g ^ (4 * m) + 8 ^ (4 * m) * N / g ^ (4 * m)) +
        8 * N / g ^ (4 * m) := by gcongr
    _ = (8 * 8 ^ (4 * m) + 8) * N / g ^ (4 * m) := by ring
    _ ≤ N / g ^ (3 * m) := by
      apply (div_le_div_iff₀ (by positivity : 0 < g ^ (4 * m))
        (by positivity : 0 < g ^ (3 * m))).2
      calc
        _ = (8 * 8 ^ (4 * m) + 8) * (N * g ^ (3 * m)) := by ring
        _ ≤ g ^ m * (N * g ^ (3 * m)) :=
          mul_le_mul_of_nonneg_right hconst (by positivity)
        _ = N * (g ^ m * g ^ (3 * m)) := by ring
        _ = N * g ^ (m + 3 * m) := by rw [← pow_add]
        _ = N * g ^ (4 * m) := by rw [show m + 3 * m = 4 * m by ring]

/-! ### Cell-local minor-arc bound -/

theorem local_minorM (m : ℕ) (hm : 1 ≤ m) (hhigh : highBound m) (hlow : lowBound m) :
    cellBound m := by
  filter_upwards [GoldbachBeaumontCompletion.eventually_central_low_geometry, hhigh, hlow,
      geometryM m hm, Filter.eventually_ge_atTop (1 : ℕ)] with X hcentral hhi hlo hgeom hX
  intro y hy hy2 j hj
  obtain ⟨hL, hupper, hmajor18⟩ := hcentral y hy hy2
  obtain ⟨hqr, _hQH, _hphys, hcut, _hprog, _hR4, _hg8⟩ := hgeom
  have hQpos : 0 < denCutM m X := pow_pos (logScale_pos X) _
  have hRpos : 0 < appBoundM m X := by omega
  have hHp : 0 < window X := hRpos.trans_le (Nat.div_le_self _ _)
  have hHr : 0 < (window X : ℝ) := by exact_mod_cast hHp
  let α : ℝ := (j : ℝ) / (window X : ℝ)
  have hα : α ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · dsimp [α]; positivity
    · apply (div_le_one hHr).mpr
      exact_mod_cast hj.le
  obtain ⟨q, a, hq, hqR, ha, hc, happ⟩ :=
    GoldbachBeaumontHigh.endpoint_approximant (appBoundM m X) hRpos α hα
  by_cases hqsmall : q ≤ denCutM m X
  · have hD : 2 * majCutM m X ≤ centralWidth X := by omega
    simpa only [majArcsM, scale, window, Nat.cast_mul, Nat.cast_ofNat] using
      hlo (centralStart X y) (centralWidth X) q a j hL hupper hD hq hqsmall ha hc happ
  · have hqbig : denCutM m X < q := Nat.lt_of_not_ge hqsmall
    have he := hhi (centralStart X y) (centralWidth X) hupper α a q hqbig hqR hc happ
    have hS : Continuous (BulkCircle.S (centralStart X y) (centralWidth X)) := by
      unfold BulkCircle.S GoldbachMajorArc.primeSum GoldbachMajorArc.phase
      fun_prop
    have hmask := GoldbachBeaumontHigh.masked_cell_le (majArcsM m X)ᶜ
      (majArcsM_measurable m X).compl _ hS
      α (α + 1 / (window X : ℝ)) (by linarith [one_div_pos.mpr hHr])
    have hend : α + 1 / (window X : ℝ) = ((j : ℝ) + 1) / (window X : ℝ) := by
      dsimp [α]; ring
    have hresult := hmask.trans he
    rw [hend] at hresult
    simpa only [α, scale, window, Nat.cast_mul, Nat.cast_ofNat] using hresult

/-! ### Exceptional sets and the single-scale window bound -/

end Taskf2cfa0aabd59ed15a902a34e_minor_energy_aux


namespace Taskf2cfa0aabd59ed15a902a34e_minor_energy_aux

open scoped ComplexConjugate

noncomputable def cpPhase (t : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)

set_option maxHeartbeats 4000000 in
theorem continuousParseval_aux (n : ℕ) (w : ℕ → ℝ) :
    (∫ t in (0 : ℝ)..1, ‖∑ k ∈ Finset.range (n + 1), (w k : ℂ) * cpPhase ((k : ℝ) * t)‖ ^ 2) =
      ∑ k ∈ Finset.range (n + 1), (w k) ^ 2 := by
  let T := Finset.range (n + 1)
  let S : ℝ → ℂ := fun t => ∑ k ∈ T, (w k : ℂ) * cpPhase ((k : ℝ) * t)
  let z : ℝ → ℂ := fun t => ∑ k ∈ T, ∑ j ∈ T,
    ((w k : ℂ) * (w j : ℂ)) * cpPhase (((j : ℝ) - (k : ℝ)) * t)
  change intervalIntegral (fun t => ‖S t‖ ^ 2) (0 : ℝ) 1 MeasureTheory.volume = _
  have hphase_mul : ∀ x y : ℝ, cpPhase (x + y) = cpPhase x * cpPhase y := by
    intro x y
    unfold cpPhase
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hphase_cont : Continuous cpPhase := by
    unfold cpPhase
    fun_prop
  have hphase_exp : ∀ m : ℤ, Complex.exp (2 * (Real.pi : ℂ) * (m : ℂ) * Complex.I) = 1 := by
    intro m
    have h : 2 * (Real.pi : ℂ) * (m : ℂ) * Complex.I =
        (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by ring
    rw [h, Complex.exp_int_mul_two_pi_mul_I]
  have hphase_one : ∀ m : ℤ, cpPhase (m : ℝ) = 1 := by
    intro m
    unfold cpPhase
    have h : (((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) =
        2 * (Real.pi : ℂ) * (m : ℂ) * Complex.I := by
      push_cast
      ring
    rw [h, hphase_exp m]
  have hphase_conj : ∀ x : ℝ, conj (cpPhase x) = cpPhase (-x) := by
    intro x
    unfold cpPhase
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  have horth : ∀ m : ℤ, intervalIntegral (fun t : ℝ => cpPhase ((m : ℝ) * t))
      (0 : ℝ) 1 MeasureTheory.volume = if m = 0 then 1 else 0 := by
    intro m
    have hrewrite : intervalIntegral (fun t : ℝ => cpPhase ((m : ℝ) * t))
        (0 : ℝ) 1 MeasureTheory.volume =
        ∫ t in (0 : ℝ)..1, Complex.exp ((((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) * (t : ℂ)) := by
      refine intervalIntegral.integral_congr (fun t _ => ?_)
      unfold cpPhase
      congr 1
      push_cast
      ring
    rw [hrewrite]
    by_cases hm : m = 0
    · subst hm
      simp
    · have hmr : (m : ℝ) ≠ 0 := by
        intro hzero
        exact hm (by exact_mod_cast hzero)
      have h1 : (2 * Real.pi * (m : ℝ)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hmr
      have hc : (((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) ≠ 0 := by
        have h2 : ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) ≠ 0 := by
          simpa [Complex.ofReal_eq_zero] using h1
        exact mul_ne_zero h2 Complex.I_ne_zero
      have hval : Complex.exp ((((2 * Real.pi * (m : ℝ) : ℝ) : ℂ)) * Complex.I) = 1 := by
        have hone := hphase_one m
        simpa only [cpPhase] using hone
      rw [integral_exp_mul_complex hc]
      simp [hphase_exp m, hm]
  have hint_single : ∀ (c : ℂ) (a : ℝ),
      IntervalIntegrable (fun t : ℝ => c * cpPhase (a * t)) MeasureTheory.volume (0 : ℝ) 1 := by
    intro c a
    exact (continuous_const.mul (hphase_cont.comp (by fun_prop))).intervalIntegrable (0 : ℝ) 1
  have hpoint : ∀ t : ℝ, (Complex.normSq (S t) : ℂ) = z t := by
    intro t
    rw [Complex.normSq_eq_conj_mul_self]
    dsimp only [S, z]
    rw [map_sum, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    apply Finset.sum_congr rfl
    intro j hj
    simp only [map_mul, Complex.conj_ofReal, hphase_conj]
    have hmul : cpPhase (-((k : ℝ) * t)) * cpPhase ((j : ℝ) * t) =
        cpPhase (((j : ℝ) - (k : ℝ)) * t) := by
      rw [← hphase_mul]
      congr 1
      ring
    calc
      ((w k : ℂ) * cpPhase (-((k : ℝ) * t))) *
          ((w j : ℂ) * cpPhase ((j : ℝ) * t)) =
          ((w k : ℂ) * (w j : ℂ)) *
            (cpPhase (-((k : ℝ) * t)) * cpPhase ((j : ℝ) * t)) := by ring
      _ = ((w k : ℂ) * (w j : ℂ)) * cpPhase (((j : ℝ) - (k : ℝ)) * t) := by
        rw [hmul]
  have hint_z : IntervalIntegrable z MeasureTheory.volume (0 : ℝ) 1 := by
    dsimp only [z]
    exact (continuous_finsetSum _ (fun k _ => continuous_finsetSum _
      (fun j _ => continuous_const.mul (hphase_cont.comp (by fun_prop))))).intervalIntegrable (0 : ℝ) 1
  have hmain : intervalIntegral z (0 : ℝ) 1 MeasureTheory.volume =
      ((∑ k ∈ T, (w k) ^ 2 : ℝ) : ℂ) := by
    dsimp only [z]
    have houter (k : ℕ) (hk : k ∈ T) : IntervalIntegrable (fun t : ℝ => ∑ j ∈ T,
        ((w k : ℂ) * (w j : ℂ)) * cpPhase (((j : ℝ) - (k : ℝ)) * t))
        MeasureTheory.volume (0 : ℝ) 1 := by
      exact (continuous_finsetSum _ (fun j _ => continuous_const.mul
        (hphase_cont.comp (by fun_prop)))).intervalIntegrable (0 : ℝ) 1
    rw [intervalIntegral.integral_finsetSum houter]
    have hstep : ∀ k ∈ T, intervalIntegral (fun t : ℝ => ∑ j ∈ T,
        ((w k : ℂ) * (w j : ℂ)) * cpPhase (((j : ℝ) - (k : ℝ)) * t))
        (0 : ℝ) 1 MeasureTheory.volume = ∑ j ∈ T,
        ((w k : ℂ) * (w j : ℂ)) * (if ((j : ℤ) - (k : ℤ)) = 0 then 1 else 0) := by
      intro k hk
      rw [intervalIntegral.integral_finsetSum (fun j _ =>
        hint_single ((w k : ℂ) * (w j : ℂ)) (((j : ℝ) - (k : ℝ))))]
      apply Finset.sum_congr rfl
      intro j hj
      rw [intervalIntegral.integral_const_mul]
      congr 1
      have hm : ((j : ℝ) - (k : ℝ)) = (((j : ℤ) - (k : ℤ) : ℤ) : ℝ) := by
        push_cast
        ring
      simp_rw [hm]
      rw [horth]
    calc
      (∑ k ∈ T, intervalIntegral (fun t : ℝ => ∑ j ∈ T,
          ((w k : ℂ) * (w j : ℂ)) * cpPhase (((j : ℝ) - (k : ℝ)) * t))
          (0 : ℝ) 1 MeasureTheory.volume) =
          ∑ k ∈ T, ∑ j ∈ T, ((w k : ℂ) * (w j : ℂ)) *
            (if ((j : ℤ) - (k : ℤ)) = 0 then 1 else 0) := Finset.sum_congr rfl hstep
      _ = ((∑ k ∈ T, (w k) ^ 2 : ℝ) : ℂ) := by
        push_cast
        simp only [sub_eq_zero, Int.ofNat_inj]
        apply Finset.sum_congr rfl
        intro k hk
        simp [hk, pow_two]
  have hre : intervalIntegral (fun t => (z t).re) (0 : ℝ) 1 MeasureTheory.volume =
      (intervalIntegral z (0 : ℝ) 1 MeasureTheory.volume).re := by
    rw [intervalIntegral.intervalIntegral_eq_integral_uIoc,
      intervalIntegral.intervalIntegral_eq_integral_uIoc]
    simp only [show (0 : ℝ) ≤ 1 by norm_num, ite_true, one_smul]
    exact integral_re hint_z.def'
  calc
    intervalIntegral (fun t => ‖S t‖ ^ 2) (0 : ℝ) 1 MeasureTheory.volume =
        intervalIntegral (fun t => (z t).re) (0 : ℝ) 1 MeasureTheory.volume := by
      apply intervalIntegral.integral_congr
      intro t ht
      have hp := congrArg Complex.re (hpoint t)
      simpa only [Complex.ofReal_re, Complex.normSq_eq_norm_sq] using hp
    _ = (intervalIntegral z (0 : ℝ) 1 MeasureTheory.volume).re := hre
    _ = ∑ k ∈ T, (w k) ^ 2 := by rw [hmain]; exact Complex.ofReal_re _

end Taskf2cfa0aabd59ed15a902a34e_minor_energy_aux
/-! ## Final step -/

namespace Taskf2cfa0aabd59ed15a902a34e_minor_energy_aux

def cLo (X y : ℕ) : ℕ := Taskf2cfa0aabd59ed15a902a34e_centralLo X y
def cHi (X y : ℕ) : ℕ := Taskf2cfa0aabd59ed15a902a34e_centralHi X y
def Dlen (X y : ℕ) : ℕ := cHi X y - cLo X y - 1
noncomputable def cSum (q a X y : ℕ) (t : ℝ) : ℂ := Taskf2cfa0aabd59ed15a902a34e_classSum q a X y t
noncomputable def phs (x : ℝ) : ℂ := Taskf2cfa0aabd59ed15a902a34e_phase x
def mArcs (A X : ℕ) : Set ℝ := Taskf2cfa0aabd59ed15a902a34e_majArcs A X
noncomputable def mCoeff (A X y q a b n : ℕ) : ℂ := Taskf2cfa0aabd59ed15a902a34e_minorCoeff A X y q a b n

theorem phs_add (x y : ℝ) : phs (x + y) = phs x * phs y := by
  unfold phs Taskf2cfa0aabd59ed15a902a34e_phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem phs_int (k : ℤ) : phs (k : ℝ) = 1 := by
  unfold phs Taskf2cfa0aabd59ed15a902a34e_phase
  have h : (((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I) =
      (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by push_cast; ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

theorem phs_nat (k : ℕ) : phs (k : ℝ) = 1 := phs_int (k : ℤ)

theorem phs_nat_mul (x : ℝ) (r : ℕ) : phs ((r : ℝ) * x) = phs x ^ r := by
  unfold phs Taskf2cfa0aabd59ed15a902a34e_phase
  rw [show (((2 * Real.pi * ((r : ℝ) * x) : ℝ) : ℂ) * Complex.I) =
      (r : ℂ) * (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) by push_cast; ring]
  exact Complex.exp_nat_mul _ _

theorem phs_mul_periodic (k : ℕ) (t : ℝ) : phs ((k : ℝ) * (t + 1)) = phs ((k : ℝ) * t) := by
  have h : (k : ℝ) * (t + 1) = (k : ℝ) * t + (k : ℝ) := by ring
  rw [h, phs_add, phs_nat, mul_one]

theorem phs_norm (x : ℝ) : ‖phs x‖ = 1 := by
  unfold phs Taskf2cfa0aabd59ed15a902a34e_phase
  exact Complex.norm_exp_ofReal_mul_I _

theorem phase_eq_phs (x : ℝ) : GoldbachMajorArc.phase x = phs x := rfl

theorem S_periodic (L D : ℕ) (t : ℝ) : BulkCircle.S L D (t + 1) = BulkCircle.S L D t := by
  have h : ∀ N : ℕ, GoldbachMajorArc.primeSum N (t + 1) = GoldbachMajorArc.primeSum N t := by
    intro N
    unfold GoldbachMajorArc.primeSum
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [phase_eq_phs, phase_eq_phs, phs_mul_periodic]
  unfold BulkCircle.S
  rw [h, h]

theorem S_cont (L D : ℕ) : Continuous (BulkCircle.S L D) := by
  unfold BulkCircle.S GoldbachMajorArc.primeSum GoldbachMajorArc.phase
  fun_prop

theorem cSum_cont (q a X y : ℕ) : Continuous (cSum q a X y) := by
  unfold cSum Taskf2cfa0aabd59ed15a902a34e_classSum
  refine continuous_finsetSum _ (fun k _ => ?_)
  have h1 : Continuous (fun t : ℝ => Taskf2cfa0aabd59ed15a902a34e_phase ((k : ℝ) * t)) := by
    unfold Taskf2cfa0aabd59ed15a902a34e_phase
    fun_prop
  exact continuous_const.mul h1

/-! ### The plain central sum -/

theorem plain_eq (X y : ℕ) (hLH : cLo X y < cHi X y) (t : ℝ) :
    BulkCircle.S (cLo X y) (Dlen X y) t =
      ∑ k ∈ Finset.Ioc (cLo X y) (cHi X y),
        (if Nat.Prime k then (Real.log (k : ℝ) : ℂ) else 0) * phs ((k : ℝ) * t) := by
  have hD : cLo X y + Dlen X y + 1 = cHi X y := by unfold Dlen; omega
  unfold BulkCircle.S GoldbachMajorArc.primeSum
  rw [hD]
  set f : ℕ → ℂ := fun k =>
    (GoldbachMajorArc.primeWeight k : ℂ) * GoldbachMajorArc.phase ((k : ℝ) * t)
  have hf : ∀ k : ℕ, f k =
      (if Nat.Prime k then (Real.log (k : ℝ) : ℂ) else 0) * phs ((k : ℝ) * t) := by
    intro k
    dsimp [f, GoldbachMajorArc.primeWeight, phs]
    split_ifs
    · rfl
    · simp
  have h1 : (∑ k ∈ Finset.range (cHi X y + 1), f k) =
      (∑ k ∈ Finset.range (cLo X y + 1), f k) +
        ∑ k ∈ Finset.Ico (cLo X y + 1) (cHi X y + 1), f k := by
    rw [← Finset.sum_union]
    · congr 1
      ext k
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
      omega
    · rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Finset.mem_range, Finset.mem_Ico] at hk1 hk2
      omega
  have h2 : Finset.Ico (cLo X y + 1) (cHi X y + 1) = Finset.Ioc (cLo X y) (cHi X y) := by
    ext k
    simp only [Finset.mem_Ico, Finset.mem_Ioc]
    omega
  calc
    (∑ k ∈ Finset.range (cHi X y + 1), f k) - (∑ k ∈ Finset.range (cLo X y + 1), f k) =
        ∑ k ∈ Finset.Ico (cLo X y + 1) (cHi X y + 1), f k := by rw [h1]; ring
    _ = ∑ k ∈ Finset.Ioc (cLo X y) (cHi X y), f k := by rw [h2]
    _ = _ := Finset.sum_congr rfl (fun k _ => hf k)

theorem sum_phase_shift (q : ℕ) (m : ℤ) (hq : 0 < q) :
    (∑ r ∈ Finset.range q, phs ((m : ℝ) * (r : ℝ) / (q : ℝ))) =
      if (q : ℤ) ∣ m then (q : ℂ) else 0 := by
  have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hζ : ∀ r : ℕ, phs ((m : ℝ) * (r : ℝ) / (q : ℝ)) = phs ((m : ℝ) / (q : ℝ)) ^ r := by
    intro r
    have h : (m : ℝ) * (r : ℝ) / (q : ℝ) = (r : ℝ) * ((m : ℝ) / (q : ℝ)) := by ring
    rw [h, phs_nat_mul]
  simp_rw [hζ]
  by_cases hdvd : (q : ℤ) ∣ m
  · have h1 : phs ((m : ℝ) / (q : ℝ)) = 1 := by
      obtain ⟨j, hj⟩ := hdvd
      have h : (m : ℝ) = (q : ℝ) * (j : ℝ) := by exact_mod_cast hj
      have h2 : (m : ℝ) / (q : ℝ) = (j : ℝ) := by rw [h]; field_simp
      rw [h2, phs_int]
    simp [h1, hdvd]
  · have hne : phs ((m : ℝ) / (q : ℝ)) ≠ 1 := by
      intro h1
      apply hdvd
      unfold phs Taskf2cfa0aabd59ed15a902a34e_phase at h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨k, hk⟩ := h1
      have h2 : (((2 * Real.pi * ((m : ℝ) / (q : ℝ)) : ℝ) : ℂ) * Complex.I) =
          (((m : ℝ) / (q : ℝ) : ℝ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        push_cast; ring
      rw [h2] at hk
      have h3 : (((m : ℝ) / (q : ℝ) : ℝ) : ℂ) = (k : ℂ) :=
        mul_right_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero
          (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero) hk
      have h4 : (m : ℝ) / (q : ℝ) = (k : ℝ) := Complex.ofReal_inj.mp h3
      have h5 : (m : ℝ) = (k : ℝ) * (q : ℝ) := (div_eq_iff hq').mp h4
      refine ⟨k, ?_⟩
      have h6 : (m : ℤ) = (k : ℤ) * (q : ℤ) := by exact_mod_cast h5
      rw [mul_comm] at h6
      exact h6
    have hqpow : phs ((m : ℝ) / (q : ℝ)) ^ q = 1 := by
      rw [← phs_nat_mul]
      have h : (q : ℝ) * ((m : ℝ) / (q : ℝ)) = (m : ℝ) := by field_simp
      rw [h, phs_int]
    have hsum := geom_sum_mul_neg (phs ((m : ℝ) / (q : ℝ))) q
    rw [hqpow, sub_self] at hsum
    have hsub : (1 - phs ((m : ℝ) / (q : ℝ))) ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    have hz : (∑ r ∈ Finset.range q, phs ((m : ℝ) / (q : ℝ)) ^ r) = 0 := by
      exact (mul_eq_zero.mp hsum).resolve_right hsub
    simp [hdvd, hz]

/-! ### The class sum as a combination of shifted plain sums -/

theorem classSum_shift (q a X y : ℕ) (hq : 0 < q) (ha : a < q) (hLH : cLo X y < cHi X y)
    (t : ℝ) :
    cSum q a X y t = ((q : ℂ))⁻¹ * ∑ r ∈ Finset.range q,
      phs (-(a : ℝ) * (r : ℝ) / (q : ℝ)) *
        BulkCircle.S (cLo X y) (Dlen X y) (t + (r : ℝ) / (q : ℝ)) := by
  have hqi : ((q : ℂ))⁻¹ * (q : ℂ) = 1 := inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hq.ne')
  simp_rw [plain_eq X y hLH]
  rw [Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold cSum Taskf2cfa0aabd59ed15a902a34e_classSum
  refine Finset.sum_congr rfl (fun k _ => ?_)
  have hterm : ∀ r : ℕ,
      ((q : ℂ))⁻¹ * (phs (-(a : ℝ) * (r : ℝ) / (q : ℝ)) *
        ((if Nat.Prime k then (Real.log (k : ℝ) : ℂ) else 0) *
          phs ((k : ℝ) * (t + (r : ℝ) / (q : ℝ))))) =
      ((q : ℂ))⁻¹ * (((if Nat.Prime k then (Real.log (k : ℝ) : ℂ) else 0) * phs ((k : ℝ) * t)) *
        phs ((((k : ℤ) - (a : ℤ) : ℤ) : ℝ) * (r : ℝ) / (q : ℝ))) := by
    intro r
    have h1 : (k : ℝ) * (t + (r : ℝ) / (q : ℝ)) =
        (k : ℝ) * t + (k : ℝ) * (r : ℝ) / (q : ℝ) := by ring
    rw [h1, phs_add]
    have h2 : phs (-(a : ℝ) * (r : ℝ) / (q : ℝ)) * phs ((k : ℝ) * (r : ℝ) / (q : ℝ)) =
        phs ((((k : ℤ) - (a : ℤ) : ℤ) : ℝ) * (r : ℝ) / (q : ℝ)) := by
      rw [← phs_add]
      congr 1
      push_cast
      ring
    calc
      ((q : ℂ))⁻¹ * (phs (-(a : ℝ) * (r : ℝ) / (q : ℝ)) *
          ((if Nat.Prime k then (Real.log (k : ℝ) : ℂ) else 0) *
            (phs ((k : ℝ) * t) * phs ((k : ℝ) * (r : ℝ) / (q : ℝ))))) =
        ((q : ℂ))⁻¹ * (((if Nat.Prime k then (Real.log (k : ℝ) : ℂ) else 0) * phs ((k : ℝ) * t)) *
          (phs (-(a : ℝ) * (r : ℝ) / (q : ℝ)) * phs ((k : ℝ) * (r : ℝ) / (q : ℝ)))) := by ring
      _ = _ := by rw [h2]
  simp_rw [hterm]
  have hfac : (∑ r ∈ Finset.range q,
        ((q : ℂ))⁻¹ * (((if Nat.Prime k then (Real.log (k : ℝ) : ℂ) else 0) * phs ((k : ℝ) * t)) *
          phs ((((k : ℤ) - (a : ℤ) : ℤ) : ℝ) * (r : ℝ) / (q : ℝ)))) =
      ((q : ℂ))⁻¹ * (((if Nat.Prime k then (Real.log (k : ℝ) : ℂ) else 0) * phs ((k : ℝ) * t)) *
        ∑ r ∈ Finset.range q,
          phs ((((k : ℤ) - (a : ℤ) : ℤ) : ℝ) * (r : ℝ) / (q : ℝ))) := by
    rw [Finset.mul_sum, Finset.mul_sum]
  rw [hfac, sum_phase_shift q ((k : ℤ) - (a : ℤ)) hq]
  by_cases hd : (q : ℤ) ∣ ((k : ℤ) - (a : ℤ))
  · have hmod : k % q = a := by
      have h1 : a ≡ k [MOD q] := Nat.modEq_iff_dvd.mpr hd
      have h2 : a % q = k % q := h1
      rw [Nat.mod_eq_of_lt ha] at h2
      exact h2.symm
    simp only [hd, if_true]
    have hrhs : ((q : ℂ))⁻¹ * (((if Nat.Prime k then (Real.log (k : ℝ) : ℂ) else 0) *
        phs ((k : ℝ) * t)) * (q : ℂ)) =
        (if Nat.Prime k then (Real.log (k : ℝ) : ℂ) else 0) * phs ((k : ℝ) * t) := by
      calc
        _ = ((q : ℂ))⁻¹ * ((q : ℂ) * ((if Nat.Prime k then (Real.log (k : ℝ) : ℂ) else 0) *
            phs ((k : ℝ) * t))) := by ring
        _ = _ := by rw [← mul_assoc, hqi, one_mul]
    rw [hrhs]
    unfold phs
    simp [hmod]
  · have hmod : ¬ (k % q = a) := by
      intro h1
      apply hd
      have h2 : a ≡ k [MOD q] := by
        show a % q = k % q
        rw [h1]
        exact Nat.mod_eq_of_lt ha
      exact Nat.modEq_iff_dvd.mp h2
    simp only [hd, if_false, mul_zero]
    simp [hmod]

/-! ### Reduced forms -/

theorem int_frac_reduce (n : ℤ) (q : ℕ) (hq : 0 < q) :
    ∃ a' q' : ℕ, a' < q' ∧ Nat.Coprime a' q' ∧ q' ≤ q ∧
      ∃ m : ℤ, (n : ℝ) / (q : ℝ) = (a' : ℝ) / (q' : ℝ) + (m : ℝ) := by
  have hqI : (0 : ℤ) < (q : ℤ) := Nat.cast_pos.mpr hq
  have hmod : 0 ≤ n % (q : ℤ) := Int.emod_nonneg n hqI.ne'
  have hlt : n % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos n hqI
  set a0 : ℕ := (n % (q : ℤ)).toNat
  have ha0 : (a0 : ℤ) = n % (q : ℤ) := Int.toNat_of_nonneg hmod
  have ha0lt : a0 < q := by
    have h1 : (a0 : ℤ) < (q : ℤ) := by omega
    exact_mod_cast h1
  have hn : (n : ℝ) = ((q : ℤ) : ℝ) * ((n / (q : ℤ) : ℤ) : ℝ) + (a0 : ℝ) := by
    have h := Int.mul_ediv_add_emod n (q : ℤ)
    have h' : (n : ℤ) = (q : ℤ) * (n / (q : ℤ)) + n % (q : ℤ) := h.symm
    have h'' : (n : ℝ) = ((q : ℤ) : ℝ) * ((n / (q : ℤ) : ℤ) : ℝ) + ((n % (q : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast h'
    rw [h'']
    have hcast : ((n % (q : ℤ) : ℤ) : ℝ) = (a0 : ℝ) := by exact_mod_cast ha0.symm
    rw [hcast]
  by_cases ha0z : a0 = 0
  · refine ⟨0, 1, by decide, by decide, by omega, n / (q : ℤ), ?_⟩
    have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
    have h1 : (n : ℝ) = ((q : ℤ) : ℝ) * ((n / (q : ℤ) : ℤ) : ℝ) := by
      rw [hn, ha0z]
      simp only [Nat.cast_zero, add_zero]
    have h2 : ((q : ℤ) : ℝ) = (q : ℝ) := by push_cast; ring
    rw [h2] at h1
    have h3 : (n : ℝ) / (q : ℝ) = ((n / (q : ℤ) : ℤ) : ℝ) := by rw [h1]; field_simp
    rw [h3]
    simp
  · have hgpos : 0 < Nat.gcd a0 q := Nat.gcd_pos_of_pos_right a0 hq
    have hd1 : a0 / Nat.gcd a0 q * Nat.gcd a0 q = a0 := Nat.div_mul_cancel (Nat.gcd_dvd_left a0 q)
    have hd2 : q / Nat.gcd a0 q * Nat.gcd a0 q = q := Nat.div_mul_cancel (Nat.gcd_dvd_right a0 q)
    refine ⟨a0 / Nat.gcd a0 q, q / Nat.gcd a0 q, ?_, ?_, Nat.div_le_self _ _, n / (q : ℤ), ?_⟩
    · by_contra hlt'
      push_neg at hlt'
      have h1 : q / Nat.gcd a0 q * Nat.gcd a0 q ≤ a0 / Nat.gcd a0 q * Nat.gcd a0 q :=
        Nat.mul_le_mul_right _ hlt'
      rw [hd2, hd1] at h1
      omega
    · have h3 : Nat.gcd (a0 / Nat.gcd a0 q) (q / Nat.gcd a0 q) * Nat.gcd a0 q = Nat.gcd a0 q := by
        rw [← Nat.gcd_mul_right (a0 / Nat.gcd a0 q) (Nat.gcd a0 q) (q / Nat.gcd a0 q), hd1, hd2]
      have h4 : Nat.gcd (a0 / Nat.gcd a0 q) (q / Nat.gcd a0 q) * Nat.gcd a0 q = 1 * Nat.gcd a0 q := by
        rw [h3, one_mul]
      exact Nat.coprime_iff_gcd_eq_one.mpr (Nat.mul_right_cancel hgpos h4)
    · have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
      have hgq : (Nat.gcd a0 q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hgpos.ne'
      have h1 : (a0 : ℝ) = (a0 / Nat.gcd a0 q : ℕ) * (Nat.gcd a0 q : ℕ) := by
        exact_mod_cast hd1.symm
      have h2 : (q : ℝ) = (q / Nat.gcd a0 q : ℕ) * (Nat.gcd a0 q : ℕ) := by
        exact_mod_cast hd2.symm
      have h3 : (q / Nat.gcd a0 q : ℕ) ≠ 0 := by
        intro hz
        have hz' : q / Nat.gcd a0 q * Nat.gcd a0 q = 0 := by rw [hz]; simp
        omega
      have h3' : ((q / Nat.gcd a0 q : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h3
      have h4 : ((q : ℤ) : ℝ) = (q : ℝ) := by push_cast; ring
      rw [hn, h4, h1, h2]
      field_simp
      ring

/-! ### Periodic machine arcs -/

def perArcs (m X D : ℕ) : Set ℝ :=
  {t | ∃ k : ℤ, t - (k : ℝ) ∈ GoldbachBlockGeometry.arcs (majCutM m X) D}

theorem perArcs_measurable (m X D : ℕ) : MeasurableSet (perArcs m X D) := by
  have h : perArcs m X D = ⋃ k : ℤ,
      (fun t : ℝ => t - (k : ℝ)) ⁻¹' GoldbachBlockGeometry.arcs (majCutM m X) D := by
    ext t
    simp [perArcs]
  rw [h]
  exact MeasurableSet.iUnion (fun k =>
    (measurable_id.sub measurable_const) (GoldbachEstermann.measurable_block_arcs _ _))

theorem arcs_subset_perArcs (m X D : ℕ) :
    GoldbachBlockGeometry.arcs (majCutM m X) D ⊆ perArcs m X D := by
  intro t ht
  exact ⟨0, by simpa using ht⟩

theorem perArcs_periodic (m X D : ℕ) (t : ℝ) :
    t + 1 ∈ perArcs m X D ↔ t ∈ perArcs m X D := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k - 1, ?_⟩
    have h1 : t + 1 - (k : ℝ) = t - ((k - 1 : ℤ) : ℝ) := by push_cast; ring
    rwa [h1] at hk
  · rintro ⟨k, hk⟩
    refine ⟨k + 1, ?_⟩
    have h1 : t - (k : ℝ) = t + 1 - ((k + 1 : ℤ) : ℝ) := by push_cast; ring
    rwa [h1] at hk

theorem perArcs_shift_subset (A m X D q r : ℕ) (hD : 0 < D) (hX : 0 < X) (hr : r < q)
    (hQ : (majCutM m X : ℝ) * (q : ℝ) * (X : ℝ) ≤
      (Taskf2cfa0aabd59ed15a902a34e_arcWidth A X : ℝ) * (D : ℝ))
    (hlev : (q : ℝ) * (majCutM m X : ℝ) ≤
      (Taskf2cfa0aabd59ed15a902a34e_arcLevel A X : ℝ))
    (ℓ : ℤ) :
    ∀ v ∈ perArcs m X D,
      v + (ℓ : ℝ) - (r : ℝ) / (q : ℝ) ∈ mArcs A X := by
  intro v hv
  obtain ⟨k, hk⟩ := hv
  unfold GoldbachBlockGeometry.arcs at hk
  obtain ⟨q', a, hq'1, hq'2, ha, hcop, hclose⟩ := hk
  have hDq : 0 < q' := hq'1
  have hq'r : (0 : ℝ) < (q' : ℝ) := Nat.cast_pos.mpr hq'1
  have hDr : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hqpos : 0 < q := by omega
  have hqr : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hqpos
  have hpos : 0 < q * q' := Nat.mul_pos hqpos hDq
  let n : ℤ := (a : ℤ) * (q : ℤ) + (ℓ * (q : ℤ) - (r : ℤ)) * (q' : ℤ)
  have hn : (a : ℝ) / (q' : ℝ) + (ℓ : ℝ) - (r : ℝ) / (q : ℝ) =
      (n : ℝ) / ((q * q' : ℕ) : ℝ) := by
    have hq0 : (q : ℝ) ≠ 0 := hqr.ne'
    have hq'0 : (q' : ℝ) ≠ 0 := hq'r.ne'
    dsimp [n]
    push_cast
    field_simp
    ring
  obtain ⟨a'', q'', ha'', hcop'', hq''le, mm, hm⟩ := int_frac_reduce n (q * q') hpos
  have hdist : |v + (ℓ : ℝ) - (r : ℝ) / (q : ℝ) - (a'' : ℝ) / (q'' : ℝ) - ((k + mm : ℤ) : ℝ)| ≤
      (majCutM m X : ℝ) / ((q' : ℝ) * (D : ℝ)) := by
    have h1 : v + (ℓ : ℝ) - (r : ℝ) / (q : ℝ) - (a'' : ℝ) / (q'' : ℝ) - ((k + mm : ℤ) : ℝ) =
        (v - (k : ℝ) - (a : ℝ) / (q' : ℝ)) := by
      have h2 : (a : ℝ) / (q' : ℝ) + (ℓ : ℝ) - (r : ℝ) / (q : ℝ) =
          (a'' : ℝ) / (q'' : ℝ) + (mm : ℝ) := by rw [hn, hm]
      push_cast
      linarith
    rw [h1]
    exact hclose
  have hq''pos : 0 < q'' := by omega
  have hwidth : (majCutM m X : ℝ) / ((q' : ℝ) * (D : ℝ)) ≤
      (Taskf2cfa0aabd59ed15a902a34e_arcWidth A X : ℝ) / ((q'' : ℝ) * (X : ℝ)) := by
    have hXr : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX
    rw [div_le_div_iff₀ (mul_pos hq'r hDr) (mul_pos (Nat.cast_pos.mpr hq''pos) hXr)]
    have h1 : (majCutM m X : ℝ) * (q'' : ℝ) * (X : ℝ) ≤
        (majCutM m X : ℝ) * ((q * q' : ℕ) : ℝ) * (X : ℝ) := by
      have hqq : (q'' : ℝ) ≤ ((q * q' : ℕ) : ℝ) := by exact_mod_cast hq''le
      have hX0 : (0 : ℝ) ≤ (X : ℝ) := hXr.le
      have hQ0 : (0 : ℝ) ≤ (majCutM m X : ℝ) := Nat.cast_nonneg _
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqq hQ0) hX0
    have h2 : (majCutM m X : ℝ) * ((q * q' : ℕ) : ℝ) * (X : ℝ) =
        ((majCutM m X : ℝ) * (q : ℝ) * (X : ℝ)) * (q' : ℝ) := by push_cast; ring
    have h3 := mul_le_mul_of_nonneg_right hQ (Nat.cast_nonneg (n := q') (α := ℝ))
    linarith
  refine ⟨a'', q'', by omega, ?_, ha'', hcop'', k + mm, hdist.trans hwidth⟩
  have h1 : (q'' : ℝ) ≤ ((q * q' : ℕ) : ℝ) := by exact_mod_cast hq''le
  have h2 : (q'' : ℝ) ≤ (q : ℝ) * (majCutM m X : ℝ) := by
    have hq'le : (q' : ℝ) ≤ (majCutM m X : ℝ) := by exact_mod_cast hq'2
    push_cast at h1
    nlinarith
  have h3 : (q'' : ℝ) ≤ (Taskf2cfa0aabd59ed15a902a34e_arcLevel A X : ℝ) := le_trans h2 hlev
  exact_mod_cast h3

/-! ### Measurability of the major arcs -/

theorem mArcs_measurable (A X : ℕ) : MeasurableSet (mArcs A X) := by
  classical
  have h : mArcs A X =
      ⋃ t : ℕ × ℕ × ℤ,
        if 1 ≤ t.2.1 ∧ t.2.1 ≤ Taskf2cfa0aabd59ed15a902a34e_arcLevel A X ∧
            t.1 < t.2.1 ∧ Nat.Coprime t.1 t.2.1 then
          Set.Icc ((t.1 : ℝ) / (t.2.1 : ℝ) + (t.2.2 : ℝ) -
              (Taskf2cfa0aabd59ed15a902a34e_arcWidth A X : ℝ) / ((t.2.1 : ℝ) * (X : ℝ)))
            ((t.1 : ℝ) / (t.2.1 : ℝ) + (t.2.2 : ℝ) +
              (Taskf2cfa0aabd59ed15a902a34e_arcWidth A X : ℝ) / ((t.2.1 : ℝ) * (X : ℝ)))
        else ∅ := by
    ext α
    simp only [mArcs, Taskf2cfa0aabd59ed15a902a34e_majArcs, Set.mem_iUnion]
    constructor
    · rintro ⟨a, q, h1, h2, h3, h4, k, hk⟩
      refine ⟨(a, q, k), ?_⟩
      have hP : 1 ≤ q ∧ q ≤ Taskf2cfa0aabd59ed15a902a34e_arcLevel A X ∧ a < q ∧
          Nat.Coprime a q := ⟨h1, h2, h3, h4⟩
      split_ifs with hP'
      · rw [Set.mem_Icc]
        have hk' := abs_le.mp hk
        constructor <;> linarith
      · exact absurd hP hP'
    · rintro ⟨⟨a, q, k⟩, h⟩
      split_ifs at h with hP
      · obtain ⟨h1, h2, h3, h4⟩ := hP
        refine ⟨a, q, h1, h2, h3, h4, k, ?_⟩
        rw [Set.mem_Icc] at h
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      · exact absurd h (Set.notMem_empty α)
  rw [h]
  refine MeasurableSet.iUnion (fun t => ?_)
  split_ifs with hP
  · exact measurableSet_Icc
  · exact MeasurableSet.empty

end Taskf2cfa0aabd59ed15a902a34e_minor_energy_aux

namespace Taskf2cfa0aabd59ed15a902a34e_minor_energy_aux

/-! ### The masked cell integrand -/

noncomputable def fper (m X D L : ℕ) (u : ℝ) : ℝ :=
  (perArcs m X D)ᶜ.indicator (fun t => ‖BulkCircle.S L D t‖ ^ 2) u

theorem fper_nonneg (m X D L : ℕ) (u : ℝ) : 0 ≤ fper m X D L u := by
  unfold fper
  by_cases h : u ∈ (perArcs m X D)ᶜ
  · rw [Set.indicator_of_mem h]; exact sq_nonneg _
  · rw [Set.indicator_of_notMem h]

theorem fper_periodic (m X D L : ℕ) (u : ℝ) : fper m X D L (u + 1) = fper m X D L u := by
  have hmem := perArcs_periodic m X D u
  by_cases h : u ∈ perArcs m X D
  · have h1 : u + 1 ∈ perArcs m X D := hmem.mpr h
    have h2 : u ∉ (perArcs m X D)ᶜ := fun hh => (Set.mem_compl_iff _ _).mp hh h
    have h3 : u + 1 ∉ (perArcs m X D)ᶜ := fun hh => (Set.mem_compl_iff _ _).mp hh h1
    simp only [fper, Set.indicator_of_notMem h2, Set.indicator_of_notMem h3, S_periodic]
  · have h1 : u + 1 ∉ perArcs m X D := fun hh => h (hmem.mp hh)
    have h2 : u ∈ (perArcs m X D)ᶜ := h
    have h3 : u + 1 ∈ (perArcs m X D)ᶜ := h1
    simp only [fper, Set.indicator_of_mem h2, Set.indicator_of_mem h3, S_periodic]

theorem ind_intervalIntegrable {s : Set ℝ} (hs : MeasurableSet s) {f : ℝ → ℝ}
    (hf : Continuous f) (a b : ℝ) :
    IntervalIntegrable (fun t => s.indicator f t) volume a b := by
  have hi := hf.intervalIntegrable (μ := volume) a b
  exact ⟨hi.1.indicator hs, hi.2.indicator hs⟩

theorem fper_intervalIntegrable (m X D L : ℕ) (a b : ℝ) :
    IntervalIntegrable (fper m X D L) volume a b :=
  ind_intervalIntegrable (perArcs_measurable m X D).compl ((S_cont L D).norm.pow 2) a b

theorem fper_le_arcs (m X D L : ℕ) (t : ℝ) :
    fper m X D L t ≤
      (GoldbachBlockGeometry.arcs (majCutM m X) D)ᶜ.indicator
        (fun u => ‖BulkCircle.S L D u‖ ^ 2) t := by
  unfold fper
  by_cases ht : t ∈ GoldbachBlockGeometry.arcs (majCutM m X) D
  · have ht' : t ∈ perArcs m X D := arcs_subset_perArcs m X D ht
    have h1 : t ∉ (perArcs m X D)ᶜ := fun hh => (Set.mem_compl_iff _ _).mp hh ht'
    have h2 : t ∉ (GoldbachBlockGeometry.arcs (majCutM m X) D)ᶜ :=
      fun hh => (Set.mem_compl_iff _ _).mp hh ht
    rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
  · rw [Set.indicator_of_mem ((Set.mem_compl_iff _ _).mpr ht)]
    by_cases h2 : t ∈ (perArcs m X D)ᶜ
    · rw [Set.indicator_of_mem h2]
    · rw [Set.indicator_of_notMem h2]
      exact sq_nonneg _

/-! ### The parametric cell bound -/

theorem cell_bound_per (m : ℕ) (hm : 1 ≤ m) (hhigh : highBound m) (hlow : lowBound m) :
    ∀ᶠ X : ℕ in Filter.atTop, ∀ L D : ℕ,
      scale X ≤ 10 * L → L + D + 1 ≤ scale X → 2 * majCutM m X ≤ D →
      ∀ j < window X,
        (∫ t in ((j : ℝ) / (window X : ℝ))..(((j : ℝ) + 1) / (window X : ℝ)),
          fper m X D L t) ≤ (scale X : ℝ) / (logScale X : ℝ) ^ (3 * m) := by
  filter_upwards [hhigh, hlow, geometryM m hm, Filter.eventually_ge_atTop (1 : ℕ)]
    with X hhi hlo hgeom hX
  intro L D hL hupper hD j hj
  obtain ⟨hqr, _hQH, _hphys, _hcut, _hprog, _hR4, _hg8⟩ := hgeom
  have hQpos : 0 < denCutM m X := pow_pos (logScale_pos X) _
  have hRpos : 0 < appBoundM m X := by omega
  have hHp : 0 < window X := hRpos.trans_le (Nat.div_le_self _ _)
  have hHr : 0 < (window X : ℝ) := by exact_mod_cast hHp
  let α : ℝ := (j : ℝ) / (window X : ℝ)
  have hα : α ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · dsimp [α]; positivity
    · apply (div_le_one hHr).mpr
      exact_mod_cast hj.le
  have hab : (j : ℝ) / (window X : ℝ) ≤ ((j : ℝ) + 1) / (window X : ℝ) :=
    div_le_div_of_nonneg_right (by linarith) hHr.le
  obtain ⟨q, a, hq, hqR, ha, hc, happ⟩ :=
    GoldbachBeaumontHigh.endpoint_approximant (appBoundM m X) hRpos α hα
  have hmono : (∫ t in ((j : ℝ) / (window X : ℝ))..(((j : ℝ) + 1) / (window X : ℝ)),
      fper m X D L t) ≤
      ∫ t in ((j : ℝ) / (window X : ℝ))..(((j : ℝ) + 1) / (window X : ℝ)),
        (GoldbachBlockGeometry.arcs (majCutM m X) D)ᶜ.indicator
          (fun u => ‖BulkCircle.S L D u‖ ^ 2) t :=
    intervalIntegral.integral_mono_on hab (fper_intervalIntegrable m X D L _ _)
      (ind_intervalIntegrable (GoldbachEstermann.measurable_block_arcs _ _).compl
        ((S_cont L D).norm.pow 2) _ _)
      (fun t _ => fper_le_arcs m X D L t)
  by_cases hqsmall : q ≤ denCutM m X
  · exact hmono.trans (hlo L D q a j hL hupper hD hq hqsmall ha hc happ)
  · have hqbig : denCutM m X < q := Nat.lt_of_not_ge hqsmall
    have he := hhi L D hupper α a q hqbig hqR hc happ
    have hmask := GoldbachBeaumontHigh.masked_cell_le
      (GoldbachBlockGeometry.arcs (majCutM m X) D)ᶜ
      (GoldbachEstermann.measurable_block_arcs _ _).compl _ (S_cont L D)
      α (α + 1 / (window X : ℝ)) (by linarith [one_div_pos.mpr hHr])
    have hend : α + 1 / (window X : ℝ) = ((j : ℝ) + 1) / (window X : ℝ) := by
      dsimp [α]; ring
    have hresult := hmask.trans he
    rw [hend] at hresult
    dsimp only [α] at hresult
    exact hmono.trans hresult

theorem cell_le (m X D L : ℕ) (E : ℝ) (hWpos : 0 < window X)
    (hcell : ∀ j < window X,
      (∫ t in ((j : ℝ) / (window X : ℝ))..(((j : ℝ) + 1) / (window X : ℝ)),
        fper m X D L t) ≤ E)
    (j : ℕ) (hj : j ≤ window X) :
    (∫ t in ((j : ℝ) / (window X : ℝ))..(((j : ℝ) + 1) / (window X : ℝ)),
      fper m X D L t) ≤ E := by
  by_cases hjW : j < window X
  · exact hcell j hjW
  · have hjeq : j = window X := by omega
    subst hjeq
    have hW : 0 < (window X : ℝ) := by exact_mod_cast hWpos
    have h1 : ((window X : ℝ) / (window X : ℝ)) = 1 := by field_simp
    have h2 : (((window X : ℝ) + 1) / (window X : ℝ)) = 1 + 1 / (window X : ℝ) := by
      have : ((window X : ℝ) + 1) / (window X : ℝ) =
          (window X : ℝ) / (window X : ℝ) + 1 / (window X : ℝ) := by ring
      rw [this, h1]
    have hshift : (∫ t in ((window X : ℝ) / (window X : ℝ))..(((window X : ℝ) + 1) / (window X : ℝ)),
        fper m X D L t) = ∫ t in (0 : ℝ)..(1 / (window X : ℝ)), fper m X D L t := by
      rw [h1, h2]
      have h := intervalIntegral.integral_comp_add_right (f := fper m X D L)
        (a := (0 : ℝ)) (b := 1 / (window X : ℝ)) 1
      rw [show (0 : ℝ) + 1 = 1 by ring,
          show 1 / (window X : ℝ) + 1 = 1 + 1 / (window X : ℝ) by ring] at h
      rw [← h]
      refine intervalIntegral.integral_congr (fun t _ => ?_)
      exact fper_periodic m X D L t
    rw [hshift]
    have h0 := hcell 0 hWpos
    simpa using h0

theorem short_bound1 (m X D L : ℕ) (E : ℝ) (hE : 0 ≤ E) (hWpos : 0 < window X)
    (hcell : ∀ j < window X,
      (∫ t in ((j : ℝ) / (window X : ℝ))..(((j : ℝ) + 1) / (window X : ℝ)),
        fper m X D L t) ≤ E)
    (s ℓ : ℝ) (hs : 0 ≤ s) (hℓ : 0 ≤ ℓ) (hℓW : ℓ ≤ 1 / (window X : ℝ)) (hs1 : s + ℓ ≤ 1) :
    (∫ t in s..(s + ℓ), fper m X D L t) ≤ 2 * E := by
  have hW : 0 < (window X : ℝ) := by exact_mod_cast hWpos
  set j : ℕ := ⌊s * (window X : ℝ)⌋₊
  have hj0 : (j : ℝ) ≤ s * (window X : ℝ) := Nat.floor_le (mul_nonneg hs hW.le)
  have hj1 : s * (window X : ℝ) < (j : ℝ) + 1 := Nat.lt_floor_add_one (s * (window X : ℝ))
  by_cases hjW : j < window X
  · have hlo : (j : ℝ) / (window X : ℝ) ≤ s := by
      rw [div_le_iff₀ hW]
      nlinarith
    have hhi : s + ℓ ≤ ((j : ℝ) + 2) / (window X : ℝ) := by
      have h1 : s < ((j : ℝ) + 1) / (window X : ℝ) := by
        rw [lt_div_iff₀ hW]; linarith
      have h3 : ((j : ℝ) + 1) / (window X : ℝ) + 1 / (window X : ℝ) =
          ((j : ℝ) + 2) / (window X : ℝ) := by ring
      linarith
    have hmono : (∫ t in s..(s + ℓ), fper m X D L t) ≤
        ∫ t in ((j : ℝ) / (window X : ℝ))..(((j : ℝ) + 2) / (window X : ℝ)),
          fper m X D L t := by
      have hsplit : (∫ t in ((j : ℝ) / (window X : ℝ))..(((j : ℝ) + 2) / (window X : ℝ)),
          fper m X D L t) =
          (∫ t in ((j : ℝ) / (window X : ℝ))..s, fper m X D L t) +
          (∫ t in s..(s + ℓ), fper m X D L t) +
          (∫ t in (s + ℓ)..(((j : ℝ) + 2) / (window X : ℝ)), fper m X D L t) := by
        rw [intervalIntegral.integral_add_adjacent_intervals
              (fper_intervalIntegrable m X D L _ _) (fper_intervalIntegrable m X D L _ _),
            intervalIntegral.integral_add_adjacent_intervals
              (fper_intervalIntegrable m X D L _ _) (fper_intervalIntegrable m X D L _ _)]
      have hn1 : 0 ≤ ∫ t in ((j : ℝ) / (window X : ℝ))..s, fper m X D L t :=
        intervalIntegral.integral_nonneg hlo (fun t _ => fper_nonneg m X D L t)
      have hn2 : 0 ≤ ∫ t in (s + ℓ)..(((j : ℝ) + 2) / (window X : ℝ)), fper m X D L t :=
        intervalIntegral.integral_nonneg (by linarith) (fun t _ => fper_nonneg m X D L t)
      linarith
    have hsplit2 : (∫ t in ((j : ℝ) / (window X : ℝ))..(((j : ℝ) + 2) / (window X : ℝ)),
        fper m X D L t) =
        (∫ t in ((j : ℝ) / (window X : ℝ))..(((j : ℝ) + 1) / (window X : ℝ)),
          fper m X D L t) +
        (∫ t in (((j : ℝ) + 1) / (window X : ℝ))..(((j : ℝ) + 2) / (window X : ℝ)),
          fper m X D L t) := by
      rw [intervalIntegral.integral_add_adjacent_intervals
            (fper_intervalIntegrable m X D L _ _) (fper_intervalIntegrable m X D L _ _)]
    have hc1 := cell_le m X D L E hWpos hcell j hjW.le
    have hc2 := cell_le m X D L E hWpos hcell (j + 1) (by omega)
    have hcast : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
    rw [hcast] at hc2
    have hcast2 : (j : ℝ) + 1 + 1 = (j : ℝ) + 2 := by ring
    rw [hcast2] at hc2
    linarith
  · have hjge : window X ≤ j := by omega
    have hs1' : 1 ≤ s := by
      have h1 : (window X : ℝ) ≤ (j : ℝ) := by exact_mod_cast hjge
      have h2 : (window X : ℝ) ≤ s * (window X : ℝ) := le_trans h1 hj0
      have h3 : (window X : ℝ) / (window X : ℝ) ≤ s * (window X : ℝ) / (window X : ℝ) :=
        div_le_div_of_nonneg_right h2 hW.le
      rw [div_self hW.ne', mul_div_cancel_right₀ _ hW.ne'] at h3
      exact h3
    have hℓ0 : ℓ = 0 := by linarith
    subst hℓ0
    simp
    linarith

set_option maxHeartbeats 1600000 in
theorem short_bound (m X D L : ℕ) (E : ℝ) (hE : 0 ≤ E) (hWpos : 0 < window X)
    (hcell : ∀ j < window X,
      (∫ t in ((j : ℝ) / (window X : ℝ))..(((j : ℝ) + 1) / (window X : ℝ)),
        fper m X D L t) ≤ E)
    (s ℓ : ℝ) (hs : 0 ≤ s) (hℓ : 0 ≤ ℓ) (hℓW : ℓ ≤ 1 / (window X : ℝ)) (hs2 : s + ℓ ≤ 2) :
    (∫ t in s..(s + ℓ), fper m X D L t) ≤ 4 * E := by
  have h2E : 2 * E ≤ 4 * E := by linarith
  by_cases hA : s + ℓ ≤ 1
  · exact (short_bound1 m X D L E hE hWpos hcell s ℓ hs hℓ hℓW hA).trans h2E
  · by_cases hB : 1 ≤ s
    · have hshift : (∫ t in s..(s + ℓ), fper m X D L t) =
          ∫ t in (s - 1)..(s + ℓ - 1), fper m X D L t := by
        have h := intervalIntegral.integral_comp_add_right (f := fper m X D L)
          (a := s - 1) (b := s + ℓ - 1) 1
        rw [show (s - 1) + 1 = s by ring, show (s + ℓ - 1) + 1 = s + ℓ by ring] at h
        rw [← h]
        refine intervalIntegral.integral_congr (fun t _ => ?_)
        exact fper_periodic m X D L t
      rw [hshift]
      have h1 := short_bound1 m X D L E hE hWpos hcell (s - 1) ℓ (by linarith) hℓ hℓW
        (by linarith)
      have heq : (s - 1) + ℓ = s + ℓ - 1 := by ring
      rw [heq] at h1
      exact h1.trans h2E
    · have hsplit : (∫ t in s..(s + ℓ), fper m X D L t) =
          (∫ t in s..(1 : ℝ), fper m X D L t) + (∫ t in (1 : ℝ)..(s + ℓ), fper m X D L t) := by
        rw [intervalIntegral.integral_add_adjacent_intervals
              (fper_intervalIntegrable m X D L _ _) (fper_intervalIntegrable m X D L _ _)]
      have h1 : (∫ t in s..(1 : ℝ), fper m X D L t) ≤ 2 * E := by
        have hh := short_bound1 m X D L E hE hWpos hcell s (1 - s) hs (by linarith) (by linarith)
          (by linarith)
        have heq : s + (1 - s) = 1 := by ring
        rw [heq] at hh
        exact hh
      have h2 : (∫ t in (1 : ℝ)..(s + ℓ), fper m X D L t) ≤ 2 * E := by
        have hshift : (∫ t in (1 : ℝ)..(s + ℓ), fper m X D L t) =
            ∫ t in (0 : ℝ)..(s + ℓ - 1), fper m X D L t := by
          have h := intervalIntegral.integral_comp_add_right (f := fper m X D L)
            (a := (0 : ℝ)) (b := s + ℓ - 1) 1
          rw [show (0 : ℝ) + 1 = 1 by ring, show s + ℓ - 1 + 1 = s + ℓ by ring] at h
          rw [← h]
          refine intervalIntegral.integral_congr (fun t _ => ?_)
          exact fper_periodic m X D L t
        rw [hshift]
        have hh := short_bound1 m X D L E hE hWpos hcell 0 (s + ℓ - 1) (by linarith) (by linarith)
          (by linarith) (by linarith)
        have heq : (0 : ℝ) + (s + ℓ - 1) = s + ℓ - 1 := by ring
        rw [heq] at hh
        exact hh
      calc
        (∫ t in s..(s + ℓ), fper m X D L t) =
            (∫ t in s..(1 : ℝ), fper m X D L t) + (∫ t in (1 : ℝ)..(s + ℓ), fper m X D L t) :=
          hsplit
        _ ≤ 2 * E + 2 * E := add_le_add h1 h2
        _ = 4 * E := by ring

/-! ### The class-restricted cell bound -/

noncomputable def shiftInd (A X D L q r : ℕ) (u : ℝ) : ℝ :=
  (mArcs A X)ᶜ.indicator (fun _ => ‖BulkCircle.S L D u‖ ^ 2) (u - (r : ℝ) / (q : ℝ))

theorem shiftInd_eq (A X D L q r : ℕ) :
    shiftInd A X D L q r = ((fun v : ℝ => v - (r : ℝ) / (q : ℝ)) ⁻¹' (mArcs A X)ᶜ).indicator
      (fun v => ‖BulkCircle.S L D v‖ ^ 2) := by
  funext u
  unfold shiftInd
  by_cases h1 : u - (r : ℝ) / (q : ℝ) ∈ (mArcs A X)ᶜ
  · have h1' : u ∈ (fun v : ℝ => v - (r : ℝ) / (q : ℝ)) ⁻¹' (mArcs A X)ᶜ :=
      Set.mem_preimage.mpr h1
    rw [Set.indicator_of_mem h1, Set.indicator_of_mem h1']
  · have h1' : u ∉ (fun v : ℝ => v - (r : ℝ) / (q : ℝ)) ⁻¹' (mArcs A X)ᶜ :=
      fun h => h1 (Set.mem_preimage.mp h)
    rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h1']

theorem shiftInd_intervalIntegrable (A X D L q r : ℕ) (a b : ℝ) :
    IntervalIntegrable (shiftInd A X D L q r) volume a b := by
  rw [shiftInd_eq]
  exact ind_intervalIntegrable
    ((mArcs_measurable A X).compl.preimage (measurable_id.sub measurable_const))
    ((S_cont L D).norm.pow 2) a b

theorem shiftInd_cv (A X D L q r : ℕ) (a b : ℝ) :
    (∫ t in a..b, (mArcs A X)ᶜ.indicator
      (fun u => ‖BulkCircle.S L D (u + (r : ℝ) / (q : ℝ))‖ ^ 2) t) =
      ∫ u in (a + (r : ℝ) / (q : ℝ))..(b + (r : ℝ) / (q : ℝ)), shiftInd A X D L q r u := by
  have h := intervalIntegral.integral_comp_add_right (f := shiftInd A X D L q r)
    (a := a) (b := b) ((r : ℝ) / (q : ℝ))
  rw [← h]
  refine intervalIntegral.integral_congr (fun t _ => ?_)
  unfold shiftInd
  rw [show t + (r : ℝ) / (q : ℝ) - (r : ℝ) / (q : ℝ) = t by ring]
  by_cases ht : t ∈ mArcs A X
  · have hn : t ∉ (mArcs A X)ᶜ := fun hh => (Set.mem_compl_iff _ _).mp hh ht
    rw [Set.indicator_of_notMem hn, Set.indicator_of_notMem hn]
  · have hm : t ∈ (mArcs A X)ᶜ := (Set.mem_compl_iff _ _).mpr ht
    rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm]

theorem ind_shift_le_fper (A m X D L q r : ℕ)
    (hshift : ∀ u ∈ perArcs m X D, u - (r : ℝ) / (q : ℝ) ∈ mArcs A X) (u : ℝ) :
    shiftInd A X D L q r u ≤ fper m X D L u := by
  unfold shiftInd fper
  by_cases hu : u ∈ perArcs m X D
  · have h1 : u - (r : ℝ) / (q : ℝ) ∉ (mArcs A X)ᶜ :=
      fun hh => (Set.mem_compl_iff _ _).mp hh (hshift u hu)
    have h2 : u ∉ (perArcs m X D)ᶜ := fun hh => (Set.mem_compl_iff _ _).mp hh hu
    rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
  · rw [Set.indicator_of_mem ((Set.mem_compl_iff _ _).mpr hu)]
    by_cases h1 : u - (r : ℝ) / (q : ℝ) ∈ (mArcs A X)ᶜ
    · rw [Set.indicator_of_mem h1]
    · rw [Set.indicator_of_notMem h1]
      exact sq_nonneg _

set_option maxHeartbeats 1600000 in
theorem cell_shift_bound (A m X D L q r : ℕ) (E : ℝ) (hE : 0 ≤ E) (hq : 0 < q) (hr : r < q)
    (hWpos : 0 < window X)
    (hshift : ∀ u ∈ perArcs m X D, u - (r : ℝ) / (q : ℝ) ∈ mArcs A X)
    (hcell : ∀ j < window X,
      (∫ t in ((j : ℝ) / (window X : ℝ))..(((j : ℝ) + 1) / (window X : ℝ)),
        fper m X D L t) ≤ E)
    (j : ℕ) (hj : j < window X) :
    (∫ t in ((j : ℝ) / (window X : ℝ))..(((j : ℝ) + 1) / (window X : ℝ)),
      (mArcs A X)ᶜ.indicator
        (fun u => ‖BulkCircle.S L D (u + (r : ℝ) / (q : ℝ))‖ ^ 2) t) ≤ 4 * E := by
  have hW : 0 < (window X : ℝ) := by exact_mod_cast hWpos
  have hqpos : 0 < (q : ℝ) := by exact_mod_cast hq
  have h1W : 0 ≤ 1 / (window X : ℝ) := div_nonneg zero_le_one hW.le
  have hb : ((j : ℝ) + 1) / (window X : ℝ) + (r : ℝ) / (q : ℝ) =
      ((j : ℝ) / (window X : ℝ) + (r : ℝ) / (q : ℝ)) + 1 / (window X : ℝ) := by ring
  rw [shiftInd_cv A X D L q r ((j : ℝ) / (window X : ℝ)) (((j : ℝ) + 1) / (window X : ℝ)), hb]
  have hmono : (∫ u in (((j : ℝ) / (window X : ℝ)) + (r : ℝ) / (q : ℝ))..
      ((((j : ℝ) / (window X : ℝ)) + (r : ℝ) / (q : ℝ)) + 1 / (window X : ℝ)),
      shiftInd A X D L q r u) ≤
      ∫ u in (((j : ℝ) / (window X : ℝ)) + (r : ℝ) / (q : ℝ))..
        ((((j : ℝ) / (window X : ℝ)) + (r : ℝ) / (q : ℝ)) + 1 / (window X : ℝ)),
        fper m X D L u := by
    refine intervalIntegral.integral_mono_on (by linarith)
      (shiftInd_intervalIntegrable A X D L q r _ _)
      (fper_intervalIntegrable m X D L _ _)
      (fun u _ => ind_shift_le_fper A m X D L q r hshift u)
  have hsb : (∫ u in (((j : ℝ) / (window X : ℝ)) + (r : ℝ) / (q : ℝ))..
      ((((j : ℝ) / (window X : ℝ)) + (r : ℝ) / (q : ℝ)) + 1 / (window X : ℝ)),
      fper m X D L u) ≤ 4 * E := by
    refine short_bound m X D L E hE hWpos hcell
      (((j : ℝ) / (window X : ℝ)) + (r : ℝ) / (q : ℝ)) (1 / (window X : ℝ))
      (add_nonneg (div_nonneg (Nat.cast_nonneg _) hW.le)
        (div_nonneg (Nat.cast_nonneg _) hqpos.le))
      h1W le_rfl ?_
    have h1 : ((j : ℝ) + 1) / (window X : ℝ) ≤ 1 := by
      rw [div_le_one hW]
      have h2 : (j : ℝ) + 1 ≤ (window X : ℝ) := by exact_mod_cast hj
      linarith
    have h3 : ((j : ℝ) / (window X : ℝ)) + 1 / (window X : ℝ) =
        (((j : ℝ) + 1) / (window X : ℝ)) := by ring
    have hrq : (r : ℝ) / (q : ℝ) ≤ 1 := by
      rw [div_le_one hqpos]
      exact_mod_cast hr.le
    linarith
  exact hmono.trans hsb

theorem class_pointwise (A X y q a : ℕ) (hq : 0 < q) (ha : a < q)
    (hLH : cLo X y < cHi X y) (t : ℝ) :
    (mArcs A X)ᶜ.indicator (fun u => ‖cSum q a X y u‖ ^ 2) t ≤
      (1 / (q : ℝ)) * ∑ r ∈ Finset.range q,
        (mArcs A X)ᶜ.indicator
          (fun u => ‖BulkCircle.S (cLo X y) (Dlen X y) (u + (r : ℝ) / (q : ℝ))‖ ^ 2) t := by
  have hqpos : 0 < (q : ℝ) := by exact_mod_cast hq
  by_cases ht : t ∈ (mArcs A X)ᶜ
  · rw [Set.indicator_of_mem ht]
    have h1 : ‖cSum q a X y t‖ ^ 2 ≤ (1 / (q : ℝ)) * ∑ r ∈ Finset.range q,
        ‖BulkCircle.S (cLo X y) (Dlen X y) (t + (r : ℝ) / (q : ℝ))‖ ^ 2 := by
      rw [classSum_shift q a X y hq ha hLH t]
      set Sr : ℕ → ℝ := fun r =>
        ‖BulkCircle.S (cLo X y) (Dlen X y) (t + (r : ℝ) / (q : ℝ))‖
      have hnorm : ‖((q : ℂ))⁻¹ * ∑ r ∈ Finset.range q,
          phs (-(a : ℝ) * (r : ℝ) / (q : ℝ)) *
            BulkCircle.S (cLo X y) (Dlen X y) (t + (r : ℝ) / (q : ℝ))‖ ≤
          (1 / (q : ℝ)) * ∑ r ∈ Finset.range q, Sr r := by
        rw [norm_mul]
        have hinv : ‖((q : ℂ))⁻¹‖ = 1 / (q : ℝ) := by
          rw [norm_inv, Complex.norm_natCast, ← one_div]
        rw [hinv]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc
          ‖∑ r ∈ Finset.range q, phs (-(a : ℝ) * (r : ℝ) / (q : ℝ)) *
              BulkCircle.S (cLo X y) (Dlen X y) (t + (r : ℝ) / (q : ℝ))‖ ≤
            ∑ r ∈ Finset.range q, ‖phs (-(a : ℝ) * (r : ℝ) / (q : ℝ)) *
              BulkCircle.S (cLo X y) (Dlen X y) (t + (r : ℝ) / (q : ℝ))‖ := norm_sum_le _ _
          _ = ∑ r ∈ Finset.range q, Sr r := by
            refine Finset.sum_congr rfl (fun r _ => ?_)
            dsimp [Sr]
            rw [norm_mul, phs_norm, one_mul]
      have hsq : (∑ r ∈ Finset.range q, Sr r) ^ 2 ≤
          (q : ℝ) * ∑ r ∈ Finset.range q, Sr r ^ 2 := by
        have := sq_sum_le_card_mul_sum_sq (s := Finset.range q) (f := Sr)
        simpa only [Finset.card_range] using this
      calc
        ‖((q : ℂ))⁻¹ * ∑ r ∈ Finset.range q, phs (-(a : ℝ) * (r : ℝ) / (q : ℝ)) *
            BulkCircle.S (cLo X y) (Dlen X y) (t + (r : ℝ) / (q : ℝ))‖ ^ 2 ≤
          ((1 / (q : ℝ)) * ∑ r ∈ Finset.range q, Sr r) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hnorm 2
        _ = (1 / (q : ℝ)) ^ 2 * (∑ r ∈ Finset.range q, Sr r) ^ 2 := by ring
        _ ≤ (1 / (q : ℝ)) ^ 2 * ((q : ℝ) * ∑ r ∈ Finset.range q, Sr r ^ 2) := by
          refine mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = (1 / (q : ℝ)) * ∑ r ∈ Finset.range q, Sr r ^ 2 := by
          field_simp
    have h2 : (∑ r ∈ Finset.range q, (mArcs A X)ᶜ.indicator
        (fun u => ‖BulkCircle.S (cLo X y) (Dlen X y) (u + (r : ℝ) / (q : ℝ))‖ ^ 2) t) =
        ∑ r ∈ Finset.range q,
          ‖BulkCircle.S (cLo X y) (Dlen X y) (t + (r : ℝ) / (q : ℝ))‖ ^ 2 := by
      refine Finset.sum_congr rfl (fun r _ => ?_)
      rw [Set.indicator_of_mem ht]
    rw [h2]
    exact h1
  · rw [Set.indicator_of_notMem ht]
    refine mul_nonneg (by positivity) (Finset.sum_nonneg (fun r _ => ?_))
    by_cases ht' : t ∈ (mArcs A X)ᶜ
    · rw [Set.indicator_of_mem ht']
      exact sq_nonneg _
    · rw [Set.indicator_of_notMem ht']

theorem class_integral (A X y q a : ℕ) (hq : 0 < q) (ha : a < q)
    (hLH : cLo X y < cHi X y) (j : ℕ) :
    (∫ t in ((j : ℝ) / (window X : ℝ))..(((j : ℝ) + 1) / (window X : ℝ)),
      (mArcs A X)ᶜ.indicator (fun u => ‖cSum q a X y u‖ ^ 2) t) ≤
      (1 / (q : ℝ)) * ∑ r ∈ Finset.range q,
        ∫ t in ((j : ℝ) / (window X : ℝ))..(((j : ℝ) + 1) / (window X : ℝ)),
          (mArcs A X)ᶜ.indicator
            (fun u => ‖BulkCircle.S (cLo X y) (Dlen X y) (u + (r : ℝ) / (q : ℝ))‖ ^ 2) t := by
  have hab : (j : ℝ) / (window X : ℝ) ≤ ((j : ℝ) + 1) / (window X : ℝ) :=
    div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  have hi1 : ∀ r : ℕ, IntervalIntegrable
      (fun t => (mArcs A X)ᶜ.indicator
        (fun u => ‖BulkCircle.S (cLo X y) (Dlen X y) (u + (r : ℝ) / (q : ℝ))‖ ^ 2) t)
      volume (((j : ℝ) / (window X : ℝ))) (((j : ℝ) + 1) / (window X : ℝ)) := by
    intro r
    exact ind_intervalIntegrable (mArcs_measurable A X).compl
      (((S_cont (cLo X y) (Dlen X y)).comp (continuous_id.add continuous_const)).norm.pow 2) _ _
  have hi2 : IntervalIntegrable (fun t => (1 / (q : ℝ)) * ∑ r ∈ Finset.range q,
      (mArcs A X)ᶜ.indicator
        (fun u => ‖BulkCircle.S (cLo X y) (Dlen X y) (u + (r : ℝ) / (q : ℝ))‖ ^ 2) t)
      volume (((j : ℝ) / (window X : ℝ))) (((j : ℝ) + 1) / (window X : ℝ)) := by
    have hsum := IntervalIntegrable.sum (Finset.range q) (fun r _ => hi1 r)
    have hh := hsum.const_mul (1 / (q : ℝ))
    simpa only [Finset.sum_apply] using hh
  calc
    (∫ t in ((j : ℝ) / (window X : ℝ))..(((j : ℝ) + 1) / (window X : ℝ)),
        (mArcs A X)ᶜ.indicator (fun u => ‖cSum q a X y u‖ ^ 2) t) ≤
      ∫ t in ((j : ℝ) / (window X : ℝ))..(((j : ℝ) + 1) / (window X : ℝ)),
        (1 / (q : ℝ)) * ∑ r ∈ Finset.range q,
          (mArcs A X)ᶜ.indicator
            (fun u => ‖BulkCircle.S (cLo X y) (Dlen X y) (u + (r : ℝ) / (q : ℝ))‖ ^ 2) t :=
      intervalIntegral.integral_mono_on hab
        (ind_intervalIntegrable (mArcs_measurable A X).compl
          ((cSum_cont q a X y).norm.pow 2) _ _)
        hi2
        (fun t _ => class_pointwise A X y q a hq ha hLH t)
    _ = (1 / (q : ℝ)) * ∫ t in ((j : ℝ) / (window X : ℝ))..(((j : ℝ) + 1) / (window X : ℝ)),
          ∑ r ∈ Finset.range q,
            (mArcs A X)ᶜ.indicator
              (fun u => ‖BulkCircle.S (cLo X y) (Dlen X y) (u + (r : ℝ) / (q : ℝ))‖ ^ 2) t := by
      rw [intervalIntegral.integral_const_mul]
    _ = (1 / (q : ℝ)) * ∑ r ∈ Finset.range q,
          ∫ t in ((j : ℝ) / (window X : ℝ))..(((j : ℝ) + 1) / (window X : ℝ)),
            (mArcs A X)ᶜ.indicator
              (fun u => ‖BulkCircle.S (cLo X y) (Dlen X y) (u + (r : ℝ) / (q : ℝ))‖ ^ 2) t := by
      rw [intervalIntegral.integral_finsetSum (fun r _ => hi1 r)]

theorem class_cell (A m X y q a : ℕ) (E : ℝ) (hE : 0 ≤ E) (hq : 0 < q) (ha : a < q)
    (hLH : cLo X y < cHi X y) (hWpos : 0 < window X)
    (hshift : ∀ r < q, ∀ u ∈ perArcs m X (Dlen X y),
      u - (r : ℝ) / (q : ℝ) ∈ mArcs A X)
    (hcell : ∀ j < window X,
      (∫ t in ((j : ℝ) / (window X : ℝ))..(((j : ℝ) + 1) / (window X : ℝ)),
        fper m X (Dlen X y) (cLo X y) t) ≤ E)
    (j : ℕ) (hj : j < window X) :
    (∫ t in ((j : ℝ) / (window X : ℝ))..(((j : ℝ) + 1) / (window X : ℝ)),
      (mArcs A X)ᶜ.indicator (fun u => ‖cSum q a X y u‖ ^ 2) t) ≤ 4 * E := by
  have hqpos : 0 < (q : ℝ) := by exact_mod_cast hq
  calc
    (∫ t in ((j : ℝ) / (window X : ℝ))..(((j : ℝ) + 1) / (window X : ℝ)),
        (mArcs A X)ᶜ.indicator (fun u => ‖cSum q a X y u‖ ^ 2) t) ≤
      (1 / (q : ℝ)) * ∑ r ∈ Finset.range q,
        ∫ t in ((j : ℝ) / (window X : ℝ))..(((j : ℝ) + 1) / (window X : ℝ)),
          (mArcs A X)ᶜ.indicator
            (fun u => ‖BulkCircle.S (cLo X y) (Dlen X y) (u + (r : ℝ) / (q : ℝ))‖ ^ 2) t :=
      class_integral A X y q a hq ha hLH j
    _ ≤ (1 / (q : ℝ)) * ∑ _r ∈ Finset.range q, 4 * E := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun r hr => ?_)) (by positivity)
      exact cell_shift_bound A m X (Dlen X y) (cLo X y) q r E hE hq
        (Finset.mem_range.mp hr) hWpos (hshift r (Finset.mem_range.mp hr)) hcell j hj
    _ = 4 * E := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp

end Taskf2cfa0aabd59ed15a902a34e_minor_energy_aux

namespace Taskf2cfa0aabd59ed15a902a34e_minor_energy_aux

set_option maxRecDepth 400000 in
theorem arc_dominate (A X : ℕ) (hX3 : 3 ≤ X) (hX4 : 4 ≤ X)
    (hL' : 1 + Real.log (2 * (X : ℝ)) ≤ (logScale X : ℝ))
    (q : ℕ) (hq : (q : ℝ) ≤ (1 + Real.log (2 * (X : ℝ))) ^ A) :
    (q : ℝ) * (majCutM (A + 2) X : ℝ) ≤ (1 + Real.log (X : ℝ)) ^ (100 * (A + 1)) ∧
      8 * (majCutM (A + 2) X : ℝ) * (q : ℝ) ≤ (1 + Real.log (X : ℝ)) ^ (200 * (A + 1)) := by
  have hL4 : (logScale X : ℝ) ≤ 4 * Real.log (X : ℝ) :=
    GoldbachBeaumontParameters.logScale_le_four_log hX4
  have hlog2 : 2 ≤ 1 + Real.log (X : ℝ) := by
    have h1 : Real.log 3 ≤ Real.log (X : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hX3)
    linarith [Real.log_three_gt_d9]
  have h1pos : 0 ≤ 1 + Real.log (X : ℝ) := by linarith
  have hpos1 : 0 ≤ 1 + Real.log (2 * (X : ℝ)) := by
    have h1 : (1 : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * X)
    have h2 := Real.log_nonneg h1
    linarith
  have hqL : (q : ℝ) ≤ (logScale X : ℝ) ^ A :=
    hq.trans (pow_le_pow_left₀ hpos1 hL' A)
  have hmaj : (majCutM (A + 2) X : ℝ) = (logScale X : ℝ) ^ (18 * (A + 2)) := by
    simp only [majCutM, Nat.cast_pow]
  have hK : (logScale X : ℝ) ^ (19 * A + 36) ≤ (1 + Real.log (X : ℝ)) ^ (38 * A + 72) := by
    have h1 : (logScale X : ℝ) ≤ (1 + Real.log (X : ℝ)) ^ 2 := by
      have h2 : 4 * Real.log (X : ℝ) ≤ (1 + Real.log (X : ℝ)) ^ 2 := by
        nlinarith [sq_nonneg (1 - Real.log (X : ℝ))]
      linarith
    have h3 := pow_le_pow_left₀ (by positivity) h1 (19 * A + 36)
    rw [← pow_mul] at h3
    convert h3 using 1
    ring
  have hqm : (q : ℝ) * (majCutM (A + 2) X : ℝ) ≤ (logScale X : ℝ) ^ (19 * A + 36) := by
    rw [hmaj]
    calc
      (q : ℝ) * (logScale X : ℝ) ^ (18 * (A + 2)) ≤
        (logScale X : ℝ) ^ A * (logScale X : ℝ) ^ (18 * (A + 2)) :=
        mul_le_mul_of_nonneg_right hqL (by positivity)
      _ = (logScale X : ℝ) ^ (19 * A + 36) := by
        rw [← pow_add]; congr 1; ring
  refine ⟨?_, ?_⟩
  · calc
      (q : ℝ) * (majCutM (A + 2) X : ℝ) ≤ (logScale X : ℝ) ^ (19 * A + 36) := hqm
      _ ≤ (1 + Real.log (X : ℝ)) ^ (38 * A + 72) := hK
      _ ≤ (1 + Real.log (X : ℝ)) ^ (100 * (A + 1)) :=
        pow_le_pow_right₀ (by linarith) (by omega)
  · calc
      8 * (majCutM (A + 2) X : ℝ) * (q : ℝ) =
        8 * ((q : ℝ) * (majCutM (A + 2) X : ℝ)) := by ring
      _ ≤ 8 * (logScale X : ℝ) ^ (19 * A + 36) :=
        mul_le_mul_of_nonneg_left hqm (by norm_num)
      _ ≤ 8 * (1 + Real.log (X : ℝ)) ^ (38 * A + 72) :=
        mul_le_mul_of_nonneg_left hK (by norm_num)
      _ ≤ (1 + Real.log (X : ℝ)) ^ (38 * A + 72) * (1 + Real.log (X : ℝ)) ^ (162 * A + 128) := by
        have h8 : (8 : ℝ) ≤ (1 + Real.log (X : ℝ)) ^ (162 * A + 128) := by
          calc
            (8 : ℝ) = 2 ^ 3 := by norm_num
            _ ≤ 2 ^ (162 * A + 128) := pow_le_pow_right₀ (by norm_num) (by omega)
            _ ≤ (1 + Real.log (X : ℝ)) ^ (162 * A + 128) :=
              pow_le_pow_left₀ (by norm_num) hlog2 _
        have hP : 0 ≤ (1 + Real.log (X : ℝ)) ^ (38 * A + 72) := pow_nonneg h1pos _
        calc
          8 * (1 + Real.log (X : ℝ)) ^ (38 * A + 72) ≤
              (1 + Real.log (X : ℝ)) ^ (162 * A + 128) * (1 + Real.log (X : ℝ)) ^ (38 * A + 72) :=
            mul_le_mul_of_nonneg_right h8 hP
          _ = (1 + Real.log (X : ℝ)) ^ (38 * A + 72) * (1 + Real.log (X : ℝ)) ^ (162 * A + 128) := by
            ring
      _ = (1 + Real.log (X : ℝ)) ^ (200 * (A + 1)) := by
        have hex : 38 * A + 72 + (162 * A + 128) = 200 * (A + 1) := by ring
        rw [← pow_add, hex]

theorem cSum_parseval (q a X y : ℕ) :
    (∫ t in (0 : ℝ)..1, ‖cSum q a X y t‖ ^ 2) ≤
      ((cHi X y - cLo X y : ℕ) : ℝ) * (Real.log (cHi X y : ℝ)) ^ 2 := by
  set w : ℕ → ℝ := fun k =>
    if cLo X y < k ∧ k ≤ cHi X y ∧ Nat.Prime k ∧ k % q = a then Real.log (k : ℝ) else 0
  have hcs : ∀ t : ℝ, cSum q a X y t =
      ∑ k ∈ Finset.range (cHi X y + 1), (w k : ℂ) *
        Complex.exp (((2 * Real.pi * ((k : ℝ) * t) : ℝ) : ℂ) * Complex.I) := by
    intro t
    unfold cSum Taskf2cfa0aabd59ed15a902a34e_classSum
    have hsub : Finset.Ioc (cLo X y) (cHi X y) ⊆ Finset.range (cHi X y + 1) := by
      intro k hk
      simp only [Finset.mem_Ioc, Finset.mem_range] at hk ⊢
      omega
    have hzero : ∀ k ∈ Finset.range (cHi X y + 1), k ∉ Finset.Ioc (cLo X y) (cHi X y) →
        (w k : ℂ) * Complex.exp (((2 * Real.pi * ((k : ℝ) * t) : ℝ) : ℂ) * Complex.I) = 0 := by
      intro k hk hk'
      have hk'' : ¬ (cLo X y < k ∧ k ≤ cHi X y) := by
        simpa only [Finset.mem_Ioc] using hk'
      dsimp [w]
      rw [if_neg (fun h => hk'' ⟨h.1, h.2.1⟩)]
      simp
    rw [← Finset.sum_subset hsub hzero]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    simp only [Finset.mem_Ioc] at hk
    dsimp [w]
    by_cases hp : Nat.Prime k
    · by_cases hm : k % q = a
      · have hc1 : cLo X y < k ∧ k ≤ cHi X y ∧ Nat.Prime k ∧ k % q = a :=
          ⟨hk.1, hk.2, hp, hm⟩
        have hc2 : Nat.Prime k ∧ k % q = a := ⟨hp, hm⟩
        rw [if_pos hc1, if_pos hc2]
        rfl
      · have hc1 : ¬ (cLo X y < k ∧ k ≤ cHi X y ∧ Nat.Prime k ∧ k % q = a) :=
          fun h => hm h.2.2.2
        have hc2 : ¬ (Nat.Prime k ∧ k % q = a) := fun h => hm h.2
        rw [if_neg hc1, if_neg hc2]
        simp
    · have hc1 : ¬ (cLo X y < k ∧ k ≤ cHi X y ∧ Nat.Prime k ∧ k % q = a) :=
        fun h => hp h.2.2.1
      have hc2 : ¬ (Nat.Prime k ∧ k % q = a) := fun h => hp h.1
      rw [if_neg hc1, if_neg hc2]
      simp
  have h2 := continuousParseval_aux (cHi X y) w
  unfold cpPhase at h2
  simp_rw [← hcs] at h2
  calc
    (∫ t in (0 : ℝ)..1, ‖cSum q a X y t‖ ^ 2) = ∑ k ∈ Finset.range (cHi X y + 1), (w k) ^ 2 := h2
    _ ≤ ∑ _k ∈ Finset.Ioc (cLo X y) (cHi X y), (Real.log (cHi X y : ℝ)) ^ 2 := by
      have hle : ∀ k ∈ Finset.range (cHi X y + 1), (w k) ^ 2 ≤
          if cLo X y < k ∧ k ≤ cHi X y then (Real.log (cHi X y : ℝ)) ^ 2 else 0 := by
        intro k hk
        dsimp [w]
        by_cases h1 : cLo X y < k ∧ k ≤ cHi X y
        · by_cases h2 : Nat.Prime k ∧ k % q = a
          · rw [if_pos ⟨h1.1, h1.2, h2.1, h2.2⟩, if_pos h1]
            have hk1 : 1 ≤ k := by omega
            have hlog : Real.log (k : ℝ) ≤ Real.log (cHi X y : ℝ) :=
              Real.log_le_log (by exact_mod_cast (by omega : 0 < k)) (by exact_mod_cast h1.2)
            have hlog0 : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast hk1)
            exact pow_le_pow_left₀ hlog0 hlog 2
          · rw [if_neg (fun h => h2 ⟨h.2.2.1, h.2.2.2⟩), if_pos h1]
            have hz : (0 : ℝ) ^ 2 = 0 := by ring
            rw [hz]
            exact sq_nonneg _
        · rw [if_neg (fun h => h1 ⟨h.1, h.2.1⟩), if_neg h1]
          have hz : (0 : ℝ) ^ 2 = 0 := by ring
          rw [hz]
      calc
        (∑ k ∈ Finset.range (cHi X y + 1), (w k) ^ 2) ≤
            ∑ k ∈ Finset.range (cHi X y + 1),
              (if cLo X y < k ∧ k ≤ cHi X y then (Real.log (cHi X y : ℝ)) ^ 2 else 0) :=
          Finset.sum_le_sum hle
        _ = ∑ k ∈ (Finset.range (cHi X y + 1)).filter
              (fun k => cLo X y < k ∧ k ≤ cHi X y), (Real.log (cHi X y : ℝ)) ^ 2 := by
          rw [← Finset.sum_filter]
        _ = ∑ _k ∈ Finset.Ioc (cLo X y) (cHi X y), (Real.log (cHi X y : ℝ)) ^ 2 := by
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext k
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
          omega
    _ = ((cHi X y - cLo X y : ℕ) : ℝ) * (Real.log (cHi X y : ℝ)) ^ 2 := by
      simp [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc]

theorem amgm_norm (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    u * v ≤ (1 / 2 : ℝ) * (u ^ 2 + v ^ 2) := by
  nlinarith [sq_nonneg (u - v)]

theorem energy_main (A : ℕ) :
    ∃ (C : ℝ) (X₀ : ℕ), 0 < C ∧
      ∀ X : ℕ, X₀ ≤ X → ∀ y : ℕ, X ≤ y → y ≤ 2 * X →
      ∀ q a b : ℕ, 1 ≤ q →
        (q : ℝ) ≤ (1 + Real.log (2 * (X : ℝ))) ^ A →
        a < q → b < q → a.Coprime q → b.Coprime q →
        (∑ n ∈ Finset.Icc y (y + Nat.sqrt X),
          ‖Taskf2cfa0aabd59ed15a902a34e_minorCoeff A X y q a b n‖ ^ 2) ≤
          C * (Nat.sqrt X : ℝ) * ((X : ℝ) / (1 + Real.log (2 * (X : ℝ))) ^ A) ^ 2 /
            (1 + Real.log (2 * (X : ℝ))) ^ (A + 2) := by
  have hm : 1 ≤ A + 2 := by omega
  have hhigh : highBound (A + 2) :=
    high_cells (A + 2) hm
      (all_box_cells (A + 2) hm (typeII_cells (A + 2) hm) (residual_cells (A + 2) hm))
  have hlow : lowBound (A + 2) :=
    low_denominator_cellM (A + 2) hm (prefix_errorM (A + 2) hm) (pktRadM_bounds (A + 2))
  have hev : ∀ᶠ X : ℕ in Filter.atTop, ∀ y q a b : ℕ, X ≤ y → y ≤ 2 * X → 1 ≤ q →
      (q : ℝ) ≤ (1 + Real.log (2 * (X : ℝ))) ^ A →
      a < q → b < q → a.Coprime q → b.Coprime q →
      (∑ n ∈ Finset.Icc y (y + Nat.sqrt X),
        ‖Taskf2cfa0aabd59ed15a902a34e_minorCoeff A X y q a b n‖ ^ 2) ≤
        48 * (1 + 4 * Real.pi) * (Nat.sqrt X : ℝ) *
          ((X : ℝ) / (1 + Real.log (2 * (X : ℝ))) ^ A) ^ 2 /
            (1 + Real.log (2 * (X : ℝ))) ^ (A + 2) := by
    filter_upwards [cell_bound_per (A + 2) hm hhigh hlow,
        GoldbachBeaumontParameters.logScale_tendsto.eventually_ge_atTop 32,
        GoldbachBeaumontParameters.eventually_mul_logScale_power_le_rpow 16 (by norm_num)
          (18 * (A + 2)) 1 (by norm_num),
        Filter.eventually_ge_atTop (64 : ℕ)] with X hcell hg h16 hX64
    intro y q a b hy hy2 hq hqA ha hb _hca _hcb
    have hX3 : 3 ≤ X := by omega
    have hX4 : 4 ≤ X := by omega
    have hXpos : 0 < X := by omega
    have hL' : 1 + Real.log (2 * (X : ℝ)) ≤ (logScale X : ℝ) := by
      have h1 := GoldbachBeaumontParameters.natural_log_margin hXpos hg
      have h2 : 2 * (X : ℝ) ≤ 64 * (scale X : ℝ) := by
        unfold scale; push_cast; linarith
      have h3 : Real.log (2 * (X : ℝ)) ≤ Real.log (64 * (scale X : ℝ)) :=
        Real.log_le_log (by positivity) h2
      linarith
    have h16' : 16 * majCutM (A + 2) X ≤ X := by
      have h1 : 16 * (logScale X : ℝ) ^ (18 * (A + 2)) ≤ (X : ℝ) ^ (1 : ℝ) := h16
      rw [Real.rpow_one] at h1
      have h2 : (majCutM (A + 2) X : ℝ) = (logScale X : ℝ) ^ (18 * (A + 2)) := by
        simp only [majCutM, Nat.cast_pow]
      have h3 : (16 * majCutM (A + 2) X : ℝ) ≤ (X : ℝ) := by
        rw [h2]
        exact h1
      exact_mod_cast h3
    have hsq : Nat.sqrt X ≤ X / 2 := by
      have hu : 2 ≤ X / 2 := by omega
      have hA : (X / 2) * 2 ≤ (X / 2) * (X / 2) := Nat.mul_le_mul_left (X / 2) hu
      have hB : X ≤ 2 * (X / 2) + 1 := by omega
      have hC : (X / 2 + 1) * (X / 2 + 1) = (X / 2) * (X / 2) + 2 * (X / 2) + 1 := by ring
      have h1 : X < (X / 2 + 1) * (X / 2 + 1) := by
        rw [hC]; omega
      have h2 : Nat.sqrt X < X / 2 + 1 := Nat.sqrt_lt.mpr h1
      omega
    have hsqrt : Nat.sqrt X < y := lt_of_lt_of_le (Nat.sqrt_lt_self (by omega : 1 < X)) hy
    have hLH : cLo X y < cHi X y := by
      unfold cLo cHi Taskf2cfa0aabd59ed15a902a34e_centralLo
        Taskf2cfa0aabd59ed15a902a34e_centralHi
      omega
    have hscale : scale X ≤ 10 * cLo X y := by
      unfold scale cLo Taskf2cfa0aabd59ed15a902a34e_centralLo
      omega
    have hupper : cLo X y + Dlen X y + 1 ≤ scale X := by
      unfold Dlen scale cHi cLo Taskf2cfa0aabd59ed15a902a34e_centralHi
        Taskf2cfa0aabd59ed15a902a34e_centralLo
      omega
    have hDlow : X / 8 ≤ Dlen X y := by
      unfold Dlen cHi cLo Taskf2cfa0aabd59ed15a902a34e_centralHi
        Taskf2cfa0aabd59ed15a902a34e_centralLo
      omega
    have hD2 : 2 * majCutM (A + 2) X ≤ Dlen X y := by omega
    have hDpos : 0 < Dlen X y := by omega
    have hWpos : 0 < window X := Nat.sqrt_pos.mpr hXpos
    have hsqR : (0 : ℝ) < (Nat.sqrt X : ℝ) := by exact_mod_cast (Nat.sqrt_pos.mpr hXpos)
    set E : ℝ := (scale X : ℝ) / (logScale X : ℝ) ^ (3 * (A + 2))
    have hEpos : 0 < E := by
      unfold E
      have h1 : (0 : ℝ) < (scale X : ℝ) := by
        unfold scale
        exact_mod_cast (by omega : 0 < 3 * X)
      have h2 : (0 : ℝ) < (logScale X : ℝ) := by exact_mod_cast (logScale_pos X)
      positivity
    have hE : 0 ≤ E := le_of_lt hEpos
    have hcellX : ∀ j < window X,
        (∫ t in ((j : ℝ) / (window X : ℝ))..(((j : ℝ) + 1) / (window X : ℝ)),
          fper (A + 2) X (Dlen X y) (cLo X y) t) ≤ E :=
      hcell (cLo X y) (Dlen X y) hscale hupper hD2
    have hdom := arc_dominate A X hX3 hX4 hL' q hqA
    have hlevN : q * majCutM (A + 2) X ≤ Taskf2cfa0aabd59ed15a902a34e_arcLevel A X := by
      unfold Taskf2cfa0aabd59ed15a902a34e_arcLevel
      apply Nat.le_floor
      push_cast
      exact hdom.1
    have hwidN : 8 * majCutM (A + 2) X * q ≤ Taskf2cfa0aabd59ed15a902a34e_arcWidth A X := by
      unfold Taskf2cfa0aabd59ed15a902a34e_arcWidth
      apply Nat.le_floor
      push_cast
      exact hdom.2
    have hlev : (q : ℝ) * (majCutM (A + 2) X : ℝ) ≤
        (Taskf2cfa0aabd59ed15a902a34e_arcLevel A X : ℝ) := by exact_mod_cast hlevN
    have hD8 : X ≤ 8 * Dlen X y := by
      unfold Dlen cHi cLo Taskf2cfa0aabd59ed15a902a34e_centralHi
        Taskf2cfa0aabd59ed15a902a34e_centralLo
      omega
    have hQ : (majCutM (A + 2) X : ℝ) * (q : ℝ) * (X : ℝ) ≤
        (Taskf2cfa0aabd59ed15a902a34e_arcWidth A X : ℝ) * (Dlen X y : ℝ) := by
      have h1 : majCutM (A + 2) X * q * X ≤
          Taskf2cfa0aabd59ed15a902a34e_arcWidth A X * Dlen X y := by
        calc
          majCutM (A + 2) X * q * X ≤ majCutM (A + 2) X * q * (8 * Dlen X y) := by
            refine Nat.mul_le_mul_left _ hD8
          _ = 8 * majCutM (A + 2) X * q * Dlen X y := by ring
          _ ≤ Taskf2cfa0aabd59ed15a902a34e_arcWidth A X * Dlen X y := by
            refine Nat.mul_le_mul_right _ hwidN
      exact_mod_cast h1
    have hshift : ∀ r < q, ∀ u ∈ perArcs (A + 2) X (Dlen X y),
        u - (r : ℝ) / (q : ℝ) ∈ mArcs A X := by
      intro r hr u hu
      have h := perArcs_shift_subset A (A + 2) X (Dlen X y) q r hDpos hXpos hr hQ hlev 0 u hu
      simpa using h
    let P : ℝ → ℂ := fun t => cSum q a X y t * cSum q b X y t
    let W : Set ℝ := (mArcs A X)ᶜ
    have hP : Continuous P := (cSum_cont q a X y).mul (cSum_cont q b X y)
    have hW : MeasurableSet W := (mArcs_measurable A X).compl
    have hloc : ∀ j < Nat.sqrt X,
        (∫ t in ((j : ℝ) / (Nat.sqrt X : ℝ))..(((j : ℝ) + 1) / (Nat.sqrt X : ℝ)),
          W.indicator (fun u => ‖P u‖) t) ≤ 4 * E := by
      intro j hj
      have hj' : j < window X := hj
      have hca := class_cell A (A + 2) X y q a E hE hq ha hLH hWpos hshift hcellX j hj'
      have hcb := class_cell A (A + 2) X y q b E hE hq hb hLH hWpos hshift hcellX j hj'
      have hpt : ∀ t : ℝ, W.indicator (fun u => ‖P u‖) t ≤
          (1 / 2 : ℝ) * (W.indicator (fun u => ‖cSum q a X y u‖ ^ 2) t +
            W.indicator (fun u => ‖cSum q b X y u‖ ^ 2) t) := by
        intro t
        by_cases ht : t ∈ W
        · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht, Set.indicator_of_mem ht]
          have h1 : ‖P t‖ = ‖cSum q a X y t‖ * ‖cSum q b X y t‖ := by
            dsimp [P]; exact norm_mul _ _
          rw [h1]
          exact amgm_norm _ _ (norm_nonneg _) (norm_nonneg _)
        · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht,
              Set.indicator_of_notMem ht]
          norm_num
      have hia : IntervalIntegrable
          (fun t => W.indicator (fun u => ‖cSum q a X y u‖ ^ 2) t) volume
          (((j : ℝ) / (Nat.sqrt X : ℝ))) (((j : ℝ) + 1) / (Nat.sqrt X : ℝ)) :=
        ind_intervalIntegrable hW ((cSum_cont q a X y).norm.pow 2) _ _
      have hib : IntervalIntegrable
          (fun t => W.indicator (fun u => ‖cSum q b X y u‖ ^ 2) t) volume
          (((j : ℝ) / (Nat.sqrt X : ℝ))) (((j : ℝ) + 1) / (Nat.sqrt X : ℝ)) :=
        ind_intervalIntegrable hW ((cSum_cont q b X y).norm.pow 2) _ _
      calc
        (∫ t in ((j : ℝ) / (Nat.sqrt X : ℝ))..(((j : ℝ) + 1) / (Nat.sqrt X : ℝ)),
            W.indicator (fun u => ‖P u‖) t) ≤
          ∫ t in ((j : ℝ) / (Nat.sqrt X : ℝ))..(((j : ℝ) + 1) / (Nat.sqrt X : ℝ)),
            (1 / 2 : ℝ) * (W.indicator (fun u => ‖cSum q a X y u‖ ^ 2) t +
              W.indicator (fun u => ‖cSum q b X y u‖ ^ 2) t) :=
          intervalIntegral.integral_mono_on (div_le_div_of_nonneg_right (by linarith)
              (le_of_lt hsqR))
            (ind_intervalIntegrable hW (hP.norm) _ _)
            ((hia.add hib).const_mul (1 / 2 : ℝ))
            (fun t _ => hpt t)
        _ = (1 / 2 : ℝ) * ((∫ t in ((j : ℝ) / (Nat.sqrt X : ℝ))..(((j : ℝ) + 1) / (Nat.sqrt X : ℝ)),
              W.indicator (fun u => ‖cSum q a X y u‖ ^ 2) t) +
            (∫ t in ((j : ℝ) / (Nat.sqrt X : ℝ))..(((j : ℝ) + 1) / (Nat.sqrt X : ℝ)),
              W.indicator (fun u => ‖cSum q b X y u‖ ^ 2) t)) := by
          rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hia hib]
        _ ≤ (1 / 2 : ℝ) * (4 * E + 4 * E) := by
          refine mul_le_mul_of_nonneg_left (add_le_add hca hcb) (by norm_num)
        _ = 4 * E := by ring
    have hmasked : ∀ n : ℕ, mCoeff A X y q a b n =
        GoldbachBeaumontLocalBessel.maskedCoeff W P n := by
      intro n
      unfold mCoeff Taskf2cfa0aabd59ed15a902a34e_minorCoeff
        GoldbachBeaumontLocalBessel.maskedCoeff
      simp only [W, P, mArcs, cSum]
      refine intervalIntegral.integral_congr (fun t _ => ?_)
      by_cases ht : t ∈ (Taskf2cfa0aabd59ed15a902a34e_majArcs A X)ᶜ
      · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht]
        have hph : Taskf2cfa0aabd59ed15a902a34e_phase (-(n : ℝ) * t) =
            (starRingEnd ℂ) (GoldbachBeaumontSampling.wave n t) := by
          rw [GoldbachBeaumontLocalBessel.conj_wave]
          unfold Taskf2cfa0aabd59ed15a902a34e_phase
          congr 1
          try (push_cast; ring)
        rw [hph]
      · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht]
    have hbes := GoldbachBeaumontLocalBessel.masked_window_bessel (Nat.sqrt X) y hWpos W hW P hP
      (4 * E) (mul_pos (by norm_num) hEpos) hloc
    have hcoef3 : 0 ≤ 2 * (1 + 4 * Real.pi) * (Nat.sqrt X : ℝ) * (4 * E) := by
      have h1 : (0 : ℝ) ≤ 1 + 4 * Real.pi := by positivity
      have h2 : (0 : ℝ) ≤ (Nat.sqrt X : ℝ) := Nat.cast_nonneg _
      have h3 : (0 : ℝ) ≤ (4 : ℝ) * E := mul_nonneg (by norm_num) (le_of_lt hEpos)
      positivity
    have htot : (∫ t in (0 : ℝ)..1, W.indicator (fun u => ‖P u‖) t) ≤
        2 * (X : ℝ) * (1 + Real.log (2 * (X : ℝ))) ^ 2 := by
      have h1 : (∫ t in (0 : ℝ)..1, W.indicator (fun u => ‖P u‖) t) ≤
          ∫ t in (0 : ℝ)..1, ‖P t‖ := by
        refine intervalIntegral.integral_mono_on (by norm_num)
          (ind_intervalIntegrable hW hP.norm _ _)
          (hP.norm.intervalIntegrable (μ := volume) _ _)
          (fun t _ => ?_)
        by_cases ht : t ∈ W
        · rw [Set.indicator_of_mem ht]
        · rw [Set.indicator_of_notMem ht]; positivity
      have h2 : (∫ t in (0 : ℝ)..1, ‖P t‖) ≤
          (1 / 2 : ℝ) * ((∫ t in (0 : ℝ)..1, ‖cSum q a X y t‖ ^ 2) +
            (∫ t in (0 : ℝ)..1, ‖cSum q b X y t‖ ^ 2)) := by
        have hia : IntervalIntegrable (fun t => ‖cSum q a X y t‖ ^ 2) volume 0 1 :=
          ((cSum_cont q a X y).norm.pow 2).intervalIntegrable (μ := volume) 0 1
        have hib : IntervalIntegrable (fun t => ‖cSum q b X y t‖ ^ 2) volume 0 1 :=
          ((cSum_cont q b X y).norm.pow 2).intervalIntegrable (μ := volume) 0 1
        have hpt : ∀ t : ℝ, ‖P t‖ ≤ (1 / 2 : ℝ) *
            (‖cSum q a X y t‖ ^ 2 + ‖cSum q b X y t‖ ^ 2) := by
          intro t
          have h0 : ‖P t‖ = ‖cSum q a X y t‖ * ‖cSum q b X y t‖ := by
            dsimp [P]; exact norm_mul _ _
          rw [h0]
          exact amgm_norm _ _ (norm_nonneg _) (norm_nonneg _)
        calc
          (∫ t in (0 : ℝ)..1, ‖P t‖) ≤
            ∫ t in (0 : ℝ)..1, (1 / 2 : ℝ) *
              (‖cSum q a X y t‖ ^ 2 + ‖cSum q b X y t‖ ^ 2) :=
            intervalIntegral.integral_mono_on (by norm_num)
              (hP.norm.intervalIntegrable (μ := volume) _ _)
              ((hia.add hib).const_mul (1 / 2 : ℝ))
              (fun t _ => hpt t)
          _ = _ := by
            rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hia hib]
      have hpa := cSum_parseval q a X y
      have hpb := cSum_parseval q b X y
      have hA : ((cHi X y - cLo X y : ℕ) : ℝ) ≤ 2 * (X : ℝ) := by
        have h1' : cHi X y ≤ 2 * X := by
          unfold cHi Taskf2cfa0aabd59ed15a902a34e_centralHi; omega
        have h2' : cHi X y - cLo X y ≤ 2 * X := by omega
        exact_mod_cast h2'
      have hB : Real.log (cHi X y : ℝ) ^ 2 ≤ (1 + Real.log (2 * (X : ℝ))) ^ 2 := by
        have h1' : cHi X y ≤ 2 * X := by
          unfold cHi Taskf2cfa0aabd59ed15a902a34e_centralHi; omega
        have h2' : 0 < cHi X y := by
          unfold cHi Taskf2cfa0aabd59ed15a902a34e_centralHi; omega
        have h3' : Real.log (cHi X y : ℝ) ≤ Real.log (2 * (X : ℝ)) :=
          Real.log_le_log (by exact_mod_cast h2') (by exact_mod_cast h1')
        have h4' : 0 ≤ Real.log (cHi X y : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ cHi X y))
        have h5' : Real.log (cHi X y : ℝ) ≤ 1 + Real.log (2 * (X : ℝ)) := by linarith
        exact pow_le_pow_left₀ h4' h5' 2
      have h5 : ((cHi X y - cLo X y : ℕ) : ℝ) * (Real.log (cHi X y : ℝ)) ^ 2 ≤
          2 * (X : ℝ) * (1 + Real.log (2 * (X : ℝ))) ^ 2 :=
        mul_le_mul hA hB (sq_nonneg _) (by positivity)
      linarith
    have hL1 : 1 ≤ 1 + Real.log (2 * (X : ℝ)) := by
      have h1 : (1 : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * X)
      have h2 := Real.log_nonneg h1
      linarith
    have hEbound : E ≤ 3 * (X : ℝ) / (1 + Real.log (2 * (X : ℝ))) ^ (3 * A + 6) := by
      have hs : (scale X : ℝ) = 3 * (X : ℝ) := by unfold scale; push_cast; ring
      have hpos1 : 0 ≤ 1 + Real.log (2 * (X : ℝ)) := by
        have h1 : (1 : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * X)
        have h2 := Real.log_nonneg h1
        linarith
      have hpow : (1 + Real.log (2 * (X : ℝ))) ^ (3 * (A + 2)) ≤
          (logScale X : ℝ) ^ (3 * (A + 2)) :=
        pow_le_pow_left₀ hpos1 hL' _
      have hE1 : E ≤ 3 * (X : ℝ) / (1 + Real.log (2 * (X : ℝ))) ^ (3 * (A + 2)) := by
        unfold E
        rw [hs]
        exact div_le_div_of_nonneg_left
          (mul_nonneg (by norm_num) (Nat.cast_nonneg (n := X) (α := ℝ)))
          (pow_pos (by linarith) _) hpow
      have hexp : 3 * (A + 2) = 3 * A + 6 := by ring
      rw [hexp] at hE1
      exact hE1
    have hfin : (2 * (1 + 4 * Real.pi) * (Nat.sqrt X : ℝ) * (4 * E)) *
        (2 * (X : ℝ) * (1 + Real.log (2 * (X : ℝ))) ^ 2) ≤
        48 * (1 + 4 * Real.pi) * (Nat.sqrt X : ℝ) *
          ((X : ℝ) / (1 + Real.log (2 * (X : ℝ))) ^ A) ^ 2 /
            (1 + Real.log (2 * (X : ℝ))) ^ (A + 2) := by
      set L' : ℝ := 1 + Real.log (2 * (X : ℝ))
      have hL'0 : 0 < L' := by linarith
      have hstep : (2 * (1 + 4 * Real.pi) * (Nat.sqrt X : ℝ) * (4 * E)) *
          (2 * (X : ℝ) * L' ^ 2) =
          (16 * (1 + 4 * Real.pi) * (Nat.sqrt X : ℝ) * (X : ℝ) * L' ^ 2) * E := by ring
      have hcoef : 0 ≤ 16 * (1 + 4 * Real.pi) * (Nat.sqrt X : ℝ) * (X : ℝ) * L' ^ 2 := by
        have h1 : (0 : ℝ) ≤ 1 + 4 * Real.pi := by positivity
        have h2 : (0 : ℝ) ≤ (Nat.sqrt X : ℝ) := Nat.cast_nonneg _
        have h3 : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg _
        have h4 : (0 : ℝ) ≤ L' ^ 2 := sq_nonneg _
        positivity
      have hstep2 : (16 * (1 + 4 * Real.pi) * (Nat.sqrt X : ℝ) * (X : ℝ) * L' ^ 2) * E ≤
          (16 * (1 + 4 * Real.pi) * (Nat.sqrt X : ℝ) * (X : ℝ) * L' ^ 2) *
            (3 * (X : ℝ) / L' ^ (3 * A + 6)) := by
        refine mul_le_mul_of_nonneg_left hEbound hcoef
      have hstep3 : (16 * (1 + 4 * Real.pi) * (Nat.sqrt X : ℝ) * (X : ℝ) * L' ^ 2) *
          (3 * (X : ℝ) / L' ^ (3 * A + 6)) =
          48 * (1 + 4 * Real.pi) * (Nat.sqrt X : ℝ) * (X : ℝ) ^ 2 *
            (L' ^ 2 / L' ^ (3 * A + 6)) := by ring
      have hq : L' ^ 2 / L' ^ (3 * A + 6) = 1 / L' ^ (3 * A + 4) := by
        have hp : L' ^ (3 * A + 6) = L' ^ 2 * L' ^ (3 * A + 4) := by
          rw [← pow_add]; congr 1; ring
        rw [hp]
        field_simp
      have hq2 : 1 / L' ^ (3 * A + 4) ≤ 1 / L' ^ (3 * A + 2) :=
        one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hL1 (by omega))
      have hcoef2 : 0 ≤ 48 * (1 + 4 * Real.pi) * (Nat.sqrt X : ℝ) * (X : ℝ) ^ 2 := by
        have h1 : (0 : ℝ) ≤ 1 + 4 * Real.pi := by positivity
        have h2 : (0 : ℝ) ≤ (Nat.sqrt X : ℝ) := Nat.cast_nonneg _
        have h3 : (0 : ℝ) ≤ (X : ℝ) ^ 2 := sq_nonneg _
        positivity
      have hstep4 : 48 * (1 + 4 * Real.pi) * (Nat.sqrt X : ℝ) * (X : ℝ) ^ 2 *
          (L' ^ 2 / L' ^ (3 * A + 6)) ≤
          48 * (1 + 4 * Real.pi) * (Nat.sqrt X : ℝ) * (X : ℝ) ^ 2 * (1 / L' ^ (3 * A + 2)) := by
        rw [hq]
        exact mul_le_mul_of_nonneg_left hq2 hcoef2
      have hstep5 : 48 * (1 + 4 * Real.pi) * (Nat.sqrt X : ℝ) * (X : ℝ) ^ 2 *
          (1 / L' ^ (3 * A + 2)) =
          48 * (1 + 4 * Real.pi) * (Nat.sqrt X : ℝ) * ((X : ℝ) / L' ^ A) ^ 2 / L' ^ (A + 2) := by
        have h1 : L' ^ (3 * A + 2) = L' ^ A * L' ^ A * L' ^ (A + 2) := by
          rw [← pow_add, ← pow_add]; congr 1; ring
        rw [div_pow, h1]
        field_simp
      linarith
    calc
      (∑ n ∈ Finset.Icc y (y + Nat.sqrt X),
          ‖Taskf2cfa0aabd59ed15a902a34e_minorCoeff A X y q a b n‖ ^ 2) =
        ∑ n ∈ Finset.Icc y (y + Nat.sqrt X),
          ‖GoldbachBeaumontLocalBessel.maskedCoeff W P n‖ ^ 2 := by
        refine Finset.sum_congr rfl (fun n _ => ?_)
        have hmn := hmasked n
        unfold mCoeff at hmn
        rw [hmn]
      _ ≤ (2 * (1 + 4 * Real.pi) * (Nat.sqrt X : ℝ) * (4 * E)) *
          (∫ t in (0 : ℝ)..1, W.indicator (fun u => ‖P u‖) t) := hbes
      _ ≤ (2 * (1 + 4 * Real.pi) * (Nat.sqrt X : ℝ) * (4 * E)) *
          (2 * (X : ℝ) * (1 + Real.log (2 * (X : ℝ))) ^ 2) :=
        mul_le_mul_of_nonneg_left htot hcoef3
      _ ≤ 48 * (1 + 4 * Real.pi) * (Nat.sqrt X : ℝ) *
          ((X : ℝ) / (1 + Real.log (2 * (X : ℝ))) ^ A) ^ 2 /
            (1 + Real.log (2 * (X : ℝ))) ^ (A + 2) := hfin
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨48 * (1 + 4 * Real.pi), X₀, by positivity, ?_⟩
  intro X hX y hy hy2 q a b hq hqA ha hb hca hcb
  exact hX₀ X hX y q a b hy hy2 hq hqA ha hb hca hcb

end Taskf2cfa0aabd59ed15a902a34e_minor_energy_aux

/-- **Minor arcs.**  Over a square-root window the minor-arc coefficients have a mean square
bounded by `C·√X·(X / (1 + log 2X)^A)² / (1 + log 2X)^{A+2}`.

The class-restricted sums are character combinations of the twisted prime sums, so this is the
minor-arc mean-square estimate (large sieve / Vaughan) with an extra `φ(q)` loss, absorbed by
the polylogarithmic saving. -/
theorem Taskf2cfa0aabd59ed15a902a34e_minor_energy (A : ℕ) :
    ∃ (C : ℝ) (X₀ : ℕ), 0 < C ∧
      ∀ X : ℕ, X₀ ≤ X → ∀ y : ℕ, X ≤ y → y ≤ 2 * X →
      ∀ q a b : ℕ, 1 ≤ q →
        (q : ℝ) ≤ (1 + Real.log (2 * (X : ℝ))) ^ A →
        a < q → b < q → a.Coprime q → b.Coprime q →
        (∑ n ∈ Finset.Icc y (y + Nat.sqrt X),
          ‖Taskf2cfa0aabd59ed15a902a34e_minorCoeff A X y q a b n‖ ^ 2) ≤
          C * (Nat.sqrt X : ℝ) * ((X : ℝ) / (1 + Real.log (2 * (X : ℝ))) ^ A) ^ 2 /
            (1 + Real.log (2 * (X : ℝ))) ^ (A + 2) :=
  Taskf2cfa0aabd59ed15a902a34e_minor_energy_aux.energy_main A
-- @end Taskf2cfa0aabd59ed15a902a34e_minor_energy

-- @helper Taskf2cfa0aabd59ed15a902a34e_polylog_le_sqrt
/-- Every power of `1 + log X` is eventually at most `√X`.  (Explicit threshold: any
`N ≥ (4k + 1) ^ (4k)` works.) -/
theorem Taskf2cfa0aabd59ed15a902a34e_polylog_le_sqrt (k : ℕ) :
    ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
      (1 + Real.log (X : ℝ)) ^ k ≤ (Nat.sqrt X : ℝ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨1, fun X hX => ?_⟩
    have h1 : 1 ≤ Nat.sqrt X := Nat.le_sqrt.mpr (by simpa using hX)
    have h2 : ((1 : ℕ) : ℝ) ≤ (Nat.sqrt X : ℝ) := by exact_mod_cast h1
    simpa using h2
  · have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hc1 : 1 ≤ (4 * k + 1) ^ k + 1 := Nat.le_add_left 1 ((4 * k + 1) ^ k)
    refine ⟨((4 * k + 1) ^ k + 1) ^ 4, fun X hX => ?_⟩
    have hX1 : 1 ≤ X := le_trans (by simpa using Nat.pow_le_pow_left hc1 4) hX
    have hx1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1
    have hxp : (0 : ℝ) < (X : ℝ) := by linarith
    have hXc : ((4 * k + 1) ^ k + 1 : ℕ) ≤ (X : ℝ) ^ (1 / 4 : ℝ) := by
      have h3 : ((((4 * k + 1) ^ k + 1 : ℕ) : ℝ) ^ 4) ^ (1 / 4 : ℝ) =
          ((4 * k + 1) ^ k + 1 : ℕ) := by
        have h4 : (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ := by norm_num
        rw [h4, Real.pow_rpow_inv_natCast (Nat.cast_nonneg _) (by norm_num)]
      rw [← h3]
      exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hX) (by norm_num)
    have hy1 : 1 ≤ (X : ℝ) ^ (((4 * k : ℕ) : ℝ)⁻¹) := by
      rw [← Real.one_rpow (((4 * k : ℕ) : ℝ)⁻¹)]
      exact Real.rpow_le_rpow zero_le_one hx1 (by positivity)
    have hlogid : Real.log (X : ℝ) =
        ((4 * k : ℕ) : ℝ) * Real.log ((X : ℝ) ^ (((4 * k : ℕ) : ℝ)⁻¹)) := by
      have hid : ((X : ℝ) ^ (((4 * k : ℕ) : ℝ)⁻¹)) ^ (4 * k) = (X : ℝ) :=
        Real.rpow_inv_natCast_pow (le_of_lt hxp) (by positivity)
      calc Real.log (X : ℝ) =
            Real.log (((X : ℝ) ^ (((4 * k : ℕ) : ℝ)⁻¹)) ^ (4 * k)) := by rw [hid]
        _ = ((4 * k : ℕ) : ℝ) * Real.log ((X : ℝ) ^ (((4 * k : ℕ) : ℝ)⁻¹)) :=
            Real.log_pow _ _
    have hlogy : Real.log ((X : ℝ) ^ (((4 * k : ℕ) : ℝ)⁻¹)) ≤
        (X : ℝ) ^ (((4 * k : ℕ) : ℝ)⁻¹) :=
      (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hxp _)).trans (by linarith)
    have hL : 1 + Real.log (X : ℝ) ≤
        (((4 * k : ℕ) : ℝ) + 1) * (X : ℝ) ^ (((4 * k : ℕ) : ℝ)⁻¹) := by
      have : Real.log (X : ℝ) ≤ ((4 * k : ℕ) : ℝ) * (X : ℝ) ^ (((4 * k : ℕ) : ℝ)⁻¹) := by
        rw [hlogid]
        exact mul_le_mul_of_nonneg_left hlogy (by positivity)
      linarith
    have hLpos : 0 ≤ 1 + Real.log (X : ℝ) := by linarith [Real.log_nonneg hx1]
    have hyk : ((X : ℝ) ^ (((4 * k : ℕ) : ℝ)⁻¹)) ^ k = (X : ℝ) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_mul_natCast (le_of_lt hxp)]
      have hmk : (((4 * k : ℕ) : ℝ)⁻¹) * (k : ℝ) = 1 / 4 := by
        have h4k : ((4 * k : ℕ) : ℝ) = 4 * (k : ℝ) := by push_cast; ring
        rw [h4k]
        field_simp
      rw [hmk]
    have hcast : (((4 * k : ℕ) : ℝ) + 1) ^ k = (((4 * k + 1) ^ k : ℕ) : ℝ) := by
      push_cast
      ring
    have hmain : (1 + Real.log (X : ℝ)) ^ k ≤
        (((4 * k + 1) ^ k : ℕ) : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) := by
      calc (1 + Real.log (X : ℝ)) ^ k ≤
            ((((4 * k : ℕ) : ℝ) + 1) * (X : ℝ) ^ (((4 * k : ℕ) : ℝ)⁻¹)) ^ k :=
          pow_le_pow_left₀ hLpos hL k
        _ = (((4 * k : ℕ) : ℝ) + 1) ^ k * ((X : ℝ) ^ (((4 * k : ℕ) : ℝ)⁻¹)) ^ k :=
          mul_pow _ _ k
        _ = (((4 * k + 1) ^ k : ℕ) : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) := by rw [hyk, hcast]
    have hu1 : 1 ≤ (X : ℝ) ^ (1 / 4 : ℝ) := by
      have : (1 : ℝ) ≤ ((4 * k + 1) ^ k + 1 : ℕ) := by exact_mod_cast hc1
      linarith
    have hu2 : (((4 * k + 1) ^ k : ℕ) : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) + 1 ≤
        ((X : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := by
      have hkey : ((((4 * k + 1) ^ k + 1 : ℕ) : ℝ)) * ((X : ℝ) ^ (1 / 4 : ℝ)) ≤
          ((X : ℝ) ^ (1 / 4 : ℝ)) * ((X : ℝ) ^ (1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_right hXc (le_trans zero_le_one hu1)
      have heq : ((((4 * k + 1) ^ k + 1 : ℕ) : ℝ)) * ((X : ℝ) ^ (1 / 4 : ℝ)) =
          (((4 * k + 1) ^ k : ℕ) : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) + (X : ℝ) ^ (1 / 4 : ℝ) := by
        push_cast
        ring
      linarith
    have h9 : ((X : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = (X : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_mul_natCast (le_of_lt hxp)]
      norm_num
    have h10 : (X : ℝ) ^ (1 / 2 : ℝ) ≤ (Nat.sqrt X : ℝ) + 1 := by
      rw [← Real.sqrt_eq_rpow]
      have hsq : (X : ℝ) ≤ ((Nat.sqrt X : ℝ) + 1) ^ 2 := by
        have h := Nat.lt_succ_sqrt' X
        exact_mod_cast (le_of_lt h)
      calc Real.sqrt (X : ℝ) ≤ Real.sqrt (((Nat.sqrt X : ℝ) + 1) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = (Nat.sqrt X : ℝ) + 1 := Real.sqrt_sq (by positivity)
    linarith
-- @end Taskf2cfa0aabd59ed15a902a34e_polylog_le_sqrt


/-! ## Glue: square-root windows (proved here from the helpers) -/

/-- **Square-root windows.**  For every modulus `q` and every pair of reduced classes, the
class-restricted exceptional set of `[y, y + √X]`, `X ≤ y ≤ 2X`, has at most
`C·√X / (1 + log X)^A` elements. -/
theorem Taskf2cfa0aabd59ed15a902a34e_window_bound (A : ℕ) :
    ∃ (C : ℝ) (X₀ : ℕ), 0 < C ∧
      ∀ X : ℕ, X₀ ≤ X → ∀ y : ℕ, X ≤ y → y ≤ 2 * X →
      ∀ q a b : ℕ, 1 ≤ q → a < q → b < q → a.Coprime q → b.Coprime q →
        ((Taskf2cfa0aabd59ed15a902a34e_excSet
          (Finset.Icc y (y + Nat.sqrt X)) q a b).card : ℝ) ≤
          C * (Nat.sqrt X : ℝ) / (1 + Real.log (X : ℝ)) ^ A := by
  obtain ⟨c, X₁, hc, hfloor⟩ := Taskf2cfa0aabd59ed15a902a34e_major_floor A
  obtain ⟨C₂, X₂, hC₂, henergy⟩ := Taskf2cfa0aabd59ed15a902a34e_minor_energy A
  obtain ⟨X₃, hpoly⟩ := Taskf2cfa0aabd59ed15a902a34e_polylog_le_sqrt A
  refine ⟨4 * C₂ / c ^ 2 + 2, max (max X₁ X₂) (max X₃ 1), ?_, ?_⟩
  · have hpos : 0 < C₂ / c ^ 2 := div_pos hC₂ (sq_pos_of_pos hc)
    have heq : 4 * C₂ / c ^ 2 = 4 * (C₂ / c ^ 2) := by ring
    rw [heq]
    linarith
  have heq : 4 * C₂ / c ^ 2 = 4 * (C₂ / c ^ 2) := by ring
  intro X hX y hy1 hy2 q a b hq ha hb hca hcb
  have hX1 : 1 ≤ X := le_trans (le_max_right X₃ 1) (le_trans (le_max_right _ _) hX)
  have hX1' : X₁ ≤ X := le_trans (le_max_left X₁ X₂) (le_trans (le_max_left _ _) hX)
  have hX2' : X₂ ≤ X := le_trans (le_max_right X₁ X₂) (le_trans (le_max_left _ _) hX)
  have hX3' : X₃ ≤ X := le_trans (le_max_left X₃ 1) (le_trans (le_max_right _ _) hX)
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
  have hlogX : 1 ≤ 1 + Real.log (X : ℝ) := by
    have := Real.log_nonneg (by exact_mod_cast hX1 : (1 : ℝ) ≤ (X : ℝ))
    linarith
  have hLX : 1 + Real.log (X : ℝ) ≤ 1 + Real.log (2 * (X : ℝ)) := by
    have := Real.log_le_log hXpos (by linarith : (X : ℝ) ≤ 2 * (X : ℝ))
    linarith
  have h1X : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1
  have hL1 : 1 ≤ 1 + Real.log (2 * (X : ℝ)) := by
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * (X : ℝ))
    linarith
  have hLpos : 0 < 1 + Real.log (2 * (X : ℝ)) := by linarith
  by_cases hqA : (q : ℝ) ≤ (1 + Real.log (2 * (X : ℝ))) ^ A
  · -- analytic case: small modulus
    have hfl : ∀ n ∈ Taskf2cfa0aabd59ed15a902a34e_excSet (Finset.Icc y (y + Nat.sqrt X)) q a b,
        ‖Taskf2cfa0aabd59ed15a902a34e_minorCoeff A X y q a b n‖ ≥
          c * (X : ℝ) / (1 + Real.log (2 * (X : ℝ))) ^ A :=
      fun n hn => hfloor X hX1' y hy1 hy2 q a b hq hqA ha hb hca hcb n hn
    have hnn : 0 ≤ c * (X : ℝ) / (1 + Real.log (2 * (X : ℝ))) ^ A :=
      div_nonneg (mul_nonneg hc.le hXpos.le) (pow_nonneg hLpos.le A)
    have h1 : ((Taskf2cfa0aabd59ed15a902a34e_excSet
          (Finset.Icc y (y + Nat.sqrt X)) q a b).card : ℝ) *
          (c * (X : ℝ) / (1 + Real.log (2 * (X : ℝ))) ^ A) ^ 2 ≤
        ∑ n ∈ Taskf2cfa0aabd59ed15a902a34e_excSet (Finset.Icc y (y + Nat.sqrt X)) q a b,
          ‖Taskf2cfa0aabd59ed15a902a34e_minorCoeff A X y q a b n‖ ^ 2 := by
      calc _ = ∑ _n ∈ Taskf2cfa0aabd59ed15a902a34e_excSet (Finset.Icc y (y + Nat.sqrt X)) q a b,
            (c * (X : ℝ) / (1 + Real.log (2 * (X : ℝ))) ^ A) ^ 2 := by simp
        _ ≤ _ := Finset.sum_le_sum (fun n hn => pow_le_pow_left₀ hnn (hfl n hn) 2)
    have h2 : ∑ n ∈ Taskf2cfa0aabd59ed15a902a34e_excSet (Finset.Icc y (y + Nat.sqrt X)) q a b,
          ‖Taskf2cfa0aabd59ed15a902a34e_minorCoeff A X y q a b n‖ ^ 2 ≤
        ∑ n ∈ Finset.Icc y (y + Nat.sqrt X),
          ‖Taskf2cfa0aabd59ed15a902a34e_minorCoeff A X y q a b n‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)
    have h3 := henergy X hX2' y hy1 hy2 q a b hq hqA ha hb hca hcb
    have key : (((Taskf2cfa0aabd59ed15a902a34e_excSet
            (Finset.Icc y (y + Nat.sqrt X)) q a b).card : ℝ) * c ^ 2) *
          ((X : ℝ) / (1 + Real.log (2 * (X : ℝ))) ^ A) ^ 2 ≤
        (C₂ * (Nat.sqrt X : ℝ) / (1 + Real.log (2 * (X : ℝ))) ^ (A + 2)) *
          ((X : ℝ) / (1 + Real.log (2 * (X : ℝ))) ^ A) ^ 2 := by
      calc _ = ((Taskf2cfa0aabd59ed15a902a34e_excSet
              (Finset.Icc y (y + Nat.sqrt X)) q a b).card : ℝ) *
            (c * (X : ℝ) / (1 + Real.log (2 * (X : ℝ))) ^ A) ^ 2 := by ring
        _ ≤ ∑ n ∈ Taskf2cfa0aabd59ed15a902a34e_excSet (Finset.Icc y (y + Nat.sqrt X)) q a b,
              ‖Taskf2cfa0aabd59ed15a902a34e_minorCoeff A X y q a b n‖ ^ 2 := h1
        _ ≤ ∑ n ∈ Finset.Icc y (y + Nat.sqrt X),
              ‖Taskf2cfa0aabd59ed15a902a34e_minorCoeff A X y q a b n‖ ^ 2 := h2
        _ ≤ C₂ * (Nat.sqrt X : ℝ) * ((X : ℝ) / (1 + Real.log (2 * (X : ℝ))) ^ A) ^ 2 /
              (1 + Real.log (2 * (X : ℝ))) ^ (A + 2) := h3
        _ = _ := by ring
    have hP : (0 : ℝ) < ((X : ℝ) / (1 + Real.log (2 * (X : ℝ))) ^ A) ^ 2 :=
      sq_pos_of_pos (div_pos hXpos (pow_pos hLpos A))
    have h4 : ((Taskf2cfa0aabd59ed15a902a34e_excSet
          (Finset.Icc y (y + Nat.sqrt X)) q a b).card : ℝ) * c ^ 2 ≤
        C₂ * (Nat.sqrt X : ℝ) / (1 + Real.log (2 * (X : ℝ))) ^ (A + 2) :=
      le_of_mul_le_mul_right key hP
    have h5 : ((Taskf2cfa0aabd59ed15a902a34e_excSet
          (Finset.Icc y (y + Nat.sqrt X)) q a b).card : ℝ) ≤
        C₂ / c ^ 2 * (Nat.sqrt X : ℝ) / (1 + Real.log (2 * (X : ℝ))) ^ (A + 2) := by
      have h5' := (le_div_iff₀ (sq_pos_of_pos hc)).2 h4
      calc _ ≤ (C₂ * (Nat.sqrt X : ℝ) / (1 + Real.log (2 * (X : ℝ))) ^ (A + 2)) / c ^ 2 := h5'
        _ = _ := by ring
    have hLpow : (1 + Real.log (X : ℝ)) ^ A ≤ (1 + Real.log (2 * (X : ℝ))) ^ (A + 2) := by
      calc (1 + Real.log (X : ℝ)) ^ A ≤ (1 + Real.log (2 * (X : ℝ))) ^ A :=
            pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ 1 + Real.log (X : ℝ)) hLX A
        _ ≤ (1 + Real.log (2 * (X : ℝ))) ^ (A + 2) :=
            pow_le_pow_right₀ hL1 (by omega)
    have h6 : ((Taskf2cfa0aabd59ed15a902a34e_excSet
          (Finset.Icc y (y + Nat.sqrt X)) q a b).card : ℝ) ≤
        C₂ / c ^ 2 * (Nat.sqrt X : ℝ) / (1 + Real.log (X : ℝ)) ^ A := by
      calc _ ≤ C₂ / c ^ 2 * (Nat.sqrt X : ℝ) / (1 + Real.log (2 * (X : ℝ))) ^ (A + 2) := h5
        _ ≤ C₂ / c ^ 2 * (Nat.sqrt X : ℝ) / (1 + Real.log (X : ℝ)) ^ A :=
            div_le_div_of_nonneg_left
              (mul_nonneg (div_nonneg hC₂.le (sq_nonneg c)) (Nat.cast_nonneg _))
              (pow_pos (by linarith : (0 : ℝ) < 1 + Real.log (X : ℝ)) A) hLpow
    have hC : C₂ / c ^ 2 * (Nat.sqrt X : ℝ) ≤
        (4 * C₂ / c ^ 2 + 2) * (Nat.sqrt X : ℝ) := by
      rw [heq]
      have hnn' : 0 ≤ (Nat.sqrt X : ℝ) := Nat.cast_nonneg _
      have hpos : 0 < C₂ / c ^ 2 := div_pos hC₂ (sq_pos_of_pos hc)
      nlinarith
    calc _ ≤ C₂ / c ^ 2 * (Nat.sqrt X : ℝ) / (1 + Real.log (X : ℝ)) ^ A := h6
      _ ≤ (4 * C₂ / c ^ 2 + 2) * (Nat.sqrt X : ℝ) / (1 + Real.log (X : ℝ)) ^ A :=
          div_le_div_of_nonneg_right hC (pow_nonneg (by linarith) A)
  · -- trivial case: large modulus
    have hqA' : (1 + Real.log (2 * (X : ℝ))) ^ A ≤ (q : ℝ) := le_of_not_ge hqA
    have hEsub : Taskf2cfa0aabd59ed15a902a34e_excSet (Finset.Icc y (y + Nat.sqrt X)) q a b ⊆
        {n ∈ Finset.Icc y (y + Nat.sqrt X) | n % q = (a + b) % q} := by
      intro n hn
      exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_filter n hn,
        (Finset.mem_filter.mp hn).2.2.1⟩
    have hres := Taskf2cfa0aabd59ed15a902a34e_card_residue_le y (y + Nat.sqrt X) q ((a + b) % q)
    have h1 : ((Taskf2cfa0aabd59ed15a902a34e_excSet
          (Finset.Icc y (y + Nat.sqrt X)) q a b).card : ℝ) ≤
        (Nat.sqrt X : ℝ) / (q : ℝ) + 1 := by
      calc _ ≤ (({n ∈ Finset.Icc y (y + Nat.sqrt X) | n % q = (a + b) % q}).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hEsub
        _ ≤ ((y + Nat.sqrt X - y : ℕ) : ℝ) / (q : ℝ) + 1 := hres
        _ = (Nat.sqrt X : ℝ) / (q : ℝ) + 1 := by rw [Nat.add_sub_cancel_left]
    have hpolyX : (1 + Real.log (X : ℝ)) ^ A ≤ (Nat.sqrt X : ℝ) := hpoly X hX3'
    have hqL : (1 + Real.log (X : ℝ)) ^ A ≤ (q : ℝ) :=
      (pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ 1 + Real.log (X : ℝ)) hLX A).trans hqA'
    have h2 : (Nat.sqrt X : ℝ) / (q : ℝ) ≤
        (Nat.sqrt X : ℝ) / (1 + Real.log (X : ℝ)) ^ A :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _)
        (pow_pos (by linarith : (0 : ℝ) < 1 + Real.log (X : ℝ)) A) hqL
    have h3 : (1 : ℝ) ≤ (Nat.sqrt X : ℝ) / (1 + Real.log (X : ℝ)) ^ A := by
      rw [le_div_iff₀ (pow_pos (by linarith : (0 : ℝ) < 1 + Real.log (X : ℝ)) A)]
      linarith
    calc _ ≤ (Nat.sqrt X : ℝ) / (q : ℝ) + 1 := h1
      _ ≤ (Nat.sqrt X : ℝ) / (1 + Real.log (X : ℝ)) ^ A +
            (Nat.sqrt X : ℝ) / (1 + Real.log (X : ℝ)) ^ A := by linarith
      _ = 2 * (Nat.sqrt X : ℝ) / (1 + Real.log (X : ℝ)) ^ A := by ring
      _ ≤ (4 * C₂ / c ^ 2 + 2) * (Nat.sqrt X : ℝ) / (1 + Real.log (X : ℝ)) ^ A := by
          apply div_le_div_of_nonneg_right _ (pow_nonneg (by linarith) A)
          rw [heq]
          have hnn' : 0 ≤ (Nat.sqrt X : ℝ) := Nat.cast_nonneg _
          have hpos : 0 < C₂ / c ^ 2 := div_pos hC₂ (sq_pos_of_pos hc)
          nlinarith

/-! ## Main theorem -/

-- @helper Taskf2cfa0aabd59ed15a902a34e_global_bound
/-- Every power of `1 + log x` is eventually at most `e^{x/2}` (real form). -/
theorem Taskf2cfa0aabd59ed15a902a34e_global_bound_aux_polylog_real (A : ℕ) :
    ∃ D : ℝ, ∀ w : ℝ, D ≤ w → (1 + w) ^ A ≤ Real.exp (w / 2) := by
  have hA0 : (0 : ℝ) ≤ (A : ℝ) := Nat.cast_nonneg A
  have hdpos : (0 : ℝ) < 4 * ((A : ℝ) + 1) := by linarith
  refine ⟨max 1 (1 + 4 * (A : ℝ) * (Real.log (4 * ((A : ℝ) + 1)) - 1)), ?_⟩
  intro w hw
  have hw1 : (1 : ℝ) ≤ w := le_trans (le_max_left _ _) hw
  have hDw : 1 + 4 * (A : ℝ) * (Real.log (4 * ((A : ℝ) + 1)) - 1) ≤ w :=
    le_trans (le_max_right _ _) hw
  have hLpos : (0 : ℝ) < 1 + w := by linarith
  have hlogL : Real.log (1 + w) ≤ (1 + w) / (4 * ((A : ℝ) + 1)) +
      Real.log (4 * ((A : ℝ) + 1)) - 1 := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hLpos hdpos)
    have h2 : Real.log ((1 + w) / (4 * ((A : ℝ) + 1))) =
        Real.log (1 + w) - Real.log (4 * ((A : ℝ) + 1)) :=
      Real.log_div (ne_of_gt hLpos) (ne_of_gt hdpos)
    linarith
  have hAd : (A : ℝ) / (4 * ((A : ℝ) + 1)) ≤ 1 / 4 := by
    rw [div_le_iff₀ hdpos]; linarith
  have hmul : (A : ℝ) * Real.log (1 + w) ≤
      (A : ℝ) * ((1 + w) / (4 * ((A : ℝ) + 1)) + Real.log (4 * ((A : ℝ) + 1)) - 1) :=
    mul_le_mul_of_nonneg_left hlogL hA0
  have hA2 : (A : ℝ) * ((1 + w) / (4 * ((A : ℝ) + 1))) ≤ (1 + w) / 4 := by
    have hnn : (0 : ℝ) ≤ 1 + w := by linarith
    have h2 : ((A : ℝ) / (4 * ((A : ℝ) + 1))) * (1 + w) ≤ (1 / 4) * (1 + w) :=
      mul_le_mul_of_nonneg_right hAd hnn
    have h1 : (A : ℝ) * ((1 + w) / (4 * ((A : ℝ) + 1))) =
        ((A : ℝ) / (4 * ((A : ℝ) + 1))) * (1 + w) := by ring
    have h3 : (1 / 4 : ℝ) * (1 + w) = (1 + w) / 4 := by ring
    linarith
  have hkey : (A : ℝ) * Real.log (1 + w) ≤ w / 2 := by linarith
  have hpow : (1 + w) ^ A = Real.exp ((A : ℝ) * Real.log (1 + w)) := by
    have h1 : Real.exp ((A : ℝ) * Real.log (1 + w)) = (Real.exp (Real.log (1 + w))) ^ A :=
      Real.exp_nat_mul (Real.log (1 + w)) A
    rw [Real.exp_log hLpos] at h1
    exact h1.symm
  rw [hpow]
  exact Real.exp_le_exp.mpr hkey

/-- Every power of `1 + log X` is eventually at most `√X`. -/
theorem Taskf2cfa0aabd59ed15a902a34e_global_bound_aux_polylog (A : ℕ) :
    ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
      (1 + Real.log (X : ℝ)) ^ A ≤ Real.sqrt (X : ℝ) := by
  obtain ⟨D, hD⟩ := Taskf2cfa0aabd59ed15a902a34e_global_bound_aux_polylog_real A
  obtain ⟨N', hN'⟩ := exists_nat_gt (Real.exp D)
  refine ⟨max N' 2, ?_⟩
  intro X hX
  have hN'X : N' ≤ X := le_trans (le_max_left _ _) hX
  have hX2 : 2 ≤ X := le_trans (le_max_right _ _) hX
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlogX : D ≤ Real.log (X : ℝ) := by
    have h := Real.log_lt_log (Real.exp_pos D)
      (hN'.trans_le (by exact_mod_cast hN'X : (N' : ℝ) ≤ (X : ℝ)))
    rw [Real.log_exp] at h
    exact le_of_lt h
  have h2 := hD (Real.log (X : ℝ)) hlogX
  have h3 : Real.exp (Real.log (X : ℝ) / 2) = Real.sqrt (X : ℝ) := by
    rw [Real.exp_half, Real.exp_log hXpos]
  rwa [h3] at h2

/-- **Dyadic blocks.**  For `M ≤ X' ≤ 2M` the class-restricted exceptional set of `[M, X']` has at
most `K·M / (1 + log M)^A` elements: cover by square-root blocks. -/
theorem Taskf2cfa0aabd59ed15a902a34e_global_bound_aux_dyadic (A : ℕ) :
    ∃ (K : ℝ) (N : ℕ), 0 < K ∧
      ∀ M : ℕ, N ≤ M → ∀ X' : ℕ, M ≤ X' → X' ≤ 2 * M →
      ∀ q a b : ℕ, 1 ≤ q → a < q → b < q → a.Coprime q → b.Coprime q →
        ((Taskf2cfa0aabd59ed15a902a34e_excSet (Finset.Icc M X') q a b).card : ℝ) ≤
          K * (M : ℝ) / (1 + Real.log (M : ℝ)) ^ A := by
  obtain ⟨Cw, Xw, hCw, hwin⟩ := Taskf2cfa0aabd59ed15a902a34e_window_bound A
  refine ⟨2 * Cw, max Xw 1, by linarith, ?_⟩
  intro M hM X' hMX hX2M q a b hq ha hb hca hcb
  have hM1 : 1 ≤ M := le_trans (le_max_right _ _) hM
  have hMXw : Xw ≤ M := le_trans (le_max_left _ _) hM
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hLMpos : 0 < 1 + Real.log (M : ℝ) := by
    have := Real.log_nonneg (by exact_mod_cast hM1 : (1 : ℝ) ≤ (M : ℝ))
    linarith
  have hLMnn : 0 ≤ (1 + Real.log (M : ℝ)) ^ A := pow_nonneg hLMpos.le A
  have hcov := Taskf2cfa0aabd59ed15a902a34e_card_le_sum_blocks M X' (Nat.sqrt M + 1) q a b
    (by omega)
  have hterm : ∀ i ∈ Finset.range ((X' - M) / (Nat.sqrt M + 1) + 1),
      ((Taskf2cfa0aabd59ed15a902a34e_excSet
        (Finset.Icc (M + i * (Nat.sqrt M + 1))
          (M + i * (Nat.sqrt M + 1) + (Nat.sqrt M + 1 - 1))) q a b).card : ℝ) ≤
        Cw * (Nat.sqrt M : ℝ) / (1 + Real.log (M : ℝ)) ^ A := by
    intro i hi
    have hi' : i ≤ (X' - M) / (Nat.sqrt M + 1) := by
      have := Finset.mem_range.mp hi; omega
    have his : i * (Nat.sqrt M + 1) ≤ X' - M :=
      le_trans (Nat.mul_le_mul_right _ hi') (Nat.div_mul_le_self _ _)
    have hy1 : M ≤ M + i * (Nat.sqrt M + 1) := Nat.le_add_right _ _
    have hy2 : M + i * (Nat.sqrt M + 1) ≤ 2 * M := by omega
    have hsub : Taskf2cfa0aabd59ed15a902a34e_excSet
        (Finset.Icc (M + i * (Nat.sqrt M + 1))
          (M + i * (Nat.sqrt M + 1) + (Nat.sqrt M + 1 - 1))) q a b ⊆
        Taskf2cfa0aabd59ed15a902a34e_excSet
          (Finset.Icc (M + i * (Nat.sqrt M + 1))
            (M + i * (Nat.sqrt M + 1) + Nat.sqrt M)) q a b := by
      intro n hn
      exact Finset.mem_filter.mpr ⟨
        Finset.Icc_subset_Icc (le_refl _) (by omega) (Finset.mem_of_mem_filter n hn),
        (Finset.mem_filter.mp hn).2⟩
    calc _ ≤ ((Taskf2cfa0aabd59ed15a902a34e_excSet
            (Finset.Icc (M + i * (Nat.sqrt M + 1))
              (M + i * (Nat.sqrt M + 1) + Nat.sqrt M)) q a b).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ Cw * (Nat.sqrt M : ℝ) / (1 + Real.log (M : ℝ)) ^ A :=
          hwin M hMXw (M + i * (Nat.sqrt M + 1)) hy1 hy2 q a b hq ha hb hca hcb
  have hsum : (∑ i ∈ Finset.range ((X' - M) / (Nat.sqrt M + 1) + 1),
      ((Taskf2cfa0aabd59ed15a902a34e_excSet
        (Finset.Icc (M + i * (Nat.sqrt M + 1))
          (M + i * (Nat.sqrt M + 1) + (Nat.sqrt M + 1 - 1))) q a b).card : ℝ)) ≤
      (((X' - M) / (Nat.sqrt M + 1) + 1 : ℕ) : ℝ) *
        (Cw * (Nat.sqrt M : ℝ) / (1 + Real.log (M : ℝ)) ^ A) :=
    le_trans (Finset.sum_le_sum hterm) (by simp)
  have hcard : ((Taskf2cfa0aabd59ed15a902a34e_excSet (Finset.Icc M X') q a b).card : ℝ) ≤
      (((X' - M) / (Nat.sqrt M + 1) + 1 : ℕ) : ℝ) *
        (Cw * (Nat.sqrt M : ℝ) / (1 + Real.log (M : ℝ)) ^ A) := by
    refine le_trans ?_ hsum
    exact_mod_cast hcov
  have hcnt : (((X' - M) / (Nat.sqrt M + 1) + 1 : ℕ) : ℝ) * (Nat.sqrt M : ℝ) ≤
      2 * (M : ℝ) := by
    have h1 : (((X' - M) / (Nat.sqrt M + 1) : ℕ) : ℝ) ≤
        ((X' - M : ℕ) : ℝ) / ((Nat.sqrt M : ℝ) + 1) := by
      have hcast : (((X' - M) / (Nat.sqrt M + 1) : ℕ) : ℝ) ≤
          ((X' - M : ℕ) : ℝ) / ((Nat.sqrt M + 1 : ℕ) : ℝ) := Nat.cast_div_le
      push_cast at hcast
      linarith
    have h2 : ((X' - M : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : X' - M ≤ M)
    have h3 : (((X' - M) / (Nat.sqrt M + 1) + 1 : ℕ) : ℝ) ≤
        (M : ℝ) / ((Nat.sqrt M : ℝ) + 1) + 1 := by
      push_cast
      have hd : (0 : ℝ) ≤ (Nat.sqrt M : ℝ) + 1 := by positivity
      have hdiv := div_le_div_of_nonneg_right h2 hd
      linarith
    have h4 : (Nat.sqrt M : ℝ) / ((Nat.sqrt M : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    have h5 : (M : ℝ) * ((Nat.sqrt M : ℝ) / ((Nat.sqrt M : ℝ) + 1)) ≤ (M : ℝ) := by
      have := mul_le_mul_of_nonneg_left h4 hMpos.le
      linarith
    have h6 : (Nat.sqrt M : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.sqrt_le_self M
    calc (((X' - M) / (Nat.sqrt M + 1) + 1 : ℕ) : ℝ) * (Nat.sqrt M : ℝ)
        ≤ ((M : ℝ) / ((Nat.sqrt M : ℝ) + 1) + 1) * (Nat.sqrt M : ℝ) :=
          mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg _)
      _ = (M : ℝ) * ((Nat.sqrt M : ℝ) / ((Nat.sqrt M : ℝ) + 1)) + (Nat.sqrt M : ℝ) := by
          ring
      _ ≤ (M : ℝ) + (M : ℝ) := add_le_add h5 h6
      _ = 2 * (M : ℝ) := by ring
  calc _ ≤ (((X' - M) / (Nat.sqrt M + 1) + 1 : ℕ) : ℝ) *
        (Cw * (Nat.sqrt M : ℝ) / (1 + Real.log (M : ℝ)) ^ A) := hcard
    _ = Cw * ((((X' - M) / (Nat.sqrt M + 1) + 1 : ℕ) : ℝ) * (Nat.sqrt M : ℝ)) /
        (1 + Real.log (M : ℝ)) ^ A := by ring
    _ ≤ Cw * (2 * (M : ℝ)) / (1 + Real.log (M : ℝ)) ^ A :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcnt hCw.le) hLMnn
    _ = 2 * Cw * (M : ℝ) / (1 + Real.log (M : ℝ)) ^ A := by ring
/-- **The halving step.**  For `M` large with `M ≤ 3X/4` and `X ≤ 2M`, one dyadic step from `M` to
`X` loses nothing in the constant. -/
theorem Taskf2cfa0aabd59ed15a902a34e_global_bound_aux_step (A : ℕ) (K : ℝ) (hK : 0 < K) :
    ∃ N : ℕ, ∀ X M : ℕ, N ≤ M → (M : ℝ) ≤ 3 / 4 * (X : ℝ) → X ≤ 2 * M →
      21 * K * (M : ℝ) / (1 + Real.log (M : ℝ)) ^ A ≤
        20 * K * (X : ℝ) / (1 + Real.log (X : ℝ)) ^ A := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (Real.exp (5 * (A : ℝ)))
  refine ⟨max N₀ 1, ?_⟩
  intro X M hM hMX hX2M
  have hM1 : 1 ≤ M := le_trans (le_max_right _ _) hM
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hXM : (X : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hX2M
  have hMXnat : M ≤ X := by
    have : (M : ℝ) ≤ (X : ℝ) := by linarith
    exact_mod_cast this
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hMexp : Real.exp (5 * (A : ℝ)) < (M : ℝ) :=
    hN₀.trans_le (by exact_mod_cast (le_trans (le_max_left _ _) hM))
  have hlogM : 5 * (A : ℝ) < Real.log (M : ℝ) := by
    have h := Real.log_lt_log (Real.exp_pos _) hMexp
    rwa [Real.log_exp] at h
  have hLMpos : 0 < 1 + Real.log (M : ℝ) := by
    have : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM1)
    linarith
  have hLXpos : 0 < 1 + Real.log (X : ℝ) := by
    have : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X) :
      (1 : ℝ) ≤ (X : ℝ))
    linarith
  have hLXle : 1 + Real.log (X : ℝ) ≤ (1 + Real.log (M : ℝ)) + 1 := by
    have h1 : Real.log (X : ℝ) ≤ Real.log (2 * (M : ℝ)) := Real.log_le_log hXpos hXM
    have h2 : Real.log (2 * (M : ℝ)) = Real.log 2 + Real.log (M : ℝ) :=
      Real.log_mul (by norm_num) (ne_of_gt hMpos)
    have h3 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    linarith
  have hratio : 1 + Real.log (X : ℝ) ≤
      (1 + Real.log (M : ℝ)) * (1 + 1 / (1 + Real.log (M : ℝ))) := by
    have hne : (1 + Real.log (M : ℝ)) ≠ 0 := ne_of_gt hLMpos
    have : (1 + Real.log (M : ℝ)) * (1 + 1 / (1 + Real.log (M : ℝ))) =
        (1 + Real.log (M : ℝ)) + 1 := by field_simp
    linarith
  have hpowX : (1 + Real.log (X : ℝ)) ^ A ≤
      ((1 + Real.log (M : ℝ)) * (1 + 1 / (1 + Real.log (M : ℝ)))) ^ A :=
    pow_le_pow_left₀ (by linarith) hratio A
  have hA0 : (0 : ℝ) ≤ (A : ℝ) := Nat.cast_nonneg A
  have hAt : (A : ℝ) / (1 + Real.log (M : ℝ)) ≤ 1 / 5 := by
    rw [div_le_iff₀ hLMpos]; linarith
  have h1p : (1 + 1 / (1 + Real.log (M : ℝ))) ^ A ≤
      Real.exp ((A : ℝ) * (1 / (1 + Real.log (M : ℝ)))) := by
    have hdivpos : 0 < 1 / (1 + Real.log (M : ℝ)) := div_pos one_pos hLMpos
    have hlog : Real.log (1 + 1 / (1 + Real.log (M : ℝ))) ≤
        1 / (1 + Real.log (M : ℝ)) := by
      have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + 1 / (1 + Real.log (M : ℝ)))
      linarith
    have hp : (1 + 1 / (1 + Real.log (M : ℝ))) ^ A =
        Real.exp ((A : ℝ) * Real.log (1 + 1 / (1 + Real.log (M : ℝ)))) := by
      have h1 : Real.exp ((A : ℝ) * Real.log (1 + 1 / (1 + Real.log (M : ℝ)))) =
          (Real.exp (Real.log (1 + 1 / (1 + Real.log (M : ℝ))))) ^ A :=
        Real.exp_nat_mul _ A
      rw [Real.exp_log (by linarith)] at h1
      exact h1.symm
    rw [hp]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlog hA0)
  have hu0 : 0 ≤ (A : ℝ) * (1 / (1 + Real.log (M : ℝ))) := by
    have : 0 ≤ 1 / (1 + Real.log (M : ℝ)) := by positivity
    exact mul_nonneg hA0 this
  have hu : (A : ℝ) * (1 / (1 + Real.log (M : ℝ))) ≤ 1 / 5 := by
    have : (A : ℝ) * (1 / (1 + Real.log (M : ℝ))) = (A : ℝ) / (1 + Real.log (M : ℝ)) := by ring
    rw [this]; exact hAt
  have hupos : 0 < 1 - (A : ℝ) * (1 / (1 + Real.log (M : ℝ))) := by linarith
  have hexp : Real.exp ((A : ℝ) * (1 / (1 + Real.log (M : ℝ)))) ≤
      1 / (1 - (A : ℝ) * (1 / (1 + Real.log (M : ℝ)))) := by
    have hlog : Real.log (1 - (A : ℝ) * (1 / (1 + Real.log (M : ℝ)))) ≤
        -((A : ℝ) * (1 / (1 + Real.log (M : ℝ)))) := by
      have := Real.log_le_sub_one_of_pos hupos
      linarith
    have h1 : Real.exp ((A : ℝ) * (1 / (1 + Real.log (M : ℝ)))) ≤
        Real.exp (-Real.log (1 - (A : ℝ) * (1 / (1 + Real.log (M : ℝ))))) :=
      Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-Real.log (1 - (A : ℝ) * (1 / (1 + Real.log (M : ℝ))))) =
        1 / (1 - (A : ℝ) * (1 / (1 + Real.log (M : ℝ)))) := by
      rw [Real.exp_neg, Real.exp_log hupos]
      exact (one_div (1 - (A : ℝ) * (1 / (1 + Real.log (M : ℝ))))).symm
    linarith
  have h54 : 1 / (1 - (A : ℝ) * (1 / (1 + Real.log (M : ℝ)))) ≤ 5 / 4 := by
    rw [div_le_div_iff₀ hupos (by norm_num)]
    linarith
  have hLpow : (1 + Real.log (X : ℝ)) ^ A ≤ 5 / 4 * (1 + Real.log (M : ℝ)) ^ A := by
    calc (1 + Real.log (X : ℝ)) ^ A
        ≤ ((1 + Real.log (M : ℝ)) * (1 + 1 / (1 + Real.log (M : ℝ)))) ^ A := hpowX
      _ = (1 + Real.log (M : ℝ)) ^ A * (1 + 1 / (1 + Real.log (M : ℝ))) ^ A :=
          mul_pow _ _ A
      _ ≤ (1 + Real.log (M : ℝ)) ^ A * (5 / 4) :=
          mul_le_mul_of_nonneg_left (h1p.trans (hexp.trans h54)) (pow_nonneg hLMpos.le A)
      _ = 5 / 4 * (1 + Real.log (M : ℝ)) ^ A := by ring
  have hmain : 21 * K * (M : ℝ) * (1 + Real.log (X : ℝ)) ^ A ≤
      20 * K * (X : ℝ) * (1 + Real.log (M : ℝ)) ^ A := by
    have h1 : (M : ℝ) * (1 + Real.log (X : ℝ)) ^ A ≤
        (3 / 4 * (X : ℝ)) * (5 / 4 * (1 + Real.log (M : ℝ)) ^ A) :=
      mul_le_mul hMX hLpow (pow_nonneg hLXpos.le A) (by linarith)
    have h2 : 0 ≤ 21 * K := by linarith
    have hnn : 0 ≤ K * (X : ℝ) * (1 + Real.log (M : ℝ)) ^ A :=
      mul_nonneg (mul_nonneg hK.le hXpos.le) (pow_nonneg hLMpos.le A)
    calc 21 * K * (M : ℝ) * (1 + Real.log (X : ℝ)) ^ A
        = 21 * K * ((M : ℝ) * (1 + Real.log (X : ℝ)) ^ A) := by ring
      _ ≤ 21 * K * ((3 / 4 * (X : ℝ)) * (5 / 4 * (1 + Real.log (M : ℝ)) ^ A)) :=
          mul_le_mul_of_nonneg_left h1 h2
      _ = (315 / 16 : ℝ) * (K * (X : ℝ) * (1 + Real.log (M : ℝ)) ^ A) := by ring
      _ ≤ 20 * (K * (X : ℝ) * (1 + Real.log (M : ℝ)) ^ A) := by linarith
      _ = 20 * K * (X : ℝ) * (1 + Real.log (M : ℝ)) ^ A := by ring
  rw [div_le_div_iff₀ (pow_pos hLMpos A) (pow_pos hLXpos A)]
  exact hmain

/-- **Global bound.**  Dyadic aggregation of square-root windows (`..._window_bound`): the
class-restricted exceptional set of `[0, X]` has at most `C·X / (1 + log X)^A` elements. -/
theorem Taskf2cfa0aabd59ed15a902a34e_global_bound (A : ℕ) :
    ∃ (C : ℝ) (X₀ : ℕ), 0 < C ∧
      ∀ X : ℕ, X₀ ≤ X →
      ∀ q a b : ℕ, 1 ≤ q → a < q → b < q → a.Coprime q → b.Coprime q →
        ((Taskf2cfa0aabd59ed15a902a34e_excSet (Finset.Icc 0 X) q a b).card : ℝ) ≤
          C * (X : ℝ) / (1 + Real.log (X : ℝ)) ^ A := by
  obtain ⟨K, N, hK, hdy⟩ := Taskf2cfa0aabd59ed15a902a34e_global_bound_aux_dyadic A
  obtain ⟨Ns, hstep⟩ := Taskf2cfa0aabd59ed15a902a34e_global_bound_aux_step A K hK
  obtain ⟨Np, hpoly⟩ := Taskf2cfa0aabd59ed15a902a34e_global_bound_aux_polylog A
  set T : ℕ := max (max N Ns) 2 with hT
  set B : ℝ := 2 * (T : ℝ) + 1 with hB
  have hclaim : ∀ X : ℕ, 1 ≤ X → ∀ q a b : ℕ, 1 ≤ q → a < q → b < q → a.Coprime q →
      b.Coprime q →
      ((Taskf2cfa0aabd59ed15a902a34e_excSet (Finset.Icc 0 X) q a b).card : ℝ) ≤
        20 * K * (X : ℝ) / (1 + Real.log (X : ℝ)) ^ A + B := by
    intro X
    induction X using Nat.strong_induction_on with
    | ind X ih =>
      intro hX1 q a b hq ha hb hca hcb
      by_cases hbig : 2 * T - 1 ≤ X
      · -- halving step
        set M : ℕ := (X + 1) / 2 with hM
        have hMT : T ≤ M := by omega
        have hMN : N ≤ M := by omega
        have hMNs : Ns ≤ M := by omega
        have hM1 : 1 ≤ M := by omega
        have hMlt : M < X := by omega
        have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
        have hMXle : (M : ℝ) ≤ 3 / 4 * (X : ℝ) := by
          have h2M : 2 * M ≤ X + 1 := by omega
          have : (2 : ℝ) * (M : ℝ) ≤ (X : ℝ) + 1 := by exact_mod_cast h2M
          have hX2 : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 2 ≤ X)
          linarith
        have hX2M : X ≤ 2 * M := by omega
        have hsplit : Taskf2cfa0aabd59ed15a902a34e_excSet (Finset.Icc 0 X) q a b ⊆
            Taskf2cfa0aabd59ed15a902a34e_excSet (Finset.Icc 0 M) q a b ∪
              Taskf2cfa0aabd59ed15a902a34e_excSet (Finset.Icc (M + 1) X) q a b := by
          intro n hn
          have hn' := Finset.mem_filter.mp hn
          have hIcc := Finset.mem_Icc.mp hn'.1
          by_cases hnM : n ≤ M
          · exact Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hIcc.1, hnM⟩, hn'.2⟩)
          · exact Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hIcc.2⟩, hn'.2⟩)
        have hu : ((Taskf2cfa0aabd59ed15a902a34e_excSet (Finset.Icc 0 X) q a b).card : ℝ) ≤
            ((Taskf2cfa0aabd59ed15a902a34e_excSet (Finset.Icc 0 M) q a b ∪
              Taskf2cfa0aabd59ed15a902a34e_excSet (Finset.Icc (M + 1) X) q a b).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsplit
        have hcard : ((Taskf2cfa0aabd59ed15a902a34e_excSet (Finset.Icc 0 X) q a b).card : ℝ) ≤
            ((Taskf2cfa0aabd59ed15a902a34e_excSet (Finset.Icc 0 M) q a b).card : ℝ) +
              ((Taskf2cfa0aabd59ed15a902a34e_excSet
                (Finset.Icc (M + 1) X) q a b).card : ℝ) :=
          le_trans hu (by exact_mod_cast Finset.card_union_le _ _)
        have hIH := ih M hMlt hM1 q a b hq ha hb hca hcb
        have hsub : Taskf2cfa0aabd59ed15a902a34e_excSet (Finset.Icc (M + 1) X) q a b ⊆
            Taskf2cfa0aabd59ed15a902a34e_excSet (Finset.Icc M X) q a b := by
          intro n hn
          exact Finset.mem_filter.mpr ⟨
            Finset.Icc_subset_Icc (by omega) (le_refl X) (Finset.mem_of_mem_filter n hn),
            (Finset.mem_filter.mp hn).2⟩
        have hdyM := hdy M hMN X (by omega) hX2M q a b hq ha hb hca hcb
        have hdyd : ((Taskf2cfa0aabd59ed15a902a34e_excSet
            (Finset.Icc (M + 1) X) q a b).card : ℝ) ≤
            K * (M : ℝ) / (1 + Real.log (M : ℝ)) ^ A := by
          refine le_trans ?_ hdyM
          exact_mod_cast Finset.card_le_card hsub
        have hstepM := hstep X M hMNs hMXle hX2M
        calc ((Taskf2cfa0aabd59ed15a902a34e_excSet (Finset.Icc 0 X) q a b).card : ℝ)
            ≤ ((Taskf2cfa0aabd59ed15a902a34e_excSet (Finset.Icc 0 M) q a b).card : ℝ) +
                ((Taskf2cfa0aabd59ed15a902a34e_excSet
                  (Finset.Icc (M + 1) X) q a b).card : ℝ) := hcard
          _ ≤ (20 * K * (M : ℝ) / (1 + Real.log (M : ℝ)) ^ A + B) +
                K * (M : ℝ) / (1 + Real.log (M : ℝ)) ^ A := add_le_add hIH hdyd
          _ = 21 * K * (M : ℝ) / (1 + Real.log (M : ℝ)) ^ A + B := by ring
          _ ≤ 20 * K * (X : ℝ) / (1 + Real.log (X : ℝ)) ^ A + B := by linarith
      · -- below the threshold
        have hXsmall : X + 1 ≤ 2 * T := by omega
        have hcard : ((Taskf2cfa0aabd59ed15a902a34e_excSet (Finset.Icc 0 X) q a b).card : ℝ) ≤
            (X : ℝ) + 1 := by
          calc ((Taskf2cfa0aabd59ed15a902a34e_excSet (Finset.Icc 0 X) q a b).card : ℝ)
              ≤ ((Finset.Icc 0 X).card : ℝ) := by
                exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
            _ = (X : ℝ) + 1 := by simp
        have hXB : (X : ℝ) + 1 ≤ B := by
          have : (X : ℝ) + 1 ≤ 2 * (T : ℝ) := by exact_mod_cast hXsmall
          linarith
        have hlogXnn : 0 ≤ 1 + Real.log (X : ℝ) := by
          linarith [Real.log_nonneg (by exact_mod_cast hX1 : (1 : ℝ) ≤ (X : ℝ))]
        have hnn : 0 ≤ 20 * K * (X : ℝ) / (1 + Real.log (X : ℝ)) ^ A :=
          div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hK.le) (Nat.cast_nonneg X))
            (pow_nonneg hlogXnn A)
        linarith
  obtain ⟨Nq, hNq⟩ := exists_nat_gt ((B / (20 * K)) ^ 2)
  refine ⟨40 * K, max (max Np Nq) (2 * T), by linarith, ?_⟩
  intro X hX q a b hq ha hb hca hcb
  have hT2 : 2 ≤ T := by omega
  have hX2T : 2 * T ≤ X := le_trans (le_max_right _ _) hX
  have hNpX : Np ≤ X := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hX)
  have hNqX : Nq ≤ X := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hX)
  have hX1 : 1 ≤ X := by omega
  have hcl := hclaim X hX1 q a b hq ha hb hca hcb
  have hpolyX := hpoly X hNpX
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hLXpos : 0 < 1 + Real.log (X : ℝ) := by
    have := Real.log_nonneg (by exact_mod_cast hX1 : (1 : ℝ) ≤ (X : ℝ))
    linarith
  have hBnn : 0 ≤ B / (20 * K) := div_nonneg (by linarith) (by linarith)
  have hsq : (B / (20 * K)) ^ 2 ≤ (X : ℝ) := hNq.le.trans (by exact_mod_cast hNqX)
  have hsqrtX : B / (20 * K) ≤ Real.sqrt (X : ℝ) := by
    have h1 := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq hBnn] at h1
  have h2 : Real.sqrt (X : ℝ) ≤ (X : ℝ) / (1 + Real.log (X : ℝ)) ^ A := by
    have hdiv : (X : ℝ) / Real.sqrt (X : ℝ) ≤ (X : ℝ) / (1 + Real.log (X : ℝ)) ^ A :=
      div_le_div_of_nonneg_left hXpos.le (pow_pos hLXpos A) hpolyX
    have heq : (X : ℝ) / Real.sqrt (X : ℝ) = Real.sqrt (X : ℝ) := by
      have hs : Real.sqrt (X : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hXpos)
      rw [div_eq_iff hs]
      nlinarith [Real.sq_sqrt hXpos.le]
    linarith
  have hBX : B ≤ 20 * K * (X : ℝ) / (1 + Real.log (X : ℝ)) ^ A := by
    have h1 : 20 * K * (B / (20 * K)) ≤
        20 * K * ((X : ℝ) / (1 + Real.log (X : ℝ)) ^ A) :=
      mul_le_mul_of_nonneg_left (le_trans hsqrtX h2) (by linarith)
    have h2' : 20 * K * (B / (20 * K)) = B := by
      have hK' : (20 : ℝ) * K ≠ 0 := by linarith
      field_simp
    have h3 : 20 * K * ((X : ℝ) / (1 + Real.log (X : ℝ)) ^ A) =
        20 * K * (X : ℝ) / (1 + Real.log (X : ℝ)) ^ A := by ring
    linarith
  calc ((Taskf2cfa0aabd59ed15a902a34e_excSet (Finset.Icc 0 X) q a b).card : ℝ)
      ≤ 20 * K * (X : ℝ) / (1 + Real.log (X : ℝ)) ^ A + B := hcl
    _ ≤ 20 * K * (X : ℝ) / (1 + Real.log (X : ℝ)) ^ A +
          20 * K * (X : ℝ) / (1 + Real.log (X : ℝ)) ^ A := by linarith
    _ = 40 * K * (X : ℝ) / (1 + Real.log (X : ℝ)) ^ A := by ring
-- @end Taskf2cfa0aabd59ed15a902a34e_global_bound

theorem Conjectures.Cuts.Taskf2cfa0aabd59ed15a902a34e :
    ∀ (x1 : ℕ) (x2 : ℝ), (0 : ℝ) < x2 → ∀ (x4 : ℕ), ∃ (x5 : ℝ), (0 : ℝ) < x5 ∧ ∃ (x6 : ℕ), ∀ (x7 x8 : ℕ), x6 ≤ x7 → x8 ≤ x7 → (↑x7 : ℝ) ^ ((7 / 120 : ℝ) + x2) ≤ (↑x8 : ℝ) → ∀ (x12 x13 x14 : ℕ), (1 : ℕ) ≤ x14 → (↑x14 : ℝ) ≤ ((1 : ℝ) + Real.log (↑x7 : ℝ)) ^ x1 → x12 < x14 → x13 < x14 → x12.Coprime x14 → x13.Coprime x14 → (↑x7 : ℝ) ^ (1 / 2 : ℝ) ≤ (↑x8 : ℝ) → (↑{x22 ∈ Finset.Icc (x7 - x8) x7 | Even x22 ∧ x22 % x14 = (x12 + x13) % x14 ∧ ¬(0 : ℕ) < {x23 ∈ Finset.range (x22 + (1 : ℕ)) | Nat.Prime x23 ∧ Nat.Prime (x22 - x23) ∧ x23 % x14 = x12 ∧ (x22 - x23) % x14 = x13}.card}.card : ℝ) ≤ x5 * (↑x8 : ℝ) / ((1 : ℝ) + Real.log (↑x7 : ℝ)) ^ x4 := by
  intro x1 x2 _ x4
  obtain ⟨Cw, Xw, hCw, hwin⟩ := Taskf2cfa0aabd59ed15a902a34e_window_bound x4
  obtain ⟨Cg, Xg, hCg, hglob⟩ := Taskf2cfa0aabd59ed15a902a34e_global_bound x4
  refine ⟨2 * Cw * 2 ^ x4 + 2 * Cg, ?_, 2 * max Xw Xg + 2, ?_⟩
  · have hp : (0 : ℝ) < (2 : ℝ) ^ x4 := by positivity
    have h1 : (0 : ℝ) < 2 * Cw * 2 ^ x4 :=
      mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hCw) hp
    have h2 : (0 : ℝ) < 2 * Cg := mul_pos (by norm_num : (0 : ℝ) < 2) hCg
    linarith
  intro X H hX hHle _ a b q hq _ ha hb hca hcb hHsq
  have hLHS : (↑{x22 ∈ Finset.Icc (X - H) X | Even x22 ∧ x22 % q = (a + b) % q ∧ ¬(0 : ℕ) < {x23 ∈ Finset.range (x22 + (1 : ℕ)) | Nat.Prime x23 ∧ Nat.Prime (x22 - x23) ∧ x23 % q = a ∧ (x22 - x23) % q = b}.card}.card : ℝ) =
      ((Taskf2cfa0aabd59ed15a902a34e_excSet (Finset.Icc (X - H) X) q a b).card : ℝ) := rfl
  rw [hLHS]
  have hXwmax : Xw ≤ max Xw Xg := le_max_left _ _
  have hXgmax : Xg ≤ max Xw Xg := le_max_right _ _
  have hXwX : Xw ≤ X := by omega
  have hXgX : Xg ≤ X := by omega
  have hX2 : 2 ≤ X := by omega
  have hX1 : 1 ≤ X := by omega
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
  have hH0 : 0 ≤ (H : ℝ) := Nat.cast_nonneg _
  have hlogX1 : 1 ≤ 1 + Real.log (X : ℝ) := by
    have := Real.log_nonneg (by exact_mod_cast hX1 : (1 : ℝ) ≤ (X : ℝ))
    linarith
  have hlogXpos : 0 < (1 + Real.log (X : ℝ)) ^ x4 :=
    pow_pos (by linarith : (0 : ℝ) < 1 + Real.log (X : ℝ)) x4
  have h2C : (0 : ℝ) ≤ 2 * Cw := mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hCw.le
  by_cases h2H : 2 * H ≤ X
  · -- cover [X - H, X] by square-root blocks of scale M = X - H
    set M := X - H
    have hM1 : 1 ≤ M := by omega
    have hXwM : Xw ≤ M := by omega
    have hX2M : X ≤ 2 * M := by omega
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
    have hlogM1 : 1 ≤ 1 + Real.log (M : ℝ) := by
      have := Real.log_nonneg (by exact_mod_cast hM1 : (1 : ℝ) ≤ (M : ℝ))
      linarith
    have hlogMpos : 0 < (1 + Real.log (M : ℝ)) ^ x4 :=
      pow_pos (by linarith : (0 : ℝ) < 1 + Real.log (M : ℝ)) x4
    have hXH2 : (X : ℝ) ≤ (H : ℝ) ^ 2 := by
      have h1 : Real.sqrt (X : ℝ) ≤ (H : ℝ) := by rw [Real.sqrt_eq_rpow]; exact hHsq
      have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      rw [Real.sq_sqrt hXpos.le] at h2
      exact h2
    have hMH2 : M ≤ H ^ 2 := by
      have hMX : (M : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : M ≤ X)
      exact_mod_cast (hMX.trans hXH2)
    have hN : Nat.sqrt M ≤ H := by
      by_contra hlt
      have hlt' : H + 1 ≤ Nat.sqrt M := by omega
      have h1 : (H + 1) * (H + 1) ≤ M := Nat.le_sqrt.mp hlt'
      have h2 : (H + 1) * (H + 1) = H * H + 2 * H + 1 := by ring
      have h3 : H * H = H ^ 2 := by ring
      omega
    have hcov := Taskf2cfa0aabd59ed15a902a34e_card_le_sum_blocks M X (Nat.sqrt M + 1) q a b
      (by omega)
    have hXM' : X - M = H := by omega
    rw [hXM'] at hcov
    have hterm : ∀ i ∈ Finset.range (H / (Nat.sqrt M + 1) + 1),
        ((Taskf2cfa0aabd59ed15a902a34e_excSet
          (Finset.Icc (M + i * (Nat.sqrt M + 1))
            (M + i * (Nat.sqrt M + 1) + (Nat.sqrt M + 1 - 1))) q a b).card : ℝ) ≤
          Cw * (Nat.sqrt M : ℝ) / (1 + Real.log (M : ℝ)) ^ x4 := by
      intro i hi
      have hi' : i ≤ H / (Nat.sqrt M + 1) := by
        have := Finset.mem_range.mp hi; omega
      have his : i * (Nat.sqrt M + 1) ≤ H :=
        le_trans (Nat.mul_le_mul_right _ hi') (Nat.div_mul_le_self H _)
      have hy1 : M ≤ M + i * (Nat.sqrt M + 1) := Nat.le_add_right _ _
      have hy2 : M + i * (Nat.sqrt M + 1) ≤ 2 * M := by omega
      have hsub : Taskf2cfa0aabd59ed15a902a34e_excSet
          (Finset.Icc (M + i * (Nat.sqrt M + 1))
            (M + i * (Nat.sqrt M + 1) + (Nat.sqrt M + 1 - 1))) q a b ⊆
          Taskf2cfa0aabd59ed15a902a34e_excSet
            (Finset.Icc (M + i * (Nat.sqrt M + 1))
              (M + i * (Nat.sqrt M + 1) + Nat.sqrt M)) q a b := by
        intro n hn
        exact Finset.mem_filter.mpr ⟨
          Finset.Icc_subset_Icc (le_refl _) (by omega) (Finset.mem_of_mem_filter n hn),
          (Finset.mem_filter.mp hn).2⟩
      calc _ ≤ ((Taskf2cfa0aabd59ed15a902a34e_excSet
              (Finset.Icc (M + i * (Nat.sqrt M + 1))
                (M + i * (Nat.sqrt M + 1) + Nat.sqrt M)) q a b).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hsub
        _ ≤ Cw * (Nat.sqrt M : ℝ) / (1 + Real.log (M : ℝ)) ^ x4 :=
            hwin M hXwM (M + i * (Nat.sqrt M + 1)) hy1 hy2 q a b hq ha hb hca hcb
    have hsum : (∑ i ∈ Finset.range (H / (Nat.sqrt M + 1) + 1),
        ((Taskf2cfa0aabd59ed15a902a34e_excSet
          (Finset.Icc (M + i * (Nat.sqrt M + 1))
            (M + i * (Nat.sqrt M + 1) + (Nat.sqrt M + 1 - 1))) q a b).card : ℝ)) ≤
        ((H / (Nat.sqrt M + 1) + 1 : ℕ) : ℝ) *
          (Cw * (Nat.sqrt M : ℝ) / (1 + Real.log (M : ℝ)) ^ x4) := by
      calc _ ≤ ∑ _i ∈ Finset.range (H / (Nat.sqrt M + 1) + 1),
            (Cw * (Nat.sqrt M : ℝ) / (1 + Real.log (M : ℝ)) ^ x4) :=
          Finset.sum_le_sum hterm
        _ = _ := by simp
    have hKN : (H / (Nat.sqrt M + 1) + 1) * Nat.sqrt M ≤ 2 * H := by
      have h1 : H / (Nat.sqrt M + 1) * Nat.sqrt M ≤ H := by
        calc H / (Nat.sqrt M + 1) * Nat.sqrt M
            ≤ H / (Nat.sqrt M + 1) * (Nat.sqrt M + 1) :=
              Nat.mul_le_mul_left _ (Nat.le_succ _)
          _ ≤ H := Nat.div_mul_le_self H _
      have h2 : (H / (Nat.sqrt M + 1) + 1) * Nat.sqrt M =
          H / (Nat.sqrt M + 1) * Nat.sqrt M + Nat.sqrt M := by ring
      omega
    have hKNr : ((H / (Nat.sqrt M + 1) + 1 : ℕ) : ℝ) * (Nat.sqrt M : ℝ) ≤ 2 * (H : ℝ) := by
      exact_mod_cast hKN
    have htotal : ((Taskf2cfa0aabd59ed15a902a34e_excSet (Finset.Icc M X) q a b).card : ℝ) ≤
        2 * Cw * (H : ℝ) / (1 + Real.log (M : ℝ)) ^ x4 := by
      calc ((Taskf2cfa0aabd59ed15a902a34e_excSet (Finset.Icc M X) q a b).card : ℝ)
          ≤ (∑ i ∈ Finset.range (H / (Nat.sqrt M + 1) + 1),
              ((Taskf2cfa0aabd59ed15a902a34e_excSet
                (Finset.Icc (M + i * (Nat.sqrt M + 1))
                  (M + i * (Nat.sqrt M + 1) + (Nat.sqrt M + 1 - 1))) q a b).card : ℝ)) := by
            exact_mod_cast hcov
        _ ≤ ((H / (Nat.sqrt M + 1) + 1 : ℕ) : ℝ) *
              (Cw * (Nat.sqrt M : ℝ) / (1 + Real.log (M : ℝ)) ^ x4) := hsum
        _ = Cw * (((H / (Nat.sqrt M + 1) + 1 : ℕ) : ℝ) * (Nat.sqrt M : ℝ)) /
              (1 + Real.log (M : ℝ)) ^ x4 := by ring
        _ ≤ Cw * (2 * (H : ℝ)) / (1 + Real.log (M : ℝ)) ^ x4 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hKNr hCw.le) hlogMpos.le
        _ = 2 * Cw * (H : ℝ) / (1 + Real.log (M : ℝ)) ^ x4 := by ring
    have hlog : 1 + Real.log (X : ℝ) ≤ 2 * (1 + Real.log (M : ℝ)) := by
      have hXM'' : (X : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hX2M
      have h1 : Real.log (X : ℝ) ≤ Real.log (2 * (M : ℝ)) := Real.log_le_log hXpos hXM''
      have h2 : Real.log (2 * (M : ℝ)) = Real.log 2 + Real.log (M : ℝ) :=
        Real.log_mul (by norm_num) hMpos.ne'
      have h3 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
        linarith
      linarith
    have hpow : (1 + Real.log (X : ℝ)) ^ x4 ≤ 2 ^ x4 * (1 + Real.log (M : ℝ)) ^ x4 := by
      calc (1 + Real.log (X : ℝ)) ^ x4 ≤ (2 * (1 + Real.log (M : ℝ))) ^ x4 :=
            pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ 1 + Real.log (X : ℝ)) hlog x4
        _ = 2 ^ x4 * (1 + Real.log (M : ℝ)) ^ x4 := mul_pow _ _ x4
    have hcoef : (0 : ℝ) ≤ 2 * Cw * (H : ℝ) := mul_nonneg h2C hH0
    have hstep : 2 * Cw * (H : ℝ) / (1 + Real.log (M : ℝ)) ^ x4 ≤
        2 * Cw * 2 ^ x4 * (H : ℝ) / (1 + Real.log (X : ℝ)) ^ x4 := by
      rw [div_le_div_iff₀ hlogMpos hlogXpos]
      calc 2 * Cw * (H : ℝ) * (1 + Real.log (X : ℝ)) ^ x4
          ≤ 2 * Cw * (H : ℝ) * (2 ^ x4 * (1 + Real.log (M : ℝ)) ^ x4) :=
            mul_le_mul_of_nonneg_left hpow hcoef
        _ = 2 * Cw * 2 ^ x4 * (H : ℝ) * (1 + Real.log (M : ℝ)) ^ x4 := by ring
    calc ((Taskf2cfa0aabd59ed15a902a34e_excSet (Finset.Icc M X) q a b).card : ℝ)
        ≤ 2 * Cw * (H : ℝ) / (1 + Real.log (M : ℝ)) ^ x4 := htotal
      _ ≤ 2 * Cw * 2 ^ x4 * (H : ℝ) / (1 + Real.log (X : ℝ)) ^ x4 := hstep
      _ ≤ (2 * Cw * 2 ^ x4 + 2 * Cg) * (H : ℝ) / (1 + Real.log (X : ℝ)) ^ x4 := by
          apply div_le_div_of_nonneg_right _ hlogXpos.le
          nlinarith
  · -- the window is more than half of the range: use the global bound
    have hsub : Taskf2cfa0aabd59ed15a902a34e_excSet (Finset.Icc (X - H) X) q a b ⊆
        Taskf2cfa0aabd59ed15a902a34e_excSet (Finset.Icc 0 X) q a b := by
      intro n hn
      exact Finset.mem_filter.mpr ⟨
        Finset.Icc_subset_Icc (Nat.zero_le (X - H)) (le_refl X)
          (Finset.mem_of_mem_filter n hn),
        (Finset.mem_filter.mp hn).2⟩
    have hcard : ((Taskf2cfa0aabd59ed15a902a34e_excSet (Finset.Icc (X - H) X) q a b).card : ℝ) ≤
        ((Taskf2cfa0aabd59ed15a902a34e_excSet (Finset.Icc 0 X) q a b).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have hest := hglob X hXgX q a b hq ha hb hca hcb
    have h2H' : (X : ℝ) ≤ 2 * (H : ℝ) := by exact_mod_cast (by omega : X ≤ 2 * H)
    calc ((Taskf2cfa0aabd59ed15a902a34e_excSet (Finset.Icc (X - H) X) q a b).card : ℝ)
        ≤ ((Taskf2cfa0aabd59ed15a902a34e_excSet (Finset.Icc 0 X) q a b).card : ℝ) := hcard
      _ ≤ Cg * (X : ℝ) / (1 + Real.log (X : ℝ)) ^ x4 := hest
      _ ≤ 2 * Cg * (H : ℝ) / (1 + Real.log (X : ℝ)) ^ x4 := by
          apply div_le_div_of_nonneg_right _ hlogXpos.le
          nlinarith
      _ ≤ (2 * Cw * 2 ^ x4 + 2 * Cg) * (H : ℝ) / (1 + Real.log (X : ℝ)) ^ x4 := by
          apply div_le_div_of_nonneg_right _ hlogXpos.le
          have hp : (0 : ℝ) ≤ (2 : ℝ) ^ x4 := by positivity
          have hnn : (0 : ℝ) ≤ 2 * Cw * 2 ^ x4 * (H : ℝ) :=
            mul_nonneg (mul_nonneg h2C hp) hH0
          nlinarith
