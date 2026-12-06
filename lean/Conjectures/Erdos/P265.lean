import Mathlib

-- ===== Statement.lean =====
/-!
# Erdős Problem 265 (JSP-000229): statement

Sources:
* <https://www.erdosproblems.com/265> ([ErGr80, p.64], [Er88c, p.104]):
  “Let `1 ≤ a₁ < a₂ < ⋯` be an increasing sequence of integers. How fast can `aₙ → ∞` grow if
  `∑ 1/aₙ` and `∑ 1/(aₙ - 1)` are both rational?“
  Erdős believed that `aₙ^{1/n} → ∞` is possible, but `aₙ^{1/2ⁿ} → 1` is necessary.
* TheJustinSunPrize/awards, `problems/catalog-0201-0300.md#JSP-000229` (title currently the
  placeholder “ambiguous statement“, cf. awards issue #835):
  “How fast can an increasing integer sequence grow if both its reciprocal sum and the
  reciprocal sum after subtracting one from every term are rational?“

The statement below records what is currently known about the “how fast“ question, in the
form predicted by Erdős.  It is **not** a complete answer: the optimal doubly exponential
exponent remains open (see erdosproblems.com/265).  Writing `β*` for the supremum of all `β`
such that some admissible sequence has `aₙ^{1/βⁿ} → ∞`, the two halves below give
`51/50 ≤ β* ≤ 2`.

* **growth half** (V. Kovač and T. Tao, *On several irrationality problems for Ahmes series*,
  arXiv:2406.17593 v4, Theorem 2.8 / Corollary 2.9 with `d = 2`, proved in §7; published in
  Acta Math. Hungar. 175 (2025), 572–608, doi:10.1007/s10474-025-01528-0; shifted by one):
  there is such a sequence with `aₙ^{1/βⁿ} → ∞` for some `β > 1` (doubly exponential growth);
  in particular `aₙ^{1/n} → ∞` (Erdős's first belief).  Our formalisation follows the
  argument of §7 but with modified, explicit parameters (`N_k = 4^{m_k}`, `M_k = 2^{m_k}`,
  `f2 x = 1/(x(x-1))`, `β = 51/50`), so the constants differ from those in the paper;
* **barrier half** (Erdős's second belief): every such sequence satisfies `aₙ^{1/2ⁿ} → 1`; in
  particular `limsup aₙ^{1/2ⁿ} > 1` is impossible.  The mathematics of this half is due to
  Kenta Kitamura, who also gave the first Lean proof of it
  (github.com/KitaKen1/erdos-265-lean, 2026-09-07, Apache-2.0).  The proof here is an
  independent Lean formalisation of Kitamura's argument (tail envelope, square recurrence,
  second residual); no proof code was copied, but the shapes of `IsRationalPair` and
  `Erdos265LimsupNegative` are taken from that repository (see `NOTICE`).

Conventions.  Sequences are indexed from `0`.  Growth statements of the form
`aₙ^{1/βⁿ} → ∞`, `aₙ^{1/n} → ∞`, `aₙ^{1/2ⁿ} → 1` are invariant under an index shift, so this is
harmless.  We require `2 ≤ a 0` (so that every `aₙ - 1 ≥ 1` and `1/(aₙ - 1)` is a genuine
term; with `a 0 = 1` the second series is undefined), `StrictMono a` (the increasing condition,
cf. V. Kovač's comment on the forum page: without it the question is trivial), and explicit
summability (Lean's `tsum` of a non-summable series is `0`, which is rational).
-/

open Filter Topology

namespace Erdos265

/-- `a` is admissible for Erdős #265: strictly increasing integers `≥ 2`, and both
`∑ 1/aₙ` and `∑ 1/(aₙ - 1)` converge to rational numbers.  (Same shape as
`IsRationalPairSequence` in KitaKen1/erdos-265-lean, Apache-2.0.) -/
def IsRationalPair (a : ℕ → ℕ) : Prop :=
  StrictMono a ∧ 2 ≤ a 0 ∧
    Summable (fun n : ℕ ↦ (1 : ℝ) / (a n : ℝ)) ∧
    Summable (fun n : ℕ ↦ (1 : ℝ) / ((a n : ℝ) - 1)) ∧
    (∃ q : ℚ, ∑' n : ℕ, (1 : ℝ) / (a n : ℝ) = (q : ℝ)) ∧
    (∃ q : ℚ, ∑' n : ℕ, (1 : ℝ) / ((a n : ℝ) - 1) = (q : ℝ))

/-- **Erdős #265, known bounds** (not a complete answer: the optimal exponent is open).
1. (Kovač–Tao) some admissible sequence grows doubly exponentially: `aₙ^{1/βⁿ} → ∞`, `β > 1`;
2. (Erdős's first belief, a consequence of 1) some admissible sequence has `aₙ^{1/n} → ∞`;
3. (Erdős's second belief; Kitamura) every admissible sequence has `aₙ^{1/2ⁿ} → 1`. -/
def Erdos265Statement : Prop :=
  (∃ a : ℕ → ℕ, IsRationalPair a ∧ ∃ β : ℝ, 1 < β ∧
      Tendsto (fun n : ℕ ↦ (a n : ℝ) ^ ((1 : ℝ) / β ^ n)) atTop atTop) ∧
  (∃ a : ℕ → ℕ, IsRationalPair a ∧
      Tendsto (fun n : ℕ ↦ (a n : ℝ) ^ ((1 : ℝ) / (n : ℝ))) atTop atTop) ∧
  (∀ a : ℕ → ℕ, IsRationalPair a →
      Tendsto (fun n : ℕ ↦ (a n : ℝ) ^ ((1 : ℝ) / (2 : ℝ) ^ n)) atTop (𝓝 1))

/-- The “limsup“ sub-question in Kitamura's robust form (shape taken from
`erdos265_negative_answer` in KitaKen1/erdos-265-lean, Apache-2.0): no admissible sequence has
`c^{2ⁿ} ≤ aₙ` infinitely often for a fixed `c > 1`.  (Implied by item 3 above.) -/
def Erdos265LimsupNegative : Prop :=
  ¬ ∃ a : ℕ → ℕ, IsRationalPair a ∧
      ∃ c : ℝ, 1 < c ∧ ∃ᶠ n in atTop, c ^ (2 ^ n) ≤ (a n : ℝ)

end Erdos265

-- ===== Defs.lean =====
/-!
# Erdős #265 — shared definitions

**Barrier half** (`aₙ^{1/2ⁿ} → 1`; the argument is K. Kitamura's, formalised
independently).  Tails `T n = ∑_{k≥n} 1/a_k`, `V n = ∑_{k≥n} 1/(a_k-1)`,
`Dt n = V n - T n = ∑_{k≥n} 1/(a_k(a_k-1))`, the prefix products `P n = ∏_{k<n} a_k`,
`Ps n = ∏_{k<n} (a_k - 1)`, the tail envelope `Henv n = P n / √(Dt n)` (it satisfies
`Henv (n+1) ≤ K·Henv n ²`), and the second residual `Eres n = T n/(1 - T n) - V n`
(positive by strict superadditivity of `x ↦ x/(1-x)`; `1/(a-1) = (1/a)/(1 - 1/a)`).

**Growth half** (Kovač–Tao, arXiv:2406.17593 v4, Theorem 2.8 / Corollary 2.9, §7,
`d = 2`, shifted; parameters modified).  With `f1 x = 1/x`, `f2 x = 1/(x(x-1))` we have
`1/(x-1) = f1 x + f2 x`.  Block `k` places two terms near `N_k` and `2N_k`, where
`N_k = 4^{m_k}`, `M_k = 2^{m_k} = √N_k`, `m_0 = 40`, `m_{k+1} = m_k + ⌊m_k/10⌋ + 1`.
-/

open Filter Topology

namespace Erdos265

/-! ## Barrier half -/

/-- Tail `∑_{k ≥ n} f k` (indexed as `∑' k, f (k + n)`). -/
noncomputable def tail (f : ℕ → ℝ) (n : ℕ) : ℝ := ∑' k : ℕ, f (k + n)

/-- `1 / a_n`. -/
noncomputable def recip (a : ℕ → ℕ) (n : ℕ) : ℝ := 1 / (a n : ℝ)

/-- `1 / (a_n - 1)`. -/
noncomputable def recipS (a : ℕ → ℕ) (n : ℕ) : ℝ := 1 / ((a n : ℝ) - 1)

/-- `1 / (a_n (a_n - 1)) = 1/(a_n - 1) - 1/a_n`. -/
noncomputable def recipD (a : ℕ → ℕ) (n : ℕ) : ℝ := 1 / ((a n : ℝ) * ((a n : ℝ) - 1))

/-- `T n = ∑_{k≥n} 1/a_k`. -/
noncomputable def T (a : ℕ → ℕ) (n : ℕ) : ℝ := tail (recip a) n

/-- `V n = ∑_{k≥n} 1/(a_k - 1)`. -/
noncomputable def V (a : ℕ → ℕ) (n : ℕ) : ℝ := tail (recipS a) n

/-- `Dt n = ∑_{k≥n} 1/(a_k(a_k - 1))`. -/
noncomputable def Dt (a : ℕ → ℕ) (n : ℕ) : ℝ := tail (recipD a) n

/-- Prefix product `P n = ∏_{k<n} a_k`. -/
def P (a : ℕ → ℕ) (n : ℕ) : ℕ := ∏ k ∈ Finset.range n, a k

/-- Shifted prefix product `Ps n = ∏_{k<n} (a_k - 1)`. -/
def Ps (a : ℕ → ℕ) (n : ℕ) : ℕ := ∏ k ∈ Finset.range n, (a k - 1)

/-- The tail envelope `Henv n = P n / √(Dt n)`. -/
noncomputable def Henv (a : ℕ → ℕ) (n : ℕ) : ℝ := (P a n : ℝ) / Real.sqrt (Dt a n)

/-- The second residual `Eres n = T n / (1 - T n) - V n`. -/
noncomputable def Eres (a : ℕ → ℕ) (n : ℕ) : ℝ := T a n / (1 - T a n) - V a n

/-- Binary logarithmic ratio `log (H n) / 2ⁿ`. -/
noncomputable def logRatio (H : ℕ → ℝ) (n : ℕ) : ℝ := Real.log (H n) / (2 : ℝ) ^ n

/-- The slowly varying regulariser `F n = ⌈log a_n⌉ + 2` in the tail estimate
`T n ≤ F n / a_n` (valid once `a_m ≥ e^m`). -/
noncomputable def regF (a : ℕ → ℕ) (n : ℕ) : ℝ := (Nat.ceil (Real.log (a n : ℝ)) : ℝ) + 2

/-! ## Growth half -/

/-- `f1 x = 1/x`. -/
noncomputable def f1 (x : ℝ) : ℝ := 1 / x

/-- `f2 x = 1/(x(x-1))`. -/
noncomputable def f2 (x : ℝ) : ℝ := 1 / (x * (x - 1))

/-- Exponent sequence: `m 0 = 40`, `m (k+1) = m k + m k / 10 + 1`. -/
def mSeq : ℕ → ℕ
  | 0 => 40
  | k + 1 => mSeq k + mSeq k / 10 + 1

/-- Block scale `N_k = 4^{m_k}`. -/
def NN (k : ℕ) : ℕ := 4 ^ mSeq k

/-- Block half-width `M_k = 2^{m_k}` (so `M_k² = N_k`). -/
def MM (k : ℕ) : ℕ := 2 ^ mSeq k

/-- Box radius in the first coordinate: `M_k / (16 N_k²)`. -/
noncomputable def rad1 (k : ℕ) : ℝ := (MM k : ℝ) / (16 * (NN k : ℝ) ^ 2)

/-- Box radius in the second coordinate: `M_k / (16 N_k³)`. -/
noncomputable def rad2 (k : ℕ) : ℝ := (MM k : ℝ) / (16 * (NN k : ℝ) ^ 3)

/-- Contribution of block `k` with offsets `c = (n₁, n₂)`: the two terms are
`N_k + n₁` and `2N_k + n₂`; coordinates are the `f1`- and `f2`-sums. -/
noncomputable def blockVal (k : ℕ) (c : ℤ × ℤ) : ℝ × ℝ :=
  (f1 ((NN k : ℝ) + c.1) + f1 (2 * (NN k : ℝ) + c.2),
   f2 ((NN k : ℝ) + c.1) + f2 (2 * (NN k : ℝ) + c.2))

/-- Admissible offsets for block `k`: `|n₁|, |n₂| ≤ M_k`. -/
def Adm (k : ℕ) (c : ℤ × ℤ) : Prop := |c.1| ≤ (MM k : ℤ) ∧ |c.2| ≤ (MM k : ℤ)

/-- The centre `s_k` of block `k` (zero offsets). -/
noncomputable def center (k : ℕ) : ℝ × ℝ := blockVal k (0, 0)

/-- The integer sequence encoded by offsets `c`: `a (2k) = N_k + n₁(k)`,
`a (2k+1) = 2 N_k + n₂(k)`. -/
def seqOf (c : ℕ → ℤ × ℤ) (n : ℕ) : ℕ :=
  if n % 2 = 0 then ((NN (n / 2) : ℤ) + (c (n / 2)).1).toNat
  else (2 * (NN (n / 2) : ℤ) + (c (n / 2)).2).toNat

end Erdos265

-- ===== Parts/RatTails.lean =====
/-!
# Erdős #265 — Part U1: tails and rational denominators

Basic tail algebra and the integrality of the scaled tails:
if `∑ 1/a_k = p/b` then `b · P n · T n ∈ ℤ` (clear the denominators of the finite prefix
`∑_{k<n} 1/a_k`, whose denominator divides `P n = ∏_{k<n} a_k`), and likewise
`d · Ps n · V n ∈ ℤ`.
-/

open Filter Topology

namespace Erdos265

variable {a : ℕ → ℕ}

theorem two_le_of (ha : IsRationalPair a) (n : ℕ) : 2 ≤ a n :=
  le_trans ha.2.1 (ha.1.monotone (Nat.zero_le n))

theorem tail_eq_add_tail_succ {f : ℕ → ℝ} (hf : Summable f) (n : ℕ) :
    tail f n = f n + tail f (n + 1) := by
  have hs : Summable (fun k => f (k + n)) := (summable_nat_add_iff n).mpr hf
  unfold tail
  rw [hs.tsum_eq_zero_add]
  simp only [zero_add]
  congr 1
  refine tsum_congr fun k => ?_
  congr 1
  omega

theorem tail_tendsto_zero (f : ℕ → ℝ) : Tendsto (tail f) atTop (𝓝 0) :=
  tendsto_sum_nat_add f

theorem summable_recip (ha : IsRationalPair a) : Summable (recip a) := ha.2.2.1

theorem summable_recipS (ha : IsRationalPair a) : Summable (recipS a) := ha.2.2.2.1

theorem recip_pos (ha : IsRationalPair a) (n : ℕ) : 0 < recip a n := by
  have := two_le_of ha n
  unfold recip
  have : (2 : ℝ) ≤ (a n : ℝ) := by exact_mod_cast this
  positivity

theorem T_pos (ha : IsRationalPair a) (n : ℕ) : 0 < T a n := by
  have hs : Summable (fun k => recip a (k + n)) := (summable_nat_add_iff n).mpr (summable_recip ha)
  exact hs.tsum_pos (fun i => (recip_pos ha _).le) 0 (recip_pos ha _)

theorem T_nonneg (ha : IsRationalPair a) (n : ℕ) : 0 ≤ T a n := (T_pos ha n).le

/-- Generic integrality: if `∑ 1/c_k = q ∈ ℚ` with all `c_k ≥ 1`, then
`q.den · ∏_{k<n} c_k · ∑_{k≥n} 1/c_k ∈ ℤ`. -/
theorem int_scale_aux (c : ℕ → ℕ) (hc : ∀ k, 1 ≤ c k)
    (hs : Summable (fun k => (1 : ℝ) / (c k : ℝ))) (q : ℚ)
    (hq : ∑' k, (1 : ℝ) / (c k : ℝ) = (q : ℝ)) (n : ℕ) :
    ∃ z : ℤ, ((q.den * ∏ k ∈ Finset.range n, c k : ℕ) : ℝ) *
      tail (fun k => (1 : ℝ) / (c k : ℝ)) n = z := by
  refine ⟨(∏ k ∈ Finset.range n, (c k : ℤ)) * q.num -
      (q.den : ℤ) * ∑ k ∈ Finset.range n, ∏ j ∈ (Finset.range n).erase k, (c j : ℤ), ?_⟩
  have htail : tail (fun k => (1 : ℝ) / (c k : ℝ)) n =
      (q : ℝ) - ∑ k ∈ Finset.range n, (1 : ℝ) / (c k : ℝ) := by
    rw [← hq, ← hs.sum_add_tsum_nat_add n]
    unfold tail
    ring
  have hkey : ∀ k ∈ Finset.range n,
      (∏ j ∈ Finset.range n, (c j : ℝ)) * ((1 : ℝ) / (c k : ℝ)) =
        ∏ j ∈ (Finset.range n).erase k, (c j : ℝ) := by
    intro k hk
    rw [← Finset.mul_prod_erase _ _ hk]
    have : (c k : ℝ) ≠ 0 := by
      have := hc k
      have : (1 : ℝ) ≤ (c k : ℝ) := by exact_mod_cast this
      linarith
    field_simp
  have hqn : (q.den : ℝ) * (q : ℝ) = (q.num : ℝ) := by
    have h := Rat.den_mul_eq_num q
    have : ((q.den * q : ℚ) : ℝ) = ((q.num : ℚ) : ℝ) := by rw [h]
    push_cast at this
    exact this
  rw [htail]
  push_cast
  rw [mul_sub, Finset.mul_sum]
  have hsum : ∑ i ∈ Finset.range n,
      (q.den : ℝ) * (∏ k ∈ Finset.range n, (c k : ℝ)) * ((1 : ℝ) / (c i : ℝ)) =
      (q.den : ℝ) * ∑ i ∈ Finset.range n, ∏ j ∈ (Finset.range n).erase i, (c j : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [mul_assoc, hkey i hi]
  rw [hsum]
  rw [← hqn]
  ring

/-- Integrality of the scaled tails. -/
theorem int_scale (ha : IsRationalPair a) :
    ∃ b d : ℕ, 0 < b ∧ 0 < d ∧
      (∀ n, ∃ z : ℤ, ((b * P a n : ℕ) : ℝ) * T a n = z) ∧
      (∀ n, ∃ z : ℤ, ((d * Ps a n : ℕ) : ℝ) * V a n = z) := by
  have h2 := two_le_of ha
  obtain ⟨_, _, hs1, hs2, ⟨q, hq⟩, ⟨r, hr⟩⟩ := ha
  have hcast : ∀ k, (((a k - 1 : ℕ) : ℕ) : ℝ) = (a k : ℝ) - 1 := by
    intro k
    have := h2 k
    rw [Nat.cast_sub (by omega)]
    simp
  refine ⟨q.den, r.den, q.den_pos, r.den_pos, fun n => ?_, fun n => ?_⟩
  · exact int_scale_aux a (fun k => by have := h2 k; omega) hs1 q hq n
  · have hs2' : Summable (fun k => (1 : ℝ) / ((a k - 1 : ℕ) : ℝ)) := by
      simpa only [hcast] using hs2
    have hr' : ∑' k, (1 : ℝ) / ((a k - 1 : ℕ) : ℝ) = (r : ℝ) := by
      simpa only [hcast] using hr
    obtain ⟨z, hz⟩ := int_scale_aux (fun k => a k - 1) (fun k => by have := h2 k; omega)
      hs2' r hr' n
    refine ⟨z, ?_⟩
    rw [← hz]
    unfold V Ps tail recipS
    simp only [hcast]

end Erdos265

-- ===== Parts/DiffTail.lean =====
/-!
# Erdős #265 — Part U2: the difference tail `Dt n = ∑_{k≥n} 1/(a_k(a_k-1))`

* `Dt n = V n - T n`, `Dt n = 1/(a_n(a_n-1)) + Dt (n+1)`, `0 < Dt n`;
* `Dt n ≤ 1/(a_n - 1)` (strict monotonicity: `∑_{k≥n} 1/(a_k(a_k-1)) ≤ ∑_{m≥a_n} 1/(m(m-1))`,
  telescoping);
* `1/a_n² ≤ Dt n`;
* integrality: `(b d) P n Ps n · Dt n = a_n-free integer combination > 0`, hence
  `1 ≤ K · P n² · Dt n` with `K = b d` (using `Ps n ≤ P n`).
-/

open Filter Topology

namespace Erdos265

variable {a : ℕ → ℕ}

lemma recipD_eq (ha : IsRationalPair a) (n : ℕ) : recipD a n = recipS a n - recip a n := by
  have h2 : (2 : ℝ) ≤ a n := by exact_mod_cast two_le_of ha n
  have h1 : (a n : ℝ) - 1 ≠ 0 := by linarith
  have h0 : (a n : ℝ) ≠ 0 := by linarith
  unfold recipD recipS recip
  field_simp
  ring

lemma recipD_pos (ha : IsRationalPair a) (n : ℕ) : 0 < recipD a n := by
  have h2 : (2 : ℝ) ≤ a n := by exact_mod_cast two_le_of ha n
  unfold recipD
  have : 0 < (a n : ℝ) * ((a n : ℝ) - 1) := by nlinarith
  positivity

lemma summable_recipD (ha : IsRationalPair a) : Summable (recipD a) := by
  have : recipD a = fun k => recipS a k - recip a k := funext (recipD_eq ha)
  rw [this]
  exact (summable_recipS ha).sub (summable_recip ha)

theorem Dt_eq_V_sub_T (ha : IsRationalPair a) (n : ℕ) : Dt a n = V a n - T a n := by
  unfold Dt V T tail
  have h1 : Summable (fun k => recipS a (k + n)) :=
    (summable_nat_add_iff n).mpr (summable_recipS ha)
  have h2 : Summable (fun k => recip a (k + n)) :=
    (summable_nat_add_iff n).mpr (summable_recip ha)
  rw [← h1.tsum_sub h2]
  exact tsum_congr (fun k => recipD_eq ha (k + n))

theorem Dt_succ (ha : IsRationalPair a) (n : ℕ) : Dt a n = recipD a n + Dt a (n + 1) :=
  tail_eq_add_tail_succ (summable_recipD ha) n

theorem Dt_pos (ha : IsRationalPair a) (n : ℕ) : 0 < Dt a n := by
  unfold Dt tail
  exact ((summable_nat_add_iff n).mpr (summable_recipD ha)).tsum_pos
    (fun k => (recipD_pos ha (k + n)).le) 0 (recipD_pos ha (0 + n))

lemma recipD_le_tele (ha : IsRationalPair a) (n k : ℕ) :
    recipD a (k + n) ≤ 1 / ((a n : ℝ) + k - 1) - 1 / ((a n : ℝ) + k) := by
  have h2 : (2 : ℝ) ≤ a n := by exact_mod_cast two_le_of ha n
  have hle : ((a n : ℝ) + k) ≤ a (k + n) := by
    have := ha.1.add_le_nat k n
    exact_mod_cast (by omega : a n + k ≤ a (k + n))
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hA : (0:ℝ) < ((a n : ℝ) + k) * ((a n : ℝ) + k - 1) := by nlinarith
  have hrhs : 1 / ((a n : ℝ) + k - 1) - 1 / ((a n : ℝ) + k)
      = 1 / (((a n : ℝ) + k) * ((a n : ℝ) + k - 1)) := by
    have : (a n : ℝ) + k - 1 ≠ 0 := by linarith
    have : (a n : ℝ) + k ≠ 0 := by linarith
    field_simp
    ring
  rw [hrhs]
  unfold recipD
  apply one_div_le_one_div_of_le hA
  apply mul_le_mul hle (by linarith) (by linarith) (by linarith)

theorem Dt_le (ha : IsRationalPair a) (n : ℕ) : Dt a n ≤ 1 / ((a n : ℝ) - 1) := by
  have h2 : (2 : ℝ) ≤ a n := by exact_mod_cast two_le_of ha n
  unfold Dt tail
  apply Real.tsum_le_of_sum_range_le (fun k => (recipD_pos ha (k + n)).le)
  intro N
  have key : ∀ N : ℕ, ∑ k ∈ Finset.range N, recipD a (k + n)
      ≤ 1 / ((a n : ℝ) - 1) - 1 / ((a n : ℝ) + N - 1) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have := recipD_le_tele ha n N
      push_cast
      have e : (a n : ℝ) + ((N : ℝ) + 1) - 1 = (a n : ℝ) + N := by ring
      rw [e]
      linarith
  have hpos : 0 ≤ 1 / ((a n : ℝ) + N - 1) := by
    have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    apply div_nonneg zero_le_one; linarith
  linarith [key N]

theorem inv_sq_le_Dt (ha : IsRationalPair a) (n : ℕ) : 1 / (a n : ℝ) ^ 2 ≤ Dt a n := by
  have h2 : (2 : ℝ) ≤ a n := by exact_mod_cast two_le_of ha n
  rw [Dt_succ ha n]
  have hD := Dt_pos ha (n + 1)
  have : 1 / (a n : ℝ) ^ 2 ≤ recipD a n := by
    unfold recipD
    apply one_div_le_one_div_of_le (by nlinarith)
    nlinarith
  linarith

/-- The rational gap for the difference tail. -/
theorem Dt_lower (ha : IsRationalPair a) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ n, 1 ≤ K * (P a n : ℝ) ^ 2 * Dt a n := by
  obtain ⟨b, d, hb, hd, hT, hV⟩ := int_scale ha
  refine ⟨(b : ℝ) * d, ?_, ?_⟩
  · have : (1 : ℝ) ≤ b := by exact_mod_cast hb
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    nlinarith
  intro n
  obtain ⟨z1, hz1⟩ := hT n
  obtain ⟨z2, hz2⟩ := hV n
  push_cast at hz1 hz2
  have hPpos : 0 < P a n := by
    unfold P
    exact Finset.prod_pos (fun k _ => by have := two_le_of ha k; omega)
  have hPspos : 0 < Ps a n := by
    unfold Ps
    exact Finset.prod_pos (fun k _ => by have := two_le_of ha k; omega)
  have hPsle : Ps a n ≤ P a n := by
    unfold Ps P
    exact Finset.prod_le_prod (fun k _ => Nat.sub_le _ _)
  have hD := Dt_pos ha n
  have hint : (b : ℝ) * d * (P a n) * (Ps a n) * Dt a n
      = (b : ℝ) * (P a n) * z2 - (d : ℝ) * (Ps a n) * z1 := by
    rw [Dt_eq_V_sub_T ha n, ← hz1, ← hz2]; ring
  set m : ℤ := (b : ℤ) * (P a n) * z2 - (d : ℤ) * (Ps a n) * z1 with hm
  have hmR : ((m : ℤ) : ℝ) = (b : ℝ) * d * (P a n) * (Ps a n) * Dt a n := by
    rw [hint, hm]; push_cast; ring
  have hposR : (0 : ℝ) < (b : ℝ) * d * (P a n) * (Ps a n) * Dt a n := by
    have : (0 : ℝ) < b := by exact_mod_cast hb
    have : (0 : ℝ) < d := by exact_mod_cast hd
    have : (0 : ℝ) < P a n := by exact_mod_cast hPpos
    have : (0 : ℝ) < Ps a n := by exact_mod_cast hPspos
    positivity
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by
    have : (0 : ℤ) < m := by exact_mod_cast (hmR ▸ hposR)
    exact_mod_cast (show (1 : ℤ) ≤ m by omega)
  have hle : (Ps a n : ℝ) ≤ P a n := by exact_mod_cast hPsle
  have hbd : (0 : ℝ) ≤ (b : ℝ) * d * (P a n) * Dt a n := by positivity
  have : (b : ℝ) * d * (P a n) * (Ps a n) * Dt a n ≤ (b : ℝ) * d * (P a n : ℝ) ^ 2 * Dt a n := by
    have := mul_le_mul_of_nonneg_left hle hbd
    nlinarith
  linarith

end Erdos265

-- ===== Parts/SquareRec.lean =====
/-!
# Erdős #265 — Part U3: the square recurrence for the tail envelope

With `Henv n = P n / √(Dt n)` and `1 ≤ K P_n² D_n` (Part U2):
`Henv (n+1) ≤ 4 √K · Henv n ²`.  Two cases, `D = Dt n`, `D' = Dt (n+1)`, `x = a_n`:
* head dominates (`D/2 ≤ 1/(x(x-1))`): `x² ≤ 4/D`, and `1/√D' ≤ √K · P x`, so
  `P x / √D' ≤ √K P² x² ≤ 4√K P²/D`;
* tail dominates: `D' ≥ D/2`, and `x ≤ 1 + 1/D ≤ 2/D` (from `D ≤ 1/(x-1)`, `D ≤ 1`),
  `1/√D ≤ √K P`, so `P x/√D' ≤ √2 P x/√D ≤ 2√2 P/ D^{3/2} ≤ 4√K P²/D`.
Also `Henv n ≥ P n ≥ 1` since `Dt n ≤ 1`.

In the formal proof we square everything: the key inequality is `x² D² ≤ 16 K P² D'`
(`sq_rec_key`), from which `Henv (n+1)² ≤ (4√K · Henv n²)²`.
-/

open Filter Topology

namespace Erdos265

variable {a : ℕ → ℕ}

/-- `1 ≤ P n` (all factors are `≥ 2`). -/
theorem one_le_P_real (ha : IsRationalPair a) (n : ℕ) : (1 : ℝ) ≤ (P a n : ℝ) := by
  have : 1 ≤ P a n := by
    unfold P
    rw [Nat.one_le_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro k _
    have := two_le_of ha k
    omega
  exact_mod_cast this

theorem P_succ_real (n : ℕ) : (P a (n + 1) : ℝ) = (P a n : ℝ) * (a n : ℝ) := by
  unfold P
  rw [Finset.prod_range_succ]
  push_cast
  ring

/-- `Dt n ≤ 1`. -/
theorem Dt_le_one (ha : IsRationalPair a) (n : ℕ) : Dt a n ≤ 1 := by
  have h1 := Dt_le ha n
  have h2 : (2 : ℝ) ≤ (a n : ℝ) := by exact_mod_cast two_le_of ha n
  have h3 : 1 / ((a n : ℝ) - 1) ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  linarith

theorem one_le_Henv (ha : IsRationalPair a) (n : ℕ) : 1 ≤ Henv a n := by
  unfold Henv
  have hD := Dt_pos ha n
  have hs : 0 < Real.sqrt (Dt a n) := Real.sqrt_pos.mpr hD
  have hs1 : Real.sqrt (Dt a n) ≤ 1 := by
    rw [Real.sqrt_le_one]; exact Dt_le_one ha n
  have hP := one_le_P_real ha n
  rw [le_div_iff₀ hs]
  nlinarith

/-- The real-arithmetic core of the square recurrence. -/
theorem sq_rec_key (X D D' Q : ℝ) (hX : 2 ≤ X) (hD : D = 1 / (X * (X - 1)) + D')
    (hD' : 0 < D') (hle : D ≤ 1 / (X - 1)) (h1 : 1 ≤ Q * D) (h2 : 1 ≤ Q * X ^ 2 * D') :
    X ^ 2 * D ^ 2 ≤ 16 * Q * D' := by
  have hX1 : 0 < X - 1 := by linarith
  have hXX : 0 < X * (X - 1) := by positivity
  set h := 1 / (X * (X - 1)) with hh
  have hpos : 0 < h := by positivity
  have hhX : h * (X * (X - 1)) = 1 := by rw [hh]; field_simp
  have hDpos : 0 < D := by linarith
  have hQ : 0 < Q := by
    by_contra hc; push Not at hc; nlinarith
  rcases le_or_gt D' h with hc | hc
  · -- head dominates
    have hD2 : D ≤ 2 * h := by linarith
    -- X² h ≤ 2
    have hXh : X ^ 2 * h ≤ 2 := by nlinarith
    -- X² D² ≤ 4 X² h² ≤ 8 h ; and X² h ≤ 2, so X^2 * (8h) ≤ 16
    have e1 : X ^ 2 * D ^ 2 ≤ 4 * (X ^ 2 * h) * h := by
      have : D ^ 2 ≤ (2 * h) ^ 2 := by
        apply pow_le_pow_left₀ hDpos.le hD2
      nlinarith [sq_nonneg X]
    have e2 : X ^ 2 * D ^ 2 ≤ 8 * h := by nlinarith
    -- 8 h X² ≤ 16 ≤ 16 Q X² D'
    have e3 : X ^ 2 * (8 * h) ≤ X ^ 2 * (16 * Q * D') := by nlinarith
    have hX2 : 0 < X ^ 2 := by positivity
    have e4 : 8 * h ≤ 16 * Q * D' := le_of_mul_le_mul_left e3 hX2
    linarith
  · -- tail dominates
    have hD2 : D ≤ 2 * D' := by linarith
    have hle' : D * (X - 1) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hle hX1.le
      rwa [div_mul_cancel₀ _ hX1.ne'] at this
    have hD1 : D ≤ 1 := by nlinarith
    have hXD : X * D ≤ 2 := by nlinarith
    have hXD0 : 0 ≤ X * D := by positivity
    have e1 : X ^ 2 * D ^ 2 ≤ 4 := by nlinarith
    nlinarith

theorem Henv_sq_rec (ha : IsRationalPair a) :
    ∃ K : ℝ, 0 < K ∧ ∀ n, Henv a (n + 1) ≤ K * Henv a n ^ 2 := by
  obtain ⟨K, hK1, hK⟩ := Dt_lower ha
  have hK0 : 0 < K := by linarith
  refine ⟨4 * Real.sqrt K, by positivity, fun n => ?_⟩
  have hX : (2 : ℝ) ≤ (a n : ℝ) := by exact_mod_cast two_le_of ha n
  set X : ℝ := (a n : ℝ) with hXdef
  set D := Dt a n with hDdef
  set D' := Dt a (n + 1) with hD'def
  set p : ℝ := (P a n : ℝ) with hpdef
  have hDpos : 0 < D := Dt_pos ha n
  have hD'pos : 0 < D' := Dt_pos ha (n + 1)
  have hp : 1 ≤ p := one_le_P_real ha n
  have hsucc : D = 1 / (X * (X - 1)) + D' := by
    rw [hDdef, hD'def, Dt_succ ha n]; rfl
  have hle : D ≤ 1 / (X - 1) := Dt_le ha n
  have h1 : 1 ≤ (K * p ^ 2) * D := hK n
  have h2 : 1 ≤ (K * p ^ 2) * X ^ 2 * D' := by
    have := hK (n + 1)
    rw [P_succ_real] at this
    calc (1 : ℝ) ≤ K * (p * X) ^ 2 * D' := this
      _ = (K * p ^ 2) * X ^ 2 * D' := by ring
  have key := sq_rec_key X D D' (K * p ^ 2) hX hsucc hD'pos hle h1 h2
  -- square both sides
  have lhs_sq : Henv a (n + 1) ^ 2 = p ^ 2 * X ^ 2 / D' := by
    unfold Henv
    rw [P_succ_real, div_pow, Real.sq_sqrt hD'pos.le]
    ring
  have rhs_sq : (4 * Real.sqrt K * Henv a n ^ 2) ^ 2 = 16 * K * p ^ 4 / D ^ 2 := by
    unfold Henv
    rw [div_pow, Real.sq_sqrt hDpos.le, mul_pow, mul_pow, Real.sq_sqrt hK0.le]
    rw [div_pow]
    ring
  have hL : 0 ≤ Henv a (n + 1) := by
    unfold Henv; positivity
  have hR : 0 ≤ 4 * Real.sqrt K * Henv a n ^ 2 := by positivity
  rw [← pow_le_pow_iff_left₀ hL hR (two_ne_zero)]
  rw [lhs_sq, rhs_sq]
  rw [div_le_div_iff₀ hD'pos (by positivity)]
  have hp2 : 0 < p ^ 2 := by positivity
  have : p ^ 2 * (X ^ 2 * D ^ 2) ≤ p ^ 2 * (16 * (K * p ^ 2) * D') :=
    mul_le_mul_of_nonneg_left key hp2.le
  nlinarith

end Erdos265

-- ===== Parts/LogBound.lean =====
/-!
# Erdős #265 — Part U5: `a_n ≤ Henv (n+1)`

`Henv (n+1) = P (n+1)/√(Dt (n+1)) ≥ P (n+1) = P n · a_n ≥ a_n`
(because `Dt (n+1) ≤ 1`).
-/

open Filter Topology

namespace Erdos265

variable {a : ℕ → ℕ}

theorem lb_one_le_P_of (ha : IsRationalPair a) (n : ℕ) : 1 ≤ P a n := by
  unfold P
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ]
    have := two_le_of ha n
    nlinarith

theorem lb_a_le_P_succ (ha : IsRationalPair a) (n : ℕ) : (a n : ℝ) ≤ (P a (n + 1) : ℝ) := by
  have h1 := lb_one_le_P_of ha n
  have hP : P a (n + 1) = P a n * a n := by
    unfold P; rw [Finset.prod_range_succ]
  rw [hP]
  push_cast
  have : (1 : ℝ) ≤ (P a n : ℝ) := by exact_mod_cast h1
  have h0 : (0 : ℝ) ≤ (a n : ℝ) := Nat.cast_nonneg _
  nlinarith

theorem lb_Dt_le_one (ha : IsRationalPair a) (n : ℕ) : Dt a n ≤ 1 := by
  have h := Dt_le ha n
  have h2 : (2 : ℝ) ≤ (a n : ℝ) := by exact_mod_cast two_le_of ha n
  have hpos : (0 : ℝ) < (a n : ℝ) - 1 := by linarith
  calc Dt a n ≤ 1 / ((a n : ℝ) - 1) := h
    _ ≤ 1 := by rw [div_le_one hpos]; linarith

theorem lb_a_le_Henv_succ (ha : IsRationalPair a) (n : ℕ) :
    (a n : ℝ) ≤ Henv a (n + 1) := by
  have hD := Dt_pos ha (n + 1)
  have hD1 := lb_Dt_le_one ha (n + 1)
  have hs : 0 < Real.sqrt (Dt a (n + 1)) := Real.sqrt_pos.mpr hD
  have hs1 : Real.sqrt (Dt a (n + 1)) ≤ 1 := Real.sqrt_le_one.mpr hD1
  have hP := lb_a_le_P_succ ha n
  have hP0 : (0 : ℝ) ≤ (P a (n + 1) : ℝ) := Nat.cast_nonneg _
  unfold Henv
  rw [le_div_iff₀ hs]
  nlinarith [Nat.cast_nonneg (α := ℝ) (a n)]

theorem log_a_le_log_Henv_succ (ha : IsRationalPair a) (n : ℕ) :
    Real.log (a n : ℝ) ≤ Real.log (Henv a (n + 1)) := by
  have h2 : (2 : ℝ) ≤ (a n : ℝ) := by exact_mod_cast two_le_of ha n
  exact Real.log_le_log (by linarith) (lb_a_le_Henv_succ ha n)

theorem log_a_nonneg (ha : IsRationalPair a) (n : ℕ) : 0 ≤ Real.log (a n : ℝ) := by
  have h2 : (2 : ℝ) ≤ (a n : ℝ) := by exact_mod_cast two_le_of ha n
  exact Real.log_nonneg (by linarith)

end Erdos265

-- ===== Parts/ExpGrowth.lean =====
/-!
# Erdős #265 — Part U8: a positive envelope limit forces `a_m ≥ e^m`

If `log Henv n / 2ⁿ → ℓ > 0` then `log Henv n ≥ (ℓ/2) 2ⁿ` eventually.
Since `Henv n ≤ P n · a_n ≤ a_n^{n+1}` (`Dt n ≥ 1/a_n²`, monotonicity), `(n+1) log a_n ≥
(ℓ/2) 2ⁿ`, so `log a_n ≥ n` eventually.
-/

open Filter Topology

namespace Erdos265

variable {a : ℕ → ℕ}

theorem P_le_pow (ha : IsRationalPair a) (n : ℕ) : P a n ≤ a n ^ n := by
  unfold P
  have := Finset.prod_le_pow_card (Finset.range n) a (a n)
    (fun k hk => ha.1.monotone (Finset.mem_range.mp hk).le)
  simpa using this

theorem Henv_le_pow (ha : IsRationalPair a) (n : ℕ) :
    Henv a n ≤ (a n : ℝ) ^ (n + 1) := by
  have hD := Dt_pos ha n
  have hs : 0 < Real.sqrt (Dt a n) := Real.sqrt_pos.mpr hD
  have hX : (2 : ℝ) ≤ (a n : ℝ) := by exact_mod_cast two_le_of ha n
  have hX0 : (0 : ℝ) < (a n : ℝ) := by linarith
  have hinv := inv_sq_le_Dt ha n
  -- 1 ≤ a · √D
  have haD : 1 ≤ (a n : ℝ) * Real.sqrt (Dt a n) := by
    have h1 : 1 ≤ (a n : ℝ) ^ 2 * Dt a n := by
      rw [div_le_iff₀ (by positivity)] at hinv; linarith
    have h2 : ((a n : ℝ) * Real.sqrt (Dt a n)) ^ 2 = (a n : ℝ) ^ 2 * Dt a n := by
      rw [mul_pow, Real.sq_sqrt hD.le]
    nlinarith [mul_pos hX0 hs]
  have hP : (P a n : ℝ) ≤ (a n : ℝ) ^ n := by exact_mod_cast P_le_pow ha n
  have hP0 : (0 : ℝ) ≤ (P a n : ℝ) := Nat.cast_nonneg _
  unfold Henv
  rw [div_le_iff₀ hs, pow_succ]
  have hpow : (0 : ℝ) ≤ (a n : ℝ) ^ n := by positivity
  calc (P a n : ℝ) ≤ (a n : ℝ) ^ n * 1 := by linarith
    _ ≤ (a n : ℝ) ^ n * ((a n : ℝ) * Real.sqrt (Dt a n)) :=
        mul_le_mul_of_nonneg_left haD hpow
    _ = (a n : ℝ) ^ n * (a n : ℝ) * Real.sqrt (Dt a n) := by ring

theorem exp_growth (ha : IsRationalPair a) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hlim : Tendsto (logRatio (Henv a)) atTop (𝓝 ℓ)) :
    ∀ᶠ m : ℕ in atTop, Real.exp (m : ℝ) ≤ (a m : ℝ) := by
  have h1 : ∀ᶠ n : ℕ in atTop, ℓ / 2 ≤ logRatio (Henv a) n :=
    hlim.eventually (le_mem_nhds (by linarith))
  have hpoly := tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num : (1 : ℝ) < 2)
  have h2 : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ 2 / (2 : ℝ) ^ n ≤ ℓ / 4 :=
    hpoly.eventually (ge_mem_nhds (by linarith))
  filter_upwards [h1, h2, eventually_ge_atTop 1] with n hn1 hn2 hn3
  have hX : (2 : ℝ) ≤ (a n : ℝ) := by exact_mod_cast two_le_of ha n
  have hX0 : (0 : ℝ) < (a n : ℝ) := by linarith
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hn1' : ℓ / 2 * (2 : ℝ) ^ n ≤ Real.log (Henv a n) := by
    unfold logRatio at hn1; rwa [le_div_iff₀ h2n] at hn1
  have hn2' : (n : ℝ) ^ 2 ≤ ℓ / 4 * (2 : ℝ) ^ n := by
    rwa [div_le_iff₀ h2n] at hn2
  have hH1 : (0 : ℝ) < Henv a n := by
    have hP1 : (0 : ℝ) < (P a n : ℝ) := by
      have : 0 < P a n := by
        unfold P
        exact Finset.prod_pos (fun k _ => by have := two_le_of ha k; omega)
      exact_mod_cast this
    have hs : 0 < Real.sqrt (Dt a n) := Real.sqrt_pos.mpr (Dt_pos ha n)
    unfold Henv; exact div_pos hP1 hs
  have hlogH : Real.log (Henv a n) ≤ ((n : ℝ) + 1) * Real.log (a n : ℝ) := by
    have := Real.log_le_log hH1 (Henv_le_pow ha n)
    rw [Real.log_pow] at this; push_cast at this; exact this
  have hn : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
  have hL : 0 ≤ Real.log (a n : ℝ) := Real.log_nonneg (by linarith)
  -- (n+1) log a ≥ (ℓ/2) 2^n ≥ 2 n^2 ≥ n (n+1)
  have key : ((n : ℝ) + 1) * (n : ℝ) ≤ ((n : ℝ) + 1) * Real.log (a n : ℝ) := by
    nlinarith
  have hlog : (n : ℝ) ≤ Real.log (a n : ℝ) :=
    le_of_mul_le_mul_left key (by linarith)
  calc Real.exp (n : ℝ) ≤ Real.exp (Real.log (a n : ℝ)) := Real.exp_le_exp.mpr hlog
    _ = (a n : ℝ) := Real.exp_log hX0

end Erdos265

-- ===== Parts/TailRegular.lean =====
/-!
# Erdős #265 — Part U9: regularised tail estimate

If `a_m ≥ e^m` for `m ≥ N`, then for `n ≥ N`, splitting the tail at
`M = ⌈log a_n⌉`: the first `M` terms are each `≤ 1/a_n`; for `j ≥ M`,
`1/a_{n+j} ≤ e^{-(n+j)} ≤ e^{-j}/a_n`… precisely `∑_{j≥M} e^{-(n+j)} ≤ e^{-M}/(1-e^{-1})
≤ (1/a_n)·1.59`.  Hence `T n ≤ (⌈log a_n⌉ + 2)/a_n = regF a n / a_n`.
-/

open Filter Topology

namespace Erdos265

variable {a : ℕ → ℕ}

/-- `1/(1 - e^{-1}) ≤ 2`. -/
theorem inv_one_sub_exp_neg_one_le_two : (1 - Real.exp (-1))⁻¹ ≤ 2 := by
  have he : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.exp_one_gt_d9
    linarith
  have hrhalf : Real.exp (-1) ≤ 1 / 2 := by
    calc Real.exp (-1) = (Real.exp 1)⁻¹ := by rw [Real.exp_neg]
      _ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) he
      _ = 1 / 2 := by norm_num
  have h12 : (1 / 2 : ℝ) ≤ 1 - Real.exp (-1) := by linarith
  calc (1 - Real.exp (-1))⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h12
    _ = 2 := by norm_num

theorem exp_neg_one_lt_one : Real.exp (-1) < 1 := by
  rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by norm_num)

/-- `e^{-⌈log x⌉} ≤ 1/x` for `x > 0`. -/
theorem exp_neg_ceil_log_le {x : ℝ} (hx : 0 < x) :
    Real.exp (-((⌈Real.log x⌉₊ : ℕ) : ℝ)) ≤ 1 / x := by
  have hl : Real.log x ≤ ((⌈Real.log x⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
  rw [Real.exp_neg, one_div]
  apply inv_anti₀ hx
  calc x = Real.exp (Real.log x) := (Real.exp_log hx).symm
    _ ≤ _ := Real.exp_le_exp.mpr hl

/-- Pointwise bound on the far tail. -/
theorem far_term_le {N n M k : ℕ} (hn : N ≤ n)
    (hN : ∀ m ≥ N, Real.exp (m : ℝ) ≤ (a m : ℝ)) :
    recip a (k + M + n) ≤ Real.exp (-(M : ℝ)) * Real.exp (-1) ^ k := by
  have hge := hN (k + M + n) (by omega)
  have hpos : 0 < Real.exp ((k + M + n : ℕ) : ℝ) := Real.exp_pos _
  unfold recip
  calc 1 / (a (k + M + n) : ℝ) ≤ 1 / Real.exp ((k + M + n : ℕ) : ℝ) :=
        one_div_le_one_div_of_le hpos hge
    _ ≤ 1 / Real.exp ((k : ℝ) + M) := by
        apply one_div_le_one_div_of_le (Real.exp_pos _)
        apply Real.exp_le_exp.mpr
        push_cast
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
    _ = Real.exp (-(M : ℝ)) * Real.exp (-1) ^ k := by
        rw [← Real.exp_nat_mul, ← Real.exp_add, one_div, ← Real.exp_neg]
        congr 1
        ring

/-- Far tail sum bound. -/
theorem far_tail_le (ha : IsRationalPair a) {N n M : ℕ} (hn : N ≤ n)
    (hN : ∀ m ≥ N, Real.exp (m : ℝ) ≤ (a m : ℝ)) :
    ∑' k, recip a (k + M + n) ≤ 2 * Real.exp (-(M : ℝ)) := by
  have hr0 : 0 ≤ Real.exp (-1) := (Real.exp_pos _).le
  have hgs : Summable (fun k : ℕ => Real.exp (-(M : ℝ)) * Real.exp (-1) ^ k) :=
    (summable_geometric_of_lt_one hr0 exp_neg_one_lt_one).mul_left _
  have hs : Summable (fun k => recip a (k + n)) :=
    (summable_nat_add_iff n).mpr (summable_recip ha)
  have hs2 : Summable (fun k => recip a (k + M + n)) :=
    (summable_nat_add_iff M).mpr hs
  have h2 : ∑' k, recip a (k + M + n) ≤
      Real.exp (-(M : ℝ)) * (1 - Real.exp (-1))⁻¹ := by
    rw [← tsum_geometric_of_lt_one hr0 exp_neg_one_lt_one, ← tsum_mul_left]
    exact hs2.tsum_le_tsum (fun k => far_term_le hn hN) hgs
  calc _ ≤ Real.exp (-(M : ℝ)) * (1 - Real.exp (-1))⁻¹ := h2
    _ ≤ Real.exp (-(M : ℝ)) * 2 :=
        mul_le_mul_of_nonneg_left inv_one_sub_exp_neg_one_le_two (Real.exp_pos _).le
    _ = 2 * Real.exp (-(M : ℝ)) := by ring

/-- Near part bound. -/
theorem near_sum_le (ha : IsRationalPair a) (n M : ℕ) :
    ∑ k ∈ Finset.range M, recip a (k + n) ≤ M * (1 / (a n : ℝ)) := by
  have hxpos : 0 < (a n : ℝ) := by
    have : (2 : ℝ) ≤ (a n : ℝ) := by exact_mod_cast two_le_of ha n
    linarith
  have hle : ∀ k ∈ Finset.range M, recip a (k + n) ≤ 1 / (a n : ℝ) := by
    intro k _
    unfold recip
    have : (a n : ℝ) ≤ a (k + n) := by exact_mod_cast ha.1.monotone (by omega)
    exact one_div_le_one_div_of_le hxpos this
  calc _ ≤ ∑ k ∈ Finset.range M, (1 / (a n : ℝ)) := Finset.sum_le_sum hle
    _ = M * (1 / (a n : ℝ)) := by simp

theorem T_split (ha : IsRationalPair a) (n M : ℕ) :
    T a n = ∑ k ∈ Finset.range M, recip a (k + n) + ∑' k, recip a (k + M + n) := by
  have hs : Summable (fun k => recip a (k + n)) :=
    (summable_nat_add_iff n).mpr (summable_recip ha)
  unfold T tail
  rw [← hs.sum_add_tsum_nat_add M]

theorem tail_regular (ha : IsRationalPair a)
    (hexp : ∀ᶠ m : ℕ in atTop, Real.exp (m : ℝ) ≤ (a m : ℝ)) :
    ∀ᶠ n in atTop, T a n ≤ regF a n / (a n : ℝ) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hexp
  filter_upwards [eventually_ge_atTop N] with n hn
  have hxpos : 0 < (a n : ℝ) := by
    have : (2 : ℝ) ≤ (a n : ℝ) := by exact_mod_cast two_le_of ha n
    linarith
  have h1 := near_sum_le ha n ⌈Real.log (a n : ℝ)⌉₊
  have h2 := far_tail_le ha (M := ⌈Real.log (a n : ℝ)⌉₊) hn hN
  have h3 := exp_neg_ceil_log_le hxpos
  rw [T_split ha n ⌈Real.log (a n : ℝ)⌉₊]
  unfold regF
  calc _ ≤ (⌈Real.log (a n : ℝ)⌉₊ : ℝ) * (1 / (a n : ℝ)) + 2 * (1 / (a n : ℝ)) := by
        linarith
    _ = ((⌈Real.log (a n : ℝ)⌉₊ : ℝ) + 2) / (a n : ℝ) := by ring

end Erdos265

-- ===== Parts/MajorantVanish.lean =====
/-!
# Erdős #265 — Part U10: in the positive-limit branch the majorant tends to `0`

Let `L n = log P n`.  From `Dt n ≥ 1/a_n²` we get `Henv n ≤ P (n+1)`; from
Part U9, `Dt n ≤ (2/a_n) T n ≤ 2 F_n/a_n²`, so `Henv n ≥ P (n+1)/√(2F_n)`.  With
`log F_n = O(n)` this gives `L (n+1) = ℓ 2ⁿ + o(2ⁿ)`.  Then
`log (P_n² F_n F_{n+1}/(a_n a_{n+1})) = 3 L n - L (n+2) + log F_n + log F_{n+1}
 = -(ℓ/2) 2ⁿ + o(2ⁿ) → -∞`.
-/

open Filter Topology

namespace Erdos265

variable {a : ℕ → ℕ}

lemma mv_one_le_P (ha : IsRationalPair a) (n : ℕ) : 1 ≤ P a n := by
  unfold P
  rw [Nat.one_le_iff_ne_zero, Finset.prod_ne_zero_iff]
  intro k _
  have := two_le_of ha k
  omega

lemma mv_P_succ (n : ℕ) : (P a (n + 1) : ℝ) = (P a n : ℝ) * (a n : ℝ) := by
  unfold P
  rw [Finset.prod_range_succ]
  push_cast
  ring

/-- `Dt n ≤ (2/a_n) T n`. -/
lemma mv_Dt_le_two_T (ha : IsRationalPair a) (n : ℕ) :
    Dt a n ≤ 2 / (a n : ℝ) * T a n := by
  have hs : Summable (fun k => recip a (k + n)) :=
    (summable_nat_add_iff n).mpr (summable_recip ha)
  have hsD : Summable (fun k => recipD a (k + n)) :=
    (summable_nat_add_iff n).mpr (summable_recipD ha)
  have hX : (2 : ℝ) ≤ (a n : ℝ) := by exact_mod_cast two_le_of ha n
  have hpt : ∀ k, recipD a (k + n) ≤ 2 / (a n : ℝ) * recip a (k + n) := by
    intro k
    have hk : (a n : ℝ) ≤ a (k + n) := by exact_mod_cast ha.1.monotone (by omega)
    unfold recipD recip
    rw [div_mul_div_comm, div_le_div_iff₀ (by nlinarith) (by nlinarith)]
    nlinarith
  unfold Dt T tail
  rw [← tsum_mul_left]
  exact hsD.tsum_le_tsum hpt (hs.mul_left _)

lemma mv_logH (ha : IsRationalPair a) (n : ℕ) :
    Real.log (Henv a n) = Real.log (P a n : ℝ) - Real.log (Dt a n) / 2 := by
  have hD := Dt_pos ha n
  have hP : (1 : ℝ) ≤ (P a n : ℝ) := by exact_mod_cast mv_one_le_P ha n
  unfold Henv
  rw [Real.log_div (by positivity) (Real.sqrt_pos.mpr hD).ne', Real.log_sqrt hD.le]

lemma mv_logD_lower (ha : IsRationalPair a) (n : ℕ) :
    -2 * Real.log (a n : ℝ) ≤ Real.log (Dt a n) := by
  have hX : (2 : ℝ) ≤ (a n : ℝ) := by exact_mod_cast two_le_of ha n
  have h := Real.log_le_log (by positivity) (inv_sq_le_Dt ha n)
  rw [one_div, Real.log_inv, Real.log_pow] at h
  push_cast at h
  linarith

lemma mv_logD_upper (ha : IsRationalPair a) {n : ℕ} (hT : T a n ≤ regF a n / (a n : ℝ)) :
    Real.log (Dt a n) ≤ Real.log 2 + Real.log (regF a n) - 2 * Real.log (a n : ℝ) := by
  have hX : (2 : ℝ) ≤ (a n : ℝ) := by exact_mod_cast two_le_of ha n
  have hF : (2 : ℝ) ≤ regF a n := by
    unfold regF
    have := Nat.cast_nonneg (α := ℝ) ⌈Real.log (a n : ℝ)⌉₊
    linarith
  have hD := Dt_pos ha n
  have h1 : Dt a n ≤ 2 * regF a n / (a n : ℝ) ^ 2 := by
    calc Dt a n ≤ 2 / (a n : ℝ) * T a n := mv_Dt_le_two_T ha n
      _ ≤ 2 / (a n : ℝ) * (regF a n / (a n : ℝ)) :=
          mul_le_mul_of_nonneg_left hT (by positivity)
      _ = 2 * regF a n / (a n : ℝ) ^ 2 := by ring
  have h2 := Real.log_le_log hD h1
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
    Real.log_pow] at h2
  push_cast at h2
  linarith

theorem majorant_vanish (ha : IsRationalPair a) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hlim : Tendsto (logRatio (Henv a)) atTop (𝓝 ℓ)) :
    Tendsto (fun n ↦ (P a n : ℝ) ^ 2 * (regF a n / (a n : ℝ)) *
      (regF a (n + 1) / (a (n + 1) : ℝ))) atTop (𝓝 0) := by
  have hX : ∀ n, (2 : ℝ) ≤ (a n : ℝ) := fun n => by exact_mod_cast two_le_of ha n
  have hP1 : ∀ n, (1 : ℝ) ≤ (P a n : ℝ) := fun n => by exact_mod_cast mv_one_le_P ha n
  have hF2 : ∀ n, (2 : ℝ) ≤ regF a n := fun n => by
    unfold regF
    have := Nat.cast_nonneg (α := ℝ) ⌈Real.log (a n : ℝ)⌉₊
    linarith
  have hLs : ∀ n, Real.log (P a (n + 1) : ℝ) =
      Real.log (P a n : ℝ) + Real.log (a n : ℝ) := by
    intro n
    rw [mv_P_succ, Real.log_mul (by linarith [hP1 n]) (by linarith [hX n])]
  have h2pos : ∀ n : ℕ, (0 : ℝ) < (2 : ℝ) ^ n := fun n => by positivity
  -- r n = n / 2^n → 0
  have hr : Tendsto (fun n : ℕ => (n : ℝ) / (2 : ℝ) ^ n) atTop (𝓝 0) := by
    have := tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 2)
    simpa using this
  -- growth bound on log F
  obtain ⟨B, hB0, hB⟩ : ∃ B : ℝ, 0 ≤ B ∧
      ∀ᶠ n : ℕ in atTop, Real.log (regF a n) ≤ B * n := by
    have hev : ∀ᶠ n : ℕ in atTop, logRatio (Henv a) n ≤ ℓ + 1 :=
      hlim.eventually (ge_mem_nhds (by linarith))
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    set C : ℝ := 2 * ℓ + 5 with hC
    have hC1 : (1 : ℝ) ≤ C := by linarith
    have hlC : 0 ≤ Real.log C := Real.log_nonneg hC1
    refine ⟨Real.log C + Real.log 2, by positivity, ?_⟩
    filter_upwards [eventually_ge_atTop (max N 1)] with n hn
    have hnN : N ≤ n + 1 := by omega
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (le_of_max_le_right hn)
    have h1 := hN (n + 1) hnN
    unfold logRatio at h1
    rw [div_le_iff₀ (h2pos _)] at h1
    have h2 := log_a_le_log_Henv_succ ha n
    have hceil : regF a n ≤ Real.log (a n : ℝ) + 3 := by
      unfold regF
      have := Nat.ceil_lt_add_one (log_a_nonneg ha n)
      linarith
    have h2n : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    have hFC : regF a n ≤ C * (2 : ℝ) ^ n := by
      rw [pow_succ] at h1
      rw [hC]
      nlinarith
    have := Real.log_le_log (by linarith [hF2 n]) hFC
    rw [Real.log_mul (by linarith) (by positivity), Real.log_pow] at this
    have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    nlinarith
  have hlF0 : ∀ n, 0 ≤ Real.log (regF a n) := fun n =>
    Real.log_nonneg (by linarith [hF2 n])
  -- v n = L(n+1)/2^(n+1) → ℓ/2
  have hv : Tendsto (fun n : ℕ => Real.log (P a (n + 1) : ℝ) / (2 : ℝ) ^ (n + 1))
      atTop (𝓝 (ℓ / 2)) := by
    have hlo : Tendsto (fun n => logRatio (Henv a) n / 2) atTop (𝓝 (ℓ / 2)) :=
      hlim.div_const 2
    have hhi : Tendsto (fun n : ℕ => logRatio (Henv a) n / 2 +
        (Real.log 2 + B) / 4 * ((n : ℝ) / (2 : ℝ) ^ n)) atTop (𝓝 (ℓ / 2)) := by
      have := hlo.add (hr.const_mul ((Real.log 2 + B) / 4))
      simpa using this
    have htr := tail_regular ha (exp_growth ha hℓ hlim)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards with n
      have hH := mv_logH ha n
      have hD := mv_logD_lower ha n
      unfold logRatio
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity), pow_succ, hLs n]
      nlinarith [h2pos n]
    · filter_upwards [htr, hB, eventually_ge_atTop 1] with n hn hBn hn1
      have hH := mv_logH ha n
      have hD := mv_logD_upper ha hn
      have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      unfold logRatio
      have hq : 0 < (2 : ℝ) ^ n := h2pos n
      rw [pow_succ, hLs n]
      rw [div_le_iff₀ (by positivity)]
      have e1 : (Real.log (Henv a n) / 2 ^ n / 2 +
          (Real.log 2 + B) / 4 * (↑n / 2 ^ n)) * (2 ^ n * 2) =
          Real.log (Henv a n) + (Real.log 2 + B) / 2 * n := by
        field_simp; ring
      rw [e1]
      nlinarith
  have hu : Tendsto (fun n : ℕ => Real.log (P a n : ℝ) / (2 : ℝ) ^ n) atTop (𝓝 (ℓ / 2)) :=
    (tendsto_add_atTop_iff_nat 1).mp hv
  have hu2 : Tendsto (fun n : ℕ => Real.log (P a (n + 2) : ℝ) / (2 : ℝ) ^ (n + 2))
      atTop (𝓝 (ℓ / 2)) := (tendsto_add_atTop_iff_nat 2).mpr hu
  have hw : Tendsto (fun n : ℕ => Real.log (regF a n) / (2 : ℝ) ^ n) atTop (𝓝 0) := by
    have hhi : Tendsto (fun n : ℕ => B * ((n : ℝ) / (2 : ℝ) ^ n)) atTop (𝓝 0) := by
      simpa using hr.const_mul B
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
    · filter_upwards with n
      exact div_nonneg (hlF0 n) (h2pos n).le
    · filter_upwards [hB] with n hn
      rw [mul_div_assoc']
      exact div_le_div_of_nonneg_right hn (h2pos n).le
  have hw1 : Tendsto (fun n : ℕ => Real.log (regF a (n + 1)) / (2 : ℝ) ^ (n + 1))
      atTop (𝓝 0) := (tendsto_add_atTop_iff_nat 1).mpr hw
  -- the log of the majorant over 2^n
  set Q : ℕ → ℝ := fun n ↦ (P a n : ℝ) ^ 2 * (regF a n / (a n : ℝ)) *
      (regF a (n + 1) / (a (n + 1) : ℝ)) with hQ
  have hQpos : ∀ n, 0 < Q n := by
    intro n
    have := hX n; have := hX (n + 1); have := hF2 n; have := hF2 (n + 1); have := hP1 n
    simp only [hQ]
    positivity
  have hlogQ : ∀ n, Real.log (Q n) / (2 : ℝ) ^ n =
      3 * (Real.log (P a n : ℝ) / (2 : ℝ) ^ n)
      - 4 * (Real.log (P a (n + 2) : ℝ) / (2 : ℝ) ^ (n + 2))
      + Real.log (regF a n) / (2 : ℝ) ^ n
      + 2 * (Real.log (regF a (n + 1)) / (2 : ℝ) ^ (n + 1)) := by
    intro n
    have := hX n; have := hX (n + 1); have := hF2 n; have := hF2 (n + 1); have := hP1 n
    have e : Real.log (Q n) = 2 * Real.log (P a n : ℝ) + (Real.log (regF a n) -
        Real.log (a n : ℝ)) + (Real.log (regF a (n + 1)) - Real.log (a (n + 1) : ℝ)) := by
      simp only [hQ]
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
        (by positivity), Real.log_pow, Real.log_div (by positivity) (by positivity),
        Real.log_div (by positivity) (by positivity)]
      push_cast; ring
    have e2 : Real.log (P a (n + 2) : ℝ) = Real.log (P a n : ℝ) + Real.log (a n : ℝ) +
        Real.log (a (n + 1) : ℝ) := by
      rw [hLs (n + 1), hLs n]
    rw [e, e2]
    have hq := h2pos n
    field_simp
    ring
  have hlim2 : Tendsto (fun n => Real.log (Q n) / (2 : ℝ) ^ n) atTop (𝓝 (-(ℓ / 2))) := by
    have := (((hu.const_mul 3).sub (hu2.const_mul 4)).add hw).add (hw1.const_mul 2)
    have e : 3 * (ℓ / 2) - 4 * (ℓ / 2) + 0 + 2 * 0 = -(ℓ / 2) := by ring
    rw [e] at this
    exact this.congr (fun n => (hlogQ n).symm)
  have hbot : Tendsto (fun n => Real.log (Q n)) atTop atBot := by
    have h := hlim2.neg_mul_atTop (by linarith)
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
    refine h.congr (fun n => ?_)
    have hq := h2pos n
    field_simp
  have := Real.tendsto_exp_atBot.comp hbot
  exact this.congr (fun n => Real.exp_log (hQpos n))

end Erdos265

-- ===== Parts/Linearize.lean =====
/-!
# Erdős #265 — Part L1: linearisation of `f1`, `f2` near `N` and `2N`

Cf. Kovač–Tao (arXiv:2406.17593 v4), Lemma 7.1 for `i = 1, 2`, with explicit constants and
the shifted `f2`.
For `N ≥ 64` and an integer `n` with `|n| ≤ N/8`:
* `|f1 N - f1 (N+n) - n/N²| ≤ 2n²/N³`,       `|f1 (2N) - f1 (2N+n) - n/(4N²)| ≤ 2n²/N³`;
* `|f2 N - f2 (N+n) - 2n/N³| ≤ 8n²/N⁴`,      `|f2 (2N) - f2 (2N+n) - n/(4N³)| ≤ 8n²/N⁴`.
(Numerically the optimal constants are ≈ 1.17, 0.14, 6.23, 0.39.)  For `f2` the integrality
of `n` is used to absorb the `O(|n|/N⁴)` term coming from the shift `x - 1` (`|n| ≤ n²`).
-/

open Filter Topology

namespace Erdos265

lemma lin_f1_gen {M x : ℝ} (hM : 0 < M) (hx : |x| ≤ M / 8) :
    |f1 M - f1 (M + x) - x / M ^ 2| ≤ 2 * x ^ 2 / M ^ 3 := by
  have hx1 := abs_le.mp hx
  have hMx : 0 < M + x := by linarith
  have key : f1 M - f1 (M + x) - x / M ^ 2 = -(x ^ 2 / (M ^ 2 * (M + x))) := by
    unfold f1; field_simp; ring
  rw [key, abs_neg, abs_of_nonneg (by positivity)]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h2 : 0 ≤ x ^ 2 * M ^ 2 * (M + 2 * x) := by
    have : 0 ≤ M + 2 * x := by linarith
    positivity
  nlinarith [h2]

lemma lin_f2_gen {M x : ℝ} (hM : 64 ≤ M) (hx : |x| ≤ M / 8) (hxx : |x| ≤ x ^ 2) :
    |f2 M - f2 (M + x) - 2 * x / M ^ 3| ≤ 8 * x ^ 2 / M ^ 4 := by
  have hx1 := abs_le.mp hx
  have hM0 : 0 < M := by linarith
  have hM1 : 0 < M - 1 := by linarith
  have hMx : 0 < M + x := by linarith
  have hMx1 : 0 < M - 1 + x := by linarith
  have hMx1' : M + x - 1 ≠ 0 := by linarith
  have key : f2 M - f2 (M + x) - 2 * x / M ^ 3 =
      x * (3 * M - 2) / (M ^ 3 * (M - 1) ^ 2) -
        x ^ 2 * (3 * M ^ 2 - 3 * M + 1 + x * (2 * M - 1)) /
          (M ^ 2 * (M + x) * (M - 1) ^ 2 * (M - 1 + x)) := by
    unfold f2
    have : M - 1 ≠ 0 := hM1.ne'
    field_simp
    ring
  rw [key]
  have hD : 0 < 3 * M ^ 2 - 3 * M + 1 + x * (2 * M - 1) := by nlinarith
  have hD' : 3 * M ^ 2 - 3 * M + 1 + x * (2 * M - 1) ≤ 13 / 4 * M ^ 2 := by nlinarith
  have hA : |x * (3 * M - 2) / (M ^ 3 * (M - 1) ^ 2)| ≤ 16 / 5 * x ^ 2 / M ^ 4 := by
    rw [abs_div, abs_mul, abs_of_pos (by linarith : (0:ℝ) < 3 * M - 2),
      abs_of_pos (by positivity : (0:ℝ) < M ^ 3 * (M - 1) ^ 2)]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : |x| * (3 * M - 2) * M ^ 4 ≤ x ^ 2 * (3 * M ^ 5) := by
      have : |x| * (3 * M - 2) ≤ x ^ 2 * (3 * M) := by
        apply mul_le_mul hxx (by linarith) (by linarith) (sq_nonneg x)
      calc |x| * (3 * M - 2) * M ^ 4 ≤ x ^ 2 * (3 * M) * M ^ 4 :=
            mul_le_mul_of_nonneg_right this (by positivity)
        _ = x ^ 2 * (3 * M ^ 5) := by ring
    have h2 : 3 * M ^ 5 ≤ 16 / 5 * (M ^ 3 * (M - 1) ^ 2) := by
      have : 3 * M ^ 2 ≤ 16 / 5 * (M - 1) ^ 2 := by nlinarith
      have h3 : 0 ≤ M ^ 3 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left this h3]
    calc |x| * (3 * M - 2) * M ^ 4 ≤ x ^ 2 * (3 * M ^ 5) := h1
      _ ≤ x ^ 2 * (16 / 5 * (M ^ 3 * (M - 1) ^ 2)) :=
          mul_le_mul_of_nonneg_left h2 (sq_nonneg x)
      _ = 16 / 5 * x ^ 2 * (M ^ 3 * (M - 1) ^ 2) := by ring
  have hB : |x ^ 2 * (3 * M ^ 2 - 3 * M + 1 + x * (2 * M - 1)) /
          (M ^ 2 * (M + x) * (M - 1) ^ 2 * (M - 1 + x))| ≤ 24 / 5 * x ^ 2 / M ^ 4 := by
    rw [abs_of_nonneg (by positivity)]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hden : M ^ 2 * (7 / 8 * M) * ((63 / 64) ^ 2 * M ^ 2) * (55 / 64 * M) ≤
        M ^ 2 * (M + x) * (M - 1) ^ 2 * (M - 1 + x) := by
      have e1 : 7 / 8 * M ≤ M + x := by linarith
      have e2 : (63 / 64) ^ 2 * M ^ 2 ≤ (M - 1) ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) 2
      have e3 : 55 / 64 * M ≤ M - 1 + x := by linarith
      gcongr
    calc x ^ 2 * (3 * M ^ 2 - 3 * M + 1 + x * (2 * M - 1)) * M ^ 4
        ≤ x ^ 2 * (13 / 4 * M ^ 2) * M ^ 4 := by gcongr
      _ ≤ 24 / 5 * x ^ 2 * (M ^ 2 * (7 / 8 * M) * ((63 / 64) ^ 2 * M ^ 2) * (55 / 64 * M)) := by
          have : 0 ≤ x ^ 2 * M ^ 6 := by positivity
          nlinarith [this]
      _ ≤ 24 / 5 * x ^ 2 * (M ^ 2 * (M + x) * (M - 1) ^ 2 * (M - 1 + x)) := by gcongr
  calc _ ≤ |x * (3 * M - 2) / (M ^ 3 * (M - 1) ^ 2)| +
        |x ^ 2 * (3 * M ^ 2 - 3 * M + 1 + x * (2 * M - 1)) /
          (M ^ 2 * (M + x) * (M - 1) ^ 2 * (M - 1 + x))| := abs_sub _ _
    _ ≤ 16 / 5 * x ^ 2 / M ^ 4 + 24 / 5 * x ^ 2 / M ^ 4 := add_le_add hA hB
    _ = 8 * x ^ 2 / M ^ 4 := by ring

lemma int_abs_le_sq (n : ℤ) : |(n : ℝ)| ≤ (n : ℝ) ^ 2 := by
  rcases eq_or_ne n 0 with h | h
  · simp [h]
  · have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h
    rw [← sq_abs]; nlinarith

theorem lin_f1 {N : ℝ} (hN : 64 ≤ N) {n : ℤ} (hn : |(n : ℝ)| ≤ N / 8) :
    |f1 N - f1 (N + n) - n / N ^ 2| ≤ 2 * (n : ℝ) ^ 2 / N ^ 3 := by
  have := lin_f1_gen (M := N) (x := n) (by linarith) hn
  exact this

theorem lin_f1_two {N : ℝ} (hN : 64 ≤ N) {n : ℤ} (hn : |(n : ℝ)| ≤ N / 8) :
    |f1 (2 * N) - f1 (2 * N + n) - n / (4 * N ^ 2)| ≤ 2 * (n : ℝ) ^ 2 / N ^ 3 := by
  have hM : (0:ℝ) < 2 * N := by linarith
  have h := lin_f1_gen (M := 2 * N) (x := n) hM (by linarith)
  have e1 : (n : ℝ) / (2 * N) ^ 2 = n / (4 * N ^ 2) := by ring
  rw [e1] at h
  refine h.trans ?_
  have hN0 : 0 < N := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : 0 ≤ (n : ℝ) ^ 2 * N ^ 3 := by positivity
  nlinarith

theorem lin_f2 {N : ℝ} (hN : 64 ≤ N) {n : ℤ} (hn : |(n : ℝ)| ≤ N / 8) :
    |f2 N - f2 (N + n) - 2 * n / N ^ 3| ≤ 8 * (n : ℝ) ^ 2 / N ^ 4 := by
  have := lin_f2_gen (M := N) (x := n) hN hn (int_abs_le_sq n)
  exact this

theorem lin_f2_two {N : ℝ} (hN : 64 ≤ N) {n : ℤ} (hn : |(n : ℝ)| ≤ N / 8) :
    |f2 (2 * N) - f2 (2 * N + n) - n / (4 * N ^ 3)| ≤ 8 * (n : ℝ) ^ 2 / N ^ 4 := by
  have h := lin_f2_gen (M := 2 * N) (x := n) (by linarith) (by linarith) (int_abs_le_sq n)
  have e1 : 2 * (n : ℝ) / (2 * N) ^ 3 = n / (4 * N ^ 3) := by
    have : N ≠ 0 := by linarith
    field_simp; ring
  rw [e1] at h
  refine h.trans ?_
  have hN0 : 0 < N := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : 0 ≤ (n : ℝ) ^ 2 * N ^ 4 := by positivity
  nlinarith

end Erdos265

-- ===== Parts/Params.lean =====
/-!
# Erdős #265 — Part L3: the parameter sequence `m_k`, `N_k = 4^{m_k}`, `M_k = 2^{m_k}`

`m_0 = 40`, `m_{k+1} = m_k + ⌊m_k/10⌋ + 1`.
* `M_k² = N_k`, `m_k ≥ 40`, `N_k ≥ 64`, `2 M_k < N_k`;
* the nesting condition (cf. KT v4 (7.17), with `D = 16`, `ε = 1/16`):
  `16/N_k² ≤ M_{k+1}/(16 N_{k+1}²)` ⇔ `8 + 3 m_{k+1} ≤ 4 m_k`, and
  `16/N_k³ ≤ M_{k+1}/(16 N_{k+1}³)` ⇔ `8 + 5 m_{k+1} ≤ 6 m_k` (true as `m_k ≥ 40`);
* consecutive blocks are separated: `2N_k + M_k + M_{k+1} < N_{k+1}`;
* radii are positive and tend to `0`;
* growth: `m_k ≥ 40 · (21/20)^k`.
-/

open Filter Topology

namespace Erdos265

theorem NN_eq_two_pow (k : ℕ) : NN k = 2 ^ (2 * mSeq k) := by
  unfold NN; rw [pow_mul]; norm_num

theorem MM_sq (k : ℕ) : MM k ^ 2 = NN k := by
  rw [NN_eq_two_pow]; unfold MM; rw [← pow_mul, mul_comm]

theorem mSeq_ge_add (k : ℕ) : k + 40 ≤ mSeq k := by
  induction k with
  | zero => simp [mSeq]
  | succ k ih => simp only [mSeq]; omega

theorem mSeq_ge (k : ℕ) : 40 ≤ mSeq k := by
  have := mSeq_ge_add k; omega

theorem NN_ge (k : ℕ) : 64 ≤ NN k := by
  unfold NN
  calc (64 : ℕ) = 4 ^ 3 := by norm_num
    _ ≤ 4 ^ mSeq k := Nat.pow_le_pow_right (by norm_num) (by have := mSeq_ge k; omega)

theorem MM_ge (k : ℕ) : 4 ≤ MM k := by
  unfold MM
  calc (4 : ℕ) = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ mSeq k := Nat.pow_le_pow_right (by norm_num) (by have := mSeq_ge k; omega)

theorem two_MM_lt (k : ℕ) : 2 * MM k < NN k := by
  rw [← MM_sq, sq]
  have := MM_ge k
  nlinarith

theorem block_gap (k : ℕ) : 2 * NN k + MM k + MM (k + 1) < NN (k + 1) := by
  have hm := mSeq_ge k
  have hs : mSeq (k + 1) = mSeq k + mSeq k / 10 + 1 := rfl
  rw [NN_eq_two_pow, NN_eq_two_pow]
  unfold MM
  have h1 : 2 ^ mSeq k ≤ 2 ^ (2 * mSeq k) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 2 ^ mSeq (k + 1) ≤ 2 ^ (2 * mSeq (k + 1) - 1) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 2 ^ (2 * mSeq k) * 2 ^ 3 ≤ 2 ^ (2 * mSeq (k + 1) - 1) := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have h4 : 2 ^ (2 * mSeq (k + 1)) = 2 ^ (2 * mSeq (k + 1) - 1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have h5 : 0 < 2 ^ (2 * mSeq k) := by positivity
  omega

theorem rad1_pos (k : ℕ) : 0 < rad1 k := by
  unfold rad1
  have : (0 : ℝ) < MM k := by exact_mod_cast (show 0 < MM k by have := MM_ge k; omega)
  have : (0 : ℝ) < NN k := by exact_mod_cast (show 0 < NN k by have := NN_ge k; omega)
  positivity

theorem rad2_pos (k : ℕ) : 0 < rad2 k := by
  unfold rad2
  have : (0 : ℝ) < MM k := by exact_mod_cast (show 0 < MM k by have := MM_ge k; omega)
  have : (0 : ℝ) < NN k := by exact_mod_cast (show 0 < NN k by have := NN_ge k; omega)
  positivity

theorem step_rad1_nat (k : ℕ) : 256 * NN (k + 1) ^ 2 ≤ MM (k + 1) * NN k ^ 2 := by
  have hm := mSeq_ge k
  have hs : mSeq (k + 1) = mSeq k + mSeq k / 10 + 1 := rfl
  rw [NN_eq_two_pow, NN_eq_two_pow]; unfold MM
  rw [show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

theorem step_rad2_nat (k : ℕ) : 256 * NN (k + 1) ^ 3 ≤ MM (k + 1) * NN k ^ 3 := by
  have hm := mSeq_ge k
  have hs : mSeq (k + 1) = mSeq k + mSeq k / 10 + 1 := rfl
  rw [NN_eq_two_pow, NN_eq_two_pow]; unfold MM
  rw [show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

theorem step_rad1 (k : ℕ) : 16 / (NN k : ℝ) ^ 2 ≤ rad1 (k + 1) := by
  unfold rad1
  have h : ((256 * NN (k + 1) ^ 2 : ℕ) : ℝ) ≤ ((MM (k + 1) * NN k ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast step_rad1_nat k
  push_cast at h
  have a : (0 : ℝ) < NN k := by exact_mod_cast (show 0 < NN k by have := NN_ge k; omega)
  have b : (0 : ℝ) < NN (k + 1) := by
    exact_mod_cast (show 0 < NN (k + 1) by have := NN_ge (k + 1); omega)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

theorem step_rad2 (k : ℕ) : 16 / (NN k : ℝ) ^ 3 ≤ rad2 (k + 1) := by
  unfold rad2
  have h : ((256 * NN (k + 1) ^ 3 : ℕ) : ℝ) ≤ ((MM (k + 1) * NN k ^ 3 : ℕ) : ℝ) := by
    exact_mod_cast step_rad2_nat k
  push_cast at h
  have a : (0 : ℝ) < NN k := by exact_mod_cast (show 0 < NN k by have := NN_ge k; omega)
  have b : (0 : ℝ) < NN (k + 1) := by
    exact_mod_cast (show 0 < NN (k + 1) by have := NN_ge (k + 1); omega)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

theorem NN_ge_succ (k : ℕ) : k + 1 ≤ NN k := by
  have h := mSeq_ge_add k
  have : mSeq k < 2 ^ mSeq k := Nat.lt_two_pow_self
  have : 2 ^ mSeq k ≤ NN k := by
    rw [NN_eq_two_pow]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

theorem MM_le_NN (k : ℕ) : MM k ≤ NN k := by
  rw [← MM_sq, sq]; exact Nat.le_mul_of_pos_left _ (by have := MM_ge k; omega)

theorem rad1_le (k : ℕ) : rad1 k ≤ 1 / ((k : ℝ) + 1) := by
  unfold rad1
  have h1 : ((k + 1 : ℕ) : ℝ) ≤ (NN k : ℝ) := by exact_mod_cast NN_ge_succ k
  have h2 : (MM k : ℝ) ≤ (NN k : ℝ) := by exact_mod_cast MM_le_NN k
  have a : (0 : ℝ) < NN k := by exact_mod_cast (show 0 < NN k by have := NN_ge k; omega)
  have hM : (0 : ℝ) ≤ MM k := by positivity
  push_cast at h1
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul h2 h1 (by positivity) a.le]

theorem rad2_le (k : ℕ) : rad2 k ≤ 1 / ((k : ℝ) + 1) := by
  have a : (1 : ℝ) ≤ NN k := by exact_mod_cast (show 1 ≤ NN k by have := NN_ge k; omega)
  have : rad2 k ≤ rad1 k := by
    unfold rad1 rad2
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    rw [pow_succ]; nlinarith [pow_pos (show (0:ℝ) < NN k by linarith) 2]
  exact this.trans (rad1_le k)

theorem tendsto_one_div_succ' : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

theorem rad1_tendsto : Tendsto rad1 atTop (𝓝 0) :=
  squeeze_zero (fun k => (rad1_pos k).le) rad1_le tendsto_one_div_succ'

theorem rad2_tendsto : Tendsto rad2 atTop (𝓝 0) :=
  squeeze_zero (fun k => (rad2_pos k).le) rad2_le tendsto_one_div_succ'

theorem mSeq_growth (k : ℕ) : (40 : ℝ) * (21 / 20 : ℝ) ^ k ≤ (mSeq k : ℝ) := by
  induction k with
  | zero => simp [mSeq]
  | succ k ih =>
    have hn : 20 * mSeq (k + 1) ≥ 21 * mSeq k := by
      simp only [mSeq]; omega
    have hr : (20 : ℝ) * (mSeq (k + 1) : ℝ) ≥ 21 * (mSeq k : ℝ) := by exact_mod_cast hn
    rw [pow_succ]
    nlinarith
end Erdos265

-- ===== Parts/BlockApprox.lean =====
/-!
# Erdős #265 — Part L2: one block approximates a whole box (cf. KT v4 Lemma 7.2, `d = 2`)

Let `N = N_k`, `M = M_k` (`M² = N`).  For `n = (n₁, n₂)` the linear part of
`s_k - blockVal k n` is `p(n) = ((n₁ + n₂/4)/N², 2(n₁ + n₂/8)/N³)`.  Given a displacement
`δ` with `|δ₁| ≤ M/(16N²)`, `|δ₂| ≤ M/(16N³)`, put `u = -N² δ₁`, `v = -N³ δ₂/2` and
`n₂ = round (8(u - v))`, `n₁ = round (2v - u)`; then `|n₁|, |n₂| ≤ 3M/4 + 1/2 ≤ M`, the rounding
error of `p(n) + δ` is `≤ (5/8)/N²` resp. `≤ (9/8)/N³`, and by Part L1 the non-linear error is
`≤ (2+2)M²/N³ ≤ 4/N²` resp. `≤ 16 M²/N⁴ ≤ 16/N³`… altogether `≤ 16/N²`, `≤ 16/N³`.
-/

open Filter Topology

namespace Erdos265

lemma block_coord1 {N : ℝ} (hN64 : 64 ≤ N) {a b : ℤ} {x y δ1 : ℝ} (hd : δ1 = -x / N ^ 2)
    (hab : (a : ℝ) ^ 2 + (b : ℝ) ^ 2 ≤ N) (haN : |(a : ℝ)| ≤ N / 8) (hbN : |(b : ℝ)| ≤ N / 8)
    (he1 : |(a : ℝ) - (y - x)| ≤ 1 / 2) (he2 : |(b : ℝ) - (8 * x - 4 * y)| ≤ 1 / 2) :
    |f1 N + f1 (2 * N) + δ1 - (f1 (N + a) + f1 (2 * N + b))| ≤ 16 / N ^ 2 := by
  have hNpos : 0 < N := by linarith
  have he1' := abs_le.mp he1
  have he2' := abs_le.mp he2
  have L1 := lin_f1 hN64 haN
  have L2 := lin_f1_two hN64 hbN
  have key : f1 N + f1 (2 * N) + δ1 - (f1 (N + a) + f1 (2 * N + b)) =
      (f1 N - f1 (N + a) - a / N ^ 2) + (f1 (2 * N) - f1 (2 * N + b) - b / (4 * N ^ 2)) +
      (((a : ℝ) - (y - x)) + ((b : ℝ) - (8 * x - 4 * y)) / 4) / N ^ 2 := by
    rw [hd]
    field_simp
    ring
  rw [key]
  have hr : |(((a : ℝ) - (y - x)) + ((b : ℝ) - (8 * x - 4 * y)) / 4) / N ^ 2|
      ≤ (5 / 8) / N ^ 2 := by
    rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < N ^ 2)]
    gcongr
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hsum : 2 * (a : ℝ) ^ 2 / N ^ 3 + 2 * (b : ℝ) ^ 2 / N ^ 3 + (5 / 8) / N ^ 2
      ≤ 16 / N ^ 2 := by
    have e1 : 2 * (a : ℝ) ^ 2 / N ^ 3 + 2 * (b : ℝ) ^ 2 / N ^ 3 + (5 / 8) / N ^ 2
        = (2 * (a : ℝ) ^ 2 + 2 * (b : ℝ) ^ 2 + 5 / 8 * N) / N ^ 3 := by
      field_simp
    have e2 : (16 : ℝ) / N ^ 2 = 16 * N / N ^ 3 := by field_simp
    rw [e1, e2]
    gcongr
    linarith
  calc _ ≤ |f1 N - f1 (N + a) - a / N ^ 2| + |f1 (2 * N) - f1 (2 * N + b) - b / (4 * N ^ 2)|
        + |(((a : ℝ) - (y - x)) + ((b : ℝ) - (8 * x - 4 * y)) / 4) / N ^ 2| :=
        abs_add_three _ _ _
    _ ≤ _ := by linarith

lemma block_coord2 {N : ℝ} (hN64 : 64 ≤ N) {a b : ℤ} {x y δ2 : ℝ} (hd : δ2 = -y / N ^ 3)
    (hab : (a : ℝ) ^ 2 + (b : ℝ) ^ 2 ≤ N) (haN : |(a : ℝ)| ≤ N / 8) (hbN : |(b : ℝ)| ≤ N / 8)
    (he1 : |(a : ℝ) - (y - x)| ≤ 1 / 2) (he2 : |(b : ℝ) - (8 * x - 4 * y)| ≤ 1 / 2) :
    |f2 N + f2 (2 * N) + δ2 - (f2 (N + a) + f2 (2 * N + b))| ≤ 16 / N ^ 3 := by
  have hNpos : 0 < N := by linarith
  have he1' := abs_le.mp he1
  have he2' := abs_le.mp he2
  have L1 := lin_f2 hN64 haN
  have L2 := lin_f2_two hN64 hbN
  have key : f2 N + f2 (2 * N) + δ2 - (f2 (N + a) + f2 (2 * N + b)) =
      (f2 N - f2 (N + a) - 2 * a / N ^ 3) + (f2 (2 * N) - f2 (2 * N + b) - b / (4 * N ^ 3)) +
      (2 * ((a : ℝ) - (y - x)) + ((b : ℝ) - (8 * x - 4 * y)) / 4) / N ^ 3 := by
    rw [hd]
    field_simp
    ring
  rw [key]
  have hr : |(2 * ((a : ℝ) - (y - x)) + ((b : ℝ) - (8 * x - 4 * y)) / 4) / N ^ 3|
      ≤ (9 / 8) / N ^ 3 := by
    rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < N ^ 3)]
    gcongr
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hsum : 8 * (a : ℝ) ^ 2 / N ^ 4 + 8 * (b : ℝ) ^ 2 / N ^ 4 + (9 / 8) / N ^ 3
      ≤ 16 / N ^ 3 := by
    have e1 : 8 * (a : ℝ) ^ 2 / N ^ 4 + 8 * (b : ℝ) ^ 2 / N ^ 4 + (9 / 8) / N ^ 3
        = (8 * (a : ℝ) ^ 2 + 8 * (b : ℝ) ^ 2 + 9 / 8 * N) / N ^ 4 := by
      field_simp
    have e2 : (16 : ℝ) / N ^ 3 = 16 * N / N ^ 4 := by field_simp
    rw [e1, e2]
    gcongr
    linarith
  calc _ ≤ |f2 N - f2 (N + a) - 2 * a / N ^ 3|
        + |f2 (2 * N) - f2 (2 * N + b) - b / (4 * N ^ 3)|
        + |(2 * ((a : ℝ) - (y - x)) + ((b : ℝ) - (8 * x - 4 * y)) / 4) / N ^ 3| :=
        abs_add_three _ _ _
    _ ≤ _ := by linarith

theorem block_approx (k : ℕ) (δ : ℝ × ℝ) (h1 : |δ.1| ≤ rad1 k) (h2 : |δ.2| ≤ rad2 k) :
    ∃ c : ℤ × ℤ, Adm k c ∧
      |(center k).1 + δ.1 - (blockVal k c).1| ≤ 16 / (NN k : ℝ) ^ 2 ∧
      |(center k).2 + δ.2 - (blockVal k c).2| ≤ 16 / (NN k : ℝ) ^ 3 := by
  obtain ⟨δ1, δ2⟩ := δ
  simp only at h1 h2 ⊢
  set N : ℝ := (NN k : ℝ) with hNdef
  set M : ℝ := (MM k : ℝ) with hMdef
  have hMN : M ^ 2 = N := by
    simp only [hNdef, hMdef]; exact_mod_cast MM_sq k
  have hN64 : (64 : ℝ) ≤ N := by simp only [hNdef]; exact_mod_cast NN_ge k
  have hM0 : 0 ≤ M := by positivity
  have hM8 : 8 ≤ M := by nlinarith
  have hNpos : 0 < N := by linarith
  have hr1 : rad1 k = M / (16 * N ^ 2) := rfl
  have hr2 : rad2 k = M / (16 * N ^ 3) := rfl
  set x : ℝ := -(N ^ 2 * δ1) with hx
  set y : ℝ := -(N ^ 3 * δ2) with hy
  have hxb : |x| ≤ M / 16 := by
    rw [hx, abs_neg, abs_mul, abs_of_pos (by positivity : (0:ℝ) < N ^ 2)]
    rw [hr1] at h1
    calc N ^ 2 * |δ1| ≤ N ^ 2 * (M / (16 * N ^ 2)) := by gcongr
      _ = M / 16 := by field_simp
  have hyb : |y| ≤ M / 16 := by
    rw [hy, abs_neg, abs_mul, abs_of_pos (by positivity : (0:ℝ) < N ^ 3)]
    rw [hr2] at h2
    calc N ^ 3 * |δ2| ≤ N ^ 3 * (M / (16 * N ^ 3)) := by gcongr
      _ = M / 16 := by field_simp
  set a : ℤ := round (y - x) with ha
  set b : ℤ := round (8 * x - 4 * y) with hb
  have he1 : |(a : ℝ) - (y - x)| ≤ 1 / 2 := by
    rw [abs_sub_comm]; exact abs_sub_round _
  have he2 : |(b : ℝ) - (8 * x - 4 * y)| ≤ 1 / 2 := by
    rw [abs_sub_comm]; exact abs_sub_round _
  have hx' := abs_le.mp hxb
  have hy' := abs_le.mp hyb
  have he1' := abs_le.mp he1
  have he2' := abs_le.mp he2
  have haM : |(a : ℝ)| ≤ M / 4 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hbM : |(b : ℝ)| ≤ 7 * M / 8 := abs_le.mpr ⟨by linarith, by linarith⟩
  have ha2 : (a : ℝ) ^ 2 ≤ (M / 4) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) haM 2
  have hb2 : (b : ℝ) ^ 2 ≤ (7 * M / 8) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hbM 2
  have hab : (a : ℝ) ^ 2 + (b : ℝ) ^ 2 ≤ N := by nlinarith
  have haN : |(a : ℝ)| ≤ N / 8 := by nlinarith
  have hbN : |(b : ℝ)| ≤ N / 8 := by nlinarith
  refine ⟨(a, b), ⟨?_, ?_⟩, ?_, ?_⟩
  · have : (|a| : ℝ) ≤ ((MM k : ℤ) : ℝ) := by
      push_cast; rw [← hMdef]; linarith
    exact_mod_cast this
  · have : (|b| : ℝ) ≤ ((MM k : ℤ) : ℝ) := by
      push_cast; rw [← hMdef]; linarith
    exact_mod_cast this
  · have hd : δ1 = -x / N ^ 2 := by rw [hx]; field_simp
    have := block_coord1 hN64 hd hab haN hbN he1 he2
    simpa [center, blockVal, ← hNdef] using this
  · have hd : δ2 = -y / N ^ 3 := by rw [hy]; field_simp
    have := block_coord2 hN64 hd hab haN hbN he1 he2
    simpa [center, blockVal, ← hNdef] using this

end Erdos265

-- ===== Parts/NestedBoxes.lean =====
/-!
# Erdős #265 — Part L4: nested boxes (abstract successive approximation)

Cf. the end of the proof of Theorem 2.8 in KT v4 §7.  Choose `c k` recursively so that the
remainder `ρ_n = x - ∑_{k<n} G k (c k) - ∑_{k≥n} s k` lies in the box `R_n = [-r1 n, r1 n] ×
[-r2 n, r2 n]`: at step `n` apply `hstep` to `δ = ρ_n`.  Since `r_n → 0` and the tails of
`∑ s` tend to `0`, the partial sums converge to `x`; nonnegativity upgrades this to `HasSum`.
-/

open Filter Topology

namespace Erdos265

theorem nested_boxes {ι : Type*} (G : ℕ → ι → ℝ × ℝ) (adm : ℕ → ι → Prop)
    (s : ℕ → ℝ × ℝ) (r1 r2 : ℕ → ℝ)
    (hs1 : Summable (fun k ↦ (s k).1)) (hs2 : Summable (fun k ↦ (s k).2))
    (hr1 : Tendsto r1 atTop (𝓝 0)) (hr2 : Tendsto r2 atTop (𝓝 0))
    (hG : ∀ k i, adm k i → 0 ≤ (G k i).1 ∧ 0 ≤ (G k i).2)
    (hstep : ∀ k (δ : ℝ × ℝ), |δ.1| ≤ r1 k → |δ.2| ≤ r2 k →
      ∃ i, adm k i ∧ |(s k).1 + δ.1 - (G k i).1| ≤ r1 (k + 1) ∧
        |(s k).2 + δ.2 - (G k i).2| ≤ r2 (k + 1))
    (x : ℝ × ℝ) (hx1 : |x.1 - ∑' k, (s k).1| ≤ r1 0) (hx2 : |x.2 - ∑' k, (s k).2| ≤ r2 0) :
    ∃ c : ℕ → ι, (∀ k, adm k (c k)) ∧ HasSum (fun k ↦ (G k (c k)).1) x.1 ∧
      HasSum (fun k ↦ (G k (c k)).2) x.2 := by
  classical
  set ρ0 : ℝ × ℝ := (x.1 - ∑' k, (s k).1, x.2 - ∑' k, (s k).2) with hρ0
  obtain ⟨i0, -⟩ := hstep 0 ρ0 hx1 hx2
  let g : ℕ → ℝ × ℝ → ι := fun k δ =>
    if h : |δ.1| ≤ r1 k ∧ |δ.2| ≤ r2 k then Classical.choose (hstep k δ h.1 h.2) else i0
  have hg : ∀ k (δ : ℝ × ℝ), |δ.1| ≤ r1 k ∧ |δ.2| ≤ r2 k →
      adm k (g k δ) ∧ |(s k).1 + δ.1 - (G k (g k δ)).1| ≤ r1 (k + 1) ∧
        |(s k).2 + δ.2 - (G k (g k δ)).2| ≤ r2 (k + 1) := by
    intro k δ h
    simp only [g, h, and_self, dite_true]
    exact Classical.choose_spec (hstep k δ h.1 h.2)
  let ρ : ℕ → ℝ × ℝ := fun n =>
    Nat.rec (motive := fun _ => ℝ × ℝ) ρ0 (fun k δ => s k + δ - G k (g k δ)) n
  have hρs : ∀ n, ρ (n + 1) = s n + ρ n - G n (g n (ρ n)) := fun n => rfl
  have box : ∀ n, |(ρ n).1| ≤ r1 n ∧ |(ρ n).2| ≤ r2 n := by
    intro n
    induction n with
    | zero => exact ⟨hx1, hx2⟩
    | succ n ih =>
      obtain ⟨-, h1, h2⟩ := hg n (ρ n) ih
      rw [hρs]
      simp only [Prod.fst_sub, Prod.fst_add, Prod.snd_sub, Prod.snd_add]
      exact ⟨h1, h2⟩
  have tele : ∀ n, (∑ k ∈ Finset.range n, (G k (g k (ρ k))).1 =
        ∑ k ∈ Finset.range n, (s k).1 + ρ0.1 - (ρ n).1) ∧
      (∑ k ∈ Finset.range n, (G k (g k (ρ k))).2 =
        ∑ k ∈ Finset.range n, (s k).2 + ρ0.2 - (ρ n).2) := by
    intro n
    induction n with
    | zero =>
      have h0 : ρ 0 = ρ0 := rfl
      simp [h0]
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, ih.1, ih.2, hρs]
      simp only [Prod.fst_sub, Prod.fst_add, Prod.snd_sub, Prod.snd_add]
      constructor <;> ring
  have hρ1 : Tendsto (fun n => (ρ n).1) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => by rw [Real.norm_eq_abs]; exact (box n).1) hr1
  have hρ2 : Tendsto (fun n => (ρ n).2) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => by rw [Real.norm_eq_abs]; exact (box n).2) hr2
  refine ⟨fun k => g k (ρ k), fun k => (hg k (ρ k) (box k)).1, ?_, ?_⟩
  · rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => (hG k _ (hg k (ρ k) (box k)).1).1)]
    have hlim := (hs1.hasSum.tendsto_sum_nat.add_const ρ0.1).sub hρ1
    have hx : ∑' k, (s k).1 + ρ0.1 - 0 = x.1 := by simp [hρ0]
    rw [hx] at hlim
    exact hlim.congr (fun n => (tele n).1.symm)
  · rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => (hG k _ (hg k (ρ k) (box k)).1).2)]
    have hlim := (hs2.hasSum.tendsto_sum_nat.add_const ρ0.2).sub hρ2
    have hx : ∑' k, (s k).2 + ρ0.2 - 0 = x.2 := by simp [hρ0]
    rw [hx] at hlim
    exact hlim.congr (fun n => (tele n).2.symm)

end Erdos265

-- ===== Parts/SeqAssembly.lean =====
/-!
# Erdős #265 — Part L5: from admissible block offsets to an admissible sequence

* block values are nonnegative and the centres are summable (`s_k = O(1/N_k)`);
* `seqOf c` is strictly increasing with `seqOf c 0 ≥ 2` (Part L3: `2M_k < N_k`,
  `2N_k + M_k + M_{k+1} < N_{k+1}`);
* `∑ₙ 1/aₙ = ∑_k (blockVal k (c k)).1` and `∑ₙ 1/(aₙ(aₙ-1)) = ∑_k (blockVal k (c k)).2`
  (split `ℕ` into even and odd indices, `HasSum.even_add_odd`-style), and
  `1/(aₙ - 1) = 1/aₙ + 1/(aₙ(aₙ-1))`; so rational `x₁, x₂` give rational sums `x₁`,
  `x₁ + x₂`.
-/

open Filter Topology

namespace Erdos265

private lemma f_nonneg {x : ℝ} (hx : 1 ≤ x) : 0 ≤ f1 x ∧ 0 ≤ f2 x := by
  unfold f1 f2
  exact ⟨div_nonneg zero_le_one (by linarith),
    div_nonneg zero_le_one (mul_nonneg (by linarith) (by linarith))⟩

private lemma f1_le_geom {x : ℝ} {k : ℕ} (hx : (4 : ℝ) ^ k ≤ x) : f1 x ≤ (1 / 4 : ℝ) ^ k := by
  unfold f1
  rw [one_div_pow]
  exact one_div_le_one_div_of_le (by positivity) hx

private lemma f2_le_f1 {x : ℝ} (hx : 2 ≤ x) : f2 x ≤ f1 x := by
  unfold f1 f2
  apply one_div_le_one_div_of_le (by linarith)
  nlinarith

private lemma adm_int {k : ℕ} {c : ℤ × ℤ} (hc : Adm k c) :
    -(MM k : ℤ) ≤ c.1 ∧ c.1 ≤ MM k ∧ -(MM k : ℤ) ≤ c.2 ∧ c.2 ≤ MM k ∧
    2 * (MM k : ℤ) < NN k ∧ (64 : ℤ) ≤ NN k := by
  obtain ⟨h1, h2⟩ := hc
  rw [abs_le] at h1 h2
  have h3 := two_MM_lt k
  have h4 := NN_ge k
  exact ⟨h1.1, h1.2, h2.1, h2.2, by exact_mod_cast h3, by exact_mod_cast h4⟩

theorem blockVal_nonneg {k : ℕ} {c : ℤ × ℤ} (hc : Adm k c) :
    0 ≤ (blockVal k c).1 ∧ 0 ≤ (blockVal k c).2 := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := adm_int hc
  have e1 : (1 : ℝ) ≤ (NN k : ℝ) + (c.1 : ℝ) := by
    have : (1 : ℤ) ≤ (NN k : ℤ) + c.1 := by omega
    exact_mod_cast this
  have e2 : (1 : ℝ) ≤ 2 * (NN k : ℝ) + (c.2 : ℝ) := by
    have : (1 : ℤ) ≤ 2 * (NN k : ℤ) + c.2 := by omega
    exact_mod_cast this
  obtain ⟨p1, p2⟩ := f_nonneg e1
  obtain ⟨q1, q2⟩ := f_nonneg e2
  exact ⟨add_nonneg p1 q1, add_nonneg p2 q2⟩

private lemma mSeq_ge_self (k : ℕ) : k ≤ mSeq k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ n ih => simp only [mSeq]; omega

private lemma NN_ge_pow (k : ℕ) : (4 : ℝ) ^ k ≤ (NN k : ℝ) := by
  have : 4 ^ k ≤ NN k := Nat.pow_le_pow_right (by norm_num) (mSeq_ge_self k)
  exact_mod_cast this

theorem center_summable :
    Summable (fun k ↦ (center k).1) ∧ Summable (fun k ↦ (center k).2) := by
  have hg : Summable (fun k : ℕ ↦ 2 * (1 / 4 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 2
  have hN : ∀ k, (4 : ℝ) ^ k ≤ (NN k : ℝ) := NN_ge_pow
  have hN2 : ∀ k, (4 : ℝ) ^ k ≤ 2 * (NN k : ℝ) := fun k ↦ by
    have := hN k; have : (0 : ℝ) ≤ NN k := Nat.cast_nonneg _; linarith
  have h64 : ∀ k, (64 : ℝ) ≤ (NN k : ℝ) := fun k ↦ by exact_mod_cast NN_ge k
  have c1 : ∀ k, (center k).1 = f1 (NN k : ℝ) + f1 (2 * (NN k : ℝ)) := fun k ↦ by
    simp [center, blockVal]
  have c2 : ∀ k, (center k).2 = f2 (NN k : ℝ) + f2 (2 * (NN k : ℝ)) := fun k ↦ by
    simp [center, blockVal]
  have b1 : ∀ k, (center k).1 ≤ 2 * (1 / 4 : ℝ) ^ k := fun k ↦ by
    rw [c1]; have := f1_le_geom (hN k); have := f1_le_geom (hN2 k); linarith
  have b2 : ∀ k, (center k).2 ≤ (center k).1 := fun k ↦ by
    rw [c1, c2]
    have := h64 k
    have := f2_le_f1 (x := (NN k : ℝ)) (by linarith)
    have := f2_le_f1 (x := 2 * (NN k : ℝ)) (by linarith)
    linarith
  have n1 : ∀ k, 0 ≤ (center k).1 ∧ 0 ≤ (center k).2 := fun k ↦
    blockVal_nonneg (k := k) (c := (0, 0)) ⟨by simp, by simp⟩
  have s1 : Summable (fun k ↦ (center k).1) :=
    Summable.of_nonneg_of_le (fun k ↦ (n1 k).1) b1 hg
  exact ⟨s1, Summable.of_nonneg_of_le (fun k ↦ (n1 k).2) b2 s1⟩

private lemma seqOf_even (c : ℕ → ℤ × ℤ) (k : ℕ) :
    seqOf c (2 * k) = ((NN k : ℤ) + (c k).1).toNat := by
  have h1 : (2 * k) % 2 = 0 := by omega
  have h2 : (2 * k) / 2 = k := by omega
  simp [seqOf, h1, h2]

private lemma seqOf_odd (c : ℕ → ℤ × ℤ) (k : ℕ) :
    seqOf c (2 * k + 1) = (2 * (NN k : ℤ) + (c k).2).toNat := by
  have h1 : (2 * k + 1) % 2 = 1 := by omega
  have h2 : (2 * k + 1) / 2 = k := by omega
  simp [seqOf, h1, h2]

private lemma seqOf_even_int {c : ℕ → ℤ × ℤ} (hc : ∀ k, Adm k (c k)) (k : ℕ) :
    ((seqOf c (2 * k) : ℕ) : ℤ) = (NN k : ℤ) + (c k).1 := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := adm_int (hc k)
  rw [seqOf_even, Int.toNat_of_nonneg (by omega)]

private lemma seqOf_odd_int {c : ℕ → ℤ × ℤ} (hc : ∀ k, Adm k (c k)) (k : ℕ) :
    ((seqOf c (2 * k + 1) : ℕ) : ℤ) = 2 * (NN k : ℤ) + (c k).2 := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := adm_int (hc k)
  rw [seqOf_odd, Int.toNat_of_nonneg (by omega)]

private lemma seqOf_even_real {c : ℕ → ℤ × ℤ} (hc : ∀ k, Adm k (c k)) (k : ℕ) :
    ((seqOf c (2 * k) : ℕ) : ℝ) = (NN k : ℝ) + ((c k).1 : ℝ) := by
  have h := seqOf_even_int hc k
  have : (((seqOf c (2 * k) : ℕ) : ℤ) : ℝ) = (((NN k : ℤ) + (c k).1 : ℤ) : ℝ) := by rw [h]
  push_cast at this
  exact this

private lemma seqOf_odd_real {c : ℕ → ℤ × ℤ} (hc : ∀ k, Adm k (c k)) (k : ℕ) :
    ((seqOf c (2 * k + 1) : ℕ) : ℝ) = 2 * (NN k : ℝ) + ((c k).2 : ℝ) := by
  have h := seqOf_odd_int hc k
  have : (((seqOf c (2 * k + 1) : ℕ) : ℤ) : ℝ) = ((2 * (NN k : ℤ) + (c k).2 : ℤ) : ℝ) := by
    rw [h]
  push_cast at this
  exact this

private lemma hasSum_of_pairs {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) {x : ℝ}
    (h : HasSum (fun k ↦ f (2 * k) + f (2 * k + 1)) x) : HasSum f x := by
  have se : Summable (fun k ↦ f (2 * k)) :=
    Summable.of_nonneg_of_le (fun k ↦ hf _) (fun k ↦ le_add_of_nonneg_right (hf _)) h.summable
  have so : Summable (fun k ↦ f (2 * k + 1)) :=
    Summable.of_nonneg_of_le (fun k ↦ hf _) (fun k ↦ le_add_of_nonneg_left (hf _)) h.summable
  have hx := h.unique (se.hasSum.add so.hasSum)
  rw [hx]
  exact se.hasSum.even_add_odd so.hasSum

theorem isRationalPair_of_blocks {c : ℕ → ℤ × ℤ} (hc : ∀ k, Adm k (c k)) {x1 x2 : ℚ}
    (h1 : HasSum (fun k ↦ (blockVal k (c k)).1) (x1 : ℝ))
    (h2 : HasSum (fun k ↦ (blockVal k (c k)).2) (x2 : ℝ)) :
    IsRationalPair (seqOf c) := by
  have ge2 : ∀ n, 2 ≤ seqOf c n := by
    intro n
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
    · have := seqOf_even_int hc k
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := adm_int (hc k)
      omega
    · have := seqOf_odd_int hc k
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := adm_int (hc k)
      omega
  have mono : StrictMono (seqOf c) := by
    refine strictMono_nat_of_lt_succ fun n ↦ ?_
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
    · have e1 := seqOf_even_int hc k
      have e2 := seqOf_odd_int hc k
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := adm_int (hc k)
      omega
    · have e1 := seqOf_odd_int hc k
      have e2 := seqOf_even_int hc (k + 1)
      have e : 2 * k + 1 + 1 = 2 * (k + 1) := by ring
      rw [e]
      have g := block_gap k
      have g' : 2 * (NN k : ℤ) + MM k + MM (k + 1) < NN (k + 1) := by exact_mod_cast g
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := adm_int (hc k)
      obtain ⟨b1, b2, b3, b4, b5, b6⟩ := adm_int (hc (k + 1))
      omega
  have ge2r : ∀ n, (2 : ℝ) ≤ (seqOf c n : ℝ) := fun n ↦ by exact_mod_cast ge2 n
  set f : ℕ → ℝ := fun n ↦ 1 / (seqOf c n : ℝ) with hfdef
  set g : ℕ → ℝ := fun n ↦ 1 / ((seqOf c n : ℝ) * ((seqOf c n : ℝ) - 1)) with hgdef
  have fn : ∀ n, 0 ≤ f n := fun n ↦ (f_nonneg (x := (seqOf c n : ℝ)) (by linarith [ge2r n])).1
  have gn : ∀ n, 0 ≤ g n := fun n ↦ (f_nonneg (x := (seqOf c n : ℝ)) (by linarith [ge2r n])).2
  have hf : HasSum f (x1 : ℝ) := by
    apply hasSum_of_pairs fn
    convert h1 using 1
    funext k
    simp only [hfdef, blockVal, f1, seqOf_even_real hc, seqOf_odd_real hc]
  have hg : HasSum g (x2 : ℝ) := by
    apply hasSum_of_pairs gn
    convert h2 using 1
    funext k
    simp only [hgdef, blockVal, f2, seqOf_even_real hc, seqOf_odd_real hc]
  have hs : HasSum (fun n : ℕ ↦ (1 : ℝ) / ((seqOf c n : ℝ) - 1)) ((x1 : ℝ) + x2) := by
    convert hf.add hg using 1
    funext n
    have h2n := ge2r n
    have hne : (seqOf c n : ℝ) ≠ 0 := by linarith
    have hne' : (seqOf c n : ℝ) - 1 ≠ 0 := by linarith
    simp only [hfdef, hgdef]
    field_simp
    ring
  refine ⟨mono, ge2 0, hf.summable, hs.summable, ⟨x1, hf.tsum_eq⟩, ⟨x1 + x2, ?_⟩⟩
  rw [hs.tsum_eq]
  push_cast
  ring

end Erdos265

-- ===== Parts/DoubleExp.lean =====
/-!
# Erdős #265 — Part L6: doubly exponential growth of the constructed sequence

For `n = 2k + j`: `aₙ ≥ N_k - M_k ≥ N_k/2 = 4^{m_k}/2`, and
`m_k ≥ 40 (21/20)^k ≥ 40 (21/20)^{(n-1)/2}`.  Since `√(21/20) > 51/50`,
`log aₙ / (51/50)ⁿ → ∞`, i.e. `aₙ^{1/(51/50)ⁿ} → ∞`.

(We use the slightly weaker, cleaner bound `aₙ ≥ M_k = 2^{m_k}`.)
-/

open Filter Topology

namespace Erdos265

theorem seqOf_ge_MM {c : ℕ → ℤ × ℤ} (hc : ∀ k, Adm k (c k)) (n : ℕ) :
    MM (n / 2) ≤ seqOf c n := by
  have h4 := MM_ge (n / 2)
  have hsq := MM_sq (n / 2)
  obtain ⟨h1, h2⟩ := hc (n / 2)
  have hsqZ : ((NN (n / 2) : ℕ) : ℤ) = (MM (n / 2) : ℤ) ^ 2 := by exact_mod_cast hsq.symm
  have h4Z : (4 : ℤ) ≤ (MM (n / 2) : ℤ) := by exact_mod_cast h4
  have a1 := abs_le.mp h1
  have a2 := abs_le.mp h2
  have e1 : (MM (n / 2) : ℤ) ≤ (NN (n / 2) : ℤ) + (c (n / 2)).1 := by nlinarith
  have e2 : (MM (n / 2) : ℤ) ≤ 2 * (NN (n / 2) : ℤ) + (c (n / 2)).2 := by nlinarith
  unfold seqOf
  split_ifs <;> omega

theorem seqOf_double_exp {c : ℕ → ℤ × ℤ} (hc : ∀ k, Adm k (c k)) :
    Tendsto (fun n : ℕ ↦ (seqOf c n : ℝ) ^ ((1 : ℝ) / (51 / 50 : ℝ) ^ n)) atTop atTop := by
  have key : ∀ n : ℕ, (2 : ℝ) ^ ((40 / (51 / 50 : ℝ)) * ((21 / 20 : ℝ) / (51 / 50) ^ 2) ^ (n / 2))
      ≤ (seqOf c n : ℝ) ^ ((1 : ℝ) / (51 / 50 : ℝ) ^ n) := by
    intro n
    have hA : (2 : ℝ) ^ (mSeq (n / 2)) ≤ (seqOf c n : ℝ) := by
      have := seqOf_ge_MM hc n
      unfold MM at this
      exact_mod_cast this
    have hm := mSeq_growth (n / 2)
    have hpos : 0 < (51 / 50 : ℝ) ^ n := by positivity
    have hn : (51 / 50 : ℝ) ^ n ≤ (51 / 50 : ℝ) ^ (2 * (n / 2) + 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hE : (40 / (51 / 50 : ℝ)) * ((21 / 20 : ℝ) / (51 / 50) ^ 2) ^ (n / 2)
        ≤ (mSeq (n / 2) : ℝ) / (51 / 50 : ℝ) ^ n := by
      rw [le_div_iff₀ hpos]
      calc (40 / (51 / 50 : ℝ)) * ((21 / 20 : ℝ) / (51 / 50) ^ 2) ^ (n / 2) * (51 / 50 : ℝ) ^ n
          ≤ (40 / (51 / 50 : ℝ)) * ((21 / 20 : ℝ) / (51 / 50) ^ 2) ^ (n / 2)
              * (51 / 50 : ℝ) ^ (2 * (n / 2) + 1) :=
            mul_le_mul_of_nonneg_left hn (by positivity)
        _ = 40 * (21 / 20 : ℝ) ^ (n / 2) := by
            rw [div_pow, pow_succ (51 / 50 : ℝ) (2 * (n / 2)), pow_mul]
            field_simp
        _ ≤ (mSeq (n / 2) : ℝ) := hm
    generalize hR : (51 / 50 : ℝ) ^ n = R at hE hpos ⊢
    generalize hK : (40 / (51 / 50 : ℝ)) * ((21 / 20 : ℝ) / (51 / 50) ^ 2) ^ (n / 2) = K at hE ⊢
    calc (2 : ℝ) ^ K ≤ (2 : ℝ) ^ ((mSeq (n / 2) : ℝ) / R) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hE
      _ = ((2 : ℝ) ^ (mSeq (n / 2))) ^ ((1 : ℝ) / R) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_one_div]
      _ ≤ (seqOf c n : ℝ) ^ ((1 : ℝ) / R) :=
          Real.rpow_le_rpow (by positivity) hA (by positivity)
  refine tendsto_atTop_mono key ?_
  have h1 : Tendsto (fun n : ℕ ↦ ((21 / 20 : ℝ) / (51 / 50) ^ 2) ^ (n / 2)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).comp (Nat.tendsto_div_const_atTop two_ne_zero)
  have h2 := h1.const_mul_atTop (show (0 : ℝ) < 40 / (51 / 50) by norm_num)
  exact (tendsto_rpow_atTop_of_base_gt_one 2 (by norm_num)).comp h2

end Erdos265

-- ===== Parts/QuadLimit.lean =====
/-!
# Erdős #265 — Part U4: quadratic recurrences have a binary-logarithmic limit

Pure real analysis.  If `H n ≥ 1` and eventually `H (n+1) ≤ K H n²`
(`K > 0`), then `(log H n + log K') / 2ⁿ` (`K' = max K 1`) is eventually antitone and bounded
below by `0`, so `log H n / 2ⁿ` converges to some `ℓ ≥ 0`.
-/

open Filter Topology

namespace Erdos265

theorem quad_limit {H : ℕ → ℝ} (h1 : ∀ n, 1 ≤ H n) {K : ℝ} (hK : 0 < K)
    (hrec : ∀ᶠ n in atTop, H (n + 1) ≤ K * H n ^ 2) :
    ∃ ℓ : ℝ, 0 ≤ ℓ ∧ Tendsto (logRatio H) atTop (𝓝 ℓ) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hrec
  set C : ℝ := Real.log (max K 1) with hCdef
  have hC : 0 ≤ C := Real.log_nonneg (le_max_right _ _)
  have hlogK : Real.log K ≤ C := Real.log_le_log hK (le_max_left _ _)
  have hHpos : ∀ n, 0 < H n := fun n => lt_of_lt_of_le one_pos (h1 n)
  have hL0 : ∀ n, 0 ≤ Real.log (H n) := fun n => Real.log_nonneg (h1 n)
  set b : ℕ → ℝ := fun n => (Real.log (H n) + C) / (2 : ℝ) ^ n with hbdef
  have hstep : ∀ n, N ≤ n → Real.log (H (n + 1)) ≤ C + 2 * Real.log (H n) := by
    intro n hn
    have h := hN n hn
    have hpos2 : 0 < K * H n ^ 2 := by have := hHpos n; positivity
    calc Real.log (H (n + 1)) ≤ Real.log (K * H n ^ 2) := Real.log_le_log (hHpos _) h
      _ = Real.log K + 2 * Real.log (H n) := by
          rw [Real.log_mul hK.ne' (by have := hHpos n; positivity), Real.log_pow]
          push_cast; ring
      _ ≤ C + 2 * Real.log (H n) := by linarith
  set g : ℕ → ℝ := fun k => b (k + N) with hgdef
  have hanti : Antitone g := by
    refine antitone_nat_of_succ_le (fun k => ?_)
    simp only [hgdef, hbdef]
    have hs := hstep (k + N) (by omega)
    rw [show k + 1 + N = (k + N) + 1 by omega, pow_succ]
    have hp : (0 : ℝ) < 2 ^ (k + N) := by positivity
    rw [div_le_div_iff₀ (by positivity) hp]
    have : (Real.log (H (k + N + 1)) + C) ≤ 2 * (Real.log (H (k + N)) + C) := by linarith
    nlinarith
  have hg0 : ∀ k, 0 ≤ g k := fun k => by
    simp only [hgdef, hbdef]
    have := hL0 (k + N)
    positivity
  have hbdd : BddBelow (Set.range g) := ⟨0, by rintro _ ⟨k, rfl⟩; exact hg0 k⟩
  have hlim := tendsto_atTop_ciInf hanti hbdd
  refine ⟨⨅ i, g i, le_ciInf hg0, ?_⟩
  have hb : Tendsto b atTop (𝓝 (⨅ i, g i)) := (tendsto_add_atTop_iff_nat N).1 hlim
  have hc : Tendsto (fun n : ℕ => C / (2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have := hb.sub hc
  rw [sub_zero] at this
  refine this.congr (fun n => ?_)
  simp only [hbdef, logRatio]
  ring

end Erdos265

-- ===== Parts/ResidualLower.lean =====
/-!
# Erdős #265 — Part U6: the second residual is a positive rational gap

`Eres n = T/(1-T) - V` with `T = T n < 1` (eventually).
* Positivity: with `x_k = 1/a_k`, `1/(a_k-1) = g(x_k)`, `g x = x/(1-x)`; `g` is strictly
  superadditive on `[0,1)` (`g(x+y) - g x - g y = xy(2-x-y)/((1-x)(1-y)(1-x-y)) > 0`), so
  `g(∑ x_k) > ∑ g(x_k)` as soon as the tail has two positive terms (it has infinitely many).
  (Formally: `x_k/(1-x_k) ≤ x_k/(1-S)` termwise, strictly for the first term.)
* Denominator: `T/(1-T) = r/(bP - r)` with `r = bP·T ∈ ℤ`, and `V = s/(d Ps)`, so
  `Eres n ∈ (1/((bP - r) d Ps)) ℤ`, hence `1 ≤ b d P_n² Eres n`.
-/

open Filter Topology

namespace Erdos265

variable {a : ℕ → ℕ}

lemma recip_pos' (ha : IsRationalPair a) (m : ℕ) : 0 < recip a m := by
  have h : (2 : ℝ) ≤ a m := by exact_mod_cast two_le_of ha m
  unfold recip
  exact div_pos one_pos (by linarith)

lemma recipS_eq_recip (ha : IsRationalPair a) (m : ℕ) :
    recipS a m = recip a m / (1 - recip a m) := by
  have h : (2 : ℝ) ≤ a m := by exact_mod_cast two_le_of ha m
  have h0 : (a m : ℝ) ≠ 0 := by intro h'; linarith
  have h1 : (a m : ℝ) - 1 ≠ 0 := by intro h'; linarith
  unfold recipS recip
  rw [one_sub_div h0, div_div_div_cancel_right₀ h0]

theorem Eres_pos_of (ha : IsRationalPair a) {n : ℕ} (hT : T a n < 1) : 0 < Eres a n := by
  have hSpos : 0 < T a n := T_pos ha n
  have h1S : 0 < 1 - T a n := by linarith
  have hsum : Summable (fun k => recip a (k + n)) :=
    (summable_nat_add_iff n).2 (summable_recip ha)
  have hsumS : Summable (fun k => recipS a (k + n)) :=
    (summable_nat_add_iff n).2 (summable_recipS ha)
  have hTdef : T a n = ∑' k, recip a (k + n) := rfl
  have hVdef : V a n = ∑' k, recipS a (k + n) := rfl
  have hle : ∀ k, recip a (k + n) ≤ T a n := fun k => by
    rw [hTdef]
    exact hsum.le_tsum k (fun j _ => (recip_pos' ha _).le)
  have hlt0 : recip a n < T a n := by
    have := tail_eq_add_tail_succ (summable_recip ha) n
    have hp := T_pos ha (n + 1)
    unfold T
    unfold T at hp
    linarith
  have hpt : ∀ k, recipS a (k + n) ≤ recip a (k + n) / (1 - T a n) := fun k => by
    rw [recipS_eq_recip ha]
    exact div_le_div_of_nonneg_left (recip_pos' ha _).le h1S (by linarith [hle k])
  have hpt0 : recipS a (0 + n) < recip a (0 + n) / (1 - T a n) := by
    rw [recipS_eq_recip ha]
    rw [zero_add]
    exact div_lt_div_of_pos_left (recip_pos' ha _) h1S (by linarith)
  have hV : V a n < T a n / (1 - T a n) := by
    rw [hVdef]
    calc ∑' k, recipS a (k + n) < ∑' k, recip a (k + n) / (1 - T a n) :=
          Summable.tsum_lt_tsum hpt hpt0 hsumS (hsum.div_const _)
      _ = T a n / (1 - T a n) := by rw [tsum_div_const, ← hTdef]
  unfold Eres
  linarith

theorem Eres_pos (ha : IsRationalPair a) : ∀ᶠ n in atTop, 0 < Eres a n := by
  have hT : ∀ᶠ n in atTop, T a n < 1 :=
    (tail_tendsto_zero (recip a)).eventually (gt_mem_nhds one_pos)
  exact hT.mono fun n hn => Eres_pos_of ha hn

lemma Ps_le_P (n : ℕ) : Ps a n ≤ P a n := by
  unfold Ps P
  exact Finset.prod_le_prod fun k _ => Nat.sub_le _ _

theorem residual_lower (ha : IsRationalPair a) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop, 1 ≤ K * (P a n : ℝ) ^ 2 * Eres a n := by
  obtain ⟨b, d, hb, hd, hT, hV⟩ := int_scale ha
  refine ⟨(b : ℝ) * d, by positivity, ?_⟩
  have hT1 : ∀ᶠ n in atTop, T a n < 1 :=
    (tail_tendsto_zero (recip a)).eventually (gt_mem_nhds one_pos)
  filter_upwards [hT1] with n hn
  have hE := Eres_pos_of ha hn
  have hTpos := T_pos ha n
  obtain ⟨r, hr⟩ := hT n
  obtain ⟨s, hs⟩ := hV n
  push_cast at hr hs
  set B : ℝ := (b : ℝ) * (P a n : ℝ) with hB
  set D : ℝ := (d : ℝ) * (Ps a n : ℝ) with hD
  have hPpos : (0 : ℝ) < P a n := by
    have : 0 < P a n := by
      unfold P
      exact Finset.prod_pos fun k _ => by have := two_le_of ha k; omega
    exact_mod_cast this
  have hPspos : (0 : ℝ) < Ps a n := by
    have : 0 < Ps a n := by
      unfold Ps
      exact Finset.prod_pos fun k _ => by have := two_le_of ha k; omega
    exact_mod_cast this
  have hBpos : 0 < B := by positivity
  have hDpos : 0 < D := by positivity
  have h1T : 0 < 1 - T a n := by linarith
  -- the integer `Eres · B(1-T) · D`
  have hkey : Eres a n * (B * (1 - T a n)) * D = ((r * (d * Ps a n : ℤ) - s * (b * P a n - r) : ℤ) : ℝ) := by
    unfold Eres
    push_cast
    rw [← hr, ← hs]
    field_simp
    ring
  have hzpos : (0 : ℝ) < ((r * (d * Ps a n : ℤ) - s * (b * P a n - r) : ℤ) : ℝ) := by
    rw [← hkey]; positivity
  have hz1 : (1 : ℝ) ≤ ((r * (d * Ps a n : ℤ) - s * (b * P a n - r) : ℤ) : ℝ) := by
    have : (0 : ℤ) < r * (d * Ps a n : ℤ) - s * (b * P a n - r) := by exact_mod_cast hzpos
    exact_mod_cast this
  have hPs : (Ps a n : ℝ) ≤ P a n := by exact_mod_cast Ps_le_P n
  calc (1 : ℝ) ≤ Eres a n * (B * (1 - T a n)) * D := by rw [hkey]; exact hz1
    _ ≤ Eres a n * B * D := by
        have : B * (1 - T a n) ≤ B := by nlinarith
        have := mul_le_mul_of_nonneg_left this hE.le
        nlinarith
    _ ≤ (b : ℝ) * d * (P a n : ℝ) ^ 2 * Eres a n := by
        rw [hB, hD]
        have hbd : (0 : ℝ) ≤ (b : ℝ) * d * P a n := by positivity
        have := mul_le_mul_of_nonneg_left hPs (mul_nonneg hbd hE.le)
        nlinarith
end Erdos265

-- ===== Parts/ResidualUpper.lean =====
/-!
# Erdős #265 — Part U7: analytic upper bound for the second residual

Write `T = x + y` with `x = 1/a_n`, `y = T (n+1)`.  Using
`V n = g x + V (n+1)`, `V (n+1) ≥ T (n+1) = y` (each `1/(a-1) ≥ 1/a`) and `g = x/(1-x)`:
`Eres n ≤ g(x+y) - g x - y = y(x+y)/((1-x)(1-x-y)) + … ≤ 8 T y` once `T ≤ 1/2`.
Precisely `g(x+y) - g(x) - y = y (1 - (1-x)(1-x-y)) / ((1-x)(1-x-y))
 ≤ y · 2(x+y) / (1/4) = 8 T y`.
-/

open Filter Topology

namespace Erdos265

variable {a : ℕ → ℕ}

/-- Pure real inequality behind the residual bound. -/
lemma residual_alg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x + y ≤ 1 / 2) :
    (x + y) / (1 - (x + y)) - x / (1 - x) - y ≤ 8 * (x + y) * y := by
  have h1 : 0 < 1 - (x + y) := by linarith
  have h2 : 0 < 1 - x := by linarith
  have key : (x + y) / (1 - (x + y)) - x / (1 - x) = y / ((1 - (x + y)) * (1 - x)) := by
    field_simp
    ring
  rw [key]
  have hd : 0 < (1 - (x + y)) * (1 - x) := mul_pos h1 h2
  have : y / ((1 - (x + y)) * (1 - x)) ≤ y + 8 * (x + y) * y := by
    rw [div_le_iff₀ hd]
    have hq : (1 - (x + y)) ^ 2 ≤ (1 - (x + y)) * (1 - x) := by
      nlinarith
    have hf : 1 ≤ (1 + 8 * (x + y)) * (1 - (x + y)) ^ 2 := by
      nlinarith [sq_nonneg (x + y - 1 / 4), mul_nonneg (add_nonneg hx hy)
        (sq_nonneg (x + y - 1 / 4)), mul_nonneg (add_nonneg hx hy) (add_nonneg hx hy)]
    have : y * 1 ≤ y * ((1 + 8 * (x + y)) * (1 - (x + y)) ^ 2) :=
      mul_le_mul_of_nonneg_left hf hy
    have h8 : 0 ≤ y * (1 + 8 * (x + y)) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hq h8]
  linarith

theorem residual_upper (ha : IsRationalPair a) :
    ∀ᶠ n in atTop, Eres a n ≤ 8 * T a n * T a (n + 1) := by
  have hT : Tendsto (T a) atTop (𝓝 0) := tail_tendsto_zero (recip a)
  have hev : ∀ᶠ n in atTop, T a n < 1 / 2 := hT.eventually (gt_mem_nhds (by norm_num))
  filter_upwards [hev] with n hn
  have hr := summable_recip ha
  have hs := summable_recipS ha
  have hA : (2 : ℝ) ≤ (a n : ℝ) := by exact_mod_cast two_le_of ha n
  -- decompositions
  have hTn : T a n = recip a n + T a (n + 1) := tail_eq_add_tail_succ hr n
  have hVn : V a n = recipS a n + V a (n + 1) := tail_eq_add_tail_succ hs n
  -- V (n+1) ≥ T (n+1)
  have hVT : T a (n + 1) ≤ V a (n + 1) := by
    unfold T V tail
    refine Summable.tsum_le_tsum (fun k => ?_) ((summable_nat_add_iff (n + 1)).mpr hr)
      ((summable_nat_add_iff (n + 1)).mpr hs)
    have hk : (2 : ℝ) ≤ (a (k + (n + 1)) : ℝ) := by exact_mod_cast two_le_of ha _
    unfold recip recipS
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  -- 1/(a-1) = x/(1-x)
  have hS : recipS a n = recip a n / (1 - recip a n) := by
    unfold recipS recip
    have : (a n : ℝ) ≠ 0 := by linarith
    have : (a n : ℝ) - 1 ≠ 0 := by linarith
    field_simp
  have hx : 0 ≤ recip a n := by unfold recip; positivity
  have hy : 0 ≤ T a (n + 1) := T_nonneg ha (n + 1)
  have hxy : recip a n + T a (n + 1) ≤ 1 / 2 := by rw [← hTn]; exact hn.le
  have := residual_alg hx hy hxy
  unfold Eres
  rw [hVn, hS, hTn]
  linarith

end Erdos265

-- ===== Parts/Conversions.lean =====
/-!
# Erdős #265 — Part L7: conversions between growth formulations

* `aₙ^{1/βⁿ} → ∞` (`β > 1`) implies `aₙ^{1/n} → ∞`
  (`aₙ^{1/n} = (aₙ^{1/βⁿ})^{βⁿ/n}` and `βⁿ/n → ∞`);
* `aₙ ≥ 1` and `log aₙ / 2ⁿ → 0` imply `aₙ^{1/2ⁿ} = exp (log aₙ / 2ⁿ) → 1`;
* item 3 of `Erdos265Statement` implies Kitamura's form `Erdos265LimsupNegative`
  (`c^{2ⁿ} ≤ aₙ` gives `aₙ^{1/2ⁿ} ≥ c > 1` infinitely often).
-/

open Filter Topology

namespace Erdos265

theorem rpow_inv_n_of_beta {a : ℕ → ℕ} {β : ℝ} (hβ : 1 < β)
    (h : Tendsto (fun n : ℕ ↦ (a n : ℝ) ^ ((1 : ℝ) / β ^ n)) atTop atTop) :
    Tendsto (fun n : ℕ ↦ (a n : ℝ) ^ ((1 : ℝ) / (n : ℝ))) atTop atTop := by
  have hβ0 : 0 < β := by linarith
  have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 : ℕ) / β ^ n) atTop (𝓝 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt 1 hβ
  have hev : ∀ᶠ n : ℕ in atTop, (n : ℝ) ≤ β ^ n := by
    filter_upwards [hlim.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with n hn
    rw [pow_one, div_lt_one (pow_pos hβ0 n)] at hn
    exact hn.le
  refine tendsto_atTop_mono' atTop ?_ h
  filter_upwards [hev, h.eventually_ge_atTop 1, eventually_ge_atTop 1] with n hn hx hn1
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hbpos : 0 < β ^ n := pow_pos hβ0 n
  have hsplit : (1 : ℝ) / n = (1 / β ^ n) * (β ^ n / n) := by
    field_simp
  rw [hsplit, Real.rpow_mul (Nat.cast_nonneg _)]
  calc (a n : ℝ) ^ ((1 : ℝ) / β ^ n)
      = ((a n : ℝ) ^ ((1 : ℝ) / β ^ n)) ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ ((a n : ℝ) ^ ((1 : ℝ) / β ^ n)) ^ (β ^ n / n) := by
        apply Real.rpow_le_rpow_of_exponent_le hx
        rw [le_div_iff₀ hnpos]; linarith

theorem rpow_two_pow_tendsto_one {a : ℕ → ℕ} (h1 : ∀ n, 1 ≤ (a n : ℝ))
    (h : Tendsto (fun n : ℕ ↦ Real.log (a n : ℝ) / (2 : ℝ) ^ n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (a n : ℝ) ^ ((1 : ℝ) / (2 : ℝ) ^ n)) atTop (𝓝 1) := by
  have heq : (fun n : ℕ ↦ (a n : ℝ) ^ ((1 : ℝ) / (2 : ℝ) ^ n)) =
      fun n ↦ Real.exp (Real.log (a n : ℝ) / (2 : ℝ) ^ n) := by
    funext n
    rw [Real.rpow_def_of_pos (by linarith [h1 n])]
    congr 1; ring
  rw [heq, ← Real.exp_zero]
  exact (Real.continuous_exp.tendsto 0).comp h

theorem limsup_negative_of
    (h : ∀ a : ℕ → ℕ, IsRationalPair a →
      Tendsto (fun n : ℕ ↦ (a n : ℝ) ^ ((1 : ℝ) / (2 : ℝ) ^ n)) atTop (𝓝 1)) :
    Erdos265LimsupNegative := by
  rintro ⟨a, ha, c, hc, hfreq⟩
  have hlim := h a ha
  have hev : ∀ᶠ n : ℕ in atTop, (a n : ℝ) ^ ((1 : ℝ) / (2 : ℝ) ^ n) < c :=
    hlim.eventually (gt_mem_nhds hc)
  obtain ⟨n, hn1, hn2⟩ := (hfreq.and_eventually hev).exists
  have hc0 : 0 ≤ c := by linarith
  have hkey : (c ^ (2 ^ n : ℕ)) ^ ((1 : ℝ) / (2 : ℝ) ^ n) = c := by
    have : (1 : ℝ) / (2 : ℝ) ^ n = (((2 ^ n : ℕ) : ℝ))⁻¹ := by push_cast; ring
    rw [this, Real.pow_rpow_inv_natCast hc0 (by positivity)]
  have : c ≤ (a n : ℝ) ^ ((1 : ℝ) / (2 : ℝ) ^ n) := by
    calc c = (c ^ (2 ^ n : ℕ)) ^ ((1 : ℝ) / (2 : ℝ) ^ n) := hkey.symm
      _ ≤ (a n : ℝ) ^ ((1 : ℝ) / (2 : ℝ) ^ n) :=
        Real.rpow_le_rpow (by positivity) hn1 (by positivity)
  linarith

end Erdos265

-- ===== Main.lean =====
/-!
# Erdős Problem 265 (JSP-000229): main theorem

Assembly of the parts:
* `growth_half` — Kovač–Tao construction (arXiv:2406.17593 v4, Theorem 2.8 / Corollary 2.9,
  §7, `d = 2`), with modified parameters `N_k = 4^{m_k}` and `β = 51/50`;
* `barrier_half` — every admissible sequence has `log aₙ / 2ⁿ → 0`: an independent Lean
  formalisation of Kitamura's argument (tail envelope and second residual); the mathematics
  of this half is due to K. Kitamura;
* `erdos_265 : Erdos265Statement`, i.e. `51/50 ≤ β* ≤ 2` for the optimal exponent `β*`,
  which remains open.
-/

open Filter Topology

namespace Erdos265

/-- **Barrier half** (Kitamura's argument).  Every admissible sequence has `log aₙ / 2ⁿ → 0`. -/
theorem barrier_half {a : ℕ → ℕ} (ha : IsRationalPair a) :
    Tendsto (fun n : ℕ ↦ Real.log (a n : ℝ) / (2 : ℝ) ^ n) atTop (𝓝 0) := by
  obtain ⟨K, hK, hrec⟩ := Henv_sq_rec ha
  obtain ⟨ℓ, hℓ0, hlim⟩ := quad_limit (one_le_Henv ha) hK (Eventually.of_forall hrec)
  -- the positive-limit branch is impossible
  have hℓ : ℓ = 0 := by
    by_contra hne
    have hpos : 0 < ℓ := lt_of_le_of_ne hℓ0 (Ne.symm hne)
    obtain ⟨K', hK', hlow⟩ := residual_lower ha
    have hup := residual_upper ha
    have htr := tail_regular ha (exp_growth ha hpos hlim)
    have htr' : ∀ᶠ n in atTop, T a (n + 1) ≤ regF a (n + 1) / (a (n + 1) : ℝ) :=
      (tendsto_add_atTop_nat 1).eventually htr
    have hmaj := majorant_vanish ha hpos hlim
    have h0 : Tendsto (fun n ↦ 8 * K' * ((P a n : ℝ) ^ 2 * (regF a n / (a n : ℝ)) *
        (regF a (n + 1) / (a (n + 1) : ℝ)))) atTop (𝓝 0) := by
      simpa using hmaj.const_mul (8 * K')
    have hsmall := h0.eventually (gt_mem_nhds zero_lt_one)
    obtain ⟨n, hn1, hn2, hn3, hn4, hn5⟩ :=
      (hlow.and (hup.and (htr.and (htr'.and hsmall)))).exists
    have hT0 := T_nonneg ha n
    have hT1 := T_nonneg ha (n + 1)
    have hp : 0 ≤ (P a n : ℝ) ^ 2 := by positivity
    have hu0 : 0 ≤ regF a n / (a n : ℝ) := hT0.trans hn3
    have hprod : T a n * T a (n + 1) ≤
        (regF a n / (a n : ℝ)) * (regF a (n + 1) / (a (n + 1) : ℝ)) :=
      mul_le_mul hn3 hn4 hT1 hu0
    have hKp : 0 ≤ K' * (P a n : ℝ) ^ 2 := mul_nonneg hK'.le hp
    have hchain : K' * (P a n : ℝ) ^ 2 * Eres a n ≤
        8 * K' * ((P a n : ℝ) ^ 2 * (regF a n / (a n : ℝ)) *
          (regF a (n + 1) / (a (n + 1) : ℝ))) := by
      calc K' * (P a n : ℝ) ^ 2 * Eres a n
          ≤ K' * (P a n : ℝ) ^ 2 * (8 * T a n * T a (n + 1)) :=
            mul_le_mul_of_nonneg_left hn2 hKp
        _ ≤ K' * (P a n : ℝ) ^ 2 * (8 * ((regF a n / (a n : ℝ)) *
              (regF a (n + 1) / (a (n + 1) : ℝ)))) := by
            rw [mul_assoc 8]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hprod (by norm_num)) hKp
        _ = 8 * K' * ((P a n : ℝ) ^ 2 * (regF a n / (a n : ℝ)) *
              (regF a (n + 1) / (a (n + 1) : ℝ))) := by ring
    linarith
  subst hℓ
  -- squeeze `0 ≤ log aₙ / 2ⁿ ≤ 2 · logRatio Henv (n+1)`
  have hup : Tendsto (fun n : ℕ ↦ 2 * logRatio (Henv a) (n + 1)) atTop (𝓝 0) := by
    simpa using (hlim.comp (tendsto_add_atTop_nat 1)).const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
    (fun n ↦ div_nonneg (log_a_nonneg ha n) (by positivity)) (fun n ↦ ?_)
  have h2 : (2 : ℝ) * logRatio (Henv a) (n + 1) =
      Real.log (Henv a (n + 1)) / (2 : ℝ) ^ n := by
    unfold logRatio
    rw [pow_succ]
    field_simp
  show Real.log (a n : ℝ) / (2 : ℝ) ^ n ≤ 2 * logRatio (Henv a) (n + 1)
  rw [h2]
  exact div_le_div_of_nonneg_right (log_a_le_log_Henv_succ ha n) (by positivity)

/-- **Growth half** (Kovač–Tao).  An admissible sequence with `aₙ^{1/(51/50)ⁿ} → ∞`. -/
theorem growth_half : ∃ a : ℕ → ℕ, IsRationalPair a ∧
    Tendsto (fun n : ℕ ↦ (a n : ℝ) ^ ((1 : ℝ) / (51 / 50 : ℝ) ^ n)) atTop atTop := by
  obtain ⟨hs1, hs2⟩ := center_summable
  have hr1 := rad1_pos 0
  have hr2 := rad2_pos 0
  obtain ⟨q1, hq1l, hq1r⟩ := exists_rat_btwn
    (show ∑' k, (center k).1 - rad1 0 < ∑' k, (center k).1 + rad1 0 by linarith)
  obtain ⟨q2, hq2l, hq2r⟩ := exists_rat_btwn
    (show ∑' k, (center k).2 - rad2 0 < ∑' k, (center k).2 + rad2 0 by linarith)
  have hx1 : |((q1 : ℝ), (q2 : ℝ)).1 - ∑' k, (center k).1| ≤ rad1 0 :=
    abs_le.2 ⟨by simp only; linarith, by simp only; linarith⟩
  have hx2 : |((q1 : ℝ), (q2 : ℝ)).2 - ∑' k, (center k).2| ≤ rad2 0 :=
    abs_le.2 ⟨by simp only; linarith, by simp only; linarith⟩
  obtain ⟨c, hadm, h1, h2⟩ := nested_boxes blockVal Adm center rad1 rad2 hs1 hs2
    rad1_tendsto rad2_tendsto (fun _ _ hi ↦ blockVal_nonneg hi)
    (fun k δ h1 h2 ↦ by
      obtain ⟨c, hc, e1, e2⟩ := block_approx k δ h1 h2
      exact ⟨c, hc, e1.trans (step_rad1 k), e2.trans (step_rad2 k)⟩)
    ((q1 : ℝ), (q2 : ℝ)) hx1 hx2
  exact ⟨seqOf c, isRationalPair_of_blocks hadm h1 h2, seqOf_double_exp hadm⟩

/-- **Erdős #265, known bounds** (both halves; the optimal exponent remains open). -/
theorem erdos_265 : Erdos265Statement := by
  obtain ⟨a, ha, hg⟩ := growth_half
  refine ⟨⟨a, ha, 51 / 50, by norm_num, hg⟩,
    ⟨a, ha, rpow_inv_n_of_beta (by norm_num) hg⟩, fun b hb ↦ ?_⟩
  refine rpow_two_pow_tendsto_one (fun n ↦ ?_) (barrier_half hb)
  have : 1 ≤ b n := le_trans (by norm_num) (two_le_of hb n)
  exact_mod_cast this

/-- Kitamura's form of the `limsup` sub-question (negative answer), as a corollary. -/
theorem erdos_265_limsup : Erdos265LimsupNegative :=
  limsup_negative_of erdos_265.2.2

end Erdos265

-- ===== final target: theorem Conjectures.Erdos.P265 =====
/-- Erdős Problem 265 (JSP-000229): the known bounds on the growth of an increasing integer
sequence all of whose reciprocal sums `∑ 1/aₙ` and `∑ 1/(aₙ - 1)` are rational.

1. (Kovač–Tao) some admissible sequence grows doubly exponentially: `aₙ^{1/βⁿ} → ∞` for some `β > 1`;
2. (Erdős's first belief, a consequence of 1) some admissible sequence has `aₙ^{1/n} → ∞`;
3. (Erdős's second belief; Kitamura) every admissible sequence has `aₙ^{1/2ⁿ} → 1`. -/
theorem Conjectures.Erdos.P265 :
    (
    letI := Classical.propDecidable;
    open Filter Topology in
    let IsRationalPair (a : ℕ → ℕ) : Prop :=
      StrictMono a ∧ 2 ≤ a 0 ∧
        Summable (fun n : ℕ ↦ (1 : ℝ) / (a n : ℝ)) ∧
        Summable (fun n : ℕ ↦ (1 : ℝ) / ((a n : ℝ) - 1)) ∧
        (∃ q : ℚ, ∑' n : ℕ, (1 : ℝ) / (a n : ℝ) = (q : ℝ)) ∧
        (∃ q : ℚ, ∑' n : ℕ, (1 : ℝ) / ((a n : ℝ) - 1) = (q : ℝ));
    (∃ a : ℕ → ℕ, IsRationalPair a ∧ ∃ β : ℝ, 1 < β ∧
        Tendsto (fun n : ℕ ↦ (a n : ℝ) ^ ((1 : ℝ) / β ^ n)) atTop atTop) ∧
    (∃ a : ℕ → ℕ, IsRationalPair a ∧
        Tendsto (fun n : ℕ ↦ (a n : ℝ) ^ ((1 : ℝ) / (n : ℝ))) atTop atTop) ∧
    (∀ a : ℕ → ℕ, IsRationalPair a →
        Tendsto (fun n : ℕ ↦ (a n : ℝ) ^ ((1 : ℝ) / (2 : ℝ) ^ n)) atTop (𝓝 1))
    ) := Erdos265.erdos_265
