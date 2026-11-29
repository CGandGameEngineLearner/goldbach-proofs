import Mathlib

/-!
# Cut `L-goldbach-cut-990a0f725bfe3c136845d7d8`

Route `minor-truncation`, program `correlation`.

Statement: for every `ε > 0` there is `N₀` such that for every `N ≥ N₀` and every `s ≤ N`
the part of the Goldbach correlation sum of `s` carried by pairs that are *not* both prime,
`∑_{a ≤ s, ¬(a prime ∧ s − a prime)} Λ a · Λ (s − a)`, is at most `ε N`.

Method (Mathlib only, no analytic input), adapted from `Conjectures.Cuts.Task41287dcb348940361406fd06`:

* A term `Λ a · Λ (s − a)` vanishes unless both `a` and `s − a` are prime powers.  If the
  term is in the sum, they are not both prime, so one of them is a *proper* prime power
  `p ^ k` with `k ≥ 2`; then `p ≤ √N` and `k ≤ log₂ N`.  Hence the support of the sum injects
  into `(ppImage N) ∪ (ppImage N).image (n ↦ s − n)`, whose cardinality is at most
  `2 (√N + 1) (log₂ N + 1)`.
* Each surviving term is at most `(log N)²` because `Λ n ≤ log n` and `n ≤ N`.
* `log N ≤ 8 N^{1/8}` (`Real.log_le_sub_one_of_pos` at the eighth root), so the sum is at most
  `12 √N (log N)³ ≤ 6144 N^{7/8} ≤ ε N` once `N ≥ (6144/ε)⁸`.
-/

namespace Conjectures.Cuts.Task990a0f725bfe3c136845d7d8_aux

private def ppImage (M : ℕ) : Finset ℕ :=
  ((Finset.range (Nat.sqrt M + 1)) ×ˢ (Finset.range (Nat.log 2 M + 1))).image
    (fun pk => pk.1 ^ pk.2)

private theorem mem_ppImage (M m : ℕ) (hm : m ≤ M)
    (hne : ArithmeticFunction.vonMangoldt m ≠ 0) (hnp : ¬ Nat.Prime m) :
    m ∈ ppImage M := by
  obtain ⟨p, k, hp, hkpos, hpk⟩ :=
    (isPrimePow_nat_iff m).mp (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hne)
  have hk2 : 2 ≤ k := by
    by_contra h
    have hk1 : k = 1 := by omega
    have heq : p = m := by simpa [hk1] using hpk
    exact hnp (heq ▸ hp)
  have hp2 : p ^ 2 ≤ M := (Nat.pow_le_pow_right hp.pos hk2).trans (hpk.le.trans hm)
  have hp_le : p ≤ Nat.sqrt M := Nat.le_sqrt'.mpr hp2
  have h2k : 2 ^ k ≤ M := (Nat.pow_le_pow_left hp.two_le k).trans (hpk.le.trans hm)
  have hk_le : k ≤ Nat.log 2 M := Nat.le_log_of_pow_le (by norm_num) h2k
  unfold ppImage
  exact Finset.mem_image.mpr ⟨(p, k), Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hp_le),
      Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le)⟩, hpk⟩

private theorem card_ppImage_le (M : ℕ) :
    (ppImage M).card ≤ (Nat.sqrt M + 1) * (Nat.log 2 M + 1) := by
  unfold ppImage
  simpa only [Finset.card_product, Finset.card_range] using
    (Finset.card_image_le (f := fun pk : ℕ × ℕ => pk.1 ^ pk.2)
      (s := Finset.range (Nat.sqrt M + 1) ×ˢ Finset.range (Nat.log 2 M + 1)))

private theorem log_two_gt_half : (1 / 2 : ℝ) < Real.log 2 := by
  have h : Real.exp 1 < (2 : ℝ) ^ 2 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hlog := Real.log_lt_log (Real.exp_pos 1) h
  simp only [Real.log_exp, Real.log_pow, Nat.cast_two] at hlog
  linarith

private theorem eighth_root_powers (x : ℝ) (hx : 0 ≤ x) :
    Real.sqrt (Real.sqrt (Real.sqrt x)) ^ 4 = Real.sqrt x ∧
      Real.sqrt (Real.sqrt (Real.sqrt x)) ^ 8 = x := by
  have h4 : Real.sqrt (Real.sqrt (Real.sqrt x)) ^ 4 = Real.sqrt x := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul,
      Real.sq_sqrt (Real.sqrt_nonneg (Real.sqrt x)), Real.sq_sqrt (Real.sqrt_nonneg x)]
  exact ⟨h4, by
    rw [show (8 : ℕ) = 4 * 2 by decide, pow_mul, h4, Real.sq_sqrt hx]⟩

private theorem triple_sqrt_log (x : ℝ) (hx : 1 ≤ x) :
    Real.log x ≤ 8 * Real.sqrt (Real.sqrt (Real.sqrt x)) := by
  let u := Real.sqrt (Real.sqrt (Real.sqrt x))
  have hu : 0 < u := Real.sqrt_pos.mpr
    (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by linarith)))
  have h8 : u ^ 8 = x := (eighth_root_powers x (by linarith)).2
  calc
    Real.log x = Real.log (u ^ 8) := congrArg Real.log h8.symm
    _ = 8 * Real.log u := by rw [Real.log_pow] <;> push_cast <;> ring
    _ ≤ 8 * u := by linarith [Real.log_le_sub_one_of_pos hu]

end Conjectures.Cuts.Task990a0f725bfe3c136845d7d8_aux

open Conjectures.Cuts.Task990a0f725bfe3c136845d7d8_aux in
theorem Conjectures.Cuts.Task990a0f725bfe3c136845d7d8 :
    ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℕ), ∀ (x4 : ℕ), x3 ≤ x4 → ∀ x6 ≤ x4, ∑ x8 ∈ Finset.range (x4 - x6 + (1 : ℕ)) with ¬(Nat.Prime x8 ∧ Nat.Prime (x4 - x6 - x8)), ArithmeticFunction.vonMangoldt x8 * ArithmeticFunction.vonMangoldt (x4 - x6 - x8) ≤ x1 * ↑x4 := by
  intro ε hε
  let K : ℕ := Nat.ceil (6144 / ε) + 1
  refine ⟨max 16 (K ^ 8), ?_⟩
  intro X hX x6 hx6
  have h16 : 16 ≤ X := (le_max_left _ _).trans hX
  have hKX : K ^ 8 ≤ X := (le_max_right _ _).trans hX
  set m := X - x6
  have hmX : m ≤ X := Nat.sub_le X x6
  let f := fun a : ℕ => ArithmeticFunction.vonMangoldt a * ArithmeticFunction.vonMangoldt (m - a)
  let Snz := (Finset.range (m + 1)).filter (fun a => a ∈ ppImage X ∨ m - a ∈ ppImage X)
  have hsum :
      (∑ a ∈ Finset.range (m + 1), if ¬(Nat.Prime a ∧ Nat.Prime (m - a)) then f a else 0)
        ≤ ∑ a ∈ Snz, f a := by
    dsimp only [Snz]
    rw [Finset.sum_filter]
    apply Finset.sum_le_sum
    intro a ha
    by_cases hnp : ¬(Nat.Prime a ∧ Nat.Prime (m - a))
    · by_cases hz : f a = 0
      · simp [hnp, hz]
      · have ha_le : a ≤ m := by have := Finset.mem_range.mp ha; omega
        obtain ⟨hleft, hright⟩ := mul_ne_zero_iff.mp (show
          ArithmeticFunction.vonMangoldt a * ArithmeticFunction.vonMangoldt (m - a) ≠ 0 from hz)
        have hpp : a ∈ ppImage X ∨ m - a ∈ ppImage X := by
          by_cases hp : Nat.Prime a
          · exact Or.inr (mem_ppImage X (m - a) (by omega) hright
              (fun hp2 => hnp ⟨hp, hp2⟩))
          · exact Or.inl (mem_ppImage X a (by omega) hleft hp)
        simp [hnp, hpp]
    · rw [if_neg hnp]
      split_ifs
      · exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
          ArithmeticFunction.vonMangoldt_nonneg
      · exact le_rfl
  have hcover : Snz ⊆ ppImage X ∪ (ppImage X).image (fun n => m - n) := by
    intro a ha
    dsimp only [Snz] at ha
    have ha_le : a ≤ m := by
      have := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
      omega
    rcases (Finset.mem_filter.mp ha).2 with h | h
    · exact Finset.mem_union.mpr (Or.inl h)
    · exact Finset.mem_union.mpr (Or.inr
        (Finset.mem_image.mpr ⟨m - a, h, by omega⟩))
  let shifted := (ppImage X).image (fun n => m - n)
  have hcard : Snz.card ≤ 2 * ((Nat.sqrt X + 1) * (Nat.log 2 X + 1)) := calc
    Snz.card ≤ (ppImage X ∪ shifted).card := Finset.card_le_card hcover
    (ppImage X ∪ shifted).card ≤ (ppImage X).card + shifted.card :=
      Finset.card_union_le (ppImage X) shifted
    (ppImage X).card + shifted.card ≤ (ppImage X).card + (ppImage X).card :=
      Nat.add_le_add le_rfl (Finset.card_image_le :
        ((ppImage X).image (fun n => m - n)).card ≤ (ppImage X).card)
    (ppImage X).card + (ppImage X).card ≤ 2 * ((Nat.sqrt X + 1) * (Nat.log 2 X + 1)) := by
      simpa only [two_mul] using Nat.add_le_add (card_ppImage_le X) (card_ppImage_le X)
  have hx16 : (16 : ℝ) ≤ (X : ℝ) := by exact_mod_cast h16
  have hx : 0 ≤ (X : ℝ) := by positivity
  have hXpos : (0 : ℝ) < (X : ℝ) := by linarith
  have hl1 : 1 ≤ Real.log (X : ℝ) := by
    have h4X : (2 : ℝ) ^ 2 ≤ (X : ℝ) := by linarith
    have h := Real.log_le_log (by positivity) h4X
    simp only [Real.log_pow, Nat.cast_two] at h
    linarith [log_two_gt_half]
  have hs : (Nat.sqrt X : ℝ) + 1 ≤ 2 * Real.sqrt (X : ℝ) := by
    have hsq : (Nat.sqrt X : ℝ) ≤ Real.sqrt (X : ℝ) := Real.nat_sqrt_le_real_sqrt
    have hs1 : 1 ≤ Real.sqrt (X : ℝ) :=
      (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
    linarith
  have hl : (Nat.log 2 X : ℝ) + 1 ≤ 3 * Real.log (X : ℝ) := by
    have hpow : (2 : ℝ) ^ Nat.log 2 X ≤ (X : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : X ≠ 0)
    have h := Real.log_le_log (by positivity) hpow
    simp only [Real.log_pow] at h
    have hhalf := mul_le_mul_of_nonneg_left log_two_gt_half.le
      (show 0 ≤ (Nat.log 2 X : ℝ) by positivity)
    linarith
  have hlogX : ∀ n : ℕ, n ≤ X →
      ArithmeticFunction.vonMangoldt n ≤ Real.log (X : ℝ) := by
    intro n hn
    rcases eq_or_ne n 0 with rfl | hn0
    · have : (0 : ℝ) ≤ Real.log (X : ℝ) := Real.log_nonneg (by linarith)
      simpa using this
    · have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
      have hle := Real.log_le_log hnpos (by exact_mod_cast (show n ≤ X from hn) : (n : ℝ) ≤ (X : ℝ))
      have h1 : ArithmeticFunction.vonMangoldt n ≤ Real.log (n : ℝ) :=
        ArithmeticFunction.vonMangoldt_le_log
      linarith
  have hf : ∀ a ∈ Snz, f a ≤ Real.log (X : ℝ) ^ 2 := by
    intro a ha
    have ha_le : a ≤ m := by
      have := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
      omega
    have h1 := hlogX a (ha_le.trans hmX)
    have h2 := hlogX (m - a) (by omega)
    have hpos : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by linarith)
    calc
      f a ≤ Real.log (X : ℝ) * Real.log (X : ℝ) :=
        mul_le_mul h1 h2 ArithmeticFunction.vonMangoldt_nonneg hpos
      _ = Real.log (X : ℝ) ^ 2 := by ring
  have hcardR : (Snz.card : ℝ) ≤
      2 * (((Nat.sqrt X : ℝ) + 1) * ((Nat.log 2 X : ℝ) + 1)) := by
    exact_mod_cast hcard
  let u := Real.sqrt (Real.sqrt (Real.sqrt (X : ℝ)))
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  obtain ⟨hu4, hu8⟩ := eighth_root_powers (X : ℝ) hx
  have hKu : (K : ℝ) ≤ u := by
    apply le_of_pow_le_pow_left₀ (by decide : (8 : ℕ) ≠ 0) hu
    change (K : ℝ) ^ 8 ≤ u ^ 8
    rw [show u ^ 8 = (X : ℝ) from hu8]
    exact_mod_cast hKX
  have hceil : 6144 / ε ≤ (K : ℝ) := by
    have h := Nat.le_ceil (6144 / ε)
    dsimp [K]
    push_cast
    linarith
  have hεu : 6144 ≤ ε * u := by
    have h := (div_le_iff₀ hε).mp (hceil.trans hKu)
    simpa [mul_comm] using h
  have hlog3 : Real.log (X : ℝ) ^ 3 ≤ (8 * u) ^ 3 :=
    pow_le_pow_left₀ (by linarith) (triple_sqrt_log (X : ℝ) (by linarith)) 3
  rw [Finset.sum_filter]
  calc
    (∑ a ∈ Finset.range (m + 1), if ¬(Nat.Prime a ∧ Nat.Prime (m - a)) then f a else 0)
        ≤ ∑ a ∈ Snz, f a := hsum
    _ ≤ ∑ _a ∈ Snz, Real.log (X : ℝ) ^ 2 := Finset.sum_le_sum hf
    _ = (Snz.card : ℝ) * Real.log (X : ℝ) ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * ((2 * Real.sqrt (X : ℝ)) * (3 * Real.log (X : ℝ)))) *
        Real.log (X : ℝ) ^ 2 := by
      have hproduct :
          ((Nat.sqrt X : ℝ) + 1) * ((Nat.log 2 X : ℝ) + 1) ≤
            (2 * Real.sqrt (X : ℝ)) * (3 * Real.log (X : ℝ)) :=
        mul_le_mul hs hl (by positivity) (by positivity)
      have hscaled := mul_le_mul_of_nonneg_left hproduct (show (0 : ℝ) ≤ 2 by norm_num)
      have hweight : 0 ≤ Real.log (X : ℝ) ^ 2 := by positivity
      calc
        (Snz.card : ℝ) * Real.log (X : ℝ) ^ 2 ≤
            (2 * (((Nat.sqrt X : ℝ) + 1) * ((Nat.log 2 X : ℝ) + 1))) *
              Real.log (X : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hcardR hweight
        _ ≤ (2 * ((2 * Real.sqrt (X : ℝ)) * (3 * Real.log (X : ℝ)))) *
            Real.log (X : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hscaled hweight
    _ = 12 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) ^ 3 := by ring
    _ ≤ 12 * Real.sqrt (X : ℝ) * (8 * u) ^ 3 :=
      mul_le_mul_of_nonneg_left hlog3 (by positivity)
    _ = 6144 * u ^ 7 := by rw [← show u ^ 4 = Real.sqrt (X : ℝ) from hu4]; ring
    _ ≤ (ε * u) * u ^ 7 := mul_le_mul_of_nonneg_right hεu (pow_nonneg hu _)
    _ = ε * (X : ℝ) := by rw [← show u ^ 8 = (X : ℝ) from hu8]; ring
