import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.Linarith

namespace SharedPrimeOffsetCounting

open Finset Filter

/-- The frozen type of L-goldbach-window-shared-prime-offset. -/
abbrev WindowEstimate : Prop := by
  classical
  exact ∀ ε : ℝ, 0<ε → ∀ A : ℕ, ∃ C : ℝ, 0<C ∧ ∃ T : ℕ, ∀ X H : ℕ, T≤X → H≤X → (X:ℝ)^((7:ℝ)/120+ε) ≤ (H:ℝ) → (((Finset.Icc (X-H) X).filter (fun n : ℕ => Even n ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (q+6) ∧ p+q=n)).card:ℝ) ≤ C*(H:ℝ)/(1+Real.log (X:ℝ))^A

/-- The left endpoints of prime pairs a distance six apart, cut off at X. -/
def gapSixPrimes (X : ℕ) : Finset ℕ := X.primesLE.filter fun q => (q + 6).Prime

/-- Every even target belongs to the exceptional set or the sum image of the prime pairs.
Several pairs may represent the same target. -/
private theorem count_even_targets (X : ℕ) : by
    classical
    exact X / 2 + 1 ≤
      ((Icc 0 X).filter (fun n : ℕ => Even n ∧ ¬ ∃ p q : ℕ,
        p.Prime ∧ q.Prime ∧ (q+6).Prime ∧ p+q=n)).card +
        X.primeCounting * (gapSixPrimes X).card := by
  classical
  let bad := (Icc 0 X).filter fun n : ℕ => Even n ∧ ¬ ∃ p q : ℕ,
    p.Prime ∧ q.Prime ∧ (q+6).Prime ∧ p+q=n
  let pairs := X.primesLE ×ˢ gapSixPrimes X
  let evenTargets := (range (X / 2 + 1)).image (fun j : ℕ => 2*j)
  have hcover : evenTargets ⊆ bad ∪ pairs.image (fun u => u.1 + u.2) := by
    rintro n hn
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hn
    have hj' := mem_range.mp hj
    have hsmall : 2*j ≤ X := by omega
    by_cases h : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (q+6).Prime ∧ p+q=2*j
    · obtain ⟨p, q, hp, hq, hq6, hsum⟩ := h
      exact mem_union_right _ (mem_image.mpr ⟨(p,q), mem_product.mpr
        ⟨Nat.mem_primesLE.mpr ⟨by omega, hp⟩, mem_filter.mpr ⟨Nat.mem_primesLE.mpr
          ⟨by omega, hq⟩, hq6⟩⟩, hsum⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _, hsmall⟩,
        ⟨j, by omega⟩, h⟩)
  have hcount : evenTargets.card = X / 2 + 1 := by
    dsimp [evenTargets]
    rw [card_image_of_injective _ (fun _ _ h => by omega), card_range]
  calc
    _ = evenTargets.card := hcount.symm
    _ ≤ _ := card_le_card hcover
    _ ≤ _ := card_union_le _ _
    _ ≤ bad.card + pairs.card := Nat.add_le_add_left card_image_le _
    _ = _ := by simp [pairs, bad]

/-- A quarter of all integers must be accounted for by the product of the two
counts, once the full-width exception bound is used with log power one. -/
theorem eventually_quarter_le_primeCounting_mul_gapSix (h : WindowEstimate) :
    ∀ᶠ X : ℕ in atTop, (X : ℝ) / 4 ≤
      (X.primeCounting : ℝ) * ((gapSixPrimes X).card : ℝ) := by
  classical
  obtain ⟨C, hC, T, hT⟩ := h (113 / 120) (by norm_num) 1
  have hlog : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop T, hlog.eventually_ge_atTop (4 * C)] with X hXT hXlog
  have hb := hT X X hXT le_rfl (by norm_num)
  rw [Nat.sub_self, pow_one] at hb
  let B := ((Icc 0 X).filter (fun n : ℕ => Even n ∧ ¬ ∃ p q : ℕ,
    p.Prime ∧ q.Prime ∧ (q+6).Prime ∧ p+q=n)).card
  change (B : ℝ) ≤ _ at hb
  have hden : 0 < 1 + Real.log (X : ℝ) := by linarith
  have hbound : (B : ℝ) ≤ X / 4 := hb.trans (by
    rw [div_le_iff₀ hden]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) X) (sub_nonneg.mpr hXlog)])
  have hcount := count_even_targets X
  change X / 2 + 1 ≤ B + X.primeCounting * (gapSixPrimes X).card at hcount
  have hnat : X ≤ 2 * (B + X.primeCounting * (gapSixPrimes X).card) := by omega
  have hreal : (X : ℝ) ≤ 2 * ((B : ℝ) + X.primeCounting * ((gapSixPrimes X).card : ℝ)) := by
    exact_mod_cast hnat
  linarith

/-- The frozen window estimate forces at least logarithmic growth in
the number of q ≤ X for which q and q + 6 are both prime. -/
theorem eventually_log_le_gapSix (h : WindowEstimate) :
    ∀ᶠ X : ℕ in atTop, Real.log (X : ℝ) / (4 * (Real.log 4 + 1)) ≤
      ((gapSixPrimes X).card : ℝ) := by
  have hpi := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (Chebyshev.eventually_primeCounting_le (ε := 1) zero_lt_one)
  filter_upwards [eventually_quarter_le_primeCounting_mul_gapSix h, hpi,
    eventually_ge_atTop 2] with X hprod hp h2
  have hX : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hlog : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hk : 0 < Real.log 4 + 1 := by positivity
  have hupper : (X.primeCounting : ℝ) ≤ (Real.log 4 + 1) * X / Real.log (X : ℝ) := by
    simpa using hp
  have hb := hprod.trans (mul_le_mul_of_nonneg_right hupper
    (Nat.cast_nonneg (α := ℝ) (gapSixPrimes X).card))
  rw [div_mul_eq_mul_div, le_div_iff₀ hlog] at hb
  apply (div_le_iff₀ (by positivity : 0 < 4 * (Real.log 4 + 1))).mpr
  apply (le_of_mul_le_mul_left ?_ hX)
  nlinarith only [hb]

/-- There are prime pairs at distance six above every prescribed cutoff. -/
theorem unbounded_gap_six (h : WindowEstimate) :
    ∀ K : ℕ, ∃ q > K, Nat.Prime q ∧ Nat.Prime (q + 6) := by
  classical
  intro K
  by_contra! hK
  have hlog : Filter.Tendsto (fun X : ℕ => Real.log (X : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  let c : ℝ := 4 * (Real.log 4 + 1)
  have hc : 0 < c := by dsimp [c]; positivity
  obtain ⟨X, hmass, hlarge⟩ := ((eventually_log_le_gapSix h).and
    (hlog.eventually_ge_atTop (c * ((K : ℝ) + 2)))).exists
  have hsub : gapSixPrimes X ⊆ Finset.range (K + 1) := by
    intro q hq
    obtain ⟨hp, hp6⟩ := Finset.mem_filter.mp hq
    apply Finset.mem_range.mpr
    by_contra! hqK
    exact hK q (by omega) (Nat.mem_primesLE.mp hp).2 hp6
  have hk : ((gapSixPrimes X).card : ℝ) ≤ K + 1 := by
    have hn := Finset.card_le_card hsub
    rw [Finset.card_range] at hn
    exact_mod_cast hn
  change Real.log (X : ℝ) / c ≤ _ at hmass
  have hsmall := (div_le_iff₀ hc).mp (hmass.trans hk)
  nlinarith

end SharedPrimeOffsetCounting
