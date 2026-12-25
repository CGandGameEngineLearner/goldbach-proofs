import Mathlib.NumberTheory.Divisors
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

private lemma integral_inv_eq_log_div (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    (∫ t in a..b, (t : ℝ)⁻¹) = Real.log (b / a) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hderiv : ∀ x ∈ Set.uIcc a b, HasDerivAt Real.log x⁻¹ x := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have hx0 : x ≠ 0 := ne_of_gt (lt_of_lt_of_le ha hx.1)
    exact Real.hasDerivAt_log hx0
  have hint : IntervalIntegrable (fun x : ℝ => x⁻¹) MeasureTheory.volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hab]
    exact continuousOn_inv₀.mono (fun x hx => ne_of_gt (lt_of_lt_of_le ha hx.1))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  rw [Real.log_div (ne_of_gt hb) (ne_of_gt ha)]

private lemma part4_aux :
    ∀ (m : ℕ) (g : Fin (m + 1) → ℝ) (f : ℝ → ℝ) (M : Fin m → ℝ),
      StrictMono g → 0 < g 0 →
      ContinuousOn f (Set.Icc (g 0) (g (Fin.last m))) →
      (∀ t ∈ Set.Icc (g 0) (g (Fin.last m)), 0 ≤ f t) →
      (∀ (i : Fin m) (t : ℝ), t ∈ Set.Icc (g i.castSucc) (g i.succ) → f t ≤ M i) →
      (∫ t in (g 0)..(g (Fin.last m)), f t / t) ≤
        ∑ i : Fin m, M i * Real.log (g i.succ / g i.castSucc) := by
  intro m
  induction m with
  | zero =>
    intro g f M _ _ _ _ _
    have h0 : Fin.last 0 = (0 : Fin 1) := rfl
    rw [h0, intervalIntegral.integral_same]
    simp
  | succ m ih =>
    intro g f M hg hg0 hf_cont hf_nonneg hf_bound
    let g1 : Fin (m + 1) → ℝ := fun k => g k.castSucc
    let M1 : Fin m → ℝ := fun i => M i.castSucc
    have hg1 : StrictMono g1 := fun a b hab => hg (Fin.castSucc_lt_castSucc_iff.mpr hab)
    have hg1_0 : 0 < g1 0 := hg0
    have hlast_le : g (Fin.last m).castSucc ≤ g (Fin.last (m + 1)) := by
      apply le_of_lt
      exact hg (Fin.castSucc_lt_last (Fin.last m))
    have h0_le_mid : g 0 ≤ g (Fin.last m).castSucc := by
      exact hg.monotone (Fin.zero_le _)
    have hsub1 : Set.Icc (g1 0) (g1 (Fin.last m)) ⊆ Set.Icc (g 0) (g (Fin.last (m + 1))) := by
      intro t ht
      exact ⟨ht.1, le_trans ht.2 hlast_le⟩
    have hsub2 : Set.Icc (g (Fin.last m).castSucc) (g (Fin.last (m + 1))) ⊆
        Set.Icc (g 0) (g (Fin.last (m + 1))) := by
      intro t ht
      exact ⟨le_trans h0_le_mid ht.1, ht.2⟩
    have hf_cont1 : ContinuousOn f (Set.Icc (g1 0) (g1 (Fin.last m))) := hf_cont.mono hsub1
    have hf_nonneg1 : ∀ t ∈ Set.Icc (g1 0) (g1 (Fin.last m)), 0 ≤ f t :=
      fun t ht => hf_nonneg t (hsub1 ht)
    have hf_bound1 : ∀ (i : Fin m) (t : ℝ), t ∈ Set.Icc (g1 i.castSucc) (g1 i.succ) → f t ≤ M1 i := by
      intro i t ht
      have hsucc : g1 i.succ = g i.castSucc.succ := rfl
      rw [hsucc] at ht
      exact hf_bound i.castSucc t ht
    have hih := ih g1 f M1 hg1 hg1_0 hf_cont1 hf_nonneg1 hf_bound1
    have hint1 : IntervalIntegrable (fun t => f t / t) MeasureTheory.volume (g 0) (g (Fin.last m).castSucc) := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le h0_le_mid]
      exact hf_cont1.div continuousOn_id (fun t ht => ne_of_gt (lt_of_lt_of_le hg0 ht.1))
    have hint2 : IntervalIntegrable (fun t => f t / t) MeasureTheory.volume (g (Fin.last m).castSucc) (g (Fin.last (m + 1))) := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hlast_le]
      exact (hf_cont.mono hsub2).div continuousOn_id (fun t ht => ne_of_gt (lt_of_lt_of_le hg0 (le_trans h0_le_mid ht.1)))
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
    rw [← hsplit]
    rw [Fin.sum_univ_castSucc]
    have hsum_eq : (∑ i : Fin m, M1 i * Real.log (g1 i.succ / g1 i.castSucc)) =
        (∑ i : Fin m, M i.castSucc * Real.log (g i.castSucc.succ / g i.castSucc.castSucc)) := by
      refine Finset.sum_congr rfl ?_
      intro i _
      rfl
    rw [hsum_eq] at hih
    have hlast_succ : (Fin.last m).succ = Fin.last (m + 1) := Fin.succ_last m
    have hmid_pos : 0 < g (Fin.last m).castSucc := lt_of_lt_of_le hg0 h0_le_mid
    have hint_M : IntervalIntegrable (fun t => M (Fin.last m) / t) MeasureTheory.volume
        (g (Fin.last m).castSucc) (g (Fin.last (m + 1))) := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hlast_le]
      exact continuousOn_const.div continuousOn_id (fun t ht => ne_of_gt (lt_of_lt_of_le hmid_pos ht.1))
    have htail : (∫ t in (g (Fin.last m).castSucc)..(g (Fin.last (m + 1))), f t / t) ≤
        M (Fin.last m) * Real.log (g (Fin.last m).succ / g (Fin.last m).castSucc) := by
      have hmono : (∫ t in (g (Fin.last m).castSucc)..(g (Fin.last (m + 1))), f t / t) ≤
          (∫ t in (g (Fin.last m).castSucc)..(g (Fin.last (m + 1))), M (Fin.last m) / t) := by
        apply intervalIntegral.integral_mono_on hlast_le hint2 hint_M
        intro t ht
        have ht_pos : 0 < t := lt_of_lt_of_le hmid_pos ht.1
        have hft : f t ≤ M (Fin.last m) := by
          apply hf_bound (Fin.last m) t
          rw [hlast_succ]
          exact ht
        exact div_le_div_of_nonneg_right hft (le_of_lt ht_pos)
      have hcalc : (∫ t in (g (Fin.last m).castSucc)..(g (Fin.last (m + 1))), M (Fin.last m) / t) =
          M (Fin.last m) * Real.log (g (Fin.last m).succ / g (Fin.last m).castSucc) := by
        have hrew : (fun t : ℝ => M (Fin.last m) / t) = (fun t : ℝ => M (Fin.last m) * t⁻¹) := by
          funext t
          exact div_eq_mul_inv _ _
        rw [hrew, intervalIntegral.integral_const_mul, hlast_succ]
        rw [integral_inv_eq_log_div _ _ hmid_pos hlast_le]
      linarith
    exact add_le_add hih htail

theorem Conjectures.Goldbach.RoughBuchstabDensityAndHarmonicNormBound : (by
  classical
  exact
    (∀ n : ℕ, 1 ≤ n →
      (((Nat.divisors n) ×ˢ (Nat.divisors n)).filter (fun t => t.1 * t.2 ∣ n)).card ≤
        (Nat.divisors n).card ^ 2) ∧
    ((∀ α : ℝ, α ≠ 0 → α ≠ 1 → 1 / (α * (1 - α)) = 1 / α + 1 / (1 - α)) ∧
      (∀ b : ℝ, 0 < b → b ≤ 1 / 2 →
        (∫ α in b..(1 / 2 : ℝ), 1 / (α * (1 - α))) = Real.log ((1 - b) / b))) ∧
    (∀ c1 c2 s0 r0 : ℝ, 0 < c1 → c1 < c2 → c2 < 2 * c1 → 0 < s0 → 0 < r0 →
      ∃ (j0 : ℕ) (θ : ℝ),
        c2 * s0 * (2 : ℝ) ^ (-(j0 : ℤ)) < θ ∧
        θ < c1 * s0 * (2 : ℝ) ^ (-(j0 : ℤ) + 1) ∧
        10 * θ ≤ 1 / 20 ∧
        2 * r0 * c2 * s0 * (2 : ℝ) ^ (-(j0 : ℤ)) ≤ 1 / 25) ∧
    (∀ (m : ℕ) (γ : Fin (m + 1) → ℝ) (f : ℝ → ℝ) (M : Fin m → ℝ),
      StrictMono γ → 0 < γ 0 →
      ContinuousOn f (Set.Icc (γ 0) (γ (Fin.last m))) →
      (∀ t ∈ Set.Icc (γ 0) (γ (Fin.last m)), 0 ≤ f t) →
      (∀ (i : Fin m) (t : ℝ), t ∈ Set.Icc (γ i.castSucc) (γ i.succ) → f t ≤ M i) →
      (∫ t in (γ 0)..(γ (Fin.last m)), f t / t) ≤
        ∑ i : Fin m, M i * Real.log (γ i.succ / γ i.castSucc))) := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro n _
    calc (((Nat.divisors n) ×ˢ (Nat.divisors n)).filter (fun t => t.1 * t.2 ∣ n)).card
        ≤ ((Nat.divisors n) ×ˢ (Nat.divisors n)).card := Finset.card_filter_le _ _
      _ = (Nat.divisors n).card * (Nat.divisors n).card := Finset.card_product _ _
      _ = (Nat.divisors n).card ^ 2 := (sq _).symm
  · intro a ha0 ha1
    have h1a : (1 : ℝ) - a ≠ 0 := sub_ne_zero.mpr (Ne.symm ha1)
    field_simp
    try ring
  · intro b hb0 hb2
    have h1b : 0 < 1 - b := by linarith
    have hderiv : ∀ x ∈ Set.uIcc b (1 / 2 : ℝ),
        HasDerivAt (fun t : ℝ => Real.log t - Real.log (1 - t)) (1 / (x * (1 - x))) x := by
      intro x hx
      rw [Set.uIcc_of_le hb2] at hx
      have hx0 : x ≠ 0 := ne_of_gt (lt_of_lt_of_le hb0 hx.1)
      have h1x0 : 1 - x ≠ 0 := by linarith [hx.2]
      have hd1 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx0
      have hd2 : HasDerivAt (fun t : ℝ => Real.log (1 - t)) ((1 - x)⁻¹ * (0 - 1)) x := by
        exact (Real.hasDerivAt_log h1x0).comp x ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x))
      have hd := hd1.sub hd2
      have heq : x⁻¹ - (1 - x)⁻¹ * (0 - 1) = 1 / (x * (1 - x)) := by
        field_simp
        try ring
      rw [heq] at hd
      exact hd
    have hint : IntervalIntegrable (fun x : ℝ => 1 / (x * (1 - x))) MeasureTheory.volume b (1 / 2 : ℝ) := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hb2]
      refine continuousOn_const.div (continuousOn_id.mul (continuousOn_const.sub continuousOn_id)) ?_
      intro x hx
      have hx0 : x ≠ 0 := ne_of_gt (lt_of_lt_of_le hb0 hx.1)
      have h1x0 : 1 - x ≠ 0 := by linarith [hx.2]
      exact mul_ne_zero hx0 h1x0
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hhalf : Real.log (1 / 2 : ℝ) - Real.log (1 - (1 / 2 : ℝ)) = 0 := by
      norm_num
    rw [hhalf, zero_sub, neg_sub]
    rw [Real.log_div (ne_of_gt h1b) (ne_of_gt hb0)]
  · intro c1 c2 s0 r0 hc1 hc12 hc2 hs0 hr0
    let Mval : ℝ := max (200 * ((c2 + 2 * c1) / 2) * s0) (50 * r0 * c2 * s0)
    obtain ⟨j0, hj0⟩ := exists_nat_gt Mval
    have hpow_gt : Mval < (2 : ℝ) ^ j0 := by
      have hnat : (j0 : ℝ) < (2 : ℝ) ^ j0 := by
        exact_mod_cast Nat.lt_two_pow_self (n := j0)
      linarith
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ j0 := by positivity
    have hzpow_eq : (2 : ℝ) ^ (-(j0 : ℤ)) = ((2 : ℝ) ^ j0)⁻¹ := by
      rw [zpow_neg, zpow_natCast]
    have hzpow_pos : (0 : ℝ) < (2 : ℝ) ^ (-(j0 : ℤ)) := by
      rw [hzpow_eq]
      positivity
    refine ⟨j0, ((c2 + 2 * c1) / 2) * s0 * (2 : ℝ) ^ (-(j0 : ℤ)), ?_, ?_, ?_, ?_⟩
    · have hlt : c2 < (c2 + 2 * c1) / 2 := by linarith
      have hmul : 0 < s0 * (2 : ℝ) ^ (-(j0 : ℤ)) := mul_pos hs0 hzpow_pos
      nlinarith
    · have hlt : (c2 + 2 * c1) / 2 < 2 * c1 := by linarith
      have hstep : (2 : ℝ) ^ (-(j0 : ℤ) + 1) = (2 : ℝ) ^ (-(j0 : ℤ)) * 2 :=
        zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0) (-(j0 : ℤ))
      rw [hstep]
      have hmul : 0 < s0 * (2 : ℝ) ^ (-(j0 : ℤ)) := mul_pos hs0 hzpow_pos
      nlinarith
    · have hM1 : 200 * ((c2 + 2 * c1) / 2) * s0 ≤ (2 : ℝ) ^ j0 :=
        le_trans (le_max_left _ _) (le_of_lt hpow_gt)
      rw [hzpow_eq]
      rw [show 10 * (((c2 + 2 * c1) / 2) * s0 * ((2 : ℝ) ^ j0)⁻¹) =
          (10 * ((c2 + 2 * c1) / 2) * s0) / (2 : ℝ) ^ j0 by ring]
      rw [div_le_iff₀ hpow_pos]
      linarith
    · have hM2 : 50 * r0 * c2 * s0 ≤ (2 : ℝ) ^ j0 :=
        le_trans (le_max_right _ _) (le_of_lt hpow_gt)
      rw [hzpow_eq]
      rw [show 2 * r0 * c2 * s0 * ((2 : ℝ) ^ j0)⁻¹ =
          (2 * r0 * c2 * s0) / (2 : ℝ) ^ j0 by ring]
      rw [div_le_iff₀ hpow_pos]
      linarith
  · exact part4_aux

