import Mathlib
import Conjectures.Goldbach.FrontierType2B2B4
import Conjectures.Goldbach.Type2PrimePowerSupport

open Finset MeasureTheory
open DyadicMixedB4ArcDecomposition DyadicMixedB4LowBand

namespace Conjectures.Goldbach.Type2PrimePowerRemoval_aux

noncomputable section

def primeWeight (m : ℕ) : ℝ := if Nat.Prime m then Real.log m else 0

def band (U L B : ℕ) (w : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ a ∈ m.divisors.filter (fun a => L < a ∧ a ≤ B ∧ U < m / a),
    lowMoebiusWeight U a * w (m / a)

def correlation (s : Set ℝ) (n : ℕ) (u v : ℕ → ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..1, s.indicator (fun x =>
    plainPolynomial n (fun m => (u m : ℂ)) x *
    shiftedPolynomial n (fun m => (v m : ℂ)) x) t

private theorem band_eq_prefix_sub {U L B : ℕ} (hUL : U ≤ L) (hLB : L ≤ B)
    (w : ℕ → ℝ) (m : ℕ) :
    band U L B w m = band U U B w m - band U U L w m := by
  unfold band
  simp only [Finset.sum_filter, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  by_cases hL : a ≤ L
  · have haB : a ≤ B := hL.trans hLB
    simp [hL, haB, Nat.not_lt.mpr hL]
  · have haL : L < a := Nat.lt_of_not_ge hL
    have haU : U < a := hUL.trans_lt haL
    simp [hL, haL, haU]

/-- A sub-band can change only where one of its two prefixes changes. -/
theorem bandSupport (n U L B : ℕ) (hUL : U ≤ L) (hLB : L ≤ B) :
    (((range (n + 1)).filter (fun m =>
      band U L B ArithmeticFunction.vonMangoldt m ≠ band U L B primeWeight m)).card : ℝ) ≤
      4 * Real.sqrt n * Real.sqrt B * (Nat.log 2 n : ℝ) := by
  let changed (X : ℕ) := (range (n + 1)).filter (fun m =>
    band U U X ArithmeticFunction.vonMangoldt m ≠ band U U X primeWeight m)
  have hPrefix (X : ℕ) : ((changed X).card : ℝ) ≤
      2 * Real.sqrt n * Real.sqrt X * (Nat.log 2 n : ℝ) := by
    have h := Conjectures.Goldbach.Type2PrimePowerSupport n U X
    dsimp only at h
    convert h using 1
    congr 2
  have hSubset : (range (n + 1)).filter (fun m =>
      band U L B ArithmeticFunction.vonMangoldt m ≠ band U L B primeWeight m) ⊆
        changed B ∪ changed L := by
    intro m hm
    obtain ⟨hmr, hne⟩ := mem_filter.mp hm
    apply mem_union.mpr
    by_cases hB : band U U B ArithmeticFunction.vonMangoldt m = band U U B primeWeight m
    · right
      refine mem_filter.mpr ⟨hmr, ?_⟩
      intro hL
      apply hne
      rw [band_eq_prefix_sub hUL hLB, band_eq_prefix_sub hUL hLB, hB, hL]
    · exact Or.inl (mem_filter.mpr ⟨hmr, hB⟩)
  have hCard := (card_le_card hSubset).trans (card_union_le (changed B) (changed L))
  have hL := hPrefix L
  have hB := hPrefix B
  have hRoot : Real.sqrt (L : ℝ) ≤ Real.sqrt B := Real.sqrt_le_sqrt (by exact_mod_cast hLB)
  calc
    _ ≤ ((changed B).card : ℝ) + ((changed L).card : ℝ) := by exact_mod_cast hCard
    _ ≤ (2 * Real.sqrt n * Real.sqrt B * (Nat.log 2 n : ℝ)) +
        (2 * Real.sqrt n * Real.sqrt B * (Nat.log 2 n : ℝ)) := by
      exact add_le_add hB (hL.trans (by gcongr))
    _ = _ := by ring

private theorem abs_primeWeight_le (b : ℕ) : |primeWeight b| ≤ ArithmeticFunction.vonMangoldt b := by
  by_cases hb : Nat.Prime b
  · rw [primeWeight, ite_eq_left hb, ArithmeticFunction.vonMangoldt_apply_prime hb,
        abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hb.one_lt.le))]
  · simp [primeWeight, hb, ArithmeticFunction.vonMangoldt_nonneg]

private theorem abs_mangoldt_le (b : ℕ) :
    |ArithmeticFunction.vonMangoldt b| ≤ ArithmeticFunction.vonMangoldt b :=
  le_of_eq (abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg)

private theorem abs_band_le (n U L B m : ℕ) (hm : m ≤ n) (hn : 1 ≤ n) {D : ℝ}
    (hD : 0 ≤ D) (hdiv : ∀ j ≤ n, (j.divisors.card : ℝ) ≤ D) (w : ℕ → ℝ)
    (hw : ∀ b, |w b| ≤ ArithmeticFunction.vonMangoldt b) :
    |band U L B w m| ≤ D ^ 2 * Real.log n := by
  have hlog := Real.log_nonneg (show (1 : ℝ) ≤ n by exact_mod_cast hn)
  rw [← Real.norm_eq_abs, band]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _a ∈ m.divisors.filter (fun a => L < a ∧ a ≤ B ∧ U < m / a), D * Real.log n := by
      refine sum_le_sum fun a ha => ?_
      have hd := (mem_filter.mp ha).1
      have haq := Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_divisors hd))
        (Nat.dvd_of_mem_divisors hd)
      have hq := Nat.div_pos haq (Nat.pos_of_mem_divisors hd)
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul ((abs_lowMoebiusWeight_le U a).trans (hdiv a (haq.trans hm)))
        (((hw _).trans ArithmeticFunction.vonMangoldt_le_log).trans
          (Real.log_le_log (by exact_mod_cast hq)
            (by exact_mod_cast (Nat.div_le_self m a).trans hm)))
        (abs_nonneg _) hD
    _ ≤ ∑ _a ∈ m.divisors, D * Real.log n :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => mul_nonneg hD hlog)
    _ = (m.divisors.card : ℝ) * (D * Real.log n) := by simp
    _ ≤ D * (D * Real.log n) :=
      mul_le_mul_of_nonneg_right (hdiv m hm) (mul_nonneg hD hlog)
    _ = _ := by ring

private def energy (n : ℕ) (u : ℕ → ℝ) : ℝ := ∑ m ∈ range (n + 1), (u m)^2

private theorem energy_le (n : ℕ) (u : ℕ → ℝ) {W : ℝ}
    (h : ∀ m ≤ n, |u m| ≤ W) : energy n u ≤ (n + 1 : ℝ) * W^2 := by
  unfold energy
  calc
    _ ≤ ∑ m ∈ range (n + 1), W^2 := by
      refine sum_le_sum fun m hm => ?_
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (h m (Nat.le_of_lt_succ (mem_range.mp hm))) 2
    _ = _ := by simp

private theorem energy_sub_le (n : ℕ) (u v : ℕ → ℝ) {W : ℝ}
    (hu : ∀ m ≤ n, |u m| ≤ W) (hv : ∀ m ≤ n, |v m| ≤ W) :
    energy n (fun m => u m - v m) ≤
      (((range (n + 1)).filter (fun m => u m ≠ v m)).card : ℝ) * (2 * W)^2 := by
  have hsum : energy n (fun m => u m - v m) =
      ∑ m ∈ (range (n + 1)).filter (fun m => u m ≠ v m), (u m - v m)^2 := by
    unfold energy
    rw [sum_filter]
    refine sum_congr rfl fun m _ => ?_
    by_cases hm : u m = v m <;> simp [hm]
  rw [hsum]
  calc
    _ ≤ ∑ m ∈ (range (n + 1)).filter (fun m => u m ≠ v m), (2 * W)^2 := by
      refine sum_le_sum fun m hm => ?_
      have hmn := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hm).1)
      rw [← sq_abs]
      apply pow_le_pow_left₀ (abs_nonneg _) _ 2
      exact (abs_sub _ _).trans ((add_le_add (hu m hmn) (hv m hmn)).trans_eq (by ring))
    _ = _ := by simp

private theorem continuous_plain (n : ℕ) (u : ℕ → ℝ) :
    Continuous (plainPolynomial n (fun m => (u m : ℂ))) := by
  unfold plainPolynomial DyadicMixedB4Geometric.phase
  fun_prop

private theorem corrIntegrable {s : Set ℝ} (hs : MeasurableSet s) (n : ℕ)
    (u v : ℕ → ℝ) :
    IntervalIntegrable (fun t => s.indicator (fun x =>
      plainPolynomial n (fun m => (u m : ℂ)) x *
      shiftedPolynomial n (fun m => (v m : ℂ)) x) t) volume 0 1 :=
  indicator_intervalIntegrable ((continuous_plain n u).mul (shiftedPolynomial_continuous n _)) hs

private theorem correlation_sub_both {s : Set ℝ} (hs : MeasurableSet s) (n : ℕ)
    (u u' v v' : ℕ → ℝ) :
    correlation s n u v - correlation s n u' v' =
      correlation s n (fun m => u m - u' m) v +
      correlation s n u' (fun m => v m - v' m) := by
  unfold correlation
  rw [← intervalIntegral.integral_sub (corrIntegrable hs n u v) (corrIntegrable hs n u' v'),
      ← intervalIntegral.integral_add (corrIntegrable hs n _ v) (corrIntegrable hs n u' _)]
  apply intervalIntegral.integral_congr
  intro t _
  by_cases ht : t ∈ s
  · simp only [Set.indicator_of_mem ht]
    have hU : plainPolynomial n (fun m => ((u m - u' m : ℝ) : ℂ)) t =
        plainPolynomial n (fun m => (u m : ℂ)) t - plainPolynomial n (fun m => (u' m : ℂ)) t := by
      simp only [plainPolynomial, Complex.ofReal_sub, sub_mul, sum_sub_distrib]
    have hV : shiftedPolynomial n (fun m => ((v m - v' m : ℝ) : ℂ)) t =
        shiftedPolynomial n (fun m => (v m : ℂ)) t - shiftedPolynomial n (fun m => (v' m : ℂ)) t := by
      simp only [shiftedPolynomial, Complex.ofReal_sub, sub_mul, sum_sub_distrib]
    rw [hU, hV]
    ring
  · simp [Set.indicator_of_notMem ht]

private theorem correlation_le_energy {s : Set ℝ} (hs : MeasurableSet s)
    (n : ℕ) (u v : ℕ → ℝ) {scale : ℝ} (hScale : 0 < scale) :
    ‖correlation s n u v‖ ≤ (1 / 2) * (scale * energy n u + scale⁻¹ * energy n v) := by
  have hu := continuous_plain n u
  have hv := shiftedPolynomial_continuous n (fun m => (v m : ℂ))
  unfold correlation
  refine (DyadicMixedB4YoungIntegral.norm_indicator_product_le hScale hs hu.measurable hv.measurable
    ((hu.norm.pow 2).intervalIntegrable 0 1) ((hv.norm.pow 2).intervalIntegrable 0 1)).trans_eq ?_
  have hU : (∫ t in (0 : ℝ)..1, ‖plainPolynomial n (fun m => (u m : ℂ)) t‖ ^ 2) =
      energy n u := by
    simpa only [energy, norm_shiftedPolynomial_eq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      using shiftedPolynomial_parseval n (fun m => (u m : ℂ))
  have hV : (∫ t in (0 : ℝ)..1, ‖shiftedPolynomial n (fun m => (v m : ℂ)) t‖ ^ 2) =
      energy n v := by
    simpa only [energy, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      using shiftedPolynomial_parseval n (fun m => (v m : ℂ))
  rw [hU, hV]

private theorem growthEnvelope (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      (∀ m ≤ n, (m.divisors.card : ℝ) ≤ C * (n : ℝ)^η) ∧
      Real.log n ≤ C * (n : ℝ)^η ∧ (Nat.log 2 n : ℝ) ≤ C * (n : ℝ)^η := by
  obtain ⟨K, hK⟩ := exists_nat_gt (η⁻¹)
  have hKpos : 0 < (K : ℝ) := (inv_pos.mpr hη).trans hK
  have hKnat : 0 < K := by exact_mod_cast hKpos
  have hReciprocal : (K : ℝ)⁻¹ ≤ η :=
    (inv_le_comm₀ hKpos hη).2 hK.le
  obtain ⟨D, hD, hDiv⟩ := DyadicMixedB4DivisorGrowth.divisorPower K hKnat
  let C := max (max 1 (D ^ ((K : ℝ)⁻¹))) (max η⁻¹ (η⁻¹ / Real.log 2))
  have hC : 1 ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  refine ⟨C, hC, ?_⟩
  intro n hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hR : 0 ≤ (n : ℝ)^η := Real.rpow_nonneg hnpos.le _
  have hLog : Real.log n ≤ η⁻¹ * (n : ℝ)^η := by
    rw [← div_eq_inv_mul]
    apply (le_div_iff₀ hη).2
    rw [Real.rpow_def_of_pos hnpos]
    linarith only [Real.add_one_le_exp (Real.log (n : ℝ) * η)]
  have hLogTwo : (Nat.log 2 n : ℝ) ≤ Real.log n / Real.log 2 := by
    have hNat : (2 : ℕ)^Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
    have hReal : (2 : ℝ)^Nat.log 2 n ≤ (n : ℝ) := by exact_mod_cast hNat
    have h := Real.log_le_log (by positivity) hReal
    rw [Real.log_pow] at h
    exact (le_div_iff₀ (Real.log_pos (by norm_num))).2 h
  refine ⟨?_, hLog.trans (mul_le_mul_of_nonneg_right
    ((le_max_left _ _).trans (le_max_right _ _)) hR), ?_⟩
  · intro m hm
    by_cases hm0 : m = 0
    · simp [hm0, mul_nonneg (zero_le_one.trans hC) hR]
    have hmPow := (hDiv m (Nat.pos_of_ne_zero hm0)).trans
      (mul_le_mul_of_nonneg_left (show (m : ℝ) ≤ n by exact_mod_cast hm) (zero_le_one.trans hD))
    have hRoot := Real.rpow_le_rpow (by positivity) hmPow (inv_nonneg.mpr hKpos.le)
    rw [Real.pow_rpow_inv_natCast (by positivity) hKnat.ne', Real.mul_rpow (zero_le_one.trans hD)
      hnpos.le] at hRoot
    exact hRoot.trans (mul_le_mul
      ((le_max_right _ _).trans (le_max_left _ _))
      (Real.rpow_le_rpow_of_exponent_le hn1 hReciprocal)
      (Real.rpow_nonneg hnpos.le _) (zero_le_one.trans hC))
  · calc
      _ ≤ Real.log n / Real.log 2 := hLogTwo
      _ ≤ (η⁻¹ * (n : ℝ)^η) / Real.log 2 :=
        div_le_div_of_nonneg_right hLog (Real.log_nonneg (by norm_num))
      _ = (η⁻¹ / Real.log 2) * (n : ℝ)^η := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hR

/-- Replacing both von Mangoldt weights costs a power saving for bounded divisor bands. -/
theorem quantitative (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (n U L₁ B₁ L₂ B₂ : ℕ) (s : Set ℝ),
      1 ≤ n → U ≤ L₁ → L₁ ≤ B₁ → (B₁ : ℝ) ≤ (n : ℝ)^(2/3 : ℝ) →
      U ≤ L₂ → L₂ ≤ B₂ → (B₂ : ℝ) ≤ (n : ℝ)^(2/3 : ℝ) → MeasurableSet s →
      ‖correlation s n (band U L₁ B₁ ArithmeticFunction.vonMangoldt)
                       (band U L₂ B₂ ArithmeticFunction.vonMangoldt) -
        correlation s n (band U L₁ B₁ primeWeight) (band U L₂ B₂ primeWeight)‖ ≤
        K * (n : ℝ)^(11/12 + ε) := by
  let η := ε / 8
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨C, hC, hEnv⟩ := growthEnvelope η hη
  have hC0 := zero_le_one.trans hC
  refine ⟨18 * C^7, by positivity, ?_⟩
  intro n U L₁ B₁ L₂ B₂ s hn hUL₁ hLB₁ hB₁ hUL₂ hLB₂ hB₂ hs
  let x : ℝ := n
  let R := C * x^η
  let scale := x^(1/12 : ℝ)
  let mass := x^(11/12 : ℝ)
  have hx1 : 1 ≤ x := by
    change (1 : ℝ) ≤ (n : ℝ)
    exact_mod_cast hn
  have hx : 0 < x := zero_lt_one.trans_le hx1
  have hR : 1 ≤ R := one_le_mul_of_one_le_of_one_le hC (Real.one_le_rpow hx1 hη.le)
  have hR0 := zero_le_one.trans hR
  have hscale : 0 < scale := Real.rpow_pos_of_pos hx _
  have hmass : 0 ≤ mass := Real.rpow_nonneg hx.le _
  obtain ⟨hdiv, hlog, hlog₂⟩ := hEnv n hn
  have bound (L B : ℕ) (w : ℕ → ℝ) (hw : ∀ b, |w b| ≤ ArithmeticFunction.vonMangoldt b)
      (m : ℕ) (hm : m ≤ n) : |band U L B w m| ≤ R^3 :=
    (abs_band_le n U L B m hm hn hR0 hdiv w hw).trans (by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_left hlog (sq_nonneg R))
  have fullEnergy (L B : ℕ) (w : ℕ → ℝ)
      (hw : ∀ b, |w b| ≤ ArithmeticFunction.vonMangoldt b) :
      energy n (band U L B w) ≤ 2 * x * R^6 := by
    calc
      _ ≤ (x + 1) * (R^3)^2 := energy_le n _ (bound L B w hw)
      _ ≤ (2 * x) * (R^3)^2 := by
        gcongr
        linarith
      _ = _ := by ring
  have diffEnergy (L B : ℕ) (hUL : U ≤ L) (hLB : L ≤ B) (hB : (B : ℝ) ≤ x^(2/3 : ℝ)) :
      energy n (fun m => band U L B ArithmeticFunction.vonMangoldt m - band U L B primeWeight m) ≤
        16 * x^(5/6 : ℝ) * R^7 := by
    have hRoot : Real.sqrt (B : ℝ) ≤ x^(1/3 : ℝ) := by
      refine (Real.sqrt_le_sqrt hB).trans_eq ?_
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx.le]
      norm_num
    have hRootProduct : Real.sqrt x * x^(1/3 : ℝ) = x^(5/6 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx]
      norm_num
    calc
      _ ≤ _ := energy_sub_le n _ _ (bound L B _ abs_mangoldt_le) (bound L B _ abs_primeWeight_le)
      _ ≤ (4 * Real.sqrt x * Real.sqrt B * (Nat.log 2 n : ℝ)) * (2 * R^3)^2 :=
        mul_le_mul_of_nonneg_right (bandSupport n U L B hUL hLB) (sq_nonneg _)
      _ ≤ (4 * Real.sqrt x * x^(1/3 : ℝ) * R) * (2 * R^3)^2 := by gcongr
      _ = _ := by
        rw [show 4 * Real.sqrt x * x^(1/3 : ℝ) = 4 * (Real.sqrt x * x^(1/3 : ℝ)) by ring,
          hRootProduct]
        ring
  have hScaleDiff : scale * x^(5/6 : ℝ) = mass := by
    unfold scale mass
    rw [← Real.rpow_add hx]
    norm_num
  have hScaleFull : scale⁻¹ * x = mass := by
    unfold scale mass
    rw [← Real.rpow_neg hx.le]
    calc
      _ = x^(-(1/12 : ℝ)) * x^(1 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hx]; norm_num
  have hRpow : R^6 ≤ R^7 := pow_le_pow_right₀ hR (by decide)
  have hBudget : (1/2 : ℝ) * (scale * (16 * x^(5/6 : ℝ) * R^7) +
        scale⁻¹ * (2 * x * R^6)) ≤ 9 * mass * R^7 := by
    calc
      _ = (1/2 : ℝ) * (16 * (scale * x^(5/6 : ℝ)) * R^7 +
          2 * (scale⁻¹ * x) * R^6) := by ring
      _ = (1/2 : ℝ) * (16 * mass * R^7 + 2 * mass * R^6) := by rw [hScaleDiff, hScaleFull]
      _ ≤ (1/2 : ℝ) * (16 * mass * R^7 + 2 * mass * R^7) := by gcongr
      _ = _ := by ring
  rw [correlation_sub_both hs]
  refine (norm_add_le _ _).trans ?_
  calc
    _ ≤ 9 * mass * R^7 + 9 * mass * R^7 := by
      apply add_le_add
      · refine (correlation_le_energy hs n _ _ hscale).trans (?_ : _ ≤ _)
        exact le_trans (by gcongr
                           · exact diffEnergy L₁ B₁ hUL₁ hLB₁ hB₁
                           · exact fullEnergy L₂ B₂ _ abs_mangoldt_le) hBudget
      · refine (correlation_le_energy hs n _ _ (inv_pos.mpr hscale)).trans ?_
        rw [inv_inv, add_comm]
        exact le_trans (by gcongr
                           · exact diffEnergy L₂ B₂ hUL₂ hLB₂ hB₂
                           · exact fullEnergy L₁ B₁ _ abs_primeWeight_le) hBudget
    _ = (18 * C^7) * x^(11/12 + η * 7) := by
      unfold mass R
      rw [mul_pow, ← Real.rpow_mul_natCast hx.le]
      calc
        _ = (18 * C^7) * (x^(11/12 : ℝ) * x^(η * (7 : ℕ))) := by ring
        _ = _ := by rw [← Real.rpow_add hx]; norm_num
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 _) (by positivity)
      unfold η
      linarith

open DyadicMixedB4ArcGeometry DyadicMixedB4Scale DyadicMixedB4HighAtoms
open DyadicMixedB4PairIntegral

/-- Specialization to the frozen transition and central bands on the deep minor arcs. -/
theorem transitionCore (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 1 ≤ n →
      ‖correlation (wide n (cutoffB n) (cutoffH n))ᶜ n
          (band (cutoffU n) (lowerCut n) (cutoffB n) ArithmeticFunction.vonMangoldt)
          (band (cutoffU n) (cutoffB n) (highCut n) ArithmeticFunction.vonMangoldt) -
        correlation (wide n (cutoffB n) (cutoffH n))ᶜ n
          (band (cutoffU n) (lowerCut n) (cutoffB n) primeWeight)
          (band (cutoffU n) (cutoffB n) (highCut n) primeWeight)‖ ≤
        K * (n : ℝ)^(11/12 + ε) := by
  obtain ⟨K, hK, h⟩ := quantitative ε hε
  refine ⟨K, hK, ?_⟩
  intro n hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hUL : cutoffU n ≤ lowerCut n :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num))
  have hLB : lowerCut n ≤ cutoffB n :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num))
  have hBH : cutoffB n ≤ highCut n :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num))
  have hB : (cutoffB n : ℝ) ≤ (n : ℝ)^(2/3 : ℝ) :=
    (Nat.floor_le (by positivity : 0 ≤ (n : ℝ)^(1/3 : ℝ))).trans
      (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num))
  have hH : (highCut n : ℝ) ≤ (n : ℝ)^(2/3 : ℝ) := Nat.floor_le (by positivity)
  exact h n _ _ _ _ _ _ hn hUL hLB hB (hUL.trans hLB) hBH hH (wide_measurable ..).compl

end

end Conjectures.Goldbach.Type2PrimePowerRemoval_aux

open Conjectures.Goldbach.Type2PrimePowerRemoval_aux

theorem Conjectures.Goldbach.Type2PrimePowerRemoval (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (n U L₁ B₁ L₂ B₂ : ℕ) (s : Set ℝ),
      1 ≤ n → U ≤ L₁ → L₁ ≤ B₁ → (B₁ : ℝ) ≤ (n : ℝ)^(2/3 : ℝ) →
      U ≤ L₂ → L₂ ≤ B₂ → (B₂ : ℝ) ≤ (n : ℝ)^(2/3 : ℝ) → MeasurableSet s →
      ‖correlation s n (band U L₁ B₁ ArithmeticFunction.vonMangoldt)
                       (band U L₂ B₂ ArithmeticFunction.vonMangoldt) -
        correlation s n (band U L₁ B₁ primeWeight) (band U L₂ B₂ primeWeight)‖ ≤
        K * (n : ℝ)^(11/12 + ε) :=
  quantitative ε hε
