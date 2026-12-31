import ResearchSupport.DeltaGln.DeltaPrimeSquares
import ResearchSupport.DeltaGln.DeltaVarianceFinite
import ResearchSupport.DeltaGln.DeltaVarianceCutoff

/-! The sharp asymptotic for the exact fibre variance of the Ramanujan Δ signs.
The theorem takes the same AnalyticInput that supplies the four original tasks. -/
set_option autoImplicit false
open Finset Filter Asymptotics
open scoped Topology
noncomputable section
namespace GoldbachGL.Variance

theorem mass_eq (n : ℕ) : mass n = primeSquares n := by
  rw [mass, primeSquares, Nat.primesLE_eq_filter_range, sum_filter]
  apply sum_congr rfl
  intro k _
  unfold w
  split_ifs <;> simp

theorem abs_sum_eq (n : ℕ) : (∑ k ∈ range (n+1), |w k|) = Chebyshev.theta n := by
  rw [Chebyshev.theta_eq_sum_primesLE_log, Nat.primesLE_eq_filter_range, sum_filter]
  apply sum_congr rfl
  intro k _
  unfold w
  split_ifs <;> simp [abs_of_nonneg (Real.log_natCast_nonneg k)]

def mean (n : ℕ) : ℝ := mass n / (((n:ℝ)+1) * Real.log n)

theorem mean_limit : Tendsto mean atTop (𝓝 1) := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h₁ : Tendsto (fun n : ℕ => 1 + (n:ℝ)⁻¹) atTop (𝓝 1) := by
    simpa only [Pi.inv_apply, add_zero] using ht.inv_tendsto_atTop.const_add 1
  have hlim := primeSquares_ratio.div h₁ one_ne_zero
  rw [div_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with n hn
  have hp : 0 < (n:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hn
  have hl := Real.log_pos (show (1:ℝ) < n by exact_mod_cast hn)
  rw [Pi.div_apply, mean, mass_eq]
  field_simp

theorem normalized_error {n a H : ℕ} (hn : 1 < n) (ha : 0 < a) (hh : n/(a+1) ≤ H)
    (B : ℕ → ℝ) (hb : ∀ h ∈ Icc 1 H, 0 ≤ B h)
    (hp : ∀ h ∈ Icc 1 H, Prefix w n h (B h)) :
    |V n a / ((a:ℝ)^2 * Real.log n) - (3 + (a:ℝ)⁻¹) / 2 * mean n| ≤
      8 * ((a:ℝ) / n) * mean n +
      16 * (Chebyshev.theta n / n) * ((∑ h ∈ Icc 1 H, B h) / ((a:ℝ) * Real.log n)) := by
  have hn' : 0 < n := Nat.zero_lt_of_lt hn
  have hl := Real.log_pos (show (1:ℝ) < n by exact_mod_cast hn)
  have hs : 0 < (a:ℝ)^2 * Real.log n := by positivity
  have he : (3 + (a:ℝ)⁻¹) / 2 * mean n = center n a / ((a:ℝ)^2 * Real.log n) := by
    unfold center mean
    field_simp
  rw [he, ← sub_div, abs_div, abs_of_pos hs]
  refine (div_le_div_of_nonneg_right (finite_error hn' ha hh B hb hp) hs.le).trans_eq ?_
  rw [abs_sum_eq, add_div]
  unfold mean
  congr 1 <;> field_simp
  ring

/-- This criterion separates the analytic prefix estimate from the choice of
moduli. It is enough that the sum of prefix bounds is o(A(n) log n). -/
theorem ratio_of_prefix {A H : ℕ → ℕ} {B : ℕ → ℕ → ℝ}
    (hA : Tendsto (fun n => (A n:ℝ)) atTop atTop)
    (hs : Tendsto (fun n => (A n:ℝ) / n) atTop (𝓝 0))
    (hc : Tendsto (fun n => (∑ h ∈ Icc 1 (H n), B n h) / ((A n:ℝ) * Real.log n))
      atTop (𝓝 0))
    (hp : ∀ᶠ n in atTop, n/(A n+1) ≤ H n ∧
      (∀ h ∈ Icc 1 (H n), 0 ≤ B n h) ∧ (∀ h ∈ Icc 1 (H n), Prefix w n h (B n h))) :
    Tendsto (fun n => V n (A n) / ((A n:ℝ)^2 * Real.log n)) atTop (𝓝 (3/2)) := by
  have hm := ((hA.inv_tendsto_atTop.const_add 3).div_const 2).mul mean_limit
  rw [add_zero, mul_one] at hm
  have hθ : Tendsto (fun n : ℕ => Chebyshev.theta n / n) atTop (𝓝 1) :=
    Chebyshev.tendsto_theta_div_atTop.comp tendsto_natCast_atTop_atTop
  have he := ((hs.const_mul 8).mul mean_limit).add ((hθ.const_mul 16).mul hc)
  rw [mul_zero, zero_mul, mul_zero, add_zero] at he
  have hd : Tendsto (fun n => V n (A n) / ((A n:ℝ)^2 * Real.log n) -
      (3 + (A n:ℝ)⁻¹) / 2 * mean n) atTop (𝓝 0) := by
    refine (tendsto_zero_iff_abs_tendsto_zero _).mpr
      (squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ he)
    filter_upwards [eventually_gt_atTop 1, hA.eventually (eventually_gt_atTop 0), hp]
      with n hn ha hh
    exact normalized_error hn (by exact_mod_cast ha : 0 < A n) hh.1 (B n) hh.2.1 hh.2.2
  simpa only [Pi.inv_apply, sub_add_cancel, zero_add] using hd.add hm

theorem variance_ratio (hin : AnalyticInput) :
    Tendsto (fun n => V n (Q n) / ((Q n:ℝ)^2 * Real.log n)) atTop (𝓝 (3/2)) := by
  refine ratio_of_prefix (H := fun n => L n ^ 8) (B := fun n _ => cap n)
    (cutoff_large hin) cutoff_small ?_ ?_
  · have ht : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    refine ((budget_over_cutoff hin).div_atTop ht).congr fun n => ?_
    have hc : (Icc 1 (L n ^ 8)).card = L n ^ 8 := by rw [Nat.card_Icc]; omega
    rw [sum_const, hc, nsmul_eq_mul, Nat.cast_pow, div_div]
  · filter_upwards [good_eventually hin] with n hg
    have hn := hg.four
    exact ⟨moduli (by omega) (Nat.lt_succ_self (Q n)), fun _ _ => by unfold cap; positivity,
      hg.pref⟩

/-- Original Goldbach block, all sufficiently large natural n, with the
true fibre sizes (including the residue of 0) and the exact constant 3/2. -/
theorem variance_asymptotic (hin : AnalyticInput) :
    (fun n => V n (Q n)) ~[atTop] (fun n => (3/2:ℝ) * (Q n:ℝ)^2 * Real.log n) := by
  have hne : ∀ᶠ n : ℕ in atTop, (3/2:ℝ) * (Q n:ℝ)^2 * Real.log n ≠ 0 := by
    filter_upwards [good_eventually hin] with n hg
    have hq := hg.cut
    have hl := hg.log
    positivity
  rw [isEquivalent_iff_tendsto_one hne]
  have hlim := (variance_ratio hin).div_const (3/2)
  rw [div_self (by norm_num : (3/2:ℝ) ≠ 0)] at hlim
  refine hlim.congr fun n => ?_
  simp only [Pi.div_apply, div_eq_mul_inv, mul_inv_rev]
  ring

end GoldbachGL.Variance
