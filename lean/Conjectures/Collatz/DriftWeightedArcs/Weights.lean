import Conjectures.Collatz.DriftWeightedArcs.Unit

/- Integer weights are implemented by a sigma type. Scaling floor
   approximations and passing to the limit yields arbitrary real weights. -/
noncomputable section
open Finset Filter
open scoped Topology
namespace DWA

variable {ι : Type} [Fintype ι]

def discrepancy (C : ℝ) (H : ℕ) (x : ι → ℝ) (u : ℝ) (g : ι → ℝ) : ℝ :=
  |∑ i, g i * gap u (x i)| -
    C * ((∑ i, g i) / ((H : ℝ) + 1) +
      ∑ h ∈ Icc 1 H, (1 / (h:ℝ)) * ‖∑ i, (g i : ℂ) * wave h (x i)‖)

private theorem integer_weights {C : ℝ} (et : UnitEstimate C)
    {H : ℕ} (hH : 1 ≤ H) (x : ι → ℝ) {u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) (m : ι → ℕ) :
    discrepancy C H x u (fun i => (m i : ℝ)) ≤ 0 := by
  classical
  have h := et H hH (fun z : Σ i, Fin (m i) => x z.1) u hu hu1
  unfold discrepancy
  apply sub_nonpos.mpr
  simpa only [Fintype.sum_sigma, sum_const, card_univ, Fintype.card_sigma, Nat.cast_sum, Fintype.card_fin, nsmul_eq_mul,
    mul_one, Complex.ofReal_natCast] using h

private theorem scale_down (C : ℝ) (H : ℕ) (x : ι → ℝ) (u : ℝ) (g : ι → ℝ)
    {t : ℝ} (ht : 0 < t) :
    discrepancy C H x u (fun i => g i / t) = discrepancy C H x u g / t := by
  have hs (h : ℕ) : (∑ i, ((g i / t : ℝ) : ℂ) * wave h (x i)) =
      (∑ i, (g i : ℂ) * wave h (x i)) / (t : ℂ) := by
    rw [Finset.sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [Complex.ofReal_div, div_mul_eq_mul_div]
  have hg : (∑ i, g i / t * gap u (x i)) = (∑ i, g i * gap u (x i)) / t := by
    simp_rw [div_mul_eq_mul_div, Finset.sum_div]
  have hn (h : ℕ) :
      1 / (h:ℝ) * ‖∑ i, ((g i / t : ℝ) : ℂ) * wave h (x i)‖ =
      (1 / (h:ℝ) * ‖∑ i, (g i : ℂ) * wave h (x i)‖) / t := by
    rw [hs, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, mul_div_assoc]
  unfold discrepancy
  simp only [hg, hn, abs_div, abs_of_pos ht, ← Finset.sum_div]
  ring

theorem weighted {C : ℝ} (et : UnitEstimate C)
    {H : ℕ} (hH : 1 ≤ H) (x : ι → ℝ) {u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (g : ι → ℝ) (hg : ∀ i, 0 ≤ g i) : discrepancy C H x u g ≤ 0 := by
  let approx := fun (t : ℝ) (i : ι) => (⌊g i * t⌋₊ : ℝ) / t
  have hlim : Tendsto approx atTop (𝓝 g) :=
    tendsto_pi_nhds.mpr fun i => tendsto_nat_floor_mul_div_atTop (hg i)
  have hc : Continuous (discrepancy C H x u) := by
    unfold discrepancy
    fun_prop
  apply le_of_tendsto (hc.continuousAt.tendsto.comp hlim)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  dsimp only [Function.comp_apply, approx]
  rw [scale_down _ _ _ _ _ ht]
  exact div_nonpos_of_nonpos_of_nonneg (integer_weights et hH x hu hu1 _) ht.le

theorem weighted_sum {C : ℝ} (et : UnitEstimate C)
    {H : ℕ} (hH : 1 ≤ H) (O : Finset ℕ) (x : ℕ → ℝ) {u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (g : ℕ → ℝ) (hg : ∀ i ∈ O, 0 ≤ g i) :
    |(∑ i ∈ O.filter (fun i => Int.fract (x i) < u), g i) - u * (∑ i ∈ O, g i)| ≤
      C * ((∑ i ∈ O, g i) / ((H : ℝ) + 1) +
        ∑ h ∈ Icc 1 H, (1 / (h:ℝ)) * ‖∑ i ∈ O, (g i : ℂ) * wave h (x i)‖) := by
  have hh := weighted et hH (fun i : O => x i) hu hu1 (fun i => g i)
    (fun i => hg i i.property)
  unfold discrepancy at hh
  have hsum (h : ℕ) := sum_attach O (fun i => (g i : ℂ) * wave h (x i))
  simp only [← Finset.attach_eq_univ, sum_attach O (fun i => g i * gap u (x i)),
    sum_attach O g, hsum] at hh
  have he : (∑ i ∈ O, g i * gap u (x i)) =
      (∑ i ∈ O.filter (fun i => Int.fract (x i) < u), g i) - u * (∑ i ∈ O, g i) := by
    simp only [gap, mul_sub, mul_ite, mul_one, mul_zero, sum_sub_distrib,
      ← sum_filter, ← sum_mul, mul_comm u]
  rw [he] at hh
  exact sub_nonpos.mp hh

end DWA
end
