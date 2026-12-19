module

public import EHP.PairedSectorDeficit

@[expose] public section
noncomputable section

open Polynomial MeasureTheory Set Finset
open scoped ENNReal

namespace EHP

/-- Count the paired losses over all the translates of one angular sector.
Each direction and each sign of the height occur once. -/
def pairedSectorCount (p : ℂ[X]) (m : ℕ) (t h : ℝ) : ℝ≥0∞ :=
  ∑ k ∈ range m, (missingSlicePair p (t+(k:ℝ)*(Real.pi/m)) h +
    missingSlicePair p (t+(k:ℝ)*(Real.pi/m)) (-h))

private theorem integral_ge_grid_sum (F : ℝ → ℝ≥0∞) (step : ℝ) (hs : 0 ≤ step)
    (N : ℕ) (a : ℕ → ℝ) (ha : ∀ i < N, 0 ≤ a i)
    (bound : ∀ i < N, ∀ x ∈ Ioo ((i:ℝ)*step) (((i+1:ℕ):ℝ)*step),
      ENNReal.ofReal (a i) ≤ F x) :
    ENNReal.ofReal (step * ∑ i ∈ range N, a i) ≤
      ∫⁻ x in Icc (0:ℝ) ((N:ℝ)*step), F x := by
  rw [lintegral_Icc_integer_multiple F step hs N, mul_sum,
    ENNReal.ofReal_sum_of_nonneg (fun i hi => mul_nonneg hs (ha i (mem_range.mp hi)))]
  apply sum_le_sum
  intro i hi
  calc
    ENNReal.ofReal (step * a i) =
        ∫⁻ x in Ioo (0:ℝ) step, ENNReal.ofReal (a i) := by
      rw [setLIntegral_const, Real.volume_Ioo, sub_zero, ENNReal.ofReal_mul hs, mul_comm]
    _ ≤ ∫⁻ x in Ioo (0:ℝ) step, F (x+(i:ℝ)*step) := by
      apply setLIntegral_mono' measurableSet_Ioo
      intro x hx
      apply bound i (mem_range.mp hi)
      simp only [Set.mem_Ioo, Nat.cast_add, Nat.cast_one, add_mul, one_mul] at hx ⊢
      exact ⟨by linarith only [hx.1], by linarith only [hx.2]⟩
    _ = _ := by rw [Measure.restrict_congr_set Ioo_ae_eq_Icc]

/-- An integer lower bound for the intersection losses in the interior of each
angular and height interval gives a real lower bound for the Crofton deficit.
No information at the grid vertices or beyond the last height is required. -/
theorem lineDeficit_ge_sector_grid (p : ℂ[X]) (hp : p.Monic)
    (hn : 2 ≤ p.natDegree) (hc : IsCentered p) (m : ℕ) (hm : 0 < m)
    (N H : ℕ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (cover : (N:ℝ)*a = Real.pi/m) (counts : ℕ → ℕ → ℕ)
    (cell : ∀ i < N, ∀ j < H,
      ∀ t ∈ Ioo ((i:ℝ)*a) (((i+1:ℕ):ℝ)*a),
      ∀ h ∈ Ioo ((j:ℝ)*b) (((j+1:ℕ):ℝ)*b),
        (counts i j : ℝ≥0∞) ≤ pairedSectorCount p m t h) :
    a * ∑ i ∈ range N, (b * ∑ j ∈ range H, (counts i j : ℝ)) ≤ lineDeficit p := by
  let W (t : ℝ) := ∫⁻ h in Ioi (0:ℝ), pairedSectorCount p m t h
  have height (i : ℕ) (hi : i < N) (t : ℝ)
      (ht : t ∈ Ioo ((i:ℝ)*a) (((i+1:ℕ):ℝ)*a)) :
      ENNReal.ofReal (b * ∑ j ∈ range H, (counts i j : ℝ)) ≤ W t := by
    have sub := integral_ge_grid_sum (pairedSectorCount p m t) b hb H
      (fun j => (counts i j : ℝ)) (fun _ _ => Nat.cast_nonneg _) (by
        intro j hj h hh
        simpa only [ENNReal.ofReal_natCast] using cell i hi j hj t ht h hh)
    apply sub.trans
    unfold W
    rw [←Measure.restrict_congr_set Ioc_ae_eq_Icc]
    exact lintegral_mono_set Ioc_subset_Ioi_self
  have angular := integral_ge_grid_sum W a ha N _ (fun i _ =>
    mul_nonneg hb (sum_nonneg (fun j _ => Nat.cast_nonneg (counts i j)))) height
  rw [cover] at angular
  have total := lineDeficit_ge_paired_sector p hp hn hc m hm (pairedSectorCount p m)
    (fun _ _ _ _ => le_rfl)
  exact (ENNReal.ofReal_le_ofReal_iff (lineDeficit_nonneg p hp (by omega))).mp
    (angular.trans total)

end EHP
