import GbUniformGapAllArcsQuadratic

namespace GoldbachFifthBandQuadraticBridge

open Finset Filter MeasureTheory Goldbach GoldbachTwistedMellin DeepThreeQuarters
open GoldbachInteriorAudit GoldbachInteriorAudit.FrozenArcs GoldbachUniformGapAllArcsQuadratic
open scoped Classical Interval Topology

noncomputable def fifthEnd (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (1 / 5 : ℝ)⌋₊

noncomputable def cellRadius (n q : ℕ) : ℝ := innerWidth n / ((q : ℝ) * n)

noncomputable def fifthMask (n q a : ℕ) : Set ℝ :=
  if innerWidth n ≤ (PacketCanonicalDiscrepancy.cutoff n : ℝ) ∧ q ∈ Ioc (narrowLevel n) (fifthEnd n) then
    Set.Ioc ((a : ℝ) / q - cellRadius n q) ((a : ℝ) / q + cellRadius n q)
  else ∅

private theorem fifthMask_measurable (n q a : ℕ) : MeasurableSet (fifthMask n q a) := by
  unfold fifthMask
  split
  · exact measurableSet_Ioc
  · exact MeasurableSet.empty

private theorem fifthMask_radius (n q : ℕ) (_ : q ∈ Icc 1 (PacketCanonicalDiscrepancy.cutoff n))
    (a : ℕ) (t : ℝ) (ht : t ∈ fifthMask n q a) :
    |t - (a : ℝ) / q| ≤ (PacketCanonicalDiscrepancy.cutoff n : ℝ) / ((q : ℝ) * n) := by
  unfold fifthMask at ht
  split at ht
  next hWidth =>
    have hAbs : |t - (a : ℝ) / q| ≤ cellRadius n q :=
      abs_le.mpr ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
    exact hAbs.trans (div_le_div_of_nonneg_right hWidth.1 (by positivity))
  next => exact (Set.notMem_empty t ht).elim

private theorem fifthEnd_le_contour {n : ℕ} (hn : 1 ≤ n) :
    fifthEnd n ≤ PacketCanonicalDiscrepancy.cutoff n := by
  change ⌊(n : ℝ) ^ (1 / 5 : ℝ)⌋₊ ≤ ⌊(n : ℝ) ^ (2 / 7 : ℝ)⌋₊
  exact Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num))

theorem reduced_cell_limits {n q a : ℕ} (hn : 2 ≤ n)
    (hw : innerWidth n ≤ (PacketCanonicalDiscrepancy.cutoff n : ℝ))
    (hq : q ∈ Ioc (narrowLevel n) (fifthEnd n))
    (ha : a ∈ (range (q + 1)).filter (fun a => a.Coprime q)) :
    0 ≤ (a : ℝ) / q - cellRadius n q ∧
      (a : ℝ) / q - cellRadius n q ≤ (a : ℝ) / q + cellRadius n q ∧
      (a : ℝ) / q + cellRadius n q ≤ 1 := by
  have hQ : 1 ≤ narrowLevel n := by
    unfold narrowLevel
    exact one_le_pow₀ (Nat.log_pos (by decide) (by omega))
  have hq₀ : 1 < q := hQ.trans_lt (mem_Ioc.mp hq).1
  obtain ⟨haq, hcop⟩ := mem_filter.mp ha
  have hAle : a ≤ q := Nat.le_of_lt_succ (mem_range.mp haq)
  have ha₀ : 1 ≤ a := by
    by_contra! h
    have haZ : a = 0 := by omega
    change a.gcd q = 1 at hcop
    simp [haZ] at hcop
    omega
  have ha₁ : a < q := by
    by_contra! h
    have haEq : a = q := by omega
    change a.gcd q = 1 at hcop
    simp only [haEq, Nat.gcd_self] at hcop
    omega
  have hqR : 0 < (q : ℝ) := by exact_mod_cast (zero_lt_one.trans hq₀)
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hwN : innerWidth n ≤ (n : ℝ) :=
    hw.trans (by exact_mod_cast (PacketPrincipal.poleCutoff_le n (by omega) :
      PacketCanonicalDiscrepancy.cutoff n ≤ n))
  have hr : cellRadius n q ≤ 1 / (q : ℝ) := by
    unfold cellRadius
    calc
      _ ≤ (n : ℝ) / ((q : ℝ) * n) := div_le_div_of_nonneg_right hwN (by positivity)
      _ = _ := by field_simp
  have hr₀ : 0 ≤ cellRadius n q := by unfold cellRadius innerWidth; positivity
  refine ⟨sub_nonneg.mpr (hr.trans (div_le_div_of_nonneg_right (by exact_mod_cast ha₀) hqR.le)),
    by linarith only [hr₀], ?_⟩
  calc
    _ ≤ (a : ℝ) / q + 1 / (q : ℝ) := by gcongr
    _ = ((a : ℝ) + 1) / q := (add_div _ _ _).symm
    _ ≤ 1 := by
      apply (div_le_iff₀ hqR).mpr
      rw [one_mul]
      exact_mod_cast (by omega : a + 1 ≤ q)

private theorem integral_indicator_cell {lo hi : ℝ} {f : ℝ → ℂ}
    (hlo : 0 ≤ lo) (hle : lo ≤ hi) (hhi : hi ≤ 1) :
    (∫ t in (0 : ℝ)..1, (Set.Ioc lo hi).indicator f t) = ∫ t in lo..hi, f t := by
  have hSub : Set.Ioc lo hi ⊆ Set.Ioc (0 : ℝ) 1 :=
    fun _ ht => ⟨hlo.trans_lt ht.1, ht.2.trans hhi⟩
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le hle,
    integral_indicator measurableSet_Ioc, Measure.restrict_restrict_of_subset hSub]

private theorem continuous_poleSquare (n q a : ℕ) : Continuous (poleSquare n q a) := by
  have hW (w : ℕ → ℝ) : Continuous (weightedSum n w) := by
    unfold weightedSum
    exact continuous_finsetSum _ (fun _ _ => by fun_prop)
  have hShift : Continuous (fun t : ℝ => t - (a : ℝ) / q) := by fun_prop
  have hPhase : Continuous (fun t : ℝ => W7.phase (-(n : ℝ) * t)) := by
    unfold W7.phase
    fun_prop
  unfold poleSquare PacketNarrowContour.fullPole
  exact (((hW _).sub (((hW _).const_mul _).comp hShift)).pow 2).mul hPhase

set_option maxHeartbeats 1200000 in
theorem fifthBand_integral_eq_masked {n : ℕ} (hn : 2 ≤ n)
    (hw : innerWidth n ≤ (PacketCanonicalDiscrepancy.cutoff n : ℝ)) :
    (∑ q ∈ Ioc (narrowLevel n) (fifthEnd n), ∑ a ∈ (range (q + 1)).filter (fun a => a.Coprime q),
      ∫ t in (a : ℝ) / q - cellRadius n q..(a : ℝ) / q + cellRadius n q, poleSquare n q a t) =
    ∫ t in (0 : ℝ)..1, ∑ q ∈ Icc 1 (PacketCanonicalDiscrepancy.cutoff n),
      ∑ a ∈ (range (q + 1)).filter (fun a => a.Coprime q),
        (fifthMask n q a).indicator (poleSquare n q a) t := by
  let Q := Icc 1 (PacketCanonicalDiscrepancy.cutoff n)
  let B := Ioc (narrowLevel n) (fifthEnd n)
  let A (q : ℕ) := (range (q + 1)).filter (fun a => a.Coprime q)
  let f (q a : ℕ) := (fifthMask n q a).indicator (poleSquare n q a)
  have hSub : B ⊆ Q := fun q hq => mem_Icc.mpr
    ⟨by have := (mem_Ioc.mp hq).1; omega, (mem_Ioc.mp hq).2.trans (fifthEnd_le_contour (by omega))⟩
  have hf (q a : ℕ) : IntervalIntegrable (f q a) volume 0 1 := by
    have h := (continuous_poleSquare n q a).intervalIntegrable (μ := volume) (0 : ℝ) 1
    exact ⟨h.1.indicator (fifthMask_measurable n q a), h.2.indicator (fifthMask_measurable n q a)⟩
  have hOuter (q : ℕ) : IntervalIntegrable (fun t => ∑ a ∈ A q, f q a t) volume 0 1 := by
    simpa only [sum_fn] using IntervalIntegrable.sum (A q) (fun a _ => hf q a)
  have hInner (q : ℕ) : (∫ t in (0 : ℝ)..1, ∑ a ∈ A q, f q a t) =
      ∑ a ∈ A q, ∫ t in (0 : ℝ)..1, f q a t :=
    intervalIntegral.integral_finsetSum (fun a _ => hf q a)
  change _ = ∫ t in (0 : ℝ)..1, ∑ q ∈ Q, ∑ a ∈ A q, f q a t
  rw [intervalIntegral.integral_finsetSum (fun q _ => hOuter q)]
  simp_rw [hInner]
  calc
    _ = ∑ q ∈ B, ∑ a ∈ A q, ∫ t in (0 : ℝ)..1, f q a t := by
      refine sum_congr rfl fun q hq => sum_congr rfl fun a ha => ?_
      obtain ⟨hLo, hLe, hHi⟩ := reduced_cell_limits hn hw hq ha
      have hChoice : innerWidth n ≤ (PacketCanonicalDiscrepancy.cutoff n : ℝ) ∧
          q ∈ Ioc (narrowLevel n) (fifthEnd n) := ⟨hw, hq⟩
      unfold f fifthMask
      rw [ite_eq_left hChoice]
      exact (integral_indicator_cell hLo hLe hHi (f := poleSquare n q a)).symm
    _ = _ := by
      apply sum_subset hSub
      intro q _ hnq
      have hChoice : ¬ (innerWidth n ≤ (PacketCanonicalDiscrepancy.cutoff n : ℝ) ∧
          q ∈ Ioc (narrowLevel n) (fifthEnd n)) := fun h => hnq h.2
      simp only [f, fifthMask, ite_eq_right hChoice, Set.indicator_empty,
        intervalIntegral.integral_zero, Finset.sum_const_zero]

theorem eventually_fifthBand_pole_square_small (hGap : uniformPrimitiveNonprincipalGap)
    {e : ℝ} (he : 0 < e) :
    ∀ᶠ n : ℕ in atTop,
      ‖∑ q ∈ Ioc (narrowLevel n) (fifthEnd n), ∑ a ∈ (range (q + 1)).filter (fun a => a.Coprime q),
        ∫ t in (a : ℝ) / q - cellRadius n q..(a : ℝ) / q + cellRadius n q, poleSquare n q a t‖ ≤
      e * (n : ℝ) := by
  filter_upwards [eventually_ge_atTop (2 : ℕ), inner_width_le_contour_cutoff,
    eventually_poleSquare_integral_le he hGap fifthMask fifthMask_measurable fifthMask_radius]
    with n hn hw h
  rw [fifthBand_integral_eq_masked hn hw]
  exact h

#print axioms fifthBand_integral_eq_masked
#print axioms eventually_fifthBand_pole_square_small

end GoldbachFifthBandQuadraticBridge
