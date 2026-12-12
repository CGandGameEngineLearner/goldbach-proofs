import Mathlib
import Conjectures.Goldbach.FrontierType2B2B4

open Classical Finset MeasureTheory
open DyadicMixedB4Geometric DyadicMixedB4ArcGeometry DyadicMixedB4ArcCenters
open DyadicMixedB4ArcDecomposition

namespace Conjectures.Goldbach.Type2PeriodicArcDiagonal_aux

noncomputable section

/-- The equally spaced arcs of denominator `q`, with the endpoints continued periodically. -/
def denominatorArcs (q : ℕ) (width : ℝ) : Set ℝ :=
  {t | ∃ a : ℤ, |(q : ℝ) * t - (a : ℝ)| ≤ width}

/-- Count the lifts landing on one denominator grid. The numerator and lift index
combine to a single integer in an interval of length `2 * d * width`. -/
theorem denominatorLiftCount {d q : ℕ} (hd : 0 < d) (hq : d.Coprime q)
    (width : ℝ) (hw : 0 ≤ width) (u : ℝ) :
    (((range d).filter (fun j : ℕ => (u + (j : ℝ)) / d ∈ denominatorArcs q width)).card : ℝ) ≤
      2 * (d : ℝ) * width + 1 := by
  classical
  let lifts := (range d).filter (fun j : ℕ => (u + (j : ℝ)) / d ∈ denominatorArcs q width)
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have witness (j : ℕ) (hj : j ∈ lifts) : ∃ a : ℤ,
      |(q : ℝ) * ((u + (j : ℝ)) / d) - (a : ℝ)| ≤ width := (mem_filter.mp hj).2
  let numerator (j : ℕ) : ℤ := if hj : j ∈ lifts then (witness j hj).choose else 0
  let code (j : ℕ) : ℤ := (q : ℤ) * (j : ℤ) - (d : ℤ) * numerator j
  let lower := -(q : ℝ) * u - (d : ℝ) * width
  let upper := -(q : ℝ) * u + (d : ℝ) * width
  have hcode (j : ℕ) (hj : j ∈ lifts) : code j ∈ Icc ⌈lower⌉ ⌊upper⌋ := by
    have hn : |(q : ℝ) * ((u + (j : ℝ)) / d) - (numerator j : ℝ)| ≤ width := by
      simpa only [numerator, dite_eq_left hj] using (witness j hj).choose_spec
    have scaled (a : ℝ) :
        (d : ℝ) * ((q : ℝ) * ((u + (j : ℝ)) / d) - a) =
          (q : ℝ) * u + (q : ℝ) * (j : ℝ) - (d : ℝ) * a := by
      field_simp
    obtain ⟨hl, hu⟩ := abs_le.mp hn
    have hl' := mul_le_mul_of_nonneg_left hl hdR.le
    have hu' := mul_le_mul_of_nonneg_left hu hdR.le
    rw [scaled] at hl' hu'
    rw [mem_Icc, Int.ceil_le, Int.le_floor]
    push_cast [code]
    exact ⟨by linarith [hl'], by linarith [hu']⟩
  have hinj : Set.InjOn code (↑lifts : Set ℕ) := by
    intro j hj k hk hEq
    have hjd := mem_range.mp (mem_filter.mp (show j ∈ lifts from hj)).1
    have hkd := mem_range.mp (mem_filter.mp (show k ∈ lifts from hk)).1
    have hdvd : (d : ℤ) ∣ (q : ℤ) * ((j : ℤ) - (k : ℤ)) := by
      refine ⟨numerator j - numerator k, ?_⟩
      dsimp only [code] at hEq
      linarith only [hEq, mul_sub (q : ℤ) (j : ℤ) (k : ℤ),
        mul_sub (d : ℤ) (numerator j) (numerator k)]
    have hgcd : Int.gcd (d : ℤ) (q : ℤ) = 1 := by simpa using hq
    have hdiff := Int.dvd_of_dvd_mul_right_of_gcd_one hdvd hgcd
    have hsmall : |(j : ℤ) - (k : ℤ)| < (d : ℤ) := by
      rw [abs_lt]
      exact ⟨by omega, by omega⟩
    have heq : (j : ℤ) - (k : ℤ) = 0 := by
      by_contra hne
      have habs := Int.natAbs_le_of_dvd_ne_zero hdiff hne
      rw [Int.natAbs_natCast] at habs
      omega
    omega
  have hle : lifts.card ≤ (Icc ⌈lower⌉ ⌊upper⌋).card :=
    Finset.card_le_card_of_injOn code hcode hinj
  by_cases hEnds : ⌈lower⌉ ≤ ⌊upper⌋ + 1
  · have hCard : (((Icc ⌈lower⌉ ⌊upper⌋).card : ℕ) : ℤ) = ⌊upper⌋ + 1 - ⌈lower⌉ :=
      Int.card_Icc_of_le _ _ hEnds
    have hCardR : ((Icc ⌈lower⌉ ⌊upper⌋).card : ℝ) =
        (⌊upper⌋ : ℝ) + 1 - (⌈lower⌉ : ℝ) := by exact_mod_cast hCard
    change (lifts.card : ℝ) ≤ _
    calc
      _ ≤ ((Icc ⌈lower⌉ ⌊upper⌋).card : ℝ) := by exact_mod_cast hle
      _ ≤ _ := by rw [hCardR]; linarith [Int.floor_le upper, Int.le_ceil lower]
  · have hempty : Icc ⌈lower⌉ ⌊upper⌋ = ∅ :=
      Finset.Icc_eq_empty (by omega)
    rw [hempty, card_empty] at hle
    change (lifts.card : ℝ) ≤ _
    rw [Nat.eq_zero_of_le_zero hle, Nat.cast_zero]
    positivity

/-- The bound adds over denominators, even if the arcs overlap. -/
theorem arcLiftCount {d B : ℕ} (hd : 0 < d) (hc : ∀ q ∈ Icc 1 B, d.Coprime q)
    (width : ℝ) (hw : 0 ≤ width) (s : Set ℝ)
    (hcover : ∀ t ∈ s, ∃ q ∈ Icc 1 B, t ∈ denominatorArcs q width) (u : ℝ) :
    (((range d).filter (fun j : ℕ => (u + (j : ℝ)) / d ∈ s)).card : ℝ) ≤
      (B : ℝ) * (2 * (d : ℝ) * width + 1) := by
  classical
  let lifts (q : ℕ) := (range d).filter (fun j : ℕ => (u + (j : ℝ)) / d ∈ denominatorArcs q width)
  have hsub : (range d).filter (fun j : ℕ => (u + (j : ℝ)) / d ∈ s) ⊆
      (Icc 1 B).biUnion lifts := by
    intro j hj
    obtain ⟨hjRange, ht⟩ := mem_filter.mp hj
    obtain ⟨q, hq, ha⟩ := hcover _ ht
    exact mem_biUnion.mpr ⟨q, hq, mem_filter.mpr ⟨hjRange, ha⟩⟩
  have hcard := (card_le_card hsub).trans (card_biUnion_le (s := Icc 1 B) (t := lifts))
  calc
    _ ≤ ∑ q ∈ Icc 1 B, ((lifts q).card : ℝ) := by exact_mod_cast hcard
    _ ≤ ∑ _q ∈ Icc 1 B, (2 * (d : ℝ) * width + 1) :=
      sum_le_sum (fun q hq => denominatorLiftCount hd (hc q hq) width hw u)
    _ = _ := by simp only [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]

/-- Partition the unit interval into the `d` affine lifts of the unit interval. -/
theorem integralLifts {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} (hd : 0 < d) (g : ℝ → E)
    (hg : ∀ a b : ℝ, IntervalIntegrable g volume a b) :
    (∫ t in (0 : ℝ)..1, g t) = (d : ℝ)⁻¹ •
      ∑ j ∈ range d, ∫ u in (0 : ℝ)..1, g ((u + (j : ℝ)) / d) := by
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hsplit := intervalIntegral.sum_integral_adjacent_intervals
    (a := fun j : ℕ => (j : ℝ) / d) (n := d) (f := g) (μ := volume)
    (fun j _ => hg _ _)
  simp only [Nat.cast_zero, zero_div, div_self hdR] at hsplit
  rw [← hsplit, smul_sum]
  apply sum_congr rfl
  intro j _
  have hlift := intervalIntegral.inv_smul_integral_comp_add_div
    (a := (0 : ℝ) + j) (b := (1 : ℝ) + j) (f := g) (d : ℝ) 0
  rw [← intervalIntegral.integral_comp_add_right] at hlift
  simpa only [zero_add, Nat.cast_add, Nat.cast_one, add_comm (1 : ℝ)] using hlift.symm

/-- An arc mask captures only a controlled fraction of the mass of a function
with frequencies divisible by `d`. The estimate uses the full absolute mass. -/
theorem arcMass {d B : ℕ} (hd : 0 < d) (hc : ∀ q ∈ Icc 1 B, d.Coprime q)
    (width : ℝ) (hw : 0 ≤ width) (s : Set ℝ) (hs : MeasurableSet s)
    (hcover : ∀ t ∈ s, ∃ q ∈ Icc 1 B, t ∈ denominatorArcs q width)
    (f : ℝ → ℝ) (hf : Continuous f) (hp : Function.Periodic f 1) (hnon : ∀ u, 0 ≤ f u) :
    (∫ t in (0 : ℝ)..1, s.indicator (fun x => f ((d : ℝ) * x)) t) ≤
      ((B : ℝ) * (2 * width + 1 / d)) * (∫ u in (0 : ℝ)..1, f u) := by
  classical
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  let g := s.indicator (fun t => f ((d : ℝ) * t))
  have hgi (a b : ℝ) : IntervalIntegrable g volume a b := by
    have hcont : Continuous (fun t : ℝ => f ((d : ℝ) * t)) := by fun_prop
    have hi := hcont.intervalIntegrable (μ := volume) a b
    exact ⟨hi.1.indicator hs, hi.2.indicator hs⟩
  rw [show (fun t => s.indicator (fun x => f ((d : ℝ) * x)) t) = g from rfl,
    integralLifts hd g hgi, smul_eq_mul]
  let term (j : ℕ) (u : ℝ) := g ((u + (j : ℝ)) / d)
  change (d : ℝ)⁻¹ * (∑ j ∈ range d, ∫ u in (0 : ℝ)..1, term j u) ≤ _
  have termInt (j : ℕ) : IntervalIntegrable (term j) volume 0 1 := by
    have hpre : MeasurableSet ((fun u : ℝ => (u + (j : ℝ)) / d) ⁻¹' s) :=
      (continuous_id.add continuous_const |>.div_const (d : ℝ)).measurable hs
    change IntervalIntegrable (((fun u : ℝ => (u + (j : ℝ)) / d) ⁻¹' s).indicator
      (fun u => f ((d : ℝ) * ((u + (j : ℝ)) / d)))) volume 0 1
    have hcont : Continuous (fun u : ℝ => f ((d : ℝ) * ((u + (j : ℝ)) / d))) := by fun_prop
    have hi := hcont.intervalIntegrable (μ := volume) 0 1
    exact ⟨hi.1.indicator hpre, hi.2.indicator hpre⟩
  rw [← intervalIntegral.integral_finsetSum (fun j _ => termInt j)]
  have pointwise (u : ℝ) : (∑ j ∈ range d, term j u) ≤
      ((B : ℝ) * (2 * (d : ℝ) * width + 1)) * f u := by
    have hterm (j : ℕ) : term j u = if (u + (j : ℝ)) / d ∈ s then f u else 0 := by
      by_cases hmem : (u + (j : ℝ)) / d ∈ s
      · simp only [term, g, Set.indicator_of_mem hmem, ite_eq_left hmem]
        rw [show (d : ℝ) * ((u + (j : ℝ)) / d) = u + j by field_simp]
        simpa using hp.nsmul j u
      · simp [term, g, hmem]
    simp only [hterm, ← sum_filter, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (arcLiftCount hd hc width hw s hcover u) (hnon u)
  have hInt := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
    (IntervalIntegrable.sum (range d) (fun j _ => termInt j))
    (hf.intervalIntegrable 0 1 |>.const_mul ((B : ℝ) * (2 * (d : ℝ) * width + 1)))
    (fun u _ => by simpa only [Finset.sum_apply] using pointwise u)
  simp only [Finset.sum_apply, intervalIntegral.integral_const_mul] at hInt
  refine (mul_le_mul_of_nonneg_left hInt (inv_nonneg.mpr hdR.le)).trans_eq ?_
  field_simp

/-- A fixed Fourier coefficient of a dilated periodic function vanishes unless
the dilation divides the target. -/
theorem fullCircleZero {d n : ℕ} (hd : 0 < d) (hnd : ¬ d ∣ n)
    (f : ℝ → ℂ) (hp : Function.Periodic f 1) :
    (∫ t in (0 : ℝ)..1, f ((d : ℝ) * t) * phase (-(n : ℝ) * t)) = 0 := by
  let g (t : ℝ) := f ((d : ℝ) * t) * phase (-(n : ℝ) * t)
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hphase (x : ℝ) (k : ℕ) : phase (x - (k : ℝ)) = phase x := by
    have h := phase_add (x - k) (k : ℝ)
    rw [phase_nat, mul_one, sub_add_cancel] at h
    exact h.symm
  have hper : Function.Periodic g 1 := by
    intro t
    dsimp [g]
    rw [show (d : ℝ) * (t + 1) = (d : ℝ) * t + d by ring,
      show -(n : ℝ) * (t + 1) = -(n : ℝ) * t - n by ring, hphase]
    congr 1
    simpa using hp.nsmul d ((d : ℝ) * t)
  let shift := (1 : ℝ) / d
  let z := phase (-(n : ℝ) * shift)
  have hequal (t : ℝ) : g (t + shift) = z * g t := by
    dsimp only [g, z]
    have harg : (d : ℝ) * (t + shift) = (d : ℝ) * t + 1 := by
      dsimp [shift]
      field_simp
    rw [harg, hp, mul_add, phase_add]
    ring
  have hz : z ≠ 1 := by
    intro heq
    have hunit := phase_add (-(n : ℝ) * shift) ((n : ℝ) / d)
    change phase (-(n : ℝ) * shift + (n : ℝ) / d) = z * phase ((n : ℝ) / d) at hunit
    rw [show -(n : ℝ) * shift + (n : ℝ) / d = 0 by simp [shift, div_eq_mul_inv],
      show phase (0 : ℝ) = 1 from by simpa using phase_nat 0, heq, one_mul] at hunit
    apply hnd
    apply (Complex.exp_two_pi_mul_I_mul_div_eq_one_iff hd.ne').mp
    convert hunit.symm using 1
    unfold phase
    congr 1
    push_cast
    ring
  have hShift : (∫ t in (0 : ℝ)..1, g t) = z * (∫ t in (0 : ℝ)..1, g t) := by
    calc
      _ = ∫ t in shift..1 + shift, g t := by
        simpa [add_comm (1 : ℝ)] using hper.intervalIntegral_add_eq 0 shift
      _ = ∫ t in (0 : ℝ)..1, g (t + shift) := by
        rw [intervalIntegral.integral_comp_add_right, zero_add]
      _ = _ := by simp only [hequal, intervalIntegral.integral_const_mul]
  change (∫ t in (0 : ℝ)..1, g t) = 0
  apply (mul_eq_zero.mp (show (1 - z) * (∫ t in (0 : ℝ)..1, g t) = 0 by
    rw [sub_mul, one_mul, ← hShift, sub_self])).resolve_left
  exact sub_ne_zero.mpr hz.symm

/-- Every official wide arc lies inside the corresponding complete denominator grid. -/
theorem wideCover {n B H : ℕ} (hn : 0 < n) :
    ∀ t ∈ wide n B H, ∃ q ∈ Icc 1 B, t ∈ denominatorArcs q ((H : ℝ) / n) := by
  intro t ht
  obtain ⟨q, a, hq, hB, _, _, ht⟩ := ht
  refine ⟨q, mem_Icc.mpr ⟨hq, hB⟩, (a : ℤ), ?_⟩
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have h := mul_le_mul_of_nonneg_left ht hqR.le
  push_cast
  calc
    _ = (q : ℝ) * |t - (a : ℝ) / q| := by
      rw [show (q : ℝ) * t - a = (q : ℝ) * (t - (a : ℝ) / q) by field_simp,
        abs_mul, abs_of_pos hqR]
    _ ≤ (q : ℝ) * ((H : ℝ) / ((q : ℝ) * n)) := h
    _ = (H : ℝ) / n := by field_simp

end

end Conjectures.Goldbach.Type2PeriodicArcDiagonal_aux

namespace Conjectures.Goldbach

open Type2PeriodicArcDiagonal_aux

set_option maxHeartbeats 1000000 in
/-- The minor-arc contribution of any dilated periodic function is bounded by
its full mass when the dilation divides the target, plus its wide-arc mass. -/
theorem Type2PeriodicArcDiagonal {n B H d : ℕ}
    (hn : 0 < n) (hd : d.Prime) (hB : B < d)
    (f : ℝ → ℂ) (hf : Continuous f) (hp : Function.Periodic f 1) :
    ‖∫ t in (0 : ℝ)..1, (wide n B H)ᶜ.indicator
      (fun x => f ((d : ℝ) * x) * phase (-(n : ℝ) * x)) t‖ ≤
      ((if d ∣ n then (1 : ℝ) else 0) + (B : ℝ) * (2 * (H : ℝ) / n + 1 / d)) *
        (∫ u in (0 : ℝ)..1, ‖f u‖) := by
  let g (t : ℝ) := f ((d : ℝ) * t) * phase (-(n : ℝ) * t)
  let s := wide n B H
  have hg : Continuous g := by unfold g phase; fun_prop
  have hs : MeasurableSet s := wide_measurable n B H
  have hc (q : ℕ) (hq : q ∈ Icc 1 B) : d.Coprime q :=
    (hd.coprime_iff_not_dvd).2 (fun h =>
      (not_lt_of_ge (Nat.le_of_dvd (mem_Icc.mp hq).1 h)) ((mem_Icc.mp hq).2.trans_lt hB))
  have hnorm (t : ℝ) : ‖g t‖ = ‖f ((d : ℝ) * t)‖ := by simp [g]
  have hNormPeriodic : Function.Periodic (fun u => ‖f u‖) 1 := fun u => by simp [hp u]
  have hW : ‖∫ t in (0 : ℝ)..1, s.indicator g t‖ ≤
      ((B : ℝ) * (2 * (H : ℝ) / n + 1 / d)) * (∫ u in (0 : ℝ)..1, ‖f u‖) := by
    refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
    simp only [norm_indicator_eq_indicator_norm, hnorm, mul_div_assoc]
    exact arcMass hd.pos hc _ (by positivity) s hs (wideCover hn)
      _ hf.norm hNormPeriodic (fun u => norm_nonneg (f u))
  have hF : ‖∫ t in (0 : ℝ)..1, g t‖ ≤
      (if d ∣ n then (1 : ℝ) else 0) * (∫ u in (0 : ℝ)..1, ‖f u‖) := by
    split_ifs with hdn
    · have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne_zero
      refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans_eq ?_
      simp only [hnorm, one_mul]
      have hcont : Continuous (fun t : ℝ => ‖f ((d : ℝ) * t)‖) := by fun_prop
      rw [integralLifts hd.pos (fun t => ‖f ((d : ℝ) * t)‖)
        (fun a b => hcont.intervalIntegrable a b)]
      have hval (j : ℕ) (u : ℝ) : ‖f ((d : ℝ) * ((u + (j : ℝ)) / d))‖ = ‖f u‖ := by
        rw [show (d : ℝ) * ((u + (j : ℝ)) / d) = u + j by field_simp]
        simpa using hNormPeriodic.nsmul j u
      simp only [hval, sum_const, card_range, nsmul_eq_mul, smul_eq_mul]
      rw [← mul_assoc, inv_mul_cancel₀ hdR, one_mul]
    · rw [show (∫ t in (0 : ℝ)..1, g t) = 0 from fullCircleZero hd.pos hdn f hp]
      simp
  have hSplit : (∫ t in (0 : ℝ)..1, sᶜ.indicator g t) =
      (∫ t in (0 : ℝ)..1, g t) - (∫ t in (0 : ℝ)..1, s.indicator g t) := by
    rw [← intervalIntegral.integral_sub (hg.intervalIntegrable 0 1)
      (indicator_intervalIntegrable hg hs)]
    apply intervalIntegral.integral_congr
    intro t _
    by_cases hm : t ∈ s
    · simp [Set.indicator_of_mem hm, Set.indicator_of_notMem (show t ∉ sᶜ from by simpa)]
    · simp [Set.indicator_of_notMem hm, Set.indicator_of_mem (show t ∈ sᶜ from hm)]
  change ‖∫ t in (0 : ℝ)..1, sᶜ.indicator g t‖ ≤ _
  rw [hSplit, add_mul]
  exact (norm_sub_le _ _).trans (add_le_add hF hW)

end Conjectures.Goldbach

namespace Conjectures.Goldbach.Type2PeriodicArcDiagonal_aux

/-- Summing the coincident-prime terms over a dyadic interval costs one copy of
the wide-arc factor, plus the divisor-count contribution from the full circle. -/
theorem dyadicDiagonal {n B H P : ℕ} (hn : 0 < n) (hP : B < P)
    (f : ℕ → ℝ → ℂ) (hf : ∀ p, Continuous (f p)) (hper : ∀ p, Function.Periodic (f p) 1)
    (energy : ℝ) (he : 0 ≤ energy)
    (hmass : ∀ p ∈ (Ico P (2 * P)).filter Nat.Prime,
      (∫ u in (0 : ℝ)..1, ‖f p u‖) ≤ energy / (p : ℝ)) :
    (∑ p ∈ (Ico P (2 * P)).filter Nat.Prime,
      ‖∫ t in (0 : ℝ)..1, (wide n B H)ᶜ.indicator
        (fun x => f p ((p : ℝ) * x) * phase (-(n : ℝ) * x)) t‖) ≤
      ((n.divisors.card : ℝ) / P + (B : ℝ) * (2 * (H : ℝ) / n + 1 / P)) * energy := by
  classical
  let primes := (Ico P (2 * P)).filter Nat.Prime
  let w := (B : ℝ) * (2 * (H : ℝ) / n + 1 / P)
  have hPR : (0 : ℝ) < P := by exact_mod_cast (show 0 < P by omega)
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hbound (p : ℕ) (hp : p ∈ primes) :
      ‖∫ t in (0 : ℝ)..1, (wide n B H)ᶜ.indicator
        (fun x => f p ((p : ℝ) * x) * phase (-(n : ℝ) * x)) t‖ ≤
        ((if p ∣ n then (1 : ℝ) else 0) + w) * (energy / (P : ℝ)) := by
    obtain ⟨hpRange, hpPrime⟩ := mem_filter.mp hp
    have hpR : (0 : ℝ) < p := by exact_mod_cast hpPrime.pos
    have hPp := (mem_Ico.mp hpRange).1
    have hPpR : (P : ℝ) ≤ p := by exact_mod_cast hPp
    have hMass := (hmass p hp).trans (div_le_div_of_nonneg_left he hPR hPpR)
    have hNon : (0 : ℝ) ≤ if p ∣ n then 1 else 0 := by split_ifs <;> norm_num
    have hWidth : (B : ℝ) * (2 * (H : ℝ) / n + 1 / p) ≤ w := by
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (div_le_div_of_nonneg_left zero_le_one hPR hPpR)) (Nat.cast_nonneg B)
    exact (Conjectures.Goldbach.Type2PeriodicArcDiagonal hn hpPrime (hP.trans_le hPp) _ (hf p)
      (hper p)).trans (mul_le_mul (add_le_add le_rfl hWidth) hMass
        (intervalIntegral.integral_nonneg zero_le_one (fun u _ => norm_nonneg (f p u)))
        (add_nonneg hNon hw))
  have hCount : primes.card ≤ P := by
    have h := card_filter_le (s := Ico P (2 * P)) (p := Nat.Prime)
    rw [Nat.card_Ico, show 2 * P - P = P by omega] at h
    exact h
  have hDivCount : (primes.filter (fun p => p ∣ n)).card ≤ n.divisors.card := by
    apply card_le_card
    intro p hp
    exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hp).2, hn.ne'⟩
  calc
    _ ≤ ∑ p ∈ primes, ((if p ∣ n then (1 : ℝ) else 0) + w) * (energy / (P : ℝ)) :=
      sum_le_sum hbound
    _ = (((primes.filter (fun p => p ∣ n)).card : ℝ) + (primes.card : ℝ) * w) *
        (energy / (P : ℝ)) := by
      rw [← sum_mul, sum_add_distrib, ← sum_filter]
      simp
    _ ≤ ((n.divisors.card : ℝ) + (P : ℝ) * w) * (energy / (P : ℝ)) := by
      apply mul_le_mul_of_nonneg_right _ (div_nonneg he hPR.le)
      exact add_le_add (by exact_mod_cast hDivCount)
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hCount) hw)
    _ = _ := by
      change ((n.divisors.card : ℝ) + (P : ℝ) * w) * (energy / (P : ℝ)) =
        ((n.divisors.card : ℝ) / P + w) * energy
      field_simp

/-- The product of two Fourier polynomials of degree at most `m`, with all
coefficients bounded by `W`, has absolute integral at most `(m + 1) * W^2`. -/
theorem polynomialMass (m : ℕ) (a b : ℕ → ℂ) {W : ℝ}
    (ha : ∀ j ≤ m, ‖a j‖ ≤ W) (hb : ∀ j ≤ m, ‖b j‖ ≤ W) :
    (∫ u in (0 : ℝ)..1, ‖plainPolynomial m a u * plainPolynomial m b u‖) ≤
      ((m : ℝ) + 1) * W ^ 2 := by
  have normBound (c : ℕ → ℂ) (hc : ∀ j ≤ m, ‖c j‖ ≤ W) :
      (∫ u in (0 : ℝ)..1, ‖plainPolynomial m c u‖ ^ 2) ≤ ((m : ℝ) + 1) * W ^ 2 := by
    have parseval := shiftedPolynomial_parseval m c
    simp only [norm_shiftedPolynomial_eq] at parseval
    rw [parseval]
    calc
      _ ≤ ∑ _j ∈ range (m + 1), W ^ 2 := by
        apply sum_le_sum
        intro j hj
        exact pow_le_pow_left₀ (norm_nonneg _) (hc j (Nat.le_of_lt_succ (mem_range.mp hj))) 2
      _ = _ := by simp
  have hca : Continuous (plainPolynomial m a) := by unfold plainPolynomial phase; fun_prop
  have hcb : Continuous (plainPolynomial m b) := by unfold plainPolynomial phase; fun_prop
  have haInt : IntervalIntegrable (fun u => ‖plainPolynomial m a u‖ ^ 2) volume 0 1 :=
    (hca.norm.pow 2).intervalIntegrable 0 1
  have hbInt : IntervalIntegrable (fun u => ‖plainPolynomial m b u‖ ^ 2) volume 0 1 :=
    (hcb.norm.pow 2).intervalIntegrable 0 1
  have h : (∫ u in (0 : ℝ)..1, ‖plainPolynomial m a u * plainPolynomial m b u‖) ≤
      ∫ u in (0 : ℝ)..1, (1 / 2 : ℝ) * (‖plainPolynomial m a u‖ ^ 2 + ‖plainPolynomial m b u‖ ^ 2) := by
    apply intervalIntegral.integral_mono_on zero_le_one
      ((hca.mul hcb).norm.intervalIntegrable 0 1) ((haInt.add hbInt).const_mul _)
    intro u _
    change ‖plainPolynomial m a u * plainPolynomial m b u‖ ≤ _
    rw [norm_mul]
    nlinarith [sq_nonneg (‖plainPolynomial m a u‖ - ‖plainPolynomial m b u‖)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add haInt hbInt] at h
  linarith [normBound a ha, normBound b hb]

theorem polynomialPeriodic (m : ℕ) (a : ℕ → ℂ) : Function.Periodic (plainPolynomial m a) 1 := by
  intro u
  unfold plainPolynomial
  apply sum_congr rfl
  intro j _
  rw [mul_add, mul_one, phase_add, phase_nat, mul_one]

/-- The large-prime diagonal bound for arbitrary bounded band coefficients.
The two bands may choose their coefficients independently for every prime. -/
theorem polynomialDiagonal {n B H P : ℕ} (hn : 0 < n) (hP : B < P) (hN : 2 * P ≤ n)
    (a b : ℕ → ℕ → ℂ) {W : ℝ}
    (ha : ∀ p j, j ≤ n / p → ‖a p j‖ ≤ W) (hb : ∀ p j, j ≤ n / p → ‖b p j‖ ≤ W) :
    (∑ p ∈ (Ico P (2 * P)).filter Nat.Prime,
      ‖∫ t in (0 : ℝ)..1, (wide n B H)ᶜ.indicator
        (fun x => plainPolynomial (n / p) (a p) ((p : ℝ) * x) *
          plainPolynomial (n / p) (b p) ((p : ℝ) * x) * phase (-(n : ℝ) * x)) t‖) ≤
      ((n.divisors.card : ℝ) / P + (B : ℝ) * (2 * (H : ℝ) / n + 1 / P)) *
        (2 * (n : ℝ) * W ^ 2) := by
  let f (p : ℕ) (x : ℝ) := plainPolynomial (n / p) (a p) x * plainPolynomial (n / p) (b p) x
  have hf (p : ℕ) : Continuous (f p) := by unfold f plainPolynomial phase; fun_prop
  have hper (p : ℕ) : Function.Periodic (f p) 1 :=
    (polynomialPeriodic (n / p) (a p)).mul (polynomialPeriodic (n / p) (b p))
  refine dyadicDiagonal hn hP f hf hper _ (by positivity) ?_
  intro p hp
  have hpPrime := (mem_filter.mp hp).2
  have hpN := (mem_Ico.mp (mem_filter.mp hp).1).2.le.trans hN
  have hpR : (0 : ℝ) < p := by exact_mod_cast hpPrime.pos
  have hpNR : (p : ℝ) ≤ n := by exact_mod_cast hpN
  have hDiv : ((n / p : ℕ) : ℝ) ≤ (n : ℝ) / p := by
    apply (le_div_iff₀ hpR).mpr
    exact_mod_cast Nat.div_mul_le_self n p
  have hOne : (1 : ℝ) ≤ (n : ℝ) / p := (le_div_iff₀ hpR).mpr (by simpa using hpNR)
  calc
    _ ≤ (((n / p : ℕ) : ℝ) + 1) * W ^ 2 := polynomialMass _ _ _ (ha p) (hb p)
    _ ≤ (2 * ((n : ℝ) / p)) * W ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg W)
    _ = _ := by ring

end Conjectures.Goldbach.Type2PeriodicArcDiagonal_aux
