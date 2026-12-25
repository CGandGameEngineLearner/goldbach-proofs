import Conjectures.Bsd.ClosureStFinishService.StCore

/-!
Asymptotic log density of `pWeight p = log p / p`, via Mathlib WeakPNT.

Adapted from `st_pnt/lean/Conjectures/Bsd/ClosureStPntLogdensityPweight.lean`
and `openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2` (Apache-2.0):
`OAI/NumberTheory/BSD/RADCOM/ST/{LogDensity,PNT}.lean`.
-/

noncomputable section

namespace Conjectures.Bsd.StFinishPnt

open MeasureTheory Function Filter Topology Set Real
open scoped ENNReal
open Conjectures.Bsd.SeedC07 Conjectures.Bsd.RadcomSt
open Conjectures.Bsd.StFinishCore

private def raw (w : Nat.Primes → ℝ) (n : ℝ) : Measure ℝ :=
  Measure.sum fun p => ENNReal.ofReal (w p) • Measure.dirac (logPrime p - n)

private lemma raw_apply (w : Nat.Primes → ℝ) (n : ℝ) {s : Set ℝ} (hb : BddAbove s) :
    raw w n s = ∑ p ∈ logWindow n s, ENNReal.ofReal (w p) := by
  rw [raw, Measure.sum_apply_of_countable, tsum_eq_sum (s := logWindow n s)]
  · refine Finset.sum_congr rfl fun p hp => ?_
    simp [(mem_logWindow hb).mp hp]
  · intro p hp
    rw [mem_logWindow hb] at hp
    simp [hp]

private lemma isFinite_raw (w : Nat.Primes → ℝ) (n : ℝ) :
    IsFiniteMeasureOnCompacts (raw w n) where
  lt_top_of_isCompact K hK := by
    rw [raw_apply _ _ hK.bddAbove]
    exact ENNReal.sum_lt_top.mpr fun _ _ => ENNReal.ofReal_lt_top

private lemma raw_real {w : Nat.Primes → ℝ} (hw : ∀ p, 0 ≤ w p) (n : ℝ) {s : Set ℝ}
    (hb : BddAbove s) :
    (raw w n).real s = ∑ p ∈ logWindow n s, w p := by
  rw [Measure.real, raw_apply _ _ hb, ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top)]
  exact Finset.sum_congr rfl fun p _ => ENNReal.toReal_ofReal (hw p)

private def tilt (μ : Measure ℝ) : Measure ℝ :=
  μ.withDensity (fun x => ENNReal.ofReal (exp x))

private lemma isFinite_tilt (μ : Measure ℝ) [IsFiniteMeasureOnCompacts μ] :
    IsFiniteMeasureOnCompacts (tilt μ) where
  lt_top_of_isCompact K hK := by
    rw [tilt, withDensity_apply _ hK.measurableSet, ← ofReal_integral_eq_lintegral_ofReal
      (continuous_exp.continuousOn.integrableOn_compact hK)
      (Eventually.of_forall fun _ => (exp_pos _).le)]
    exact ENNReal.ofReal_lt_top

private lemma tilt_raw (w : Nat.Primes → ℝ) (n : ℝ) :
    tilt (raw w n) = raw (fun p => exp (logPrime p - n) * w p) n := by
  simp_rw [tilt, raw, withDensity_sum, withDensity_smul_measure, dirac_withDensity,
    smul_smul, ENNReal.ofReal_mul (exp_pos _).le, mul_comm (ENNReal.ofReal (exp _))]

private lemma tilt_volume {a b : ℝ} (hab : a < b) :
    (tilt volume).real (Ioc a b) = exp b - exp a := by
  rw [← integral_exp, intervalIntegral.integral_of_le hab.le, Measure.real, tilt,
    withDensity_apply _ measurableSet_Ioc]
  exact (integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun x => (exp_pos x).le) continuous_exp.aestronglyMeasurable).symm

private lemma integral_tilt (μ : Measure ℝ) (f : ℝ → ℝ) :
    ∫ x, (exp x)⁻¹ * f x ∂tilt μ = ∫ x, f x ∂μ := by
  rw [tilt, integral_withDensity_eq_integral_toReal_smul
    continuous_exp.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (exp_pos _).le, smul_eq_mul,
    mul_inv_cancel_left₀ (exp_pos _).ne']

private lemma logDensity_of_tilt {w : Nat.Primes → ℝ} (hw : ∀ p, 0 ≤ w p)
    (h : ∀ ⦃a b : ℝ⦄, a < b →
      Tendsto (fun n => ∑ p ∈ logWindow n (Ioc a b), exp (logPrime p - n) * w p)
        atTop (𝓝 (exp b - exp a))) :
    ∀ {s : Set ℝ}, MeasurableSet s → Bornology.IsBounded s →
      volume (frontier s) = 0 →
      Tendsto (fun n => ∑ p ∈ logWindow n s, w p) atTop (𝓝 (volume.real s)) := by
  have _ : ∀ n, IsFiniteMeasureOnCompacts (raw w n) := isFinite_raw w
  have _ : ∀ n, IsFiniteMeasureOnCompacts (tilt (raw w n)) := fun n => isFinite_tilt (raw w n)
  have _ : IsFiniteMeasureOnCompacts (tilt volume) := isFinite_tilt volume
  have _ : NullSingletonClass (tilt volume) :=
    ⟨fun _ => withDensity_absolutelyContinuous _ _ (measure_singleton _)⟩
  have ht : VagueTendsto (fun n => tilt (raw w n)) atTop (tilt volume) := by
    refine vague_of_Ioc fun a b hab => ?_
    simpa only [tilt_raw, raw_real (fun _ => mul_nonneg (exp_pos _).le (hw _)) _ bddAbove_Ioc,
      tilt_volume hab] using h hab
  have hv : VagueTendsto (raw w) atTop volume := by
    intro f hc hs
    simpa only [integral_tilt] using
      ht (fun x => (exp x)⁻¹ * f x) ((continuous_exp.inv₀ exp_ne_zero).mul hc) hs.mul_left
  intro s _ hb h0
  simp_rw [← raw_real hw _ hb.bddAbove]
  exact (ENNReal.tendsto_toReal hb.measure_lt_top.ne).comp (vague_measure hv hb h0)

private lemma theta_sub_eq_sum_logWindow (n a b : ℝ) (hab : a ≤ b) :
    Chebyshev.theta (exp (n + b)) - Chebyshev.theta (exp (n + a)) =
      ∑ p ∈ logWindow n (Ioc a b), Real.log p.val := by
  have hxy : exp (n + a) ≤ exp (n + b) := exp_le_exp.mpr (by linarith)
  have hfl : ⌊exp (n + a)⌋₊ ≤ ⌊exp (n + b)⌋₊ := Nat.floor_mono hxy
  have hsub :
      (Finset.Ioc 0 ⌊exp (n + a)⌋₊).filter Nat.Prime ⊆
        (Finset.Ioc 0 ⌊exp (n + b)⌋₊).filter Nat.Prime :=
    Finset.filter_subset_filter _ (Finset.Ioc_subset_Ioc_right hfl)
  rw [Chebyshev.theta, Chebyshev.theta, ← Finset.sum_sdiff_eq_sub hsub]
  refine (Finset.sum_bij (fun (p : Nat.Primes) _ => (p.val : ℕ)) ?_ ?_ ?_ ?_).symm
  · intro p hp
    rw [mem_logWindow bddAbove_Ioc, mem_Ioc] at hp
    have hpos : (0 : ℝ) < p.val := by exact_mod_cast p.property.pos
    have hp' : a < Real.log p.val - n ∧ Real.log p.val - n ≤ b := hp
    have h1 : exp (n + a) < (p.val : ℝ) :=
      (Real.lt_log_iff_exp_lt hpos).mp (by linarith [hp'.1])
    have h2 : (p.val : ℝ) ≤ exp (n + b) :=
      (Real.log_le_iff_le_exp hpos).mp (by linarith [hp'.2])
    have h1' : ⌊exp (n + a)⌋₊ < p.val := (Nat.floor_lt (exp_pos _).le).mpr h1
    have h2' : p.val ≤ ⌊exp (n + b)⌋₊ := (Nat.le_floor_iff (exp_pos _).le).mpr h2
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨p.property.pos, h2'⟩,
      p.property⟩, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_Ioc, not_and]
    intro hle _
    exact not_lt_of_ge hle.2 h1'
  · intro p₁ _ p₂ _ heq
    exact Subtype.ext heq
  · intro q hq
    rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_filter,
      Finset.mem_Ioc] at hq
    let p : Nat.Primes := ⟨q, hq.1.2⟩
    refine ⟨p, ?_, rfl⟩
    rw [mem_logWindow bddAbove_Ioc, mem_Ioc]
    have hgt : ⌊exp (n + a)⌋₊ < q := by
      by_contra hle
      exact hq.2 ⟨⟨hq.1.1.1, not_lt.mp hle⟩, hq.1.2⟩
    have hpos : (0 : ℝ) < q := by exact_mod_cast hq.1.2.pos
    have h1 : exp (n + a) < (q : ℝ) := (Nat.floor_lt (exp_pos _).le).mp hgt
    have h2 : (q : ℝ) ≤ exp (n + b) := (Nat.le_floor_iff (exp_pos _).le).mp hq.1.1.2
    have hl1 : n + a < Real.log q := (Real.lt_log_iff_exp_lt hpos).mpr h1
    have hl2 : Real.log q ≤ n + b := (Real.log_le_iff_le_exp hpos).mpr h2
    change a < Real.log q - n ∧ Real.log q - n ≤ b
    exact ⟨by linarith, by linarith⟩
  · intro _ _
    rfl

private lemma tendsto_theta_window (a b : ℝ) :
    Tendsto (fun n : ℝ => (Chebyshev.theta (exp (n + b)) - Chebyshev.theta (exp (n + a))) / exp n)
      atTop (𝓝 (exp b - exp a)) := by
  have hlim (c : ℝ) :
      Tendsto (fun n : ℝ => (Chebyshev.theta (exp (n + c)) / exp (n + c)) * exp c)
        atTop (𝓝 (exp c)) := by
    have hshift : Tendsto (fun n : ℝ => exp (n + c)) atTop atTop :=
      Real.tendsto_exp_atTop.comp (tendsto_id.atTop_add tendsto_const_nhds)
    simpa only [one_mul, Function.comp_def] using
      (Chebyshev.tendsto_theta_div_atTop.comp hshift).mul_const (exp c)
  refine ((hlim b).sub (hlim a)).congr fun n => ?_
  rw [exp_add n b, exp_add n a]
  have hn : exp n ≠ 0 := exp_ne_zero n
  have ha : exp a ≠ 0 := exp_ne_zero a
  have hb : exp b ≠ 0 := exp_ne_zero b
  field_simp

theorem logDensity_pWeight {s : Set ℝ} (hm : MeasurableSet s)
    (hb : Bornology.IsBounded s) (h0 : volume (frontier s) = 0) :
    Tendsto (fun n => ∑ p ∈ logWindow n s, pWeight p) atTop (𝓝 (volume.real s)) := by
  refine logDensity_of_tilt (fun p => (pWeight_pos p).le) (fun a b hab => ?_) hm hb h0
  refine (tendsto_theta_window a b).congr fun n => ?_
  rw [theta_sub_eq_sum_logWindow n a b hab.le, Finset.sum_div]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Real.exp_sub, pWeight, logPrime]
  have hp : (p.val : ℝ) ≠ 0 := by exact_mod_cast p.property.ne_zero
  rw [Real.exp_log (by exact_mod_cast p.property.pos)]
  field_simp

end Conjectures.Bsd.StFinishPnt
