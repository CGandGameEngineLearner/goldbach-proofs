import GbFifthBandVerifiedError

namespace GoldbachFifthBandCompactAssembly

open Finset Filter MeasureTheory Goldbach GoldbachTwistedMellin DeepThreeQuarters
open GoldbachInteriorAudit GoldbachInteriorAudit.FrozenArcs GoldbachFrozenAssembly
open GoldbachFifthBandQuadraticBridge GoldbachFifthBandVerifiedError
open SqrtArcModelProof29fa
open SqrtArcModelProof29fa.GoldbachGRHArcs (center)
open SqrtArcModelProof29fa.GoldbachGRHKernel (kernel)
open SqrtArcModelProof29fa.GoldbachGRHModel (model)
open scoped Classical Interval Topology

private theorem integral_closed_cell_eq_interval {lo hi : ℝ} {f : ℝ → ℂ}
    (hlo : 0 ≤ lo) (hle : lo ≤ hi) (hhi : hi ≤ 1) :
    (∫ t in (0 : ℝ)..1, (Set.Icc lo hi ∩ Set.Ioc 0 1).indicator f t) =
      ∫ t in lo..hi, f t := by
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le hle,
    integral_indicator (measurableSet_Icc.inter measurableSet_Ioc),
    Measure.restrict_restrict_of_subset Set.inter_subset_right]
  apply setIntegral_congr_set
  have hcell : Set.Icc lo hi =ᵐ[(volume : Measure ℝ)] Set.Ioc lo hi := Ioc_ae_eq_Icc.symm
  have hsub : Set.Ioc lo hi ⊆ Set.Ioc (0 : ℝ) 1 := fun _ h =>
    ⟨hlo.trans_lt h.1, h.2.trans hhi⟩
  filter_upwards [hcell] with t ht
  change (t ∈ Set.Icc lo hi ∧ t ∈ Set.Ioc (0 : ℝ) 1) ↔ (t ∈ Set.Ioc lo hi)
  rw [ht]
  exact ⟨And.left, fun h => ⟨h, hsub h⟩⟩

private theorem clipped_model_eq_pole (n lower upper : ℕ) :
    modelRange n lower upper =
      ∑ q ∈ Ioc lower upper,
        ∑ a ∈ (range (q + 1)).filter (fun a => a.Coprime q),
          ∫ t in (0 : ℝ)..1, (GoldbachInteriorAudit.FrozenArcs.arc n q a).indicator
            (GoldbachInteriorAudit.FrozenArcs.poleIntegrand n q a) t := by
  unfold modelRange
  refine sum_congr rfl fun q _ => sum_congr rfl fun a _ => ?_
  let A := GoldbachInteriorAudit.FrozenArcs.arc n q a
  let J (f : ℝ → ℂ) := ∫ t in (0 : ℝ)..1, A.indicator f t
  change J (fun t => model n (q, a) t ^ 2 *
    SqrtArcModelProof29fa.GoldbachFourthMoment.phase (-(n : ℝ) * t)) =
      J (GoldbachInteriorAudit.FrozenArcs.poleIntegrand n q a)
  apply congrArg J
  funext t
  have hKernel (β : ℝ) : kernel n β = weightedSum n (fun _ => 1) β := by
    rw [GoldbachGRHKernel.kernel_eq_sum]
    simp only [weightedSum, Complex.ofReal_one, one_mul]
    rfl
  unfold GoldbachInteriorAudit.FrozenArcs.poleIntegrand PacketNarrowContour.fullPole model
  rw [hKernel]
  rfl

set_option maxHeartbeats 1100000 in
theorem poleFifthIntegral_eq_modelRange {n : ℕ} (hn : 2 ≤ n)
    (hw : innerWidth n ≤ (PacketCanonicalDiscrepancy.cutoff n : ℝ)) :
    poleFifthIntegral n = modelRange n (narrowLevel n) (middleEnd n) := by
  rw [clipped_model_eq_pole]
  unfold poleFifthIntegral fifthBandPieces
  refine sum_congr rfl fun q hq => sum_congr rfl fun a ha => ?_
  obtain ⟨hlo, hle, hhi⟩ :=
    reduced_cell_limits hn hw hq ha
  have harc : GoldbachInteriorAudit.FrozenArcs.arc n q a =
      Set.Icc ((a : ℝ) / q - cellRadius n q) ((a : ℝ) / q + cellRadius n q) ∩ Set.Ioc 0 1 := by
    unfold GoldbachInteriorAudit.FrozenArcs.arc
    congr 1
    ext t
    change |t - (a : ℝ) / q| ≤ cellRadius n q ↔
      (a : ℝ) / q - cellRadius n q ≤ t ∧ t ≤ (a : ℝ) / q + cellRadius n q
    rw [abs_le]
    constructor <;> rintro ⟨hl, hu⟩ <;> constructor <;> linarith only [hl, hu]
  rw [harc]
  simpa only [ramanujanPole_eq_fullPole, GoldbachInteriorAudit.FrozenArcs.poleIntegrand] using
    (integral_closed_cell_eq_interval hlo hle hhi (f := GoldbachInteriorAudit.FrozenArcs.poleIntegrand n q a)).symm

private def signedMiddleRemainder : Prop :=
  let w := fun k : ℕ => if Nat.Prime k then Real.log (k : ℝ) else 0
  let E := fun x : ℝ => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
  let S := fun (n : ℕ) (u : ℕ → ℝ) (t : ℝ) =>
    ∑ k ∈ Finset.range (n + 1), (u k : ℂ) * E ((k : ℝ) * t)
  let Q := fun n : ℕ => (Nat.log 2 (n + 2)) ^ 2
  let A := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 5 : ℝ)⌋₊
  let f := fun (n : ℕ) (t : ℝ) => (S n w t) ^ 2 * E (-(n : ℝ) * t)
  let midBand := fun n : ℕ =>
    {t : ℝ | ∃ q a : ℕ, Q n < q ∧ 1 ≤ q ∧ q ≤ A n ∧ a ≤ q ∧ Nat.Coprime a q ∧
      |t - (a : ℝ) / (q : ℝ)| ≤ (Q n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) / ((q : ℝ) * (n : ℝ))}
  let M := fun n : ℕ =>
    ∑ q ∈ Finset.Ioc (Q n) (A n),
      ∑ a ∈ (Finset.range (q + 1)).filter (fun a => Nat.Coprime a q),
        ∫ t in (0 : ℝ)..1,
          ({t : ℝ | |t - (a : ℝ) / (q : ℝ)| ≤ (Q n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) / ((q : ℝ) * (n : ℝ))} ∩ Set.Ioc (0 : ℝ) 1).indicator
            (fun t => (((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) *
              ∑ k ∈ Finset.range (n + 1), E ((k : ℝ) * (t - (a : ℝ) / (q : ℝ)))) ^ 2 * E (-(n : ℝ) * t)) t
  ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
    -(e * (n : ℝ)) ≤ ((∫ t in (0 : ℝ)..1, (midBand n).indicator (f n) t) - M n).re

private theorem highBandFloor :
  let w := fun k : ℕ => if Nat.Prime k then Real.log (k : ℝ) else 0
  let E := fun x : ℝ => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
  let S := fun (n : ℕ) (u : ℕ → ℝ) (t : ℝ) =>
    Finset.sum (Finset.range (n + 1)) (fun k => (u k : ℂ) * E ((k : ℝ) * t))
  let Q := fun n : ℕ => (Nat.log 2 (n + 2)) ^ 2
  let A := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 5 : ℝ)⌋₊
  let Q₁ := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊
  let f := fun (n : ℕ) (t : ℝ) => (S n w t) ^ 2 * E (-(n : ℝ) * t)
  let highBand := fun n : ℕ =>
    {t : ℝ | ∃ q a : ℕ, A n < q ∧ 1 ≤ q ∧ q ≤ Q₁ n ∧ a ≤ q ∧ Nat.Coprime a q ∧
      |t - (a : ℝ) / (q : ℝ)| ≤ (Q n : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) / ((q : ℝ) * (n : ℝ))}
  ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
    -(e * (n : ℝ)) ≤
      (intervalIntegral (fun t => (highBand n).indicator (f n) t)
        (0 : ℝ) 1 MeasureTheory.volume).re := by
  intro w E S Q A Q₁ f highBand e he
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (GoldbachHighBandAudit.frozen_high_band_norm e he)
  refine ⟨N, fun n hn _ => ?_⟩
  have h := hN n hn
  exact (abs_le.mp ((Complex.abs_re_le_norm _).trans h)).1

set_option maxHeartbeats 1400000 in
private theorem signedMiddle_of_gap (hGap : uniformPrimitiveNonprincipalGap) :
    signedMiddleRemainder := by
  unfold signedMiddleRemainder
  intro w E S Q A f midBand M e he
  obtain ⟨N, hN⟩ := fifthBand_error_of_uniformGap hGap e he
  obtain ⟨Nw, hNw⟩ := Filter.eventually_atTop.mp
    ((eventually_ge_atTop (2 : ℕ)).and inner_width_le_contour_cutoff)
  refine ⟨max N Nw, fun n hn hEven => ?_⟩
  obtain ⟨h2, hW⟩ := hNw n ((le_max_right _ _).trans hn)
  have hMid : midBand n = fullFifthBand n := by
    ext t
    constructor
    · rintro ⟨q, a, hQ, hPos, hA, ha, hc, hClose⟩
      exact ⟨q, a, hQ, hA, hPos, ha, hc, hClose⟩
    · rintro ⟨q, a, hQ, hA, hPos, ha, hc, hClose⟩
      exact ⟨q, a, hQ, hPos, hA, ha, hc, hClose⟩
  have hModel : modelRange n (narrowLevel n) (middleEnd n) = M n := by
    simp only [modelRange, arcModel, GoldbachFrozenAssembly.radius, innerWidth, middleEnd, narrowLevel,
      SqrtArcModelProof29fa.GoldbachGRHArcs.center, SqrtArcModelProof29fa.GoldbachGRHModel.model,
      GoldbachGRHKernel.kernel_eq_sum, SqrtArcModelProof29fa.GoldbachFourthMoment.phase, M, Q, A, E]
  have hMc := (poleFifthIntegral_eq_modelRange h2 hW).trans hModel
  rw [hMid, ← hMc]
  have h := (abs_le.mp (hN n ((le_max_left _ _).trans hn) hEven)).1
  simpa only [Complex.sub_re, primeFifthIntegral, f, S, E, w, weightedSum, primeWeight, W7.phase] using h

set_option maxHeartbeats 900000 in
theorem frozenGoal_of_gap_using_verified_middle (hGap : uniformPrimitiveNonprincipalGap) :
    GoldbachFrozenAssembly.frozenGoal := by
  have hMiddle := Conjectures.Cuts.Cut20e26a8b03dd7de3402dd59c
    (signedMiddle_of_gap hGap) middleModelFloor
  have hInner := Conjectures.Cuts.Cutcc604e9f57dd2ec952d74370 hMiddle
    highBandFloor
  unfold GoldbachFrozenAssembly.frozenGoal
  intro w E S Q narrow f Q₁ H wide lowWide lowPart remainder inner J floor e he
  obtain ⟨N, hN⟩ := hInner (e / 2) (by positivity)
  refine ⟨N, ?_⟩
  intro n hn hEven
  have hmask : (remainder n ∩ inner n) \ lowWide n = remainder n ∩ inner n := by
    ext t
    change (((t ∈ wide n ∧ t ∉ narrow n) ∧ t ∉ (lowWide n \ narrow n)) ∧
      t ∈ inner n) ∧ t ∉ lowWide n ↔
      ((t ∈ wide n ∧ t ∉ narrow n) ∧ t ∉ (lowWide n \ narrow n)) ∧ t ∈ inner n
    simp only [Set.mem_sdiff]
    tauto
  change -(e / 2 * (n : ℝ)) ≤ J n ((remainder n ∩ inner n) \ lowWide n)
  rw [hmask]
  exact hN n hn hEven

#print axioms poleFifthIntegral_eq_modelRange
#print axioms frozenGoal_of_gap_using_verified_middle

end GoldbachFifthBandCompactAssembly
