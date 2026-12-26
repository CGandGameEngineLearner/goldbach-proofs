import Mathlib
import Conjectures.Erdos.P99.Part001
import Conjectures.Erdos.P99.Part008
import Conjectures.Erdos.P99.Part032
import Conjectures.Erdos.P99.Part033
import Conjectures.Erdos.P99.Part034
import Conjectures.Erdos.P99.Part036
import Conjectures.Erdos.P99.Part038
import Conjectures.Erdos.P99.Part048
import Conjectures.Erdos.P99.Part053
import Conjectures.Erdos.P99.Part054
import Conjectures.Erdos.P99.Part055
import Conjectures.Erdos.P99.Part056
import Conjectures.Erdos.P99.Part057
import Conjectures.Erdos.P99.Part058

/-!
Port of HAClinton/erdos99-lean (v1.2.0, commit 9b6fb00edb36e2997ea757fab97ef02ad00e53ec)
Copyright 2026 Hunter Clinton. Licensed under the Apache License, Version 2.0.
Includes files from factory-ahmet-demirbas/erdos99-reduction (commit 6ac62e9, Apache-2.0),
which adapts Naveen18888/Erdos-99-Partial (commit d2bab08, Apache-2.0) and a lemma by
sanchan in lefttosolve2/open-math-agents (Apache-2.0).
Statement matches google-deepmind/formal-conjectures ErdosProblems/99 (commit 9097e2f,
Apache-2.0) and the frozen Goldbach task L-erdos-p99.
Adaptations: bundled and split for file-size and file-count limits, comments stripped,
inline FC99 defs, scoped limit options, instance fields exposed directly, root-prefixed
declarations placed at root scope, add-prefixed continuation lines joined, module-local
helper names disambiguated. Mathematical content unchanged.
-/

section -- E99Hoop.Interfaces.Flux
open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory
namespace E99Hoop
noncomputable section
theorem area_near (α : ℝ) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    (r / 2) ^ 2 * π ≤ volume.real (Metric.ball (0 : R2d) 1 ∩ Metric.ball (e α) r) := by
  have hsub : Metric.ball ((1 - r / 2) • e α) (r / 2) ⊆ Metric.ball (0 : R2d) 1 ∩ Metric.ball (e α) r := by
    intro z hz
    rw [Metric.mem_ball] at hz
    have h1 : dist ((1 - r / 2) • e α) (0 : R2d) = 1 - r / 2 := by
      rw [dist_zero_right, norm_smul, norm_e, mul_one, Real.norm_of_nonneg (by linarith)]
    have h2 : dist ((1 - r / 2) • e α) (e α) = r / 2 := by
      rw [dist_eq_norm, show (1 - r / 2) • e α - e α = (-(r / 2)) • e α by module, norm_smul, norm_e, mul_one, norm_neg, Real.norm_of_nonneg (by linarith)]
    constructor
    · have := dist_triangle z ((1 - r / 2) • e α) 0
      rw [Metric.mem_ball]
      linarith
    · have := dist_triangle z ((1 - r / 2) • e α) (e α)
      rw [Metric.mem_ball]
      linarith
  have hv : volume.real (Metric.ball ((1 - r / 2) • e α) (r / 2)) = (r / 2) ^ 2 * π := by
    rw [measureReal_def, EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity)]
    simp [Real.pi_pos.le]
  rw [← hv]
  exact measureReal_mono hsub ((measure_mono Set.inter_subset_left).trans_lt measure_ball_lt_top).ne
theorem not_two_traces {E E' : Set R2d} (hd : Disjoint E E') (α : ℝ) (h : HasTrace E α) (h' : HasTrace E' α) : False := by
  have h1 := h.add h'
  rw [add_zero] at h1
  have h2 : ∀ᶠ r : ℝ in 𝓝[>] 0, volume.real ((Metric.ball 0 1 ∩ Metric.ball (e α) r) \ E) / r ^ 2 +
      volume.real ((Metric.ball 0 1 ∩ Metric.ball (e α) r) \ E') / r ^ 2 < 1 / 2 := h1.eventually_lt_const (by norm_num)
  have h3 : ∀ᶠ r : ℝ in 𝓝[>] 0, r < 1 := nhdsWithin_le_nhds (eventually_lt_nhds one_pos)
  obtain ⟨r, hr2, hr3, hr0⟩ := (h2.and (h3.and self_mem_nhdsWithin)).exists
  have hr0 : 0 < r := hr0
  set D := Metric.ball (0 : R2d) 1 ∩ Metric.ball (e α) r with hD
  have hfin : volume D ≠ ⊤ := ((measure_mono Set.inter_subset_left).trans_lt measure_ball_lt_top).ne
  have h4 : D ⊆ (D \ E) ∪ (D \ E') := by
    intro z hz
    by_cases h5 : z ∈ E
    · exact Or.inr ⟨hz, fun h6 => Set.disjoint_left.1 hd h5 h6⟩
    · exact Or.inl ⟨hz, h5⟩
  have h5 : volume.real D ≤ volume.real (D \ E) + volume.real (D \ E') :=
    (measureReal_mono h4 (ne_top_of_le_ne_top hfin (measure_mono (Set.union_subset Set.sdiff_subset Set.sdiff_subset)))).trans (measureReal_union_le _ _)
  have h6 := area_near α hr0 hr3.le
  rw [← add_div, div_lt_iff₀ (by positivity)] at hr2
  nlinarith [Real.pi_gt_three, sq_nonneg r, mul_pos hr0 hr0]
theorem hasTrace_add_two_pi (E : Set R2d) (α : ℝ) : HasTrace E (α + 2 * π) ↔ HasTrace E α := by
  unfold HasTrace
  rw [e_add_two_pi]
theorem ae_of_ae_turn {p : ℝ → Prop} (hp : ∀ x, p (x + 2 * π) ↔ p x) (h : ∀ᵐ α, α ∈ Set.Ioc (-π) π → p α) : ∀ᵐ α, p α := by
  have hper : Function.Periodic p (2 * π) := fun x => propext (hp x)
  have h1 : ∀ᵐ α : ℝ, ∀ k : ℤ, α + -(k • (2 * π)) ∈ Set.Ioc (-π) π → p (α + -(k • (2 * π))) :=
    ae_all_iff.2 fun k => (measurePreserving_add_right volume (-(k • (2 * π)))).quasiMeasurePreserving.ae h
  filter_upwards [h1] with α hα
  have h2 := toIocMod_mem_Ioc Real.two_pi_pos (-π) α
  rw [toIocMod, sub_eq_add_neg, show -π + 2 * π = π by ring] at h2
  have h3 := hα _ h2
  rwa [← sub_eq_add_neg, hper.sub_zsmul_eq] at h3
theorem setIntegral_turn {S : Set ℝ} (hS : MeasurableSet S) (hp : ∀ x, x + 2 * π ∈ S ↔ x ∈ S) {F : ℝ → ℝ} (hF : Function.Periodic F (2 * π)) :
    ∫ x in S ∩ Set.Ioc (-π) π, F x = ∫ x in S ∩ turn, F x := by
  have hπ := Real.pi_pos
  have hper : Function.Periodic (S.indicator F) (2 * π) := by
    intro x
    by_cases h : x ∈ S
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem ((hp x).2 h), hF x]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem fun h' => h ((hp x).1 h')]
  have h := hper.intervalIntegral_add_eq (-π) 0
  rw [show -π + 2 * π = π by ring, zero_add, intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by positivity),
    setIntegral_indicator hS, setIntegral_indicator hS] at h
  rwa [Set.inter_comm S, Set.inter_comm S]
theorem lipschitz_e : LipschitzWith 1 e := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have h := abs_sin_le_self ((x - y) / 2)
  rw [abs_div, abs_two] at h
  rw [dist_e_e, NNReal.coe_one, one_mul, Real.dist_eq]
  linarith
theorem lipschitz_on_circle {Λ : NNReal} {f : R2d → ℝ} (h : LipschitzWith Λ f) : LipschitzWith Λ fun t => f (e t) := by
  have h1 := h.comp lipschitz_e
  rwa [mul_one] at h1
def cut : ContDiffBump (0 : R2d) where
  rIn := 5 / 4
  rOut := 3 / 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num
theorem cut_mul_eq (ψ : R2d → ℝ) {z : R2d} (hz : ‖z‖ ≤ 1) : (fun z => cut z * ψ z) =ᶠ[𝓝 z] ψ := by
  have h : Metric.ball (0 : R2d) (5 / 4) ∈ 𝓝 z := Metric.isOpen_ball.mem_nhds (by rw [Metric.mem_ball, dist_zero_right]; linarith)
  filter_upwards [h] with y hy
  rw [cut.one_of_mem_closedBall (Metric.ball_subset_closedBall hy), one_mul]
def field (ψ : R2d → ℝ) : R2d → R2d := rotGrad fun z => cut z * ψ z
theorem field_eq (ψ : R2d → ℝ) {z : R2d} (hz : ‖z‖ ≤ 1) : field ψ z = rotGrad ψ z := rotGrad_congr (cut_mul_eq ψ hz)
theorem tsupport_field (ψ : R2d → ℝ) : tsupport (field ψ) ⊆ Metric.closedBall 0 (3 / 2) := by
  refine (tsupport_rotGrad _).trans ((tsupport_mul_subset_left (f := cut) (g := ψ)).trans ?_)
  rw [cut.tsupport_eq]
  exact le_rfl
theorem arc_eq : Dens.arcMeasure 0 1 (Metric.ball 0 2) = (volume.restrict (Set.Ioc (-π) π)).map e := by
  have h1 : Dens.circ 0 1 = e := funext fun α => by simp [Dens.circ]
  rw [Dens.arcMeasure, h1, ENNReal.ofReal_one, one_smul]
  refine Measure.restrict_eq_self_of_ae_mem ((ae_map_iff continuous_e.measurable.aemeasurable Metric.isOpen_ball.measurableSet).2 ?_)
  refine Eventually.of_forall fun α => ?_
  change dist (e α) 0 < 2
  rw [dist_zero_right, norm_e]
  norm_num
def Priced (b : ℝ) {ι : Type} (m : Measure R2d) (E : ι → Set R2d) : Prop :=
  ∀ᵐ x ∂m, ∀ (i j : ι) (c : R2d), i ≠ j → c ≠ 0 → Dens.FlatAt m x c → Dens.FillsHalf (E i) x (-c) → Dens.FillsHalf (E j) x c → ‖c‖ ≤ 1 / b
theorem trace_and_flux {ι : Type} [Countable ι] {μ : Measure R2d} [IsFiniteMeasure μ] {E : ι → Set R2d} {C b : ℝ} (hC : 0 ≤ C) (hb : 0 < b)
    (hE : Dens.IsPartition (Metric.ball (0 : R2d) 1) E) (hiso : Dens.Iso (Metric.ball (0 : R2d) 1) μ E C)
    (hprice : Priced b (μ.restrict (Metric.ball 0 1)) E) :
    (∀ᵐ α, ∃ i, HasTrace (E i) α) ∧
      ∀ (ψ : ι → R2d → ℝ) (Λ κ : NNReal), (∀ i, LipschitzWith Λ (ψ i)) → (∀ i j, LipschitzWith κ (fun z => ψ i z - ψ j z)) →
        ∑' i, ∫ α in {α | HasTrace (E i) α} ∩ turn, deriv (fun t => ψ i (e t)) α ≤ κ * (μ.real (Metric.ball 0 1) / b) := by
  have hR := Dens.isRim_disk (0 : R2d) one_pos (G' := Metric.ball 0 2) Metric.isOpen_ball (by rw [mul_one])
  have hG : Metric.ball (0 : R2d) 1 ∩ Metric.ball 0 2 = Metric.ball 0 1 := Set.inter_eq_left.2 (Metric.ball_subset_ball (by norm_num))
  rw [hG, arc_eq] at hR
  have hfin : IsFiniteMeasure ((volume.restrict (Set.Ioc (-π) π)).map e) := by infer_instance
  obtain ⟨C₁, -, hrs⟩ := Dens.rim_structure.{0} C hC one_pos
  obtain ⟨g, hg⟩ := hrs hR hE hiso
  have hn : ∀ α, (1 : ℝ)⁻¹ • (e α - 0) = e α := fun α => by simp
  have hT : ∀ᵐ α, α ∈ Set.Ioc (-π) π → ∃ i, g i (e α) = e α ∧ (∀ l, l ≠ i → g l (e α) = 0) ∧ HasTrace (E i) α := by
    have h1 := ae_of_ae_map continuous_e.measurable.aemeasurable hg.trace
    refine (ae_restrict_iff' measurableSet_Ioc).1 ?_
    filter_upwards [h1] with α hα
    obtain ⟨i, hi⟩ := hα
    exact ⟨i, by rw [hi.dens, hn], hi.other, hi.fills⟩
  refine ⟨ae_of_ae_turn (fun x => exists_congr fun i => hasTrace_add_two_pi (E i) x) ?_, ?_⟩
  · filter_upwards [hT] with α hα h
    obtain ⟨i, -, -, hi⟩ := hα h
    exact ⟨i, hi⟩
  have hKm : ∀ i, MeasurableSet {α | HasTrace (E i) α} := fun i => measurableSet_trace (hE.meas i)
  have hKp : ∀ i x, x + 2 * π ∈ {α | HasTrace (E i) α} ↔ x ∈ {α | HasTrace (E i) α} := fun i x => hasTrace_add_two_pi (E i) x
  have hKd : Pairwise (Function.onFun Disjoint fun i => {α | HasTrace (E i) α}) := fun i j hij =>
    Set.disjoint_left.2 fun α h1 h2 => not_two_traces (hE.disj hij) α h1 h2
  have key : ∀ (i : ι) (ψ : R2d → ℝ), ContDiff ℝ 2 ψ →
      ∫ α in {α | HasTrace (E i) α} ∩ turn, deriv (fun t => ψ (e t)) α = ∫ z, (inner ℝ (field ψ z) (g i z) : ℝ) ∂(μ.restrict (Metric.ball 0 1)) := by
    intro i ψ hψ
    have hc : ContDiff ℝ 2 fun z => cut z * ψ z := cut.contDiff.mul hψ
    have hP : ContDiff ℝ 1 (field ψ) := contDiff_rotGrad hc
    have h1 := hg.flux i (field ψ) hP ((isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (tsupport_field ψ))
      ((tsupport_field ψ).trans (Metric.closedBall_subset_ball (by norm_num)))
    have h2 : ∀ z, Dens.divg (field ψ) z = 0 := divg_rotGrad hc
    simp only [h2, integral_zero] at h1
    have hnm : Measurable fun z : R2d => (1 : ℝ)⁻¹ • (z - 0) := by fun_prop
    have hA : MeasurableSet {z | g i z = (1 : ℝ)⁻¹ • (z - 0)} := measurableSet_eq_fun (hg.meas i) hnm
    have hcont : Continuous fun z : R2d => (inner ℝ (field ψ z) ((1 : ℝ)⁻¹ • (z - 0)) : ℝ) :=
      hP.continuous.inner (by fun_prop)
    rw [setIntegral_map hA hcont.aestronglyMeasurable continuous_e.measurable.aemeasurable,
      Measure.restrict_restrict (continuous_e.measurable hA)] at h1
    have h3 : (e ⁻¹' {z | g i z = (1 : ℝ)⁻¹ • (z - 0)} ∩ Set.Ioc (-π) π : Set ℝ) =ᵐ[volume] ({α | HasTrace (E i) α} ∩ Set.Ioc (-π) π : Set ℝ) := by
      filter_upwards [hT] with α hα
      change (g i (e α) = (1 : ℝ)⁻¹ • (e α - 0) ∧ α ∈ Set.Ioc (-π) π) ↔ (HasTrace (E i) α ∧ α ∈ Set.Ioc (-π) π)
      rw [hn]
      refine and_congr_left fun h => ?_
      obtain ⟨k, hk1, hk2, hk3⟩ := hα h
      constructor
      · intro h4
        by_cases hik : i = k
        · rwa [hik]
        · have h5 := norm_e α
          rw [← h4, hk2 i hik, norm_zero] at h5
          exact absurd h5 zero_ne_one
      · intro h4
        by_cases hik : i = k
        · rwa [hik]
        · exact (not_two_traces (hE.disj hik) α h4 hk3).elim
    rw [setIntegral_congr_set h3] at h1
    have h4 : ∀ α, (inner ℝ (field ψ (e α)) ((1 : ℝ)⁻¹ • (e α - 0)) : ℝ) = -deriv (fun t => ψ (e t)) α := by
      intro α
      have h5 : HasDerivAt (fun t => ψ (e t)) (fderiv ℝ ψ (e α) (J (e α))) α :=
        HasFDerivAt.comp_hasDerivAt (f := e) α (hψ.differentiable two_ne_zero _).hasFDerivAt (Dens.hasDerivAt_e α)
      rw [hn, field_eq ψ (norm_e α).le, inner_rotGrad, h5.deriv]
    simp only [h4, integral_neg] at h1
    rw [setIntegral_turn (hKm i) (hKp i) (fun x => by
      have h6 : (fun t => ψ (e t)) = fun t => ψ (e (t + 2 * π)) := funext fun t => by rw [e_add_two_pi]
      conv_rhs => rw [h6]
      exact (deriv_comp_add_const (fun t => ψ (e t)) (2 * π) x).symm)] at h1
    linarith
  have hball : ∀ᵐ x ∂(μ.restrict (Metric.ball (0 : R2d) 1)), ‖x‖ ≤ 1 := by
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    exact hx.le
  have hgb : ∀ᵐ x ∂(μ.restrict (Metric.ball (0 : R2d) 1)), ∀ i, ‖g i x‖ ≤ 1 / b := by
    have hb0 : 0 ≤ 1 / b := by positivity
    filter_upwards [hg.pair, hprice] with x h1 h2 l
    rcases h1 with h1 | ⟨i, j, h1⟩
    · rwa [h1 l, norm_zero]
    · have h3 := h2 i j (g i x) h1.ne h1.ne_zero h1.flat h1.fills_left h1.fills_right
      by_cases hl : l = i
      · rwa [hl]
      · by_cases hl' : l = j
        · rwa [hl', h1.opp, norm_neg]
        · rwa [h1.other l hl hl', norm_zero]
  have smooth : ∀ (ψ : ι → R2d → ℝ) (Λ κ : NNReal), (∀ i, ContDiff ℝ 2 (ψ i)) → (∀ i, LipschitzWith Λ (ψ i)) →
      (∀ i j, LipschitzWith κ (fun z => ψ i z - ψ j z)) →
      ∑' i, ∫ α in {α | HasTrace (E i) α} ∩ turn, deriv (fun t => ψ i (e t)) α ≤ κ * (μ.real (Metric.ball 0 1) / b) := by
    intro ψ Λ κ hs h1 h2
    obtain ⟨S, hS1, hS2⟩ := Dens.count_density_abs (m := μ.restrict (Metric.ball (0 : R2d) 1)) hg.meas (ae_add_measure_iff.1 hg.bound).1 hg.pair
      (V := fun i => field (ψ i)) (fun i => (contDiff_rotGrad (cut.contDiff.mul (hs i))).continuous) (Λ := Λ) Λ.2
      (fun i => by
        filter_upwards [hball] with x hx
        rw [field_eq _ hx]
        exact norm_rotGrad_le Λ.2 (norm_fderiv_le_of_lipschitz ℝ (h1 i)))
      (φ := fun _ => 1) (integrable_const _) (fun _ => zero_le_one) (κ := κ) κ.2 hb
      (by
        filter_upwards [hball] with x hx i j
        rw [field_eq _ hx, field_eq _ hx, rotGrad_sub ((hs i).differentiable two_ne_zero x) ((hs j).differentiable two_ne_zero x)]
        exact norm_rotGrad_le κ.2 (norm_fderiv_le_of_lipschitz ℝ (h2 i j)))
      hgb
    simp only [one_mul] at hS1
    simp_rw [fun i => key i (ψ i) (hs i)]
    rw [hS1.tsum_eq]
    refine (le_abs_self S).trans (hS2.trans (le_of_eq ?_))
    simp
    ring
  intro ψ Λ κ h1 h2
  have hlim := tendsto_tsum_deriv (Λ := Λ) (a := 0) (b := 2 * π) hKm hKd (f := fun i n t => moll n (ψ i) (e t)) (g := fun i t => ψ i (e t))
    (fun i n => lipschitz_on_circle (lipschitz_moll n (h1 i)))
    (fun i => tendsto_setIntegral_deriv (Λ := Λ) (fun n => lipschitz_on_circle (lipschitz_moll n (h1 i)))
      (lipschitz_on_circle (h1 i)) (fun x => tendsto_moll (h1 i) (e x)) (hKm i))
  refine le_of_tendsto hlim (Eventually.of_forall fun n => ?_)
  refine smooth (fun i => moll n (ψ i)) Λ κ (fun i => contDiff_moll n (h1 i).continuous) (fun i => lipschitz_moll n (h1 i)) fun i j => ?_
  have h3 : (fun z => moll n (ψ i) z - moll n (ψ j) z) = moll n fun z => ψ i z - ψ j z :=
    funext fun z => moll_sub n (h1 i).continuous (h1 j).continuous z
  rw [h3]
  exact lipschitz_moll n (h2 i j)
end
end E99Hoop
end

section -- E99Hoop.Limit.RimDens
open scoped EuclideanGeometry Topology
open Real Filter MeasureTheory
namespace E99Hoop.Limit
noncomputable section
theorem tendsto_rim_density (μ : Measure R2d) [IsFiniteMeasure μ] : ∀ᵐ α ∂(volume.restrict turn),
    Tendsto (fun r : ℝ => μ.real (Metric.closedBall (e α) r) / (2 * r)) (𝓝[>] 0) (𝓝 (μ.rnDeriv arcLen (e α)).toReal) := by
  have h1 : ∀ᵐ α ∂(volume.restrict turn), Tendsto (fun r : ℝ => μ (Metric.closedBall (e α) r) / arcLen (Metric.closedBall (e α) r)) (𝓝[>] 0)
      (𝓝 (μ.rnDeriv arcLen (e α))) := ae_of_ae_map continuous_e.measurable.aemeasurable (Besicovitch.ae_tendsto_rnDeriv μ arcLen)
  have h2 : ∀ᵐ α ∂(volume.restrict turn), μ.rnDeriv arcLen (e α) < ⊤ :=
    ae_of_ae_map continuous_e.measurable.aemeasurable (Measure.rnDeriv_lt_top μ arcLen)
  filter_upwards [h1, h2, ae_Ioo] with α h1 h2 h4
  have h5 := ((ENNReal.tendsto_toReal h2.ne).comp h1).mul (arcLen_ball h4)
  rw [mul_one] at h5
  refine h5.congr' ?_
  filter_upwards [near_angle h4, self_mem_nhdsWithin] with r hr hr0
  have hr0 : 0 < r := hr0
  have hpos : 0 < arcLen.real (Metric.closedBall (e α) r) := by
    rw [arcLen_real Metric.isClosed_closedBall.measurableSet]
    have := measureReal_mono (μ := volume) hr.1 ((measure_mono Set.inter_subset_right).trans_lt measure_Ioc_lt_top).ne
    rw [Real.volume_real_closedBall hr0.le] at this
    linarith
  simp only [Function.comp_apply, ENNReal.toReal_div]
  rw [← measureReal_def, ← measureReal_def]
  field_simp
theorem ae_of_ae_turn {p : R2d → Prop} (h : ∀ᵐ α ∂(volume.restrict turn), p (e α)) : ∀ᵐ α : ℝ, p (e α) := by
  have h0 : volume ({α : ℝ | ¬ p (e α)} ∩ turn) = 0 := by
    rw [ae_iff, Measure.restrict_apply' measurableSet_Ioc] at h
    exact h
  have h1 : {α : ℝ | ¬ p (e α)} ⊆ ⋃ k : ℤ, (fun α : ℝ => α + k * (2 * π)) ⁻¹' ({α : ℝ | ¬ p (e α)} ∩ turn) := by
    intro α hα
    obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ioc (show (0 : ℝ) < 2 * π by positivity) α 0
    rw [zsmul_eq_mul, zero_add] at hk
    refine Set.mem_iUnion.2 ⟨k, ?_, hk⟩
    change ¬ p (e (α + k * (2 * π)))
    rwa [e_add_int_two_pi]
  rw [ae_iff]
  refine measure_mono_null h1 (measure_iUnion_null fun k => ?_)
  rw [measure_preimage_add_right]
  exact h0
theorem exists_rim_density (μ : Measure R2d) [IsFiniteMeasure μ] : ∃ a : ℝ → ℝ,
    ∀ᵐ α, Tendsto (fun r : ℝ => μ.real (Metric.closedBall (e α) r) / (2 * r)) (𝓝[>] 0) (𝓝 (a α)) :=
  ⟨fun α => (μ.rnDeriv arcLen (e α)).toReal,
    ae_of_ae_turn (p := fun x => Tendsto (fun r : ℝ => μ.real (Metric.closedBall x r) / (2 * r)) (𝓝[>] 0) (𝓝 (μ.rnDeriv arcLen x).toReal))
      (tendsto_rim_density μ)⟩
end
end E99Hoop.Limit
end

section -- Erdos99Lean.Hopf
open scoped EuclideanGeometry
open scoped Classical
namespace Erdos99Lean
theorem IsLexMinimalOptimum.edgesT_eq_ccwHullSides {n : ℕ} {A : Finset R2d} (hA : IsLexMinimalOptimum n A) :
    edgesT A = Erdos99.ccwHullSides (core A) := by
  ext p
  rw [mem_edgesT, Erdos99.mem_ccwHullSides]
  exact (hA.isCcwHullSide_core_iff_edgeT p.1 p.2).symm
theorem IsLexMinimalOptimum.two_le_card_diamPoints {n : ℕ} {A : Finset R2d} (hA : IsLexMinimalOptimum n A) :
    2 ≤ (diamPoints A).card := by
  have hm : Erdos99.HasMinDist1 A := hA.1.1.2.1
  obtain ⟨p0, hp0, -⟩ := hm.2
  obtain ⟨p, hp, q, hq, hd⟩ := exists_dist_eq_diam A ⟨p0, hp0⟩
  have hD : 1 ≤ Metric.diam (A : Set R2d) := one_le_diam A hm
  have hne : p ≠ q := by
    intro h
    rw [h, dist_self] at hd
    linarith
  have hpT : p ∈ diamPoints A := (mem_diamPoints A p).2 ⟨hp, q, hq, hd⟩
  have hqT : q ∈ diamPoints A := (mem_diamPoints A q).2 ⟨hq, p, hp, by rw [dist_comm]; exact hd⟩
  exact Finset.one_lt_card.2 ⟨p, hpT, q, hqT, hne⟩
theorem IsLexMinimalOptimum.card_edgesT_le_card_diamPoints {n : ℕ} {A : Finset R2d}
    (hA : IsLexMinimalOptimum n A) : (edgesT A).card ≤ (diamPoints A).card := by
  rw [hA.edgesT_eq_ccwHullSides, diamPoints_eq_hullVertices_core hA]
  exact Erdos99.card_ccwHullSides_le (core A)
theorem IsLexMinimalOptimum.card_edgesT_of_card_diamPoints_two {n : ℕ} {A : Finset R2d}
    (hA : IsLexMinimalOptimum n A) (h2 : (diamPoints A).card = 2) : (edgesT A).card = 2 := by
  obtain ⟨a, b, hab, hT⟩ := Finset.card_eq_two.1 h2
  have hdet : ∀ v ∈ ({a, b} : Finset R2d), ∀ w ∈ ({a, b} : Finset R2d), ∀ y ∈ ({a, b} : Finset R2d),
      0 ≤ Erdos99.det2 (w - v) (y - v) := by
    intro v hv w hw y hy
    rw [Finset.mem_insert, Finset.mem_singleton] at hv hw hy
    apply le_of_eq
    unfold Erdos99.det2
    simp only [PiLp.sub_apply]
    rcases hv with rfl | rfl <;> rcases hw with rfl | rfl <;> rcases hy with rfl | rfl <;> ring
  have ha : a ∈ ({a, b} : Finset R2d) := Finset.mem_insert_self a {b}
  have hb : b ∈ ({a, b} : Finset R2d) := Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
  have haT : a ∈ diamPoints A := by
    rw [hT]
    exact ha
  have hbT : b ∈ diamPoints A := by
    rw [hT]
    exact hb
  have he1 : IsEdgeT A a b := ⟨haT, hbT, hab, fun y hy => hdet a ha b hb y (by rw [hT] at hy; exact hy)⟩
  have he2 : IsEdgeT A b a := ⟨hbT, haT, Ne.symm hab, fun y hy => hdet b hb a ha y (by rw [hT] at hy; exact hy)⟩
  have hne : ((a, b) : R2d × R2d) ≠ (b, a) := fun h => hab (Prod.ext_iff.1 h).1
  have hsub : ({(a, b), (b, a)} : Finset (R2d × R2d)) ⊆ edgesT A := by
    intro p hp
    rw [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact mem_edgesT.2 he1
    · exact mem_edgesT.2 he2
  have hlo := Finset.card_le_card hsub
  rw [Finset.card_pair hne] at hlo
  have hhi := hA.card_edgesT_le_card_diamPoints
  omega
theorem IsLexMinimalOptimum.card_edgesT_eq_card_diamPoints {n : ℕ} {A : Finset R2d}
    (hA : IsLexMinimalOptimum n A) : (edgesT A).card = (diamPoints A).card := by
  by_cases h3 : 3 ≤ (diamPoints A).card
  · rw [hA.edgesT_eq_ccwHullSides, diamPoints_eq_hullVertices_core hA]
    rw [diamPoints_eq_hullVertices_core hA] at h3
    exact Erdos99.card_ccwHullSides h3
  · have h2 := hA.two_le_card_diamPoints
    have h : (diamPoints A).card = 2 := by omega
    rw [h]
    exact hA.card_edgesT_of_card_diamPoints_two h
theorem IsLexMinimalOptimum.three_le_card_diamPoints {n : ℕ} {A : Finset R2d} (hA : IsLexMinimalOptimum n A)
    (hn : 3 ≤ n) : 3 ≤ (diamPoints A).card := by
  by_contra h3
  have h2 := hA.two_le_card_diamPoints
  have hT2 : (diamPoints A).card = 2 := by omega
  obtain ⟨a, b, hab, hT⟩ := Finset.card_eq_two.1 hT2
  have hD : 1 ≤ Metric.diam (A : Set R2d) := one_le_diam A hA.1.1.2.1
  have hsub : diamEdges A ⊆ {s(a, b)} := by
    intro e
    induction e using Sym2.ind with
    | _ p q =>
      intro he
      obtain ⟨hp, hq, hd⟩ := (mk_mem_diamEdges A p q).1 he
      have hpT : p ∈ diamPoints A := (mem_diamPoints A p).2 ⟨hp, q, hq, hd⟩
      have hqT : q ∈ diamPoints A := (mem_diamPoints A q).2 ⟨hq, p, hp, by rw [dist_comm]; exact hd⟩
      have hpq : p ≠ q := by
        intro h
        rw [h, dist_self] at hd
        linarith
      rw [hT, Finset.mem_insert, Finset.mem_singleton] at hpT hqT
      rw [Finset.mem_singleton]
      rcases hpT with rfl | rfl <;> rcases hqT with rfl | rfl
      · exact absurd rfl hpq
      · rfl
      · exact Sym2.eq_swap
      · exact absurd rfl hpq
  have hc := Finset.card_le_card hsub
  rw [Finset.card_singleton] at hc
  have hD1 := one_lt_diam_of_triangleFree n A hA.1.1 hA.1.2.1 hn
  have hle := hA.diam_le_card_diamEdges
  have h1 : (1 : ℝ) < ((diamEdges A).card : ℝ) := lt_of_lt_of_le hD1 hle
  have h1' : 1 < (diamEdges A).card := by exact_mod_cast h1
  omega
theorem IsLexMinimalOptimum.card_diamEdges_le_card_diamPoints {n : ℕ} {A : Finset R2d}
    (hA : IsLexMinimalOptimum n A) : (diamEdges A).card ≤ (diamPoints A).card := by
  rw [← factory_diamPairs_core hA, diamPoints_eq_hullVertices_core hA]
  exact Erdos99.diamPairs_card_le_hullVertices (core A)
theorem IsLexMinimalOptimum.card_diamEdges_le_card_edgesT {n : ℕ} {A : Finset R2d}
    (hA : IsLexMinimalOptimum n A) : (diamEdges A).card ≤ (edgesT A).card := by
  rw [hA.card_edgesT_eq_card_diamPoints]
  exact hA.card_diamEdges_le_card_diamPoints
theorem IsLexMinimalOptimum.ledger_hopf {n : ℕ} {A : Finset R2d} (hA : IsLexMinimalOptimum n A) :
    ((diamEdges A).card : ℝ) ≤ ((edgesT A).card : ℝ) := by
  exact_mod_cast hA.card_diamEdges_le_card_edgesT
theorem IsLexMinimalOptimum.card_diamPoints_le_pi_mul_diam {n : ℕ} {A : Finset R2d}
    (hA : IsLexMinimalOptimum n A) : ((diamPoints A).card : ℝ) ≤ Real.pi * Metric.diam (A : Set R2d) := by
  have hsep : Erdos99.IsSeparated (core A) := fun x hx y hy hxy =>
    hA.1.1.2.1.1 x (core_subset A hx) y (core_subset A hy) hxy
  have h2 : 2 ≤ (core A).card :=
    le_trans hA.two_le_card_diamPoints (Finset.card_le_card (diamPoints_subset_core n A hA))
  have h := Erdos99.hullVertices_card_le_pi_mul_diam hsep h2
  rw [← diamPoints_eq_hullVertices_core hA] at h
  unfold Erdos99.diam at h
  rw [diam_core hA] at h
  exact h
theorem IsLexMinimalOptimum.card_edgesT_le_pi_mul_diam {n : ℕ} {A : Finset R2d}
    (hA : IsLexMinimalOptimum n A) : ((edgesT A).card : ℝ) ≤ Real.pi * Metric.diam (A : Set R2d) := by
  rw [hA.card_edgesT_eq_card_diamPoints]
  exact hA.card_diamPoints_le_pi_mul_diam
theorem IsLexMinimalOptimum.ledger_mPi {n : ℕ} {A : Finset R2d} (hA : IsLexMinimalOptimum n A) :
    ((edgesT A).card : ℝ) ≤ Real.pi * Metric.diam (A : Set R2d) :=
  hA.card_edgesT_le_pi_mul_diam
theorem IsLexMinimalOptimum.ledger_fields {n : ℕ} {A : Finset R2d} (hA : IsLexMinimalOptimum n A) :
    (ellOut (core A) : ℝ) + (excessB (core A) : ℝ) ≤ 2 * ((diamEdges A).card : ℝ) ∧
    (excessB (core A) : ℝ) + ∑ k ∈ Finset.Icc 3 (ellOut (core A)), ((k : ℝ) - 2) * (walkNum A k : ℝ) +
      2 * (((edgesT A).card : ℝ) - ((diamEdges A).card : ℝ)) ≤ (walkNum A 1 : ℝ) ∧
    ((diamEdges A).card : ℝ) ≤ ((edgesT A).card : ℝ) ∧
    ((edgesT A).card : ℝ) ≤ Real.pi * Metric.diam (A : Set R2d) :=
  ⟨hA.ledger_count, hA.ledger_walk, hA.ledger_hopf, hA.ledger_mPi⟩
end Erdos99Lean
end

section -- Erdos99Lean.PolyPerimeter
open scoped EuclideanGeometry
open scoped Classical
namespace Erdos99Lean
noncomputable def cornerPerimeter (X : Finset R2d) : ℝ :=
  ∑ a ∈ X, ‖polySucc X a - a‖
noncomputable def projSum (X : Finset R2d) (u : R2d) : ℝ :=
  ∑ a ∈ X, |inner ℝ (polySucc X a - a) u|
theorem abs_sub_le_sum_Ico (h : ℕ → ℝ) {m n : ℕ} (hmn : m ≤ n) :
    |h n - h m| ≤ ∑ i ∈ Finset.Ico m n, |h (i + 1) - h i| := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    rw [Finset.sum_Ico_succ_top hmn]
    have e : h (n + 1) - h m = (h n - h m) + (h (n + 1) - h n) := by ring
    rw [e]
    have := abs_add_le (h n - h m) (h (n + 1) - h n)
    linarith
theorem image_range_iterate {X : Finset R2d} (hX : InConvexPosition X) (h3 : 3 ≤ X.card) {y : R2d}
    (hy : y ∈ X) :
    (Finset.range X.card).image (fun i => (polySucc X)^[i] y) = X ∧
      Set.InjOn (fun i => (polySucc X)^[i] y) (Finset.range X.card : Set ℕ) := by
  have hmp := polySucc_minimalPeriod hX h3 hy
  have hinj : Set.InjOn (fun i => (polySucc X)^[i] y) (Finset.range X.card : Set ℕ) := by
    intro i hi j hj hij
    have hi' : i < Function.minimalPeriod (polySucc X) y := by
      rw [hmp]; exact Finset.mem_range.1 hi
    have hj' : j < Function.minimalPeriod (polySucc X) y := by
      rw [hmp]; exact Finset.mem_range.1 hj
    exact (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod hi' hj').1 hij
  refine ⟨?_, hinj⟩
  apply Finset.eq_of_subset_of_card_le
  · intro z hz
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
    exact polySucc_iterate_mem hX h3 hy i
  · rw [Finset.card_image_of_injOn hinj, Finset.card_range]
theorem sum_eq_sum_range_iterate {X : Finset R2d} (hX : InConvexPosition X) (h3 : 3 ≤ X.card) {y : R2d}
    (hy : y ∈ X) (φ : R2d → ℝ) :
    ∑ a ∈ X, φ a = ∑ i ∈ Finset.range X.card, φ ((polySucc X)^[i] y) := by
  obtain ⟨himg, hinj⟩ := image_range_iterate hX h3 hy
  have h := Finset.sum_image (f := φ) hinj
  rw [himg] at h
  exact h
theorem two_inner_le_projSum {X : Finset R2d} (hX : InConvexPosition X) (h3 : 3 ≤ X.card) {x y : R2d}
    (hx : x ∈ X) (hy : y ∈ X) (u : R2d) :
    2 * inner ℝ (x - y) u ≤ projSum X u := by
  obtain ⟨k, hk⟩ := polySucc_cycle hX h3 hy hx
  set N := X.card with hN
  have hNpos : 0 < N := by omega
  set h : ℕ → ℝ := fun i => inner ℝ ((polySucc X)^[i] y) u with hh
  have hsum : projSum X u = ∑ i ∈ Finset.range N, |h (i + 1) - h i| := by
    unfold projSum
    rw [sum_eq_sum_range_iterate hX h3 hy]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [hh]
    rw [Function.iterate_succ_apply', inner_sub_left]
  have hkN : k % N < N := Nat.mod_lt _ hNpos
  have hK : h (k % N) = inner ℝ x u := by
    simp only [hh]
    rw [show N = Function.minimalPeriod (polySucc X) y from (polySucc_minimalPeriod hX h3 hy).symm,
      Function.iterate_mod_minimalPeriod_eq, hk]
  have h0 : h 0 = inner ℝ y u := by simp [hh]
  have hNN : h N = inner ℝ y u := by
    simp only [hh]
    rw [iterate_card hX h3 hy]
  have e1 := abs_sub_le_sum_Ico h (Nat.zero_le (k % N))
  have e2 := abs_sub_le_sum_Ico h hkN.le
  have hsplit : ∑ i ∈ Finset.Ico 0 (k % N), |h (i + 1) - h i| +
      ∑ i ∈ Finset.Ico (k % N) N, |h (i + 1) - h i| = ∑ i ∈ Finset.range N, |h (i + 1) - h i| := by
    rw [Finset.range_eq_Ico]
    exact Finset.sum_Ico_consecutive _ (Nat.zero_le _) hkN.le
  have a1 : h (k % N) - h 0 ≤ |h (k % N) - h 0| := le_abs_self _
  have a2 : -(h N - h (k % N)) ≤ |h N - h (k % N)| := neg_le_abs _
  rw [inner_sub_left]
  linarith
theorem det2_rev (a b x : R2d) : Erdos99.det2 (a - b) (x - b) = -Erdos99.det2 (b - a) (x - a) := by
  simp [Erdos99.det2]; ring
theorem sum_abs_inner_hullPairs_le_width {X : Finset R2d} {n : R2d} (hn : ‖n‖ = 1) {lo hi : ℝ}
    (hlev : ∀ x ∈ Erdos99.hullVertices X, lo ≤ inner ℝ x n ∧ inner ℝ x n ≤ hi) (hlohi : lo ≤ hi) :
    ∑ p ∈ Erdos99.hullPairs X, |inner ℝ (p.2 - p.1) n| ≤ 4 * (hi - lo) := by
  set a : R2d × R2d → ℝ := fun p => min (inner ℝ p.1 n) (inner ℝ p.2 n)
  set b : R2d × R2d → ℝ := fun p => max (inner ℝ p.1 n) (inner ℝ p.2 n)
  have habs : ∀ p : R2d × R2d, |inner ℝ (p.2 - p.1) n| =
      ∫ t, (Set.Ioo (a p) (b p)).indicator (fun _ => (1:ℝ)) t := by
    intro p
    rw [MeasureTheory.integral_indicator_const _ measurableSet_Ioo, Real.volume_real_Ioo_of_le
      (min_le_max), smul_eq_mul, mul_one, inner_sub_left, max_sub_min_eq_abs]
  simp_rw [habs]
  rw [← MeasureTheory.integral_finsetSum _
    (fun p _ => Erdos99.integrable_indicator_one_Ioo _ _)]
  have hpt : ∀ t, ∑ p ∈ Erdos99.hullPairs X, (Set.Ioo (a p) (b p)).indicator (fun _ => (1:ℝ)) t ≤
      (Set.Icc lo hi).indicator (fun _ => (4:ℝ)) t := by
    intro t
    have hsum : ∑ p ∈ Erdos99.hullPairs X, (Set.Ioo (a p) (b p)).indicator (fun _ => (1:ℝ)) t =
        (((Erdos99.hullPairs X).filter (Erdos99.CrossesLvl n t)).card : ℝ) := by
      simp only [Set.indicator_apply]
      rw [Finset.sum_boole]
      congr 2
      ext p
      simp only [Finset.mem_filter, a, b, Erdos99.mem_Ioo_min_max_iff, Erdos99.CrossesLvl]
    rw [hsum]
    by_cases ht : t ∈ Set.Icc lo hi
    · rw [Set.indicator_of_mem ht]
      exact_mod_cast Erdos99.card_crossing_le hn t
    · rw [Set.indicator_of_notMem ht]
      have : (Erdos99.hullPairs X).filter (Erdos99.CrossesLvl n t) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro p hp hc
        obtain ⟨h1, h2, -⟩ := Erdos99.hullPairs_mem hp
        unfold Erdos99.CrossesLvl at hc
        rw [← Erdos99.mem_Ioo_min_max_iff] at hc
        apply ht
        obtain ⟨l1, u1⟩ := hlev _ h1
        obtain ⟨l2, u2⟩ := hlev _ h2
        exact ⟨le_trans (le_min l1 l2) hc.1.le, le_trans hc.2.le (max_le u1 u2)⟩
      rw [this]; simp
  refine (MeasureTheory.integral_mono
    (MeasureTheory.integrable_finsetSum _ fun p _ => Erdos99.integrable_indicator_one_Ioo _ _)
    ((MeasureTheory.integrable_indicator_iff measurableSet_Icc).2
      (MeasureTheory.integrableOn_const (by simp))) hpt).trans ?_
  rw [MeasureTheory.integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc_of_le hlohi,
    smul_eq_mul]
  linarith
theorem projSum_le_two_mul {X : Finset R2d} (hX : InConvexPosition X) (h3 : 3 ≤ X.card) {n : R2d}
    (hn : ‖n‖ = 1) {lo hi : ℝ} (hlev : ∀ x ∈ X, lo ≤ inner ℝ x n ∧ inner ℝ x n ≤ hi) :
    projSum X n ≤ 2 * (hi - lo) := by
  have hhv := hullVertices_eq hX
  obtain ⟨x0, hx0⟩ : X.Nonempty := Finset.card_pos.1 (by omega)
  have hlohi : lo ≤ hi := le_trans (hlev x0 hx0).1 (hlev x0 hx0).2
  set f1 : R2d → R2d × R2d := fun a => (a, polySucc X a) with hf1
  set f2 : R2d → R2d × R2d := fun a => (polySucc X a, a) with hf2
  have hsub : X.image f1 ∪ X.image f2 ⊆ Erdos99.hullPairs X := by
    intro p hp
    unfold Erdos99.hullPairs
    rw [hhv]
    rcases Finset.mem_union.1 hp with hp | hp
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hp
      have hs := isSide_polySucc hX h3 ha
      refine Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨ha, hs.2.1, hs.2.2.1⟩, Or.inl ?_⟩
      intro x hx
      exact hs.2.2.2 x hx
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hp
      have hs := isSide_polySucc hX h3 ha
      refine Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨hs.2.1, ha, fun h => hs.2.2.1 h.symm⟩,
        Or.inr ?_⟩
      intro x hx
      show Erdos99.det2 (a - polySucc X a) (x - polySucc X a) ≤ 0
      rw [det2_rev]
      have := hs.2.2.2 x hx
      linarith
  have hdisj : Disjoint (X.image f1) (X.image f2) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hp1
    obtain ⟨b, hb, hba⟩ := Finset.mem_image.1 hp2
    simp only [hf1, hf2, Prod.mk.injEq] at hba
    have hs1 := isSide_polySucc hX h3 ha
    have hs2 := isSide_polySucc hX h3 hb
    rw [hba.1] at hs2
    rw [← hba.2] at hs1
    exact not_isSide_both hX h3 hs1 hs2
  have hi1 : Set.InjOn f1 (X : Set R2d) := fun a _ b _ h => (Prod.mk.injEq _ _ _ _ ▸ h).1
  have hi2 : Set.InjOn f2 (X : Set R2d) := fun a _ b _ h => (Prod.mk.injEq _ _ _ _ ▸ h).2
  have hY : ∑ p ∈ X.image f1 ∪ X.image f2, |inner ℝ (p.2 - p.1) n| = 2 * projSum X n := by
    rw [Finset.sum_union hdisj, Finset.sum_image hi1, Finset.sum_image hi2]
    unfold projSum
    rw [two_mul]
    congr 1
    refine Finset.sum_congr rfl (fun a _ => ?_)
    simp only [hf2]
    rw [← abs_neg, ← inner_neg_left, neg_sub]
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := fun p => |inner ℝ (p.2 - p.1) n|) (fun _ _ _ => abs_nonneg _)
  have hup := sum_abs_inner_hullPairs_le_width (X := X) hn (lo := lo) (hi := hi)
    (fun x hx => hlev x (by rw [← hhv]; exact hx)) hlohi
  linarith
theorem continuous_projSum (X : Finset R2d) :
    Continuous (fun θ : ℝ => projSum X (Erdos99.unitVec θ)) := by
  unfold projSum
  exact continuous_finsetSum _ fun a _ => (continuous_const.inner continuous_unitVec).abs
theorem integral_projSum (X : Finset R2d) :
    ∫ θ in (0 : ℝ)..Real.pi, projSum X (Erdos99.unitVec θ) = 2 * cornerPerimeter X := by
  have hcont : ∀ v : R2d, Continuous (fun θ : ℝ => |v 0 * Real.cos θ + v 1 * Real.sin θ|) :=
    fun v => by fun_prop
  have hF : ∀ θ : ℝ, projSum X (Erdos99.unitVec θ) = ∑ a ∈ X,
      |(polySucc X a - a) 0 * Real.cos θ + (polySucc X a - a) 1 * Real.sin θ| := by
    intro θ
    simp only [projSum, Erdos99.inner_unitVec]
  simp_rw [hF]
  rw [intervalIntegral.integral_finsetSum fun a _ => (hcont _).intervalIntegrable _ _]
  unfold cornerPerimeter
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Erdos99.integral_abs_lin, ← Erdos99.norm_sq_coord, Real.sqrt_sq (norm_nonneg _)]
theorem inner_le_of_mem_convexHull {P : Finset ℂ} {u : R2d} {c : ℝ}
    (h : ∀ w ∈ P, inner ℝ (Erdos99.toC.symm w) u ≤ c) {z : ℂ} (hz : z ∈ convexHull ℝ (P : Set ℂ)) :
    inner ℝ (Erdos99.toC.symm z) u ≤ c := by
  have hlin : IsLinearMap ℝ (fun w : ℂ => inner ℝ (Erdos99.toC.symm w) u) :=
    ⟨fun x y => by rw [map_add, inner_add_left],
      fun r x => by rw [map_smul, real_inner_smul_left, smul_eq_mul]⟩
  exact convexHull_min (fun w hw => h w hw) (convex_halfSpace_le hlin c) hz
theorem le_inner_of_mem_convexHull {P : Finset ℂ} {u : R2d} {c : ℝ}
    (h : ∀ w ∈ P, c ≤ inner ℝ (Erdos99.toC.symm w) u) {z : ℂ} (hz : z ∈ convexHull ℝ (P : Set ℂ)) :
    c ≤ inner ℝ (Erdos99.toC.symm z) u := by
  have hlin : IsLinearMap ℝ (fun w : ℂ => inner ℝ (Erdos99.toC.symm w) u) :=
    ⟨fun x y => by rw [map_add, inner_add_left],
      fun r x => by rw [map_smul, real_inner_smul_left, smul_eq_mul]⟩
  exact convexHull_min (fun w hw => h w hw) (convex_halfSpace_ge hlin c) hz
theorem extremePoints_convexHull_eq (S : Finset ℂ) :
    Set.extremePoints ℝ (convexHull ℝ (S : Set ℂ)) = (hullCorners S : Set ℂ) := by
  ext z
  constructor
  · intro hz
    exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨extremePoints_convexHull_subset hz, hz⟩)
  · intro hz
    exact (Finset.mem_filter.1 (Finset.mem_coe.1 hz)).2
theorem convexHull_hullCorners (S : Finset ℂ) :
    convexHull ℝ (hullCorners S : Set ℂ) = convexHull ℝ (S : Set ℂ) := by
  have hK := closure_convexHull_extremePoints (S.finite_toSet.isCompact_convexHull (𝕜 := ℝ))
    (convex_convexHull ℝ (S : Set ℂ))
  rw [extremePoints_convexHull_eq] at hK
  rw [← hK, ((hullCorners S).finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed.closure_eq]
theorem hullCorners_subset (S : Finset ℂ) : hullCorners S ⊆ S := Finset.filter_subset _ _
theorem mem_cornersR_hullCorners {S : Finset ℂ} {x : R2d} :
    x ∈ cornersR (hullCorners S) ↔ Erdos99.toC x ∈ hullCorners S :=
  mem_cornersR _ x
theorem inConvexPosition_cornersR_hullCorners (S : Finset ℂ) :
    InConvexPosition (cornersR (hullCorners S)) := by
  intro x hx
  have hc : Erdos99.cVerts (cornersR (hullCorners S)) = hullCorners S :=
    Erdos99.cVerts_image_symm (hullCorners S)
  have hx' := (mem_cornersR _ x).1 hx
  have hext : Erdos99.toC x ∈ Set.extremePoints ℝ (convexHull ℝ (hullCorners S : Set ℂ)) := by
    rw [convexHull_hullCorners]
    exact (Finset.mem_filter.1 hx').2
  have h := Erdos99.mem_hullVertices_of_isHV hx (by rw [hc]; exact hext)
  exact (Finset.mem_filter.1 h).2
theorem three_le_card_cornersR_hullCorners {S : Finset ℂ}
    (hS : (interior (convexHull ℝ (S : Set ℂ))).Nonempty) : 3 ≤ (cornersR (hullCorners S)).card := by
  rw [card_cornersR]
  apply Erdos99.three_le_card_of_interior
  rw [convexHull_hullCorners]
  exact hS
theorem polyPerimeter_eq_cornerPerimeter {S : Finset ℂ}
    (hS : (interior (convexHull ℝ (S : Set ℂ))).Nonempty) :
    polyPerimeter S = cornerPerimeter (cornersR (hullCorners S)) := by
  set H := hullCorners S with hH
  set X := cornersR H with hXdef
  have hX : InConvexPosition X := inConvexPosition_cornersR_hullCorners S
  have h3 : 3 ≤ X.card := three_le_card_cornersR_hullCorners hS
  set φ : R2d → Sym2 ℂ := fun a => s(Erdos99.toC a, Erdos99.toC (polySucc X a)) with hφ
  have himg : Erdos99.cSides H = X.image φ := by
    ext e
    constructor
    · intro he
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 he
      have hs : Erdos99.IsCSide H p.1 p.2 := (Finset.mem_filter.1 hp).2
      have hs' : IsSide X (Erdos99.toC.symm p.1) (Erdos99.toC.symm p.2) := by
        rw [isSide_iff_isCSide, LinearIsometryEquiv.apply_symm_apply,
          LinearIsometryEquiv.apply_symm_apply]
        exact hs
      have ha : Erdos99.toC.symm p.1 ∈ X := hs'.1
      have hsucc := IsSide.succ_unique hX (isSide_polySucc hX h3 ha) hs'
      refine Finset.mem_image.2 ⟨Erdos99.toC.symm p.1, ha, ?_⟩
      simp only [hφ]
      rw [hsucc, LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]
    · intro he
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 he
      exact mk_mem_cSides_of_isSide (isSide_polySucc hX h3 ha)
  have hinj : Set.InjOn φ (X : Set R2d) := by
    intro a ha b hb hab
    simp only [hφ] at hab
    rcases Sym2.eq_iff.1 hab with ⟨e1, -⟩ | ⟨e1, e2⟩
    · exact Erdos99.toC.injective e1
    · exfalso
      have e1' : a = polySucc X b := Erdos99.toC.injective e1
      have e2' : polySucc X a = b := Erdos99.toC.injective e2
      have hs1 := isSide_polySucc hX h3 (Finset.mem_coe.1 ha)
      have hs2 := isSide_polySucc hX h3 (Finset.mem_coe.1 hb)
      rw [e2'] at hs1
      rw [← e1'] at hs2
      exact not_isSide_both hX h3 hs1 hs2
  unfold polyPerimeter
  rw [← hH, himg, Finset.sum_image hinj]
  unfold cornerPerimeter
  refine Finset.sum_congr rfl (fun a _ => ?_)
  simp only [hφ]
  show dist (Erdos99.toC a) (Erdos99.toC (polySucc X a)) = ‖polySucc X a - a‖
  rw [LinearIsometryEquiv.dist_map, dist_eq_norm, norm_sub_rev]
theorem exists_max_min_inner {X : Finset R2d} (hne : X.Nonempty) (u : R2d) :
    ∃ xM ∈ X, ∃ xm ∈ X, ∀ z ∈ X, inner ℝ xm u ≤ inner ℝ z u ∧ inner ℝ z u ≤ inner ℝ xM u := by
  obtain ⟨xM, hxM, hM⟩ := Finset.exists_max_image X (fun x => inner ℝ x u) hne
  obtain ⟨xm, hxm, hm⟩ := Finset.exists_min_image X (fun x => inner ℝ x u) hne
  exact ⟨xM, hxM, xm, hxm, fun z hz => ⟨hm z hz, hM z hz⟩⟩
theorem cornerPerimeter_le_pi_mul_diam {X : Finset R2d} (hX : InConvexPosition X) (h3 : 3 ≤ X.card) :
    cornerPerimeter X ≤ Real.pi * Metric.diam (X : Set R2d) := by
  have hne : X.Nonempty := Finset.card_pos.1 (by omega)
  have hb : Bornology.IsBounded (X : Set R2d) := X.finite_toSet.isBounded
  have hpt : ∀ θ : ℝ, projSum X (Erdos99.unitVec θ) ≤ 2 * Metric.diam (X : Set R2d) := by
    intro θ
    set u := Erdos99.unitVec θ
    have hu : ‖u‖ = 1 := Erdos99.norm_unitVec θ
    obtain ⟨xM, hxM, xm, hxm, hlev⟩ := exists_max_min_inner hne u
    have h1 := projSum_le_two_mul hX h3 hu hlev
    have h2 : inner ℝ xM u - inner ℝ xm u ≤ Metric.diam (X : Set R2d) := by
      rw [← inner_sub_left]
      have h4 := real_inner_le_norm (xM - xm) u
      rw [hu, mul_one, ← dist_eq_norm] at h4
      exact h4.trans (Metric.dist_le_diam_of_mem hb hxM hxm)
    linarith
  have hI := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) Real.pi_pos.le
    ((continuous_projSum X).intervalIntegrable 0 Real.pi)
    ((continuous_const (y := 2 * Metric.diam (X : Set R2d))).intervalIntegrable 0 Real.pi)
    (fun θ _ => hpt θ)
  rw [integral_projSum, intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hI
  linarith
theorem diam_cornersR (P : Finset ℂ) :
    Metric.diam (cornersR P : Set R2d) = Metric.diam (P : Set ℂ) := by
  unfold cornersR
  rw [Finset.coe_image]
  exact Erdos99.toC.symm.diam_image _
theorem barbierBound : BarbierBound := by
  intro S hS
  rw [polyPerimeter_eq_cornerPerimeter hS]
  have h1 := cornerPerimeter_le_pi_mul_diam (inConvexPosition_cornersR_hullCorners S)
    (three_le_card_cornersR_hullCorners hS)
  rw [diam_cornersR] at h1
  have h2 : Metric.diam (hullCorners S : Set ℂ) ≤ Metric.diam (S : Set ℂ) :=
    Metric.diam_mono (Finset.coe_subset.2 (hullCorners_subset S)) S.finite_toSet.isBounded
  nlinarith [Real.pi_pos]
theorem projSum_mono {S S' : Finset ℂ} (hS : (interior (convexHull ℝ (S : Set ℂ))).Nonempty)
    (hS' : (interior (convexHull ℝ (S' : Set ℂ))).Nonempty)
    (hSS' : (S : Set ℂ) ⊆ convexHull ℝ (S' : Set ℂ)) {u : R2d} (hu : ‖u‖ = 1) :
    projSum (cornersR (hullCorners S)) u ≤ projSum (cornersR (hullCorners S')) u := by
  set X := cornersR (hullCorners S)
  set X' := cornersR (hullCorners S')
  have hX' : InConvexPosition X' := inConvexPosition_cornersR_hullCorners S'
  have h3' : 3 ≤ X'.card := three_le_card_cornersR_hullCorners hS'
  have hne' : X'.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨xM, hxM, xm, hxm, hlev'⟩ := exists_max_min_inner hne' u
  have hHH : ∀ w ∈ hullCorners S', Erdos99.toC.symm w ∈ X' := by
    intro w hw
    rw [mem_cornersR, LinearIsometryEquiv.apply_symm_apply]
    exact hw
  have hlev : ∀ z ∈ X, inner ℝ xm u ≤ inner ℝ z u ∧ inner ℝ z u ≤ inner ℝ xM u := by
    intro z hz
    have hz1 : Erdos99.toC z ∈ hullCorners S := (mem_cornersR _ z).1 hz
    have hz2 : Erdos99.toC z ∈ convexHull ℝ (hullCorners S' : Set ℂ) := by
      rw [convexHull_hullCorners]
      exact hSS' (Finset.mem_coe.2 (hullCorners_subset S hz1))
    have a1 := le_inner_of_mem_convexHull (fun w hw => (hlev' _ (hHH w hw)).1) hz2
    have a2 := inner_le_of_mem_convexHull (fun w hw => (hlev' _ (hHH w hw)).2) hz2
    rw [LinearIsometryEquiv.symm_apply_apply] at a1 a2
    exact ⟨a1, a2⟩
  have h1 := projSum_le_two_mul (inConvexPosition_cornersR_hullCorners S)
    (three_le_card_cornersR_hullCorners hS) hu hlev
  have h2 := two_inner_le_projSum hX' h3' hxM hxm u
  rw [inner_sub_left] at h2
  linarith
theorem perimeterMono : PerimeterMono := by
  intro S S' hS hSS'
  have hsub : convexHull ℝ (S : Set ℂ) ⊆ convexHull ℝ (S' : Set ℂ) :=
    convexHull_min hSS' (convex_convexHull ℝ _)
  have hS' : (interior (convexHull ℝ (S' : Set ℂ))).Nonempty := hS.mono (interior_mono hsub)
  rw [polyPerimeter_eq_cornerPerimeter hS, polyPerimeter_eq_cornerPerimeter hS']
  have hI := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) Real.pi_pos.le
    ((continuous_projSum (cornersR (hullCorners S))).intervalIntegrable 0 Real.pi)
    ((continuous_projSum (cornersR (hullCorners S'))).intervalIntegrable 0 Real.pi)
    (fun θ _ => projSum_mono hS hS' hSS' (Erdos99.norm_unitVec θ))
  rw [integral_projSum, integral_projSum] at hI
  linarith
theorem dirWidth_hull_eq {S : Finset ℂ} (hS : (interior (convexHull ℝ (S : Set ℂ))).Nonempty)
    {u : R2d} (hu : ‖u‖ = 1) :
    2 * dirWidth (Erdos99.toC ⁻¹' convexHull ℝ (S : Set ℂ)) u =
      projSum (cornersR (hullCorners S)) u := by
  set X := cornersR (hullCorners S)
  set K := Erdos99.toC ⁻¹' convexHull ℝ (S : Set ℂ)
  have hX : InConvexPosition X := inConvexPosition_cornersR_hullCorners S
  have h3 : 3 ≤ X.card := three_le_card_cornersR_hullCorners hS
  have hne : X.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨xM, hxM, xm, hxm, hlev⟩ := exists_max_min_inner hne u
  have hHH : ∀ w ∈ hullCorners S, Erdos99.toC.symm w ∈ X := by
    intro w hw
    rw [mem_cornersR, LinearIsometryEquiv.apply_symm_apply]
    exact hw
  have hK : ∀ p ∈ K, inner ℝ xm u ≤ inner ℝ p u ∧ inner ℝ p u ≤ inner ℝ xM u := by
    intro p hp
    have hp' : Erdos99.toC p ∈ convexHull ℝ (hullCorners S : Set ℂ) := by
      rw [convexHull_hullCorners]; exact hp
    have a1 := le_inner_of_mem_convexHull (fun w hw => (hlev _ (hHH w hw)).1) hp'
    have a2 := inner_le_of_mem_convexHull (fun w hw => (hlev _ (hHH w hw)).2) hp'
    rw [LinearIsometryEquiv.symm_apply_apply] at a1 a2
    exact ⟨a1, a2⟩
  have hXK : ∀ x ∈ X, x ∈ K := by
    intro x hx
    show Erdos99.toC x ∈ convexHull ℝ (S : Set ℂ)
    exact subset_convexHull ℝ _ (Finset.mem_coe.2 (hullCorners_subset S ((mem_cornersR _ x).1 hx)))
  have hW : dirWidth K u = inner ℝ (xM - xm) u := by
    apply le_antisymm
    · unfold dirWidth
      apply csSup_le (((Set.nonempty_of_mem (hXK xM hxM)).prod
        (Set.nonempty_of_mem (hXK xm hxm))).image _)
      rintro _ ⟨⟨p, q⟩, ⟨hp, hq⟩, rfl⟩
      show inner ℝ (p - q) u ≤ inner ℝ (xM - xm) u
      rw [inner_sub_left, inner_sub_left]
      have := hK p hp; have := hK q hq
      linarith
    · unfold dirWidth
      apply le_csSup
      · refine ⟨inner ℝ xM u - inner ℝ xm u, ?_⟩
        rintro _ ⟨⟨p, q⟩, ⟨hp, hq⟩, rfl⟩
        show inner ℝ (p - q) u ≤ _
        rw [inner_sub_left]
        have := hK p hp; have := hK q hq
        linarith
      · exact ⟨(xM, xm), ⟨hXK xM hxM, hXK xm hxm⟩, rfl⟩
  have h1 := projSum_le_two_mul hX h3 hu hlev
  have h2 := two_inner_le_projSum hX h3 hxM hxm u
  rw [hW]
  rw [inner_sub_left] at h2 ⊢
  linarith
theorem convexPerimeter_hull_eq {S : Finset ℂ} (hS : (interior (convexHull ℝ (S : Set ℂ))).Nonempty) :
    convexPerimeter (Erdos99.toC ⁻¹' convexHull ℝ (S : Set ℂ)) = polyPerimeter S := by
  set K := Erdos99.toC ⁻¹' convexHull ℝ (S : Set ℂ)
  have hb : Bornology.IsBounded (convexHull ℝ (S : Set ℂ)) :=
    (S.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isBounded
  have hKb : Bornology.IsBounded K := by
    refine Metric.isBounded_iff.2 ⟨Metric.diam (convexHull ℝ (S : Set ℂ)), fun p hp q hq => ?_⟩
    rw [← LinearIsometryEquiv.dist_map Erdos99.toC p q]
    exact Metric.dist_le_diam_of_mem hb hp hq
  have hKne : K.Nonempty := by
    obtain ⟨z, hz⟩ := hS
    refine ⟨Erdos99.toC.symm z, ?_⟩
    show Erdos99.toC (Erdos99.toC.symm z) ∈ convexHull ℝ (S : Set ℂ)
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact interior_subset hz
  rw [convexPerimeter_eq_integral_dirWidth hKne hKb, polyPerimeter_eq_cornerPerimeter hS]
  have hc : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi, dirWidth K (Erdos99.unitVec θ) =
      (1 / 2 : ℝ) * projSum (cornersR (hullCorners S)) (Erdos99.unitVec θ) := by
    intro θ _
    have := dirWidth_hull_eq hS (Erdos99.norm_unitVec θ)
    linarith
  rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_const_mul, integral_projSum]
  ring
theorem polyPerimeter_le_pi_mul_diam_hull {S : Finset ℂ}
    (hS : (interior (convexHull ℝ (S : Set ℂ))).Nonempty) :
    polyPerimeter S ≤ Real.pi * Metric.diam (Erdos99.toC ⁻¹' convexHull ℝ (S : Set ℂ)) := by
  rw [← convexPerimeter_hull_eq hS]
  have hb : Bornology.IsBounded (convexHull ℝ (S : Set ℂ)) :=
    (S.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isBounded
  have hKb : Bornology.IsBounded (Erdos99.toC ⁻¹' convexHull ℝ (S : Set ℂ)) := by
    refine Metric.isBounded_iff.2 ⟨Metric.diam (convexHull ℝ (S : Set ℂ)), fun p hp q hq => ?_⟩
    rw [← LinearIsometryEquiv.dist_map Erdos99.toC p q]
    exact Metric.dist_le_diam_of_mem hb hp hq
  have hKne : (Erdos99.toC ⁻¹' convexHull ℝ (S : Set ℂ)).Nonempty := by
    obtain ⟨z, hz⟩ := hS
    refine ⟨Erdos99.toC.symm z, ?_⟩
    show Erdos99.toC (Erdos99.toC.symm z) ∈ convexHull ℝ (S : Set ℂ)
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact interior_subset hz
  exact (convexPerimeter_le_pi_mul_diam hKne hKb).2
end Erdos99Lean
end

section -- Erdos99Lean.S0a
open scoped EuclideanGeometry
open scoped Classical
namespace Erdos99Lean
def BonnesenAt (K : Set R2d) : Prop :=
  Real.pi ^ 2 * (encRadius K - inRadius K) ^ 2 ≤ convexPerimeter K ^ 2 - 4 * Real.pi * planeArea K
def Bonnesen : Prop :=
  ∀ K : Set R2d, IsCompact K → Convex ℝ K → (interior K).Nonempty → BonnesenAt K
def L4AreaAt (A : Finset R2d) : Prop :=
  Real.pi * Metric.diam (A : Set R2d) ^ 2 / 4 - 2 * Real.pi / Real.sqrt 3 * Metric.diam (A : Set R2d) ≤
    planeArea (convexHull ℝ (A : Set R2d))
def L4Area : Prop :=
  ∀ (n : ℕ) (A : Finset R2d), IsOptimal n A → 2 ≤ Metric.diam (A : Set R2d) → L4AreaAt A
theorem nonempty_of_diam_pos {A : Finset R2d} (hD : 0 < Metric.diam (A : Set R2d)) : A.Nonempty := by
  rcases A.eq_empty_or_nonempty with h | h
  · rw [h, Finset.coe_empty, Metric.diam_empty] at hD
    exact absurd hD (lt_irrefl 0)
  · exact h
theorem encRadius_le_of_pair {K : Set R2d} {D : ℝ} (hD0 : 0 ≤ D) (hD : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ D)
    {t w : R2d} (ht : t ∈ K) (hw : w ∈ K) (htw : dist t w = D) : encRadius K ≤ 9 / 10 * D := by
  apply encRadius_le ⟨t, ht⟩ (c := midpoint ℝ t w)
  intro y hy
  rw [Metric.mem_closedBall]
  have hdiam : Metric.diam (((({t, w} : Finset R2d)) : Set R2d)) = D := by
    rw [Finset.coe_insert, Finset.coe_singleton, Metric.diam_pair, htw]
  have hsub : (({t, w} : Finset R2d) : Set R2d) ⊆ Metric.closedBall y D := by
    intro z hz
    rw [Finset.coe_insert, Finset.coe_singleton] at hz
    rw [Metric.mem_closedBall]
    rcases Set.mem_insert_iff.1 hz with h1 | h1
    · rw [h1]
      exact hD _ ht _ hy
    · rw [Set.mem_singleton_iff.1 h1]
      exact hD _ hw _ hy
  have h := midpoint_dist_sq_le hsub (Finset.mem_insert_self t {w})
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self w)) (by rw [hdiam, htw])
  rw [hdiam] at h
  have h2 : dist (midpoint ℝ t w) y ^ 2 ≤ (9 / 10 * D) ^ 2 := by nlinarith [sq_nonneg D]
  rw [dist_comm]
  exact (pow_le_pow_iff_left₀ dist_nonneg (by linarith) two_ne_zero).1 h2
theorem s0a_arith {R r L a D : ℝ} (hBon : Real.pi ^ 2 * (R - r) ^ 2 ≤ L ^ 2 - 4 * Real.pi * a)
    (hL : L ^ 2 ≤ (Real.pi * D) ^ 2) (ha : Real.pi * D ^ 2 / 4 - 2 * Real.pi / Real.sqrt 3 * D ≤ a)
    (hr : r ≤ D - R) (hR : D / 2 ≤ R) : R - D / 2 ≤ Real.sqrt (2 * D / Real.sqrt 3) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hkey : Real.pi ^ 2 * (R - r) ^ 2 ≤ Real.pi ^ 2 * (8 * D / Real.sqrt 3) := by
    have h4 : 4 * Real.pi * (Real.pi * D ^ 2 / 4 - 2 * Real.pi / Real.sqrt 3 * D) ≤ 4 * Real.pi * a :=
      mul_le_mul_of_nonneg_left ha (by positivity)
    have e : (Real.pi * D) ^ 2 - 4 * Real.pi * (Real.pi * D ^ 2 / 4 - 2 * Real.pi / Real.sqrt 3 * D) =
        Real.pi ^ 2 * (8 * D / Real.sqrt 3) := by
      ring
    linarith
  have hsq : (R - r) ^ 2 ≤ 8 * D / Real.sqrt 3 := le_of_mul_le_mul_left hkey (by positivity)
  have h2 : (2 * R - D) ^ 2 ≤ (R - r) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have h3 : (R - D / 2) ^ 2 ≤ 2 * D / Real.sqrt 3 := by
    have e1 : (R - D / 2) ^ 2 = (2 * R - D) ^ 2 / 4 := by ring
    have e2 : 2 * D / Real.sqrt 3 = 8 * D / Real.sqrt 3 / 4 := by ring
    rw [e1, e2]
    exact div_le_div_of_nonneg_right (h2.trans hsq) (by norm_num)
  exact (le_abs_self _).trans (Real.abs_le_sqrt h3)
theorem s0a_of_body {K : Set R2d} {A : Finset R2d} (hA : A.Nonempty) (hAK : (A : Set R2d) ⊆ K)
    (hconv : Convex ℝ K) (hK : IsCompact K)
    (hw : ∀ u : R2d, ‖u‖ = 1 → dirWidth K u = Metric.diam (A : Set R2d))
    (hBon : BonnesenAt K) (hL4 : L4AreaAt A) :
    encRadius K - Metric.diam (A : Set R2d) / 2 ≤ Real.sqrt (2 * Metric.diam (A : Set R2d) / Real.sqrt 3) := by
  have hKne : K.Nonempty := (Finset.coe_nonempty.2 hA).mono hAK
  have hbd : Bornology.IsBounded K := hK.isBounded
  have hper : convexPerimeter K = Real.pi * Metric.diam (A : Set R2d) := barbier hKne hbd hw
  have harea : planeArea (convexHull ℝ (A : Set R2d)) ≤ planeArea K :=
    ENNReal.toReal_mono hK.measure_lt_top.ne (MeasureTheory.measure_mono (convexHull_min hAK hconv))
  obtain ⟨-, hdist⟩ := dist_le_of_constWidth hKne hbd hw
  have hr : inRadius K ≤ Metric.diam (A : Set R2d) - encRadius K := inRadius_le_sub hKne hdist
  obtain ⟨t, ht, w, hw', htw⟩ := exists_dist_eq_diam A hA
  have hR : Metric.diam (A : Set R2d) / 2 ≤ encRadius K := by
    have h0 := half_dist_le_encRadius hbd (hAK (Finset.mem_coe.2 ht)) (hAK (Finset.mem_coe.2 hw'))
    rwa [htw] at h0
  have hL : convexPerimeter K ^ 2 ≤ (Real.pi * Metric.diam (A : Set R2d)) ^ 2 := le_of_eq (by rw [hper])
  unfold L4AreaAt at hL4
  exact s0a_arith hBon hL (hL4.trans harea) hr hR
theorem palBody_incircle (hPal : PalCompletion) {A : Finset R2d} (hA : A.Nonempty) :
    Metric.closedBall (palCentre hPal A) (Metric.diam (A : Set R2d) - palRadius hPal A) ⊆ palBody hPal A ∧
      inRadius (palBody hPal A) = Metric.diam (A : Set R2d) - palRadius hPal A := by
  obtain ⟨hAK, hconv, hK, hw⟩ := palBody_spec hPal hA
  exact constWidth_incircle ((Finset.coe_nonempty.2 hA).mono hAK) hK hconv hw
theorem palRadius_le_nine_tenths (hPal : PalCompletion) {A : Finset R2d} (hA : A.Nonempty) :
    palRadius hPal A ≤ 9 / 10 * Metric.diam (A : Set R2d) := by
  obtain ⟨hAK, -, hK, hw⟩ := palBody_spec hPal hA
  have hKne : (palBody hPal A).Nonempty := (Finset.coe_nonempty.2 hA).mono hAK
  obtain ⟨hD0, hdist⟩ := dist_le_of_constWidth hKne hK.isBounded hw
  obtain ⟨t, ht, w, hw', htw⟩ := exists_dist_eq_diam A hA
  exact encRadius_le_of_pair hD0 hdist (hAK (Finset.mem_coe.2 ht)) (hAK (Finset.mem_coe.2 hw')) htw
theorem palBody_interior (hPal : PalCompletion) {A : Finset R2d} (hD : 0 < Metric.diam (A : Set R2d)) :
    (interior (palBody hPal A)).Nonempty := by
  have hA := nonempty_of_diam_pos hD
  have h1 := palRadius_le_nine_tenths hPal hA
  exact interior_nonempty_of_closedBall_subset (by linarith) (palBody_incircle hPal hA).1
theorem s0a (hPal : PalCompletion) (hBon : Bonnesen) {A : Finset R2d} (hD : 0 < Metric.diam (A : Set R2d))
    (hL4 : L4AreaAt A) :
    palRadius hPal A - Metric.diam (A : Set R2d) / 2 ≤
      Real.sqrt (2 * Metric.diam (A : Set R2d) / Real.sqrt 3) := by
  have hA := nonempty_of_diam_pos hD
  obtain ⟨hAK, hconv, hK, hw⟩ := palBody_spec hPal hA
  exact s0a_of_body hA hAK hconv hK hw (hBon _ hK hconv (palBody_interior hPal hD)) hL4
theorem IsOptimal.s0a (hPal : PalCompletion) (hBon : Bonnesen) (hL4 : L4Area) {n : ℕ} {A : Finset R2d}
    (hA : IsOptimal n A) (hD : 2 ≤ Metric.diam (A : Set R2d)) :
    palRadius hPal A - Metric.diam (A : Set R2d) / 2 ≤
      Real.sqrt (2 * Metric.diam (A : Set R2d) / Real.sqrt 3) :=
  Erdos99Lean.s0a hPal hBon (by linarith) (hL4 n A hA hD)
theorem palRho_sq (hPal : PalCompletion) {A : Finset R2d} (hA : A.Nonempty) :
    palRho hPal A ^ 2 = (palRadius hPal A - Metric.diam (A : Set R2d) / 2) *
      (palRadius hPal A - Metric.diam (A : Set R2d) / 2 + Metric.diam (A : Set R2d)) := by
  have h := palRadius_ge hPal hA
  have hD : 0 ≤ Metric.diam (A : Set R2d) := Metric.diam_nonneg
  unfold palRho
  rw [Real.sq_sqrt (mul_nonneg (by linarith) (by linarith))]
  ring
theorem IsOptimal.s0a_rho (hPal : PalCompletion) (hBon : Bonnesen) (hL4 : L4Area) {n : ℕ} {A : Finset R2d}
    (hA : IsOptimal n A) (hD : 2 ≤ Metric.diam (A : Set R2d)) :
    palRho hPal A ^ 2 = (palRadius hPal A - Metric.diam (A : Set R2d) / 2) *
        (palRadius hPal A - Metric.diam (A : Set R2d) / 2 + Metric.diam (A : Set R2d)) ∧
      palRho hPal A ^ 2 ≤ Real.sqrt (2 * Metric.diam (A : Set R2d) / Real.sqrt 3) *
        (Real.sqrt (2 * Metric.diam (A : Set R2d) / Real.sqrt 3) + Metric.diam (A : Set R2d)) := by
  have hne := nonempty_of_diam_pos (by linarith : 0 < Metric.diam (A : Set R2d))
  have hM := hA.s0a hPal hBon hL4 hD
  have hM0 := palRadius_ge hPal hne
  have hsq := palRho_sq hPal hne
  refine ⟨hsq, ?_⟩
  rw [hsq]
  exact mul_le_mul hM (by linarith) (by linarith) (Real.sqrt_nonneg _)
theorem s0a_consts :
    Real.sqrt (2 / Real.sqrt 3) ≤ 10746 / 10000 ∧ Real.sqrt (2 / Real.sqrt 3) ≤ (10367 / 10000) ^ 2 ∧
      Real.sqrt (2 / Real.sqrt 3) ^ 2 ≤ 2 * (10367 / 10000) * (5571 / 10000) := by
  have h3 : (1732 / 1000 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hp : (0 : ℝ) < Real.sqrt 3 := by positivity
  have hnn : (0 : ℝ) ≤ 2 / Real.sqrt 3 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [Real.sqrt_le_left (by norm_num), div_le_iff₀ hp]
    nlinarith
  · rw [Real.sqrt_le_left (by positivity), div_le_iff₀ hp]
    nlinarith
  · rw [Real.sq_sqrt hnn, div_le_iff₀ hp]
    nlinarith
theorem IsOptimal.s0a_decimal (hPal : PalCompletion) (hBon : Bonnesen) (hL4 : L4Area) {n : ℕ} {A : Finset R2d}
    (hA : IsOptimal n A) (hD : 2 ≤ Metric.diam (A : Set R2d)) :
    palRadius hPal A - Metric.diam (A : Set R2d) / 2 ≤ 10746 / 10000 * Real.sqrt (Metric.diam (A : Set R2d)) := by
  have hM := hA.s0a hPal hBon hL4 hD
  have e : Real.sqrt (2 * Metric.diam (A : Set R2d) / Real.sqrt 3) =
      Real.sqrt (2 / Real.sqrt 3) * Real.sqrt (Metric.diam (A : Set R2d)) := by
    rw [show 2 * Metric.diam (A : Set R2d) / Real.sqrt 3 = 2 / Real.sqrt 3 * Metric.diam (A : Set R2d) by ring,
      Real.sqrt_mul (by positivity)]
  rw [e] at hM
  have hc := s0a_consts.1
  have h1 := mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg (Metric.diam (A : Set R2d)))
  linarith
theorem rho_bound {D R : ℝ} (hD0 : 0 ≤ D) (hR : D / 2 ≤ R) (hM : R - D / 2 ≤ Real.sqrt (2 * D / Real.sqrt 3)) :
    Real.sqrt ((R - D / 2) * (R + D / 2)) ≤
      10367 / 10000 * Real.sqrt (Real.sqrt D) ^ 3 + 5571 / 10000 * Real.sqrt (Real.sqrt D) := by
  obtain ⟨q, hq⟩ : ∃ q, q = Real.sqrt (Real.sqrt D) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = Real.sqrt (2 / Real.sqrt 3) := ⟨_, rfl⟩
  rw [← hq]
  have hq0 : 0 ≤ q := by rw [hq]; exact Real.sqrt_nonneg _
  have hc0 : 0 ≤ c := by rw [hc]; exact Real.sqrt_nonneg _
  have hs : Real.sqrt D = q ^ 2 := by
    rw [hq, Real.sq_sqrt (Real.sqrt_nonneg _)]
  have hDq : D = q ^ 4 := by
    have h0 := Real.sq_sqrt hD0
    rw [hs] at h0
    linear_combination -h0
  have hS : Real.sqrt (2 * D / Real.sqrt 3) = c * q ^ 2 := by
    rw [show 2 * D / Real.sqrt 3 = 2 / Real.sqrt 3 * D by ring, Real.sqrt_mul (by positivity), hs, hc]
  rw [hS] at hM
  obtain ⟨-, hca, hcb⟩ := s0a_consts
  rw [← hc] at hca hcb
  have hρ : (R - D / 2) * (R + D / 2) ≤ c * q ^ 2 * (c * q ^ 2 + D) := by
    have e : (R - D / 2) * (R + D / 2) = (R - D / 2) * (R - D / 2 + D) := by ring
    rw [e]
    exact mul_le_mul hM (by linarith) (by linarith) (mul_nonneg hc0 (pow_nonneg hq0 2))
  have k1 : c * q ^ 6 ≤ (10367 / 10000) ^ 2 * q ^ 6 := mul_le_mul_of_nonneg_right hca (by positivity)
  have k2 : c ^ 2 * q ^ 4 ≤ 2 * (10367 / 10000) * (5571 / 10000) * q ^ 4 :=
    mul_le_mul_of_nonneg_right hcb (by positivity)
  have k3 : 0 ≤ (5571 / 10000 : ℝ) ^ 2 * q ^ 2 := by positivity
  have e1 : c * q ^ 2 * (c * q ^ 2 + D) = c ^ 2 * q ^ 4 + c * q ^ 6 := by
    rw [hDq]
    ring
  have e2 : (10367 / 10000 * q ^ 3 + 5571 / 10000 * q) ^ 2 = (10367 / 10000) ^ 2 * q ^ 6 +
      2 * (10367 / 10000) * (5571 / 10000) * q ^ 4 + (5571 / 10000) ^ 2 * q ^ 2 := by ring
  have hb0 : 0 ≤ 10367 / 10000 * q ^ 3 + 5571 / 10000 * q := add_nonneg (mul_nonneg (by norm_num) (pow_nonneg hq0 3)) (mul_nonneg (by norm_num) hq0)
  have hsq : (R - D / 2) * (R + D / 2) ≤ (10367 / 10000 * q ^ 3 + 5571 / 10000 * q) ^ 2 := by
    rw [e1] at hρ
    rw [e2]
    linarith
  calc Real.sqrt ((R - D / 2) * (R + D / 2))
      ≤ Real.sqrt ((10367 / 10000 * q ^ 3 + 5571 / 10000 * q) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = 10367 / 10000 * q ^ 3 + 5571 / 10000 * q := Real.sqrt_sq hb0
theorem rho_bound_rpow {D R : ℝ} (hD0 : 0 ≤ D) (hR : D / 2 ≤ R)
    (hM : R - D / 2 ≤ Real.sqrt (2 * D / Real.sqrt 3)) :
    Real.sqrt ((R - D / 2) * (R + D / 2)) ≤ 10367 / 10000 * D ^ ((3 : ℝ) / 4) + 5571 / 10000 * D ^ ((1 : ℝ) / 4) := by
  have h := rho_bound hD0 hR hM
  have e1 : Real.sqrt (Real.sqrt D) = D ^ ((1 : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hD0]
    norm_num
  have e2 : (D ^ ((1 : ℝ) / 4)) ^ 3 = D ^ ((3 : ℝ) / 4) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hD0]
    norm_num
  rw [e1, e2] at h
  exact h
theorem IsOptimal.rho_le (hPal : PalCompletion) (hBon : Bonnesen) (hL4 : L4Area) {n : ℕ} {A : Finset R2d}
    (hA : IsOptimal n A) (hD : 2 ≤ Metric.diam (A : Set R2d)) :
    palRho hPal A ≤ 10367 / 10000 * Real.sqrt (Real.sqrt (Metric.diam (A : Set R2d))) ^ 3 +
      5571 / 10000 * Real.sqrt (Real.sqrt (Metric.diam (A : Set R2d))) :=
  rho_bound (by linarith) (palRadius_ge hPal (nonempty_of_diam_pos (by linarith))) (hA.s0a hPal hBon hL4 hD)
theorem IsOptimal.rho_le_rpow (hPal : PalCompletion) (hBon : Bonnesen) (hL4 : L4Area) {n : ℕ} {A : Finset R2d}
    (hA : IsOptimal n A) (hD : 2 ≤ Metric.diam (A : Set R2d)) :
    palRho hPal A ≤ 10367 / 10000 * Metric.diam (A : Set R2d) ^ ((3 : ℝ) / 4) +
      5571 / 10000 * Metric.diam (A : Set R2d) ^ ((1 : ℝ) / 4) :=
  rho_bound_rpow (by linarith) (palRadius_ge hPal (nonempty_of_diam_pos (by linarith))) (hA.s0a hPal hBon hL4 hD)
noncomputable def hullCentre (A : Finset R2d) : R2d :=
  encCentre (convexHull ℝ (A : Set R2d))
noncomputable def hullRadius (A : Finset R2d) : ℝ :=
  encRadius (convexHull ℝ (A : Set R2d))
noncomputable def hullRho (A : Finset R2d) : ℝ :=
  Real.sqrt ((hullRadius A - Metric.diam (A : Set R2d) / 2) * (hullRadius A + Metric.diam (A : Set R2d) / 2))
theorem hull_facts {A : Finset R2d} (hA : A.Nonempty) :
    IsCompact (convexHull ℝ (A : Set R2d)) ∧ Convex ℝ (convexHull ℝ (A : Set R2d)) ∧
      (convexHull ℝ (A : Set R2d)).Nonempty ∧
      (∀ x ∈ convexHull ℝ (A : Set R2d), ∀ y ∈ convexHull ℝ (A : Set R2d), dist x y ≤ Metric.diam (A : Set R2d)) ∧
      (A : Set R2d) ⊆ convexHull ℝ (A : Set R2d) ∧
      convexHull ℝ (A : Set R2d) ⊆ Metric.closedBall (hullCentre A) (hullRadius A) := by
  have hK : IsCompact (convexHull ℝ (A : Set R2d)) := A.finite_toSet.isCompact_convexHull ℝ
  have hsub : (A : Set R2d) ⊆ convexHull ℝ (A : Set R2d) := subset_convexHull ℝ _
  have hne : (convexHull ℝ (A : Set R2d)).Nonempty := (Finset.coe_nonempty.2 hA).mono hsub
  refine ⟨hK, convex_convexHull ℝ _, hne, ?_, hsub, encCentre_spec hK hne⟩
  intro x hx y hy
  have h := Metric.dist_le_diam_of_mem hK.isBounded hx hy
  rwa [convexHull_diam] at h
theorem hullRadius_ge {A : Finset R2d} (hA : A.Nonempty) : Metric.diam (A : Set R2d) / 2 ≤ hullRadius A := by
  obtain ⟨hK, -, -, -, hsub, -⟩ := hull_facts hA
  obtain ⟨t, ht, w, hw, htw⟩ := exists_dist_eq_diam A hA
  have h0 := half_dist_le_encRadius hK.isBounded (hsub (Finset.mem_coe.2 ht)) (hsub (Finset.mem_coe.2 hw))
  rw [htw] at h0
  exact h0
theorem hullRadius_le_palRadius (hPal : PalCompletion) {A : Finset R2d} (hA : A.Nonempty) :
    hullRadius A ≤ palRadius hPal A := by
  obtain ⟨hAK, hKB⟩ := subset_palBall hPal hA
  obtain ⟨-, hconv, -, -⟩ := palBody_spec hPal hA
  obtain ⟨-, -, hne, -, -, -⟩ := hull_facts hA
  exact encRadius_le hne ((convexHull_min hAK hconv).trans hKB)
theorem interior_convexHull_of_area {A : Finset R2d} (h : 0 < planeArea (convexHull ℝ (A : Set R2d))) :
    (interior (convexHull ℝ (A : Set R2d))).Nonempty := by
  rw [interior_convexHull_nonempty_iff_affineSpan_eq_top]
  by_contra hne
  have h1 := MeasureTheory.Measure.addHaar_affineSubspace MeasureTheory.volume (affineSpan ℝ (A : Set R2d)) hne
  have h2 := MeasureTheory.measure_mono_null (convexHull_subset_affineSpan (𝕜 := ℝ) (A : Set R2d)) h1
  unfold planeArea at h
  rw [h2, ENNReal.toReal_zero] at h
  exact lt_irrefl 0 h
theorem s0a_hull_of_area {A : Finset R2d} (hA : A.Nonempty) (hBon : BonnesenAt (convexHull ℝ (A : Set R2d)))
    (hL4 : L4AreaAt A) :
    hullRadius A - Metric.diam (A : Set R2d) / 2 ≤ Real.sqrt (2 * Metric.diam (A : Set R2d) / Real.sqrt 3) := by
  obtain ⟨hK, -, hne, hdist, -, -⟩ := hull_facts hA
  obtain ⟨hper0, hper⟩ := convexPerimeter_le_pi_mul_diam hne hK.isBounded
  rw [convexHull_diam] at hper
  have hL : convexPerimeter (convexHull ℝ (A : Set R2d)) ^ 2 ≤ (Real.pi * Metric.diam (A : Set R2d)) ^ 2 :=
    pow_le_pow_left₀ hper0 hper 2
  have hr := inRadius_le_sub hne hdist
  have hR := hullRadius_ge hA
  unfold L4AreaAt at hL4
  exact s0a_arith hBon hL hL4 hr hR
theorem IsOptimal.s0a_hull (hBon : Bonnesen) (hL4 : L4Area) {n : ℕ} {A : Finset R2d} (hA : IsOptimal n A)
    (hD : 2 ≤ Metric.diam (A : Set R2d)) :
    hullRadius A - Metric.diam (A : Set R2d) / 2 ≤ Real.sqrt (2 * Metric.diam (A : Set R2d) / Real.sqrt 3) := by
  have hne := nonempty_of_diam_pos (by linarith : 0 < Metric.diam (A : Set R2d))
  have hL := hL4 n A hA hD
  have hs1 : (17 / 10 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hs2 : Real.sqrt 3 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hp : (0 : ℝ) < Real.sqrt 3 := by positivity
  rcases lt_or_ge (Metric.diam (A : Set R2d)) 5 with h5 | h5
  ·
    obtain ⟨-, -, -, hdist, hsub, -⟩ := hull_facts hne
    obtain ⟨t, ht, w, hw, htw⟩ := exists_dist_eq_diam A hne
    have h9 : hullRadius A ≤ 9 / 10 * Metric.diam (A : Set R2d) :=
      encRadius_le_of_pair Metric.diam_nonneg hdist (hsub (Finset.mem_coe.2 ht)) (hsub (Finset.mem_coe.2 hw)) htw
    have h4 : 2 / 5 * Metric.diam (A : Set R2d) ≤ Real.sqrt (2 * Metric.diam (A : Set R2d) / Real.sqrt 3) := by
      rw [Real.le_sqrt (by linarith) (div_nonneg (by linarith) hp.le), le_div_iff₀ hp]
      nlinarith [mul_pos (by linarith : (0 : ℝ) < Metric.diam (A : Set R2d))
          (by linarith : (0 : ℝ) < 5 - Metric.diam (A : Set R2d)),
        mul_nonneg (sq_nonneg (Metric.diam (A : Set R2d))) (by linarith : (0 : ℝ) ≤ 2 - Real.sqrt 3)]
    linarith
  ·
    have hpi := Real.pi_pos
    have hq : 2 / Real.sqrt 3 < Metric.diam (A : Set R2d) / 4 := by
      rw [div_lt_div_iff₀ hp (by norm_num)]
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ Metric.diam (A : Set R2d) - 5)
        (by linarith : (0 : ℝ) ≤ Real.sqrt 3 - 17 / 10)]
    have hlt : 2 * Real.pi / Real.sqrt 3 * Metric.diam (A : Set R2d) <
        Real.pi * Metric.diam (A : Set R2d) ^ 2 / 4 := by
      have e1 : 2 * Real.pi / Real.sqrt 3 * Metric.diam (A : Set R2d) =
          (Real.pi * Metric.diam (A : Set R2d)) * (2 / Real.sqrt 3) := by ring
      have e2 : Real.pi * Metric.diam (A : Set R2d) ^ 2 / 4 =
          (Real.pi * Metric.diam (A : Set R2d)) * (Metric.diam (A : Set R2d) / 4) := by ring
      rw [e1, e2]
      exact mul_lt_mul_of_pos_left hq (mul_pos hpi (by linarith))
    have harea : 0 < planeArea (convexHull ℝ (A : Set R2d)) := by
      unfold L4AreaAt at hL
      linarith
    obtain ⟨hK, hconv, -, -, -, -⟩ := hull_facts hne
    exact s0a_hull_of_area hne (hBon _ hK hconv (interior_convexHull_of_area harea)) hL
theorem s0b_hull {A : Finset R2d} {t w : R2d} (ht : t ∈ A) (hw : w ∈ A)
    (htw : dist t w = Metric.diam (A : Set R2d)) :
    dist (midpoint ℝ t w) (hullCentre A) ≤ hullRho A ∧
      Metric.infDist (hullCentre A) (affineSpan ℝ {t, w} : Set R2d) ≤ hullRho A := by
  have hA : A.Nonempty := ⟨t, ht⟩
  obtain ⟨-, -, -, -, hsub, hball⟩ := hull_facts hA
  have h := midpoint_dist_sq_le (hsub.trans hball) ht hw htw
  have h1 : dist (midpoint ℝ t w) (hullCentre A) ≤ hullRho A := by
    unfold hullRho
    rw [← Real.sqrt_sq dist_nonneg]
    exact Real.sqrt_le_sqrt h
  refine ⟨h1, ?_⟩
  have hmem : midpoint ℝ t w ∈ (affineSpan ℝ {t, w} : Set R2d) :=
    AffineMap.lineMap_mem_affineSpan_pair _ _ _
  calc Metric.infDist (hullCentre A) (affineSpan ℝ {t, w} : Set R2d)
      ≤ dist (hullCentre A) (midpoint ℝ t w) := Metric.infDist_le_dist_of_mem hmem
    _ = dist (midpoint ℝ t w) (hullCentre A) := dist_comm _ _
    _ ≤ hullRho A := h1
theorem s0a_small {D R : ℝ} (hD0 : 0 ≤ D) (hD5 : D ≤ 5) (hR : R ≤ 9 / 10 * D) :
    R - D / 2 ≤ Real.sqrt (2 * D / Real.sqrt 3) := by
  have hs2 : Real.sqrt 3 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hp : (0 : ℝ) < Real.sqrt 3 := by positivity
  have h4 : 2 / 5 * D ≤ Real.sqrt (2 * D / Real.sqrt 3) := by
    rw [Real.le_sqrt (by linarith) (div_nonneg (by linarith) hp.le), le_div_iff₀ hp]
    nlinarith [mul_nonneg hD0 (by linarith : (0 : ℝ) ≤ 5 - D),
      mul_nonneg (sq_nonneg D) (by linarith : (0 : ℝ) ≤ 2 - Real.sqrt 3)]
  linarith
theorem IsOptimal.s0a_pos (hPal : PalCompletion) (hBon : Bonnesen) (hL4 : L4Area) {n : ℕ} {A : Finset R2d}
    (hA : IsOptimal n A) (hD : 0 < Metric.diam (A : Set R2d)) :
    palRadius hPal A - Metric.diam (A : Set R2d) / 2 ≤
      Real.sqrt (2 * Metric.diam (A : Set R2d) / Real.sqrt 3) := by
  rcases lt_or_ge (Metric.diam (A : Set R2d)) 5 with h5 | h5
  · exact s0a_small hD.le h5.le (palRadius_le_nine_tenths hPal (nonempty_of_diam_pos hD))
  · exact hA.s0a hPal hBon hL4 (by linarith)
theorem IsOptimal.rho_le_rpow_pos (hPal : PalCompletion) (hBon : Bonnesen) (hL4 : L4Area) {n : ℕ}
    {A : Finset R2d} (hA : IsOptimal n A) (hD : 0 < Metric.diam (A : Set R2d)) :
    palRho hPal A ≤ 10367 / 10000 * Metric.diam (A : Set R2d) ^ ((3 : ℝ) / 4) +
      5571 / 10000 * Metric.diam (A : Set R2d) ^ ((1 : ℝ) / 4) :=
  rho_bound_rpow hD.le (palRadius_ge hPal (nonempty_of_diam_pos hD)) (hA.s0a_pos hPal hBon hL4 hD)
theorem IsOptimal.s0a_hull_pos (hBon : Bonnesen) (hL4 : L4Area) {n : ℕ} {A : Finset R2d} (hA : IsOptimal n A)
    (hD : 0 < Metric.diam (A : Set R2d)) :
    hullRadius A - Metric.diam (A : Set R2d) / 2 ≤ Real.sqrt (2 * Metric.diam (A : Set R2d) / Real.sqrt 3) := by
  rcases lt_or_ge (Metric.diam (A : Set R2d)) 2 with h2 | h2
  · have hne := nonempty_of_diam_pos hD
    obtain ⟨-, -, -, hdist, hsub, -⟩ := hull_facts hne
    obtain ⟨t, ht, w, hw, htw⟩ := exists_dist_eq_diam A hne
    have h9 : hullRadius A ≤ 9 / 10 * Metric.diam (A : Set R2d) :=
      encRadius_le_of_pair Metric.diam_nonneg hdist (hsub (Finset.mem_coe.2 ht)) (hsub (Finset.mem_coe.2 hw)) htw
    exact s0a_small hD.le (by linarith) h9
  · exact hA.s0a_hull hBon hL4 h2
theorem IsOptimal.rho_hull_le_rpow_pos (hBon : Bonnesen) (hL4 : L4Area) {n : ℕ} {A : Finset R2d}
    (hA : IsOptimal n A) (hD : 0 < Metric.diam (A : Set R2d)) :
    hullRho A ≤ 10367 / 10000 * Metric.diam (A : Set R2d) ^ ((3 : ℝ) / 4) +
      5571 / 10000 * Metric.diam (A : Set R2d) ^ ((1 : ℝ) / 4) :=
  rho_bound_rpow hD.le (hullRadius_ge (nonempty_of_diam_pos hD)) (hA.s0a_hull_pos hBon hL4 hD)
theorem IsOptimal.rho_hull_le_rpow (hBon : Bonnesen) (hL4 : L4Area) {n : ℕ} {A : Finset R2d} (hA : IsOptimal n A)
    (hD : 2 ≤ Metric.diam (A : Set R2d)) :
    hullRho A ≤ 10367 / 10000 * Metric.diam (A : Set R2d) ^ ((3 : ℝ) / 4) +
      5571 / 10000 * Metric.diam (A : Set R2d) ^ ((1 : ℝ) / 4) :=
  rho_bound_rpow (by linarith) (hullRadius_ge (nonempty_of_diam_pos (by linarith))) (hA.s0a_hull hBon hL4 hD)
end Erdos99Lean
end

section -- E99Hoop.Slim.S02.LAll
namespace E99Hoop.Slim.S02.Lev
theorem xStmt : XStmt := S18.xStmt S18.csStmt (S18.groupStmt S18.csStmt)
theorem coreStmt : CoreStmt := core_of (intStmt sideStmt ctlStmt recStmt cutStmt (posStmt xStmt) (tabStmt xStmt) tripStmt) eStmt S18.realStmt
theorem panStmt2 : PanStmt2 := pan_of coreStmt S18.linkStmt lvl_Dc
end E99Hoop.Slim.S02.Lev
end

section -- E99Hoop.Slim.W4.PosGF
namespace E99Hoop.Slim.W4
open E99Hoop.PairCert hiding lenL
open E99Hoop.Slim.S03 (lenL)
open E99Hoop.Slim.S02.Lev
structure Tn where
  k : Nat
  cs : Bool
  b : Bool
  q : Nat
def fN (t : Tn) (y : Nat) : SI := (fun s : SI => @Bool.rec (fun _ => SI) s (negS s) t.b) (@Bool.rec (fun _ => SI) (sinF false t.q y) (cosF t.q y) t.cs)
def cN (t : Tn) : SI := (fun s : SI => @Bool.rec (fun _ => SI) s (negS s) t.b) (@Bool.rec (fun _ => SI) (nthL (SI.mk false 0) sinC t.q) (nthL (SI.mk false 0) cosC t.q) t.cs)
def tNW (im : Bool) (w : PairCert.Wave) (i : Nat) (t : List Tn) : List Tn :=
  @Bool.rec (fun _ => List Tn)
    (List.cons (Tn.mk (Nat.mul 2 i) true false w.q) (List.cons (Tn.mk (Nat.succ (Nat.mul 2 i)) false w.up w.q) t))
    (List.cons (Tn.mk (Nat.succ (Nat.mul 2 i)) true false w.q) (List.cons (Tn.mk (Nat.mul 2 i) false (notB w.up) w.q) t)) im
def tNG (im : Bool) (g : List PairCert.Wave) (st : Nat) : List Tn :=
  @List.rec PairCert.Wave (fun _ => Nat → List Tn) (fun _ => List.nil) (fun w _ ih i => tNW im w i (ih (Nat.succ i))) g st
def flipT (t : Tn) : Tn := Tn.mk t.k t.cs (notB t.b) t.q
def teN (m0 : Nat) (t : Tn) : Te :=
  Te.mk (Nat.shiftLeft m0 (Nat.mul 32 t.k)) ((fun s : SI => SI.mk s.ng (Nat.shiftLeft s.v (Nat.sub 1024 (Nat.mul 32 t.k)))) (cN t))
structure Cm where
  m0 : Nat
  a0 : Nat
  ml : Nat
  on : Nat
  tp : Nat
  zb : Nat
  kf : Nat → Nat
def cmOf (n : Nat) : Cm :=
  (fun r o u : Nat =>
    { m0 := Nat.mul 4294967295 r
      a0 := Nat.shiftLeft (Nat.add (Nat.mul 64 u) (Nat.mul 2199023517696 (Nat.mul o r))) 1024
      ml := Nat.mul 8388607 (Nat.mul o (Nat.add r u))
      on := Nat.mul o r
      tp := Nat.mul 2199023255552 (Nat.mul o r)
      zb := Nat.mul 4194304 (Nat.mul (repS 32 30) r)
      kf := fun g => Nat.sub (Nat.mul g u) (Nat.mul 4194304 (Nat.mul o r)) }) (repS 1024 n) (repS 42 24) (Nat.shiftLeft 1 (Nat.mul 1024 n))
section
variable (C : Cm)
def rowN (Z : Nat) (T : List Tn) : Nat := accT Z (mapL (teN C.m0) T) (accT C.zb (mapL (teN C.m0) (mapL flipT T)) C.a0)
def cutN (g x : Nat) : Nat := Nat.add (Nat.land (Nat.shiftRight x 1043) C.ml) (C.kf g)
def okN (x : Nat) : Bool := Nat.beq (Nat.land x C.tp) 0
def ok2N (A B : Nat) : Bool := andB (okN C (Nat.add A B)) (okN C (Nat.sub A B))
def ok4N (S2 S1 T2 T1 : Nat) : Bool := andB (ok2N C (Nat.add S2 S1) (Nat.add T2 T1)) (ok2N C (Nat.sub S2 S1) (Nat.sub T2 T1))
def xOKN (R R1 R2 R3 I1 I2 I3 : Nat) : Bool :=
  andB (ok2N C (Nat.add R (Nat.mul 32312 R2)) (Nat.add (Nat.mul 32312 R1) (Nat.mul 32312 R3)))
  (andB (ok2N C (Nat.sub R (Nat.mul 32312 R2)) (Nat.sub (Nat.mul 32312 I1) (Nat.mul 32312 I3)))
  (andB (ok4N C (Nat.add R (Nat.mul 27983 R2)) (Nat.add (Nat.mul 31211 R1) (Nat.mul 22848 R3)) (Nat.mul 16156 I2) (Nat.add (Nat.mul 8363 I1) (Nat.mul 22848 I3)))
  (andB (ok4N C (Nat.add R (Nat.mul 16156 R2)) (Nat.mul 27983 R1) (Nat.mul 27983 I2) (Nat.add (Nat.mul 16156 I1) (Nat.mul 32312 I3)))
  (andB (ok4N C R (Nat.sub (Nat.mul 22848 R1) (Nat.mul 22848 R3)) (Nat.mul 32312 I2) (Nat.add (Nat.mul 22848 I1) (Nat.mul 22848 I3)))
  (andB (ok4N C (Nat.sub R (Nat.mul 16156 R2)) (Nat.sub (Nat.mul 16156 R1) (Nat.mul 32312 R3)) (Nat.mul 27983 I2) (Nat.mul 27983 I1))
    (ok4N C (Nat.sub R (Nat.mul 27983 R2)) (Nat.sub (Nat.mul 8363 R1) (Nat.mul 22848 R3)) (Nat.mul 16156 I2) (Nat.sub (Nat.mul 31211 I1) (Nat.mul 22848 I3))))))))
def rN (gs : List (List PairCert.Wave)) (Z : Nat) (im : Bool) (p st g : Nat) : Nat := cutN C g (rowN C Z (tNG im (nthL List.nil gs p) st))
end
def c0N (a θ : Nat) : Nat := Nat.shiftRight (Nat.sub (Nat.add 1152921547001036800 (Nat.mul 32312 a)) θ) 19
def posG (n : Nat) (gs : List (List PairCert.Wave)) (Z a θ : Nat) : Bool :=
  (fun (C : Cm) (c0 s1 s2 s3 : Nat) =>
      andB (andB (Nat.ble 1099511627776 c0) (Nat.ble c0 3298534883328))
        (xOKN C (Nat.add (Nat.mul 32312 (rN C gs Z false 0 0 64)) (Nat.mul c0 C.on)) (rN C gs Z false 1 s1 4) (rN C gs Z false 2 s2 16) (rN C gs Z false 3 s3 1)
          (rN C gs Z true 1 s1 4) (rN C gs Z true 2 s2 16) (rN C gs Z true 3 s3 1)))
    (cmOf n) (c0N a θ) (lenL (nthL List.nil gs 0)) (Nat.add (lenL (nthL List.nil gs 0)) (lenL (nthL List.nil gs 1)))
    (Nat.add (Nat.add (lenL (nthL List.nil gs 0)) (lenL (nthL List.nil gs 1))) (lenL (nthL List.nil gs 2)))
def rowsN (gs : List (List PairCert.Wave)) : Bool :=
  andB (andB (Nat.beq (lenL gs) 5) (andB (Nat.beq (lenL (nthL List.nil gs 4)) 0)
      (Nat.ble (Nat.add (Nat.add (lenL (nthL List.nil gs 0)) (lenL (nthL List.nil gs 1))) (Nat.add (lenL (nthL List.nil gs 2)) (lenL (nthL List.nil gs 3)))) 15)))
    (allL (fun p : Nat => andB (andB (Nat.ble (lenL (nthL List.nil gs p)) 8) (allL (fun w : PairCert.Wave => Nat.ble w.q 3) (nthL List.nil gs p)))
      (allL (fun y : Nat => Nat.ble (sumL (mapL (fun w : PairCert.Wave => Nat.add (cosF w.q y).v (sinF false w.q y).v) (nthL List.nil gs p))) 262143) (iota 0 24))) (iota 0 4))
def bitM (n q : Nat) : Nat :=
  Nat.mul (Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 (Nat.mul 64 q)) 1) (Nat.mul 64 q)) (repS (Nat.mul 128 q) (Nat.div (Nat.mul 8 n) q))
structure Sw where
  m0 : Nat
  up : Nat
  dn : Nat
  d : Nat
def swOf (n p : Nat) : Sw :=
  (fun full W B : Nat => (fun up dn : Nat => Sw.mk (Nat.sub (Nat.sub full up) dn) up dn (Nat.mul 64 (Nat.mul p (Nat.sub n 1))))
      (Nat.land (Nat.sub full W) B) (Nat.land W (Nat.sub full B)))
    (Nat.sub (Nat.shiftLeft 1 (Nat.mul 1024 n)) 1) (bitM n (Nat.mul n p)) (bitM n p)
def swap1 (S : Sw) (x : Nat) : Nat := Nat.add (Nat.add (Nat.land x S.m0) (Nat.shiftLeft (Nat.land x S.up) S.d)) (Nat.shiftRight (Nat.land x S.dn) S.d)
def foldG (n Z : Nat) : Nat :=
  Nat.add (Nat.land Z (Nat.sub (Nat.shiftLeft 1 (Nat.mul 960 n)) 1)) (Nat.shiftLeft (Nat.shiftRight Z (Nat.mul 960 n)) 32)
def convG (n Z : Nat) : Nat := swap1 (swOf n 8) (swap1 (swOf n 4) (swap1 (swOf n 2) (swap1 (swOf n 1) (foldG n Z))))
def posGL (n : Nat) (gs : List (List PairCert.Wave)) (Z a θ : Nat) : Bool := posG n gs (convG n Z) a θ
end E99Hoop.Slim.W4
end

section -- E99Hoop.Slim.W4.PosS
namespace E99Hoop.Slim.W4
open E99Hoop.PairCert hiding lenL
open E99Hoop.Slim.S03 (lenL slot0 part)
open E99Hoop.Slim.S02.Lev
set_option maxRecDepth 100000 in
theorem p334_andB_iff {a b : Bool} : andB a b = true ↔ a = true ∧ b = true := LPack.and_iff
set_option maxRecDepth 100000 in
theorem p334_allL_mem {α : Type} (f : α → Bool) (l : List α) (h : allL f l = true) : ∀ x ∈ l, f x = true := by
  rw [allL_eq] at h; exact List.all_eq_true.1 h
set_option maxRecDepth 100000 in
def ctv (k : ℕ) : ℤ :=
  if k % 24 = 0 then 32312 else if k % 24 = 1 then 31211 else if k % 24 = 2 then 27983 else if k % 24 = 3 then 22848 else if k % 24 = 4 then 16156 else
  if k % 24 = 5 then 8363 else if k % 24 = 6 then 0 else if k % 24 = 7 then -8363 else if k % 24 = 8 then -16156 else if k % 24 = 9 then -22848 else
  if k % 24 = 10 then -27983 else if k % 24 = 11 then -31211 else if k % 24 = 12 then -32312 else if k % 24 = 13 then -31211 else if k % 24 = 14 then -27983 else
  if k % 24 = 15 then -22848 else if k % 24 = 16 then -16156 else if k % 24 = 17 then -8363 else if k % 24 = 18 then 0 else if k % 24 = 19 then 8363 else
  if k % 24 = 20 then 16156 else if k % 24 = 21 then 22848 else if k % 24 = 22 then 27983 else 31211
set_option maxRecDepth 100000 in
def snv (k : ℕ) : ℤ := ctv (k + 18)
set_option maxRecDepth 100000 in
theorem ctv_mod (k : ℕ) : ctv (k % 24) = ctv k := by simp only [ctv, Nat.mod_mod]
set_option maxRecDepth 100000 in
theorem snv_mod (k : ℕ) : snv (k % 24) = snv k := by
  rw [snv, snv, ← ctv_mod (k % 24 + 18), ← ctv_mod (k + 18)]; congr 1; omega
set_option maxRecDepth 100000 in
theorem ctN_eq (k : ℕ) : ctN 32312 24 k = ctv k := by
  have h : ∀ r < 24, (csL 32312 24 r).1.z = ctv r := by decide +kernel
  rw [← ctv_mod]; exact h _ (Nat.mod_lt _ (by norm_num))
set_option maxRecDepth 100000 in
theorem snN_eq (k : ℕ) : snN 32312 24 k = snv k := by
  have h : ∀ r < 24, (csL 32312 24 r).2.z = snv r := by decide +kernel
  rw [← snv_mod]; exact h _ (Nat.mod_lt _ (by norm_num))
set_option maxRecDepth 100000 in
theorem cosF_z (q y : ℕ) : (cosF q y).z = ctv (q * y) := by
  have h : ∀ r < 24, (nthL (SI.mk false 0) cT r).z = ctv r := by decide +kernel
  rw [← ctv_mod]; exact h _ (Nat.mod_lt _ (by norm_num))
set_option maxRecDepth 100000 in
theorem sinF_z (b : Bool) (q y : ℕ) : (sinF b q y).z = if b then -snv (q * y) else snv (q * y) := by
  have h : ∀ r < 24, (nthL (SI.mk false 0) sT r).z = snv r := by decide +kernel
  have h2 := h _ (Nat.mod_lt (q * y) (by norm_num))
  rw [snv_mod] at h2
  cases b
  · exact h2
  · show (negS _).z = _; rw [negS_z]; simp only [if_true]; exact congrArg Neg.neg h2
set_option maxRecDepth 100000 in
theorem sinF_v (b : Bool) (q y : ℕ) : (sinF b q y).v = (sinF false q y).v := by cases b <;> rfl
set_option maxRecDepth 100000 in
theorem ctv_le (k : ℕ) : |ctv k| ≤ 32312 := by
  have h : ∀ r < 24, |ctv r| ≤ 32312 := by decide
  rw [← ctv_mod]; exact h _ (Nat.mod_lt _ (by norm_num))
set_option maxRecDepth 100000 in
theorem cosF_le (q y : ℕ) : |(cosF q y).z| ≤ 2 ^ 15 := by rw [cosF_z]; exact (ctv_le _).trans (by norm_num)
set_option maxRecDepth 100000 in
theorem sinF_le (b : Bool) (q y : ℕ) : |(sinF b q y).z| ≤ 2 ^ 15 := by
  rw [sinF_z]
  have h : |snv (q * y)| ≤ 2 ^ 15 := (ctv_le _).trans (by norm_num)
  cases b
  · simpa using h
  · simpa using h
set_option maxRecDepth 100000 in
def gsum (F : ℕ → PairCert.Wave → ℤ) : List PairCert.Wave → ℕ → ℤ
  | [], _ => 0
  | w :: g, s => F s w + gsum F g (s + 1)
set_option maxRecDepth 100000 in
theorem gsum_eq (F : ℕ → PairCert.Wave → ℤ) : ∀ (g : List PairCert.Wave) (s : ℕ), gsum F g s = ∑ i ∈ Finset.range g.length, F (s + i) (g.getD i ⟨0, true⟩)
  | [], _ => by simp [gsum]
  | w :: g, s => by
    rw [gsum, gsum_eq F g (s + 1), List.length_cons, Finset.sum_range_succ', add_comm]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) (by simp)
    rw [List.getD_cons_succ, show s + (i + 1) = s + 1 + i by ring]
set_option maxRecDepth 100000 in
theorem tG_sumF (φ : Tb → ℤ) : ∀ (g : List PairCert.Wave) (s : ℕ), ((tG false g s).map φ).sum = gsum (fun s w => φ ⟨2 * s, cosF w.q⟩ + φ ⟨2 * s + 1, sinF w.up w.q⟩) g s
  | [], _ => rfl
  | w :: g, s => by
    have e : tG false (w :: g) s = Tb.mk (2 * s) (cosF w.q) :: Tb.mk (2 * s + 1) (sinF w.up w.q) :: tG false g (s + 1) := rfl
    rw [e, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, tG_sumF φ g (s + 1), gsum]
    ring
set_option maxRecDepth 100000 in
theorem tG_sumT (φ : Tb → ℤ) : ∀ (g : List PairCert.Wave) (s : ℕ), ((tG true g s).map φ).sum = gsum (fun s w => φ ⟨2 * s + 1, cosF w.q⟩ + φ ⟨2 * s, sinF (notB w.up) w.q⟩) g s
  | [], _ => rfl
  | w :: g, s => by
    have e : tG true (w :: g) s = Tb.mk (2 * s + 1) (cosF w.q) :: Tb.mk (2 * s) (sinF (notB w.up) w.q) :: tG true g (s + 1) := rfl
    rw [e, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, tG_sumT φ g (s + 1), gsum]
    ring
set_option maxRecDepth 100000 in
theorem tG_mem (im : Bool) : ∀ (g : List PairCert.Wave) (s : ℕ), ∀ t ∈ tG im g s, t.k < 2 * (s + g.length) ∧ ∀ y, |(t.f y).z| ≤ 2 ^ 15
  | [], s, t, ht => by simp [tG] at ht
  | w :: g, s, t, ht => by
    have e : tG im (w :: g) s = tW im w s (tG im g (s + 1)) := rfl
    rw [e] at ht
    have hr := tG_mem im g (s + 1) t
    simp only [List.length_cons]
    cases im
    · have ht' : t = Tb.mk (2 * s) (cosF w.q) ∨ t = Tb.mk (2 * s + 1) (sinF w.up w.q) ∨ t ∈ tG false g (s + 1) := by simpa [tW] using ht
      rcases ht' with h | h | h
      · rw [h]; exact ⟨by show 2 * s < _; omega, fun y => cosF_le _ _⟩
      · rw [h]; exact ⟨by show 2 * s + 1 < _; omega, fun y => sinF_le _ _ _⟩
      · exact ⟨by have := (hr h).1; omega, (hr h).2⟩
    · have ht' : t = Tb.mk (2 * s + 1) (cosF w.q) ∨ t = Tb.mk (2 * s) (sinF (notB w.up) w.q) ∨ t ∈ tG true g (s + 1) := by simpa [tW] using ht
      rcases ht' with h | h | h
      · rw [h]; exact ⟨by show 2 * s + 1 < _; omega, fun y => cosF_le _ _⟩
      · rw [h]; exact ⟨by show 2 * s < _; omega, fun y => sinF_le _ _ _⟩
      · exact ⟨by have := (hr h).1; omega, (hr h).2⟩
set_option maxRecDepth 100000 in
theorem tG_len (im : Bool) : ∀ (g : List PairCert.Wave) (s : ℕ), (tG im g s).length = 2 * g.length
  | [], _ => rfl
  | w :: g, s => by
    have e : tG im (w :: g) s = tW im w s (tG im g (s + 1)) := rfl
    have h := tG_len im g (s + 1)
    rw [e]
    cases im <;> simp [tW, h] <;> ring
set_option maxRecDepth 100000 in
theorem tG_abs (im : Bool) (y : ℕ) (g : List PairCert.Wave) (s : ℕ) : ((tG im g s).map fun t => |(t.f y).z|).sum =
    ((sumL (mapL (fun w : PairCert.Wave => Nat.add (cosF w.q y).v (sinF false w.q y).v) g) : ℕ) : ℤ) := by
  have h : ((tG im g s).map fun t => |(t.f y).z|).sum = gsum (fun _ w => ((cosF w.q y).v : ℤ) + (sinF false w.q y).v) g s := by
    cases im
    · rw [tG_sumF]
      congr 1; funext _ w
      simp only [SIabs, sinF_v w.up]
    · rw [tG_sumT]
      congr 1; funext _ w
      simp only [SIabs, sinF_v (notB w.up)]
  rw [h]
  clear h
  induction g generalizing s with
  | nil => rfl
  | cons w g ih =>
    rw [gsum, ih (s + 1)]
    show _ = ((Nat.add (Nat.add (cosF w.q y).v (sinF false w.q y).v) (sumL (mapL _ g)) : ℕ) : ℤ)
    rw [Nat.add_eq, Nat.add_eq, Nat.cast_add, Nat.cast_add]
set_option maxRecDepth 100000 in
theorem list_abs {α : Type} {M : ℤ} (a b : α → ℤ) : ∀ T : List α, (∀ t ∈ T, |a t| ≤ M) → 0 ≤ M → |(T.map fun t => a t * b t).sum| ≤ M * (T.map fun t => |b t|).sum
  | [], _, _ => by simp
  | t :: T, h, hM => by
    simp only [List.map_cons, List.sum_cons]
    have h1 := list_abs a b T (fun s hs => h s (List.mem_cons_of_mem _ hs)) hM
    have h2 : |a t * b t| ≤ M * |b t| := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (h t List.mem_cons_self) (abs_nonneg _)
    calc _ ≤ |a t * b t| + |(T.map fun t => a t * b t).sum| := abs_add_le _ _
      _ ≤ _ := by rw [mul_add]; exact add_le_add h2 h1
structure Gd (N x : ℕ) (G : ℤ) (w : ℕ → ℤ) (lo hi : ℤ) : Prop where
  val : (x : ℤ) = G * 2 ^ (40 * N) + pz 40 N w
  bd : ∀ D < N, lo ≤ w D ∧ w D ≤ hi
variable {N x x' : ℕ} {G G' lo hi lo' hi' : ℤ} {w w' : ℕ → ℤ}
set_option maxRecDepth 100000 in
theorem Gd.mono (h : Gd N x G w lo hi) (hG : G = G') (h1 : lo' ≤ lo) (h2 : hi ≤ hi') (hw : ∀ D < N, w D = w' D) : Gd N x G' w' lo' hi' :=
  ⟨by rw [h.val, hG, pz_congr hw], fun D hD => by rw [← hw D hD]; exact ⟨h1.trans (h.bd D hD).1, (h.bd D hD).2.trans h2⟩⟩
set_option maxRecDepth 100000 in
theorem Gd.add (h : Gd N x G w lo hi) (h' : Gd N x' G' w' lo' hi') : Gd N (Nat.add x x') (G + G') (fun D => w D + w' D) (lo + lo') (hi + hi') :=
  ⟨by rw [pz_add, Nat.add_eq, Nat.cast_add, h.val, h'.val]; ring, fun D hD => ⟨add_le_add (h.bd D hD).1 (h'.bd D hD).1, add_le_add (h.bd D hD).2 (h'.bd D hD).2⟩⟩
set_option maxRecDepth 100000 in
theorem Gd.mul (a : ℕ) (h : Gd N x G w lo hi) : Gd N (Nat.mul a x) (a * G) (fun D => a * w D) (a * lo) (a * hi) :=
  ⟨by rw [pz_smul, Nat.mul_eq, Nat.cast_mul, h.val]; ring, fun D hD => ⟨mul_le_mul_of_nonneg_left (h.bd D hD).1 (by positivity), mul_le_mul_of_nonneg_left (h.bd D hD).2 (by positivity)⟩⟩
set_option maxRecDepth 100000 in
theorem Gd.abs (h : Gd N x G w lo hi) (h1 : -2 ^ 40 < lo) (h2 : hi < 2 ^ 40) : |pz 40 N w| < 2 ^ (40 * N) :=
  abs_pz40 fun D hD => abs_lt.2 ⟨h1.trans_le (h.bd D hD).1, (h.bd D hD).2.trans_lt h2⟩
set_option maxRecDepth 100000 in
theorem Gd.sub (h : Gd N x G w lo hi) (h' : Gd N x' G' w' lo' hi') (hc : G' + 2 ≤ G ∧ -2 ^ 40 < lo ∧ hi < 2 ^ 40 ∧ -2 ^ 40 < lo' ∧ hi' < 2 ^ 40) :
    Gd N (Nat.sub x x') (G - G') (fun D => w D - w' D) (lo - hi') (hi - lo') := by
  obtain ⟨hG, a1, a2, b1, b2⟩ := hc
  have h1 := abs_lt.1 (h.abs a1 a2)
  have h2 := abs_lt.1 (h'.abs b1 b2)
  have hU : (0 : ℤ) < 2 ^ (40 * N) := by positivity
  have hle : x' ≤ x := by
    have : (x' : ℤ) ≤ x := by rw [h.val, h'.val]; nlinarith [mul_le_mul_of_nonneg_right hG hU.le]
    exact_mod_cast this
  exact ⟨by rw [pz_sub, Nat.sub_eq, Nat.cast_sub hle, h.val, h'.val]; ring,
    fun D hD => ⟨sub_le_sub (h.bd D hD).1 (h'.bd D hD).2, sub_le_sub (h.bd D hD).2 (h'.bd D hD).1⟩⟩
set_option maxRecDepth 100000 in
theorem okT_lt {n : ℕ} (h : Gd (24 * n) x G w lo hi) (hG : 0 ≤ G) (h0 : 0 ≤ lo) (h1 : hi < 2 ^ 40) (ok : okT (cnOf n) x = true) : ∀ D < 24 * n, w D < 2 ^ 39 := by
  have e0 : Nat.land x (cnOf n).tp = 0 := Nat.eq_of_beq_eq_true ok
  have htp : (cnOf n).tp = 2 ^ 39 * rep 40 (24 * n) := by
    show Nat.mul 549755813888 (repS 40 (Nat.mul 24 n)) = _
    rw [repS_eq]; rfl
  have hw : ∀ D < 24 * n, 0 ≤ w D ∧ w D < 2 ^ 40 := fun D hD => ⟨h0.trans (h.bd D hD).1, (h.bd D hD).2.trans_lt h1⟩
  have hp0 : 0 ≤ pz 40 (24 * n) w := Finset.sum_nonneg fun i hi => mul_nonneg (hw i (Finset.mem_range.1 hi)).1 (by positivity)
  have hp1 : pz 40 (24 * n) w < 2 ^ (40 * (24 * n)) := (abs_lt.1 (h.abs (by linarith) h1)).2
  have hP : IsPack 40 (24 * n) (x % 2 ^ (40 * (24 * n))) w := by
    show ((x % 2 ^ (40 * (24 * n)) : ℕ) : ℤ) = pz 40 (24 * n) w
    rw [Int.natCast_mod, Nat.cast_pow, Nat.cast_ofNat, h.val, add_comm, Int.add_mul_emod_self_right, Int.emod_eq_of_lt hp0 hp1]
  intro D hD
  by_contra hcon
  have hcon : 2 ^ 39 ≤ w D := not_lt.1 hcon
  have eb : (40 * D + 39) / 40 = D := by omega
  have em : (40 * D + 39) % 40 = 39 := by omega
  have hlt : 40 * D + 39 < 40 * (24 * n) := by omega
  have t1 : (x % 2 ^ (40 * (24 * n))).testBit (40 * D + 39) = true := by
    rw [hP.testBit (by norm_num) (fun i hi => (hw i hi).1) (fun i hi => (hw i hi).2), eb, em]
    have hn1 : 2 ^ 39 ≤ (w D).toNat := by
      have : ((2 ^ 39 : ℕ) : ℤ) ≤ ((w D).toNat : ℤ) := by rw [Int.toNat_of_nonneg (hw D hD).1]; exact_mod_cast hcon
      exact_mod_cast this
    have hn2 : (w D).toNat < 2 ^ (39 + 1) := IsPack.toNat_lt (hw D hD).2
    simp only [hD, decide_true, Bool.true_and]
    exact Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt hn1 hn2
  have t2 : x.testBit (40 * D + 39) = true := by
    rw [Nat.testBit_mod_two_pow] at t1
    simpa [hlt] using t1
  have t3 : (2 ^ 39 * rep 40 (24 * n)).testBit (40 * D + 39) = true := by
    rw [(const_pack (w := 40) (by norm_num) (24 * n) (2 ^ 39)).testBit (by norm_num) (fun _ _ => by positivity) (fun _ _ => by norm_num), eb, em]
    simp only [hD, decide_true, Bool.true_and]
    exact Nat.testBit_two_pow_self
  have t4 : (x &&& (cnOf n).tp).testBit (40 * D + 39) = true := by rw [Nat.testBit_and, t2, htp, t3]; rfl
  have t5 : x &&& (cnOf n).tp = 0 := e0
  rw [t5, Nat.zero_testBit] at t4
  exact Bool.false_ne_true t4
set_option maxRecDepth 100000 in
theorem ok2_lt {n A B : ℕ} {GA GB la ha lb hb : ℤ} {u v : ℕ → ℤ} (h : Gd (24 * n) A GA u la ha) (h' : Gd (24 * n) B GB v lb hb)
    (hc : GB + 2 ≤ GA ∧ 0 ≤ GA + GB ∧ 0 ≤ GA - GB ∧ -2 ^ 40 < la ∧ ha < 2 ^ 40 ∧ -2 ^ 40 < lb ∧ hb < 2 ^ 40 ∧ 0 ≤ la + lb ∧ ha + hb < 2 ^ 40 ∧ 0 ≤ la - hb ∧ ha - lb < 2 ^ 40)
    (ok : ok2 (cnOf n) A B = true) : ∀ D < 24 * n, u D + v D < 2 ^ 39 ∧ u D - v D < 2 ^ 39 := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11⟩ := hc
  obtain ⟨o1, o2⟩ := p334_andB_iff.1 ok
  have p := okT_lt (h.add h') c2 c8 c9 o1
  have q := okT_lt (h.sub h' ⟨c1, c4, c5, c6, c7⟩) c3 c10 c11 o2
  exact fun D hD => ⟨p D hD, q D hD⟩
set_option maxRecDepth 100000 in
theorem ok4_lt {n S2 S1 T2 T1 : ℕ} {g2 g1 k2 k1 l2 h2 l1 h1 m2 n2 m1 n1 : ℤ} {s2 s1 t2 t1 : ℕ → ℤ}
    (a2 : Gd (24 * n) S2 g2 s2 l2 h2) (a1 : Gd (24 * n) S1 g1 s1 l1 h1) (b2 : Gd (24 * n) T2 k2 t2 m2 n2) (b1 : Gd (24 * n) T1 k1 t1 m1 n1)
    (hs : g1 + 2 ≤ g2 ∧ -2 ^ 40 < l2 ∧ h2 < 2 ^ 40 ∧ -2 ^ 40 < l1 ∧ h1 < 2 ^ 40) (ht : k1 + 2 ≤ k2 ∧ -2 ^ 40 < m2 ∧ n2 < 2 ^ 40 ∧ -2 ^ 40 < m1 ∧ n1 < 2 ^ 40)
    (hc : k2 + k1 + 2 ≤ g2 + g1 ∧ 0 ≤ g2 + g1 + (k2 + k1) ∧ 0 ≤ g2 + g1 - (k2 + k1) ∧ -2 ^ 40 < l2 + l1 ∧ h2 + h1 < 2 ^ 40 ∧ -2 ^ 40 < m2 + m1 ∧ n2 + n1 < 2 ^ 40 ∧
      0 ≤ l2 + l1 + (m2 + m1) ∧ h2 + h1 + (n2 + n1) < 2 ^ 40 ∧ 0 ≤ l2 + l1 - (n2 + n1) ∧ h2 + h1 - (m2 + m1) < 2 ^ 40)
    (hd : k2 - k1 + 2 ≤ g2 - g1 ∧ 0 ≤ g2 - g1 + (k2 - k1) ∧ 0 ≤ g2 - g1 - (k2 - k1) ∧ -2 ^ 40 < l2 - h1 ∧ h2 - l1 < 2 ^ 40 ∧ -2 ^ 40 < m2 - n1 ∧ n2 - m1 < 2 ^ 40 ∧
      0 ≤ l2 - h1 + (m2 - n1) ∧ h2 - l1 + (n2 - m1) < 2 ^ 40 ∧ 0 ≤ l2 - h1 - (n2 - m1) ∧ h2 - l1 - (m2 - n1) < 2 ^ 40)
    (ok : ok4 (cnOf n) S2 S1 T2 T1 = true) :
    ∀ D < 24 * n, (s2 D + s1 D + (t2 D + t1 D) < 2 ^ 39 ∧ s2 D + s1 D - (t2 D + t1 D) < 2 ^ 39) ∧ (s2 D - s1 D + (t2 D - t1 D) < 2 ^ 39 ∧ s2 D - s1 D - (t2 D - t1 D) < 2 ^ 39) := by
  obtain ⟨o1, o2⟩ := p334_andB_iff.1 ok
  have p := ok2_lt (a2.add a1) (b2.add b1) hc o1
  have q := ok2_lt (a2.sub a1 hs) (b2.sub b1 ht) hd o2
  exact fun D hD => ⟨p D hD, q D hD⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem xOK_lt {n R R1 R2 R3 I1 I2 I3 : ℕ} {c0 : ℤ} {a0 a1 a2 a3 b1 b2 b3 : ℕ → ℤ}
    (hR : Gd (24 * n) R (32312 * 64) (fun D => 32312 * a0 D + c0) (-(32312 * 2097152) + 412316860416) (32312 * 2097152 + 687194767360))
    (h1 : Gd (24 * n) R1 4 a1 (-2097152) 2097152) (h2 : Gd (24 * n) R2 16 a2 (-2097152) 2097152) (h3 : Gd (24 * n) R3 1 a3 (-2097152) 2097152)
    (k1 : Gd (24 * n) I1 4 b1 (-2097152) 2097152) (k2 : Gd (24 * n) I2 16 b2 (-2097152) 2097152) (k3 : Gd (24 * n) I3 1 b3 (-2097152) 2097152)
    (ok : xOK (cnOf n) R R1 R2 R3 I1 I2 I3 = true) {D : ℕ} (hD : D < 24 * n) {x : ℕ} (hx : x < 24) :
    c0 + 32312 * a0 D + (ctv x * a1 D + ctv (2 * x) * a2 D + ctv (3 * x) * a3 D) - (snv x * b1 D + snv (2 * x) * b2 D + snv (3 * x) * b3 D) < 2 ^ 39 := by
  simp only [xOK, p334_andB_iff] at ok
  obtain ⟨o0, o6, o1, o2, o3, o4, o5⟩ := ok
  have f0 := ok2_lt (hR.add (h2.mul 32312)) ((h1.mul 32312).add (h3.mul 32312)) (by norm_num) o0 D hD
  have f6 := ok2_lt (hR.sub (h2.mul 32312) (by norm_num)) ((k1.mul 32312).sub (k3.mul 32312) (by norm_num)) (by norm_num) o6 D hD
  have f1 := ok4_lt (hR.add (h2.mul 27983)) ((h1.mul 31211).add (h3.mul 22848)) (k2.mul 16156) ((k1.mul 8363).add (k3.mul 22848)) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) o1 D hD
  have f2 := ok4_lt (hR.add (h2.mul 16156)) (h1.mul 27983) (k2.mul 27983) ((k1.mul 16156).add (k3.mul 32312)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) o2 D hD
  have f3 := ok4_lt hR ((h1.mul 22848).sub (h3.mul 22848) (by norm_num)) (k2.mul 32312) ((k1.mul 22848).add (k3.mul 22848)) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) o3 D hD
  have f4 := ok4_lt (hR.sub (h2.mul 16156) (by norm_num)) ((h1.mul 16156).sub (h3.mul 32312) (by norm_num)) (k2.mul 27983) (k1.mul 27983) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) o4 D hD
  have f5 := ok4_lt (hR.sub (h2.mul 27983) (by norm_num)) ((h1.mul 8363).sub (h3.mul 22848) (by norm_num)) (k2.mul 16156) ((k1.mul 31211).sub (k3.mul 22848) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) o5 D hD
  simp only [Nat.cast_ofNat] at f0 f6 f1 f2 f3 f4 f5
  interval_cases x <;> norm_num [ctv, snv] <;> linarith [f0.1, f0.2, f6.1, f6.2, f1.1.1, f1.1.2, f1.2.1, f1.2.2, f2.1.1, f2.1.2, f2.2.1, f2.2.2, f3.1.1, f3.1.2, f3.2.1, f3.2.2,
    f4.1.1, f4.1.2, f4.2.1, f4.2.2, f5.1.1, f5.1.2, f5.2.1, f5.2.2]
set_option maxRecDepth 100000 in
theorem lenL_len {α : Type} (l : List α) : lenL l = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => show Nat.add (lenL l) 1 = _; rw [ih]; rfl
section Test
variable {n : ℕ} {gs : List (List PairCert.Wave)} {Z a θ : ℕ} {d : ℕ → ℕ → ℤ} {z : ℕ → ℕ → ℕ → ℤ × ℤ}
set_option maxRecDepth 100000 in
theorem rowsOK_iff (hg : rowsOK gs = true) : ∃ g0 g1 g2 g3 : List PairCert.Wave, gs = [g0, g1, g2, g3, []] ∧ g0.length + g1.length + (g2.length + g3.length) ≤ 15 ∧
    ∀ p < 4, (gs.getD p []).length ≤ 8 ∧ ∀ y < 24, sumL (mapL (fun w : PairCert.Wave => Nat.add (cosF w.q y).v (sinF false w.q y).v) (gs.getD p [])) ≤ 262143 := by
  obtain ⟨⟨h5, h4, h15⟩, h⟩ := by simpa only [rowsOK, p334_andB_iff] using hg
  have h5 : gs.length = 5 := by rw [← lenL_len]; exact Nat.eq_of_beq_eq_true h5
  obtain ⟨g0, g1, g2, g3, g4, rfl⟩ : ∃ a b c d e, gs = [a, b, c, d, e] := by
    match gs, h5 with
    | [a, b, c, d, e], _ => exact ⟨a, b, c, d, e, rfl⟩
  have h4 : g4 = [] := by
    have : lenL g4 = 0 := Nat.eq_of_beq_eq_true h4
    rw [lenL_len] at this
    exact List.length_eq_zero_iff.1 this
  subst h4
  refine ⟨g0, g1, g2, g3, rfl, ?_, fun p hp => ?_⟩
  · have := Nat.le_of_ble_eq_true h15
    simp only [lenL_len] at this
    exact this
  · have h' := (p334_allL_mem _ _ h p (by rw [iota_eq]; exact List.mem_range'.2 ⟨p, hp, by omega⟩))
    obtain ⟨h8, hy⟩ := p334_andB_iff.1 h'
    rw [nthL_eq] at h8 hy
    refine ⟨by rw [← lenL_len]; exact Nat.le_of_ble_eq_true h8, fun y hy' => ?_⟩
    exact Nat.le_of_ble_eq_true (p334_allL_mem _ _ hy y (by rw [iota_eq]; exact List.mem_range'.2 ⟨y, hy', by omega⟩))
set_option maxRecDepth 100000 in
theorem rG_Gd (hn : 0 < n) (hZ : IsPack 32 (30 * n) Z (fun D => d (D % 30) (D / 30) + 2 ^ 21)) (hd : ∀ k < 30, ∀ j < n, -2 ^ 21 ≤ d k j ∧ d k j < 2 ^ 21)
    {im : Bool} {p st g : ℕ} (hg : 1 ≤ g) (hl : (gs.getD p []).length ≤ 8) (hs : st + (gs.getD p []).length ≤ 15)
    (hy : ∀ y < 24, sumL (mapL (fun w : PairCert.Wave => Nat.add (cosF w.q y).v (sinF false w.q y).v) (gs.getD p [])) ≤ 262143) :
    Gd (24 * n) (rG (cnOf n) gs Z im p st g) g (fun D => (rv d (tG im (gs.getD p []) st) D + 2 ^ 17) / 2 ^ 18) (-2097152) 2097152 := by
  have hT : (tG im (gs.getD p []) st).length ≤ 16 := by rw [tG_len]; omega
  have hm := tG_mem im (gs.getD p []) st
  have hk : ∀ t ∈ tG im (gs.getD p []) st, t.k < 30 := fun t ht => by have := (hm t ht).1; omega
  have hr : ∀ D < 24 * n, |rv d (tG im (gs.getD p []) st) D| ≤ 2 ^ 39 - 2 ^ 21 := fun D hD => by
    have h1 := list_abs (M := 2 ^ 21) (fun t : Tb => d t.k (D / 24)) (fun t : Tb => (t.f (D % 24)).z) (tG im (gs.getD p []) st)
      (fun t ht => abs_le.2 ⟨(hd _ (hk t ht) _ (by omega)).1, (hd _ (hk t ht) _ (by omega)).2.le⟩) (by norm_num)
    rw [tG_abs] at h1
    have h2 : ((sumL (mapL (fun w : PairCert.Wave => Nat.add (cosF w.q (D % 24)).v (sinF false w.q (D % 24)).v) (gs.getD p [])) : ℕ) : ℤ) ≤ 262143 := by
      exact_mod_cast hy (D % 24) (Nat.mod_lt _ (by norm_num))
    calc _ ≤ _ := h1
      _ ≤ 2 ^ 21 * 262143 := by linarith
      _ = 2 ^ 39 - 2 ^ 21 := by norm_num
  have e : rG (cnOf n) gs Z im p st g = cutT (cnOf n) g (rowT (cnOf n) Z (tG im (gs.getD p []) st)) := by rw [rG, nthL_eq]
  refine ⟨?_, fun D hD => ?_⟩
  · rw [e, cutT_val hn hg hr (rowT_val hn hZ hd hT hk fun t ht => (hm t ht).2)]
  · have h1 := abs_le.1 (hr D hD)
    norm_num at h1 ⊢
    omega
set_option maxRecDepth 100000 in
theorem cut_mul (r c : ℤ) : r * c ≤ 2 ^ 18 * (((r + 2 ^ 17) / 2 ^ 18) * c) + 2 ^ 17 * |c| := by
  have h1 : -2 ^ 17 ≤ r - 2 ^ 18 * ((r + 2 ^ 17) / 2 ^ 18) ∧ r - 2 ^ 18 * ((r + 2 ^ 17) / 2 ^ 18) ≤ 2 ^ 17 := by norm_num; omega
  have h2 : (r - 2 ^ 18 * ((r + 2 ^ 17) / 2 ^ 18)) * c ≤ 2 ^ 17 * |c| :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (abs_le.2 h1) (abs_nonneg _))
  nlinarith
set_option maxRecDepth 100000 in
theorem rv_re {p st : ℕ} (hz : ∀ i < waveNum gs p, ∀ j < n, d (2 * (st + i)) j = (z p i j).1 ∧ d (2 * (st + i) + 1) j = (z p i j).2) {y j : ℕ} (hj : j < n) (hy : y < 24) :
    rv d (tG false (gs.getD p []) st) (24 * j + y) = (Yint gs (ctN 32312 24) (snN 32312 24) z p y j).1 := by
  have e1 : (24 * j + y) / 24 = j := by omega
  have e2 : (24 * j + y) % 24 = y := by omega
  rw [rv, tG_sumF, gsum_eq, Yint]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h := hz i (Finset.mem_range.1 hi) j hj
  simp only [e1, e2, cosF_z, sinF_z, h.1, h.2, ctN_eq, snN_eq, Wave.sg]
  split_ifs <;> ring
set_option maxRecDepth 100000 in
theorem rv_im {p st : ℕ} (hz : ∀ i < waveNum gs p, ∀ j < n, d (2 * (st + i)) j = (z p i j).1 ∧ d (2 * (st + i) + 1) j = (z p i j).2) {y j : ℕ} (hj : j < n) (hy : y < 24) :
    rv d (tG true (gs.getD p []) st) (24 * j + y) = (Yint gs (ctN 32312 24) (snN 32312 24) z p y j).2 := by
  have e1 : (24 * j + y) / 24 = j := by omega
  have e2 : (24 * j + y) % 24 = y := by omega
  rw [rv, tG_sumT, gsum_eq, Yint]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h := hz i (Finset.mem_range.1 hi) j hj
  simp only [e1, e2, cosF_z, sinF_z, h.1, h.2, ctN_eq, snN_eq, Wave.sg]
  cases (((gs.getD p []).getD i ⟨0, true⟩).up) <;> simp [notB] <;> ring
set_option maxRecDepth 100000 in
theorem scal_sum : ∀ x < 24, |ctv 0| + (|ctv x| + |snv x| + (|ctv (2 * x)| + |snv (2 * x)|) + (|ctv (3 * x)| + |snv (3 * x)|)) ≤ 161721 := by decide
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem posT_sound (hn : 0 < n) (hg : rowsOK gs = true) (hZ : IsPack 32 (30 * n) Z (fun D => d (D % 30) (D / 30) + 2 ^ 21))
    (hd : ∀ k < 30, ∀ j < n, -2 ^ 21 ≤ d k j ∧ d k j < 2 ^ 21)
    (hz : ∀ p < 5, ∀ i < waveNum gs p, ∀ j < n, d (2 * (slot0 gs p + i)) j = (z p i j).1 ∧ d (2 * (slot0 gs p + i) + 1) j = (z p i j).2)
    (h : posT n gs Z a θ = true) :
    ∀ x y j : ℕ, x < 24 → y < 24 → j < n → Vint gs (ctN 32312 24) (snN 32312 24) z 1 x y j + 32312 * a ≤ θ := by
  intro x y j hx hy hj
  obtain ⟨g0, g1, g2, g3, hgs, h15, hrow⟩ := rowsOK_iff hg
  have s0 : slot0 gs 0 = 0 := by simp [slot0]
  have s1 : slot0 gs 1 = g0.length := by simp [slot0, hgs]
  have s2 : slot0 gs 2 = g0.length + g1.length := by simp [slot0, hgs]
  have s3 : slot0 gs 3 = g0.length + g1.length + g2.length := by simp [slot0, hgs, add_assoc]
  have d0 : gs.getD 0 [] = g0 := by rw [hgs]; rfl
  have d1 : gs.getD 1 [] = g1 := by rw [hgs]; rfl
  have d2 : gs.getD 2 [] = g2 := by rw [hgs]; rfl
  have d3 : gs.getD 3 [] = g3 := by rw [hgs]; rfl
  have d4 : waveNum gs 4 = 0 := by rw [hgs]; rfl
  have t1 : lenL (nthL List.nil gs 0) = g0.length := by rw [lenL_len, nthL_eq, d0]
  have t2 : Nat.add (lenL (nthL List.nil gs 0)) (lenL (nthL List.nil gs 1)) = g0.length + g1.length := by rw [t1, lenL_len, nthL_eq, d1]; rfl
  have t3 : Nat.add (Nat.add (lenL (nthL List.nil gs 0)) (lenL (nthL List.nil gs 1))) (lenL (nthL List.nil gs 2)) = g0.length + g1.length + g2.length := by
    rw [t2, lenL_len, nthL_eq, d2]; rfl
  have h' : andB (andB (Nat.ble 412316860416 (c0Of a θ)) (Nat.ble (c0Of a θ) 687194767360))
      (xOK (cnOf n) (Nat.add (Nat.mul 32312 (rG (cnOf n) gs Z false 0 0 64)) (Nat.mul (c0Of a θ) (cnOf n).on)) (rG (cnOf n) gs Z false 1 g0.length 4)
        (rG (cnOf n) gs Z false 2 (g0.length + g1.length) 16) (rG (cnOf n) gs Z false 3 (g0.length + g1.length + g2.length) 1)
        (rG (cnOf n) gs Z true 1 g0.length 4) (rG (cnOf n) gs Z true 2 (g0.length + g1.length) 16) (rG (cnOf n) gs Z true 3 (g0.length + g1.length + g2.length) 1)) = true := by
    rw [← t3, ← t2, ← t1]; exact h
  obtain ⟨hc, hx'⟩ := p334_andB_iff.1 h'
  obtain ⟨hc1, hc2⟩ := p334_andB_iff.1 hc
  have hc1 := Nat.le_of_ble_eq_true hc1
  have hc2 := Nat.le_of_ble_eq_true hc2
  have hK : (2 : ℤ) ^ 18 * (c0Of a θ : ℕ) ≥ 144115209272950784 + 32312 * a - θ - 262143 := by
    have e : c0Of a θ = (144115209272950784 + 32312 * a - θ) / 262144 := by
      show Nat.shiftRight (Nat.sub (Nat.add 144115209272950784 (Nat.mul 32312 a)) θ) 18 = _
      rw [Nat.shiftRight_eq, Nat.shiftRight_eq_div_pow]; rfl
    rw [e] at hc1 ⊢
    push_cast
    omega
  obtain ⟨w0, y0⟩ := hrow 0 (by norm_num)
  obtain ⟨w1, y1⟩ := hrow 1 (by norm_num)
  obtain ⟨w2, y2⟩ := hrow 2 (by norm_num)
  obtain ⟨w3, y3⟩ := hrow 3 (by norm_num)
  have l0 : (gs.getD 0 []).length = g0.length := by rw [d0]
  have l1 : (gs.getD 1 []).length = g1.length := by rw [d1]
  have l2 : (gs.getD 2 []).length = g2.length := by rw [d2]
  have l3 : (gs.getD 3 []).length = g3.length := by rw [d3]
  have R0 := rG_Gd (Z := Z) (im := false) (p := 0) (st := 0) (g := 64) hn hZ hd (by norm_num) w0 (by omega) y0
  have R1 := rG_Gd (Z := Z) (im := false) (p := 1) (st := g0.length) (g := 4) hn hZ hd (by norm_num) w1 (by omega) y1
  have R2 := rG_Gd (Z := Z) (im := false) (p := 2) (st := g0.length + g1.length) (g := 16) hn hZ hd (by norm_num) w2 (by omega) y2
  have R3 := rG_Gd (Z := Z) (im := false) (p := 3) (st := g0.length + g1.length + g2.length) (g := 1) hn hZ hd (by norm_num) w3 (by omega) y3
  have I1 := rG_Gd (Z := Z) (im := true) (p := 1) (st := g0.length) (g := 4) hn hZ hd (by norm_num) w1 (by omega) y1
  have I2 := rG_Gd (Z := Z) (im := true) (p := 2) (st := g0.length + g1.length) (g := 16) hn hZ hd (by norm_num) w2 (by omega) y2
  have I3 := rG_Gd (Z := Z) (im := true) (p := 3) (st := g0.length + g1.length + g2.length) (g := 1) hn hZ hd (by norm_num) w3 (by omega) y3
  have hon : Gd (24 * n) (Nat.mul (c0Of a θ) (cnOf n).on) 0 (fun _ => (c0Of a θ : ℤ)) (c0Of a θ) (c0Of a θ) := by
    refine ⟨?_, fun D _ => ⟨le_rfl, le_rfl⟩⟩
    have e : (cnOf n).on = rep 40 (24 * n) := repS_eq 40 (24 * n)
    rw [pz_const (by norm_num), Nat.mul_eq, Nat.cast_mul, e]; ring
  have hR := ((R0.mul 32312).add hon).mono (G' := 32312 * 64) (w' := fun D => 32312 * ((rv d (tG false (gs.getD 0 []) 0) D + 2 ^ 17) / 2 ^ 18) + (c0Of a θ : ℤ))
    (lo' := -(32312 * 2097152) + 412316860416) (hi' := 32312 * 2097152 + 687194767360) (by norm_num)
    (by have : (412316860416 : ℤ) ≤ (c0Of a θ : ℕ) := by exact_mod_cast hc1
        norm_num; linarith)
    (by have : ((c0Of a θ : ℕ) : ℤ) ≤ 687194767360 := by exact_mod_cast hc2
        norm_num; linarith) (fun D _ => by norm_num)
  have hD : 24 * j + y < 24 * n := by omega
  have fin := xOK_lt hR (R1.mono (by norm_num) le_rfl le_rfl fun _ _ => rfl) (R2.mono (by norm_num) le_rfl le_rfl fun _ _ => rfl) (R3.mono (by norm_num) le_rfl le_rfl fun _ _ => rfl)
    (I1.mono (by norm_num) le_rfl le_rfl fun _ _ => rfl) (I2.mono (by norm_num) le_rfl le_rfl fun _ _ => rfl) (I3.mono (by norm_num) le_rfl le_rfl fun _ _ => rfl) hx' hD hx
  have z0 := hz 0 (by norm_num)
  have z1 := hz 1 (by norm_num)
  have z2 := hz 2 (by norm_num)
  have z3 := hz 3 (by norm_num)
  rw [s0] at z0; rw [s1] at z1; rw [s2] at z2; rw [s3] at z3
  have V : Vint gs (ctN 32312 24) (snN 32312 24) z 1 x y j =
      rv d (tG false (gs.getD 0 []) 0) (24 * j + y) * ctv 0 +
      (rv d (tG false (gs.getD 1 []) g0.length) (24 * j + y) * ctv x + rv d (tG true (gs.getD 1 []) g0.length) (24 * j + y) * -snv x) +
      (rv d (tG false (gs.getD 2 []) (g0.length + g1.length)) (24 * j + y) * ctv (2 * x) +
        rv d (tG true (gs.getD 2 []) (g0.length + g1.length)) (24 * j + y) * -snv (2 * x)) +
      (rv d (tG false (gs.getD 3 []) (g0.length + g1.length + g2.length)) (24 * j + y) * ctv (3 * x) +
        rv d (tG true (gs.getD 3 []) (g0.length + g1.length + g2.length)) (24 * j + y) * -snv (3 * x)) := by
    rw [rv_re z0 hj hy, rv_re z1 hj hy, rv_im z1 hj hy, rv_re z2 hj hy, rv_im z2 hj hy, rv_re z3 hj hy, rv_im z3 hj hy]
    have s00 : snv 0 = 0 := by decide
    have y4 : Yint gs (ctN 32312 24) (snN 32312 24) z 4 y j = (0, 0) := by simp only [Yint, d4, Finset.range_zero, Finset.sum_empty]
    rw [Vint, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, y4]
    simp only [ctN_eq, snN_eq, zero_mul, one_mul, s00]
    ring
  have c0' := cut_mul (rv d (tG false (gs.getD 0 []) 0) (24 * j + y)) (ctv 0)
  have c1 := cut_mul (rv d (tG false (gs.getD 1 []) g0.length) (24 * j + y)) (ctv x)
  have c2 := cut_mul (rv d (tG true (gs.getD 1 []) g0.length) (24 * j + y)) (-snv x)
  have c3 := cut_mul (rv d (tG false (gs.getD 2 []) (g0.length + g1.length)) (24 * j + y)) (ctv (2 * x))
  have c4 := cut_mul (rv d (tG true (gs.getD 2 []) (g0.length + g1.length)) (24 * j + y)) (-snv (2 * x))
  have c5 := cut_mul (rv d (tG false (gs.getD 3 []) (g0.length + g1.length + g2.length)) (24 * j + y)) (ctv (3 * x))
  have c6 := cut_mul (rv d (tG true (gs.getD 3 []) (g0.length + g1.length + g2.length)) (24 * j + y)) (-snv (3 * x))
  have hs := scal_sum x hx
  rw [abs_neg] at c2 c4 c6
  have ct0 : ctv 0 = 32312 := by decide
  rw [V]
  rw [ct0] at c0' hs ⊢
  generalize (rv d (tG false (gs.getD 0 []) 0) (24 * j + y) + 2 ^ 17) / 2 ^ 18 = A0 at *
  generalize (rv d (tG false (gs.getD 1 []) g0.length) (24 * j + y) + 2 ^ 17) / 2 ^ 18 = A1 at *
  generalize (rv d (tG true (gs.getD 1 []) g0.length) (24 * j + y) + 2 ^ 17) / 2 ^ 18 = B1 at *
  generalize (rv d (tG false (gs.getD 2 []) (g0.length + g1.length)) (24 * j + y) + 2 ^ 17) / 2 ^ 18 = A2 at *
  generalize (rv d (tG true (gs.getD 2 []) (g0.length + g1.length)) (24 * j + y) + 2 ^ 17) / 2 ^ 18 = B2 at *
  generalize (rv d (tG false (gs.getD 3 []) (g0.length + g1.length + g2.length)) (24 * j + y) + 2 ^ 17) / 2 ^ 18 = A3 at *
  generalize (rv d (tG true (gs.getD 3 []) (g0.length + g1.length + g2.length)) (24 * j + y) + 2 ^ 17) / 2 ^ 18 = B3 at *
  have c0'' : (32312 : ℤ) = |32312| := by norm_num
  rw [← c0''] at hs
  linarith [hs, c0', c1, c2, c3, c4, c5, c6, fin, hK]
set_option maxRecDepth 100000 in
theorem posT_Vz {l : LP} (hH : l.H = 12) (htt : l.tt = 32312) (hn : 0 < n) (hg : rowsOK gs = true) (hZ : IsPack 32 (30 * n) Z (fun D => d (D % 30) (D / 30) + 2 ^ 21))
    (hd : ∀ k < 30, ∀ j < n, -2 ^ 21 ≤ d k j ∧ d k j < 2 ^ 21)
    (hz : ∀ p < 5, ∀ i < waveNum gs p, ∀ j < n, d (2 * (slot0 gs p + i)) j = (z p i j).1 ∧ d (2 * (slot0 gs p + i) + 1) j = (z p i j).2)
    (h : posT n gs Z a θ = true) : ∀ x y j : ℕ, x < 2 * l.H → y < 2 * l.H → j < n → Vz l gs z x y j + l.tt * a ≤ θ := by
  intro x y j hx hy hj
  rw [Vz, htt, hH] at *
  exact posT_sound hn hg hZ hd hz h x y j hx hy hj
end Test
end E99Hoop.Slim.W4
end

section -- E99Hoop.Slim.S02.KPole
open scoped EuclideanGeometry
open Real
namespace E99Hoop.Slim.S02.Kn
open E99Hoop.PairCert
variable {K : List ℕ} {s : List ℤ}
set_option maxRecDepth 100000 in
theorem p_div (A : ℕ) {D : ℕ} (hD : 0 < D) : |(((A + D) / (2 * D) : ℕ) : ℝ) - (A : ℝ) / (2 * (D : ℝ))| ≤ 1 / 2 := by
  have h1 : (2 * D : ℝ) * ((A + D) / (2 * D) : ℕ) + ((A + D) % (2 * D) : ℕ) = A + D := by exact_mod_cast Nat.div_add_mod (A + D) (2 * D)
  have h2 : (((A + D) % (2 * D) : ℕ) : ℝ) < 2 * D := by exact_mod_cast Nat.mod_lt (A + D) (by omega : 0 < 2 * D)
  have h3 : (0 : ℝ) ≤ ((A + D) % (2 * D) : ℕ) := Nat.cast_nonneg _
  have h4 : (0 : ℝ) < 2 * D := by exact_mod_cast (by omega : 0 < 2 * D)
  generalize (((A + D) / (2 * D) : ℕ) : ℝ) = q at *
  have a : (A : ℝ) / (2 * D) ≤ q + 1 / 2 := by rw [div_le_iff₀ h4]; linarith
  have b : q - 1 / 2 ≤ (A : ℝ) / (2 * D) := by rw [le_div_iff₀ h4]; linarith
  rw [abs_le]
  constructor <;> linarith
set_option maxRecDepth 100000 in
theorem p_eq (k : CP) (w : IntWave) (n : ℕ) : poleN K k w n =
    (2 * n * kz K * (7952612221854180428156873215033002147388781540663 * 2 ^ k.sm) + 3 * kk K w * 2 ^ 180) / (2 * (3 * kk K w * 2 ^ 180)) := rfl
set_option maxRecDepth 100000 in
theorem p_D {w : IntWave} (hw : WOK K s w) : 0 < 3 * kk K w * 2 ^ 180 := Nat.mul_pos (Nat.mul_pos (by norm_num) hw.kpos) (by positivity)
set_option maxRecDepth 100000 in
theorem p_zero (k : CP) {w : IntWave} (hw : WOK K s w) : poleN K k w 0 = 0 := by
  rw [p_eq, Nat.mul_zero, Nat.zero_mul, Nat.zero_mul, Nat.zero_add]
  exact Nat.div_eq_of_lt (lt_mul_of_one_lt_left (p_D hw) (by norm_num))
set_option maxRecDepth 100000 in
theorem p_N (k : CP) {w : IntWave} (hw : WOK K s w) (n : ℕ) :
    |(poleN K k w n : ℝ) - 2 ^ k.sm * (lam K w * n) / (3 * 2 ^ 20) * (7952612221854180428156873215033002147388781540663 * uu)| ≤ 1 / 2 := by
  have h := p_div (2 * n * kz K * (7952612221854180428156873215033002147388781540663 * 2 ^ k.sm)) (p_D hw)
  rw [← p_eq] at h
  have hk : (0 : ℝ) < kk K w := by exact_mod_cast hw.kpos
  have hr : (kk K w : ℝ) * (kk K w : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hk.ne'
  refine (le_of_eq ?_).trans h
  congr 2
  rw [eq_div_iff (by push_cast; positivity), lam, uu, div_eq_mul_inv _ (kk K w : ℝ)]
  push_cast
  linear_combination (2 * n * kz K * (7952612221854180428156873215033002147388781540663 * 2 ^ k.sm)) * hr
set_option maxRecDepth 100000 in
theorem p_pi : |7952612221854180428156873215033002147388781540663 * uu - π * √3| ≤ π * √3 / 2 ^ 64 := by
  have h1 := pi_sqrt3_hi
  have h2 := pi_sqrt3_lo
  have h3 := uu_pos
  rw [abs_le]
  constructor <;> linarith
set_option maxRecDepth 100000 in
theorem p_pos {k : CP} (hsm : k.sm ≤ 62) {w : IntWave} (hw : WOK K s w) (n : ℕ) (h : lam K w * n * (π / √3) / 2 ^ 20 ≤ 1 / 2) :
    |(poleN K k w n : ℝ) - 2 ^ k.sm * (lam K w * n * (π / √3) / 2 ^ 20)| ≤ 1 := by
  have hN := p_N k hw n
  have hP := p_pi
  have hY : 0 ≤ π * √3 := by positivity
  have l0 : 0 ≤ lam K w := by unfold lam; positivity
  have M1 : (2 : ℝ) ^ k.sm ≤ 2 ^ 62 := pow_le_pow_right₀ (by norm_num) hsm
  rw [w_pi] at h ⊢
  generalize 7952612221854180428156873215033002147388781540663 * uu = P at *
  generalize π * √3 = Y at *
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = 2 ^ k.sm * (lam K w * n) / (3 * 2 ^ 20) := ⟨_, rfl⟩
  have T0 : 0 ≤ T := by rw [hT]; positivity
  have b : 2 ^ k.sm * (lam K w * n * (Y / 3) / 2 ^ 20) = T * Y := by rw [hT]; ring
  have c : T * Y ≤ 2 ^ 62 * (1 / 2) := by rw [← b]; exact mul_le_mul M1 h (by positivity) (by positivity)
  have d := mul_le_mul_of_nonneg_left hP T0
  rw [← hT] at hN
  rw [b, show (poleN K k w n : ℝ) - T * Y = (poleN K k w n - T * P) + T * (P - Y) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg T0]
  linarith
set_option maxRecDepth 100000 in
theorem p_dig {k : CP} (hsm : k.sm ≤ 62) {w : IntWave} (hw : WOK K s w) (z : ℤ) (h : |lam K w * z * (π / √3) / 2 ^ 20| ≤ 1 / 2) :
    ∃ v : ℤ, ((Nat.sub (Nat.add (Nat.pow 2 k.sm) (poleN K k w (Int.toNat z))) (poleN K k w (Int.toNat (Int.neg z))) : ℕ) : ℤ) = v + 2 ^ k.sm ∧
      |(v : ℝ) - 2 ^ k.sm * (lam K w * z * (π / √3) / 2 ^ 20)| ≤ 1 := by
  obtain ⟨n, rfl | rfl⟩ := z.eq_nat_or_neg
  · rw [Int.toNat_natCast, show Int.toNat (Int.neg (n : ℤ)) = 0 by show (-(n : ℤ)).toNat = 0; omega, p_zero k hw]
    refine ⟨poleN K k w n, ?_, ?_⟩
    · show ((2 ^ k.sm + poleN K k w n : ℕ) : ℤ) = _
      push_cast; ring
    · simp only [Int.cast_natCast] at h ⊢
      exact p_pos hsm hw n ((le_abs_self _).trans h)
  · rw [show Int.toNat (-(n : ℤ)) = 0 by omega, show Int.toNat (Int.neg (-(n : ℤ))) = n by show (-(-(n : ℤ))).toNat = n; omega, p_zero k hw]
    simp only [Int.cast_neg, Int.cast_natCast] at h ⊢
    have e : lam K w * -(n : ℝ) * (π / √3) / 2 ^ 20 = -(lam K w * n * (π / √3) / 2 ^ 20) := by ring
    rw [e, abs_neg] at h
    have h1 := (le_abs_self _).trans h
    have p := p_pos hsm hw n h1
    have le : poleN K k w n ≤ 2 ^ k.sm := by
      have h2 := (abs_le.1 p).2
      have M0 : (0 : ℝ) < 2 ^ k.sm := by positivity
      have h3 := mul_le_mul_of_nonneg_left h1 M0.le
      have h4 : (poleN K k w n : ℝ) < 2 ^ k.sm + 1 := by linarith
      exact Nat.lt_succ_iff.1 (by exact_mod_cast h4)
    refine ⟨-(poleN K k w n : ℤ), ?_, ?_⟩
    · show ((2 ^ k.sm + 0 - poleN K k w n : ℕ) : ℤ) = _
      rw [Nat.add_zero, Nat.cast_sub le]
      push_cast; ring
    · rw [e]
      refine (le_of_eq ?_).trans p
      rw [← abs_neg]
      congr 1
      push_cast; ring
set_option maxRecDepth 100000 in
theorem p_six {F h : ℕ} (hh : 0 < h) (G : ℤ → ℕ) (w : IntWave) (u : ℕ → ℤ) (hu : ∀ a < 6, (G ((jas w).getD a 0) : ℤ) = u a) :
    IsPack F (h * 6) (catL (Nat.mul F h) (mapL G (jas w))) (fun j => if j % h = 0 then u (j / h) else 0) := by
  refine catL_pack (w := F) (c := h) (f := fun j : ℕ => if j % h = 0 then u (j / h) else 0) (mapL G (jas w)) fun z hz => ?_
  change z < 6 at hz
  have g : (mapL G (jas w)).getD z 0 = G ((jas w).getD z 0) := by interval_cases z <;> rfl
  rw [g]
  have h1 : IsPack F h (G ((jas w).getD z 0)) (fun t => if t = 0 then (G ((jas w).getD z 0) : ℤ) else 0) := by simp [IsPack, hh]
  refine h1.congr fun t ht => ?_
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt ht, Nat.mul_add_div hh, Nat.div_eq_of_lt ht, Nat.add_zero, hu z hz]
set_option maxRecDepth 100000 in
theorem poleR_spec {k : CP} {h : ℕ} (hh : 0 < h) (hF : 0 < k.F) (hsm : k.sm ≤ 62) {w : IntWave} (hw : WOK K s w) {x : ℤ} (hx : ∀ a < 6, |poleV K w x a| ≤ 1 / 2) :
    ∃ v : ℕ → ℤ, IsPack k.F (h * 6) (poleR K k h w x) (fun j => if j % h = 0 then v (j / h) + 2 ^ k.sm else 0) ∧ ∀ a < 6, |(v a : ℝ) - 2 ^ k.sm * poleV K w x a| ≤ 1 := by
  have e : ∀ a, poleV K w x a = lam K w * (Int.mul x ((jas w).getD a 0) : ℤ) * (π / √3) / 2 ^ 20 := fun a => by
    rw [poleV, show Int.mul x ((jas w).getD a 0) = x * (jas w).getD a 0 from rfl, Int.cast_mul]
    ring
  have H := fun (a : ℕ) (ha : a < 6) => p_dig hsm hw (Int.mul x ((jas w).getD a 0)) (by rw [← e]; exact hx a ha)
  choose! v hv using H
  exact ⟨v, p_six hh _ w (fun a => v a + 2 ^ k.sm) fun a ha => (hv a ha).1, fun a ha => by rw [e]; exact (hv a ha).2⟩
end E99Hoop.Slim.S02.Kn
end
