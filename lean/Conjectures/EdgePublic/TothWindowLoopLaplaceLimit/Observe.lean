import Conjectures.EdgePublic.TothBrownianWindowIntensity
import Conjectures.EdgePublic.TothWindowLoopLaplaceLimit.Base

/- SPDX-License-Identifier: Apache-2.0
   Adapted from Goldbach Proofs, EdgePublic.TothBrownianWindowIntensity
   at 3ce03507647e. We use a single bounded path mark in place of
   the sum over seams, and allow measurable tests via finite meshes. -/
noncomputable section

open MeasureTheory Filter Topology
open scoped Classical

namespace LoopObs

abbrev Y (d : ℕ) := Fin d → ℝ
abbrev Path (d : ℕ) := ℚ → Y d

variable {d : ℕ}

def ty (x : Y d) (p : Path d) : Path d := fun q ↦ x + p q

def clamped (k : ℕ) (p : Path d) : Path d := fun q ↦ p (min (k : ℚ) (max 0 q))

def visits (D : Set (Y d)) (k : ℕ) (p : Path d) : ℕ :=
  ((Finset.range k).filter fun i : ℕ ↦ p (i : ℚ) ∈ D).card


def obs (D : Set (Y d)) (F : ℕ → Path d → ℝ) (k : ℕ) (p : Path d) : ℝ :=
  F k p / (visits D k p:ℝ)

theorem abs_obs_le_one (D : Set (Y d)) (F : ℕ → Path d → ℝ) (k : ℕ)
    (hf : ∀ p, |F k p| ≤ 1) (p : Path d) : |obs D F k p| ≤ 1 := by
  unfold obs
  by_cases hv : visits D k p = 0
  · simp [hv]
  have hv' : (1 : ℝ) ≤ visits D k p := by exact_mod_cast Nat.pos_of_ne_zero hv
  rw [abs_div, abs_of_nonneg (Nat.cast_nonneg (visits D k p) : (0:ℝ) ≤ _), div_le_one (zero_lt_one.trans_le hv')]
  exact (hf p).trans hv'

theorem obs_ty_clamped (D : Set (Y d)) (F : ℕ → Path d → ℝ) (k : ℕ)
    (hf : ∀ p, F k (clamped k p) = F k p) (x : Y d) (p : Path d) :
    obs D F k (ty x (clamped k p)) = obs D F k (ty x p) := by
  have hv : visits D k (ty x (clamped k p)) = visits D k (ty x p) := by
    unfold visits
    refine congrArg Finset.card (Finset.filter_congr fun i hi ↦ ?_)
    have he : (i:ℚ) ≤ k := by exact_mod_cast (Finset.mem_range.mp hi).le
    simp only [ty, clamped, max_eq_right (Nat.cast_nonneg _), min_eq_right he]
  unfold obs
  rw [hv]
  exact congrArg (fun a : ℝ => a / (visits D k (ty x p):ℝ)) (hf (ty x p))

private theorem visits_eq (D : Set (Y d)) (k : ℕ) :
    visits D k = fun p ↦ ∑ i ∈ Finset.range k, D.indicator (fun _ ↦ (1 : ℕ)) (p i) := by
  funext p
  simp [visits, Set.indicator]

theorem continuous_ty : Continuous (fun z : Y d × Path d ↦ ty z.1 z.2) :=
  continuous_pi fun q ↦ continuous_fst.add ((continuous_apply q).comp continuous_snd)

theorem measurable_obs (D : Set (Y d)) (F : ℕ → Path d → ℝ) (k : ℕ)
    (hD : MeasurableSet D) (hc : Measurable (F k)) : Measurable (obs D F k) := by
  have hm : Measurable (visits D k) := by
    rw [visits_eq]
    exact Finset.measurable_fun_sum _ fun i _ ↦
      (measurable_const.indicator hD).comp (measurable_pi_apply (i : ℚ))
  exact hc.div ((measurable_of_countable (fun m : ℕ => (m:ℝ))).comp hm)

theorem measurable_obs_ty (D : Set (Y d)) (F : ℕ → Path d → ℝ) (k : ℕ)
    (hD : MeasurableSet D) (hc : Measurable (F k)) :
    Measurable (fun z : Y d × Path d ↦ obs D F k (ty z.1 z.2)) :=
  (measurable_obs D F k hD hc).comp continuous_ty.measurable

private theorem continuousAt_obs (D : Set (Y d)) (F : ℕ → Path d → ℝ) (k : ℕ)
    (hc : Continuous (F k)) (p : Path d) (hp : ∀ i : ℕ, p i ∉ frontier D) :
    ContinuousAt (obs D F k) p := by
  have hv : ContinuousAt (visits D k) p := by
    rw [visits_eq]
    refine tendsto_finsetSum _ fun i _ ↦ ?_
    have hi : ContinuousAt (D.indicator (fun _ ↦ (1 : ℕ))) (p i) :=
      continuousOn_const.continuousAt_indicator (hp i)
    exact hi.comp (f := fun r : Path d ↦ r (i : ℚ)) (x := p) (continuous_apply _).continuousAt
  have hd : Continuous (fun m : ℕ ↦ (m:ℝ)⁻¹) := continuous_of_discreteTopology
  unfold obs
  simp only [div_eq_mul_inv]
  exact hc.continuousAt.mul (hd.continuousAt.comp hv)

/-- A version of the continuous mapping theorem for bounded tests. Under the
limit measure the preimage of each open set agrees with its interior. -/
private theorem weak_integral {A : Type*} [TopologicalSpace A] [MeasurableSpace A]
    [OpensMeasurableSpace A] [HasOuterApproxClosed A]
    {μ : ProbabilityMeasure A} {μn : ℕ → ProbabilityMeasure A}
    (hμ : Tendsto μn atTop (𝓝 μ)) (f : A → ℝ) (hf : Measurable f)
    (hb : ∀ a, |f a| ≤ 1) (ha : ∀ᵐ a ∂(μ : Measure A), ContinuousAt f a) :
    Tendsto (fun n ↦ ∫ a, f a ∂(μn n : Measure A)) atTop (𝓝 (∫ a, f a ∂(μ : Measure A))) := by
  have hm : Tendsto (fun n ↦ (μn n).map f) atTop (𝓝 (μ.map f)) := by
    apply tendsto_of_forall_isOpen_le_liminf_nat'
    intro G hG
    have hin : (μ : Measure A) (f ⁻¹' G) ≤ (μ : Measure A) (interior (f ⁻¹' G)) := by
      refine measure_mono_ae (ha.mono fun x hx h ↦ ?_)
      exact mem_interior_iff_mem_nhds.mpr (hx (hG.mem_nhds h))
    rw [ProbabilityMeasure.map_apply' _ hf.aemeasurable hG.measurableSet]
    refine hin.trans ((ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ
      isOpen_interior).trans ?_)
    refine liminf_le_liminf (.of_forall fun n ↦ ?_)
    rw [ProbabilityMeasure.map_apply' _ hf.aemeasurable hG.measurableSet]
    exact measure_mono interior_subset
  let test : BoundedContinuousFunction ℝ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t : ℝ ↦ min 1 (max (-1) t)) (by fun_prop) 1 (by
      intro t
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩)
  have he (ν : ProbabilityMeasure A) :
      (∫ t, test t ∂(ν.map f : Measure ℝ)) = ∫ a, f a ∂(ν : Measure A) := by
    rw [ProbabilityMeasure.toMeasure_map,
      integral_map_of_stronglyMeasurable hf test.continuous.stronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun a ↦ ?_)
    change min 1 (max (-1) (f a)) = f a
    rw [max_eq_right (abs_le.mp (hb a)).1, min_eq_right (abs_le.mp (hb a)).2]
  simpa only [he] using ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hm test

private theorem ae_avoids (D : Set (Y d)) (hbd : volume (frontier D) = 0)
    (P : ProbabilityMeasure (Path d)) :
    ∀ᵐ x : Y d ∂volume, ∀ᵐ p ∂(P : Measure (Path d)), ∀ i : ℕ, x + p i ∉ frontier D := by
  have hi (i : ℕ) : ∀ᵐ x : Y d ∂volume, ∀ᵐ p ∂(P : Measure (Path d)),
      x + p i ∉ frontier D := by
    have hm : Measurable (fun z : Y d × Path d ↦ z.1 + z.2 (i : ℚ)) := by fun_prop
    have hs : MeasurableSet {z : Y d × Path d | z.1 + z.2 (i : ℚ) ∉ frontier D} :=
      hm isClosed_frontier.measurableSet.compl
    refine (Measure.ae_ae_comm (p := fun x (p : Path d) ↦ x + p i ∉ frontier D) hs).mpr
      (ae_of_all _ fun p ↦ ?_)
    rw [ae_iff]
    simp only [not_not]
    exact (measure_preimage_add_right volume (p i) (frontier D)).trans hbd
  filter_upwards [ae_all_iff.mpr hi] with x hx
  exact ae_all_iff.mpr hx

private theorem prod_at (x : Y d) (P : ProbabilityMeasure (Path d)) :
    ((diracProba x).prod P : Measure (Y d × Path d)) = (P : Measure (Path d)).map (Prod.mk x) :=
  Measure.dirac_prod x

/-- Almost every spatial translation avoids all the visit boundaries under the
limiting path law. Pairing that translation with the path allows arbitrary
converging sequences of spatial starting points. -/
theorem mesh_tendsto (D : Set (Y d)) (F : ℕ → Path d → ℝ) (k : ℕ)
    (_hk : 0 < k) (hD : MeasurableSet D) (hbd : volume (frontier D) = 0)
    (hc : Continuous (F k)) (hf : ∀ p, |F k p| ≤ 1)
    (P : ProbabilityMeasure (Path d)) (Pn : ℕ → ProbabilityMeasure (Path d))
    (hP : Tendsto Pn atTop (𝓝 P)) :
    ∀ᵐ x : Y d ∂volume, ∀ xn : ℕ → Y d, Tendsto xn atTop (𝓝 x) →
      Tendsto (fun n ↦ ∫ p, obs D F k (ty (xn n) p) ∂(Pn n : Measure (Path d))) atTop
        (𝓝 (∫ p, obs D F k (ty x p) ∂(P : Measure (Path d)))) := by
  filter_upwards [ae_avoids D hbd P] with x hx
  intro xn hxn
  let f : Y d × Path d → ℝ := fun z ↦ obs D F k (ty z.1 z.2)
  have hm : Measurable f := measurable_obs_ty D F k hD hc.measurable
  have hδ : Tendsto (fun n ↦ diracProba (xn n)) atTop (𝓝 (diracProba x)) :=
    continuous_diracProba.continuousAt.tendsto.comp hxn
  have hprod : Tendsto (fun n ↦ (diracProba (xn n)).prod (Pn n)) atTop
      (𝓝 ((diracProba x).prod P)) :=
    ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (hδ.prodMk_nhds hP)
  have ha : ∀ᵐ z ∂((diracProba x).prod P : Measure (Y d × Path d)), ContinuousAt f z := by
    rw [prod_at, ae_map_iff measurable_prodMk_left.aemeasurable (measurableSet_of_continuousAt f)]
    exact hx.mono fun p hp ↦ (continuousAt_obs D F k hc (ty x p) hp).comp
      (f := fun z : Y d × Path d ↦ ty z.1 z.2) (x := (x,p)) continuous_ty.continuousAt
  have he (y : Y d) (ν : ProbabilityMeasure (Path d)) :
      (∫ z, f z ∂((diracProba y).prod ν : Measure (Y d × Path d))) =
        ∫ p, obs D F k (ty y p) ∂(ν : Measure (Path d)) := by
    rw [prod_at, integral_map_of_stronglyMeasurable measurable_prodMk_left hm.stronglyMeasurable]
  simpa only [he] using weak_integral hprod f hm (fun z ↦ abs_obs_le_one D F k hf _) ha

end LoopObs

end
