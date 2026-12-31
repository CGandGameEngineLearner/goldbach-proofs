import Mathlib
import Conjectures.EdgePublic.TothCenteredSpectralDensity
import Conjectures.EdgePublic.TothAdditiveCorrelation
import Conjectures.EdgePublic.TothSpectralMultiplicity
import Conjectures.EdgePublic.TothPdInfiniteMultiplicityUnitaryModel.Part3

noncomputable section

open MeasureTheory Filter Topology Polynomial
open scoped Classical BigOperators RealInnerProductSpace
open TothUnitaryModel (cyclicProj)

theorem Conjectures.EdgePublic.TothPdInfiniteMultiplicityUnitaryModel : (by
 classical
 exact (∀ (Θ : Type) [MeasurableSpace Θ] (ν : MeasureTheory.Measure Θ) [MeasureTheory.IsProbabilityMeasure ν]
  (U P : Θ → ℕ → ℝ), Measurable U → Measurable P →
  (∀ θ i, 0 < U θ i ∧ U θ i < 1) →
  (∀ (n : ℕ) (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc (0:ℝ) 1) →
    (ν {θ | ∀ i, U θ i.val ≤ t i}).toReal = ∏ i, t i) →
  (∀ θ, Antitone (P θ) ∧ ∃ e : Equiv.Perm ℕ,
    ∀ i, P θ i = U θ (e i) * ∏ j ∈ Finset.range (e i), (1-U θ j)) →
  let Y := ℕ → ℝ
  let sort := fun (x : Y) (n : ℕ) => sSup {t : ℝ | 0 < t ∧
    ∃ e : Fin (n+1) → ℕ, Function.Injective e ∧ ∀ i, t ≤ x (e i)}
  let K := fun (f : Y → ℝ) (x : Y) =>
    ∑' i, ∑' j, x i*x j*(if i=j then
      ∫ t in (0:ℝ)..1, f (sort (fun k => if k=0 then t*x i else if k-1=i then (1-t)*x i else x (k-1)))
     else f (sort (fun k => if k=i then x i+x j else if k=j then 0 else x k)))
  let mean := fun (f : Y → ℝ) => ∫ θ, f (P θ) ∂ν
  ∃ T : (Y → ℝ) → ℝ → ℕ → ℝ,
   (∀ f g c s n, T (fun x => f x+g x) s n = T f s n+T g s n ∧
      T (fun x => c*f x) s n = c*T f s n) ∧
   (∀ f, Measurable f → mean f = 0 → MeasureTheory.Integrable (fun θ => f (P θ)^2) ν →
      Measurable (fun z : ℝ × ℕ => T f z.1 z.2) ∧
      (∀ n, IntervalIntegrable (fun s => (T f s n)^2) MeasureTheory.volume 0 2) ∧
      Summable (fun n => ∫ s in (0:ℝ)..2, (T f s n)^2) ∧
      (∑' n, ∫ s in (0:ℝ)..2, (T f s n)^2) = ∫ θ, f (P θ)^2 ∂ν ∧
      ∀ n, ∀ᵐ s ∂(MeasureTheory.volume.restrict (Set.Icc (0:ℝ) 2)),
        T (fun x => f x-K f x) s n = s*T f s n) ∧
   (∀ h : ℝ → ℕ → ℝ,
      Measurable (fun z : ℝ × ℕ => h z.1 z.2) →
      (∀ n, IntervalIntegrable (fun s => (h s n)^2) MeasureTheory.volume 0 2) →
      Summable (fun n => ∫ s in (0:ℝ)..2, (h s n)^2) →
      ∃ f, Measurable f ∧ mean f = 0 ∧
        MeasureTheory.Integrable (fun θ => f (P θ)^2) ν ∧
        ∀ n, ∀ᵐ s ∂(MeasureTheory.volume.restrict (Set.Icc (0:ℝ) 2)), T f s n = h s n))) := by
  intro Θ _ ν _ U P hUm hPm hu hlaw hp Y sort K mean
  let μ_P : Measure RefreshPath.Y := ν.map P
  haveI hP_prob : IsProbabilityMeasure μ_P :=
    ⟨by rw [Measure.map_apply hPm MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hP_state : ∀ᵐ x ∂μ_P, RefreshPath.State x := TothP3.ae_state_map_P hPm hu hlaw hp
  have hrev : (TothP3.μ_joint μ_P).map Prod.swap = TothP3.μ_joint μ_P :=
    TothP3.μ_joint_map_swap_eq hUm hPm hu hlaw hp
  have hstat : (TothP3.μ_joint μ_P).map Prod.snd = μ_P :=
    TothP3.μ_joint_map_snd_eq hUm hPm hu hlaw hp
  obtain ⟨T_K, hT_symm, hT_ker, hT_mean⟩ := TothP3.build_T_K (μ_P := μ_P) hP_state hrev
  let H₀ := TothP3.centeredSubspace μ_P
  haveI : CompleteSpace H₀ := (TothUnitaryModel.isClosed_centeredSubspace μ_P).completeSpace_coe
  let T₀ : H₀ →L[ℝ] H₀ := TothP3.restrict_T_K T_K hT_mean
  have hT₀_symm : ∀ u v : H₀, ⟪u, T₀ v⟫ = ⟪T₀ u, v⟫ := TothP3.restrict_T_K_symm T_K hT_symm hT_mean
  have hT₀_norm : ‖T₀‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound T₀ zero_le_one fun u => ?_
    rw [one_mul]
    have hK_le : ‖T_K‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound T_K zero_le_one fun x => ?_
      rw [one_mul]
      let g := (Lp.aestronglyMeasurable x).mk (x : RefreshPath.Y → ℝ)
      have hgm : Measurable g := (Lp.aestronglyMeasurable x).stronglyMeasurable_mk.measurable
      have hgae : (x : RefreshPath.Y → ℝ) =ᵐ[μ_P] g := (Lp.aestronglyMeasurable x).ae_eq_mk
      have hg2 : MemLp g 2 μ_P := (Lp.memLp x).ae_eq hgae
      have hxeq : x = hg2.toLp g := Lp.ext (hgae.trans hg2.coeFn_toLp.symm)
      rw [hxeq, Lp.norm_def, Lp.norm_def]
      refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) ?_
      rw [eLpNorm_congr_ae (hT_ker g hgm hg2), eLpNorm_congr_ae hg2.coeFn_toLp]
      exact (TothP3.kernel_L2_props hP_state hstat hgm hg2).2.2.1
    change ‖T_K u.1‖ ≤ ‖u.1‖
    have h1 := T_K.le_opNorm u.1
    have h2 := mul_le_mul_of_nonneg_right hK_le (norm_nonneg u.1)
    linarith
  let A : H₀ →L[ℝ] H₀ := ContinuousLinearMap.id ℝ H₀ - T₀
  have hA_symm : ∀ u v : H₀, ⟪u, A v⟫ = ⟪A u, v⟫ := fun u v => by
    change ⟪u, v - T₀ v⟫ = ⟪u - T₀ u, v⟫
    rw [inner_sub_right, inner_sub_left, hT₀_symm]
  have hD_dense : Dense (TothP3.densePolySubmodule μ_P : Set H₀) := TothP3.densePolySubmodule_dense hP_state
  have hD_spec : ∀ g ∈ TothP3.densePolySubmodule μ_P,
      ∃ w : ℝ → ℝ, (∀ s, 0 ≤ w s) ∧ IntegrableOn w (Set.Icc (0 : ℝ) 2) ∧
        ∀ n : ℕ, ⟪g, (T₀ ^ n) g⟫ = ∫ s in (0 : ℝ)..2, (1 - s) ^ n * w s :=
    fun g hg => TothP3.spectral_density_on_densePoly hUm hPm hu hlaw hp hP_prob T_K hT_ker hT_mean g hg
  have hA_spec : ∀ u : H₀, ∃ w : ℝ → ℝ, (∀ s, 0 ≤ w s) ∧ IntegrableOn w (Set.Icc (0 : ℝ) 2) ∧
      ∀ n : ℕ, ⟪u, (A ^ n) u⟫ = ∫ s in (0 : ℝ)..2, s ^ n * w s := fun u => by
    obtain ⟨w, hw_nn, hw_int, hmom⟩ :=
      TothP2.spectral_density_extend T₀ hT₀_symm (TothP3.densePolySubmodule μ_P) hD_dense hD_spec u
    exact ⟨w, hw_nn, hw_int, TothUnitaryModel.spec_one_sub_of_spec T₀ u w hw_nn hw_int hmom⟩
  obtain ⟨d, hd⟩ := TothUnitaryModel.exists_countable_dense_centered hP_state
  obtain ⟨cs, horth, htot⟩ := TothUnitaryModel.greedy_cyclic_decomposition A hA_symm hA_spec d hd
  let S : ℕ → Set ℝ := fun k => TothUnitaryModel.posSupp (cs k).w
  have hS_m : ∀ k, MeasurableSet (S k) := fun k => TothUnitaryModel.measurableSet_posSupp (cs k).hw_m
  let rep : ∀ (k : ℕ) (u : Lp ℝ 2 (volume.restrict (S k))), ℝ → ℝ := fun k u s =>
    if s ∈ S k then (Lp.aestronglyMeasurable u).mk (u : ℝ → ℝ) s else 0
  have hrep_m : ∀ (k : ℕ) (u : Lp ℝ 2 (volume.restrict (S k))), Measurable (rep k u) := fun k u =>
    Measurable.ite (hS_m k) (Lp.aestronglyMeasurable u).stronglyMeasurable_mk.measurable measurable_const
  have hrep_ae : ∀ (k : ℕ) (u : Lp ℝ 2 (volume.restrict (S k))), (u : ℝ → ℝ) =ᵐ[volume.restrict (S k)] rep k u := fun k u => by
    filter_upwards [(Lp.aestronglyMeasurable u).ae_eq_mk, ae_restrict_mem (hS_m k)] with s h1 hs
    simp [rep, hs, h1]
  have hrep_zero : ∀ (k : ℕ) (u : Lp ℝ 2 (volume.restrict (S k))) (s : ℝ), s ∉ S k → rep k u s = 0 := fun k u s hs => by simp [rep, hs]
  have hrep_sq_int : ∀ (k : ℕ) (ψ : Lp ℝ 2 (volume.restrict (S k))),
      ∫ s, (rep k ψ s) ^ 2 ∂TothUnitaryModel.lam2 = ‖ψ‖ ^ 2 := fun k ψ => by
    have h1 : ∫ s, (rep k ψ s) ^ 2 ∂TothUnitaryModel.lam2 = ∫ s in S k, (rep k ψ s) ^ 2 :=
      TothUnitaryModel.setIntegral_eq_of_subset_zero (hS_m k) measurableSet_Icc Set.inter_subset_left
        fun s _ hnot => by rw [hrep_zero k ψ s hnot]; ring
    have h2 : ∫ s in S k, (rep k ψ s) ^ 2 = ∫ s in S k, (ψ : ℝ → ℝ) s ^ 2 :=
      integral_congr_ae ((hrep_ae k ψ).symm.mono fun s hs => by dsimp only; rw [hs])
    rw [h1, h2, ← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (Eventually.of_forall fun s => by
      change (ψ : ℝ → ℝ) s ^ 2 = (ψ : ℝ → ℝ) s * (ψ : ℝ → ℝ) s; ring)
  have hrep_sq_lint : ∀ (k : ℕ) (ψ : Lp ℝ 2 (volume.restrict (S k))),
      ∫⁻ s, ENNReal.ofReal ((rep k ψ s) ^ 2) ∂TothUnitaryModel.lam2 = ENNReal.ofReal (‖ψ‖ ^ 2) := fun k ψ => by
    have hlin_eq : ∫⁻ s, ENNReal.ofReal ((rep k ψ s) ^ 2) ∂TothUnitaryModel.lam2 =
        ∫⁻ s in S k, ENNReal.ofReal ((rep k ψ s) ^ 2) := by
      change ∫⁻ s in Set.Icc (0 : ℝ) 2, ENNReal.ofReal ((rep k ψ s) ^ 2) = _
      rw [← lintegral_indicator measurableSet_Icc, ← lintegral_indicator (hS_m k)]
      refine lintegral_congr fun s => ?_
      by_cases hsp : s ∈ S k
      · rw [Set.indicator_of_mem hsp, Set.indicator_of_mem hsp.1]
      · rw [Set.indicator_of_notMem hsp]
        by_cases hI : s ∈ Set.Icc (0 : ℝ) 2
        · rw [Set.indicator_of_mem hI, hrep_zero k ψ s hsp]; simp
        · rw [Set.indicator_of_notMem hI]
    have hS : IntegrableOn (fun s => (rep k ψ s) ^ 2) (S k) :=
      ((Lp.memLp ψ).integrable_sq).congr ((hrep_ae k ψ).mono fun s hs => by dsimp only; rw [hs])
    rw [hlin_eq, ← ofReal_integral_eq_lintegral_ofReal hS (Eventually.of_forall fun _ => sq_nonneg _)]
    congr 1
    have h2 : ∫ s in S k, (rep k ψ s) ^ 2 = ∫ s in S k, (ψ : ℝ → ℝ) s ^ 2 :=
      integral_congr_ae ((hrep_ae k ψ).symm.mono fun s hs => by dsimp only; rw [hs])
    rw [h2, ← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (Eventually.of_forall fun s => by
      change (ψ : ℝ → ℝ) s ^ 2 = (ψ : ℝ → ℝ) s * (ψ : ℝ → ℝ) s; ring)
  let Fpow : ℕ → RefreshPath.Y → ℝ := fun j x => ∑' i : ℕ, x i * (x i) ^ (j + 1)
  have hFpow_m : ∀ j, Measurable (Fpow j) := fun j =>
    TothUnitaryModel.measurable_tsum_real fun i =>
      (measurable_pi_apply i).mul ((measurable_pi_apply i).pow_const (j + 1))
  have hFpow_bd : ∀ j x, RefreshPath.State x → 0 ≤ Fpow j x ∧ Fpow j x ≤ 1 := fun j x hx => by
    have heq : Fpow j x = TothP3.powSumY (j + 2) x := by
      dsimp only [Fpow, TothP3.powSumY]
      exact tsum_congr fun i => by ring
    rw [heq]; exact TothP3.powSumY_nonneg_le_one (by omega) (RefreshPath.state_mem hx)
  have hFpow_mem : ∀ j, MemLp (Fpow j) 2 μ_P := fun j =>
    MemLp.of_bound (hFpow_m j).aestronglyMeasurable 1 (hP_state.mono fun x hx => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hFpow_bd j x hx).1]; exact (hFpow_bd j x hx).2)
  let v : ℕ → H₀ := fun j => TothP3.centerLp μ_P ((hFpow_mem j).toLp (Fpow j))
  have hcorr : ∀ (i j : ℕ) (t : ℝ), 0 ≤ t →
      (∑' n : ℕ, (-t) ^ n / (n.factorial : ℝ) * ⟪v i, (A ^ n) (v j)⟫) =
        ∫ x in (0 : ℝ)..1, ∫ y in (max x (1 - x))..1,
          (x ^ (i + 1) - y ^ (i + 1)) * (x ^ (j + 1) - y ^ (j + 1)) * Real.exp (-2 * t * x * y) := by
    intro i j t ht
    rw [TothUnitaryModel.exp_neg_one_sub_tsum T₀ hT₀_norm t ht (v i) (v j)]
    have hadd := TothAddCorrProof.main_theorem Θ ν U P hUm hPm hu hlaw hp
      (fun x => x ^ (i + 1)) (fun x => x ^ (j + 1))
      (continuous_pow (i + 1)).continuousOn (continuous_pow (j + 1)).continuousOn
    rw [← (hadd.1 t ht)]
    set mi : ℝ := ∫ θ, Fpow i (P θ) ∂ν
    set mj : ℝ := ∫ θ, Fpow j (P θ) ∂ν
    have hm_eq : ∀ r : ℕ, ∫ x, Fpow r x ∂μ_P = ∫ θ, Fpow r (P θ) ∂ν := fun r =>
      integral_map hPm.aemeasurable (hFpow_m r).aestronglyMeasurable
    have hv_ae : ∀ r : ℕ, ((v r).1 : RefreshPath.Y → ℝ) =ᵐ[μ_P] fun x => Fpow r x - ∫ θ, Fpow r (P θ) ∂ν := by
      intro r
      have h1 := (hFpow_mem r).coeFn_toLp
      have hint_eq : ∫ x, ((hFpow_mem r).toLp (Fpow r) : RefreshPath.Y → ℝ) x ∂μ_P = ∫ θ, Fpow r (P θ) ∂ν := by
        rw [integral_congr_ae h1, hm_eq r]
      have hc_mem : MemLp (fun _ : RefreshPath.Y => ∫ x, ((hFpow_mem r).toLp (Fpow r) : RefreshPath.Y → ℝ) x ∂μ_P) 2 μ_P :=
        memLp_const _
      dsimp only [v, TothP3.centerLp]
      filter_upwards [Lp.coeFn_sub ((hFpow_mem r).toLp (Fpow r)) (hc_mem.toLp _), h1, hc_mem.coeFn_toLp] with x hx1 hx2 hx3
      rw [hx1, Pi.sub_apply, hx2, hx3, hint_eq]
    have hH_ae : ∀ᵐ x ∂μ_P,
        (Real.exp (-t) * ∑' k : ℕ, t ^ k / (k.factorial : ℝ) * (RefreshPath.kernel^[k] (Fpow j)) x) - mj =
        Real.exp (-t) * ∑' k : ℕ, t ^ k / (k.factorial : ℝ) * (RefreshPath.kernel^[k] (fun y => Fpow j y - mj)) x := by
      have hall := ae_all_iff.mpr fun k =>
        TothUnitaryModel.kernel_iterate_sub_const_ae hP_state hstat T_K hT_ker (hFpow_m j) (hFpow_mem j) mj k
      filter_upwards [hP_state, hall] with x hx hkx
      have hbd1 : ∀ k, |(RefreshPath.kernel^[k] (Fpow j)) x| ≤ 1 := fun k =>
        TothUnitaryModel.kernel_iterate_bound_state zero_le_one
          (fun y hy => by rw [abs_of_nonneg (hFpow_bd j y hy).1]; exact (hFpow_bd j y hy).2) k x hx
      have hs1 : Summable (fun k : ℕ => t ^ k / (k.factorial : ℝ) * (RefreshPath.kernel^[k] (Fpow j)) x) :=
        Summable.of_norm_bounded (g := fun k => t ^ k / (k.factorial : ℝ)) (Real.summable_pow_div_factorial t) fun k => by
          rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_of_nonneg ht,
            abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k.factorial : ℝ))]
          nlinarith [hbd1 k, show 0 ≤ t ^ k / (k.factorial : ℝ) by positivity]
      have hs2 : Summable (fun k : ℕ => t ^ k / (k.factorial : ℝ) * mj) :=
        (Real.summable_pow_div_factorial t).mul_right mj
      have heq_t : ∑' k : ℕ, t ^ k / (k.factorial : ℝ) * (RefreshPath.kernel^[k] (fun y => Fpow j y - mj)) x =
          (∑' k : ℕ, t ^ k / (k.factorial : ℝ) * (RefreshPath.kernel^[k] (Fpow j)) x) -
          (∑' k : ℕ, t ^ k / (k.factorial : ℝ) * mj) := by
        simp_rw [hkx, mul_sub]
        exact hs1.tsum_sub hs2
      have hexp_t : Real.exp (-t) * ∑' k : ℕ, t ^ k / (k.factorial : ℝ) * mj = mj := by
        rw [tsum_mul_right, show ∑' k : ℕ, t ^ k / (k.factorial : ℝ) = Real.exp t from
          by rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div], ← mul_assoc, ← Real.exp_add,
          neg_add_cancel, Real.exp_zero, one_mul]
      rw [heq_t, mul_sub, hexp_t]
    have hmap_cov :
        ∫ θ, (Fpow i (P θ) - mi) *
          ((Real.exp (-t) * ∑' k : ℕ, t ^ k / (k.factorial : ℝ) * (RefreshPath.kernel^[k] (Fpow j)) (P θ)) - mj) ∂ν =
        ∫ x, (Fpow i x - mi) *
          ((Real.exp (-t) * ∑' k : ℕ, t ^ k / (k.factorial : ℝ) * (RefreshPath.kernel^[k] (Fpow j)) x) - mj) ∂μ_P := by
      have hterm_aem' : AEStronglyMeasurable
          (fun x => (Fpow i x - mi) *
            ((Real.exp (-t) * ∑' k : ℕ, t ^ k / (k.factorial : ℝ) * (RefreshPath.kernel^[k] (Fpow j)) x) - mj)) μ_P := by
        have hker_aem : ∀ k : ℕ, AEStronglyMeasurable (RefreshPath.kernel^[k] (Fpow j)) μ_P := fun k => by
          have hpow := TothP3.T_K_pow_apply_ae hP_state hstat T_K hT_ker (hFpow_m j) (hFpow_mem j) k
          exact (Lp.aestronglyMeasurable ((T_K ^ k) ((hFpow_mem j).toLp (Fpow j)))).congr hpow
        have htsum_aem : AEStronglyMeasurable (fun x => ∑' k : ℕ, t ^ k / (k.factorial : ℝ) * (RefreshPath.kernel^[k] (Fpow j)) x) μ_P := by
          have hmk := fun k => (hker_aem k).stronglyMeasurable_mk.measurable
          have hae := ae_all_iff.mpr fun k => (hker_aem k).ae_eq_mk
          refine (TothUnitaryModel.measurable_tsum_real
            (a := fun k x => t ^ k / (k.factorial : ℝ) * (hker_aem k).mk (RefreshPath.kernel^[k] (Fpow j)) x)
            fun k => (measurable_const (a := t ^ k / (k.factorial : ℝ))).mul (hmk k)).aestronglyMeasurable.congr ?_
          filter_upwards [hae] with x hx
          exact tsum_congr fun k => by rw [hx k]
        exact ((hFpow_m i).sub measurable_const).aestronglyMeasurable.mul
          ((aestronglyMeasurable_const.mul htsum_aem).sub aestronglyMeasurable_const)
      exact (integral_map hPm.aemeasurable hterm_aem').symm
    change _ = ∫ θ, (Fpow i (P θ) - mi) *
      ((Real.exp (-t) * ∑' k : ℕ, t ^ k / (k.factorial : ℝ) * (RefreshPath.kernel^[k] (Fpow j)) (P θ)) - mj) ∂ν
    rw [hmap_cov, integral_congr_ae (hH_ae.mono fun x hx => by rw [hx])]
    have hpull : (fun x => (Fpow i x - mi) *
        (Real.exp (-t) * ∑' k : ℕ, t ^ k / (k.factorial : ℝ) * (RefreshPath.kernel^[k] (fun y => Fpow j y - mj)) x)) =
        fun x => Real.exp (-t) * ∑' k : ℕ,
          t ^ k / (k.factorial : ℝ) * ((Fpow i x - mi) * (RefreshPath.kernel^[k] (fun y => Fpow j y - mj)) x) := by
      funext x
      rw [← mul_assoc, mul_comm (Fpow i x - mi) (Real.exp (-t)), mul_assoc, ← tsum_mul_left]
      congr 1; refine tsum_congr fun k => by ring
    rw [hpull, integral_const_mul]
    congr 1
    have hterm_ae : ∀ k : ℕ, (fun x => (Fpow i x - mi) * (RefreshPath.kernel^[k] (fun y => Fpow j y - mj)) x) =ᵐ[μ_P]
        fun x => ((v i).1 : RefreshPath.Y → ℝ) x * (((T₀ ^ k) (v j)).1 : RefreshPath.Y → ℝ) x := by
      intro k
      have hpow := TothP3.T_K_pow_apply_ae hP_state hstat T_K hT_ker
        ((hFpow_m j).sub measurable_const) ((hFpow_mem j).sub (memLp_const mj)) k
      change ((T_K ^ k) (((hFpow_mem j).sub (memLp_const mj)).toLp (fun y => Fpow j y - mj)) : RefreshPath.Y → ℝ) =ᵐ[μ_P]
        RefreshPath.kernel^[k] (fun y => Fpow j y - mj) at hpow
      have hveq : (v j).1 = ((hFpow_mem j).sub (memLp_const mj)).toLp (fun y => Fpow j y - mj) :=
        Lp.ext ((hv_ae j).trans (MemLp.coeFn_toLp _).symm)
      have hval := TothP3.restrict_T_K_pow_val T_K hT_mean k (v j)
      filter_upwards [hv_ae i, hpow] with x h1 h2
      rw [h1, hval, hveq, h2]
    have hterm_aem : ∀ k : ℕ, AEStronglyMeasurable
        (fun x => t ^ k / (k.factorial : ℝ) * ((Fpow i x - mi) * (RefreshPath.kernel^[k] (fun y => Fpow j y - mj)) x)) μ_P :=
      fun k => (aestronglyMeasurable_const.mul ((Lp.aestronglyMeasurable (v i).1).mul
        (Lp.aestronglyMeasurable ((T₀ ^ k) (v j)).1))).congr ((hterm_ae k).symm.mono fun x hx => by
          dsimp only at hx
          change (t ^ k / (k.factorial : ℝ)) * (((v i).1 : RefreshPath.Y → ℝ) x * (((T₀ ^ k) (v j)).1 : RefreshPath.Y → ℝ) x) = _
          rw [hx])
    have hlint : (∑' k : ℕ, ∫⁻ x, ‖t ^ k / (k.factorial : ℝ) *
        ((Fpow i x - mi) * (RefreshPath.kernel^[k] (fun y => Fpow j y - mj)) x)‖ₑ ∂μ_P) ≠ ⊤ := by
      have hle : ∀ k : ℕ, ∫⁻ x, ‖t ^ k / (k.factorial : ℝ) *
          ((Fpow i x - mi) * (RefreshPath.kernel^[k] (fun y => Fpow j y - mj)) x)‖ₑ ∂μ_P ≤
          ENNReal.ofReal (t ^ k / (k.factorial : ℝ) * (‖v i‖ * ‖v j‖)) := fun k => by
        have hint_k : Integrable (fun x => ((v i).1 : RefreshPath.Y → ℝ) x * (((T₀ ^ k) (v j)).1 : RefreshPath.Y → ℝ) x) μ_P :=
          (Lp.memLp (v i).1).integrable_mul (Lp.memLp ((T₀ ^ k) (v j)).1)
        have hcs : ∫ x, |((v i).1 : RefreshPath.Y → ℝ) x * (((T₀ ^ k) (v j)).1 : RefreshPath.Y → ℝ) x| ∂μ_P ≤ ‖v i‖ * ‖v j‖ := by
          have h1 : ∫ x, |((v i).1 : RefreshPath.Y → ℝ) x * (((T₀ ^ k) (v j)).1 : RefreshPath.Y → ℝ) x| ∂μ_P ≤
              ‖(v i).1‖ * ‖((T₀ ^ k) (v j)).1‖ := by
            have hpt : ∀ x, |((v i).1 : RefreshPath.Y → ℝ) x * (((T₀ ^ k) (v j)).1 : RefreshPath.Y → ℝ) x| =
                |((v i).1 : RefreshPath.Y → ℝ) x| * |(((T₀ ^ k) (v j)).1 : RefreshPath.Y → ℝ) x| := fun _ => abs_mul _ _
            simp_rw [hpt]
            have ha := (Lp.memLp (v i).1).abs
            have hb := (Lp.memLp ((T₀ ^ k) (v j)).1).abs
            have hin : ⟪ha.toLp |((v i).1 : RefreshPath.Y → ℝ)|,
                hb.toLp |(((T₀ ^ k) (v j)).1 : RefreshPath.Y → ℝ)|⟫ =
                ∫ x, |((v i).1 : RefreshPath.Y → ℝ) x| * |(((T₀ ^ k) (v j)).1 : RefreshPath.Y → ℝ) x| ∂μ_P := by
              rw [L2.inner_def]
              refine integral_congr_ae ?_
              filter_upwards [ha.coeFn_toLp, hb.coeFn_toLp] with x hx1 hx2
              simp only [RCLike.inner_apply, conj_trivial]
              rw [hx1, hx2, Pi.abs_apply, Pi.abs_apply, mul_comm]
            rw [← hin]
            have hna : ‖ha.toLp |((v i).1 : RefreshPath.Y → ℝ)|‖ = ‖(v i).1‖ := by
              rw [Lp.norm_def, Lp.norm_def]
              congr 1
              rw [eLpNorm_congr_ae ha.coeFn_toLp]
              exact eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable (v i).1).norm
                (Lp.aestronglyMeasurable (v i).1)
                (Eventually.of_forall fun x => by simp [Pi.abs_apply])
            have hnb : ‖hb.toLp |(((T₀ ^ k) (v j)).1 : RefreshPath.Y → ℝ)|‖ = ‖((T₀ ^ k) (v j)).1‖ := by
              rw [Lp.norm_def, Lp.norm_def]
              congr 1
              rw [eLpNorm_congr_ae hb.coeFn_toLp]
              exact eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable ((T₀ ^ k) (v j)).1).norm
                (Lp.aestronglyMeasurable ((T₀ ^ k) (v j)).1)
                (Eventually.of_forall fun x => by simp [Pi.abs_apply])
            exact (real_inner_le_norm _ _).trans_eq (by rw [hna, hnb])
          have h2 : ‖((T₀ ^ k) (v j)).1‖ ≤ ‖v j‖ := by
            simpa using TothUnitaryModel.opNorm_pow_le T₀ zero_le_one hT₀_norm k (v j)
          exact h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
        have hcongr : ∫⁻ x, ‖t ^ k / (k.factorial : ℝ) * ((Fpow i x - mi) * (RefreshPath.kernel^[k] (fun y => Fpow j y - mj)) x)‖ₑ ∂μ_P =
            ∫⁻ x, ‖t ^ k / (k.factorial : ℝ) * (((v i).1 : RefreshPath.Y → ℝ) x * (((T₀ ^ k) (v j)).1 : RefreshPath.Y → ℝ) x)‖ₑ ∂μ_P :=
          lintegral_congr_ae ((hterm_ae k).mono fun x hx => by dsimp only at hx ⊢; rw [hx])
        rw [hcongr]
        calc ∫⁻ x, ‖t ^ k / (k.factorial : ℝ) * (((v i).1 : RefreshPath.Y → ℝ) x * (((T₀ ^ k) (v j)).1 : RefreshPath.Y → ℝ) x)‖ₑ ∂μ_P
            = ENNReal.ofReal (t ^ k / (k.factorial : ℝ)) *
                ∫⁻ x, ENNReal.ofReal |((v i).1 : RefreshPath.Y → ℝ) x * (((T₀ ^ k) (v j)).1 : RefreshPath.Y → ℝ) x| ∂μ_P := by
              rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
              refine lintegral_congr fun x => ?_
              rw [eNorm_mul, Real.eNorm_of_nonneg (by positivity), Real.eNorm_eq_ofReal_abs]
          _ = ENNReal.ofReal (t ^ k / (k.factorial : ℝ) *
                ∫ x, |((v i).1 : RefreshPath.Y → ℝ) x * (((T₀ ^ k) (v j)).1 : RefreshPath.Y → ℝ) x| ∂μ_P) := by
              rw [← ofReal_integral_eq_lintegral_ofReal hint_k.abs (Eventually.of_forall fun _ => abs_nonneg _),
                ENNReal.ofReal_mul (by positivity)]
          _ ≤ ENNReal.ofReal (t ^ k / (k.factorial : ℝ) * (‖v i‖ * ‖v j‖)) :=
              ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hcs (by positivity))
      refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hle)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
        ((Real.summable_pow_div_factorial t).mul_right _)]
      exact ENNReal.ofReal_ne_top
    rw [integral_tsum hterm_aem hlint]
    refine tsum_congr fun k => ?_
    rw [integral_const_mul, integral_congr_ae (hterm_ae k)]
    congr 1
    symm
    calc ∫ x, ((v i).1 : RefreshPath.Y → ℝ) x * (((T₀ ^ k) (v j)).1 : RefreshPath.Y → ℝ) x ∂μ_P
        = ∫ x, ⟪((v i).1 : RefreshPath.Y → ℝ) x, (((T₀ ^ k) (v j)).1 : RefreshPath.Y → ℝ) x⟫ ∂μ_P :=
          integral_congr_ae (Eventually.of_forall fun x => by
            change ((v i).1 : RefreshPath.Y → ℝ) x * (((T₀ ^ k) (v j)).1 : RefreshPath.Y → ℝ) x =
              (((T₀ ^ k) (v j)).1 : RefreshPath.Y → ℝ) x * ((v i).1 : RefreshPath.Y → ℝ) x
            exact mul_comm _ _)
      _ = ⟪(v i).1, ((T₀ ^ k) (v j)).1⟫ := (L2.inner_def (v i).1 ((T₀ ^ k) (v j)).1).symm
  have hgood_ae : ∀ᵐ s ∂TothUnitaryModel.lam2, s ∈ TothUnitaryModel.goodSet S := by
    have hinf := TothUnitaryModel.infinite_multiplicity_ae hA_symm cs horth htot v hcorr rep hrep_m hrep_ae hrep_zero
    filter_upwards [ae_restrict_mem measurableSet_Icc, hinf] with s hs hi
    exact TothUnitaryModel.mem_goodSet_iff.mpr ⟨hs, hi⟩
  let B := Module.Basis.ofVectorSpace ℝ H₀
  let β_rep : H₀ → ℝ → ℕ → ℝ := fun u s n =>
    if s ∈ TothUnitaryModel.goodSet S then rep (TothUnitaryModel.idxOf S s n) (cyclicProj (cs (TothUnitaryModel.idxOf S s n)) u) s else 0
  let L₀ : H₀ →ₗ[ℝ] (ℝ → ℕ → ℝ) := B.constr ℝ (fun b => β_rep (B b))
  have hL₀_meas : ∀ u : H₀, Measurable (fun z : ℝ × ℕ => L₀ u z.1 z.2) := by
    intro u
    have hrepr : u = (B.repr u).sum fun b c => c • B b := by
      have h0 := (B.linearCombination_repr u).symm
      rw [Finsupp.linearCombination_apply] at h0
      exact h0
    have heq : (fun z : ℝ × ℕ => L₀ u z.1 z.2) =
        fun z => (B.repr u).sum fun b c => c * β_rep (B b) z.1 z.2 := by
      funext z
      have h := congrFun (congrFun (congrArg L₀ hrepr) z.1) z.2
      rw [h, map_finsuppSum]
      simp only [Finsupp.sum, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, L₀, B.constr_basis]
    rw [heq]
    refine Finset.measurable_sum _ fun b _ => measurable_const.mul ?_
    exact TothUnitaryModel.measurable_reindex hS_m (fun k => rep k (cyclicProj (cs k) (B b))) (fun k => hrep_m k _)
  have hL₀_ae : ∀ (u : H₀) (n : ℕ), (fun s => L₀ u s n) =ᵐ[TothUnitaryModel.lam2] fun s => β_rep u s n := by
    have hrep_add : ∀ k u₁ u₂, (fun s => rep k (u₁ + u₂) s) =ᵐ[TothUnitaryModel.lam2]
        fun s => rep k u₁ s + rep k u₂ s := fun k u₁ u₂ => by
      have hae : (fun s => rep k (u₁ + u₂) s) =ᵐ[volume.restrict (S k)] fun s => rep k u₁ s + rep k u₂ s := by
        filter_upwards [hrep_ae k (u₁ + u₂), Lp.coeFn_add u₁ u₂, hrep_ae k u₁, hrep_ae k u₂] with s h1 h2 h3 h4
        rw [← h1, h2, Pi.add_apply, h3, h4]
      rw [Filter.EventuallyEq, ae_restrict_iff' (hS_m k)] at hae
      filter_upwards [ae_restrict_of_ae hae] with s hs
      by_cases hsp : s ∈ S k
      · exact hs hsp
      · simp [hrep_zero k _ s hsp]
    have hrep_smul : ∀ k (c : ℝ) u₁, (fun s => rep k (c • u₁) s) =ᵐ[TothUnitaryModel.lam2]
        fun s => c * rep k u₁ s := fun k c u₁ => by
      have hae : (fun s => rep k (c • u₁) s) =ᵐ[volume.restrict (S k)] fun s => c * rep k u₁ s := by
        filter_upwards [hrep_ae k (c • u₁), Lp.coeFn_smul c u₁, hrep_ae k u₁] with s h1 h2 h3
        rw [← h1, h2, Pi.smul_apply, smul_eq_mul, h3]
      rw [Filter.EventuallyEq, ae_restrict_iff' (hS_m k)] at hae
      filter_upwards [ae_restrict_of_ae hae] with s hs
      by_cases hsp : s ∈ S k
      · exact hs hsp
      · simp [hrep_zero k _ s hsp]
    have hβ_add : ∀ u₁ u₂ n, (fun s => β_rep (u₁ + u₂) s n) =ᵐ[TothUnitaryModel.lam2]
        fun s => β_rep u₁ s n + β_rep u₂ s n := fun u₁ u₂ n => by
      filter_upwards [ae_all_iff.mpr fun k => hrep_add k (cyclicProj (cs k) u₁) (cyclicProj (cs k) u₂)] with s hs
      dsimp only [β_rep]
      split_ifs with hg
      · rw [map_add]; exact hs (TothUnitaryModel.idxOf S s n)
      · simp
    have hβ_smul : ∀ (c : ℝ) u₁ n, (fun s => β_rep (c • u₁) s n) =ᵐ[TothUnitaryModel.lam2]
        fun s => c * β_rep u₁ s n := fun c u₁ n => by
      filter_upwards [ae_all_iff.mpr fun k => hrep_smul k c (cyclicProj (cs k) u₁)] with s hs
      dsimp only [β_rep]
      split_ifs with hg
      · rw [map_smul]; exact hs (TothUnitaryModel.idxOf S s n)
      · simp
    have hβ_zero : ∀ n, (fun s => β_rep 0 s n) =ᵐ[TothUnitaryModel.lam2] 0 := fun n => by
      have hz : ∀ k, (fun s => rep k 0 s) =ᵐ[TothUnitaryModel.lam2] 0 := fun k => by
        have hae := (hrep_ae k 0).symm.trans (Lp.coeFn_zero ℝ 2 (volume.restrict (S k)))
        rw [Filter.EventuallyEq, ae_restrict_iff' (hS_m k)] at hae
        filter_upwards [ae_restrict_of_ae hae] with s hs
        by_cases hsp : s ∈ S k
        · exact hs hsp
        · exact hrep_zero k 0 s hsp
      filter_upwards [ae_all_iff.mpr hz] with s hs
      dsimp only [β_rep]
      split_ifs with hg
      · rw [map_zero]; exact hs (TothUnitaryModel.idxOf S s n)
      · rfl
    intro u n
    have hrepr : u = (B.repr u).sum fun b c => c • B b := by
      have h0 := (B.linearCombination_repr u).symm
      rw [Finsupp.linearCombination_apply] at h0
      exact h0
    have hL_eq : (fun s => L₀ u s n) = fun s => (B.repr u).sum fun b c => c * β_rep (B b) s n := by
      funext s
      have h := congrFun (congrFun (congrArg L₀ hrepr) s) n
      rw [h, map_finsuppSum]
      simp only [Finsupp.sum, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, L₀, B.constr_basis]
    rw [hL_eq]
    have hfin : ∀ (t : Finset (Module.Basis.ofVectorSpaceIndex ℝ H₀))
        (f : Module.Basis.ofVectorSpaceIndex ℝ H₀ → ℝ),
        (fun s => ∑ b ∈ t, f b * β_rep (B b) s n) =ᵐ[TothUnitaryModel.lam2]
        fun s => β_rep (∑ b ∈ t, f b • B b) s n := by
      intro t f
      induction t using Finset.induction_on with
      | empty =>
        exact (hβ_zero n).symm.mono fun s hs => by simpa using hs
      | @insert b t hbt ih =>
        simp_rw [Finset.sum_insert hbt]
        exact ((hβ_smul (f b) (B b) n).symm.add ih).trans (hβ_add _ _ n).symm
    have hsum_eq : (B.repr u).support.sum (fun b => (B.repr u b) • B b) = u := by
      have h0 := B.linearCombination_repr u
      rw [Finsupp.linearCombination_apply] at h0
      exact h0
    have hfin' := hfin (B.repr u).support (B.repr u)
    simpa [Finsupp.sum, hsum_eq] using hfin'
  let M : Submodule ℝ (Y → ℝ) :=
    ⟨⟨⟨{f | AEStronglyMeasurable f μ_P ∧ (∫ x, f x ∂μ_P = 0) ∧ MemLp f 2 μ_P},
      fun {f g} hf hg => ⟨hf.1.add hg.1, by
        rw [show (f + g) = fun x => f x + g x from rfl,
          integral_add (hf.2.2.integrable one_le_two) (hg.2.2.integrable one_le_two), hf.2.1, hg.2.1, add_zero],
        hf.2.2.add hg.2.2⟩⟩,
      aestronglyMeasurable_const, integral_zero Y ℝ, MemLp.zero⟩,
      fun c {f} hf => ⟨hf.1.const_mul c, by
        rw [show (c • f) = fun x => c * f x from rfl, integral_const_mul, hf.2.1, mul_zero],
        hf.2.2.const_mul c⟩⟩
  let toH₀ : M →ₗ[ℝ] H₀ :=
    { toFun := fun f => ⟨f.2.2.2.toLp f.1,
        (integral_congr_ae f.2.2.2.coeFn_toLp).trans f.2.2.1⟩
      map_add' := fun f g => Subtype.ext (Lp.ext (by
        filter_upwards [(f + g).2.2.2.coeFn_toLp, Lp.coeFn_add (f.2.2.2.toLp f.1) (g.2.2.2.toLp g.1),
          f.2.2.2.coeFn_toLp, g.2.2.2.coeFn_toLp] with x h1 h2 h3 h4
        change ((f + g).2.2.2.toLp (f + g).1 : RefreshPath.Y → ℝ) x =
          ((f.2.2.2.toLp f.1 + g.2.2.2.toLp g.1 : Lp ℝ 2 μ_P) : RefreshPath.Y → ℝ) x
        rw [h1, h2, Pi.add_apply, h3, h4]; rfl))
      map_smul' := fun c f => Subtype.ext (Lp.ext (by
        filter_upwards [(c • f).2.2.2.coeFn_toLp, Lp.coeFn_smul c (f.2.2.2.toLp f.1),
          f.2.2.2.coeFn_toLp] with x h1 h2 h3
        change ((c • f).2.2.2.toLp (c • f).1 : RefreshPath.Y → ℝ) x =
          ((c • f.2.2.2.toLp f.1 : Lp ℝ 2 μ_P) : RefreshPath.Y → ℝ) x
        rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3]; rfl)) }
  obtain ⟨L, hL⟩ := TothUnitaryModel.exists_linear_extension_sub M (L₀.comp toH₀)
  refine ⟨L, ?_, ?_, ?_⟩
  · intro f g c s n
    exact ⟨congrFun (congrFun (L.map_add f g) s) n,
           congrFun (congrFun (L.map_smul c f) s) n⟩
  · intro f hfm hmean hsq
    have hf2 : MemLp f 2 μ_P :=
      (memLp_two_iff_integrable_sq hfm.aestronglyMeasurable).mpr
        ((integrable_map_measure (hfm.pow_const 2).aestronglyMeasurable hPm.aemeasurable).mpr hsq)
    have hf_mean : ∫ x, f x ∂μ_P = 0 :=
      (integral_map hPm.aemeasurable hfm.aestronglyMeasurable).trans hmean
    let fM : M := ⟨f, hfm.aestronglyMeasurable, hf_mean, hf2⟩
    let u : H₀ := toH₀ fM
    have hTf_eq : L f = L₀ u := hL fM
    refine ⟨by rw [hTf_eq]; exact hL₀_meas u, ?_⟩
    have hnorm_u := TothUnitaryModel.cyclic_bessel_and_parseval cs horth htot u
    have hterm_eq : ∀ k : ℕ, ∫ s, (rep k (cyclicProj (cs k) u) s) ^ 2 ∂TothUnitaryModel.lam2 =
        ‖cyclicProj (cs k) u‖ ^ 2 := fun k => hrep_sq_int k (cyclicProj (cs k) u)
    have hfin : (∑' k : ℕ, ∫⁻ s, ENNReal.ofReal ((rep k (cyclicProj (cs k) u) s) ^ 2) ∂TothUnitaryModel.lam2) ≠ ⊤ := by
      have htsum : (∑' k : ℕ, ∫⁻ s, ENNReal.ofReal ((rep k (cyclicProj (cs k) u) s) ^ 2) ∂TothUnitaryModel.lam2) =
          ∑' k : ℕ, ENNReal.ofReal (‖cyclicProj (cs k) u‖ ^ 2) :=
        tsum_congr fun k => hrep_sq_lint k (cyclicProj (cs k) u)
      rw [htsum, ← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hnorm_u.1]
      exact ENNReal.ofReal_ne_top
    obtain ⟨hII, hSumm, hEq⟩ := TothUnitaryModel.reindex_L2_norm_eq hS_m hgood_ae
      (fun k => rep k (cyclicProj (cs k) u)) (fun k => hrep_m k _) (fun k s hs => hrep_zero k _ s hs) hfin
    have hcongr_n : ∀ n : ℕ, ∫ s in (0 : ℝ)..2, (L f s n) ^ 2 = ∫ s in (0 : ℝ)..2, (β_rep u s n) ^ 2 := fun n => by
      rw [hTf_eq, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2),
        intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2),
        ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
      exact integral_congr_ae ((hL₀_ae u n).mono fun s hs => by dsimp only at hs ⊢; rw [hs])
    refine ⟨fun n => ?_, ?_, ?_, ?_⟩
    · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 2)]
      have h1 := (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 2)).mp (hII n)
      refine h1.congr_fun_ae ?_
      have h2 := (hL₀_ae u n).filter_mono (ae_mono (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl))
      exact h2.mono fun s hs => by
        have hs' : L₀ u s n = β_rep u s n := hs
        change β_rep u s n ^ 2 = L f s n ^ 2
        rw [hTf_eq, hs']
    · simp_rw [hcongr_n]; exact hSumm
    · simp_rw [hcongr_n]; rw [hEq]
      simp_rw [hterm_eq, hnorm_u.2.1]
      rw [← real_inner_self_eq_norm_sq]
      change ⟪u.1, u.1⟫ = _
      rw [L2.inner_def]
      have hinner_eq : ∫ x, ⟪(u.1 : RefreshPath.Y → ℝ) x, (u.1 : RefreshPath.Y → ℝ) x⟫ ∂μ_P =
          ∫ x, f x ^ 2 ∂μ_P :=
        integral_congr_ae (hf2.coeFn_toLp.mono fun x hx => by
          have hx' : (u.1 : RefreshPath.Y → ℝ) x = f x := hx
          change (u.1 : RefreshPath.Y → ℝ) x * (u.1 : RefreshPath.Y → ℝ) x = f x ^ 2
          rw [hx']; ring)
      rw [hinner_eq]
      exact integral_map hPm.aemeasurable (hfm.pow_const 2).aestronglyMeasurable
    · intro n
      have hKf_aem : AEStronglyMeasurable (K f) μ_P :=
        TothUnitaryModel.aestronglyMeasurable_kernel (hP_state.mono fun _ hx => RefreshPath.state_mem hx) hfm
      have hKf_props := TothP3.kernel_L2_props hP_state hstat hfm hf2
      have hKf_mean : ∫ x, K f x ∂μ_P = 0 := hKf_props.2.2.2.trans hf_mean
      have hKf_mem : MemLp (K f) 2 μ_P := hKf_props.2.1
      let gM : M := ⟨fun x => f x - K f x, hfm.aestronglyMeasurable.sub hKf_aem,
        by rw [integral_sub (hf2.integrable one_le_two) (hKf_mem.integrable one_le_two), hf_mean, hKf_mean, sub_zero],
        hf2.sub hKf_mem⟩
      have htoH₀_g : toH₀ gM = A u := by
        apply Subtype.ext; apply Lp.ext
        filter_upwards [gM.2.2.2.coeFn_toLp, Lp.coeFn_sub u.1 (T_K u.1), hf2.coeFn_toLp, hT_ker f hfm hf2] with x h1 h2 h3 h4
        change (gM.2.2.2.toLp gM.1 : RefreshPath.Y → ℝ) x = ((u.1 - T_K u.1 : Lp ℝ 2 μ_P) : RefreshPath.Y → ℝ) x
        have hu_val : u.1 = hf2.toLp f := rfl
        rw [h1, h2, Pi.sub_apply, hu_val, h3, h4]; rfl
      have hLg : L (fun x => f x - K f x) = L₀ (A u) := by
        change L gM.1 = L₀ (A u)
        rw [hL gM]; change L₀ (toH₀ gM) = L₀ (A u); rw [htoH₀_g]
      have hmul_ae : ∀ k : ℕ, (fun s => rep k (cyclicProj (cs k) (A u)) s) =ᵐ[TothUnitaryModel.lam2]
          fun s => s * rep k (cyclicProj (cs k) u) s := fun k => by
        let ψk : Lp ℝ 2 (volume.restrict (S k)) := cyclicProj (cs k) u
        let ψAk : Lp ℝ 2 (volume.restrict (S k)) := cyclicProj (cs k) (A u)
        have hψ_eq : ψAk = TothUnitaryModel.mulSLin (volume.restrict (S k))
            (TothUnitaryModel.restrict_posSupp_compl (cs k).hw_m) ψk :=
          TothUnitaryModel.cyclicProj_intertwine hA_symm (cs k) u
        have hS_ae : (fun s => rep k ψAk s) =ᵐ[volume.restrict (S k)] fun s => s * rep k ψk s := by
          filter_upwards [hrep_ae k ψAk, hrep_ae k ψk,
            TothUnitaryModel.mulSLin_coeFn (volume.restrict (S k))
              (TothUnitaryModel.restrict_posSupp_compl (cs k).hw_m) ψk] with s h1 h3 h2
          rw [← h1, hψ_eq, h2, h3]
        rw [Filter.EventuallyEq, ae_restrict_iff' (hS_m k)] at hS_ae
        filter_upwards [ae_restrict_of_ae hS_ae] with s hs
        by_cases hsp : s ∈ S k
        · exact hs hsp
        · change rep k ψAk s = s * rep k ψk s
          rw [hrep_zero k ψAk s hsp, hrep_zero k ψk s hsp, mul_zero]
      filter_upwards [hL₀_ae (A u) n, hL₀_ae u n, ae_all_iff.mpr hmul_ae, hgood_ae] with s h1 h2 h3 hg
      rw [hLg, hTf_eq, h1, h2]
      dsimp only [β_rep]
      simp only [hg, ↓reduceIte]
      exact h3 (TothUnitaryModel.idxOf S s n)
  · intro h hh_m hh_II hh_sum
    let g : ℕ → ℝ → ℝ := fun k s =>
      if s ∈ TothUnitaryModel.goodSet S ∩ S k then h s (Nat.count (fun j => s ∈ S j) k) else 0
    have hg_m : ∀ k, Measurable (g k) := fun k => TothUnitaryModel.measurable_reindex_inv hS_m hh_m k
    have hfin_h : (∑' n : ℕ, ∫⁻ s, ENNReal.ofReal ((h s n) ^ 2) ∂TothUnitaryModel.lam2) ≠ ⊤ := by
      have hEq : ∀ n : ℕ, ∫⁻ s, ENNReal.ofReal ((h s n) ^ 2) ∂TothUnitaryModel.lam2 =
          ENNReal.ofReal (∫ s in (0 : ℝ)..2, (h s n) ^ 2) := fun n => by
        have hint : Integrable (fun s => (h s n) ^ 2) TothUnitaryModel.lam2 := by
          have := (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 2)).mp (hh_II n)
          exact this.congr_set_ae Ioc_ae_eq_Icc.symm
        rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => sq_nonneg _),
          intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2), integral_Icc_eq_integral_Ioc]
      simp_rw [hEq]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => intervalIntegral.integral_nonneg (by norm_num) fun _ _ => sq_nonneg _) hh_sum]
      exact ENNReal.ofReal_ne_top
    have htonelli : (∑' k : ℕ, ∫⁻ s, ENNReal.ofReal ((g k s) ^ 2) ∂TothUnitaryModel.lam2) =
        ∑' n : ℕ, ∫⁻ s, ENNReal.ofReal ((h s n) ^ 2) ∂TothUnitaryModel.lam2 := by
      rw [← lintegral_tsum (f := fun k s => ENNReal.ofReal ((g k s) ^ 2))
            (fun k => (ENNReal.measurable_ofReal.comp ((hg_m k).pow_const 2)).aemeasurable),
        ← lintegral_tsum (f := fun n s => ENNReal.ofReal ((h s n) ^ 2))
            (fun n => (ENNReal.measurable_ofReal.comp ((hh_m.comp (measurable_id.prodMk measurable_const)).pow_const 2)).aemeasurable)]
      refine lintegral_congr_ae (hgood_ae.mono fun s hs => ?_)
      exact TothUnitaryModel.reindex_inv_tsum_sq_eq hs h
    have hgk_mem : ∀ k : ℕ, MemLp (g k) 2 (volume.restrict (S k)) := fun k => by
      refine (memLp_two_iff_integrable_sq (hg_m k).aestronglyMeasurable).mpr ?_
      refine ⟨((hg_m k).pow_const 2).aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      have hlt : ∫⁻ s, ENNReal.ofReal ((g k s) ^ 2) ∂TothUnitaryModel.lam2 < ⊤ :=
        lt_of_le_of_lt (le_tsum (f := fun k => ∫⁻ s, ENNReal.ofReal ((g k s) ^ 2) ∂TothUnitaryModel.lam2) k)
          (lt_top_iff_ne_top.mpr (htonelli.symm ▸ hfin_h))
      have hsub : S k ⊆ Set.Icc (0 : ℝ) 2 := Set.inter_subset_left
      refine lt_of_le_of_lt ?_ hlt
      calc ∫⁻ s, ‖(g k s) ^ 2‖ₑ ∂(volume.restrict (S k))
          = ∫⁻ s, ENNReal.ofReal ((g k s) ^ 2) ∂(volume.restrict (S k)) :=
            lintegral_congr fun _ => Real.eNorm_of_nonneg (sq_nonneg _)
        _ ≤ ∫⁻ s, ENNReal.ofReal ((g k s) ^ 2) ∂TothUnitaryModel.lam2 :=
            lintegral_mono' (Measure.restrict_mono hsub le_rfl) le_rfl
    have hg_sum : Summable (fun k : ℕ => ‖(hgk_mem k).toLp (g k)‖ ^ 2) := by
      have hle : ∀ k : ℕ, ‖(hgk_mem k).toLp (g k)‖ ^ 2 = (∫⁻ s, ENNReal.ofReal ((g k s) ^ 2) ∂TothUnitaryModel.lam2).toReal := fun k => by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        have hsq_eq : ∫ s in S k, ((hgk_mem k).toLp (g k) : ℝ → ℝ) s * ((hgk_mem k).toLp (g k) : ℝ → ℝ) s =
            ∫ s in S k, (g k s) ^ 2 :=
          integral_congr_ae ((hgk_mem k).coeFn_toLp.mono fun s hs => by dsimp only; rw [hs, sq])
        rw [show (∫ s in S k, ⟪((hgk_mem k).toLp (g k) : ℝ → ℝ) s, ((hgk_mem k).toLp (g k) : ℝ → ℝ) s⟫) =
            ∫ s in S k, ((hgk_mem k).toLp (g k) : ℝ → ℝ) s * ((hgk_mem k).toLp (g k) : ℝ → ℝ) s from
            integral_congr_ae (Eventually.of_forall fun _ => rfl),
          hsq_eq]
        have heq_s : ∫ s in S k, (g k s) ^ 2 = ∫ s, (g k s) ^ 2 ∂TothUnitaryModel.lam2 :=
          (TothUnitaryModel.setIntegral_eq_of_subset_zero (hS_m k) measurableSet_Icc Set.inter_subset_left
            fun s _ hnot => by simp [g, hnot]).symm
        rw [heq_s, integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _)
          ((hg_m k).pow_const 2).aestronglyMeasurable]
      simp_rw [hle]
      exact ENNReal.summable_toReal (htonelli.symm ▸ hfin_h)
    obtain ⟨u, hu⟩ := TothUnitaryModel.cyclic_surj cs horth (fun k => (hgk_mem k).toLp (g k)) hg_sum
    let f : Y → ℝ := (Lp.aestronglyMeasurable u.1).mk (u.1 : Y → ℝ)
    have hfm : Measurable f := (Lp.aestronglyMeasurable u.1).stronglyMeasurable_mk.measurable
    have hf_ae : (u.1 : Y → ℝ) =ᵐ[μ_P] f := (Lp.aestronglyMeasurable u.1).ae_eq_mk
    have hf2 : MemLp f 2 μ_P := (Lp.memLp u.1).ae_eq hf_ae
    have hf_mean : ∫ x, f x ∂μ_P = 0 := (integral_congr_ae hf_ae.symm).trans u.2
    have hsq : Integrable (fun θ => f (P θ) ^ 2) ν :=
      (integrable_map_measure (hfm.pow_const 2).aestronglyMeasurable hPm.aemeasurable).mp hf2.integrable_sq
    refine ⟨f, hfm, (integral_map hPm.aemeasurable hfm.aestronglyMeasurable).symm.trans hf_mean, hsq, fun n => ?_⟩
    let fM : M := ⟨f, hfm.aestronglyMeasurable, hf_mean, hf2⟩
    have hto : toH₀ fM = u := Subtype.ext (Lp.ext (hf2.coeFn_toLp.trans hf_ae.symm))
    have hLf : L f = L₀ u := by
      change L fM.1 = L₀ u; rw [hL fM]; change L₀ (toH₀ fM) = L₀ u; rw [hto]
    have hrep_g : ∀ k : ℕ, (fun s => rep k (cyclicProj (cs k) u) s) =ᵐ[TothUnitaryModel.lam2] g k := fun k => by
      let ψk : Lp ℝ 2 (volume.restrict (S k)) := cyclicProj (cs k) u
      have hS_ae : (fun s => rep k ψk s) =ᵐ[volume.restrict (S k)] g k := by
        have hψ : ψk = (hgk_mem k).toLp (g k) := hu k
        rw [hψ]
        exact (hrep_ae k ((hgk_mem k).toLp (g k))).symm.trans (hgk_mem k).coeFn_toLp
      rw [Filter.EventuallyEq, ae_restrict_iff' (hS_m k)] at hS_ae
      filter_upwards [ae_restrict_of_ae hS_ae] with s hs
      by_cases hsp : s ∈ S k
      · exact hs hsp
      · change rep k ψk s = g k s
        rw [hrep_zero k ψk s hsp]; simp [g, hsp]
    filter_upwards [hL₀_ae u n, ae_all_iff.mpr hrep_g, hgood_ae] with s h1 h2 hg
    rw [hLf, h1]
    dsimp only [β_rep]
    simp only [hg, ↓reduceIte]
    rw [h2 (TothUnitaryModel.idxOf S s n)]
    have hinf := (TothUnitaryModel.mem_goodSet_iff.mp hg).2
    have hmem := (TothUnitaryModel.idxOf_bijective hinf).1 n
    have hcnt : Nat.count (fun k => s ∈ S k) (TothUnitaryModel.idxOf S s n) = n := by
      unfold TothUnitaryModel.idxOf
      exact Nat.count_nth_of_infinite hinf n
    simp [g, hg, hmem, hcnt]
