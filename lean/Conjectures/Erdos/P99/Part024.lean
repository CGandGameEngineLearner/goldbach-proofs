import Mathlib
import Conjectures.Erdos.P99.Part001
import Conjectures.Erdos.P99.Part008
import Conjectures.Erdos.P99.Part020
import Conjectures.Erdos.P99.Part021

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

section -- E99Hoop.Dens.Densities
open MeasureTheory Metric Set Filter Topology
namespace E99Hoop.Dens
variable {G : Set Pl} {m : Measure Pl}
lemma IsTest.memLp {φ : Pl → ℝ} (h : IsTest G φ) (p : ENNReal) [IsFiniteMeasure m] : MemLp φ p m :=
  h.cont.memLp_of_hasCompactSupport h.compact
lemma IsTest.zero : IsTest G (fun _ => 0) :=
  ⟨contDiff_const, HasCompactSupport.zero, by simp [tsupport]⟩
lemma IsTest.add {φ ψ : Pl → ℝ} (h : IsTest G φ) (h' : IsTest G ψ) : IsTest G (φ + ψ) :=
  ⟨h.smooth.add h'.smooth, h.compact.add h'.compact, (tsupport_add φ ψ).trans (union_subset h.supp h'.supp)⟩
lemma IsTest.smul {φ : Pl → ℝ} (c : ℝ) (h : IsTest G φ) : IsTest G (c • φ) :=
  ⟨h.smooth.const_smul c, h.compact.smul_left, (closure_mono (Function.support_const_smul_subset c φ)).trans h.supp⟩
def testSpace (G : Set Pl) : Submodule ℝ (Pl → ℝ) :=
  { carrier := {φ | IsTest G φ}, add_mem' := IsTest.add,
    zero_mem' := IsTest.zero, smul_mem' := fun c _ h => IsTest.smul c h }
lemma exists_density [IsFiniteMeasure m] (T : testSpace G →ₗ[ℝ] ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hT : ∀ φ : testSpace G, |T φ| ≤ K * ∫ x, |φ.1 x| ∂m) :
    ∃ g : Pl → ℝ, Measurable g ∧ MemLp g 2 m ∧ ∀ φ : testSpace G, T φ = ∫ x, φ.1 x * g x ∂m := by
  let J : testSpace G →ₗ[ℝ] Lp ℝ 2 m :=
    { toFun := fun φ => (φ.2.memLp 2).toLp φ.1
      map_add' := fun φ ψ => MemLp.toLp_add (φ.2.memLp 2) (ψ.2.memLp 2)
      map_smul' := fun c φ => MemLp.toLp_const_smul c (φ.2.memLp 2) }
  have hJ : ∀ φ : testSpace G, J φ = (φ.2.memLp 2).toLp φ.1 := fun _ => rfl
  let one : Lp ℝ 2 m := (memLp_const (1 : ℝ)).toLp fun _ => (1 : ℝ)
  have hbound : ∀ φ : testSpace G, |T φ| ≤ K * (‖one‖ * ‖J φ‖) := by
    intro φ
    refine (hT φ).trans (mul_le_mul_of_nonneg_left ?_ hK)
    have ha : MemLp (fun x => |φ.1 x|) 2 m := (φ.2.memLp 2).norm
    have h1 : inner ℝ one (ha.toLp _) = ∫ x, |φ.1 x| ∂m := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(memLp_const (1 : ℝ)).coeFn_toLp (p := 2) (μ := m), ha.coeFn_toLp] with x h2 h3
      rw [h2, h3]
      simp
    have h2 : ‖ha.toLp _‖ = ‖J φ‖ := by
      rw [hJ, Lp.norm_toLp, Lp.norm_toLp]
      congr 1
      exact eLpNorm_norm φ.1 (φ.2.memLp (m := m) 2).aestronglyMeasurable
    rw [← h1, ← h2]
    exact real_inner_le_norm _ _
  have hker : LinearMap.ker J ≤ LinearMap.ker T := by
    intro φ hφ
    rw [LinearMap.mem_ker] at hφ ⊢
    have := hbound φ
    rw [hφ, norm_zero, mul_zero, mul_zero] at this
    exact abs_nonpos_iff.1 this
  let f : LinearMap.range J →ₗ[ℝ] ℝ := ((LinearMap.ker J).liftQ T hker).comp J.quotKerEquivRange.symm.toLinearMap
  have hf : ∀ φ, f ⟨J φ, LinearMap.mem_range_self J φ⟩ = T φ := by
    intro φ
    simp only [f, LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [LinearMap.quotKerEquivRange_symm_apply_image]
    rfl
  let q : Seminorm ℝ (Lp ℝ 2 m) := (K * ‖one‖).toNNReal • normSeminorm ℝ (Lp ℝ 2 m)
  have hq : ∀ x, q x = K * ‖one‖ * ‖x‖ := fun x => by
    change ((K * ‖one‖).toNNReal : ℝ) * ‖x‖ = _
    rw [Real.coe_toNNReal _ (by positivity)]
  have hqc : Continuous q := by
    have : (q : Lp ℝ 2 m → ℝ) = fun x => K * ‖one‖ * ‖x‖ := funext hq
    rw [this]
    exact continuous_const.mul continuous_norm
  obtain ⟨F, hF, -⟩ := Module.Dual.exists_continuous_extension_of_le_seminorm (LinearMap.range J) f hqc (by
    rintro ⟨_, φ, rfl⟩
    rw [hf, hq, Real.norm_eq_abs, mul_assoc]
    exact hbound φ)
  let g₀ : Lp ℝ 2 m := (InnerProductSpace.toDual ℝ _).symm F
  have hg₀ : MemLp g₀ 2 m := Lp.memLp g₀
  refine ⟨hg₀.aestronglyMeasurable.mk _, hg₀.aestronglyMeasurable.stronglyMeasurable_mk.measurable, hg₀.ae_eq hg₀.aestronglyMeasurable.ae_eq_mk, fun φ => ?_⟩
  have h1 : F (J φ) = T φ := (hF ⟨J φ, LinearMap.mem_range_self J φ⟩).trans (hf φ)
  have h2 : inner ℝ g₀ (J φ) = F (J φ) := InnerProductSpace.toDual_symm_apply
  rw [← h1, ← h2, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(φ.2.memLp (m := m) 2).coeFn_toLp, hg₀.aestronglyMeasurable.ae_eq_mk] with x h3 h4
  rw [hJ, h3, ← h4]
  simp
lemma exists_bumps (hG : IsOpen G) {x : Pl} {r : ℝ} (hr : 0 < r) (h : closedBall x r ⊆ G) :
    ∃ φ : ℕ → Pl → ℝ, (∀ n, IsTest G (φ n)) ∧ (∀ n z, 0 ≤ φ n z) ∧ (∀ n z, φ n z ≤ 1) ∧
      ∀ z, Tendsto (fun n => φ n z) atTop (𝓝 (ind (closedBall x r) z)) := by
  obtain ⟨δ, hδ, hδG⟩ := (isCompact_closedBall x r).exists_cthickening_subset_open hG h
  have hd : ∀ n : ℕ, 0 < δ / ((n : ℝ) + 1) := fun n => by positivity
  let b : ℕ → ContDiffBump x := fun n => ⟨r, r + δ / ((n : ℝ) + 1), hr, by have := hd n; linarith⟩
  refine ⟨fun n => b n, fun n => ⟨(b n).contDiff, (b n).hasCompactSupport, ?_⟩, fun n z => (b n).nonneg, fun n z => (b n).le_one,
    fun z => ?_⟩
  · rw [(b n).tsupport_eq]
    refine Subset.trans ?_ hδG
    intro z hz
    have h1 : δ / ((n : ℝ) + 1) ≤ δ := div_le_self hδ.le (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
                                                             linarith)
    have h2 : dist z x ≤ r + δ / ((n : ℝ) + 1) := mem_closedBall.1 hz
    rw [cthickening_closedBall hδ.le hr.le]
    exact mem_closedBall.2 (by linarith)
  · by_cases hz : z ∈ closedBall x r
    · rw [ind_of_mem hz]
      exact tendsto_const_nhds.congr fun n => ((b n).one_of_mem_closedBall hz).symm
    · rw [ind_of_notMem hz]
      have h1 : r < dist z x := by simpa using hz
      have h2 : Tendsto (fun n : ℕ => r + δ / ((n : ℝ) + 1)) atTop (𝓝 (r + 0)) := by
        refine Tendsto.const_add _ ?_
        have h3 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul δ
        rw [mul_zero] at h3
        exact h3.congr fun n => (div_eq_mul_one_div _ _).symm
      rw [add_zero] at h2
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [h2.eventually_lt_const h1] with n hn
      exact ((b n).zero_of_le_dist hn.le).symm
lemma tendsto_bumps {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {x : Pl} {r : ℝ} {φ : ℕ → Pl → ℝ}
    (h1 : ∀ n, IsTest G (φ n)) (h2 : ∀ n z, 0 ≤ φ n z) (h3 : ∀ n z, φ n z ≤ 1)
    (h4 : ∀ z, Tendsto (fun n => φ n z) atTop (𝓝 (ind (closedBall x r) z))) {f : Pl → F} {μ : Measure Pl} (hf : Integrable f μ) :
    Tendsto (fun n => ∫ z, φ n z • f z ∂μ) atTop (𝓝 (∫ z in closedBall x r, f z ∂μ)) := by
  rw [← integral_indicator isClosed_closedBall.measurableSet]
  refine tendsto_integral_of_dominated_convergence (fun z => ‖f z‖) (fun n => (h1 n).cont.aestronglyMeasurable.smul hf.1)
    hf.norm (fun n => ae_of_all _ fun z => ?_) (ae_of_all _ fun z => ?_)
  · rw [norm_smul, Real.norm_of_nonneg (h2 n z)]
    exact mul_le_of_le_one_left (norm_nonneg _) (h3 n z)
  · have h5 : (closedBall x r).indicator f z = ind (closedBall x r) z • f z := by
      by_cases hz : z ∈ closedBall x r
      · rw [indicator_of_mem hz, ind_of_mem hz, one_smul]
      · rw [indicator_of_notMem hz, ind_of_notMem hz, zero_smul]
    rw [h5]
    exact (h4 z).smul_const _
universe u
structure IsDensity {ι : Type u} (G : Set Pl) (m : Measure Pl) (E : ι → Set Pl) (C₁ : ℝ) (g : ι → Pl → Pl) : Prop where
  meas : ∀ i, Measurable (g i)
  int : ∀ i, Integrable (g i) m
  flux : ∀ i φ v, IsTest G φ → ∫ z in E i, fderiv ℝ φ z v = ∫ z, φ z * inner ℝ v (g i z) ∂m
  bound : ∀ᵐ x ∂m, ∀ I : Finset ι, ∑ i ∈ I, ‖g i x‖ ≤ C₁ * ind (thin m)ᶜ x
  sum_zero : ∀ᵐ x ∂m, HasSum (fun i => g i x) 0
lemma exists_vector_density [IsFiniteMeasure m] {A : Set Pl} {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ v : Pl, ‖v‖ ≤ 1 → ∀ φ, IsTest G φ → |∫ z in A, fderiv ℝ φ z v| ≤ K * ∫ x, |φ x| ∂m) :
    ∃ g : Pl → Pl, Measurable g ∧ Integrable g m ∧
      ∀ φ v, IsTest G φ → ∫ z in A, fderiv ℝ φ z v = ∫ z, φ z * inner ℝ v (g z) ∂m := by
  let T : Pl → testSpace G →ₗ[ℝ] ℝ := fun v =>
    { toFun := fun φ => ∫ z in A, fderiv ℝ φ.1 z v
      map_add' := fun φ ψ => by
        rw [← integral_add (φ.2.integrable_fderiv_apply v).integrableOn (ψ.2.integrable_fderiv_apply v).integrableOn]
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        change fderiv ℝ (φ.1 + ψ.1) z v = _
        rw [fderiv_add (φ.2.diff z) (ψ.2.diff z)]
        rfl
      map_smul' := fun c φ => by
        rw [RingHom.id_apply, ← integral_smul]
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        change fderiv ℝ (c • φ.1) z v = _
        rw [fderiv_const_smul (φ.2.diff z)]
        rfl }
  have hex : ∀ k : Fin 2, ∃ g : Pl → ℝ, Measurable g ∧ MemLp g 2 m ∧
      ∀ φ : testSpace G, T (EuclideanSpace.single k 1) φ = ∫ x, φ.1 x * g x ∂m := fun k =>
    exists_density _ hK fun φ => h _ (by simp) φ.1 φ.2
  choose g hgm hg2 hg using hex
  have hgi : ∀ k, Integrable (g k) m := fun k => (hg2 k).integrable (by norm_num)
  refine ⟨fun x => WithLp.toLp 2 fun k => g k x, ?_, ?_, ?_⟩
  · exact (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 hgm)
  · have : (fun x => (WithLp.toLp 2 fun k => g k x : Pl)) =
        fun x => g 0 x • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + g 1 x • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      ext x k
      fin_cases k <;> simp
    rw [this]
    exact ((hgi 0).smul_const _).add ((hgi 1).smul_const _)
  · intro φ v hφ
    have hv : v = v 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + v 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      ext k
      fin_cases k <;> simp
    have h0 := hg 0 ⟨φ, hφ⟩
    have h1 := hg 1 ⟨φ, hφ⟩
    have hi : ∀ k, Integrable (fun x => φ x * g k x) m := fun k => (hφ.memLp 2).integrable_mul (hg2 k)
    calc ∫ z in A, fderiv ℝ φ z v
        = ∫ z in A, (v 0 * fderiv ℝ φ z (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
            v 1 * fderiv ℝ φ z (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) := by
          refine integral_congr_ae (ae_of_all _ fun z => ?_)
          conv_lhs => rw [hv]
          simp only [map_add, map_smul, smul_eq_mul]
      _ = v 0 * ∫ x, φ x * g 0 x ∂m + v 1 * ∫ x, φ x * g 1 x ∂m := by
          rw [integral_add ((hφ.integrable_fderiv_apply _).const_mul _).integrableOn
            ((hφ.integrable_fderiv_apply _).const_mul _).integrableOn, integral_const_mul, integral_const_mul]
          exact congrArg₂ _ (congrArg _ h0) (congrArg _ h1)
      _ = ∫ z, φ z * inner ℝ v (WithLp.toLp 2 fun k => g k z : Pl) ∂m := by
          rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((hi 0).const_mul _) ((hi 1).const_mul _)]
          refine integral_congr_ae (ae_of_all _ fun z => ?_)
          simp only [PiLp.inner_apply, Fin.sum_univ_two]
          simp
          ring
theorem exists_densities (C : ℝ) (hC : 0 ≤ C) : ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ {ι : Type u} [Countable ι] {G : Set Pl} {m : Measure Pl}
    [IsFiniteMeasure m] {E : ι → Set Pl}, IsOpen G → IsPartition G E → Iso G m E C →
    ∃ g : ι → Pl → Pl, IsDensity G m E C₁ g := by
  obtain ⟨C₁, hC₁, hflux⟩ := flux_bound.{u} C hC
  refine ⟨C₁, hC₁, ?_⟩
  intro ι _ G m _ E hG hE hiso
  have hflux' := hflux hG hE hiso
  have hthin := measurableSet_thin m
  have hone : ∀ i, ∀ v : Pl, ‖v‖ ≤ 1 → ∀ φ, IsTest G φ → |∫ z in E i, fderiv ℝ φ z v| ≤ C₁ * ∫ x, |φ x| ∂m := by
    intro i v hv φ hφ
    have h1 := hflux' {i} (fun _ => v) (fun _ => hv) φ hφ
    rw [Finset.sum_singleton] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (setIntegral_le_integral (hφ.integrable m).abs (ae_of_all _ fun _ => abs_nonneg _)) hC₁)
  choose g₀ hg₀m hg₀i hg₀ using fun i => exists_vector_density hC₁ (hone i)
  let g : ι → Pl → Pl := fun i => G.indicator (g₀ i)
  have hgm : ∀ i, Measurable (g i) := fun i => (hg₀m i).indicator hG.measurableSet
  have hgi : ∀ i, Integrable (g i) m := fun i => (hg₀i i).indicator hG.measurableSet
  have hg : ∀ i φ v, IsTest G φ → ∫ z in E i, fderiv ℝ φ z v = ∫ z, φ z * inner ℝ v (g i z) ∂m := by
    intro i φ v hφ
    rw [hg₀ i φ v hφ]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    by_cases hz : z ∈ G
    · simp only [g, indicator_of_mem hz]
    · simp only [hφ.eq_zero hz, zero_mul]
  have hii : ∀ i (v : Pl), Integrable (fun z => inner ℝ v (g i z)) m := fun i v => (hgi i).const_inner v
  have hdisk : ∀ (I : Finset ι) (v : ι → Pl), (∀ i, ‖v i‖ ≤ 1) → ∀ x r, 0 < r → closedBall x r ⊆ G →
      ∑ i ∈ I, inner ℝ (v i) (∫ z in closedBall x r, g i z ∂m) ≤ C₁ * ∫ z in closedBall x r, ind (thin m)ᶜ z ∂m := by
    intro I v hv x r hr hxr
    obtain ⟨φ, h1, h2, h3, h4⟩ := exists_bumps hG hr hxr
    have hindi : Integrable (ind (thin m)ᶜ) m :=
      (integrable_const (1 : ℝ)).mono' (measurable_ind hthin.compl).aestronglyMeasurable
        (ae_of_all _ fun z => by rw [Real.norm_of_nonneg (ind_nonneg _ _)]; exact ind_le_one _ _)
    have hL : Tendsto (fun n => ∑ i ∈ I, ∫ z, φ n z • inner ℝ (v i) (g i z) ∂m) atTop
        (𝓝 (∑ i ∈ I, ∫ z in closedBall x r, inner ℝ (v i) (g i z) ∂m)) :=
      tendsto_finsetSum _ fun i _ => tendsto_bumps h1 h2 h3 h4 (hii i (v i))
    have hR := (tendsto_bumps h1 h2 h3 h4 hindi).const_mul C₁
    have hsum : ∑ i ∈ I, inner ℝ (v i) (∫ z in closedBall x r, g i z ∂m) =
        ∑ i ∈ I, ∫ z in closedBall x r, inner ℝ (v i) (g i z) ∂m :=
      Finset.sum_congr rfl fun i _ => (integral_inner (hgi i).integrableOn (v i)).symm
    rw [hsum]
    refine le_of_tendsto_of_tendsto' hL hR fun n => ?_
    have h5 := (le_abs_self _).trans (hflux' I v hv (φ n) (h1 n))
    have h6 : ∑ i ∈ I, ∫ z, φ n z • inner ℝ (v i) (g i z) ∂m = ∑ i ∈ I, ∫ z in E i, fderiv ℝ (φ n) z (v i) :=
      Finset.sum_congr rfl fun i _ => (hg i (φ n) (v i) (h1 n)).symm
    rw [h6]
    refine h5.trans (le_of_eq ?_)
    rw [← integral_indicator hthin.compl]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    by_cases hz : z ∈ (thin m)ᶜ
    · simp only [indicator_of_mem hz, ind_of_mem hz, abs_of_nonneg (h2 n z), smul_eq_mul, mul_one]
    · simp only [indicator_of_notMem hz, ind_of_notMem hz, smul_zero]
  have hbound : ∀ᵐ x ∂m, ∀ I : Finset ι, ∑ i ∈ I, ‖g i x‖ ≤ C₁ * ind (thin m)ᶜ x := by
    have hindi : Integrable (ind (thin m)ᶜ) m :=
      (integrable_const (1 : ℝ)).mono' (measurable_ind hthin.compl).aestronglyMeasurable
        (ae_of_all _ fun z => by rw [Real.norm_of_nonneg (ind_nonneg _ _)]; exact ind_le_one _ _)
    have hL1 : ∀ᵐ x ∂m, ∀ i, Tendsto (fun a => ⨍ y in a, g i y ∂m) ((Besicovitch.vitaliFamily m).filterAt x) (𝓝 (g i x)) :=
      ae_all_iff.2 fun i => (Besicovitch.vitaliFamily m).ae_tendsto_average (hgi i).locallyIntegrable
    have hL2 := (Besicovitch.vitaliFamily m).ae_tendsto_average hindi.locallyIntegrable
    filter_upwards [hL1, hL2] with x hx1 hx2 I
    by_cases hxG : x ∈ G
    · obtain ⟨ε, hε, hεG⟩ := Metric.isOpen_iff.1 hG x hxG
      have hB := Besicovitch.tendsto_filterAt m x
      let v : ι → Pl := fun i => ‖g i x‖⁻¹ • g i x
      have hv : ∀ i, ‖v i‖ ≤ 1 := fun i => by
        simp only [v, norm_smul, norm_inv, norm_norm]
        exact inv_mul_le_one
      have hvg : ∀ i, inner ℝ (v i) (g i x) = ‖g i x‖ := fun i => by
        simp only [v, real_inner_smul_left, real_inner_self_eq_norm_sq]
        by_cases h0 : ‖g i x‖ = 0
        · simp [h0]
        · field_simp
      have h1 : Tendsto (fun r => ∑ i ∈ I, inner ℝ (v i) (⨍ y in closedBall x r, g i y ∂m)) (𝓝[>] 0)
          (𝓝 (∑ i ∈ I, inner ℝ (v i) (g i x))) :=
        tendsto_finsetSum _ fun i _ => tendsto_const_nhds.inner ((hx1 i).comp hB)
      have h2 : Tendsto (fun r => C₁ * ⨍ y in closedBall x r, ind (thin m)ᶜ y ∂m) (𝓝[>] 0) (𝓝 (C₁ * ind (thin m)ᶜ x)) :=
        (hx2.comp hB).const_mul C₁
      have h3 : ∑ i ∈ I, ‖g i x‖ = ∑ i ∈ I, inner ℝ (v i) (g i x) := Finset.sum_congr rfl fun i _ => (hvg i).symm
      rw [h3]
      refine le_of_tendsto_of_tendsto h1 h2 ?_
      filter_upwards [Ioo_mem_nhdsGT hε] with r hr
      have h4 := hdisk I v hv x r hr.1 ((closedBall_subset_ball hr.2).trans hεG)
      simp only [setAverage_eq, inner_smul_right, smul_eq_mul]
      rw [← Finset.mul_sum, mul_left_comm]
      exact mul_le_mul_of_nonneg_left h4 (by positivity)
    · have h0 : ∀ i, g i x = 0 := fun i => indicator_of_notMem hxG _
      simp only [h0, norm_zero, Finset.sum_const_zero]
      exact mul_nonneg hC₁ (ind_nonneg _ _)
  have hbound1 : ∀ᵐ x ∂m, ∀ I : Finset ι, ∑ i ∈ I, ‖g i x‖ ≤ C₁ := by
    filter_upwards [hbound] with x hx I
    exact (hx I).trans (mul_le_of_le_one_right hC₁ (ind_le_one _ _))
  have hsummable : ∀ᵐ x ∂m, Summable fun i => g i x := by
    filter_upwards [hbound1] with x hx
    exact (summable_of_sum_le (fun i => norm_nonneg _) hx).of_norm
  let h : Pl → Pl := fun x => ∑' i, g i x
  have hpart : ∀ᵐ x ∂m, Tendsto (fun I : Finset ι => ∑ i ∈ I, g i x) atTop (𝓝 (h x)) := by
    filter_upwards [hsummable] with x hx
    exact hx.hasSum
  have hnorm : ∀ᵐ x ∂m, ∀ I : Finset ι, ‖∑ i ∈ I, g i x‖ ≤ C₁ := by
    filter_upwards [hbound1] with x hx I
    exact (norm_sum_le _ _).trans (hx I)
  have hhm : AEStronglyMeasurable h m :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun I : Finset ι => (Finset.measurable_sum I fun i _ => hgm i).aestronglyMeasurable) hpart
  have hhi : Integrable h m := by
    refine (integrable_const C₁).mono' hhm ?_
    filter_upwards [hpart, hnorm] with x h1 h2
    exact le_of_tendsto h1.norm (Eventually.of_forall h2)
  have hzero : ∀ᵐ x ∂m, h x = 0 := by
    have h1 : ∀ φ : Pl → ℝ, IsTest G φ → ∀ v : Pl, ∫ z, φ z * inner ℝ v (h z) ∂m = 0 := by
      intro φ hφ v
      have h2 : Tendsto (fun I : Finset ι => ∫ z, φ z * inner ℝ v (∑ i ∈ I, g i z) ∂m) atTop
          (𝓝 (∫ z, φ z * inner ℝ v (h z) ∂m)) := by
        refine tendsto_integral_filter_of_dominated_convergence (fun z => |φ z| * (‖v‖ * C₁)) ?_ ?_ ?_ ?_
        · exact Eventually.of_forall fun I => hφ.cont.aestronglyMeasurable.mul
            ((continuous_const.inner continuous_id).measurable.comp
              (Finset.measurable_sum I fun i _ => hgm i)).aestronglyMeasurable
        · refine Eventually.of_forall fun I => ?_
          filter_upwards [hnorm] with z hz
          rw [norm_mul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hz I) (norm_nonneg _))) (abs_nonneg _)
        · exact (hφ.integrable m).abs.mul_const _
        · filter_upwards [hpart] with z hz
          exact (tendsto_const_nhds.inner hz).const_mul _
      have h3 : ∀ I : Finset ι, ∫ z, φ z * inner ℝ v (∑ i ∈ I, g i z) ∂m = ∑ i ∈ I, ∫ z in E i, fderiv ℝ φ z v := by
        intro I
        simp only [inner_sum, Finset.mul_sum]
        rw [integral_finsetSum]
        · exact Finset.sum_congr rfl fun i _ => (hg i φ v hφ).symm
        · intro i _
          obtain ⟨M, hM⟩ := hφ.compact.exists_bound_of_continuous hφ.cont
          exact (hii i v).bdd_mul hφ.cont.aestronglyMeasurable (ae_of_all _ hM)
      have h4 : HasSum (fun i => ∫ z in E i, fderiv ℝ φ z v) (∫ z in ⋃ i, E i, fderiv ℝ φ z v) :=
        hasSum_integral_iUnion hE.meas hE.disj (hφ.integrable_fderiv_apply v).integrableOn
      have h5 : ∫ z in ⋃ i, E i, fderiv ℝ φ z v = 0 := by
        rw [← integral_fderiv_eq_zero hφ v, ← integral_indicator (MeasurableSet.iUnion hE.meas)]
        refine integral_congr_ae ?_
        have h6 : ∀ᵐ z ∂(volume : Measure Pl), z ∉ G \ ⋃ i, E i := measure_eq_zero_iff_ae_notMem.1 hE.cover
        filter_upwards [h6] with z hz
        by_cases hzE : z ∈ ⋃ i, E i
        · rw [indicator_of_mem hzE]
        · rw [indicator_of_notMem hzE, hφ.fderiv_eq_zero fun hzG => hz ⟨hzG, hzE⟩]
          rfl
      simp_rw [h3] at h2
      rw [h5] at h4
      exact tendsto_nhds_unique h2 h4
    have h7 : ∀ᵐ x ∂m, x ∈ G → h x = 0 := by
      refine IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hG (hhi.locallyIntegrable.locallyIntegrableOn _) ?_
      intro φ hφs hφc hφG
      have hφ : IsTest G φ := ⟨hφs.of_le (by exact_mod_cast le_top), hφc, hφG⟩
      obtain ⟨M, hM⟩ := hφ.compact.exists_bound_of_continuous hφ.cont
      have hi : Integrable (fun z => φ z • h z) m := hhi.bdd_smul M hφ.cont.aestronglyMeasurable (ae_of_all _ hM)
      refine ext_inner_left ℝ fun v => ?_
      rw [inner_zero_right, ← integral_inner hi v, ← h1 φ hφ v]
      exact integral_congr_ae (ae_of_all _ fun z => real_inner_smul_right _ _ _)
    filter_upwards [h7] with x hx
    by_cases hxG : x ∈ G
    · exact hx hxG
    · have h0 : ∀ i, g i x = 0 := fun i => indicator_of_notMem hxG _
      simp only [h, h0, tsum_zero]
  refine ⟨g, hgm, hgi, hg, hbound, ?_⟩
  filter_upwards [hsummable, hzero] with x h1 h2
  rw [← h2]
  exact h1.hasSum
end E99Hoop.Dens
end

section -- E99Hoop.Dens.Translate
open MeasureTheory Metric Set Filter Topology
open scoped Manifold ContDiff
namespace E99Hoop.Dens
variable {G : Set Pl} {m : Measure Pl}
def HasFlux (G : Set Pl) (m : Measure Pl) (A : Set Pl) (g : Pl → Pl) : Prop :=
  ∀ φ v, IsTest G φ → ∫ z in A, fderiv ℝ φ z v = ∫ z, φ z * inner ℝ v (g z) ∂m
lemma exists_test_one {K U : Set Pl} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ φ : Pl → ℝ, IsTest U φ ∧ (∀ z, 0 ≤ φ z) ∧ (∀ z, φ z ≤ 1) ∧ ∀ z ∈ K, φ z = 1 := by
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open hU hKU
  obtain ⟨f, hf0, hf1, hf⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := (1 : ℕ∞)) 𝓘(ℝ, Pl)
    (isOpen_thickening (δ := δ) (E := K)).isClosed_compl hK.isClosed
    (disjoint_compl_left_iff_subset.2 (self_subset_thickening hδ K))
  have hs : tsupport f ⊆ cthickening δ K := by
    refine closure_minimal (fun z hz => ?_) isClosed_cthickening
    by_contra h
    exact hz (hf0 fun h' => h (thickening_subset_cthickening _ _ h'))
  refine ⟨f, ⟨f.contMDiff.contDiff, ?_, hs.trans hδU⟩, fun z => (hf z).1, fun z => (hf z).2, fun z hz => hf1 hz⟩
  exact hK.cthickening.of_isClosed_subset (isClosed_tsupport f) hs
lemma translate_test [IsFiniteMeasure m] {A W : Set Pl} {g : Pl → Pl} (hgi : Integrable g m) (hg : HasFlux G m A g)
    (hW : IsOpen W) (hWc : Convex ℝ W) (hWG : W ⊆ G) {v c : Pl} (hvc : inner ℝ v c ≤ 0)
    {φ : Pl → ℝ} (h0 : ∀ z, 0 ≤ φ z) (h1 : ∀ z, φ z ≤ 1) (hφ : IsTest {z | z ∈ W ∧ z + v ∈ W} φ) :
    (∫ z in A, φ z) - ∫ z in A, φ (z - v) ≤ ‖v‖ * ∫ z in W, ‖g z - c‖ ∂m := by
  have hφu : IsTest univ φ := hφ.mono (subset_univ _)
  have hl : ∀ s : ℝ, HasDerivAt (fun s : ℝ => -(s • v)) (-v) s := fun s => by
    have h := ((hasDerivAt_id s).smul_const v).neg
    rw [one_smul] at h
    exact h
  have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => shiftInt A φ (-(s • v))) (shiftInt A (fderiv ℝ φ) (-(s • v)) (-v)) s := fun s => by
    have h2 := hasFDerivAt_shiftInt A hφu (-(s • v))
    exact HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => -(s • v)) s h2 (hl s)
  obtain ⟨s, hs, hslope⟩ := exists_hasDerivAt_eq_slope _ _ zero_lt_one
    (continuous_iff_continuousAt.2 fun s => (hd s).continuousAt).continuousOn (fun s _ => hd s)
  let φs : Pl → ℝ := fun z => φ (z + -(s • v))
  have hφs : IsTest W φs := by
    have hh : IsCompact ((fun z => z + s • v) '' tsupport φ) := hφ.compact.isCompact.image (continuous_id.add continuous_const)
    have hsub : tsupport φs ⊆ (fun z => z + s • v) '' tsupport φ := by
      refine closure_minimal (fun z hz => ⟨z + -(s • v), subset_tsupport _ hz, by simp⟩) hh.isClosed
    refine ⟨hφ.smooth.comp (contDiff_id.add contDiff_const), hh.of_isClosed_subset (isClosed_tsupport _) hsub, hsub.trans ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have h3 := hφ.supp hz
    have h4 : z + s • v = (1 - s) • z + s • (z + v) := by
      rw [smul_add, sub_smul, one_smul]
      abel
    change z + s • v ∈ W
    rw [h4]
    exact hWc h3.1 h3.2 (by linarith [hs.2]) hs.1.le (by ring)
  have hder : ∀ z, fderiv ℝ φs z v = fderiv ℝ φ (z + -(s • v)) v := fun z => by
    simp only [φs]
    rw [fderiv_comp_add_right]
  have hflux : shiftInt A (fderiv ℝ φ) (-(s • v)) v = ∫ z, φs z * inner ℝ v (g z) ∂m := by
    rw [shiftInt_apply A hφu, ← hg φs v (hφs.mono hWG)]
    exact integral_congr_ae (ae_of_all _ fun z => (hder z).symm)
  have hle : ∫ z, φs z * inner ℝ v (g z) ∂m ≤ ‖v‖ * ∫ z in W, ‖g z - c‖ ∂m := by
    have hgc : Integrable (fun z => ‖g z - c‖) m := (hgi.sub (integrable_const c)).norm
    rw [← integral_indicator hW.measurableSet, ← integral_const_mul]
    refine integral_mono ?_ ((hgc.indicator hW.measurableSet).const_mul _) fun z => ?_
    · obtain ⟨M, hM⟩ := hφs.compact.exists_bound_of_continuous hφs.cont
      exact (hgi.const_inner v).bdd_mul hφs.cont.aestronglyMeasurable (ae_of_all _ hM)
    · by_cases hz : z ∈ W
      · simp only [indicator_of_mem hz]
        have h5 : inner ℝ v (g z) ≤ ‖v‖ * ‖g z - c‖ := by
          have h6 := real_inner_le_norm v (g z - c)
          rw [inner_sub_right] at h6
          linarith
        have h7 : 0 ≤ ‖v‖ * ‖g z - c‖ := by positivity
        have h8 : φs z ≤ 1 := h1 _
        have h9 : 0 ≤ φs z := h0 _
        calc φs z * inner ℝ v (g z) ≤ φs z * (‖v‖ * ‖g z - c‖) := mul_le_mul_of_nonneg_left h5 h9
          _ ≤ ‖v‖ * ‖g z - c‖ := mul_le_of_le_one_left h7 h8
      · simp only [indicator_of_notMem hz, mul_zero, hφs.eq_zero hz, zero_mul, le_refl]
  have e0 : shiftInt A φ (-((0 : ℝ) • v)) = ∫ z in A, φ z := by simp [shiftInt]
  have e1 : shiftInt A φ (-((1 : ℝ) • v)) = ∫ z in A, φ (z - v) := by simp [shiftInt, sub_eq_add_neg]
  rw [map_neg, hflux, e0, e1, sub_zero, div_one] at hslope
  linarith
theorem translate_le [IsFiniteMeasure m] {A W : Set Pl} (hA : MeasurableSet A) {g : Pl → Pl} (hgi : Integrable g m)
    (hg : HasFlux G m A g) (hW : IsOpen W) (hWc : Convex ℝ W) (hWb : Bornology.IsBounded W) (hWG : W ⊆ G) {v c : Pl}
    (hvc : inner ℝ v c ≤ 0) :
    volume.real {z | (z ∈ W ∧ z + v ∈ W) ∧ z ∈ A ∧ z + v ∉ A} ≤ ‖v‖ * ∫ z in W, ‖g z - c‖ ∂m := by
  set U : Set Pl := {z | z ∈ W ∧ z + v ∈ W} with hU
  set S : Set Pl := {z | (z ∈ W ∧ z + v ∈ W) ∧ z ∈ A ∧ z + v ∉ A} with hS
  have hc : Continuous fun z : Pl => z + v := continuous_id.add continuous_const
  have hUo : IsOpen U := hW.inter (hW.preimage hc)
  have hSm : MeasurableSet S := hUo.measurableSet.inter (hA.inter (hc.measurable hA.compl))
  have hWfin : volume W < ⊤ := hWb.measure_lt_top
  have hSfin : volume S ≠ ⊤ := ((measure_mono fun z (hz : z ∈ S) => hz.1.1).trans_lt hWfin).ne
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hε2 : ENNReal.ofReal (ε / 2) ≠ 0 := by simpa using hε
  obtain ⟨K, hKS, hK, hKv⟩ := hSm.exists_isCompact_sdiff_lt hSfin hε2
  obtain ⟨V, hKV, hVo, hVv⟩ := hK.exists_isOpen_lt_add (μ := (volume : Measure Pl)) hε2
  obtain ⟨φ, hφ, h0, h1, hφK⟩ := exists_test_one hK (hUo.inter hVo) (subset_inter (hKS.trans fun z hz => hz.1) hKV)
  have hφU : IsTest U φ := hφ.mono inter_subset_left
  have hmain := translate_test hgi hg hW hWc hWG hvc h0 h1 hφU
  have hKfin : volume K ≠ ⊤ := hK.measure_lt_top.ne
  have hVfin : volume V ≠ ⊤ := (hVv.trans (ENNReal.add_lt_top.2 ⟨hK.measure_lt_top, ENNReal.ofReal_lt_top⟩)).ne
  have hVK : volume.real (V \ K) ≤ ε / 2 := by
    rw [measureReal_sdiff hKV hK.measurableSet hVfin]
    have h2 : volume.real V ≤ volume.real K + ε / 2 := by
      have h3 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hKfin, ENNReal.ofReal_ne_top⟩) hVv.le
      rwa [ENNReal.toReal_add hKfin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by linarith)] at h3
    linarith
  have hSK : volume.real S ≤ volume.real K + ε / 2 := by
    have h2 : volume.real (S \ K) ≤ ε / 2 := by
      have h3 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hKv.le
      rwa [ENNReal.toReal_ofReal (by linarith)] at h3
    rw [measureReal_sdiff hKS hK.measurableSet hSfin] at h2
    linarith
  have e1 : ∫ z in A, φ z = ∫ y, ind A y * φ y := by
    have := shiftInt_eq_integral_indicator hA φ 0
    simpa [shiftInt, ind] using this
  have e2 : ∫ z in A, φ (z - v) = ∫ y, ind A (y + v) * φ y := by
    have := shiftInt_eq_integral_indicator hA φ (-v)
    simpa [shiftInt, ind, sub_eq_add_neg] using this
  have hi : ∀ w : Pl, Integrable (fun y => ind A (y + w) * φ y) := fun w =>
    (hφ.integrable volume).bdd_mul (c := 1)
      ((measurable_ind hA).comp (continuous_id.add continuous_const).measurable).aestronglyMeasurable
      (ae_of_all _ fun y => by
        change ‖ind A (y + w)‖ ≤ 1
        rw [Real.norm_of_nonneg (ind_nonneg _ _)]
        exact ind_le_one _ _)
  have hi0 : Integrable (fun y => ind A y * φ y) := by simpa using hi 0
  have hVKm : MeasurableSet (V \ K) := hVo.measurableSet.diff hK.measurableSet
  have hiK : Integrable (ind K) := (integrable_indicator_iff hK.measurableSet).2 (integrableOn_const hKfin)
  have hiV : Integrable (ind (V \ K)) :=
    (integrable_indicator_iff hVKm).2 (integrableOn_const ((measure_mono sdiff_subset).trans_lt hVfin.lt_top).ne)
  have hv : ∀ B : Set Pl, MeasurableSet B → ∫ y, ind B y = volume.real B := fun B hB => by
    change ∫ y, B.indicator (fun _ => (1 : ℝ)) y = _
    rw [integral_indicator hB, setIntegral_const, smul_eq_mul, mul_one]
  have hlow : volume.real K - volume.real (V \ K) ≤ (∫ z in A, φ z) - ∫ z in A, φ (z - v) := by
    rw [e1, e2, ← integral_sub hi0 (hi v), ← hv K hK.measurableSet, ← hv _ hVKm, ← integral_sub hiK hiV]
    refine integral_mono (hiK.sub hiV) (hi0.sub (hi v)) fun y => ?_
    simp only
    have a0 := ind_nonneg A y
    have a1 := ind_le_one A (y + v)
    have a2 := ind_nonneg A (y + v)
    by_cases hyK : y ∈ K
    · have hyS := hKS hyK
      rw [ind_of_mem hyK, ind_of_notMem (fun h : y ∈ V \ K => h.2 hyK), ind_of_mem hyS.2.1, ind_of_notMem hyS.2.2, hφK y hyK]
      norm_num
    · by_cases hyV : y ∈ V
      · rw [ind_of_notMem hyK, ind_of_mem (show y ∈ V \ K from ⟨hyV, hyK⟩)]
        nlinarith [h0 y, h1 y, mul_nonneg a0 (h0 y), mul_le_mul a1 (h1 y) (h0 y) zero_le_one]
      · rw [ind_of_notMem hyK, ind_of_notMem (fun h : y ∈ V \ K => hyV h.1), hφ.eq_zero fun h => hyV h.2]
        norm_num
  linarith
theorem double_count {A F : Set Pl} (hA : MeasurableSet A) (hF : MeasurableSet F) (hAfin : volume A ≠ ⊤) {K D : ℝ}
    (hD : 0 ≤ D) (h1 : ∀ v a, a ∈ A → a + v ∈ F → ‖v‖ ≤ D) (h2 : ∀ v, ‖v‖ ≤ D → volume.real {a | a ∈ A ∧ a + v ∈ F} ≤ K) :
    volume.real A * volume.real F ≤ K * (Real.pi * D ^ 2) := by
  have hK : 0 ≤ K := measureReal_nonneg.trans (h2 0 (by simpa using hD))
  have hm : Measurable fun p : Pl × Pl => p.1 + p.2 := (continuous_fst.add continuous_snd).measurable
  have hS : MeasurableSet {p : Pl × Pl | p.1 ∈ A ∧ p.1 + p.2 ∈ F} := (measurable_fst hA).inter (hm hF)
  have e1 : (volume.prod volume) {p : Pl × Pl | p.1 ∈ A ∧ p.1 + p.2 ∈ F} = volume A * volume F := by
    rw [Measure.prod_apply hS]
    have h3 : ∀ a : Pl, volume (Prod.mk a ⁻¹' {p : Pl × Pl | p.1 ∈ A ∧ p.1 + p.2 ∈ F}) = A.indicator (fun _ => volume F) a := by
      intro a
      by_cases ha : a ∈ A
      · rw [indicator_of_mem ha]
        have : Prod.mk a ⁻¹' {p : Pl × Pl | p.1 ∈ A ∧ p.1 + p.2 ∈ F} = (fun v => a + v) ⁻¹' F := by
          ext v
          simp [ha]
        rw [this, measure_preimage_add]
      · rw [indicator_of_notMem ha]
        have : Prod.mk a ⁻¹' {p : Pl × Pl | p.1 ∈ A ∧ p.1 + p.2 ∈ F} = ∅ := by
          ext v
          simp [ha]
        rw [this, measure_empty]
    simp_rw [h3]
    rw [lintegral_indicator hA, setLIntegral_const, mul_comm]
  have e2 : (volume.prod volume) {p : Pl × Pl | p.1 ∈ A ∧ p.1 + p.2 ∈ F} ≤
      ENNReal.ofReal K * volume (closedBall (0 : Pl) D) := by
    rw [Measure.prod_apply_symm hS]
    calc ∫⁻ v, volume ((fun a => (a, v)) ⁻¹' {p : Pl × Pl | p.1 ∈ A ∧ p.1 + p.2 ∈ F})
        ≤ ∫⁻ v, (closedBall (0 : Pl) D).indicator (fun _ => ENNReal.ofReal K) v := by
          refine lintegral_mono fun v => ?_
          by_cases hv : v ∈ closedBall (0 : Pl) D
          · rw [indicator_of_mem hv]
            have hfin : volume {a | a ∈ A ∧ a + v ∈ F} ≠ ⊤ := ((measure_mono fun a (ha : a ∈ {a | a ∈ A ∧ a + v ∈ F}) => ha.1).trans_lt hAfin.lt_top).ne
            change volume {a | a ∈ A ∧ a + v ∈ F} ≤ _
            rw [← ofReal_measureReal hfin]
            exact ENNReal.ofReal_le_ofReal (h2 v (by simpa using hv))
          · rw [indicator_of_notMem hv]
            have : (fun a => (a, v)) ⁻¹' {p : Pl × Pl | p.1 ∈ A ∧ p.1 + p.2 ∈ F} = ∅ := by
              ext a
              simp only [mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
              exact fun ha haF => hv (by simpa using h1 v a ha haF)
            rw [this, measure_empty]
      _ = _ := by rw [lintegral_indicator isClosed_closedBall.measurableSet, setLIntegral_const]
  rw [e1] at e2
  have h4 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_closedBall_lt_top.ne) e2
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hK] at h4
  have h5 := volume_real_closedBall (0 : Pl) hD
  rw [measureReal_def] at h5
  rwa [h5] at h4
end E99Hoop.Dens
end

section -- E99Hoop.Delaunay.Exist
open scoped EuclideanGeometry
open Real Set
namespace E99Hoop
noncomputable section
theorem dense_ori_ne {p q : R2d} (h : p ≠ q) : Dense {z | ori p q z ≠ 0} := by
  rw [dense_iff_inter_open]
  rintro U hU ⟨z, hz⟩
  by_cases h0 : ori p q z = 0
  · obtain ⟨η, hη, hm⟩ := exists_move hU hz (J (q - p))
    refine ⟨z + η • J (q - p), hm η (by rw [abs_of_pos hη]), ?_⟩
    rw [mem_ofPred_eq, ori_add_smul, h0, zero_add]
    exact (mul_pos hη (cross_sub_J_pos h)).ne'
  · exact ⟨z, hz, h0⟩
theorem exists_gen (Y : Finset R2d) {U : Set R2d} (hU : IsOpen U) (hne : U.Nonempty) : ∃ z ∈ U, Gen Y z := by
  classical
  have h1 : Dense (⋂ p ∈ (Y : Set R2d), ({p}ᶜ : Set R2d)) :=
    dense_biInter_of_isOpen (fun p _ => isOpen_compl_singleton) Y.countable_toSet (fun p _ => dense_compl_singleton p)
  have h2 : Dense (⋂ t ∈ {t : R2d × R2d | t ∈ Y ×ˢ Y ∧ t.1 ≠ t.2}, {z | ori t.1 t.2 z ≠ 0}) := by
    refine dense_biInter_of_isOpen (fun t _ => ?_) ?_ (fun t ht => dense_ori_ne ht.2)
    · exact isOpen_ne_fun (continuous_ori _ _) continuous_const
    · exact ((Y ×ˢ Y).countable_toSet).mono fun t ht => Finset.mem_coe.2 ht.1
  have ho : IsOpen (⋂ p ∈ (Y : Set R2d), ({p}ᶜ : Set R2d)) :=
    Y.finite_toSet.isOpen_biInter fun p _ => isOpen_compl_singleton
  obtain ⟨z, hz1, hz2⟩ := dense_iff_inter_open.1 h1 U hU hne
  obtain ⟨w, ⟨hw1, hw2⟩, hw3⟩ := dense_iff_inter_open.1 h2 _ (hU.inter ho) ⟨z, hz1, hz2⟩
  simp only [mem_iInter] at hw2 hw3
  refine ⟨w, hw1, fun hwY => hw2 w (Finset.mem_coe.2 hwY) rfl, fun p hp q hq hpq => ?_⟩
  exact hw3 (p, q) ⟨Finset.mem_product.2 ⟨hp, hq⟩, hpq⟩
theorem exists_isDelaunay_extending {Y : Finset R2d} (hY : (interior (convexHull ℝ (Y : Set R2d))).Nonempty)
    {𝒯₀ : Finset (Finset R2d)} (h0 : ∀ T ∈ 𝒯₀, DTri Y T)
    (hd0 : ∀ S ∈ 𝒯₀, ∀ T ∈ 𝒯₀, S ≠ T → Disjoint (interior (convexHull ℝ (S : Set R2d))) (interior (convexHull ℝ (T : Set R2d)))) :
    ∃ 𝒯, 𝒯₀ ⊆ 𝒯 ∧ IsDelaunay Y 𝒯 := by
  classical
  set 𝒞 := Y.powerset.powerset.filter fun 𝒯 => 𝒯₀ ⊆ 𝒯 ∧ (∀ T ∈ 𝒯, DTri Y T) ∧
    ∀ S ∈ 𝒯, ∀ T ∈ 𝒯, S ≠ T → Disjoint (interior (convexHull ℝ (S : Set R2d))) (interior (convexHull ℝ (T : Set R2d))) with h𝒞
  have hmem : ∀ 𝒯 : Finset (Finset R2d), 𝒯 ∈ 𝒞 ↔ 𝒯₀ ⊆ 𝒯 ∧ (∀ T ∈ 𝒯, DTri Y T) ∧
      ∀ S ∈ 𝒯, ∀ T ∈ 𝒯, S ≠ T → Disjoint (interior (convexHull ℝ (S : Set R2d))) (interior (convexHull ℝ (T : Set R2d))) := by
    intro 𝒯
    rw [h𝒞, Finset.mem_filter, and_iff_right_of_imp]
    rintro ⟨-, h2, -⟩
    exact Finset.mem_powerset.2 fun T hT => Finset.mem_powerset.2 (h2 T hT).sub
  obtain ⟨𝒯, h𝒯, hmax⟩ := 𝒞.exists_max_image Finset.card ⟨𝒯₀, (hmem 𝒯₀).2 ⟨Finset.Subset.refl _, h0, hd0⟩⟩
  obtain ⟨h1, h2, h3⟩ := (hmem 𝒯).1 h𝒯
  refine ⟨𝒯, h1, fun T hT => (h2 T hT).1, ?_, h3, fun T hT => (h2 T hT).2⟩
  refine subset_antisymm (iUnion₂_subset fun T hT => convexHull_mono (by exact_mod_cast (h2 T hT).sub)) ?_
  by_contra hcon
  obtain ⟨z₀, hz₀, hz₀'⟩ := Set.not_subset.1 hcon
  set W := ⋃ T ∈ 𝒯, convexHull ℝ (T : Set R2d) with hW
  have hWc : IsClosed W := 𝒯.finite_toSet.isClosed_biUnion fun T _ => T.finite_toSet.isClosed_convexHull ℝ
  have hcl : z₀ ∈ closure (interior (convexHull ℝ (Y : Set R2d))) := by
    rw [(convex_convexHull ℝ _).closure_interior_eq_closure_of_nonempty_interior hY]
    exact subset_closure hz₀
  obtain ⟨z, ⟨hzW, hzY⟩, hg⟩ := exists_gen Y (hWc.isOpen_compl.inter isOpen_interior) (mem_closure_iff.1 hcl _ hWc.isOpen_compl hz₀')
  have hzW' : ∀ T ∈ 𝒯, z ∉ convexHull ℝ (T : Set R2d) := fun T hT hz => hzW (mem_iUnion₂.2 ⟨T, hT, hz⟩)
  obtain ⟨T, hT, hzT⟩ := exists_dtri (interior_subset hzY) hg
  obtain ⟨a, b, c, habc⟩ := hT.exists_triOf
  obtain ⟨O, r, hr, hO⟩ := habc.circum
  have hOe := hT.2 O r hO
  set P := Y.filter fun y => dist y O = r with hP
  have hPY : P ⊆ Y := Finset.filter_subset _ _
  have hPO : ∀ p ∈ P, dist p O = r := fun p hp => (Finset.mem_filter.1 hp).2
  have hTP : T ⊆ P := fun t ht => Finset.mem_filter.2 ⟨hT.sub ht, hO t ht⟩
  obtain ⟨T', hT'P, ⟨a', b', c', hT'⟩, hzT', hdT'⟩ := exists_tri_avoiding P hPO
    (convexHull_mono (by exact_mod_cast hTP) hzT) (hg.mono hPY) (𝒯.filter fun S => S ⊆ P)
    (fun S hS => ⟨(Finset.mem_filter.1 hS).2, (h2 S (Finset.mem_filter.1 hS).1).exists_triOf⟩)
    (fun S hS S' hS' hne => h3 S (Finset.mem_filter.1 hS).1 S' (Finset.mem_filter.1 hS').1 hne)
    (fun S hS => hzW' S (Finset.mem_filter.1 hS).1)
  have hT'O : ∀ t ∈ T', dist t O = r := fun t ht => hPO t (hT'P ht)
  have hT'D : DTri Y T' := hT'.dtri (hT'P.trans hPY) hT'O hOe
  have hall : ∀ S ∈ 𝒯, Disjoint (interior (convexHull ℝ (S : Set R2d))) (interior (convexHull ℝ (T' : Set R2d))) := by
    intro S hS
    by_cases hSP : S ⊆ P
    · exact hdT' S (Finset.mem_filter.2 ⟨hS, hSP⟩)
    by_contra hnd
    obtain ⟨a₁, b₁, c₁, hS1⟩ := (h2 S hS).exists_triOf
    obtain ⟨O₁, r₁, hr₁, hO₁⟩ := hS1.circum
    obtain ⟨rfl, rfl⟩ := same_circle_of_inter hS1 hT' hr₁.le hr.le hO₁ hT'O (fun t ht => hOe t ((h2 S hS).sub ht))
      (fun t ht => (h2 S hS).2 O₁ r₁ hO₁ t (hT'D.sub ht)) (Set.not_disjoint_iff_nonempty_inter.1 hnd)
    exact hSP fun t ht => Finset.mem_filter.2 ⟨(h2 S hS).sub ht, hO₁ t ht⟩
  have hT'n : T' ∉ 𝒯 := fun h => hzW' T' h hzT'
  have hins : insert T' 𝒯 ∈ 𝒞 := by
    refine (hmem _).2 ⟨h1.trans (Finset.subset_insert _ _), ?_, ?_⟩
    · intro S hS
      rcases Finset.mem_insert.1 hS with rfl | hS
      · exact hT'D
      · exact h2 S hS
    · intro S hS S' hS' hne
      rcases Finset.mem_insert.1 hS with e | k <;> rcases Finset.mem_insert.1 hS' with e' | k'
      · exact absurd (e.trans e'.symm) hne
      · rw [e]
        exact (hall S' k').symm
      · rw [e']
        exact hall S k
      · exact h3 S k S' k' hne
  have := hmax _ hins
  rw [Finset.card_insert_of_notMem hT'n] at this
  omega
theorem exists_isDelaunay {Y : Finset R2d} (hY : (interior (convexHull ℝ (Y : Set R2d))).Nonempty) : ∃ 𝒯, IsDelaunay Y 𝒯 := by
  obtain ⟨𝒯, -, h⟩ := exists_isDelaunay_extending hY (𝒯₀ := ∅) (by simp) (by simp)
  exact ⟨𝒯, h⟩
theorem IsDelaunay.interior_nonempty {Y : Finset R2d} {𝒯 : Finset (Finset R2d)} (h : IsDelaunay Y 𝒯) (hY : Y.Nonempty) :
    (interior (convexHull ℝ (Y : Set R2d))).Nonempty := by
  obtain ⟨y, hy⟩ := hY
  have h1 : y ∈ ⋃ T ∈ 𝒯, convexHull ℝ (T : Set R2d) := by
    rw [h.cover]
    exact subset_convexHull ℝ _ (Finset.mem_coe.2 hy)
  obtain ⟨T, hT, -⟩ := mem_iUnion₂.1 h1
  exact (h.triple T hT).2.2.mono (interior_mono (convexHull_mono (by exact_mod_cast (h.triple T hT).1)))
theorem IsDelaunay.extend {A Y : Finset R2d} {𝒯 : Finset (Finset R2d)} (h : IsDelaunay A 𝒯) (hA : A.Nonempty) (hAY : A ⊆ Y)
    (he : ∀ T ∈ 𝒯, ∀ (c : R2d) (r : ℝ), (∀ t ∈ T, dist t c = r) → ∀ y ∈ Y, r ≤ dist y c) :
    ∃ 𝒯', 𝒯 ⊆ 𝒯' ∧ IsDelaunay Y 𝒯' :=
  exists_isDelaunay_extending ((h.interior_nonempty hA).mono (interior_mono (convexHull_mono (by exact_mod_cast hAY))))
    (fun T hT => ⟨⟨(h.triple T hT).1.trans hAY, (h.triple T hT).2⟩, he T hT⟩) h.disj
end
end E99Hoop
end

section -- E99Hoop.Lattice.Plane0
open Real
namespace E99Hoop.Lat
noncomputable section
def ex (x : ℝ) : ℂ := Complex.exp (Complex.I * (x : ℂ))
theorem norm_ex (x : ℝ) : ‖ex x‖ = 1 := by
  rw [ex, mul_comm, Complex.norm_exp_ofReal_mul_I]
theorem ex_add (x y : ℝ) : ex (x + y) = ex x * ex y := by
  rw [ex, ex, ex, ← Complex.exp_add]
  push_cast
  ring_nf
@[simp] theorem ex_zero : ex 0 = 1 := by simp [ex]
theorem ex_mul_neg (x : ℝ) : ex x * ex (-x) = 1 := by
  rw [← ex_add, add_neg_cancel, ex_zero]
theorem norm_ex_sub_one_le (x : ℝ) : ‖ex x - 1‖ ≤ |x| := by
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := x)
  rwa [Real.norm_eq_abs] at h
theorem norm_ex_sub_ex (x y : ℝ) : ‖ex x - ex y‖ = ‖ex (x - y) - 1‖ := by
  have h : ex x - ex y = ex y * (ex (x - y) - 1) := by
    rw [mul_sub, ← ex_add, mul_one]
    ring_nf
  rw [h, norm_mul, norm_ex, one_mul]
theorem norm_ex_sub_ex_le (x y : ℝ) : ‖ex x - ex y‖ ≤ |x - y| := by
  rw [norm_ex_sub_ex]
  exact norm_ex_sub_one_le _
theorem abs_le_of_ex {x : ℝ} (hx : |x| ≤ π) : |x| ≤ 2 * ‖ex x - 1‖ := by
  have h1 : ‖ex x - 1‖ = ‖2 * Real.sin (x / 2)‖ := Complex.norm_exp_I_mul_ofReal_sub_one x
  have h2 : |x / 2| ≤ π / 2 := by
    rw [abs_div, abs_two]
    linarith
  have h3 := Real.mul_abs_le_abs_sin h2
  rw [h1, Real.norm_eq_abs, abs_mul, abs_two]
  rw [abs_div, abs_two] at h3
  have h4 : 1 / 2 ≤ 2 / π := by
    rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]
    linarith [Real.pi_le_four]
  have h5 : 1 / 2 * (|x| / 2) ≤ 2 / π * (|x| / 2) := mul_le_mul_of_nonneg_right h4 (by positivity)
  linarith
theorem ex_arg {A : ℂ} (hA : ‖A‖ = 1) : ex (Complex.arg A) = A := by
  have h := Complex.norm_mul_exp_arg_mul_I A
  rw [hA, Complex.ofReal_one, one_mul, mul_comm] at h
  exact h
theorem norm_mul_sub_mul {a b a' b' : ℂ} (hb : ‖b‖ ≤ 1) (ha' : ‖a'‖ ≤ 1) : ‖a * b - a' * b'‖ ≤ ‖a - a'‖ + ‖b - b'‖ := by
  have h : a * b - a' * b' = (a - a') * b + a' * (b - b') := by ring
  rw [h]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  have h1 := mul_le_mul_of_nonneg_left hb (norm_nonneg (a - a'))
  have h2 := mul_le_mul_of_nonneg_right ha' (norm_nonneg (b - b'))
  linarith
theorem conj_mul_self {a : ℂ} (ha : ‖a‖ = 1) : (starRingEnd ℂ) a * a = 1 := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, ha]
  norm_num
theorem norm_conj' (a : ℂ) : ‖(starRingEnd ℂ) a‖ = ‖a‖ := Complex.norm_conj a
theorem norm_conj_sub (a b : ℂ) : ‖(starRingEnd ℂ) a - (starRingEnd ℂ) b‖ = ‖a - b‖ := by
  rw [← map_sub, Complex.norm_conj]
theorem card_low {r r' : ℝ} (hr : 0 ≤ r) (h : 95 / 100 * r ≤ r') : r ^ 2 / 5 ≤ ((HX r').card : ℝ) := by
  have h1 := le_card_HX (r := r') (by linarith)
  nlinarith
theorem card_up {r r' : ℝ} (hr : 1 ≤ r) (h : r' ≤ r) : ((HX r').card : ℝ) ≤ 6 * r ^ 2 := by
  refine le_trans ?_ (card_HX_le hr)
  exact_mod_cast Finset.card_le_card (HX_mono h)
theorem le_of_sum {r r' x B : ℝ} {f : G → ℝ} (hr : 0 < r) (h : 95 / 100 * r ≤ r') (hx : 0 ≤ x) (hf : ∀ n ∈ HX r', x ≤ f n)
    (hB : ∑ n ∈ HX r', f n ≤ B) : x ≤ 5 * (B / r ^ 2) := by
  have h1 : ((HX r').card : ℝ) * x ≤ ∑ n ∈ HX r', f n := by
    rw [← nsmul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ hf
  have h2 := mul_le_mul_of_nonneg_right (card_low hr.le h) hx
  have h3 : 0 < r ^ 2 := by positivity
  rw [← mul_div_assoc, le_div_iff₀ h3]
  linarith
theorem sum_const_le {r r' x : ℝ} (hr : 1 ≤ r) (h : r' ≤ r) (hx : 0 ≤ x) : ∑ _n ∈ HX r', x ≤ 6 * r ^ 2 * x := by
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (card_up hr h) hx
theorem ShiftLE.mono {a : G → ℂ} {r r' : ℝ} {j : Fin 3} {t : ℕ} {K K' : ℝ} (h : ShiftLE a r j t K) (hr : r' ≤ r) (hK : K ≤ K') :
    ShiftLE a r' j t K' := by
  refine le_trans ?_ (h.trans hK)
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => norm_nonneg _)
  intro n hn
  rw [Finset.mem_filter] at hn ⊢
  exact ⟨HX_mono hr hn.1, HX_mono hr hn.2⟩
theorem ShiftLE.translate {a : G → ℂ} {r r' : ℝ} {j : Fin 3} {t : ℕ} {K : ℝ} (h : ShiftLE a r j t K) (v : G) (hv : r' + hN v ≤ r) :
    ∑ n ∈ (HX r').filter (fun n => n + t • E j ∈ HX r'), ‖a (n + v + t • E j) - a (n + v)‖ ≤ K := by
  refine le_trans ?_ h
  rw [← Finset.sum_image (s := (HX r').filter (fun n => n + t • E j ∈ HX r')) (g := fun n => n + v)
    (f := fun m => ‖a (m + t • E j) - a m‖) (fun _ _ _ _ hab => add_right_cancel hab)]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => norm_nonneg _)
  intro n hn
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hn
  rw [Finset.mem_filter] at hm ⊢
  refine ⟨HX_mono hv (add_mem_HX hm.1 le_rfl), ?_⟩
  have h2 := HX_mono hv (add_mem_HX hm.2 (le_refl (hN v : ℝ)))
  rwa [add_right_comm] at h2
theorem ShiftLE.inner {a : G → ℂ} {r r' : ℝ} {j : Fin 3} {t : ℕ} {K : ℝ} (h : ShiftLE a r j t K) (hv : r' + 2 * t ≤ r) :
    ∑ n ∈ HX r', ‖a (n + t • E j) - a n‖ ≤ K := by
  refine le_trans ?_ h
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => norm_nonneg _)
  intro n hn
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  rw [Finset.mem_filter]
  exact ⟨HX_mono (by linarith) hn, HX_mono hv (add_smul_E_mem hn t j)⟩
theorem sum_shift_E {r r' : ℝ} {f : G → ℝ} (hf : ∀ n, 0 ≤ f n) (t : ℕ) (j : Fin 3) (h : r' + 2 * t ≤ r) :
    ∑ n ∈ HX r', f (n + t • E j) ≤ ∑ n ∈ HX r, f n := by
  refine sum_shift_le f hf _ ?_
  rw [hN_smul_E]
  push_cast
  exact h
theorem ell_add_smul (i j : Fin 3) (n : G) (t : ℕ) : ell i (n + t • E j) = ell i n + t * ell i (E j) := by
  fin_cases i <;> simp [ell] <;> ring
theorem ell_self (i : Fin 3) : ell i (E i) = 0 := by fin_cases i <;> rfl
theorem ell_succ (i : Fin 3) : ell i (E (i + 1)) = 1 := by fin_cases i <;> rfl
theorem ell_abs {r : ℝ} {n : G} (hr : 0 ≤ r) (hn : n ∈ HX r) (i : Fin 3) : |(ell i n : ℝ)| ≤ 2 * r := by
  obtain ⟨h1, h2⟩ := HX_coord hn
  rw [abs_le] at h1 h2 ⊢
  fin_cases i <;> simp only [ell, Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;> push_cast <;> constructor <;>
    linarith [h1.1, h1.2, h2.1, h2.2]
theorem hyers_ulam {φ : ℕ → ℝ} {L : ℕ} {μ : ℝ} (hL : 0 < L)
    (h : ∀ s t, s + t ≤ L → |φ (s + t) - φ s - φ t| ≤ μ) : ∀ t ≤ L, |φ t - φ L / L * t| ≤ 3 * μ := by
  set ρ : ℕ → ℝ := fun t => φ t - φ L / L * t with hρ
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hρL : ρ L = 0 := by
    simp only [hρ]
    field_simp
    ring
  have hadd : ∀ s t, s + t ≤ L → |ρ (s + t) - ρ s - ρ t| ≤ μ := by
    intro s t hst
    have h1 : ρ (s + t) - ρ s - ρ t = φ (s + t) - φ s - φ t := by
      simp only [hρ]
      push_cast
      ring
    rw [h1]
    exact h s t hst
  obtain ⟨t₀, ht₀, hmax⟩ := Finset.exists_max_image (Finset.range (L + 1)) (fun t => |ρ t|) ⟨0, by simp⟩
  have hmax' : ∀ t ≤ L, |ρ t| ≤ |ρ t₀| := fun t ht => hmax t (Finset.mem_range.2 (Nat.lt_succ_of_le ht))
  have ht₀' : t₀ ≤ L := Nat.lt_succ_iff.1 (Finset.mem_range.1 ht₀)
  have hμ : 0 ≤ μ := (abs_nonneg _).trans (hadd 0 0 (by simp))
  have hdouble : ∀ s, s + s ≤ L → 2 * |ρ s| ≤ |ρ t₀| + μ := by
    intro s hs
    have h1 := abs_le.1 (hadd s s hs)
    have h2 := abs_le.1 (hmax' _ hs)
    have h3 : |2 * ρ s| ≤ |ρ t₀| + μ := abs_le.2 ⟨by linarith [h1.1, h1.2, h2.1, h2.2], by linarith [h1.1, h1.2, h2.1, h2.2]⟩
    rwa [abs_mul, abs_two] at h3
  have hM : |ρ t₀| ≤ 3 * μ := by
    rcases le_or_gt (t₀ + t₀) L with h1 | h1
    · linarith [hdouble t₀ h1]
    · have h2 := hdouble (L - t₀) (by omega)
      have h3 := hadd t₀ (L - t₀) (by omega)
      rw [Nat.add_sub_cancel' ht₀', hρL] at h3
      have h4 : |ρ t₀| ≤ |ρ (L - t₀)| + μ := by
        have h5 : ρ t₀ = -(0 - ρ t₀ - ρ (L - t₀)) - ρ (L - t₀) := by ring
        have h6 := abs_sub (-(0 - ρ t₀ - ρ (L - t₀))) (ρ (L - t₀))
        rw [← h5, abs_neg] at h6
        linarith
      linarith
  exact fun t ht => (hmax' t ht).trans hM
theorem zero_mem_HX {r : ℝ} (hr : 0 ≤ r) : (0 : G) ∈ HX r := by
  rw [mem_HX_iff]
  simp [hr]
theorem nearUnit (hNC : NearConst) {τ : ℝ} (hτ : 0 < τ) : ∃ C r₁ : ℝ, 0 ≤ C ∧ ∀ r ≥ r₁, ∀ (a : G → ℂ) (K : ℝ) (j k : Fin 3), 0 ≤ K → j ≠ k →
    (∀ n, ‖a n‖ = 1) → (∀ t : ℕ, (t : ℝ) ≤ τ * r → ShiftLE a r j t K) → (∀ t : ℕ, (t : ℝ) ≤ τ * r → ShiftLE a r k t K) →
    ∃ A : ℂ, ‖A‖ = 1 ∧ ∑ n ∈ HX (99 / 100 * r), ‖a n - A‖ ≤ C * K := by
  obtain ⟨C, r₁, hC, h⟩ := hNC τ hτ
  refine ⟨2 * C, max r₁ 0, by positivity, fun r hr a K j k hK hjk ha h1 h2 => ?_⟩
  obtain ⟨A, hA⟩ := h r ((le_max_left _ _).trans hr) a K j k hK hjk h1 h2
  have hr0 : 0 ≤ r := (le_max_right _ _).trans hr
  have hne : (HX (99 / 100 * r)).Nonempty := ⟨0, zero_mem_HX (by positivity)⟩
  obtain ⟨n₀, -, hmin⟩ := Finset.exists_min_image (HX (99 / 100 * r)) (fun n => ‖a n - A‖) hne
  refine ⟨a n₀, ha n₀, ?_⟩
  have h3 : ∑ n ∈ HX (99 / 100 * r), ‖a n - a n₀‖ ≤ ∑ n ∈ HX (99 / 100 * r), 2 * ‖a n - A‖ := by
    refine Finset.sum_le_sum fun n hn => ?_
    have h4 := norm_sub_le_norm_sub_add_norm_sub (a n) A (a n₀)
    have h5 := hmin n hn
    rw [norm_sub_rev A (a n₀)] at h4
    linarith
  rw [← Finset.mul_sum] at h3
  linarith
end
end E99Hoop.Lat
end

section -- E99Hoop.Lattice.Shifts
open Real
namespace E99Hoop.Lat
noncomputable section
def Dh (a : G → ℂ) (r : ℝ) (h : G) : ℝ := ∑ n ∈ (HX r).filter (fun n => n + h ∈ HX r), ‖a (n + h) - a n‖
theorem Dh_nonneg (a : G → ℂ) (r : ℝ) (h : G) : 0 ≤ Dh a r h := Finset.sum_nonneg fun _ _ => norm_nonneg _
theorem shiftLE_iff {a : G → ℂ} {r : ℝ} {j : Fin 3} {t : ℕ} {K : ℝ} : ShiftLE a r j t K ↔ Dh a r ((t : ℤ) • E j) ≤ K := by
  rw [ShiftLE, Dh, natCast_zsmul]
theorem Dh_neg_le (a : G → ℂ) (r : ℝ) (h : G) : Dh a r (-h) ≤ Dh a r h := by
  rw [Dh, Dh]
  have key : ∑ n ∈ (HX r).filter (fun n => n + -h ∈ HX r), ‖a (n + -h) - a n‖
      = ∑ m ∈ ((HX r).filter (fun n => n + -h ∈ HX r)).image (fun n => n + -h), ‖a (m + h) - a m‖ := by
    rw [Finset.sum_image (fun _ _ _ _ hab => add_right_cancel hab)]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [neg_add_cancel_right, norm_sub_rev]
  rw [key]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => norm_nonneg _)
  intro m hm
  obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hm
  rw [Finset.mem_filter] at hn ⊢
  exact ⟨hn.2, by rw [neg_add_cancel_right]; exact hn.1⟩
theorem Dh_add (a : G → ℂ) (r : ℝ) (h g : G) (hb : ∀ n ∈ HX r, n + (h + g) ∈ HX r → n + h ∈ HX r) :
    Dh a r (h + g) ≤ Dh a r h + Dh a r g := by
  set F := (HX r).filter (fun n => n + (h + g) ∈ HX r) with hF
  have h1 : ∑ n ∈ F, ‖a (n + h) - a n‖ ≤ Dh a r h := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => norm_nonneg _)
    intro n hn
    rw [hF, Finset.mem_filter] at hn
    exact Finset.mem_filter.2 ⟨hn.1, hb n hn.1 hn.2⟩
  have h2 : ∑ n ∈ F, ‖a (n + h + g) - a (n + h)‖ ≤ Dh a r g := by
    rw [← Finset.sum_image (s := F) (g := fun n => n + h) (f := fun m => ‖a (m + g) - a m‖) (fun _ _ _ _ hab => add_right_cancel hab)]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => norm_nonneg _)
    intro m hm
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hm
    rw [hF, Finset.mem_filter] at hn
    refine Finset.mem_filter.2 ⟨hb n hn.1 hn.2, ?_⟩
    rw [add_assoc]
    exact hn.2
  have h3 : Dh a r (h + g) ≤ ∑ n ∈ F, (‖a (n + h) - a n‖ + ‖a (n + h + g) - a (n + h)‖) := by
    refine Finset.sum_le_sum fun n _ => ?_
    rw [← add_assoc]
    calc ‖a (n + h + g) - a n‖ = ‖(a (n + h) - a n) + (a (n + h + g) - a (n + h))‖ := by congr 1; ring
      _ ≤ _ := norm_add_le _ _
  rw [Finset.sum_add_distrib] at h3
  linarith
theorem Dh_zero (a : G → ℂ) (r : ℝ) : Dh a r 0 = 0 := by
  rw [Dh]
  exact Finset.sum_eq_zero fun n _ => by simp
theorem Dh_nat_mul {a : G → ℂ} {r K : ℝ} {j : Fin 3} {q : ℤ} (hq : 0 ≤ q) (h : Dh a r (q • E j) ≤ K) (m : ℕ) :
    Dh a r (((m : ℤ) * q) • E j) ≤ m * K := by
  induction m with
  | zero => simp [Dh_zero]
  | succ m ih =>
    have e1 : (((m + 1 : ℕ) : ℤ) * q) • E j = ((m : ℤ) * q) • E j + q • E j := by
      rw [← add_smul]; congr 1; push_cast; ring
    have h1 := Dh_add a r (((m : ℤ) * q) • E j) (q • E j) (by
      intro n hn hn'
      rw [← e1] at hn'
      refine HX_between hn hn' (by positivity) ?_
      push_cast
      linarith)
    rw [e1]
    push_cast
    linarith
theorem Dh_int_mul {a : G → ℂ} {r K : ℝ} {j : Fin 3} {q : ℤ} (hK : 0 ≤ K) (hq : 0 ≤ q) (h : Dh a r (q • E j) ≤ K) {M : ℕ} {s : ℤ}
    (hs : s ∈ Finset.Icc (-(M : ℤ)) M) : Dh a r ((s * q) • E j) ≤ M * K := by
  rw [Finset.mem_Icc] at hs
  have hM : ∀ m : ℕ, (m : ℤ) ≤ M → (m : ℝ) * K ≤ M * K := fun m hm =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hK
  rcases le_total 0 s with h0 | h0
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    exact (Dh_nat_mul hq h m).trans (hM m hs.2)
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 h0)
    have hs' : s = -(m : ℤ) := by linarith
    subst hs'
    rw [neg_mul, neg_smul]
    exact (Dh_neg_le _ _ _).trans ((Dh_nat_mul hq h m).trans (hM m (by linarith [hs.1])))
theorem Dh_int {a : G → ℂ} {r K L : ℝ} {j : Fin 3} (h : ∀ t : ℕ, (t : ℝ) ≤ L → ShiftLE a r j t K) {s : ℤ} (hs : |(s : ℝ)| ≤ L) :
    Dh a r (s • E j) ≤ K := by
  rcases le_total 0 s with h0 | h0
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    exact shiftLE_iff.1 (h m (by simpa using hs))
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 h0)
    have hs' : s = -(m : ℤ) := by linarith
    subst hs'
    rw [neg_smul]
    exact (Dh_neg_le _ _ _).trans (shiftLE_iff.1 (h m (by simpa using hs)))
theorem transport {a : G → ℂ} {r B : ℝ} {S S' : Finset G} (T : Finset ℤ) (h : ℤ → G) (A : ℂ) (hS : S ⊆ HX r) (hS' : S' ⊆ HX r)
    (hB : ∀ s ∈ T, Dh a r (h s) ≤ B) (hT : ∀ n ∈ S, ∃ s ∈ T, n + h s ∈ S') :
    ∑ n ∈ S, ‖a n - A‖ ≤ T.card * (B + ∑ n ∈ S', ‖a n - A‖) := by
  have h1 : ∑ n ∈ S, ‖a n - A‖ ≤ ∑ n ∈ S, ∑ s ∈ T, if n + h s ∈ S' then ‖a n - A‖ else 0 := by
    refine Finset.sum_le_sum fun n hn => ?_
    obtain ⟨s, hs, hs'⟩ := hT n hn
    have := Finset.single_le_sum (f := fun s => if n + h s ∈ S' then ‖a n - A‖ else 0)
      (fun s _ => by positivity) hs
    simpa [hs'] using this
  rw [Finset.sum_comm] at h1
  refine h1.trans ?_
  rw [← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun s hs => ?_
  rw [← Finset.sum_filter]
  have h2 : ∑ n ∈ S.filter (fun n => n + h s ∈ S'), ‖a n - A‖
      ≤ ∑ n ∈ S.filter (fun n => n + h s ∈ S'), (‖a (n + h s) - a n‖ + ‖a (n + h s) - A‖) := by
    refine Finset.sum_le_sum fun n _ => ?_
    calc ‖a n - A‖ = ‖(a (n + h s) - A) - (a (n + h s) - a n)‖ := by congr 1; ring
      _ ≤ ‖a (n + h s) - A‖ + ‖a (n + h s) - a n‖ := norm_sub_le _ _
      _ = _ := add_comm _ _
  rw [Finset.sum_add_distrib] at h2
  have h3 : ∑ n ∈ S.filter (fun n => n + h s ∈ S'), ‖a (n + h s) - a n‖ ≤ Dh a r (h s) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => norm_nonneg _)
    intro n hn
    rw [Finset.mem_filter] at hn
    exact Finset.mem_filter.2 ⟨hS hn.1, hS' hn.2⟩
  have h4 : ∑ n ∈ S.filter (fun n => n + h s ∈ S'), ‖a (n + h s) - A‖ ≤ ∑ n ∈ S', ‖a n - A‖ := by
    rw [← Finset.sum_image (s := S.filter (fun n => n + h s ∈ S')) (g := fun n => n + h s) (f := fun m => ‖a m - A‖)
      (fun _ _ _ _ hab => add_right_cancel hab)]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => norm_nonneg _)
    intro m hm
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hm
    exact (Finset.mem_filter.1 hn).2
  linarith [hB s hs]
theorem exists_step {q : ℤ} (hq : 0 < q) {M : ℕ} {x y : ℤ} (h : |((y - x : ℤ) : ℝ)| ≤ M * q) :
    ∃ s ∈ Finset.Icc (-(M : ℤ)) M, |((x + s * q : ℤ) : ℝ) - y| ≤ q := by
  have h' : |y - x| ≤ M * q := by exact_mod_cast h
  rw [abs_le] at h'
  have h1 := Int.emod_add_mul_ediv (y - x) q
  have h2 := Int.emod_nonneg (y - x) hq.ne'
  have h3 := Int.emod_lt_of_pos (y - x) hq
  set s := (y - x) / q
  refine ⟨s, Finset.mem_Icc.2 ⟨?_, ?_⟩, ?_⟩
  · by_contra hc
    have : s + 1 ≤ -(M : ℤ) := by omega
    nlinarith
  · by_contra hc
    have : (M : ℤ) + 1 ≤ s := by omega
    nlinarith
  · have : |x + s * q - y| ≤ q := by
      rw [abs_le]
      constructor <;> nlinarith
    exact_mod_cast this
theorem line_pairs {a : G → ℂ} {r K : ℝ} {j : Fin 3} {q : ℤ} (hq : 0 ≤ q) {P : Finset G} (hP : P ⊆ HX r)
    (hD : ∀ s ∈ Finset.Icc (-(2 * q)) (2 * q), Dh a r (s • E j) ≤ K) (c : G → ℤ) (hc : ∀ n ∈ P, c n ∈ Finset.Icc (-q) q)
    (hm : ∀ n ∈ P, ∀ x ∈ Finset.Icc (-q) q, n + (x - c n) • E j ∈ P) :
    ∑ n ∈ P, ∑ x ∈ Finset.Icc (-q) q, ‖a (n + (x - c n) • E j) - a n‖ ≤ (4 * q + 1) * K := by
  have h1 : ∀ n ∈ P, ∑ x ∈ Finset.Icc (-q) q, ‖a (n + (x - c n) • E j) - a n‖
      ≤ ∑ s ∈ Finset.Icc (-(2 * q)) (2 * q), if n + s • E j ∈ HX r then ‖a (n + s • E j) - a n‖ else 0 := by
    intro n hn
    have e1 : ∑ x ∈ Finset.Icc (-q) q, ‖a (n + (x - c n) • E j) - a n‖
        = ∑ x ∈ Finset.Icc (-q) q, (fun s : ℤ => if n + s • E j ∈ HX r then ‖a (n + s • E j) - a n‖ else 0) (x - c n) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      simp only
      rw [if_pos (hP (hm n hn x hx))]
    rw [e1, ← Finset.sum_image (s := Finset.Icc (-q) q) (g := fun x => x - c n)
      (f := fun s : ℤ => if n + s • E j ∈ HX r then ‖a (n + s • E j) - a n‖ else 0) (fun _ _ _ _ hab => sub_left_injective hab)]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
    intro s hs
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hs
    have := hc n hn
    rw [Finset.mem_Icc] at *
    constructor <;> linarith [hx.1, hx.2, this.1, this.2]
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_comm]
  have h2 : ∀ s ∈ Finset.Icc (-(2 * q)) (2 * q), (∑ n ∈ P, if n + s • E j ∈ HX r then ‖a (n + s • E j) - a n‖ else 0) ≤ K := by
    intro s hs
    refine le_trans ?_ (hD s hs)
    rw [← Finset.sum_filter]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => norm_nonneg _)
    intro n hn
    rw [Finset.mem_filter] at hn
    exact Finset.mem_filter.2 ⟨hP hn.1, hn.2⟩
  refine (Finset.sum_le_card_nsmul _ _ _ h2).trans (le_of_eq ?_)
  rw [nsmul_eq_mul, Int.card_Icc]
  congr 1
  have : ((2 * q + 1 - -(2 * q)).toNat : ℤ) = 4 * q + 1 := by rw [Int.toNat_of_nonneg (by linarith)]; ring
  exact_mod_cast this
def Bx (q : ℤ) : Finset G := Finset.Icc (-q) q ×ˢ Finset.Icc (-q) q
theorem mem_Bx {q : ℤ} {n : G} : n ∈ Bx q ↔ (|(n.1 : ℝ)| ≤ q ∧ |(n.2 : ℝ)| ≤ q) := by
  rw [Bx, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc, ← abs_le, ← abs_le]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
theorem box {a : G → ℂ} {r K : ℝ} {q : ℤ} (hK : 0 ≤ K) (hq : 0 ≤ q) (hP : Bx q ⊆ HX r)
    (h0 : ∀ s ∈ Finset.Icc (-(2 * q)) (2 * q), Dh a r (s • E 0) ≤ K) (h1 : ∀ s ∈ Finset.Icc (-(2 * q)) (2 * q), Dh a r (s • E 1) ≤ K) :
    ∃ A : ℂ, ∑ n ∈ Bx q, ‖a n - A‖ ≤ 4 * K := by
  have hq' : (0 : ℝ) ≤ q := by exact_mod_cast hq
  have hN : ((Finset.Icc (-q) q).card : ℝ) = 2 * q + 1 := by
    rw [Int.card_Icc]
    have : ((q + 1 - -q).toNat : ℤ) = 2 * q + 1 := by rw [Int.toNat_of_nonneg (by linarith)]; ring
    exact_mod_cast this
  have x0 : ∀ (n : G) (x : ℤ), n + (x - n.1) • E 0 = (x, n.2) := by
    intro n x
    ext <;> simp
  have x1 : ∀ (n : G) (x : ℤ), n + (x - n.2) • E 1 = (n.1, x) := by
    intro n x
    ext <;> simp
  have hX := line_pairs hq hP h0 (fun n => n.1) (fun n hn => (Finset.mem_product.1 hn).1)
    (fun n hn x hx => by rw [x0]; exact Finset.mem_product.2 ⟨hx, (Finset.mem_product.1 hn).2⟩)
  have hY := line_pairs hq hP h1 (fun n => n.2) (fun n hn => (Finset.mem_product.1 hn).2)
    (fun n hn x hx => by rw [x1]; exact Finset.mem_product.2 ⟨(Finset.mem_product.1 hn).1, hx⟩)
  simp only [x0] at hX
  simp only [x1] at hY
  have hS : ∑ p ∈ Bx q, ∑ n ∈ Bx q, ‖a n - a p‖ ≤ ∑ p ∈ Bx q, 4 * K := by
    have s1 : ∑ p ∈ Bx q, ∑ n ∈ Bx q, ‖a n - a p‖
        ≤ ∑ p ∈ Bx q, ∑ n ∈ Bx q, (‖a (p.1, n.2) - a n‖ + ‖a (p.1, n.2) - a p‖) := by
      refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun n _ => ?_
      calc ‖a n - a p‖ = ‖(a (p.1, n.2) - a p) - (a (p.1, n.2) - a n)‖ := by congr 1; ring
        _ ≤ _ := norm_sub_le _ _
        _ = _ := add_comm _ _
    have s2 : ∑ p ∈ Bx q, ∑ n ∈ Bx q, ‖a (p.1, n.2) - a n‖
        = (2 * q + 1) * ∑ n ∈ Bx q, ∑ x ∈ Finset.Icc (-q) q, ‖a (x, n.2) - a n‖ := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Bx, Finset.sum_product, ← hN, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp
    have s3 : ∑ p ∈ Bx q, ∑ n ∈ Bx q, ‖a (p.1, n.2) - a p‖
        = (2 * q + 1) * ∑ p ∈ Bx q, ∑ y ∈ Finset.Icc (-q) q, ‖a (p.1, y) - a p‖ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Bx, Finset.sum_product_right, ← hN, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp
    simp only [Finset.sum_add_distrib] at s1
    rw [s2, s3] at s1
    have s4 : ∑ p ∈ Bx q, 4 * K = (2 * q + 1) * ((2 * q + 1) * (4 * K)) := by
      rw [Finset.sum_const, nsmul_eq_mul, Bx, Finset.card_product, Nat.cast_mul, hN]
      ring
    rw [s4]
    have hp : (0 : ℝ) ≤ 2 * q + 1 := by linarith
    have t1 := mul_le_mul_of_nonneg_left (add_le_add hX hY) hp
    have t2 : (4 * (q : ℝ) + 1) * K + (4 * q + 1) * K ≤ (2 * q + 1) * (4 * K) := by nlinarith
    have t3 := mul_le_mul_of_nonneg_left t2 hp
    linarith
  have hne : (Bx q).Nonempty := ⟨(0, 0), mem_Bx.2 (by simpa using hq')⟩
  obtain ⟨p, _, hp⟩ := Finset.exists_le_of_sum_le hne hS
  exact ⟨a p, hp⟩
end
end E99Hoop.Lat
end

section -- E99Hoop.Lattice.Symbol
open scoped EuclideanGeometry
open Real
namespace E99Hoop.Lat
noncomputable section
theorem cos_third : Real.cos (2 * π * (1 : ℝ) / 3) = -(1 / 2) := by
  rw [show 2 * π * (1 : ℝ) / 3 = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
theorem sin_third : Real.sin (2 * π * (1 : ℝ) / 3) = √3 / 2 := by
  rw [show 2 * π * (1 : ℝ) / 3 = π - π / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
theorem cos_two_third : Real.cos (2 * π * (2 : ℝ) / 3) = -(1 / 2) := by
  rw [show 2 * π * (2 : ℝ) / 3 = π / 3 + π by ring, Real.cos_add_pi, Real.cos_pi_div_three]
theorem sin_two_third : Real.sin (2 * π * (2 : ℝ) / 3) = -(√3 / 2) := by
  rw [show 2 * π * (2 : ℝ) / 3 = π / 3 + π by ring, Real.sin_add_pi, Real.sin_pi_div_three]
theorem sqrt3_pos : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
theorem sqrt3_sq : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
theorem one_lt_sqrt3 : 1 < √3 := by nlinarith [sqrt3_pos, sqrt3_sq]
theorem two_div_sqrt3 : 2 / √3 = 2 * √3 / 3 := by
  have h := sqrt3_pos
  have h2 := sqrt3_sq
  rw [div_eq_div_iff h.ne' (by norm_num)]
  nlinarith
theorem ph_zero (δ : ℝ) : ph δ 0 = -(2 * (2 * π * √3 / 3 * (1 - Real.cos δ))) := by
  simp only [ph, Fin.val_zero, Nat.cast_zero, mul_zero, zero_div, add_zero, Real.cos_zero, two_div_sqrt3]
  ring
theorem ph_one (δ : ℝ) : ph δ 1 = 2 * π * √3 / 3 * (1 - Real.cos δ) - 2 * π * Real.sin δ := by
  simp only [ph, Fin.val_one, Nat.cast_one, Real.cos_add, cos_third, sin_third, two_div_sqrt3]
  linear_combination (-(2 * π * Real.sin δ) / 3) * sqrt3_sq
theorem ph_two (δ : ℝ) : ph δ 2 = 2 * π * √3 / 3 * (1 - Real.cos δ) + 2 * π * Real.sin δ := by
  simp only [ph, Fin.val_two, Nat.cast_ofNat, Real.cos_add, cos_two_third, sin_two_third, two_div_sqrt3]
  linear_combination ((2 * π * Real.sin δ) / 3) * sqrt3_sq
theorem ph_sum (δ : ℝ) : ph δ 0 + ph δ 1 + ph δ 2 = 0 := by
  rw [ph_zero, ph_one, ph_two]
  ring
theorem zt_prod (δ : ℝ) : zt δ 0 * zt δ 1 * zt δ 2 = 1 := by
  rw [zt, zt, zt, ← Complex.exp_add, ← Complex.exp_add, ← mul_add, ← mul_add, ← Complex.ofReal_add, ← Complex.ofReal_add, ph_sum,
    Complex.ofReal_zero, mul_zero, Complex.exp_zero]
theorem norm_cexp_sub_le (a b : ℝ) : ‖Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ))‖ ≤ |a - b| := by
  have h : Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ)) =
      Complex.exp (Complex.I * (b : ℂ)) * (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]
    congr 2
    push_cast
    ring
  rw [h, norm_mul, mul_comm Complex.I (b : ℂ), Complex.norm_exp_ofReal_mul_I, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le
theorem ztLip : ZtLip := by
  refine ⟨2 * π * (2 / √3), by positivity, fun δ δ' k => ?_⟩
  refine (norm_cexp_sub_le _ _).trans ?_
  have h : ph δ k - ph δ' k = 2 * π * (2 / √3) * (Real.cos (δ + 2 * π * (k.val : ℝ) / 3) - Real.cos (δ' + 2 * π * (k.val : ℝ) / 3)) := by
    simp only [ph]
    ring
  rw [h, abs_mul, abs_of_pos (by positivity : 0 < 2 * π * (2 / √3))]
  refine mul_le_mul_of_nonneg_left ((Real.abs_cos_sub_cos_le _ _).trans (le_of_eq ?_)) (by positivity)
  congr 1
  ring
def eF (w : ℂ) : ℂ := dslope Complex.exp 0 w
theorem eF_mul (w : ℂ) : w * eF w = Complex.exp w - 1 := by
  have h := sub_smul_dslope Complex.exp 0 w
  rwa [sub_zero, smul_eq_mul, Complex.exp_zero] at h
theorem contDiff_eF : ContDiff ℝ 2 eF := by
  have h : Differentiable ℂ eF := by
    rw [← differentiableOn_univ]
    exact (Complex.differentiableOn_dslope Filter.univ_mem).2 Complex.differentiable_exp.differentiableOn
  exact (h.contDiff (n := 2)).restrict_scalars ℝ
theorem eF_ne_zero {b : ℝ} (hb : |b| < 2 * π) : eF (Complex.I * b) ≠ 0 := by
  intro h
  have h1 := eF_mul (Complex.I * b)
  rw [h, mul_zero, eq_comm, sub_eq_zero, Complex.exp_eq_one_iff] at h1
  obtain ⟨n, hn⟩ := h1
  have h2 : b = n * (2 * π) := by
    have h3 : (b : ℂ) = ((n * (2 * π) : ℝ) : ℂ) := by
      apply mul_left_cancel₀ Complex.I_ne_zero
      rw [hn]
      push_cast
      ring
    exact_mod_cast h3
  have h4 : n = 0 := by
    by_contra h5
    have h6 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs h5
    rw [h2, abs_mul, abs_of_pos Real.two_pi_pos] at hb
    nlinarith [Real.two_pi_pos]
  rw [h2, h4] at h
  simp [eF, dslope_same] at h
def gS (δ : ℝ) : ℂ := (chi δ : ℂ) * (Complex.I * eF (Complex.I * (ph δ 0 : ℝ))) /
  (((4 * π * √3 * (1 + Real.cos δ) : ℝ) : ℂ) * (zt δ 2 ^ 2 * eF (Complex.I * ((-(4 * π * Real.sin δ) : ℝ) : ℂ)) ^ 2))
theorem den_ne {δ : ℝ} (hδ : |δ| < 2 / 5) :
    ((4 * π * √3 * (1 + Real.cos δ) : ℝ) : ℂ) * (zt δ 2 ^ 2 * eF (Complex.I * ((-(4 * π * Real.sin δ) : ℝ) : ℂ)) ^ 2) ≠ 0 := by
  have h1 : 0 < Real.cos δ := by
    have := Real.one_sub_sq_div_two_le_cos (x := δ)
    have h2 := abs_lt.1 hδ
    nlinarith [h2.1, h2.2]
  have h3 : 0 < 4 * π * √3 * (1 + Real.cos δ) := by
    have := sqrt3_pos
    positivity
  have h4 : |-(4 * π * Real.sin δ)| < 2 * π := by
    rw [abs_neg, abs_mul, abs_of_pos (by positivity : 0 < 4 * π)]
    have h5 : |Real.sin δ| < 2 / 5 := Real.abs_sin_le_abs.trans_lt hδ
    nlinarith [Real.pi_pos]
  refine mul_ne_zero (by exact_mod_cast h3.ne') (mul_ne_zero (pow_ne_zero _ (Complex.exp_ne_zero _)) (pow_ne_zero _ (eF_ne_zero h4)))
theorem gS_eq_zero {δ : ℝ} (h : chi δ = 0) : gS δ = 0 := by
  simp [gS, h]
theorem contDiff_ph (k : Fin 3) : ContDiff ℝ 2 fun δ => ph δ k := by
  unfold ph
  fun_prop
theorem contDiff_I_mul {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) : ContDiff ℝ 2 fun δ => Complex.I * ((f δ : ℝ) : ℂ) :=
  contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hf)
theorem contDiff_gS : ContDiff ℝ 2 gS := by
  rw [contDiff_iff_contDiffAt]
  intro δ
  rcases lt_or_ge |δ| (2 / 5) with h | h
  · have h1 : ContDiff ℝ 2 fun δ : ℝ => (chi δ : ℂ) * (Complex.I * eF (Complex.I * (ph δ 0 : ℝ))) :=
      (Complex.ofRealCLM.contDiff.comp contDiff_chi).mul (contDiff_const.mul (contDiff_eF.comp (contDiff_I_mul (contDiff_ph 0))))
    have h2 : ContDiff ℝ 2 fun δ : ℝ => ((4 * π * √3 * (1 + Real.cos δ) : ℝ) : ℂ) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (contDiff_const.add Real.contDiff_cos))
    have h3 : ContDiff ℝ 2 fun δ : ℝ => zt δ 2 := by
      unfold zt
      exact (contDiff_I_mul (contDiff_ph 2)).cexp
    have h4 : ContDiff ℝ 2 fun δ : ℝ => eF (Complex.I * ((-(4 * π * Real.sin δ) : ℝ) : ℂ)) :=
      contDiff_eF.comp (contDiff_I_mul (contDiff_const.mul Real.contDiff_sin).neg)
    have h5 := h1.contDiffAt.mul ((h2.mul ((h3.pow 2).mul (h4.pow 2))).contDiffAt.inv (den_ne h))
    refine h5.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
    simp only [gS, div_eq_mul_inv, Pi.inv_apply]
  · have h1 : gS =ᶠ[nhds δ] fun _ => 0 := by
      have h2 : ∀ᶠ x in nhds δ, 1 / 3 < |x| := continuous_abs.continuousAt.eventually_const_lt (by linarith)
      exact h2.mono fun x hx => gS_eq_zero (chi_eq_zero hx.le)
    exact contDiffAt_const.congr_of_eventuallyEq h1
theorem hasCompactSupport_gS : HasCompactSupport gS := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) (1 / 3)) fun x hx => gS_eq_zero (chi_eq_zero ?_)
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
  exact hx.le
theorem gS_law (δ : ℝ) : (chi δ : ℂ) * (zt δ 0 - 1) = (zt δ 1 - zt δ 2) ^ 2 * gS δ := by
  by_cases h : chi δ = 0
  · rw [gS_eq_zero h, h]
    simp
  have hd := den_ne (lt_trans (abs_lt_of_chi_ne h) (by norm_num))
  have hz : zt δ 1 - zt δ 2 = zt δ 2 * (Complex.I * ((-(4 * π * Real.sin δ) : ℝ) : ℂ) * eF (Complex.I * ((-(4 * π * Real.sin δ) : ℝ) : ℂ))) := by
    rw [eF_mul, mul_sub, mul_one, zt, zt, ← Complex.exp_add, ← mul_add, ← Complex.ofReal_add]
    congr 4
    rw [ph_one, ph_two]
    ring
  have h0 : zt δ 0 - 1 = Complex.I * (ph δ 0 : ℝ) * eF (Complex.I * (ph δ 0 : ℝ)) := by rw [eF_mul, zt]
  have hr : ph δ 0 * (4 * π * √3 * (1 + Real.cos δ)) = -(4 * π * Real.sin δ) ^ 2 := by
    rw [ph_zero, mul_pow, Real.sin_sq]
    linear_combination (-(16 * π ^ 2 / 3) * (1 - Real.cos δ) * (1 + Real.cos δ)) * sqrt3_sq
  have hc : ((ph δ 0 : ℝ) : ℂ) * ((4 * π * √3 * (1 + Real.cos δ) : ℝ) : ℂ) = -((-(4 * π * Real.sin δ) : ℝ) : ℂ) ^ 2 := by
    rw [← Complex.ofReal_mul, hr]
    push_cast
    ring
  rw [gS, ← mul_div_assoc, eq_div_iff hd, hz, h0]
  linear_combination ((chi δ : ℂ) * Complex.I * eF (Complex.I * (ph δ 0 : ℝ)) * zt δ 2 ^ 2 *
    eF (Complex.I * ((-(4 * π * Real.sin δ) : ℝ) : ℂ)) ^ 2) * hc -
    ((chi δ : ℂ) * Complex.I * eF (Complex.I * (ph δ 0 : ℝ)) * zt δ 2 ^ 2 *
    eF (Complex.I * ((-(4 * π * Real.sin δ) : ℝ) : ℂ)) ^ 2 * ((-(4 * π * Real.sin δ) : ℝ) : ℂ) ^ 2) * Complex.I_sq
theorem lawSymbol : LawSymbol := by
  obtain ⟨C₁, h₁⟩ := hasCompactSupport_gS.exists_bound_of_continuous contDiff_gS.continuous
  obtain ⟨C₂, h₂⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hasCompactSupport_gS contDiff_gS (by norm_num)
  refine ⟨gS, max C₁ C₂, fun δ => (h₁ δ).trans (le_max_left _ _), fun δ δ' => ?_, fun δ h => gS_eq_zero h, gS_law⟩
  have h := h₂.dist_le_mul δ δ'
  rw [dist_eq_norm, Real.dist_eq] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
theorem conj_zt_mul (δ : ℝ) (k : Fin 3) : (starRingEnd ℂ) (zt δ k) * zt δ k = 1 := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_zt]
  norm_num
theorem conj_geo (m : ℕ) (δ : ℝ) (k : Fin 3) : (starRingEnd ℂ) (geo m δ k) = (starRingEnd ℂ) (zt δ k) ^ (m - 1) * geo m δ k := by
  have h : ∑ t ∈ Finset.range m, (starRingEnd ℂ) (zt δ k) ^ t = (starRingEnd ℂ) (zt δ k) ^ (m - 1) * ∑ t ∈ Finset.range m, zt δ k ^ t := by
    rw [← Finset.sum_range_reflect (fun t => zt δ k ^ t) m, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    have ht' : t ≤ m - 1 := by
      have := Finset.mem_range.1 ht
      omega
    obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le ht'
    rw [hs, Nat.add_sub_cancel_left, pow_add, mul_assoc, ← mul_pow, conj_zt_mul, one_pow, mul_one]
  simp only [geo, map_mul, map_sum, map_pow, map_div₀, map_one, map_natCast]
  rw [h]
  ring
theorem norm_geo_le (m : ℕ) (hm : 1 ≤ m) (δ : ℝ) (k : Fin 3) : ‖geo m δ k‖ ≤ 1 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h : ‖∑ t ∈ Finset.range m, zt δ k ^ t‖ ≤ m := by
    refine (norm_sum_le _ _).trans ?_
    simp [norm_zt]
  rw [geo, norm_mul, norm_div, norm_one, Complex.norm_natCast, div_mul_eq_mul_div, one_mul, div_le_one hm']
  exact h
theorem norm_geo_mul_le (m : ℕ) (hm : 1 ≤ m) (δ : ℝ) (k : Fin 3) : ‖geo m δ k‖ * (m * ‖zt δ k - 1‖) ≤ 2 := by
  have hm' : (m : ℂ) ≠ 0 := by
    have : m ≠ 0 := by omega
    exact_mod_cast this
  have h : geo m δ k * (m * (zt δ k - 1)) = zt δ k ^ m - 1 := by
    rw [← geom_sum_mul, geo]
    field_simp
  rw [← Complex.norm_natCast (n := m), ← norm_mul, ← norm_mul, h]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_pow, norm_zt, one_pow, norm_one]
  norm_num
theorem ph_one_bounds {δ : ℝ} (h : |δ| ≤ 1 / 3) : 3 * |δ| ≤ |ph δ 1| ∧ |ph δ 1| ≤ π := by
  have hp := Real.pi_gt_three
  have hp' := Real.pi_lt_d2
  have h0 := abs_nonneg δ
  have hs3 : √3 ≤ 7 / 4 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hq0 : 0 ≤ 2 * π * √3 / 3 * (1 - Real.cos δ) :=
    mul_nonneg (by positivity) (by linarith [Real.cos_le_one δ])
  have hq1 : 2 * π * √3 / 3 * (1 - Real.cos δ) ≤ 2 / 3 * |δ| := by
    have h1 : 1 - Real.cos δ ≤ |δ| / 6 := by
      have h2 := Real.one_sub_sq_div_two_le_cos (x := δ)
      rw [← sq_abs] at h2
      nlinarith
    have h3 : 2 * π * √3 / 3 ≤ 4 := by nlinarith [sqrt3_pos]
    have h4 : 0 ≤ 1 - Real.cos δ := by linarith [Real.cos_le_one δ]
    nlinarith
  have hs1 : 4 * |δ| ≤ |2 * π * Real.sin δ| := by
    have h1 := Real.mul_abs_le_abs_sin (x := δ) (by linarith)
    rw [abs_mul, abs_of_pos Real.two_pi_pos]
    calc 4 * |δ| = 2 * π * (2 / π * |δ|) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 Real.two_pi_pos.le
  have hs2 : |2 * π * Real.sin δ| ≤ 2 * π * |δ| := by
    rw [abs_mul, abs_of_pos Real.two_pi_pos]
    exact mul_le_mul_of_nonneg_left Real.abs_sin_le_abs Real.two_pi_pos.le
  rw [ph_one]
  have ha := abs_sub_abs_le_abs_sub (2 * π * Real.sin δ) (2 * π * √3 / 3 * (1 - Real.cos δ))
  have hb := abs_sub (2 * π * √3 / 3 * (1 - Real.cos δ)) (2 * π * Real.sin δ)
  rw [abs_sub_comm, abs_of_nonneg hq0] at ha
  rw [abs_of_nonneg hq0] at hb
  constructor
  · linarith
  · nlinarith
theorem avgSymbol : AvgSymbol := by
  refine ⟨3, by norm_num, fun m δ hm => ?_⟩
  set p := geo m δ 0 * geo m δ 1 * geo m δ 2 with hp
  have hconj : (starRingEnd ℂ) p = p := by
    have h1 : (starRingEnd ℂ) (zt δ 0) ^ (m - 1) * (starRingEnd ℂ) (zt δ 1) ^ (m - 1) * (starRingEnd ℂ) (zt δ 2) ^ (m - 1) = 1 := by
      rw [← mul_pow, ← mul_pow, ← map_mul, ← map_mul, zt_prod, map_one, one_pow]
    rw [hp, map_mul, map_mul, conj_geo, conj_geo, conj_geo]
    linear_combination (geo m δ 0 * geo m δ 1 * geo m δ 2) * h1
  obtain ⟨r, hr⟩ := Complex.conj_eq_iff_real.1 hconj
  have g0 := norm_geo_le m hm δ 0
  have g1 := norm_geo_le m hm δ 1
  have g2 := norm_geo_le m hm δ 2
  have hr1 : |r| ≤ ‖geo m δ 1‖ := by
    have h1 : |r| = ‖geo m δ 0‖ * ‖geo m δ 1‖ * ‖geo m δ 2‖ := by
      rw [← norm_mul, ← norm_mul, ← hp, hr, Complex.norm_real, Real.norm_eq_abs]
    rw [h1]
    calc _ ≤ 1 * ‖geo m δ 1‖ * 1 := by gcongr
      _ = _ := by ring
  have hr2 : |r| ≤ 1 := hr1.trans g1
  have hsq : r ^ 2 = |r| ^ 2 := (sq_abs r).symm
  refine ⟨r ^ 2, ?_, sq_nonneg r, by rw [hsq]; nlinarith [abs_nonneg r], fun hf hδ => ?_⟩
  · rw [fm, ← hp, hr]
    push_cast
    ring
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 : 1 / 2 ≤ ‖geo m δ 1‖ := by
    rw [hsq] at hf
    nlinarith [abs_nonneg r]
  have h2 := norm_geo_mul_le m hm δ 1
  obtain ⟨h3, h4⟩ := ph_one_bounds hδ
  have h5 : 2 / π * |ph δ 1| ≤ ‖zt δ 1 - 1‖ := by
    rw [zt, Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_two]
    have h6 := Real.mul_abs_le_abs_sin (x := ph δ 1 / 2) (by rw [abs_div, abs_two]; linarith)
    rw [abs_div, abs_two] at h6
    linarith
  have h7 : 1 / 2 * |ph δ 1| ≤ 2 / π * |ph δ 1| := by
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]
    linarith [Real.pi_le_four]
  have h8 : m * ‖zt δ 1 - 1‖ ≤ 4 := by
    have : 0 ≤ m * ‖zt δ 1 - 1‖ := by positivity
    nlinarith
  rw [le_div_iff₀ hm']
  have h9 : 3 / 2 * |δ| ≤ ‖zt δ 1 - 1‖ := by linarith
  nlinarith
end
end E99Hoop.Lat
end

section -- E99Hoop.Wave.Pre
open scoped EuclideanGeometry
open Real
namespace E99Hoop
noncomputable section
structure PreWave (Φ : R2d → R2d → ℝ) (P : R2d) (C : ℝ) : Prop where
  odd : ∀ p q, Φ q p = -Φ p q
  bdd : ∀ p q, dist p q ≤ 2 → |Φ p q| ≤ C
  lip : ∀ p q p' q', dist p q ∈ Set.Icc (3 / 4) (5 / 4) → dist p' q' ∈ Set.Icc (3 / 4) (5 / 4) →
    |Φ p q - Φ p' q'| ≤ C * (dist p p' + dist q q')
  frame : ∀ p ∈ unitLattice 0 0, ∀ q ∈ unitLattice 0 0, dist p q = 1 → Φ p q = inner ℝ P (J (q - p))
  turned : ∀ θ : ℝ, 0 < tiltDist θ 0 →
    ∃ f : R2d → ℝ, (∀ z, |f z| ≤ C / tiltDist θ 0) ∧ ∀ (p : R2d) (m : ℤ), Φ p (p + e (θ + m * (π / 3))) = f (p + e (θ + m * (π / 3))) - f p
  chain : ∀ (z : ℕ → R2d) (t : ℕ → ℝ) (m : ℕ) (ζ : ℝ), 0 < ζ → (∀ j < m, z (j + 1) = z j + e (t j)) →
    (∀ i j, i ≤ j → j < m → t i ≤ t j) → (∀ j < m, t j ≤ t 0 + 2 * π) → (∀ j < m, ζ ≤ tiltDist (t j) 0) →
    ∀ ψ : ℕ → ℝ, |∑ j ∈ Finset.range m, ψ j * Φ (z j) (z (j + 1))| ≤
      C / ζ * (|ψ 0| + ∑ j ∈ Finset.range m, |ψ (j + 1) - ψ j|)
namespace PreWave
variable {Φ Ψ : R2d → R2d → ℝ} {P Q : R2d} {C D : ℝ}
theorem nonneg (h : PreWave Φ P C) : 0 ≤ C := (abs_nonneg _).trans (h.bdd 0 0 (by simp))
theorem mono (h : PreWave Φ P C) (hD : C ≤ D) : PreWave Φ P D where
  odd := h.odd
  bdd p q hpq := (h.bdd p q hpq).trans hD
  lip p q p' q' h1 h2 := (h.lip p q p' q' h1 h2).trans (mul_le_mul_of_nonneg_right hD (by positivity))
  frame := h.frame
  turned θ hθ := by
    obtain ⟨f, hf, h1⟩ := h.turned θ hθ
    exact ⟨f, fun z => (hf z).trans (div_le_div_of_nonneg_right hD hθ.le), h1⟩
  chain z t m ζ hζ h1 h2 h3 h4 ψ := (h.chain z t m ζ hζ h1 h2 h3 h4 ψ).trans
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hD hζ.le) (by positivity))
theorem zero : PreWave (fun _ _ => 0) 0 0 where
  odd _ _ := by simp
  bdd _ _ _ := by simp
  lip _ _ _ _ _ _ := by simp
  frame _ _ _ _ _ := by simp
  turned _ _ := ⟨fun _ => 0, by simp, by simp⟩
  chain _ _ _ _ _ _ _ _ _ _ := by simp
theorem add (h : PreWave Φ P C) (k : PreWave Ψ Q D) : PreWave (fun p q => Φ p q + Ψ p q) (P + Q) (C + D) where
  odd p q := by rw [h.odd, k.odd]; ring
  bdd p q hpq := (abs_add_le _ _).trans (add_le_add (h.bdd p q hpq) (k.bdd p q hpq))
  lip p q p' q' h1 h2 := by
    rw [add_sub_add_comm, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (h.lip p q p' q' h1 h2) (k.lip p q p' q' h1 h2))
  frame p hp q hq h1 := by rw [h.frame p hp q hq h1, k.frame p hp q hq h1, inner_add_left]
  turned θ hθ := by
    obtain ⟨f, hf, h1⟩ := h.turned θ hθ
    obtain ⟨g, hg, h2⟩ := k.turned θ hθ
    refine ⟨fun z => f z + g z, fun z => ?_, fun p m => ?_⟩
    · rw [add_div]
      exact (abs_add_le _ _).trans (add_le_add (hf z) (hg z))
    · rw [h1, h2]; ring
  chain z t m ζ hζ h1 h2 h3 h4 ψ := by
    simp only [mul_add, Finset.sum_add_distrib]
    rw [← mul_add, add_div, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (h.chain z t m ζ hζ h1 h2 h3 h4 ψ) (k.chain z t m ζ hζ h1 h2 h3 h4 ψ))
end PreWave
namespace WaveCoef
variable (w : WaveCoef)
def coefA : ℝ := ∑ j ∈ Finset.range w.deg, (‖w.α j‖ + ‖w.β j‖)
def coefL : ℝ := ∑ j ∈ Finset.range w.deg, ((6 * (j + 1) : ℕ) : ℝ) * (‖w.α j‖ + ‖w.β j‖)
theorem coefA_nonneg : 0 ≤ w.coefA := Finset.sum_nonneg fun _ _ => by positivity
theorem coefL_nonneg : 0 ≤ w.coefL := Finset.sum_nonneg fun _ _ => by positivity
theorem one_le_inv_of_tilt {t ζ : ℝ} (hζ : 0 < ζ) (h : ζ ≤ tiltDist t 0) : 1 ≤ 1 / ζ := by
  rw [le_div_iff₀ hζ, one_mul]
  have := tiltDist_le_pi_div_six t 0
  linarith [Real.pi_lt_four]
theorem norm_kappa_le' (t : ℝ) : ‖w.kappa t‖ ≤ ‖w.c‖ * |cot3 t| + w.coefA := by
  rw [kappa]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => (norm_add_le _ _).trans (add_le_add ?_ ?_))
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_sin_le_one _)
theorem norm_kappa_le {t ζ : ℝ} (hζ : 0 < ζ) (h : ζ ≤ tiltDist t 0) : ‖w.kappa t‖ ≤ (‖w.c‖ + w.coefA) * (1 / ζ) := by
  refine (w.norm_kappa_le' t).trans ?_
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (abs_cot3_le' hζ h) (norm_nonneg _))
    (le_mul_of_one_le_right w.coefA_nonneg (one_le_inv_of_tilt hζ h))
theorem norm_kappa_sub_le (s t : ℝ) : ‖w.kappa t - w.kappa s‖ ≤ ‖w.c‖ * |cot3 t - cot3 s| + w.coefL * |t - s| := by
  have h1 : w.kappa t - w.kappa s = w.c * ((cot3 t - cot3 s : ℝ) : ℂ) + ∑ j ∈ Finset.range w.deg,
      (w.α j * ((Real.cos ((6 * (j + 1) : ℕ) * t) - Real.cos ((6 * (j + 1) : ℕ) * s) : ℝ) : ℂ) +
        w.β j * ((Real.sin ((6 * (j + 1) : ℕ) * t) - Real.sin ((6 * (j + 1) : ℕ) * s) : ℝ) : ℂ)) := by
    rw [kappa, kappa, add_sub_add_comm, ← Finset.sum_sub_distrib]
    congr 1
    · push_cast; ring
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.ofReal_sub, Complex.ofReal_sub]
      ring
  rw [h1]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  · rw [coefL, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => (norm_add_le _ _).trans ?_)
    have hn : ∀ x y : ℝ, |((6 * (j + 1) : ℕ) : ℝ) * x - ((6 * (j + 1) : ℕ) : ℝ) * y| = ((6 * (j + 1) : ℕ) : ℝ) * |x - y| := fun x y => by
      rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have hc := Real.abs_cos_sub_cos_le (((6 * (j + 1) : ℕ) : ℝ) * t) (((6 * (j + 1) : ℕ) : ℝ) * s)
    have hs := Real.abs_sin_sub_sin_le (((6 * (j + 1) : ℕ) : ℝ) * t) (((6 * (j + 1) : ℕ) : ℝ) * s)
    rw [hn] at hc hs
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    calc _ ≤ ‖w.α j‖ * (((6 * (j + 1) : ℕ) : ℝ) * |t - s|) + ‖w.β j‖ * (((6 * (j + 1) : ℕ) : ℝ) * |t - s|) := add_le_add (mul_le_mul_of_nonneg_left hc (norm_nonneg _)) (mul_le_mul_of_nonneg_left hs (norm_nonneg _))
      _ = _ := by ring
theorem sum_norm_kappa_sub_le {ζ : ℝ} (hζ : 0 < ζ) (t : ℕ → ℝ) (n : ℕ) (hmono : ∀ j < n, t j ≤ t (j + 1))
    (hturn : t n ≤ t 0 + 2 * π) (hd : ∀ j ≤ n, ζ ≤ tiltDist (t j) 0) :
    ∑ j ∈ Finset.range n, ‖w.kappa (t (j + 1)) - w.kappa (t j)‖ ≤ (26 * ‖w.c‖ + 2 * π * w.coefL) * (1 / ζ) := by
  have h1 := sum_abs_cot3_sub_le hζ t n hmono hturn hd
  have h2 : ∑ j ∈ Finset.range n, |t (j + 1) - t j| ≤ 2 * π := by
    have : ∑ j ∈ Finset.range n, |t (j + 1) - t j| = ∑ j ∈ Finset.range n, (t (j + 1) - t j) :=
      Finset.sum_congr rfl fun j hj => abs_of_nonneg (sub_nonneg.2 (hmono j (Finset.mem_range.1 hj)))
    rw [this, Finset.sum_range_sub]
    linarith
  calc _ ≤ ∑ j ∈ Finset.range n, (‖w.c‖ * |cot3 (t (j + 1)) - cot3 (t j)| + w.coefL * |t (j + 1) - t j|) :=
        Finset.sum_le_sum fun j _ => w.norm_kappa_sub_le _ _
    _ = ‖w.c‖ * ∑ j ∈ Finset.range n, |cot3 (t (j + 1)) - cot3 (t j)| + w.coefL * ∑ j ∈ Finset.range n, |t (j + 1) - t j| := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ ‖w.c‖ * (26 / ζ) + w.coefL * (2 * π) := add_le_add (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)) (mul_le_mul_of_nonneg_left h2 w.coefL_nonneg)
    _ ≤ ‖w.c‖ * (26 / ζ) + w.coefL * (2 * π) * (1 / ζ) := add_le_add le_rfl (le_mul_of_one_le_right (mul_nonneg w.coefL_nonneg (by positivity)) (one_le_inv_of_tilt hζ (hd 0 (Nat.zero_le _))))
    _ = _ := by ring
theorem abs_re_div_two_I_le (x : ℂ) : |(x / (2 * Complex.I)).re| ≤ ‖x‖ := by
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat]
  linarith [norm_nonneg x]
theorem phi_turned {θ : ℝ} (hθ : 0 < tiltDist θ 0) :
    ∃ f : R2d → ℝ, (∀ z, |f z| ≤ (‖w.c‖ + w.coefA) / tiltDist θ 0) ∧
      ∀ (p : R2d) (m : ℤ), w.phi p (p + e (θ + m * (π / 3))) = f (p + e (θ + m * (π / 3))) - f p := by
  refine ⟨fun z => (w.kappa θ * w.E z / (2 * Complex.I)).re, fun z => ?_, fun p m => ?_⟩
  · refine (abs_re_div_two_I_le _).trans ?_
    rw [norm_mul, norm_E, mul_one, div_eq_mul_one_div]
    exact w.norm_kappa_le hθ le_rfl
  · have ht : Real.sin (3 * (θ + m * (π / 3))) ≠ 0 := fun h => sin_three_ne_zero hθ ((sin_three_add_int θ m).1 h)
    rw [w.phi_step p ht, kappa_add_int, ← Complex.sub_re]
    congr 1
    ring
theorem phi_chain (z : ℕ → R2d) (t : ℕ → ℝ) (m : ℕ) (ζ : ℝ) (hζ : 0 < ζ) (hz : ∀ j < m, z (j + 1) = z j + e (t j))
    (hmono : ∀ i j, i ≤ j → j < m → t i ≤ t j) (hturn : ∀ j < m, t j ≤ t 0 + 2 * π) (hd : ∀ j < m, ζ ≤ tiltDist (t j) 0) (ψ : ℕ → ℝ) :
    |∑ j ∈ Finset.range m, ψ j * w.phi (z j) (z (j + 1))| ≤
      (3 * (‖w.c‖ + w.coefA) + (26 * ‖w.c‖ + 2 * π * w.coefL)) / ζ * (|ψ 0| + ∑ j ∈ Finset.range m, |ψ (j + 1) - ψ j|) := by
  have hc0 := norm_nonneg w.c
  have hA0 := w.coefA_nonneg
  have hL0 := w.coefL_nonneg
  have hS : 0 ≤ (3 * (‖w.c‖ + w.coefA) + (26 * ‖w.c‖ + 2 * π * w.coefL)) / ζ := by positivity
  cases m with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, abs_zero]
    positivity
  | succ n =>
    have h1 : ∑ j ∈ Finset.range (n + 1), ψ j * w.phi (z j) (z (j + 1)) =
        ((∑ j ∈ Finset.range (n + 1), (ψ j * w.kappa (t j)) * (w.E (z (j + 1)) - w.E (z j))) / (2 * Complex.I)).re := by
      rw [Finset.sum_div, Complex.re_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj := Finset.mem_range.1 hj
      rw [hz j hj, w.phi_step _ (sin_three_ne_zero (hζ.trans_le (hd j hj))), ← Complex.re_ofReal_mul]
      congr 1
      ring
    rw [h1]
    refine (abs_re_div_two_I_le _).trans ?_
    have h2 := norm_abel_weight_le (fun j => w.kappa (t j)) (fun j => w.E (z j)) (fun j => (w.norm_E _).le) ψ n
      (fun j hj => w.norm_kappa_le hζ (hd j (Nat.lt_succ_of_le hj)))
      (w.sum_norm_kappa_sub_le hζ t n (fun j hj => hmono j (j + 1) (Nat.le_succ j) (Nat.succ_lt_succ hj)) (hturn n (Nat.lt_succ_self n))
        fun j hj => hd j (Nat.lt_succ_of_le hj))
    refine h2.trans ?_
    rw [show 3 * ((‖w.c‖ + w.coefA) * (1 / ζ)) + (26 * ‖w.c‖ + 2 * π * w.coefL) * (1 / ζ) =
      (3 * (‖w.c‖ + w.coefA) + (26 * ‖w.c‖ + 2 * π * w.coefL)) / ζ by ring]
    refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hS
    rw [Finset.sum_range_succ]
    linarith [abs_nonneg (ψ (n + 1) - ψ n)]
theorem exists_preWave : ∃ C, PreWave w.phi w.vecP C := by
  obtain ⟨M, hM0, hM⟩ := w.exists_phi_bdd
  obtain ⟨K, hK0, hK⟩ := w.exists_phi_lip
  have hc0 := norm_nonneg w.c
  have hA0 := w.coefA_nonneg
  have hL0 := w.coefL_nonneg
  set T := 3 * (‖w.c‖ + w.coefA) + (26 * ‖w.c‖ + 2 * π * w.coefL) with hT
  have hL1 : 0 ≤ 2 * π * w.coefL := by positivity
  have hT0 : 0 ≤ T := by linarith
  refine ⟨M + K + T, ⟨fun p q => w.phi_neg p q, fun p q h => (hM p q h).trans (by linarith), fun p q p' q' h h' => ?_,
    fun p hp q hq h => w.phi_frame hp hq h, fun θ hθ => ?_, fun z t m ζ hζ h1 h2 h3 h4 ψ => ?_⟩⟩
  · exact (hK p q p' q' h h').trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · obtain ⟨f, hf, h1⟩ := w.phi_turned hθ
    exact ⟨f, fun z => (hf z).trans (div_le_div_of_nonneg_right (by linarith) hθ.le), h1⟩
  · exact (w.phi_chain z t m ζ hζ h1 h2 h3 h4 ψ).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) hζ.le) (by positivity))
end WaveCoef
def tablePhi (ws : List WaveCoef) (p q : R2d) : ℝ := (ws.map fun w => w.phi p q).sum
def tableP (ws : List WaveCoef) : R2d := (ws.map fun w => w.vecP).sum
theorem exists_preWave_table (ws : List WaveCoef) : ∃ C, PreWave (tablePhi ws) (tableP ws) C := by
  induction ws with
  | nil => exact ⟨0, PreWave.zero⟩
  | cons w ws ih =>
    obtain ⟨C, hC⟩ := w.exists_preWave
    obtain ⟨D, hD⟩ := ih
    have h1 : tablePhi (w :: ws) = fun p q => w.phi p q + tablePhi ws p q := by
      funext p q
      simp [tablePhi]
    have h2 : tableP (w :: ws) = w.vecP + tableP ws := by simp [tableP]
    rw [h1, h2]
    exact ⟨C + D, hC.add hD⟩
end
end E99Hoop
end
