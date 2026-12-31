import Mathlib
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.SphereGeom
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.NewtonShell
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.EqualAreaChart
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ShortKernel
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.NewtonianBase
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.TruncatedCount
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.TruncatedBivariate
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ChartPullback
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.BoxKernel
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.BoxKernelAbs
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.BoxEnergy

noncomputable section

open Set Function Metric MeasureTheory Real Filter
open scoped Topology Pointwise ENNReal NNReal BigOperators ContDiff
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.EqualAreaChart
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ShortKernel
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.TruncatedBivariate
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ChartPullback
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.BoxKernel
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.BoxKernelAbs
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.BoxEnergy

namespace Conjectures.EdgePublic.GeoNewtonianCapEndpoint.CompetitorShift

/-! ### Section 1: Volume-Preserving Linear Maps and Lattice Shift-Averaging Identities -/

/-- A continuous linear equivalence of `Ed d` with `det = 1` preserves Lebesgue measure. -/
lemma measurePreserving_of_det_eq_one {d : ℕ} (T : Ed d ≃L[ℝ] Ed d)
    (hdet : LinearMap.det T.toLinearMap = 1) :
    MeasurePreserving T volume volume := by
  refine ⟨T.continuous.measurable, ?_⟩
  have hne : LinearMap.det T.toLinearMap ≠ 0 := by rw [hdet]; exact one_ne_zero
  have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar (μ := (volume : Measure (Ed d))) hne
  rw [hdet, inv_one, abs_one, ENNReal.ofReal_one, one_smul] at hmap
  exact hmap

/-- Integral change of variables under an affine map `u ↦ z0 + T u` with `det T = 1`. -/
lemma integral_comp_affine_det_one {d : ℕ} (T : Ed d ≃L[ℝ] Ed d)
    (hdet : LinearMap.det T.toLinearMap = 1) (z0 : Ed d) (f : Ed d → ℝ) :
    ∫ u : Ed d, f (z0 + T u) ∂volume = ∫ x : Ed d, f x ∂volume := by
  have hmp := measurePreserving_of_det_eq_one T hdet
  have h1 : ∫ u : Ed d, f (z0 + T u) ∂volume = ∫ y : Ed d, f (z0 + y) ∂volume :=
    hmp.integral_comp' (f := T.toHomeomorph.toMeasurableEquiv) (g := fun y => f (z0 + y))
  rw [h1]
  exact integral_add_left_eq_self f z0

/-- Lattice vector `W * ℓ ∈ Ed d` for `ℓ : Fin d → ℤ`. -/
def latVec (d : ℕ) (W : ℝ) (ℓ : Fin d → ℤ) : Ed d :=
  WithLp.toLp 2 (fun i : Fin d => W * (ℓ i : ℝ))

@[simp] lemma latVec_apply (d : ℕ) (W : ℝ) (ℓ : Fin d → ℤ) (i : Fin d) :
    (latVec d W ℓ).ofLp i = W * (ℓ i : ℝ) := rfl

lemma latVec_add (d : ℕ) (W : ℝ) (ℓ₁ ℓ₂ : Fin d → ℤ) :
    latVec d W (ℓ₁ + ℓ₂) = latVec d W ℓ₁ + latVec d W ℓ₂ := by
  ext i; simp [latVec, mul_add]

lemma latVec_sub (d : ℕ) (W : ℝ) (ℓ₁ ℓ₂ : Fin d → ℤ) :
    latVec d W (ℓ₁ - ℓ₂) = latVec d W ℓ₁ - latVec d W ℓ₂ := by
  ext i; simp [latVec, mul_sub]

lemma latVec_zero (d : ℕ) (W : ℝ) : latVec d W 0 = 0 := by
  ext i; simp [latVec]

/-- Finite integer lattice cube `[-K, K]^d`. -/
def latFinset (d K : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(K : ℤ)) (K : ℤ))

lemma mem_latFinset_iff {d K : ℕ} {ℓ : Fin d → ℤ} :
    ℓ ∈ latFinset d K ↔ ∀ i : Fin d, -(K : ℤ) ≤ ℓ i ∧ ℓ i ≤ (K : ℤ) := by
  simp [latFinset, Fintype.mem_piFinset, Finset.mem_Icc]

lemma card_latFinset (d K : ℕ) : (latFinset d K).card = (2 * K + 1) ^ d := by
  simp only [latFinset, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  rw [Int.card_Icc]
  omega

/-- Unique tiling of `Ed d` by translates `latVec d W ℓ + [0, W)^d`. -/
lemma lattice_tile_unique {d : ℕ} {W : ℝ} (hW : 0 < W) (y : Ed d) :
    ∃! p : (Fin d → ℤ) × Ed d, p.2 ∈ boxSet d 0 W ∧ y = latVec d W p.1 + p.2 := by
  let ℓ0 : Fin d → ℤ := fun i => ⌊y.ofLp i / W⌋
  let ω0 : Ed d := WithLp.toLp 2 (fun i => y.ofLp i - W * (ℓ0 i : ℝ))
  have hω0 : ω0 ∈ boxSet d 0 W := by
    intro i
    simp only [ω0, zero_add, PiLp.zero_apply]
    have h1 : (ℓ0 i : ℝ) ≤ y.ofLp i / W := Int.floor_le _
    have h2 : y.ofLp i / W < (ℓ0 i : ℝ) + 1 := Int.lt_floor_add_one _
    rw [le_div_iff₀ hW] at h1
    rw [div_lt_iff₀ hW] at h2
    exact ⟨by linarith, by linarith⟩
  have hy0 : y = latVec d W ℓ0 + ω0 := by
    ext i; simp [latVec, ω0]
  refine ⟨(ℓ0, ω0), ⟨hω0, hy0⟩, ?_⟩
  rintro ⟨ℓ, v_sh⟩ ⟨hω, hy⟩
  have hℓ : ℓ = ℓ0 := by
    ext i
    have hci : y.ofLp i = W * (ℓ i : ℝ) + v_sh.ofLp i := by
      have := congrArg (fun v : Ed d => v.ofLp i) hy; simpa [latVec] using this
    have hωi := hω i
    simp only [PiLp.zero_apply, zero_add] at hωi
    have hlo : (ℓ i : ℝ) ≤ y.ofLp i / W := (le_div_iff₀ hW).mpr (by linarith)
    have hhi : y.ofLp i / W < (ℓ i : ℝ) + 1 := (div_lt_iff₀ hW).mpr (by linarith)
    exact (Int.floor_eq_iff.mpr ⟨hlo, hhi⟩).symm
  subst hℓ
  have hω_eq : v_sh = ω0 := by
    have : latVec d W ℓ0 + v_sh = latVec d W ℓ0 + ω0 := hy.symm.trans hy0
    exact add_left_cancel this
  rw [hω_eq]

/-- Coordinatewise `ℓ_∞` bound on `v ∈ Ed d` from Euclidean norm. -/
lemma abs_coord_le_norm {d : ℕ} (v : Ed d) (i : Fin d) : |v.ofLp i| ≤ ‖v‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i

/-- Norm bound on `v ∈ Ed d` from uniform coordinate bound `|v_i| ≤ M`. -/
lemma norm_le_of_coord_le {d : ℕ} {v : Ed d} {M : ℝ} (hM : 0 ≤ M)
    (hv : ∀ i : Fin d, |v.ofLp i| ≤ M) : ‖v‖ ≤ (d : ℝ) * M := by
  have hsq : ‖v‖ ^ 2 ≤ ((d : ℝ) * M) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have h1 : ∑ i : Fin d, ‖v.ofLp i‖ ^ 2 ≤ ∑ _i : Fin d, M ^ 2 :=
      Finset.sum_le_sum fun i _ => by
        rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hv i) 2
    have h2 : ∑ _i : Fin d, M ^ 2 = (d : ℝ) * M ^ 2 := by simp
    have h3 : (d : ℝ) * M ^ 2 ≤ (d : ℝ) ^ 2 * M ^ 2 := by
      by_cases hd0 : d = 0
      · subst hd0; simp
      · have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hd0)
        exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg M)
    have h4 : ((d : ℝ) * M) ^ 2 = (d : ℝ) ^ 2 * M ^ 2 := by ring
    linarith
  nlinarith [norm_nonneg v, mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hM]

/-- If `z_D + T (p0 + latVec W ℓ + v_sh) ∈ boxSet d z_D W` with `v_sh ∈ [0, W)^d`,
`‖T.symm‖ ≤ 2`, and `‖p0‖ ≤ R_p * W`, then `ℓ ∈ latFinset d K` for `K ≥ R_p + 3 d + 2`. -/
lemma lat_mem_of_mem_box {d : ℕ} {W R_p : ℝ} {K : ℕ} (hW : 0 < W) (_hRp : 0 ≤ R_p)
    (T : Ed d ≃L[ℝ] Ed d) (hTinv : ‖T.symm.toContinuousLinearMap‖ ≤ 2)
    {z_D p0 v_sh : Ed d} {ℓ : Fin d → ℤ} (hp0 : ‖p0‖ ≤ R_p * W) (hω : v_sh ∈ boxSet d 0 W)
    (hmem : z_D + T (p0 + latVec d W ℓ + v_sh) ∈ boxSet d z_D W)
    (hK : R_p + 3 * (d : ℝ) ≤ (K : ℝ)) :
    ℓ ∈ latFinset d K := by
  have hTu : ‖T (p0 + latVec d W ℓ + v_sh)‖ ≤ (d : ℝ) * W := by
    refine norm_le_of_coord_le hW.le fun i => ?_
    have hi := hmem i
    have hsub : (T (p0 + latVec d W ℓ + v_sh)).ofLp i =
        (z_D + T (p0 + latVec d W ℓ + v_sh)).ofLp i - z_D.ofLp i := by simp
    rw [hsub, abs_le]; exact ⟨by linarith, by linarith⟩
  have hu : ‖p0 + latVec d W ℓ + v_sh‖ ≤ 2 * (d : ℝ) * W := by
    calc ‖p0 + latVec d W ℓ + v_sh‖ = ‖T.symm.toContinuousLinearMap (T (p0 + latVec d W ℓ + v_sh))‖ :=
          congrArg norm (T.symm_apply_apply _).symm
      _ ≤ ‖T.symm.toContinuousLinearMap‖ * ‖T (p0 + latVec d W ℓ + v_sh)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 2 * ((d : ℝ) * W) := mul_le_mul hTinv hTu (norm_nonneg _) (by norm_num)
      _ = 2 * (d : ℝ) * W := by ring
  have hω_norm : ‖v_sh‖ ≤ (d : ℝ) * W := by
    refine norm_le_of_coord_le hW.le fun i => ?_
    have hi := hω i; simp only [PiLp.zero_apply, zero_add] at hi
    rw [abs_le]; exact ⟨by linarith, by linarith⟩
  have hlat : ‖latVec d W ℓ‖ ≤ (R_p + 3 * (d : ℝ)) * W := by
    have heq : latVec d W ℓ = (p0 + latVec d W ℓ + v_sh) - p0 - v_sh := by
      ext i; simp only [WithLp.ofLp_add, WithLp.ofLp_sub, Pi.add_apply, Pi.sub_apply]; ring
    calc ‖latVec d W ℓ‖ = ‖(p0 + latVec d W ℓ + v_sh) - p0 - v_sh‖ := congrArg norm heq
      _ ≤ ‖(p0 + latVec d W ℓ + v_sh) - p0‖ + ‖v_sh‖ := norm_sub_le _ _
      _ ≤ (‖p0 + latVec d W ℓ + v_sh‖ + ‖p0‖) + ‖v_sh‖ := add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ (2 * (d : ℝ) * W + R_p * W) + (d : ℝ) * W := by linarith only [hu, hp0, hω_norm]
      _ = (R_p + 3 * (d : ℝ)) * W := by ring
  rw [mem_latFinset_iff]
  intro i
  have hci : W * |(ℓ i : ℝ)| ≤ (R_p + 3 * (d : ℝ)) * W := by
    have h1 := abs_coord_le_norm (latVec d W ℓ) i
    rw [latVec_apply, abs_mul, abs_of_pos hW] at h1
    exact h1.trans hlat
  have habs : |(ℓ i : ℝ)| ≤ (K : ℝ) := by
    rw [mul_comm W] at hci
    have h2 : |(ℓ i : ℝ)| ≤ R_p + 3 * (d : ℝ) := le_of_mul_le_mul_right hci hW
    linarith
  have hlr := abs_le.mp habs
  exact ⟨by exact_mod_cast hlr.1, by exact_mod_cast hlr.2⟩

/-- Exact shift-averaging identity over `[0, W)^d` for a single point periodized by `T(W ℤ^d)`. -/
theorem integral_sum_lattice_box_eq {d : ℕ} {W R_p : ℝ} {K : ℕ} (hW : 0 < W) (hRp : 0 ≤ R_p)
    (T : Ed d ≃L[ℝ] Ed d) (hdet : LinearMap.det T.toLinearMap = 1)
    (hTinv : ‖T.symm.toContinuousLinearMap‖ ≤ 2)
    (z_D p0 : Ed d) (hp0 : ‖p0‖ ≤ R_p * W) (hK : R_p + 3 * (d : ℝ) ≤ (K : ℝ))
    {f : Ed d → ℝ} (hf : IntegrableOn f (boxSet d z_D W) volume) :
    let _ := Classical.decPred (fun x : Ed d => x ∈ boxSet d z_D W)
    ∫ v_sh in boxSet d 0 W,
      (∑ ℓ ∈ latFinset d K,
        if z_D + T (p0 + latVec d W ℓ + v_sh) ∈ boxSet d z_D W
        then f (z_D + T (p0 + latVec d W ℓ + v_sh)) else 0) ∂volume =
    ∫ x in boxSet d z_D W, f x ∂volume := by
  classical
  let D : Set (Ed d) := boxSet d z_D W
  let Q : Set (Ed d) := boxSet d 0 W
  have hDm : MeasurableSet D := measurableSet_boxSet d z_D W
  have hQm : MeasurableSet Q := measurableSet_boxSet d 0 W
  let g : Ed d → ℝ := fun u => if z_D + T u ∈ D then f (z_D + T u) else 0
  have hg_int : Integrable g volume := by
    have hind : Integrable (Set.indicator D f) volume := (integrable_indicator_iff hDm).mpr hf
    have hmp := (measurePreserving_add_left (volume : Measure (Ed d)) z_D).comp
      (measurePreserving_of_det_eq_one T hdet)
    -- Direct composition via `MeasurePreserving.integrable_comp_emb`
    have hemb : MeasurableEmbedding (fun u : Ed d => z_D + T u) :=
      (T.toHomeomorph.trans (Homeomorph.addLeft z_D)).measurableEmbedding
    have h1 := (hmp.integrable_comp_emb hemb).mpr hind
    refine h1.congr (Eventually.of_forall fun u => ?_)
    by_cases hu : z_D + T u ∈ D <;> simp [g, Set.indicator, hu]
  let U : (Fin d → ℤ) → Set (Ed d) := fun ℓ => (fun v_sh => p0 + latVec d W ℓ + v_sh) '' Q
  have hUm : ∀ ℓ, MeasurableSet (U ℓ) := fun ℓ => by
    have heq : U ℓ = (fun u => u - (p0 + latVec d W ℓ)) ⁻¹' Q := by
      ext u; simp only [U, mem_image, mem_preimage]
      exact ⟨fun ⟨v_sh, hω, h⟩ => h ▸ by simpa using hω, fun hu => ⟨u - (p0 + latVec d W ℓ), hu, by abel⟩⟩
    rw [heq]; exact hQm.preimage (continuous_id.sub continuous_const).measurable
  have hdisj : (latFinset d K : Set (Fin d → ℤ)).PairwiseDisjoint U := fun ℓ₁ _ ℓ₂ _ hne =>
    Set.disjoint_left.mpr fun u hu₁ hu₂ => by
      rcases hu₁ with ⟨v_sh₁, hω₁, h1⟩; rcases hu₂ with ⟨v_sh₂, hω₂, h2⟩
      dsimp only at h1 h2
      have huniq := (lattice_tile_unique hW (u - p0)).unique
        (show (ℓ₁, v_sh₁).2 ∈ Q ∧ u - p0 = latVec d W ℓ₁ + v_sh₁ from
          ⟨hω₁, by rw [← h1, add_assoc, add_sub_cancel_left]⟩)
        (show (ℓ₂, v_sh₂).2 ∈ Q ∧ u - p0 = latVec d W ℓ₂ + v_sh₂ from
          ⟨hω₂, by rw [← h2, add_assoc, add_sub_cancel_left]⟩)
      exact hne (congrArg Prod.fst huniq)
  have hterm_eq : ∀ ℓ ∈ latFinset d K,
      ∫ v_sh in Q, g (p0 + latVec d W ℓ + v_sh) ∂volume = ∫ u in U ℓ, g u ∂volume := fun ℓ _ => by
    have hshift := integral_add_left_eq_self (μ := volume) (fun u => Set.indicator (U ℓ) g u) (p0 + latVec d W ℓ)
    rw [← integral_indicator hQm, ← integral_indicator (hUm ℓ), ← hshift]
    congr 1; funext v_sh
    by_cases hω : v_sh ∈ Q
    · have hmem : p0 + latVec d W ℓ + v_sh ∈ U ℓ := ⟨v_sh, hω, rfl⟩
      rw [Set.indicator_of_mem hω, Set.indicator_of_mem hmem]
    · have hnot : p0 + latVec d W ℓ + v_sh ∉ U ℓ := by
        rintro ⟨v_sh', hω', h⟩
        exact hω (add_left_cancel h ▸ hω')
      rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hnot]
  have hbiUnion_int : ∀ s : Finset (Fin d → ℤ), (s : Set (Fin d → ℤ)).PairwiseDisjoint U →
      ∫ u in ⋃ ℓ ∈ s, U ℓ, g u ∂volume = ∑ ℓ ∈ s, ∫ u in U ℓ, g u ∂volume := by
    intro s
    induction s using Finset.induction with
    | empty => intro _; simp
    | @insert a s ha ih =>
      intro hpd
      have hpd_s : (s : Set (Fin d → ℤ)).PairwiseDisjoint U := fun x hx y hy hxy =>
        hpd (Finset.mem_insert_of_mem hx) (Finset.mem_insert_of_mem hy) hxy
      have hdisj_as : Disjoint (U a) (⋃ ℓ ∈ s, U ℓ) :=
        Set.disjoint_iUnion₂_right.mpr fun ℓ hℓ =>
          hpd (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hℓ) (fun h => ha (h ▸ hℓ))
      have hU_eq : (⋃ ℓ ∈ insert a s, U ℓ) = U a ∪ ⋃ ℓ ∈ s, U ℓ := by
        ext u; simp [Set.mem_iUnion]
      rw [hU_eq, setIntegral_union hdisj_as (Finset.measurableSet_biUnion s fun ℓ _ => hUm ℓ)
        hg_int.integrableOn hg_int.integrableOn, Finset.sum_insert ha, ih hpd_s]
  have hsum_int : ∫ v_sh in Q, (∑ ℓ ∈ latFinset d K, g (p0 + latVec d W ℓ + v_sh)) ∂volume =
      ∫ u in ⋃ ℓ ∈ latFinset d K, U ℓ, g u ∂volume := by
    rw [integral_finsetSum _ fun ℓ _ => by
      have hshift : Integrable (fun v_sh => g (p0 + latVec d W ℓ + v_sh)) volume :=
        hg_int.comp_add_left (p0 + latVec d W ℓ)
      exact hshift.integrableOn]
    rw [Finset.sum_congr rfl hterm_eq, ← hbiUnion_int (latFinset d K) hdisj]
  have hsupp_U : ∀ u : Ed d, z_D + T u ∈ D → u ∈ ⋃ ℓ ∈ latFinset d K, U ℓ := fun u hu => by
    obtain ⟨⟨ℓ, v_sh⟩, ⟨hω, hdecomp⟩, _⟩ := lattice_tile_unique hW (u - p0)
    have hu_eq : u = p0 + latVec d W ℓ + v_sh := by rw [← add_sub_cancel p0 u, hdecomp]; abel
    have hℓK : ℓ ∈ latFinset d K :=
      lat_mem_of_mem_box hW hRp T hTinv hp0 hω (hu_eq ▸ hu) hK
    exact Set.mem_biUnion hℓK ⟨v_sh, hω, hu_eq.symm⟩
  have hU_eq_univ : ∫ u in ⋃ ℓ ∈ latFinset d K, U ℓ, g u ∂volume = ∫ u : Ed d, g u ∂volume := by
    rw [← integral_indicator (Finset.measurableSet_biUnion _ fun ℓ _ => hUm ℓ)]
    congr 1; funext u
    by_cases hu : z_D + T u ∈ D
    · simp [Set.indicator, hsupp_U u hu]
    · by_cases hmem : u ∈ ⋃ ℓ ∈ latFinset d K, U ℓ <;> simp [Set.indicator, g, hu, hmem]
  calc ∫ v_sh in Q, (∑ ℓ ∈ latFinset d K, g (p0 + latVec d W ℓ + v_sh)) ∂volume
      = ∫ u in ⋃ ℓ ∈ latFinset d K, U ℓ, g u ∂volume := hsum_int
    _ = ∫ u : Ed d, g u ∂volume := hU_eq_univ
    _ = ∫ x : Ed d, (if x ∈ D then f x else 0) ∂volume :=
        integral_comp_affine_det_one T hdet z_D (fun x => if x ∈ D then f x else 0)
    _ = ∫ x in D, f x ∂volume := by
        rw [← integral_indicator hDm]; rfl

/-! ### Section 2: Box Boundary-Layer Volume, Margin Packing, and Cross-Boundary Short-Kernel Bounds -/

/-- Volume of the boundary-shift difference `D \ (D + v)` of a `W`-box is at most `2 d W^(d - 1) ‖v‖`. -/
lemma volume_boxSet_diff_translate_le {d : ℕ} (hd : 1 ≤ d) (z0 v : Ed d) {W : ℝ} (hW : 0 ≤ W) :
    (volume (boxSet d z0 W \ {x : Ed d | x - v ∈ boxSet d z0 W})).toReal ≤
      2 * (d : ℝ) * W ^ (d - 1) * ‖v‖ := by
  let D := boxSet d z0 W
  let S_lo : Fin d → Set (Ed d) := fun i =>
    {x : Ed d | (∀ j : Fin d, z0.ofLp j ≤ x.ofLp j ∧ x.ofLp j < z0.ofLp j + W) ∧
      x.ofLp i < z0.ofLp i + min W ‖v‖}
  let S_hi : Fin d → Set (Ed d) := fun i =>
    {x : Ed d | (∀ j : Fin d, z0.ofLp j ≤ x.ofLp j ∧ x.ofLp j < z0.ofLp j + W) ∧
      z0.ofLp i + W - min W ‖v‖ ≤ x.ofLp i}
  have hcov : D \ {x : Ed d | x - v ∈ D} ⊆ (⋃ i : Fin d, S_lo i) ∪ (⋃ i : Fin d, S_hi i) := by
    intro x ⟨hxD, hnot⟩
    simp only [mem_ofPred_eq, D, boxSet, not_forall] at hnot
    obtain ⟨i, hi⟩ := hnot
    have hvi : |v.ofLp i| ≤ ‖v‖ := abs_coord_le_norm v i
    have hvi_b := abs_le.mp hvi
    have hxi := hxD i
    by_cases hlt : (x - v).ofLp i < z0.ofLp i
    · refine Or.inl (Set.mem_iUnion.mpr ⟨i, hxD, ?_⟩)
      simp only [PiLp.sub_apply] at hlt
      rcases le_total W ‖v‖ with hWv | hvW
      · rw [min_eq_left hWv]; linarith
      · rw [min_eq_right hvW]; linarith
    · push Not at hlt
      have hge : z0.ofLp i + W ≤ (x - v).ofLp i := by
        by_contra hlt2; push Not at hlt2; exact hi ⟨hlt, hlt2⟩
      refine Or.inr (Set.mem_iUnion.mpr ⟨i, hxD, ?_⟩)
      simp only [PiLp.sub_apply] at hge
      have h1 : z0.ofLp i + W - W ≤ x.ofLp i := by linarith
      have h2 : z0.ofLp i + W - ‖v‖ ≤ x.ofLp i := by linarith
      rcases le_total W ‖v‖ with hWv | hvW
      · rwa [min_eq_left hWv]
      · rwa [min_eq_right hvW]
  have hslab_vol : ∀ (a b : Fin d → ℝ), (∀ j, a j ≤ b j) →
      volume {x : Ed d | ∀ j : Fin d, a j ≤ x.ofLp j ∧ x.ofLp j < b j} =
        ENNReal.ofReal (∏ j : Fin d, (b j - a j)) := fun a b hab => by
    let Q_pi : Set (Fin d → ℝ) := Set.univ.pi fun j => Set.Ico (a j) (b j)
    have hpre : {x : Ed d | ∀ j : Fin d, a j ≤ x.ofLp j ∧ x.ofLp j < b j} =
        (WithLp.ofLp : Ed d → Fin d → ℝ) ⁻¹' Q_pi := by
      ext x; simp [Q_pi, Set.mem_pi, Set.mem_Ico]
    rw [hpre, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
      (MeasurableSet.univ_pi fun _ => measurableSet_Ico).nullMeasurableSet,
      Real.volume_pi_Ico]
    rw [ENNReal.ofReal_prod_of_nonneg fun j _ => sub_nonneg.mpr (hab j)]
  have hS_lo_le : ∀ i : Fin d, volume (S_lo i) ≤ ENNReal.ofReal (W ^ (d - 1) * ‖v‖) := fun i => by
    let b : Fin d → ℝ := Function.update (fun j => z0.ofLp j + W) i (z0.ofLp i + min W ‖v‖)
    have hsub : S_lo i ⊆ {x : Ed d | ∀ j : Fin d, z0.ofLp j ≤ x.ofLp j ∧ x.ofLp j < b j} := by
      intro x ⟨hxD, hxi⟩ j
      by_cases hj : j = i
      · subst hj; simp only [b, Function.update_self]; exact ⟨(hxD j).1, hxi⟩
      · simp only [b, Function.update_of_ne hj]; exact hxD j
    have hab : ∀ j : Fin d, z0.ofLp j ≤ b j := fun j => by
      by_cases hj : j = i
      · subst hj; simp only [b, Function.update_self]; linarith [le_min hW (norm_nonneg v)]
      · simp only [b, Function.update_of_ne hj]; linarith
    refine (measure_mono hsub).trans ?_
    rw [hslab_vol _ _ hab]
    refine ENNReal.ofReal_le_ofReal ?_
    have hprod : ∏ j : Fin d, (b j - z0.ofLp j) = W ^ (d - 1) * min W ‖v‖ := by
      rw [← Finset.mul_prod_erase Finset.univ (fun j => b j - z0.ofLp j) (Finset.mem_univ i)]
      have h1 : b i - z0.ofLp i = min W ‖v‖ := by simp [b]
      have h2 : ∏ j ∈ Finset.univ.erase i, (b j - z0.ofLp j) = W ^ (d - 1) := by
        have hcongr : ∏ j ∈ Finset.univ.erase i, (b j - z0.ofLp j) = ∏ _j ∈ Finset.univ.erase i, W :=
          Finset.prod_congr rfl fun j hj => by simp [b, (Finset.mem_erase.mp hj).1]
        rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      rw [h1, h2, mul_comm]
    rw [hprod]
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) (pow_nonneg hW _)
  have hS_hi_le : ∀ i : Fin d, volume (S_hi i) ≤ ENNReal.ofReal (W ^ (d - 1) * ‖v‖) := fun i => by
    let a : Fin d → ℝ := Function.update (fun j => z0.ofLp j) i (z0.ofLp i + W - min W ‖v‖)
    have hsub : S_hi i ⊆ {x : Ed d | ∀ j : Fin d, a j ≤ x.ofLp j ∧ x.ofLp j < z0.ofLp j + W} := by
      intro x ⟨hxD, hxi⟩ j
      by_cases hj : j = i
      · subst hj; simp only [a, Function.update_self]; exact ⟨hxi, (hxD j).2⟩
      · simp only [a, Function.update_of_ne hj]; exact hxD j
    have hab : ∀ j : Fin d, a j ≤ z0.ofLp j + W := fun j => by
      by_cases hj : j = i
      · subst hj; simp only [a, Function.update_self]; linarith [le_min hW (norm_nonneg v)]
      · simp only [a, Function.update_of_ne hj]; linarith
    refine (measure_mono hsub).trans ?_
    rw [hslab_vol _ _ hab]
    refine ENNReal.ofReal_le_ofReal ?_
    have hprod : ∏ j : Fin d, (z0.ofLp j + W - a j) = W ^ (d - 1) * min W ‖v‖ := by
      rw [← Finset.mul_prod_erase Finset.univ (fun j => z0.ofLp j + W - a j) (Finset.mem_univ i)]
      have h1 : z0.ofLp i + W - a i = min W ‖v‖ := by simp [a]
      have h2 : ∏ j ∈ Finset.univ.erase i, (z0.ofLp j + W - a j) = W ^ (d - 1) := by
        have hcongr : ∏ j ∈ Finset.univ.erase i, (z0.ofLp j + W - a j) = ∏ _j ∈ Finset.univ.erase i, W :=
          Finset.prod_congr rfl fun j hj => by simp [a, (Finset.mem_erase.mp hj).1]
        rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      rw [h1, h2, mul_comm]
    rw [hprod]
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) (pow_nonneg hW _)
  have hmeas_le : volume (D \ {x : Ed d | x - v ∈ D}) ≤ ENNReal.ofReal (2 * (d : ℝ) * W ^ (d - 1) * ‖v‖) := by
    calc volume (D \ {x : Ed d | x - v ∈ D})
        ≤ volume ((⋃ i : Fin d, S_lo i) ∪ (⋃ i : Fin d, S_hi i)) := measure_mono hcov
      _ ≤ volume (⋃ i : Fin d, S_lo i) + volume (⋃ i : Fin d, S_hi i) := measure_union_le _ _
      _ ≤ (∑ i : Fin d, volume (S_lo i)) + (∑ i : Fin d, volume (S_hi i)) :=
          by exact add_le_add (measure_iUnion_fintype_le _ _) (measure_iUnion_fintype_le _ _)
      _ ≤ (∑ _i : Fin d, ENNReal.ofReal (W ^ (d - 1) * ‖v‖)) +
            (∑ _i : Fin d, ENNReal.ofReal (W ^ (d - 1) * ‖v‖)) :=
          by exact add_le_add (Finset.sum_le_sum fun i _ => hS_lo_le i) (Finset.sum_le_sum fun i _ => hS_hi_le i)
      _ = ENNReal.ofReal (2 * (d : ℝ) * W ^ (d - 1) * ‖v‖) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [← two_mul, ← ENNReal.ofReal_natCast d, ← ENNReal.ofReal_mul (Nat.cast_nonneg d)]
          have h2e : (2 : ℝ≥0∞) * ENNReal.ofReal ((d : ℝ) * (W ^ (d - 1) * ‖v‖)) =
              ENNReal.ofReal (2 * ((d : ℝ) * (W ^ (d - 1) * ‖v‖))) := by
            calc (2 : ℝ≥0∞) * ENNReal.ofReal ((d : ℝ) * (W ^ (d - 1) * ‖v‖))
                = ENNReal.ofReal 2 * ENNReal.ofReal ((d : ℝ) * (W ^ (d - 1) * ‖v‖)) := by simp
              _ = ENNReal.ofReal (2 * ((d : ℝ) * (W ^ (d - 1) * ‖v‖))) :=
                  (ENNReal.ofReal_mul (by norm_num)).symm
          rw [h2e]; congr 1; ring
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_le
  rwa [ENNReal.toReal_ofReal (by positivity)] at hto

/-- Integrability and `O(L^2)` bound for `∫ v, ‖v‖^(-(d-2)) * exp(-‖v‖^2 / (c_g * L^2))`. -/
lemma integral_rpow_neg_d_sub_two_gauss (d : ℕ) (hd : 2 ≤ d) {c_g : ℝ} (hc_g : 0 < c_g) :
    ∃ C_int2 > 0, ∀ {L : ℝ}, 0 < L →
      Integrable (fun v : Ed d => ‖v‖ ^ (-((d : ℝ) - 1)) * ‖v‖ * Real.exp (-(‖v‖ ^ 2) / (c_g * L ^ 2))) volume ∧
      ∫ v : Ed d, ‖v‖ ^ (-((d : ℝ) - 1)) * ‖v‖ * Real.exp (-(‖v‖ ^ 2) / (c_g * L ^ 2)) ∂volume ≤
        C_int2 * L ^ 2 := by
  obtain ⟨C_int, hC_int_pos, hC_int⟩ := integrable_and_integral_rpow_neg_gauss d hd (by positivity : 0 < 2 * c_g)
  obtain ⟨C_ep, hC_ep_pos, hC_ep⟩ := rpow_mul_exp_neg_sq_le (by positivity : 0 < 2 * c_g) 1
  refine ⟨C_ep * C_int, by positivity, fun {L} hL => ?_⟩
  obtain ⟨h2_int, h2_le⟩ := hC_int hL
  have hpt : ∀ v : Ed d, ‖v‖ ^ (-((d : ℝ) - 1)) * ‖v‖ * Real.exp (-(‖v‖ ^ 2) / (c_g * L ^ 2)) ≤
      (C_ep * L) * (‖v‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖v‖ ^ 2) / ((2 * c_g) * L ^ 2))) := fun v => by
    have hexp_split : Real.exp (-(‖v‖ ^ 2) / (c_g * L ^ 2)) =
        Real.exp (-(‖v‖ ^ 2) / ((2 * c_g) * L ^ 2)) * Real.exp (-(‖v‖ ^ 2) / ((2 * c_g) * L ^ 2)) := by
      rw [← Real.exp_add]; congr 1; field_simp [hc_g.ne', hL.ne']; ring
    have h1 := hC_ep (‖v‖ / L) (by positivity)
    rw [pow_one] at h1
    have h2 : ‖v‖ * Real.exp (-(‖v‖ ^ 2) / ((2 * c_g) * L ^ 2)) ≤ C_ep * L := by
      have hexp_eq : -((‖v‖ / L) ^ 2) / (2 * c_g) = -(‖v‖ ^ 2) / ((2 * c_g) * L ^ 2) := by
        rw [div_pow]; field_simp [hc_g.ne', hL.ne']
      rw [hexp_eq] at h1
      calc ‖v‖ * Real.exp (-(‖v‖ ^ 2) / ((2 * c_g) * L ^ 2))
          = L * ((‖v‖ / L) * Real.exp (-(‖v‖ ^ 2) / ((2 * c_g) * L ^ 2))) := by field_simp [hL.ne']
        _ ≤ L * C_ep := mul_le_mul_of_nonneg_left h1 hL.le
        _ = C_ep * L := mul_comm _ _
    rw [hexp_split]
    calc ‖v‖ ^ (-((d : ℝ) - 1)) * ‖v‖ *
            (Real.exp (-(‖v‖ ^ 2) / ((2 * c_g) * L ^ 2)) * Real.exp (-(‖v‖ ^ 2) / ((2 * c_g) * L ^ 2)))
        = ‖v‖ ^ (-((d : ℝ) - 1)) * (‖v‖ * Real.exp (-(‖v‖ ^ 2) / ((2 * c_g) * L ^ 2))) *
            Real.exp (-(‖v‖ ^ 2) / ((2 * c_g) * L ^ 2)) := by ring
      _ ≤ ‖v‖ ^ (-((d : ℝ) - 1)) * (C_ep * L) * Real.exp (-(‖v‖ ^ 2) / ((2 * c_g) * L ^ 2)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg (norm_nonneg _) _)) (Real.exp_pos _).le
      _ = _ := by ring
  have hmeas : Measurable (fun v : Ed d => ‖v‖ ^ (-((d : ℝ) - 1)) * ‖v‖ * Real.exp (-(‖v‖ ^ 2) / (c_g * L ^ 2))) :=
    ((continuous_norm.measurable.pow_const _).mul continuous_norm.measurable).mul
      (continuous_exp.comp (((continuous_norm.pow 2).neg).div_const _)).measurable
  have hint : Integrable (fun v : Ed d => ‖v‖ ^ (-((d : ℝ) - 1)) * ‖v‖ * Real.exp (-(‖v‖ ^ 2) / (c_g * L ^ 2))) volume :=
    (h2_int.const_mul (C_ep * L)).mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun v => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hpt v)
  refine ⟨hint, ?_⟩
  calc ∫ v : Ed d, ‖v‖ ^ (-((d : ℝ) - 1)) * ‖v‖ * Real.exp (-(‖v‖ ^ 2) / (c_g * L ^ 2)) ∂volume
      ≤ ∫ v : Ed d, (C_ep * L) * (‖v‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖v‖ ^ 2) / ((2 * c_g) * L ^ 2))) ∂volume :=
        integral_mono hint (h2_int.const_mul (C_ep * L)) hpt
    _ = (C_ep * L) * ∫ v : Ed d, ‖v‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖v‖ ^ 2) / ((2 * c_g) * L ^ 2)) ∂volume :=
        integral_const_mul _ _
    _ ≤ (C_ep * L) * (C_int * L) := mul_le_mul_of_nonneg_left h2_le (by positivity)
    _ = (C_ep * C_int) * L ^ 2 := by ring

/-- Helper: row complement integral identity `(∫ h(x - y)) - (∫_D h(x - y)) = ∫ (if x - v ∈ D then 0 else h v)`. -/
private lemma box_complement_row_eq {d : ℕ} {D : Set (Ed d)} (hDm : MeasurableSet D)
    {h : Ed d → ℝ} (hh_int : Integrable h volume) (x : Ed d) :
    let _ := Classical.decPred (fun u : Ed d => u ∈ D)
    (∫ y : Ed d, h (x - y) ∂volume) - (∫ y in D, h (x - y) ∂volume) =
      ∫ v : Ed d, (if x - v ∈ D then 0 else h v) ∂volume := by
  classical
  have h1 : ∫ y : Ed d, h (x - y) ∂volume = ∫ v : Ed d, h v ∂volume := integral_sub_left_eq_self h volume x
  have h2 : ∫ y in D, h (x - y) ∂volume = ∫ v : Ed d, (if x - v ∈ D then h v else 0) ∂volume := by
    rw [← integral_indicator hDm]
    have hsub := integral_sub_left_eq_self (fun y => Set.indicator D (fun z => h (x - z)) y) volume x
    rw [← hsub]
    congr 1; funext v
    by_cases hv : x - v ∈ D
    · have hsub_v : x - (x - v) = v := by ext i; simp only [WithLp.ofLp_sub, Pi.sub_apply]; ring
      rw [Set.indicator_of_mem hv, hsub_v]; simp only [hv, ↓reduceIte]
    · rw [Set.indicator_of_notMem hv]; simp only [hv, ↓reduceIte]
  have hh_int2 : Integrable (fun v : Ed d => if x - v ∈ D then h v else 0) volume := by
    have hind := hh_int.indicator (hDm.preimage ((continuous_const (y := x)).sub continuous_id).measurable)
    refine hind.congr (Eventually.of_forall fun v => ?_)
    by_cases hv : x - v ∈ D
    · rw [Set.indicator_of_mem (show v ∈ ((fun _ => x) - id) ⁻¹' D from hv)]; simp only [hv, ↓reduceIte]
    · rw [Set.indicator_of_notMem (show v ∉ ((fun _ => x) - id) ⁻¹' D from hv)]; simp only [hv, ↓reduceIte]
  have hres : (∫ y : Ed d, h (x - y) ∂volume) - (∫ y in D, h (x - y) ∂volume) =
      ∫ v : Ed d, (if x - v ∈ D then 0 else h v) ∂volume := by
    rw [h1, h2, ← integral_sub hh_int hh_int2]
    congr 1; funext v; by_cases hv : x - v ∈ D <;> simp only [hv, ↓reduceIte, sub_self, sub_zero]
  convert hres using 2

/-- Boundary-layer short-kernel double integral bound:
`∫_{x ∈ D} ∫_{y ∈ Dᶜ} shortK (d - 1) L ‖A (x - y)‖ dy dx ≤ C * W^(d - 1) * L^2`. -/
theorem box_complement_shortK_integral_bound (d : ℕ) (hd : 2 ≤ d) :
    ∃ C_bdy > 0, ∀ (z0 : Ed d) {W L : ℝ} (A : Ed d →L[ℝ] Ed d),
      0 < W → 0 < L → ‖A - ContinuousLinearMap.id ℝ (Ed d)‖ ≤ 1 / 4 →
      (∫ x in boxSet d z0 W, ∫ y : Ed d, shortK ((d : ℝ) - 1) L ‖A (x - y)‖ ∂volume ∂volume) -
        (∫ x in boxSet d z0 W, ∫ y in boxSet d z0 W, shortK ((d : ℝ) - 1) L ‖A (x - y)‖ ∂volume ∂volume) ≤
        C_bdy * W ^ (d - 1) * L ^ 2 := by
  have : NeZero d := ⟨by omega⟩
  have hs_pos : 0 < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  obtain ⟨C_sg, hC_sg_pos, hC_sg⟩ := shortK_gauss_bound ((d : ℝ) - 1) hs_pos
  obtain ⟨C_int, hC_int_pos, hC_int⟩ := integrable_and_integral_rpow_neg_gauss d hd (by norm_num : (0 : ℝ) < 8)
  obtain ⟨C_int2, hC_int2_pos, hC_int2⟩ := integral_rpow_neg_d_sub_two_gauss d hd (by norm_num : (0 : ℝ) < 8)
  refine ⟨2 * (d : ℝ) * (C_sg * (2 : ℝ) ^ (d - 1)) * C_int2, by positivity, fun z0 {W L} A hW hL hA => ?_⟩
  let D : Set (Ed d) := boxSet d z0 W
  have hDm : MeasurableSet D := measurableSet_boxSet d z0 W
  have hD_fin : volume D < ⊤ := by rw [volume_boxSet_ennreal d z0 hW.le]; exact ENNReal.ofReal_lt_top
  let h : Ed d → ℝ := fun v => shortK ((d : ℝ) - 1) L ‖A v‖
  have hA_lo : ∀ v : Ed d, (1 / 2 : ℝ) * ‖v‖ ≤ ‖A v‖ := fun v => by
    have hdiff : ‖A v - v‖ ≤ (1 / 4 : ℝ) * ‖v‖ := by
      have := (A - ContinuousLinearMap.id ℝ (Ed d)).le_opNorm v
      simpa using this.trans (mul_le_mul_of_nonneg_right hA (norm_nonneg v))
    have h1 : ‖v‖ - ‖A v‖ ≤ ‖A v - v‖ := by simpa [norm_sub_rev] using norm_sub_norm_le v (A v)
    linarith [norm_nonneg v]
  have hh_nn : ∀ v : Ed d, 0 ≤ h v := fun v => shortK_nonneg hs_pos hL _
  have hh_meas : Measurable h := (measurable_shortK hs_pos hL).comp A.continuous.norm.measurable
  have hh_pt : ∀ v : Ed d, v ≠ 0 → h v ≤ (C_sg * (2 : ℝ) ^ (d - 1)) *
      (‖v‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖v‖ ^ 2) / (8 * L ^ 2))) := fun v hv => by
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hbil := hA_lo v
    dsimp [h]
    refine (hC_sg L hL ‖A v‖ (by linarith)).trans ?_
    have hrp : ‖A v‖ ^ (-((d : ℝ) - 1)) ≤ (2 : ℝ) ^ (d - 1) * ‖v‖ ^ (-((d : ℝ) - 1)) := by
      have h1 := Real.rpow_le_rpow_of_nonpos (z := -((d : ℝ) - 1)) (by positivity) hbil (by linarith)
      rw [Real.mul_rpow (by norm_num) hv_pos.le] at h1
      have h2 : (1 / 2 : ℝ) ^ (-((d : ℝ) - 1)) = (2 : ℝ) ^ (d - 1) := by
        rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv,
          show ((d : ℝ) - 1) = ((d - 1 : ℕ) : ℝ) by rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one], Real.rpow_natCast]
      rwa [h2] at h1
    have hexp : Real.exp (-(‖A v‖ ^ 2) / (2 * L ^ 2)) ≤ Real.exp (-(‖v‖ ^ 2) / (8 * L ^ 2)) := by
      refine Real.exp_le_exp.mpr ?_
      have hsq : (1 / 4 : ℝ) * ‖v‖ ^ 2 ≤ ‖A v‖ ^ 2 := by nlinarith [hbil, norm_nonneg v]
      rw [neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_pos_of_pos hL, hsq]
    calc C_sg * ‖A v‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖A v‖ ^ 2) / (2 * L ^ 2))
        ≤ C_sg * ((2 : ℝ) ^ (d - 1) * ‖v‖ ^ (-((d : ℝ) - 1))) * Real.exp (-(‖v‖ ^ 2) / (8 * L ^ 2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hrp hC_sg_pos.le) hexp (Real.exp_pos _).le (by positivity)
      _ = _ := by ring
  obtain ⟨hg_int, _⟩ := hC_int hL
  obtain ⟨hg2_int, hg2_le⟩ := hC_int2 hL
  have hh_int : Integrable h volume := by
    refine (hg_int.const_mul (C_sg * (2 : ℝ) ^ (d - 1))).mono' hh_meas.aestronglyMeasurable ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : Ed d))] with v hv
    rw [Real.norm_eq_abs, abs_of_nonneg (hh_nn v)]
    exact hh_pt v hv
  -- Rewrite LHS as `∫ x in D, ∫ v, (if x - v ∈ D then 0 else h v) dv dx` and swap via Fubini!
  classical
  have hrow : ∀ x : Ed d,
      (∫ y : Ed d, h (x - y) ∂volume) - (∫ y in D, h (x - y) ∂volume) =
        ∫ v : Ed d, (if x - v ∈ D then 0 else h v) ∂volume := fun x => by
    have hr := box_complement_row_eq hDm hh_int x
    convert hr using 2
  have hrow_int1 : IntegrableOn (fun x => ∫ y : Ed d, h (x - y) ∂volume) D volume := by
    have hconst : (fun x : Ed d => ∫ y : Ed d, h (x - y) ∂volume) = fun _ => ∫ v : Ed d, h v ∂volume :=
      funext fun x => integral_sub_left_eq_self h volume x
    rw [hconst]; exact integrableOn_const (hs := hD_fin.ne)
  have hrow_int2 : IntegrableOn (fun x => ∫ y in D, h (x - y) ∂volume) D volume := by
    have hprod_m : Measurable (Function.uncurry fun x y : Ed d => h (x - y)) :=
      hh_meas.comp (subCLM (Ed d)).continuous.measurable
    have hmd : AEStronglyMeasurable (fun x : Ed d => ∫ y in D, h (x - y) ∂volume) (volume.restrict D) :=
      (hprod_m.stronglyMeasurable.integral_prod_right' (ν := volume.restrict D)).aestronglyMeasurable
    refine IntegrableOn.of_bound hD_fin hmd (∫ v : Ed d, h v ∂volume) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (setIntegral_nonneg hDm fun y _ => hh_nn _)]
    calc ∫ y in D, h (x - y) ∂volume
        ≤ ∫ y : Ed d, h (x - y) ∂volume := setIntegral_le_integral (hh_int.comp_sub_left x) (Eventually.of_forall fun _ => hh_nn _)
      _ = ∫ v : Ed d, h v ∂volume := integral_sub_left_eq_self h volume x
  rw [← integral_sub hrow_int1 hrow_int2]
  have hLHS_eq : ∫ x in D, ((∫ y : Ed d, h (x - y) ∂volume) - ∫ y in D, h (x - y) ∂volume) ∂volume =
      ∫ x in D, ∫ v : Ed d, (if x - v ∈ D then 0 else h v) ∂volume ∂volume :=
    setIntegral_congr_fun hDm fun x _ => hrow x
  rw [hLHS_eq]
  -- Fubini on `(volume.restrict D).prod volume`!
  have : IsFiniteMeasure (volume.restrict D) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hD_fin⟩
  let F_prod : Ed d × Ed d → ℝ := fun p => if p.1 - p.2 ∈ D then 0 else h p.2
  have hF_meas : Measurable F_prod :=
    measurable_const.ite (hDm.preimage (subCLM (Ed d)).continuous.measurable) (hh_meas.comp measurable_snd)
  have hF_int : Integrable F_prod ((volume.restrict D).prod volume) := by
    have hdom : Integrable (fun p : Ed d × Ed d => h p.2) ((volume.restrict D).prod volume) :=
      (integrable_const (1 : ℝ) (μ := volume.restrict D)).mul_prod hh_int
      |>.congr (Eventually.of_forall fun p => by simp)
    refine hdom.mono' hF_meas.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    dsimp [F_prod]; split_ifs
    · simp [hh_nn]
    · simp [abs_of_nonneg (hh_nn _)]
  have hfub := integral_integral_swap (μ := volume.restrict D) (ν := volume)
    (f := fun x v => F_prod (x, v)) hF_int
  change ∫ x in D, ∫ v : Ed d, F_prod (x, v) ∂volume ∂volume ≤ _
  rw [hfub]
  have hinner : ∀ v : Ed d, ∫ x in D, F_prod (x, v) ∂volume =
      h v * (volume (D \ {x : Ed d | x - v ∈ D})).toReal := fun v => by
    have hSm : MeasurableSet (D \ {x : Ed d | x - v ∈ D}) :=
      hDm.diff (hDm.preimage (continuous_id.sub continuous_const).measurable)
    have h1 : ∫ x in D, F_prod (x, v) ∂volume =
        ∫ x in D \ {x : Ed d | x - v ∈ D}, h v ∂volume := by
      rw [← integral_indicator hDm, ← integral_indicator hSm]
      congr 1; funext x
      by_cases hxD : x ∈ D <;> by_cases hxv : x - v ∈ D <;> simp [F_prod, Set.indicator, hxD, hxv]
    rw [h1, setIntegral_const, smul_eq_mul, Measure.real, mul_comm]
  simp_rw [hinner]
  have hdom2 : Integrable (fun v : Ed d => (2 * (d : ℝ) * W ^ (d - 1) * (C_sg * (2 : ℝ) ^ (d - 1))) *
      (‖v‖ ^ (-((d : ℝ) - 1)) * ‖v‖ * Real.exp (-(‖v‖ ^ 2) / (8 * L ^ 2)))) volume :=
    hg2_int.const_mul _
  have hint_l : Integrable (fun v : Ed d => h v * (volume (D \ {x : Ed d | x - v ∈ D})).toReal) volume :=
    (hF_int.integral_prod_right).congr (Eventually.of_forall fun v => hinner v)
  calc ∫ v : Ed d, h v * (volume (D \ {x : Ed d | x - v ∈ D})).toReal ∂volume
      ≤ ∫ v : Ed d, (2 * (d : ℝ) * W ^ (d - 1) * (C_sg * (2 : ℝ) ^ (d - 1))) *
          (‖v‖ ^ (-((d : ℝ) - 1)) * ‖v‖ * Real.exp (-(‖v‖ ^ 2) / (8 * L ^ 2))) ∂volume := by
        refine integral_mono_ae hint_l hdom2 ?_
        filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : Ed d))] with v hv
        have hvol := volume_boxSet_diff_translate_le (by omega) z0 v hW.le
        calc h v * (volume (D \ {x : Ed d | x - v ∈ D})).toReal
            ≤ ((C_sg * (2 : ℝ) ^ (d - 1)) * (‖v‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖v‖ ^ 2) / (8 * L ^ 2)))) *
                (2 * (d : ℝ) * W ^ (d - 1) * ‖v‖) :=
              mul_le_mul (hh_pt v hv) hvol ENNReal.toReal_nonneg (by positivity)
          _ = _ := by ring
    _ = (2 * (d : ℝ) * W ^ (d - 1) * (C_sg * (2 : ℝ) ^ (d - 1))) *
          ∫ v : Ed d, ‖v‖ ^ (-((d : ℝ) - 1)) * ‖v‖ * Real.exp (-(‖v‖ ^ 2) / (8 * L ^ 2)) ∂volume :=
        integral_const_mul _ _
    _ ≤ (2 * (d : ℝ) * W ^ (d - 1) * (C_sg * (2 : ℝ) ^ (d - 1))) * (C_int2 * L ^ 2) :=
        mul_le_mul_of_nonneg_left hg2_le (by positivity)
    _ = _ := by ring

/-- Trimmed box `B_trim` with margin `2` inside `boxSet d z_B W`. -/
def trimBox (d : ℕ) (z_B : Ed d) (W : ℝ) : Set (Ed d) :=
  {u : Ed d | ∀ i : Fin d, z_B.ofLp i + 2 ≤ u.ofLp i ∧ u.ofLp i < z_B.ofLp i + W - 2}

lemma trimBox_subset_boxSet (d : ℕ) (z_B : Ed d) (W : ℝ) :
    trimBox d z_B W ⊆ boxSet d z_B W := fun u hu i =>
  ⟨by linarith [(hu i).1], by linarith [(hu i).2]⟩

/-- Packing bound for `c_sep`-separated points inside a single thickness-`(b - a)` slab of a `W`-box:
at most `((2 d (1 + c_sep)) / c_sep)^d * (b - a + c_sep) * W^(d - 1)` points for `W ≥ 1`. -/
lemma separated_slab_card_le {d : ℕ} (hd : 1 ≤ d) {c_sep : ℝ} (hc_sep : 0 < c_sep)
    {M : ℕ} {pts : Fin M → Ed d} (hsep : ∀ p q : Fin M, p ≠ q → c_sep ≤ ‖pts p - pts q‖)
    (z0 : Ed d) (i0 : Fin d) {W a b : ℝ} (hW : 1 ≤ W) (hab : 0 ≤ b - a) :
    let _ := Classical.decPred (fun p : Fin M => pts p ∈ boxSet d z0 W ∧ a ≤ (pts p).ofLp i0 ∧ (pts p).ofLp i0 ≤ b)
    ((Finset.univ.filter (fun p : Fin M => pts p ∈ boxSet d z0 W ∧ a ≤ (pts p).ofLp i0 ∧ (pts p).ofLp i0 ≤ b)).card : ℝ) ≤
      ((2 * (d : ℝ) * (1 + c_sep)) / c_sep) ^ d * (b - a + c_sep) * W ^ (d - 1) := by
  classical
  let F := Finset.univ.filter (fun p : Fin M => pts p ∈ boxSet d z0 W ∧ a ≤ (pts p).ofLp i0 ∧ (pts p).ofLp i0 ≤ b)
  let r : ℝ := c_sep / 2
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  let s2 : ℝ := c_sep / (4 * (d : ℝ))
  have hs2_pos : 0 < s2 := by positivity
  let Q_p : Fin M → Set (Ed d) := fun p =>
    {x : Ed d | ∀ j : Fin d, (pts p).ofLp j - s2 ≤ x.ofLp j ∧ x.ofLp j < (pts p).ofLp j + s2}
  have hQ_ball : ∀ p : Fin M, Q_p p ⊆ Metric.ball (pts p) r := fun p x hx => by
    rw [Metric.mem_ball, dist_eq_norm]
    have hle : ‖x - pts p‖ ≤ (d : ℝ) * s2 := norm_le_of_coord_le hs2_pos.le fun j => by
      rw [PiLp.sub_apply, abs_le]; exact ⟨by linarith [(hx j).1], by linarith [(hx j).2]⟩
    have hlt : (d : ℝ) * s2 < r := by dsimp [s2, r]; field_simp [hd_pos.ne']; linarith
    exact lt_of_le_of_lt hle hlt
  have hQ_disj : (F : Set (Fin M)).PairwiseDisjoint Q_p := fun p _ q _ hpq =>
    Set.disjoint_left.mpr fun x hxp hxq => by
      have h1 : ‖x - pts p‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hQ_ball p hxp
      have h2 : ‖x - pts q‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hQ_ball q hxq
      have htri : ‖pts p - pts q‖ ≤ ‖x - pts p‖ + ‖x - pts q‖ := by
        rw [show pts p - pts q = (x - pts q) - (x - pts p) by abel]
        exact (norm_sub_le _ _).trans_eq (add_comm _ _)
      dsimp only [r] at h1 h2
      linarith [hsep p q hpq]
  have hvol_box : ∀ (lo hi : Fin d → ℝ), (∀ j, lo j ≤ hi j) →
      volume {x : Ed d | ∀ j : Fin d, lo j ≤ x.ofLp j ∧ x.ofLp j < hi j} =
        ENNReal.ofReal (∏ j : Fin d, (hi j - lo j)) := fun lo hi hle => by
    let Q_pi : Set (Fin d → ℝ) := Set.univ.pi fun j => Set.Ico (lo j) (hi j)
    have hpre : {x : Ed d | ∀ j : Fin d, lo j ≤ x.ofLp j ∧ x.ofLp j < hi j} =
        (WithLp.ofLp : Ed d → Fin d → ℝ) ⁻¹' Q_pi := by
      ext x; simp [Q_pi, Set.mem_pi, Set.mem_Ico]
    rw [hpre, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
      (MeasurableSet.univ_pi fun _ => measurableSet_Ico).nullMeasurableSet,
      Real.volume_pi_Ico, ENNReal.ofReal_prod_of_nonneg fun j _ => sub_nonneg.mpr (hle j)]
  have hQ_meas : ∀ p : Fin M, MeasurableSet (Q_p p) := fun p => by
    have hpre : Q_p p = (WithLp.ofLp : Ed d → Fin d → ℝ) ⁻¹'
        (Set.univ.pi fun j => Set.Ico ((pts p).ofLp j - s2) ((pts p).ofLp j + s2)) := by
      ext x; simp [Q_p, Set.mem_pi, Set.mem_Ico]
    rw [hpre]
    exact (MeasurableSet.univ_pi fun _ => measurableSet_Ico).preimage (PiLp.continuous_ofLp 2 _).measurable
  have hQ_vol : ∀ p : Fin M, volume (Q_p p) = ENNReal.ofReal ((2 * s2) ^ d) := fun p => by
    rw [hvol_box _ _ fun j => by linarith]
    congr 1
    have hcongr : ∏ j : Fin d, ((pts p).ofLp j + s2 - ((pts p).ofLp j - s2)) = ∏ _j : Fin d, (2 * s2) :=
      Finset.prod_congr rfl fun j _ => by ring
    rw [hcongr, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  let lo_big : Fin d → ℝ := Function.update (fun j => z0.ofLp j - s2) i0 (a - s2)
  let hi_big : Fin d → ℝ := Function.update (fun j => z0.ofLp j + W + s2) i0 (b + s2)
  let Big : Set (Ed d) := {x : Ed d | ∀ j : Fin d, lo_big j ≤ x.ofLp j ∧ x.ofLp j < hi_big j}
  have hQ_sub_Big : ∀ p ∈ F, Q_p p ⊆ Big := fun p hp x hx j => by
    have hp' := (Finset.mem_filter.mp hp).2
    by_cases hj : j = i0
    · subst hj; simp only [lo_big, hi_big, Function.update_self]
      exact ⟨by linarith [(hx j).1, hp'.2.1], by linarith [(hx j).2, hp'.2.2]⟩
    · simp only [lo_big, hi_big, Function.update_of_ne hj]
      exact ⟨by linarith [(hx j).1, (hp'.1 j).1], by linarith [(hx j).2, (hp'.1 j).2]⟩
  have hBig_vol : volume Big = ENNReal.ofReal ((b - a + 2 * s2) * (W + 2 * s2) ^ (d - 1)) := by
    rw [hvol_box lo_big hi_big fun j => by
      by_cases hj : j = i0
      · subst hj; simp only [lo_big, hi_big, Function.update_self]; linarith
      · simp only [lo_big, hi_big, Function.update_of_ne hj]; linarith]
    congr 1
    rw [← Finset.mul_prod_erase Finset.univ (fun j => hi_big j - lo_big j) (Finset.mem_univ i0)]
    have h1 : hi_big i0 - lo_big i0 = b - a + 2 * s2 := by simp [lo_big, hi_big]; ring
    have h2 : ∏ j ∈ Finset.univ.erase i0, (hi_big j - lo_big j) = (W + 2 * s2) ^ (d - 1) := by
      have hcongr : ∏ j ∈ Finset.univ.erase i0, (hi_big j - lo_big j) = ∏ _j ∈ Finset.univ.erase i0, (W + 2 * s2) :=
        Finset.prod_congr rfl fun j hj => by simp [lo_big, hi_big, (Finset.mem_erase.mp hj).1]; ring
      rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin]
    rw [h1, h2]
  have hvol_le : ENNReal.ofReal ((F.card : ℝ) * (2 * s2) ^ d) ≤
      ENNReal.ofReal ((b - a + 2 * s2) * (W + 2 * s2) ^ (d - 1)) := by
    rw [← hBig_vol]
    have h1 : volume (⋃ p ∈ F, Q_p p) ≤ volume Big := measure_mono (Set.iUnion₂_subset hQ_sub_Big)
    rw [measure_biUnion_finset hQ_disj (fun p _ => hQ_meas p)] at h1
    simp_rw [hQ_vol] at h1
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at h1
    exact h1
  have hreal_le := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hvol_le
  have h2s2_le : 2 * s2 ≤ c_sep := by
    dsimp [s2]
    have h1 : 1 ≤ (d : ℝ) := by exact_mod_cast hd
    rw [show 2 * (c_sep / (4 * (d : ℝ))) = c_sep / (2 * (d : ℝ)) by ring]
    exact div_le_self hc_sep.le (by linarith)
  have h2s2_inv : (2 * s2)⁻¹ = 2 * (d : ℝ) / c_sep := by dsimp [s2]; field_simp [hc_sep.ne', hd_pos.ne']; ring
  have hW_plus : W + 2 * s2 ≤ (1 + c_sep) * W := by nlinarith
  have hpow_1 : (1 + c_sep) ^ (d - 1) ≤ (1 + c_sep) ^ d :=
    pow_le_pow_right₀ (by linarith) (Nat.sub_le d 1)
  have hF_bd : (F.card : ℝ) ≤ ((2 * (d : ℝ) * (1 + c_sep)) / c_sep) ^ d * (b - a + c_sep) * W ^ (d - 1) := by
    calc (F.card : ℝ) = ((F.card : ℝ) * (2 * s2) ^ d) * ((2 * s2)⁻¹) ^ d := by
          rw [inv_pow]; field_simp [(pow_pos (by positivity : 0 < 2 * s2) d).ne']
      _ ≤ ((b - a + 2 * s2) * (W + 2 * s2) ^ (d - 1)) * (2 * (d : ℝ) / c_sep) ^ d := by
          rw [← h2s2_inv]; exact mul_le_mul_of_nonneg_right hreal_le (by positivity)
      _ ≤ ((b - a + c_sep) * ((1 + c_sep) * W) ^ (d - 1)) * (2 * (d : ℝ) / c_sep) ^ d := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul (by linarith)
            (pow_le_pow_left₀ (by positivity) hW_plus _) (by positivity) (by positivity)) (by positivity)
      _ = ((1 + c_sep) ^ (d - 1) * (2 * (d : ℝ) / c_sep) ^ d) * (b - a + c_sep) * W ^ (d - 1) := by
          rw [mul_pow]; ring
      _ ≤ ((1 + c_sep) ^ d * (2 * (d : ℝ) / c_sep) ^ d) * (b - a + c_sep) * W ^ (d - 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hpow_1 (by positivity)) (by positivity)) (by positivity)
      _ = ((2 * (d : ℝ) * (1 + c_sep)) / c_sep) ^ d * (b - a + c_sep) * W ^ (d - 1) := by
          rw [← mul_pow]; congr 2; ring
  convert hF_bd using 2
  exact congrArg Finset.card (Finset.filter_congr_decidable _ _ _)

/-- Separated points in the thickness-2 margin `boxSet d z_B W \ trimBox d z_B W` number `O(W^(d - 1))`. -/
lemma trimBox_margin_card_bound {d : ℕ} (hd : 1 ≤ d) {c_sep : ℝ} (hc_sep : 0 < c_sep)
    {M : ℕ} {pts : Fin M → Ed d} (hsep : ∀ p q : Fin M, p ≠ q → c_sep ≤ ‖pts p - pts q‖)
    (z_B : Ed d) {W : ℝ} (hW : 4 ≤ W) :
    let _ := Classical.decPred (fun p : Fin M => pts p ∈ boxSet d z_B W ∧ pts p ∉ trimBox d z_B W)
    ((Finset.univ.filter (fun p : Fin M => pts p ∈ boxSet d z_B W ∧ pts p ∉ trimBox d z_B W)).card : ℝ) ≤
      (2 * (d : ℝ) * ((2 * (d : ℝ) * (1 + c_sep)) / c_sep) ^ d * (2 + c_sep)) * W ^ (d - 1) := by
  classical
  let F_marg := Finset.univ.filter (fun p : Fin M => pts p ∈ boxSet d z_B W ∧ pts p ∉ trimBox d z_B W)
  let S_lo : Fin d → Finset (Fin M) := fun i =>
    Finset.univ.filter (fun p : Fin M => pts p ∈ boxSet d z_B W ∧ z_B.ofLp i ≤ (pts p).ofLp i ∧ (pts p).ofLp i ≤ z_B.ofLp i + 2)
  let S_hi : Fin d → Finset (Fin M) := fun i =>
    Finset.univ.filter (fun p : Fin M => pts p ∈ boxSet d z_B W ∧ z_B.ofLp i + W - 2 ≤ (pts p).ofLp i ∧ (pts p).ofLp i ≤ z_B.ofLp i + W)
  have hcov : F_marg ⊆ (Finset.univ.biUnion S_lo) ∪ (Finset.univ.biUnion S_hi) := by
    intro p hp
    have hp' := (Finset.mem_filter.mp hp).2
    simp only [trimBox, mem_ofPred_eq, not_forall, not_and_or, not_le, not_lt] at hp'
    obtain ⟨i, hi⟩ := hp'.2
    have hbox := hp'.1 i
    rcases hi with hlt | hge
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
        Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp'.1, hbox.1, hlt.le⟩⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
        Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp'.1, hge, hbox.2.le⟩⟩)
  have hcard_le : (F_marg.card : ℝ) ≤ (∑ i : Fin d, ((S_lo i).card : ℝ)) + (∑ i : Fin d, ((S_hi i).card : ℝ)) := by
    have h1 : F_marg.card ≤ (Finset.univ.biUnion S_lo).card + (Finset.univ.biUnion S_hi).card :=
      (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
    have h2 : (Finset.univ.biUnion S_lo).card ≤ ∑ i : Fin d, (S_lo i).card := Finset.card_biUnion_le
    have h3 : (Finset.univ.biUnion S_hi).card ≤ ∑ i : Fin d, (S_hi i).card := Finset.card_biUnion_le
    exact_mod_cast h1.trans (Nat.add_le_add h2 h3)
  have hlo : ∀ i : Fin d, ((S_lo i).card : ℝ) ≤
      ((2 * (d : ℝ) * (1 + c_sep)) / c_sep) ^ d * (2 + c_sep) * W ^ (d - 1) := fun i => by
    have h := separated_slab_card_le hd hc_sep hsep z_B i (by linarith : 1 ≤ W) (a := z_B.ofLp i) (b := z_B.ofLp i + 2) (by norm_num)
    simpa [S_lo] using h
  have hhi : ∀ i : Fin d, ((S_hi i).card : ℝ) ≤
      ((2 * (d : ℝ) * (1 + c_sep)) / c_sep) ^ d * (2 + c_sep) * W ^ (d - 1) := fun i => by
    have h := separated_slab_card_le hd hc_sep hsep z_B i (by linarith : 1 ≤ W) (a := z_B.ofLp i + W - 2) (b := z_B.ofLp i + W) (by norm_num)
    simpa [S_hi, sub_sub_cancel_left] using h
  have hF_bd : (F_marg.card : ℝ) ≤
      (2 * (d : ℝ) * ((2 * (d : ℝ) * (1 + c_sep)) / c_sep) ^ d * (2 + c_sep)) * W ^ (d - 1) := by
    calc (F_marg.card : ℝ)
        ≤ (∑ i : Fin d, ((S_lo i).card : ℝ)) + (∑ i : Fin d, ((S_hi i).card : ℝ)) := hcard_le
      _ ≤ (∑ _i : Fin d, ((2 * (d : ℝ) * (1 + c_sep)) / c_sep) ^ d * (2 + c_sep) * W ^ (d - 1)) +
            (∑ _i : Fin d, ((2 * (d : ℝ) * (1 + c_sep)) / c_sep) ^ d * (2 + c_sep) * W ^ (d - 1)) :=
          by exact add_le_add (Finset.sum_le_sum fun i _ => hlo i) (Finset.sum_le_sum fun i _ => hhi i)
      _ = (2 * (d : ℝ) * ((2 * (d : ℝ) * (1 + c_sep)) / c_sep) ^ d * (2 + c_sep)) * W ^ (d - 1) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  convert hF_bd using 2
  exact congrArg Finset.card (Finset.filter_congr_decidable _ _ _)

/-- Scalar dyadic Gaussian sum bound: `∑_{m < M} (r_p * 2^m) * exp(-(r_p * 2^m)^2 / (16 L^2)) ≤ (2 + 2 C_ep2) L`. -/
private lemma dyadic_exp_sum_bound {C_ep2 L r_p : ℝ} (hC_ep2_pos : 0 < C_ep2)
    (hL_pos : 0 < L) (hr_pos : 0 < r_p)
    (hC_ep2 : ∀ u : ℝ, 0 ≤ u → u ^ 2 * Real.exp (-(u ^ 2) / 16) ≤ C_ep2)
    (M_sh : ℕ) :
    ∑ m ∈ Finset.range M_sh,
      (r_p * (2 : ℝ) ^ m) * Real.exp (-((r_p * (2 : ℝ) ^ m) ^ 2) / (16 * L ^ 2)) ≤ (2 + 2 * C_ep2) * L := by
  let S_lo := (Finset.range M_sh).filter (fun m => r_p * (2 : ℝ) ^ m ≤ L)
  let S_hi := (Finset.range M_sh).filter (fun m => L < r_p * (2 : ℝ) ^ m)
  have hpart : Finset.range M_sh = S_lo ∪ S_hi := by
    ext m; simp only [Finset.mem_union, Finset.mem_filter, S_lo, S_hi]
    exact ⟨fun hm => (le_or_gt (r_p * (2 : ℝ) ^ m) L).imp (fun h => ⟨hm, h⟩) (fun h => ⟨hm, h⟩),
           fun h => h.elim And.left And.left⟩
  have hdisj_lh : Disjoint S_lo S_hi := Finset.disjoint_left.mpr fun m h1 h2 =>
    not_lt_of_ge (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  rw [hpart, Finset.sum_union hdisj_lh]
  have hlo_bd : ∑ m ∈ S_lo, (r_p * (2 : ℝ) ^ m) * Real.exp (-((r_p * (2 : ℝ) ^ m) ^ 2) / (16 * L ^ 2)) ≤ 2 * L := by
    by_cases he : S_lo = ∅
    · rw [he, Finset.sum_empty]; positivity
    · let m_max := S_lo.max' (Finset.nonempty_iff_ne_empty.mpr he)
      have hm_max_mem : m_max ∈ S_lo := Finset.max'_mem S_lo _
      have hm_max_le : r_p * (2 : ℝ) ^ m_max ≤ L := (Finset.mem_filter.mp hm_max_mem).2
      have hsub_lo : S_lo ⊆ Finset.range (m_max + 1) := fun m hm =>
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' S_lo m hm))
      calc ∑ m ∈ S_lo, (r_p * (2 : ℝ) ^ m) * Real.exp (-((r_p * (2 : ℝ) ^ m) ^ 2) / (16 * L ^ 2))
          ≤ ∑ m ∈ S_lo, (r_p * (2 : ℝ) ^ m) := Finset.sum_le_sum fun m _ => by
            have hexp1 : Real.exp (-((r_p * (2 : ℝ) ^ m) ^ 2) / (16 * L ^ 2)) ≤ 1 :=
              Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
            have hnn : (0 : ℝ) ≤ r_p * (2 : ℝ) ^ m := by positivity
            nlinarith only [hexp1, hnn]
        _ ≤ ∑ m ∈ Finset.range (m_max + 1), (r_p * (2 : ℝ) ^ m) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_lo fun _ _ _ => by positivity
        _ = r_p * ∑ m ∈ Finset.range (m_max + 1), (2 : ℝ) ^ m := (Finset.mul_sum _ _ _).symm
        _ = r_p * ((2 : ℝ) ^ (m_max + 1) - 1) := by
            rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]; norm_num
        _ ≤ 2 * (r_p * (2 : ℝ) ^ m_max) := by rw [pow_succ]; nlinarith only [hr_pos]
        _ ≤ 2 * L := by linarith only [hm_max_le]
  have hhi_bd : ∑ m ∈ S_hi, (r_p * (2 : ℝ) ^ m) * Real.exp (-((r_p * (2 : ℝ) ^ m) ^ 2) / (16 * L ^ 2)) ≤ 2 * C_ep2 * L := by
    by_cases he : S_hi = ∅
    · rw [he, Finset.sum_empty]; positivity
    · let m_min := S_hi.min' (Finset.nonempty_iff_ne_empty.mpr he)
      have hm_min_mem : m_min ∈ S_hi := Finset.min'_mem S_hi _
      have hm_min_gt : L < r_p * (2 : ℝ) ^ m_min := (Finset.mem_filter.mp hm_min_mem).2
      have hterm_hi : ∀ m ∈ S_hi,
          (r_p * (2 : ℝ) ^ m) * Real.exp (-((r_p * (2 : ℝ) ^ m) ^ 2) / (16 * L ^ 2)) ≤
            C_ep2 * L * ((1 / 2 : ℝ) ^ (m - m_min)) := fun m hm => by
        have hge : m_min ≤ m := Finset.min'_le S_hi m hm
        have hrm_pos : 0 < r_p * (2 : ℝ) ^ m := by positivity
        have h2 := hC_ep2 ((r_p * (2 : ℝ) ^ m) / L) (by positivity)
        have h2' : (L ^ 2)⁻¹ * (r_p * (2 : ℝ) ^ m) ^ 2 *
            Real.exp (-((r_p * (2 : ℝ) ^ m) ^ 2) / (16 * L ^ 2)) ≤ C_ep2 := by
          have hsq_eq : ((r_p * (2 : ℝ) ^ m) / L) ^ 2 = (L ^ 2)⁻¹ * (r_p * (2 : ℝ) ^ m) ^ 2 := by
            rw [div_pow]; field_simp [hL_pos.ne']
          have hexp_eq : -(((r_p * (2 : ℝ) ^ m) / L) ^ 2) / 16 =
              -((r_p * (2 : ℝ) ^ m) ^ 2) / (16 * L ^ 2) := by
            rw [div_pow]; field_simp [hL_pos.ne']
          rwa [hexp_eq, hsq_eq] at h2
        have hrm_ge : L * (2 : ℝ) ^ (m - m_min) ≤ r_p * (2 : ℝ) ^ m := by
          have hpow : (2 : ℝ) ^ m = (2 : ℝ) ^ m_min * (2 : ℝ) ^ (m - m_min) := by
            rw [← pow_add, Nat.add_sub_of_le hge]
          rw [hpow, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right hm_min_gt.le (by positivity)
        have hinv : (r_p * (2 : ℝ) ^ m)⁻¹ ≤ L⁻¹ * ((1 / 2 : ℝ) ^ (m - m_min)) := by
          calc (r_p * (2 : ℝ) ^ m)⁻¹ ≤ (L * (2 : ℝ) ^ (m - m_min))⁻¹ :=
                inv_anti₀ (by positivity : 0 < L * (2 : ℝ) ^ (m - m_min)) hrm_ge
            _ = L⁻¹ * ((1 / 2 : ℝ) ^ (m - m_min)) := by
                rw [mul_inv, ← inv_pow, show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]
        have hmul : (r_p * (2 : ℝ) ^ m) * Real.exp (-((r_p * (2 : ℝ) ^ m) ^ 2) / (16 * L ^ 2)) ≤
            C_ep2 * L ^ 2 * (r_p * (2 : ℝ) ^ m)⁻¹ := by
          calc (r_p * (2 : ℝ) ^ m) * Real.exp (-((r_p * (2 : ℝ) ^ m) ^ 2) / (16 * L ^ 2))
              = L ^ 2 * ((L ^ 2)⁻¹ * (r_p * (2 : ℝ) ^ m) ^ 2 *
                  Real.exp (-((r_p * (2 : ℝ) ^ m) ^ 2) / (16 * L ^ 2))) * (r_p * (2 : ℝ) ^ m)⁻¹ := by
                  field_simp [hL_pos.ne', hrm_pos.ne']
            _ ≤ L ^ 2 * C_ep2 * (r_p * (2 : ℝ) ^ m)⁻¹ :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2' (by positivity)) (by positivity)
            _ = C_ep2 * L ^ 2 * (r_p * (2 : ℝ) ^ m)⁻¹ := by ring
        calc _ ≤ C_ep2 * L ^ 2 * (L⁻¹ * ((1 / 2 : ℝ) ^ (m - m_min))) :=
              hmul.trans (mul_le_mul_of_nonneg_left hinv (by positivity))
          _ = C_ep2 * L * ((1 / 2 : ℝ) ^ (m - m_min)) := by field_simp [hL_pos.ne']
      have hsub_hi : S_hi.image (fun m => m - m_min) ⊆ Finset.range (M_sh + 1) := by
        intro j hj; rcases Finset.mem_image.mp hj with ⟨m, hm, rfl⟩
        have hmlt : m < M_sh := Finset.mem_range.mp (Finset.mem_filter.mp hm).1
        exact Finset.mem_range.mpr (by omega)
      have hinj_sub : Set.InjOn (fun m => m - m_min) (S_hi : Set ℕ) := fun m₁ hm₁ m₂ hm₂ hEq => by
        have h1 : m_min ≤ m₁ := Finset.min'_le S_hi m₁ hm₁
        have h2 : m_min ≤ m₂ := Finset.min'_le S_hi m₂ hm₂
        dsimp only at hEq
        omega
      calc ∑ m ∈ S_hi, (r_p * (2 : ℝ) ^ m) * Real.exp (-((r_p * (2 : ℝ) ^ m) ^ 2) / (16 * L ^ 2))
          ≤ ∑ m ∈ S_hi, (C_ep2 * L * ((1 / 2 : ℝ) ^ (m - m_min))) := Finset.sum_le_sum hterm_hi
        _ = ∑ j ∈ S_hi.image (fun m => m - m_min), (C_ep2 * L * ((1 / 2 : ℝ) ^ j)) :=
            (Finset.sum_image (f := fun j => C_ep2 * L * ((1 / 2 : ℝ) ^ j)) hinj_sub).symm
        _ ≤ ∑ j ∈ Finset.range (M_sh + 1), (C_ep2 * L * ((1 / 2 : ℝ) ^ j)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_hi fun _ _ _ => by positivity
        _ = C_ep2 * L * ∑ j ∈ Finset.range (M_sh + 1), ((1 / 2 : ℝ) ^ j) := (Finset.mul_sum _ _ _).symm
        _ ≤ C_ep2 * L * 2 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
            have hdiv : ((1 / 2 : ℝ) ^ (M_sh + 1) - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2 : ℝ) ^ (M_sh + 1)) := by ring
            rw [hdiv]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (M_sh + 1)]
        _ = 2 * C_ep2 * L := by ring
  linarith only [hlo_bd, hhi_bd]

/-- Dyadic shell sum bound for shortK over a c0-separated point cloud at distance ≥ r_p ≥ 2 from x0. -/
private lemma separated_shortK_row_sum_bound {d N_p : ℕ} (hd : 2 ≤ d)
    {c0 C_sg C_ep2 L r_p : ℝ} (hc0_pos : 0 < c0) (hC_sg_pos : 0 < C_sg) (hC_ep2_pos : 0 < C_ep2)
    (hL1 : 1 ≤ L) (hr2 : 2 ≤ r_p)
    (hC_sg : ∀ L > 0, ∀ r > 0, shortK ((d : ℝ) - 1) L r ≤ C_sg * r ^ (-((d : ℝ) - 1)) * Real.exp (-(r ^ 2) / (2 * L ^ 2)))
    (hC_ep2 : ∀ u : ℝ, 0 ≤ u → u ^ 2 * Real.exp (-(u ^ 2) / 16) ≤ C_ep2)
    (A : Ed d →L[ℝ] Ed d) (hA_lo : ∀ v : Ed d, (1 / 2 : ℝ) * ‖v‖ ≤ ‖A v‖)
    (ptsP : Fin N_p → Ed d) (hptsP_sep : ∀ j₁ j₂ : Fin N_p, j₁ ≠ j₂ → c0 ≤ ‖ptsP j₁ - ptsP j₂‖)
    (x0 : Ed d) (hdist_lo : ∀ k : Fin N_p, r_p ≤ ‖x0 - ptsP k‖) :
    let C_pack : ℝ := ((4 + c0) / c0) ^ d
    let C_row : ℝ := (C_sg * (2 : ℝ) ^ (d - 1)) * C_pack * (2 + 2 * C_ep2)
    ∑ k : Fin N_p, shortK ((d : ℝ) - 1) L ‖A (x0 - ptsP k)‖ ≤
      C_row * L * Real.exp (-(r_p ^ 2) / (16 * L ^ 2)) := by
  intro C_pack C_row
  have hs_pos : 0 < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hL_pos : 0 < L := by linarith
  classical
  by_cases hcard0 : N_p = 0
  · have : IsEmpty (Fin N_p) := by rw [hcard0]; infer_instance
    simp; positivity
  -- Bound max distance `R_max_p` on `Fin N_p`
  have hne : (Finset.univ : Finset (Fin N_p)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hcard0))
  let R_max_p : ℝ := (Finset.univ.image (fun k : Fin N_p => ‖ptsP k - x0‖)).max' (hne.image _) + 1
  let M_sh : ℕ := Nat.clog 2 (Nat.ceil (R_max_p / r_p) + 1) + 1
  have hM_sh : R_max_p ≤ r_p * (2 : ℝ) ^ M_sh := by
    have h1 : ((Nat.ceil (R_max_p / r_p) + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 (Nat.ceil (R_max_p / r_p) + 1) := by
      exact_mod_cast Nat.le_pow_clog (by norm_num) _
    have h2 : R_max_p / r_p ≤ (Nat.ceil (R_max_p / r_p) : ℝ) := Nat.le_ceil _
    have h3 : (2 : ℝ) ^ Nat.clog 2 (Nat.ceil (R_max_p / r_p) + 1) ≤ (2 : ℝ) ^ M_sh :=
      pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)
    push_cast at h1
    have h4 : R_max_p ≤ (2 : ℝ) ^ M_sh * r_p := (div_le_iff₀ (by linarith)).mp (by linarith)
    linarith
  let Sh : ℕ → Finset (Fin N_p) := fun m =>
    Finset.univ.filter (fun k => r_p * (2 : ℝ) ^ m ≤ ‖ptsP k - x0‖ ∧ ‖ptsP k - x0‖ < r_p * (2 : ℝ) ^ (m + 1))
  have hcov : (Finset.univ : Finset (Fin N_p)) ⊆ (Finset.range M_sh).biUnion Sh := by
    intro k _
    have hk_lo : r_p ≤ ‖ptsP k - x0‖ := by rw [norm_sub_rev]; exact hdist_lo k
    have hk_hi : ‖ptsP k - x0‖ < R_max_p := by
      have hle := Finset.le_max' _ _ (Finset.mem_image_of_mem (fun k : Fin N_p => ‖ptsP k - x0‖) (Finset.mem_univ k))
      dsimp [R_max_p]; linarith
    have hex : ∃ m : ℕ, ‖ptsP k - x0‖ < r_p * (2 : ℝ) ^ (m + 1) := ⟨M_sh, lt_of_lt_of_le hk_hi (by
      have : r_p * (2 : ℝ) ^ M_sh ≤ r_p * (2 : ℝ) ^ (M_sh + 1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (Nat.le_succ M_sh)) (by linarith)
      linarith)⟩
    have hm_hi : ‖ptsP k - x0‖ < r_p * (2 : ℝ) ^ (Nat.find hex + 1) := Nat.find_spec hex
    have hm_lo : r_p * (2 : ℝ) ^ (Nat.find hex) ≤ ‖ptsP k - x0‖ := by
      generalize hfind : Nat.find hex = m
      cases m with
      | zero => simpa using hk_lo
      | succ j =>
        have hmin := Nat.find_min hex (show j < Nat.find hex by rw [hfind]; exact Nat.lt_succ_self j)
        push Not at hmin; exact hmin
    have hm_lt : Nat.find hex < M_sh := by
      by_contra hge; push Not at hge
      have hpow : r_p * (2 : ℝ) ^ M_sh ≤ r_p * (2 : ℝ) ^ (Nat.find hex) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hge) (by linarith)
      linarith
    exact Finset.mem_biUnion.mpr ⟨Nat.find hex, Finset.mem_range.mpr hm_lt,
      Finset.mem_filter.mpr ⟨Finset.mem_univ k, hm_lo, hm_hi⟩⟩
  have hdisj : (Finset.range M_sh : Set ℕ).PairwiseDisjoint Sh := fun i _ j _ hij =>
    Finset.disjoint_left.mpr fun k hki hkj => by
      have hi := (Finset.mem_filter.mp hki).2
      have hj := (Finset.mem_filter.mp hkj).2
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hle : r_p * (2 : ℝ) ^ (i + 1) ≤ r_p * (2 : ℝ) ^ j :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hlt) (by linarith)
        linarith
      · have hle : r_p * (2 : ℝ) ^ (j + 1) ≤ r_p * (2 : ℝ) ^ i :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hgt) (by linarith)
        linarith
  have hshell : ∀ m ∈ Finset.range M_sh,
      ∑ k ∈ Sh m, shortK ((d : ℝ) - 1) L ‖A (x0 - ptsP k)‖ ≤
        (C_sg * (2 : ℝ) ^ (d - 1)) * C_pack * Real.exp (-(r_p ^ 2) / (16 * L ^ 2)) *
          ((r_p * (2 : ℝ) ^ m) * Real.exp (-((r_p * (2 : ℝ) ^ m) ^ 2) / (16 * L ^ 2))) := by
    intro m _
    have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hrm_pos : 0 < r_p * (2 : ℝ) ^ m := by positivity
    have hrm_ge1 : 1 ≤ r_p * (2 : ℝ) ^ m := by have : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num); nlinarith
    have hcard_m : ((Sh m).card : ℝ) ≤ C_pack * (r_p * (2 : ℝ) ^ m) ^ d := by
      have hsub : Sh m ⊆ Finset.univ.filter (fun k => ‖ptsP k - x0‖ ≤ r_p * (2 : ℝ) ^ (m + 1)) :=
        fun k hk => Finset.mem_filter.mpr ⟨Finset.mem_univ k, (Finset.mem_filter.mp hk).2.2.le⟩
      have hc := separated_ball_card_le hc0_pos hptsP_sep (x0) (r := r_p * (2 : ℝ) ^ (m + 1)) (by positivity)
      have hle1 : ((Sh m).card : ℝ) ≤ ((Finset.univ.filter (fun k => ‖ptsP k - x0‖ ≤ r_p * (2 : ℝ) ^ (m + 1))).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      have hsc : (2 * (r_p * (2 : ℝ) ^ (m + 1)) + c0) / c0 ≤ ((4 + c0) / c0) * (r_p * (2 : ℝ) ^ m) := by
        rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hc0_pos, pow_succ]; nlinarith
      calc ((Sh m).card : ℝ)
          ≤ ((2 * (r_p * (2 : ℝ) ^ (m + 1)) + c0) / c0) ^ d := hle1.trans hc
        _ ≤ (((4 + c0) / c0) * (r_p * (2 : ℝ) ^ m)) ^ d := pow_le_pow_left₀ (by positivity) hsc d
        _ = C_pack * (r_p * (2 : ℝ) ^ m) ^ d := mul_pow _ _ _
    have hterm : ∀ k ∈ Sh m, shortK ((d : ℝ) - 1) L ‖A (x0 - ptsP k)‖ ≤
        (C_sg * (2 : ℝ) ^ (d - 1)) * (r_p * (2 : ℝ) ^ m) ^ (-((d : ℝ) - 1)) *
          Real.exp (-((r_p * (2 : ℝ) ^ m) ^ 2) / (8 * L ^ 2)) := fun k hk => by
      have hk1 := (Finset.mem_filter.mp hk).2
      have hk_ge : r_p * (2 : ℝ) ^ m ≤ ‖x0 - ptsP k‖ := by rw [norm_sub_rev]; exact hk1.1
      have hbil := hA_lo (x0 - ptsP k)
      have hA_ge : (1 / 2 : ℝ) * (r_p * (2 : ℝ) ^ m) ≤ ‖A (x0 - ptsP k)‖ := by linarith
      refine (hC_sg L hL_pos ‖A (x0 - ptsP k)‖ (by linarith)).trans ?_
      have hrp : ‖A (x0 - ptsP k)‖ ^ (-((d : ℝ) - 1)) ≤ (2 : ℝ) ^ (d - 1) * (r_p * (2 : ℝ) ^ m) ^ (-((d : ℝ) - 1)) := by
        have h := Real.rpow_le_rpow_of_nonpos (z := -((d : ℝ) - 1)) (by positivity) hA_ge (by linarith)
        rw [Real.mul_rpow (by norm_num) hrm_pos.le] at h
        have h2 : (1 / 2 : ℝ) ^ (-((d : ℝ) - 1)) = (2 : ℝ) ^ (d - 1) := by
          rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv,
            show ((d : ℝ) - 1) = ((d - 1 : ℕ) : ℝ) by rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one], Real.rpow_natCast]
        rwa [h2] at h
      have hexp : Real.exp (-(‖A (x0 - ptsP k)‖ ^ 2) / (2 * L ^ 2)) ≤
          Real.exp (-((r_p * (2 : ℝ) ^ m) ^ 2) / (8 * L ^ 2)) := by
        refine Real.exp_le_exp.mpr ?_
        have hsq : (1 / 4 : ℝ) * (r_p * (2 : ℝ) ^ m) ^ 2 ≤ ‖A (x0 - ptsP k)‖ ^ 2 := by
          have h := pow_le_pow_left₀ (by positivity) hA_ge 2; ring_nf at h ⊢; linarith
        rw [neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ (by positivity) (by positivity)]
        have h8 : ‖A (x0 - ptsP k)‖ ^ 2 * (8 * L ^ 2) = (4 * ‖A (x0 - ptsP k)‖ ^ 2) * (2 * L ^ 2) := by ring
        rw [h8]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      calc C_sg * ‖A (x0 - ptsP k)‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖A (x0 - ptsP k)‖ ^ 2) / (2 * L ^ 2))
          ≤ C_sg * ((2 : ℝ) ^ (d - 1) * (r_p * (2 : ℝ) ^ m) ^ (-((d : ℝ) - 1))) *
              Real.exp (-((r_p * (2 : ℝ) ^ m) ^ 2) / (8 * L ^ 2)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hrp hC_sg_pos.le) hexp (Real.exp_pos _).le (by positivity)
        _ = _ := by ring
    have hpow_c : (r_p * (2 : ℝ) ^ m) ^ d * (r_p * (2 : ℝ) ^ m) ^ (-((d : ℝ) - 1)) = r_p * (2 : ℝ) ^ m := by
      rw [Real.rpow_neg hrm_pos.le, show ((d : ℝ) - 1) = ((d - 1 : ℕ) : ℝ) by
        rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one], Real.rpow_natCast]
      have hd_pow : (r_p * (2 : ℝ) ^ m) ^ d = (r_p * (2 : ℝ) ^ m) ^ (d - 1) * (r_p * (2 : ℝ) ^ m) := by
        conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
      rw [hd_pow]; field_simp [hrm_pos.ne']
    have hexp_split : Real.exp (-((r_p * (2 : ℝ) ^ m) ^ 2) / (8 * L ^ 2)) ≤
        Real.exp (-(r_p ^ 2) / (16 * L ^ 2)) * Real.exp (-((r_p * (2 : ℝ) ^ m) ^ 2) / (16 * L ^ 2)) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have hsq_ge : r_p ^ 2 ≤ (r_p * (2 : ℝ) ^ m) ^ 2 :=
        pow_le_pow_left₀ (by linarith) (by have : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num); nlinarith) 2
      rw [neg_div, neg_div, neg_div, ← neg_add, neg_le_neg_iff]
      have hsum : r_p ^ 2 / (16 * L ^ 2) + (r_p * (2 : ℝ) ^ m) ^ 2 / (16 * L ^ 2) ≤
          (2 * (r_p * (2 : ℝ) ^ m) ^ 2) / (16 * L ^ 2) := by
        rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      exact hsum.trans_eq (by ring)
    calc ∑ k ∈ Sh m, shortK ((d : ℝ) - 1) L ‖A (x0 - ptsP k)‖
        ≤ ∑ _k ∈ Sh m, ((C_sg * (2 : ℝ) ^ (d - 1)) * (r_p * (2 : ℝ) ^ m) ^ (-((d : ℝ) - 1)) *
            Real.exp (-((r_p * (2 : ℝ) ^ m) ^ 2) / (8 * L ^ 2))) := Finset.sum_le_sum hterm
      _ = ((Sh m).card : ℝ) * ((C_sg * (2 : ℝ) ^ (d - 1)) * (r_p * (2 : ℝ) ^ m) ^ (-((d : ℝ) - 1)) *
            Real.exp (-((r_p * (2 : ℝ) ^ m) ^ 2) / (8 * L ^ 2))) := by simp
      _ ≤ (C_pack * (r_p * (2 : ℝ) ^ m) ^ d) * ((C_sg * (2 : ℝ) ^ (d - 1)) * (r_p * (2 : ℝ) ^ m) ^ (-((d : ℝ) - 1)) *
            Real.exp (-((r_p * (2 : ℝ) ^ m) ^ 2) / (8 * L ^ 2))) :=
          mul_le_mul_of_nonneg_right hcard_m (by positivity)
      _ = (C_sg * (2 : ℝ) ^ (d - 1)) * C_pack * ((r_p * (2 : ℝ) ^ m) ^ d * (r_p * (2 : ℝ) ^ m) ^ (-((d : ℝ) - 1))) *
            Real.exp (-((r_p * (2 : ℝ) ^ m) ^ 2) / (8 * L ^ 2)) := by ring
      _ = (C_sg * (2 : ℝ) ^ (d - 1)) * C_pack * (r_p * (2 : ℝ) ^ m) *
            Real.exp (-((r_p * (2 : ℝ) ^ m) ^ 2) / (8 * L ^ 2)) := by rw [hpow_c]
      _ ≤ (C_sg * (2 : ℝ) ^ (d - 1)) * C_pack * (r_p * (2 : ℝ) ^ m) *
            (Real.exp (-(r_p ^ 2) / (16 * L ^ 2)) * Real.exp (-((r_p * (2 : ℝ) ^ m) ^ 2) / (16 * L ^ 2))) :=
          mul_le_mul_of_nonneg_left hexp_split (by positivity)
      _ = _ := by ring
  have hsum_m : ∑ m ∈ Finset.range M_sh,
      (r_p * (2 : ℝ) ^ m) * Real.exp (-((r_p * (2 : ℝ) ^ m) ^ 2) / (16 * L ^ 2)) ≤ (2 + 2 * C_ep2) * L :=
    dyadic_exp_sum_bound hC_ep2_pos hL_pos (by linarith) hC_ep2 M_sh
  calc ∑ k : Fin N_p, shortK ((d : ℝ) - 1) L ‖A (x0 - ptsP k)‖
      ≤ ∑ k ∈ (Finset.range M_sh).biUnion Sh, shortK ((d : ℝ) - 1) L ‖A (x0 - ptsP k)‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ => shortK_nonneg hs_pos hL_pos _
    _ = ∑ m ∈ Finset.range M_sh, ∑ k ∈ Sh m, shortK ((d : ℝ) - 1) L ‖A (x0 - ptsP k)‖ :=
        Finset.sum_biUnion hdisj
    _ ≤ ∑ m ∈ Finset.range M_sh, ((C_sg * (2 : ℝ) ^ (d - 1)) * C_pack * Real.exp (-(r_p ^ 2) / (16 * L ^ 2)) *
          ((r_p * (2 : ℝ) ^ m) * Real.exp (-((r_p * (2 : ℝ) ^ m) ^ 2) / (16 * L ^ 2)))) :=
        Finset.sum_le_sum hshell
    _ = (C_sg * (2 : ℝ) ^ (d - 1)) * C_pack * Real.exp (-(r_p ^ 2) / (16 * L ^ 2)) *
          ∑ m ∈ Finset.range M_sh, ((r_p * (2 : ℝ) ^ m) * Real.exp (-((r_p * (2 : ℝ) ^ m) ^ 2) / (16 * L ^ 2))) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (C_sg * (2 : ℝ) ^ (d - 1)) * C_pack * Real.exp (-(r_p ^ 2) / (16 * L ^ 2)) * ((2 + 2 * C_ep2) * L) :=
        mul_le_mul_of_nonneg_left hsum_m (by positivity)
    _ = C_row * L * Real.exp (-(r_p ^ 2) / (16 * L ^ 2)) := by dsimp [C_row]; ring

lemma trimBox_cross_cell_shortK_bound (d : ℕ) (hd : 2 ≤ d) {c_sep : ℝ} (hc_sep : 0 < c_sep) :
    ∃ C_xc > 0, ∀ (M : ℕ) (pts : Fin M → Ed d),
      (∀ p q : Fin M, p ≠ q → c_sep ≤ ‖pts p - pts q‖) →
      ∀ (z_B : Ed d) {W L : ℝ} (K : ℕ) (A : Ed d →L[ℝ] Ed d),
        4 ≤ W → 1 ≤ L → ‖A - ContinuousLinearMap.id ℝ (Ed d)‖ ≤ 1 / 4 →
        let _ := Classical.decPred (fun p : Fin M => pts p ∈ trimBox d z_B W)
        ∑ p ∈ Finset.univ.filter (fun p : Fin M => pts p ∈ trimBox d z_B W),
          ∑ q ∈ Finset.univ.filter (fun q : Fin M => pts q ∈ trimBox d z_B W),
            ∑ Δℓ ∈ (latFinset d K).erase 0,
              shortK ((d : ℝ) - 1) L ‖A ((pts p - pts q) + latVec d W Δℓ)‖ ≤
          C_xc * W ^ (d - 1) * L ^ 2 := by
  have : NeZero d := ⟨by omega⟩
  have hs_pos : 0 < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  obtain ⟨C_sg, hC_sg_pos, hC_sg⟩ := shortK_gauss_bound ((d : ℝ) - 1) hs_pos
  obtain ⟨C_ep2, hC_ep2_pos, hC_ep2⟩ := rpow_mul_exp_neg_sq_le (by norm_num : (0 : ℝ) < 16) 2
  let c0 : ℝ := min c_sep 2
  have hc0_pos : 0 < c0 := lt_min hc_sep (by norm_num)
  let C_pack : ℝ := ((4 + c0) / c0) ^ d
  let C_slab : ℝ := 2 * (d : ℝ) * ((2 * (d : ℝ) * (1 + c_sep)) / c_sep) ^ d * (1 + c_sep)
  let C_row : ℝ := (C_sg * (2 : ℝ) ^ (d - 1)) * C_pack * (2 + 2 * C_ep2)
  let C_xc : ℝ := C_slab * C_row * (2 + 2 * C_ep2)
  refine ⟨C_xc, by positivity, fun M pts hsep z_B {W L} K A hW4 hL1 hA => ?_⟩
  classical
  have hW_pos : 0 < W := by linarith
  have hL_pos : 0 < L := by linarith
  let I_tr := Finset.univ.filter (fun p : Fin M => pts p ∈ trimBox d z_B W)
  let Λ0 := (latFinset d K).erase 0
  have hA_lo : ∀ v : Ed d, (1 / 2 : ℝ) * ‖v‖ ≤ ‖A v‖ := fun v => by
    have hdiff : ‖A v - v‖ ≤ (1 / 4 : ℝ) * ‖v‖ := by
      have := (A - ContinuousLinearMap.id ℝ (Ed d)).le_opNorm v
      simpa using this.trans (mul_le_mul_of_nonneg_right hA (norm_nonneg v))
    have h1 : ‖v‖ - ‖A v‖ ≤ ‖A v - v‖ := by simpa [norm_sub_rev] using norm_sub_norm_le v (A v)
    linarith [norm_nonneg v]
  -- Index all translated points `y(q, Δℓ) = pts q - latVec W Δℓ` for `(q, Δℓ) ∈ I_tr ×ˢ Λ0`
  let P_ext := I_tr ×ˢ Λ0
  let y_ext : Fin M × (Fin d → ℤ) → Ed d := fun a => pts a.1 - latVec d W a.2
  have hy_sep : ∀ a ∈ P_ext, ∀ b ∈ P_ext, a ≠ b → c0 ≤ ‖y_ext a - y_ext b‖ := fun a ha b hb hab => by
    have ha1 : pts a.1 ∈ trimBox d z_B W := (Finset.mem_filter.mp (Finset.mem_product.mp ha).1).2
    have hb1 : pts b.1 ∈ trimBox d z_B W := (Finset.mem_filter.mp (Finset.mem_product.mp hb).1).2
    by_cases hℓ : a.2 = b.2
    · have hq : a.1 ≠ b.1 := fun h => hab (Prod.ext h hℓ)
      have heq : y_ext a - y_ext b = pts a.1 - pts b.1 := by simp [y_ext, hℓ]
      rw [heq]; exact (min_le_left _ _).trans (hsep a.1 b.1 hq)
    · have hex : ∃ i : Fin d, a.2 i ≠ b.2 i := by
        by_contra hall; push Not at hall; exact hℓ (funext hall)
      obtain ⟨i, hi⟩ := hex
      have hdiff_int : (1 : ℝ) ≤ |(a.2 i - b.2 i : ℤ)| := by
        have hne : a.2 i - b.2 i ≠ 0 := sub_ne_zero.mpr hi
        exact_mod_cast Int.one_le_abs hne
      have hcoord : 4 ≤ |(y_ext a - y_ext b).ofLp i| := by
        have h1 : (y_ext a - y_ext b).ofLp i = (pts a.1).ofLp i - (pts b.1).ofLp i - W * ((a.2 i - b.2 i : ℤ) : ℝ) := by
          simp [y_ext, latVec]; ring
        have h2 : |(pts a.1).ofLp i - (pts b.1).ofLp i| ≤ W - 4 := by
          rw [abs_le]; exact ⟨by linarith [(ha1 i).1, (hb1 i).2], by linarith [(ha1 i).2, (hb1 i).1]⟩
        have h3 : W ≤ |W * ((a.2 i - b.2 i : ℤ) : ℝ)| := by
          rw [abs_mul, abs_of_pos hW_pos]; nlinarith [show (1 : ℝ) ≤ |((a.2 i - b.2 i : ℤ) : ℝ)| by exact_mod_cast hdiff_int]
        rw [h1]
        have htri : |W * ((a.2 i - b.2 i : ℤ) : ℝ)| - |(pts a.1).ofLp i - (pts b.1).ofLp i| ≤
            |(pts a.1).ofLp i - (pts b.1).ofLp i - W * ((a.2 i - b.2 i : ℤ) : ℝ)| := by
          rw [abs_sub_comm ((pts a.1).ofLp i - (pts b.1).ofLp i)]
          exact abs_sub_abs_le_abs_sub _ _
        linarith
      exact (min_le_right _ _).trans (by linarith [abs_coord_le_norm (y_ext a - y_ext b) i])
  -- For any `p ∈ I_tr` and `r_p > 0` with `∀ a ∈ P_ext, r_p ≤ ‖pts p - y_ext a‖` and `r_p ≥ 2`,
  -- sum `shortK` over all `a ∈ P_ext` via dyadic shells `[2^m * r_p, 2^(m+1) * r_p]`!
  have hrow_bd : ∀ p ∈ I_tr, ∀ (r_p : ℝ), 2 ≤ r_p → (∀ a ∈ P_ext, r_p ≤ ‖pts p - y_ext a‖) →
      ∑ a ∈ P_ext, shortK ((d : ℝ) - 1) L ‖A (pts p - y_ext a)‖ ≤
        C_row * L * Real.exp (-(r_p ^ 2) / (16 * L ^ 2)) := by
    intro p _ r_p hr2 hdist_lo
    let eP := P_ext.equivFin.symm
    let ptsP : Fin P_ext.card → Ed d := fun k => y_ext (eP k).1
    have hptsP_sep : ∀ j₁ j₂ : Fin P_ext.card, j₁ ≠ j₂ → c0 ≤ ‖ptsP j₁ - ptsP j₂‖ := fun j₁ j₂ hne =>
      hy_sep (eP j₁).1 (eP j₁).2 (eP j₂).1 (eP j₂).2 (fun h => hne (eP.injective (Subtype.ext h)))
    have hsum_eq : ∑ a ∈ P_ext, shortK ((d : ℝ) - 1) L ‖A (pts p - y_ext a)‖ =
        ∑ k : Fin P_ext.card, shortK ((d : ℝ) - 1) L ‖A (pts p - ptsP k)‖ := by
      rw [← Finset.sum_attach P_ext]
      exact Fintype.sum_equiv eP.symm _ _ fun a => by dsimp [ptsP]; rw [Equiv.apply_symm_apply]
    rw [hsum_eq]
    exact separated_shortK_row_sum_bound hd hc0_pos hC_sg_pos hC_ep2_pos hL1 hr2 hC_sg hC_ep2 A hA_lo
      ptsP hptsP_sep (pts p) (fun k => hdist_lo (eP k).1 (eP k).2)
  -- Stratify `p ∈ I_tr` by integer distance `k = ⌊dist_∞(pts p, ∂B)⌋ ∈ [2, ⌈W⌉]`!
  let K_W : ℕ := Nat.ceil W + 1
  have hd_ne : (Finset.univ : Finset (Fin d)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
  let distBdy : Ed d → ℝ := fun u =>
    Finset.univ.inf' hd_ne fun i : Fin d => min (u.ofLp i - z_B.ofLp i) (z_B.ofLp i + W - u.ofLp i)
  let Layer : ℕ → Finset (Fin M) := fun k =>
    I_tr.filter (fun p => (k : ℝ) ≤ distBdy (pts p) ∧ distBdy (pts p) < (k : ℝ) + 1)
  have hLayer_cov : I_tr ⊆ (Finset.range K_W).biUnion Layer := by
    intro p hp
    have hp_tr : pts p ∈ trimBox d z_B W := (Finset.mem_filter.mp hp).2
    have hδ_nn : 0 ≤ distBdy (pts p) := by
      dsimp [distBdy]; rw [Finset.le_inf'_iff]; intro i _
      exact le_min (by linarith [(hp_tr i).1]) (by linarith [(hp_tr i).2])
    have hδ_le : distBdy (pts p) ≤ W := by
      have h0 := Finset.inf'_le (f := fun i : Fin d => min ((pts p).ofLp i - z_B.ofLp i) (z_B.ofLp i + W - (pts p).ofLp i))
        (Finset.mem_univ ⟨0, by omega⟩)
      exact h0.trans ((min_le_left _ _).trans (by linarith [(hp_tr ⟨0, by omega⟩).2]))
    let k := Nat.floor (distBdy (pts p))
    have hk_le : (k : ℝ) ≤ distBdy (pts p) := Nat.floor_le hδ_nn
    have hk_lt : distBdy (pts p) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hk_range : k < K_W := by
      have h1 : (k : ℝ) ≤ W := hk_le.trans hδ_le
      have h2 : k ≤ Nat.ceil W := Nat.floor_le_ceil _ |>.trans (Nat.ceil_mono hδ_le)
      omega
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hk_range, Finset.mem_filter.mpr ⟨hp, hk_le, hk_lt⟩⟩
  have hLayer_disj : (Finset.range K_W : Set ℕ).PairwiseDisjoint Layer := fun k₁ _ k₂ _ hne =>
    Finset.disjoint_left.mpr fun p h1 h2 => by
      have hk1 := (Finset.mem_filter.mp h1).2
      have hk2 := (Finset.mem_filter.mp h2).2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast hlt
        linarith
      · have : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast hgt
        linarith
  have hLayer_card : ∀ k : ℕ, ((Layer k).card : ℝ) ≤ C_slab * W ^ (d - 1) := fun k => by
    let S_lo : Fin d → Finset (Fin M) := fun i =>
      Finset.univ.filter (fun p : Fin M => pts p ∈ boxSet d z_B W ∧
        z_B.ofLp i + (k : ℝ) ≤ (pts p).ofLp i ∧ (pts p).ofLp i ≤ z_B.ofLp i + (k : ℝ) + 1)
    let S_hi : Fin d → Finset (Fin M) := fun i =>
      Finset.univ.filter (fun p : Fin M => pts p ∈ boxSet d z_B W ∧
        z_B.ofLp i + W - (k : ℝ) - 1 ≤ (pts p).ofLp i ∧ (pts p).ofLp i ≤ z_B.ofLp i + W - (k : ℝ))
    have hsub : Layer k ⊆ (Finset.univ.biUnion S_lo) ∪ (Finset.univ.biUnion S_hi) := by
      intro p hp
      have hp1 := Finset.mem_filter.mp hp
      have hp_tr : pts p ∈ trimBox d z_B W := (Finset.mem_filter.mp hp1.1).2
      have hp_box : pts p ∈ boxSet d z_B W := trimBox_subset_boxSet d z_B W hp_tr
      obtain ⟨i, _, hi_eq⟩ := Finset.exists_mem_eq_inf' hd_ne
        (fun i : Fin d => min ((pts p).ofLp i - z_B.ofLp i) (z_B.ofLp i + W - (pts p).ofLp i))
      have hmin_lo : (k : ℝ) ≤ min ((pts p).ofLp i - z_B.ofLp i) (z_B.ofLp i + W - (pts p).ofLp i) :=
        hi_eq ▸ hp1.2.1
      have hmin_hi : min ((pts p).ofLp i - z_B.ofLp i) (z_B.ofLp i + W - (pts p).ofLp i) < (k : ℝ) + 1 :=
        hi_eq ▸ hp1.2.2
      rcases le_total ((pts p).ofLp i - z_B.ofLp i) (z_B.ofLp i + W - (pts p).ofLp i) with hle | hge
      · rw [min_eq_left hle] at hmin_lo hmin_hi
        exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
          Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp_box, by linarith, by linarith⟩⟩)
      · rw [min_eq_right hge] at hmin_lo hmin_hi
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
          Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp_box, by linarith, by linarith⟩⟩)
    have hcard_le : ((Layer k).card : ℝ) ≤ (∑ i : Fin d, ((S_lo i).card : ℝ)) + (∑ i : Fin d, ((S_hi i).card : ℝ)) := by
      have h1 : (Layer k).card ≤ (Finset.univ.biUnion S_lo).card + (Finset.univ.biUnion S_hi).card :=
        (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      exact_mod_cast h1.trans (Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le)
    have hlo : ∀ i : Fin d, ((S_lo i).card : ℝ) ≤
        ((2 * (d : ℝ) * (1 + c_sep)) / c_sep) ^ d * (1 + c_sep) * W ^ (d - 1) := fun i => by
      have h := separated_slab_card_le (by omega) hc_sep hsep z_B i (by linarith : 1 ≤ W)
        (a := z_B.ofLp i + (k : ℝ)) (b := z_B.ofLp i + (k : ℝ) + 1) (by norm_num)
      simpa [S_lo] using h
    have hhi : ∀ i : Fin d, ((S_hi i).card : ℝ) ≤
        ((2 * (d : ℝ) * (1 + c_sep)) / c_sep) ^ d * (1 + c_sep) * W ^ (d - 1) := fun i => by
      have h := separated_slab_card_le (by omega) hc_sep hsep z_B i (by linarith : 1 ≤ W)
        (a := z_B.ofLp i + W - (k : ℝ) - 1) (b := z_B.ofLp i + W - (k : ℝ)) (by norm_num)
      have hab_eq : (z_B.ofLp i + W - (k : ℝ)) - (z_B.ofLp i + W - (k : ℝ) - 1) = 1 := by ring
      rw [hab_eq] at h; simpa [S_hi] using h
    calc ((Layer k).card : ℝ)
        ≤ (∑ i : Fin d, ((S_lo i).card : ℝ)) + (∑ i : Fin d, ((S_hi i).card : ℝ)) := hcard_le
      _ ≤ (∑ _i : Fin d, ((2 * (d : ℝ) * (1 + c_sep)) / c_sep) ^ d * (1 + c_sep) * W ^ (d - 1)) +
            (∑ _i : Fin d, ((2 * (d : ℝ) * (1 + c_sep)) / c_sep) ^ d * (1 + c_sep) * W ^ (d - 1)) :=
          by exact add_le_add (Finset.sum_le_sum fun i _ => hlo i) (Finset.sum_le_sum fun i _ => hhi i)
      _ = C_slab * W ^ (d - 1) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          dsimp [C_slab]; ring
  have hLayer_bd : ∀ k ∈ Finset.range K_W,
      ∑ p ∈ Layer k, ∑ a ∈ P_ext, shortK ((d : ℝ) - 1) L ‖A (pts p - y_ext a)‖ ≤
        C_slab * W ^ (d - 1) * (C_row * L * Real.exp (-((k : ℝ) ^ 2) / (16 * L ^ 2))) := fun k _ => by
    have hpt : ∀ p ∈ Layer k, ∑ a ∈ P_ext, shortK ((d : ℝ) - 1) L ‖A (pts p - y_ext a)‖ ≤
        C_row * L * Real.exp (-((k : ℝ) ^ 2) / (16 * L ^ 2)) := fun p hp => by
      have hp1 := Finset.mem_filter.mp hp
      have hp_tr : pts p ∈ trimBox d z_B W := (Finset.mem_filter.mp hp1.1).2
      have hδ_ge2 : 2 ≤ distBdy (pts p) := by
        dsimp [distBdy]; rw [Finset.le_inf'_iff]; intro i _
        exact le_min (by linarith [(hp_tr i).1]) (by linarith [(hp_tr i).2])
      have hdist : ∀ a ∈ P_ext, distBdy (pts p) ≤ ‖pts p - y_ext a‖ := fun a ha => by
        have ha1 := Finset.mem_product.mp ha
        have hq_tr : pts a.1 ∈ trimBox d z_B W := (Finset.mem_filter.mp ha1.1).2
        have hℓ_ne : a.2 ≠ 0 := (Finset.mem_erase.mp ha1.2).1
        have hex : ∃ i : Fin d, a.2 i ≠ 0 := by by_contra h; push Not at h; exact hℓ_ne (funext h)
        obtain ⟨i, hi⟩ := hex
        have hδ_le_i : distBdy (pts p) ≤ min ((pts p).ofLp i - z_B.ofLp i) (z_B.ofLp i + W - (pts p).ofLp i) :=
          Finset.inf'_le _ (Finset.mem_univ i)
        have hcoord_eq : (pts p - y_ext a).ofLp i = (pts p).ofLp i - (pts a.1).ofLp i + W * (a.2 i : ℝ) := by
          simp [y_ext, latVec]; ring
        have hcoord_ge : distBdy (pts p) ≤ |(pts p - y_ext a).ofLp i| := by
          rcases lt_or_gt_of_ne hi with hneg | hpos
          · have hle_neg1 : (a.2 i : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
            have h1 : (pts p - y_ext a).ofLp i ≤ -(z_B.ofLp i + W - (pts p).ofLp i) := by
              rw [hcoord_eq]; nlinarith [(hq_tr i).1]
            have h2 : z_B.ofLp i + W - (pts p).ofLp i ≤ |(pts p - y_ext a).ofLp i| := by
              rw [← abs_neg]; exact le_trans (by linarith) (le_abs_self _)
            exact hδ_le_i.trans ((min_le_right _ _).trans h2)
          · have hge_1 : (1 : ℝ) ≤ (a.2 i : ℝ) := by exact_mod_cast hpos
            have h1 : (pts p).ofLp i - z_B.ofLp i ≤ (pts p - y_ext a).ofLp i := by
              rw [hcoord_eq]; nlinarith [(hq_tr i).2]
            exact hδ_le_i.trans ((min_le_left _ _).trans (h1.trans (le_abs_self _)))
        exact hcoord_ge.trans (abs_coord_le_norm (pts p - y_ext a) i)
      refine (hrow_bd p hp1.1 (distBdy (pts p)) hδ_ge2 hdist).trans ?_
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have hsq : (k : ℝ) ^ 2 ≤ (distBdy (pts p)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg k) hp1.2.1 2
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_right hsq (by positivity)
    calc ∑ p ∈ Layer k, ∑ a ∈ P_ext, shortK ((d : ℝ) - 1) L ‖A (pts p - y_ext a)‖
        ≤ ∑ _p ∈ Layer k, (C_row * L * Real.exp (-((k : ℝ) ^ 2) / (16 * L ^ 2))) := Finset.sum_le_sum hpt
      _ = ((Layer k).card : ℝ) * (C_row * L * Real.exp (-((k : ℝ) ^ 2) / (16 * L ^ 2))) := by simp
      _ ≤ (C_slab * W ^ (d - 1)) * (C_row * L * Real.exp (-((k : ℝ) ^ 2) / (16 * L ^ 2))) :=
          mul_le_mul_of_nonneg_right (hLayer_card k) (by positivity)
  -- Bound `∑_{k < K_W} exp(-k^2 / (16 L^2)) ≤ (2 + 2 * C_ep2) * L`!
  have hsum_exp : ∑ k ∈ Finset.range K_W, Real.exp (-((k : ℝ) ^ 2) / (16 * L ^ 2)) ≤ (2 + 2 * C_ep2) * L := by
    let K_L : ℕ := Nat.ceil L
    have hKL_ge1 : 1 ≤ K_L := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hL_pos).ne'
    have hKL_geL : L ≤ (K_L : ℝ) := Nat.le_ceil L
    have hKL_lt : (K_L : ℝ) < L + 1 := Nat.ceil_lt_add_one hL_pos.le
    let A_lo := (Finset.range K_W).filter (fun k => k < K_L)
    let A_hi := (Finset.range K_W).filter (fun k => K_L ≤ k)
    have hpart : Finset.range K_W = A_lo ∪ A_hi := by
      ext k; simp only [Finset.mem_union, Finset.mem_filter, A_lo, A_hi]
      exact ⟨fun hk => (lt_or_ge k K_L).imp (fun h => ⟨hk, h⟩) (fun h => ⟨hk, h⟩),
             fun h => h.elim And.left And.left⟩
    have hdisj_lh : Disjoint A_lo A_hi := Finset.disjoint_left.mpr fun k h1 h2 =>
      not_lt_of_ge (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    rw [hpart, Finset.sum_union hdisj_lh]
    have hlo : ∑ k ∈ A_lo, Real.exp (-((k : ℝ) ^ 2) / (16 * L ^ 2)) ≤ 2 * L := by
      calc ∑ k ∈ A_lo, Real.exp (-((k : ℝ) ^ 2) / (16 * L ^ 2))
          ≤ ∑ _k ∈ A_lo, (1 : ℝ) := Finset.sum_le_sum fun k _ =>
            Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
        _ = (A_lo.card : ℝ) := by simp
        _ ≤ (K_L : ℝ) := by
            have hsub : A_lo ⊆ Finset.range K_L := fun k hk => Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
            have : A_lo.card ≤ (Finset.range K_L).card := Finset.card_le_card hsub
            rw [Finset.card_range] at this; exact_mod_cast this
        _ ≤ 2 * L := by linarith
    have hhi : ∑ k ∈ A_hi, Real.exp (-((k : ℝ) ^ 2) / (16 * L ^ 2)) ≤ 2 * C_ep2 * L := by
      -- Telescoping bound: `∑_{k ∈ Ico K_L (max K_L K_W)} 1 / k^2 ≤ 2 / K_L ≤ 2 / L`!
      have htele : ∀ n : ℕ, ∑ j ∈ Finset.range n, (1 : ℝ) / ((K_L + j : ℕ) : ℝ) ^ 2 ≤ 2 / (K_L : ℝ) := by
        intro n
        cases n with
        | zero => simp; positivity
        | succ m =>
          rw [Finset.sum_range_succ']
          have h0 : (1 : ℝ) / ((K_L + 0 : ℕ) : ℝ) ^ 2 ≤ 1 / (K_L : ℝ) := by
            simp only [add_zero]
            have hK1 : (1 : ℝ) ≤ (K_L : ℝ) := by exact_mod_cast hKL_ge1
            have hKsq : (K_L : ℝ) ≤ (K_L : ℝ) ^ 2 := by nlinarith
            exact one_div_le_one_div_of_le (by positivity) hKsq
          have htail : ∑ j ∈ Finset.range m, (1 : ℝ) / ((K_L + (j + 1) : ℕ) : ℝ) ^ 2 ≤ 1 / (K_L : ℝ) := by
            have hstep : ∀ j : ℕ, (1 : ℝ) / ((K_L + (j + 1) : ℕ) : ℝ) ^ 2 ≤
                1 / ((K_L + j : ℕ) : ℝ) - 1 / ((K_L + (j + 1) : ℕ) : ℝ) := fun j => by
              have ha : (0 : ℝ) < ((K_L + j : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < K_L + j)
              have hb : ((K_L + (j + 1) : ℕ) : ℝ) = ((K_L + j : ℕ) : ℝ) + 1 := by push_cast; ring
              have hne : ((K_L + j : ℕ) : ℝ) + 1 ≠ 0 := by linarith only [ha]
              rw [hb, div_sub_div _ _ ha.ne' hne]
              have hnum : 1 * (((K_L + j : ℕ) : ℝ) + 1) - ((K_L + j : ℕ) : ℝ) * 1 = 1 := by ring
              rw [hnum]
              exact one_div_le_one_div_of_le (by positivity) (by nlinarith only [ha])
            calc ∑ j ∈ Finset.range m, (1 : ℝ) / ((K_L + (j + 1) : ℕ) : ℝ) ^ 2
                ≤ ∑ j ∈ Finset.range m, (1 / ((K_L + j : ℕ) : ℝ) - 1 / ((K_L + (j + 1) : ℕ) : ℝ)) :=
                  Finset.sum_le_sum fun j _ => hstep j
              _ = 1 / ((K_L + 0 : ℕ) : ℝ) - 1 / ((K_L + m : ℕ) : ℝ) := by
                  simpa using Finset.sum_range_sub' (fun j => (1 : ℝ) / ((K_L + j : ℕ) : ℝ)) m
              _ ≤ 1 / (K_L : ℝ) := by simp only [add_zero]; linarith [show (0 : ℝ) ≤ 1 / ((K_L + m : ℕ) : ℝ) by positivity]
          have hadd2 : (1 : ℝ) / (K_L : ℝ) + 1 / (K_L : ℝ) = 2 / (K_L : ℝ) := by ring
          linarith only [h0, htail, hadd2]
      have hterm_k : ∀ k ∈ A_hi, Real.exp (-((k : ℝ) ^ 2) / (16 * L ^ 2)) ≤ C_ep2 * L ^ 2 * (1 / (k : ℝ) ^ 2) := fun k hk => by
        have hk_pos : (0 : ℝ) < (k : ℝ) := by
          have : K_L ≤ k := (Finset.mem_filter.mp hk).2
          exact_mod_cast (by omega : 0 < k)
        have h2 := hC_ep2 ((k : ℝ) / L) (by positivity)
        have h2' : (L ^ 2)⁻¹ * (k : ℝ) ^ 2 * Real.exp (-((k : ℝ) ^ 2) / (16 * L ^ 2)) ≤ C_ep2 := by
          have hsq_eq : ((k : ℝ) / L) ^ 2 = (L ^ 2)⁻¹ * (k : ℝ) ^ 2 := by
            rw [div_pow]; field_simp [hL_pos.ne']
          have hexp_eq : -(((k : ℝ) / L) ^ 2) / 16 = -((k : ℝ) ^ 2) / (16 * L ^ 2) := by
            rw [div_pow]; field_simp [hL_pos.ne']
          rwa [hexp_eq, hsq_eq] at h2
        calc Real.exp (-((k : ℝ) ^ 2) / (16 * L ^ 2))
            = L ^ 2 * ((L ^ 2)⁻¹ * (k : ℝ) ^ 2 * Real.exp (-((k : ℝ) ^ 2) / (16 * L ^ 2))) * (1 / (k : ℝ) ^ 2) := by
              field_simp [hL_pos.ne', hk_pos.ne']
          _ ≤ L ^ 2 * C_ep2 * (1 / (k : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2' (by positivity)) (by positivity)
          _ = C_ep2 * L ^ 2 * (1 / (k : ℝ) ^ 2) := by ring
      have hsub_hi : A_hi ⊆ (Finset.range K_W).image (fun j => K_L + j) := by
        intro k hk
        have h1 := Finset.mem_filter.mp hk
        have h2 : k < K_W := Finset.mem_range.mp h1.1
        exact Finset.mem_image.mpr ⟨k - K_L, Finset.mem_range.mpr (by omega), by omega⟩
      have hinj_add : Set.InjOn (fun j => K_L + j) (Finset.range K_W : Set ℕ) := fun j₁ _ j₂ _ h => by
        dsimp only at h; omega
      calc ∑ k ∈ A_hi, Real.exp (-((k : ℝ) ^ 2) / (16 * L ^ 2))
          ≤ ∑ k ∈ A_hi, (C_ep2 * L ^ 2 * (1 / (k : ℝ) ^ 2)) := Finset.sum_le_sum hterm_k
        _ ≤ ∑ k ∈ (Finset.range K_W).image (fun j => K_L + j), (C_ep2 * L ^ 2 * (1 / (k : ℝ) ^ 2)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_hi fun _ _ _ => by positivity
        _ = ∑ j ∈ Finset.range K_W, (C_ep2 * L ^ 2 * (1 / ((K_L + j : ℕ) : ℝ) ^ 2)) :=
            Finset.sum_image hinj_add
        _ = C_ep2 * L ^ 2 * ∑ j ∈ Finset.range K_W, (1 / ((K_L + j : ℕ) : ℝ) ^ 2) := (Finset.mul_sum _ _ _).symm
        _ ≤ C_ep2 * L ^ 2 * (2 / (K_L : ℝ)) := mul_le_mul_of_nonneg_left (htele K_W) (by positivity)
        _ ≤ C_ep2 * L ^ 2 * (2 / L) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num) hL_pos hKL_geL) (by positivity)
        _ = 2 * C_ep2 * L := by field_simp [hL_pos.ne']
    linarith
  -- Combine all layers!
  have hsum_eq : ∑ p ∈ I_tr, ∑ q ∈ I_tr, ∑ Δℓ ∈ Λ0, shortK ((d : ℝ) - 1) L ‖A ((pts p - pts q) + latVec d W Δℓ)‖ =
      ∑ p ∈ I_tr, ∑ a ∈ P_ext, shortK ((d : ℝ) - 1) L ‖A (pts p - y_ext a)‖ := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun Δℓ _ => ?_
    have heq : (pts p - pts q) + latVec d W Δℓ = pts p - y_ext (q, Δℓ) := by dsimp [y_ext]; abel
    rw [heq]
  have hfinal : ∑ p ∈ I_tr, ∑ q ∈ I_tr, ∑ Δℓ ∈ Λ0,
      shortK ((d : ℝ) - 1) L ‖A ((pts p - pts q) + latVec d W Δℓ)‖ ≤ C_xc * W ^ (d - 1) * L ^ 2 := by
    rw [hsum_eq]
    calc ∑ p ∈ I_tr, ∑ a ∈ P_ext, shortK ((d : ℝ) - 1) L ‖A (pts p - y_ext a)‖
        ≤ ∑ p ∈ (Finset.range K_W).biUnion Layer, ∑ a ∈ P_ext, shortK ((d : ℝ) - 1) L ‖A (pts p - y_ext a)‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg hLayer_cov fun _ _ _ => Finset.sum_nonneg fun _ _ => shortK_nonneg hs_pos hL_pos _
      _ = ∑ k ∈ Finset.range K_W, ∑ p ∈ Layer k, ∑ a ∈ P_ext, shortK ((d : ℝ) - 1) L ‖A (pts p - y_ext a)‖ :=
          Finset.sum_biUnion hLayer_disj
      _ ≤ ∑ k ∈ Finset.range K_W, (C_slab * W ^ (d - 1) * (C_row * L * Real.exp (-((k : ℝ) ^ 2) / (16 * L ^ 2)))) :=
          Finset.sum_le_sum hLayer_bd
      _ = C_slab * W ^ (d - 1) * (C_row * L) * ∑ k ∈ Finset.range K_W, Real.exp (-((k : ℝ) ^ 2) / (16 * L ^ 2)) := by
          simp_rw [← mul_assoc]; rw [← Finset.mul_sum]
      _ ≤ C_slab * W ^ (d - 1) * (C_row * L) * ((2 + 2 * C_ep2) * L) :=
          mul_le_mul_of_nonneg_left hsum_exp (by positivity)
      _ = C_xc * W ^ (d - 1) * L ^ 2 := by dsimp [C_xc]; ring
  convert hfinal using 2

end Conjectures.EdgePublic.GeoNewtonianCapEndpoint.CompetitorShift
