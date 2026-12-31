import Mathlib
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.SphereGeom
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.EqualAreaChart
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ShortKernel
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.TruncatedCount
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.TruncatedBivariate
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ChartPullback
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.BoxKernel
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.BoxKernelAbs
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.BoxEnergy
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.CompetitorShift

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
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.CompetitorShift

namespace Conjectures.EdgePublic.GeoNewtonianCapEndpoint.CompetitorShiftExp

open Classical

/-! ### Section 3: Shifted Periodic Competitor `shiftPts` and Short-Range Energy Expectation -/

private lemma integrable_comp_det_one {d : ℕ} (T : Ed d ≃L[ℝ] Ed d)
    (hdet : LinearMap.det T.toLinearMap = 1) {f : Ed d → ℝ} (hf : Integrable f volume) :
    Integrable (fun u : Ed d => f (T u)) volume := by
  have hmp : MeasurePreserving (T : Ed d → Ed d) volume volume := measurePreserving_of_det_eq_one T hdet
  have hemb : MeasurableEmbedding (T : Ed d → Ed d) := T.toHomeomorph.measurableEmbedding
  exact (hmp.integrable_comp_emb hemb).mpr hf

/-- Indices of points lying inside the trimmed source box `trimBox d z_B W`. -/
def shiftTrimSet (d : ℕ) {M : ℕ} (pts : Fin M → Ed d) (z_B : Ed d) (W : ℝ) : Finset (Fin M) :=
  letI := Classical.decPred (fun p : Fin M => pts p ∈ trimBox d z_B W)
  Finset.univ.filter (fun p : Fin M => pts p ∈ trimBox d z_B W)

lemma mem_shiftTrimSet {d M : ℕ} {pts : Fin M → Ed d} {z_B : Ed d} {W : ℝ} {p : Fin M} :
    p ∈ shiftTrimSet d pts z_B W ↔ pts p ∈ trimBox d z_B W := by
  unfold shiftTrimSet; simp [Finset.mem_filter]

/-- Fixed index cardinality of the periodized trimmed configuration `shiftPts`. -/
def shiftIndexCard (d : ℕ) {M : ℕ} (pts : Fin M → Ed d) (z_B : Ed d) (W : ℝ) : ℕ :=
  (shiftTrimSet d pts z_B W ×ˢ latFinset d (5 * d)).card

/-- The shifted periodic configuration `Z(v_sh)` mapped from `trimBox d z_B W` into target box `z_D`
by the volume-preserving linear map `T` and torus shift `v_sh ∈ [0, W)^d`. -/
def shiftPts (d : ℕ) {M : ℕ} (pts : Fin M → Ed d) (z_B z_D : Ed d) (W : ℝ)
    (T : Ed d ≃L[ℝ] Ed d) (v_sh : Ed d) : Fin (shiftIndexCard d pts z_B W) → Ed d :=
  fun idx =>
    let a := ((shiftTrimSet d pts z_B W ×ˢ latFinset d (5 * d)).equivFin.symm idx).1
    z_D + T (pts a.1 - z_B + latVec d W a.2 + v_sh)

/-- Uniform separation of the shifted periodic competitor `shiftPts` for every `v_sh : Ed d`. -/
lemma shiftPts_separation {d M : ℕ} {pts : Fin M → Ed d} {c_sep : ℝ} (_hc_sep : 0 < c_sep)
    (hsep : ∀ p q : Fin M, p ≠ q → c_sep ≤ ‖pts p - pts q‖)
    (z_B z_D : Ed d) {W : ℝ} (hW4 : 4 ≤ W)
    (T : Ed d ≃L[ℝ] Ed d) (hT_lo : ∀ v : Ed d, (1 / 2 : ℝ) * ‖v‖ ≤ ‖T v‖) (v_sh : Ed d) :
    ∀ a b : Fin (shiftIndexCard d pts z_B W), a ≠ b →
      ((1 / 2 : ℝ) * min c_sep 4) ≤ ‖shiftPts d pts z_B z_D W T v_sh a - shiftPts d pts z_B z_D W T v_sh b‖ := by
  intro a b hab
  have hW_pos : 0 < W := by linarith
  let e := (shiftTrimSet d pts z_B W ×ˢ latFinset d (5 * d)).equivFin.symm
  let pa := (e a).1
  let pb := (e b).1
  have hpa_mem : pa ∈ shiftTrimSet d pts z_B W ×ˢ latFinset d (5 * d) := (e a).2
  have hpb_mem : pb ∈ shiftTrimSet d pts z_B W ×ˢ latFinset d (5 * d) := (e b).2
  have hne : pa ≠ pb := fun h => hab (e.injective (Subtype.ext h))
  have hpa_tr : pts pa.1 ∈ trimBox d z_B W :=
    mem_shiftTrimSet.mp (Finset.mem_product.mp hpa_mem).1
  have hpb_tr : pts pb.1 ∈ trimBox d z_B W :=
    mem_shiftTrimSet.mp (Finset.mem_product.mp hpb_mem).1
  have hdiff_eq : shiftPts d pts z_B z_D W T v_sh a - shiftPts d pts z_B z_D W T v_sh b =
      T ((pts pa.1 - pts pb.1) + latVec d W (pa.2 - pb.2)) := by
    dsimp only [shiftPts, pa, pb, e]
    rw [add_sub_add_left_eq_sub, ← map_sub]
    congr 1; rw [latVec_sub]
    ext i; simp only [WithLp.ofLp_add, WithLp.ofLp_sub, Pi.add_apply, Pi.sub_apply]; ring
  rw [hdiff_eq]
  have hnorm_ge : min c_sep 4 ≤ ‖(pts pa.1 - pts pb.1) + latVec d W (pa.2 - pb.2)‖ := by
    by_cases hℓ : pa.2 = pb.2
    · have hpq : pa.1 ≠ pb.1 := fun h => hne (Prod.ext h hℓ)
      rw [hℓ, sub_self, latVec_zero, add_zero]
      exact (min_le_left _ _).trans (hsep pa.1 pb.1 hpq)
    · have hex : ∃ i : Fin d, pa.2 i ≠ pb.2 i := by by_contra h; push Not at h; exact hℓ (funext h)
      obtain ⟨i, hi⟩ := hex
      have hdiff_int : (1 : ℝ) ≤ |((pa.2 i - pb.2 i : ℤ) : ℝ)| := by
        exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hi)
      have h1 : ((pts pa.1 - pts pb.1) + latVec d W (pa.2 - pb.2)).ofLp i =
          W * ((pa.2 i - pb.2 i : ℤ) : ℝ) + ((pts pa.1).ofLp i - (pts pb.1).ofLp i) := by
        simp [latVec]; ring
      have h2 : |(pts pa.1).ofLp i - (pts pb.1).ofLp i| ≤ W - 4 := by
        rw [abs_le]; exact ⟨by linarith [(hpa_tr i).1, (hpb_tr i).2], by linarith [(hpa_tr i).2, (hpb_tr i).1]⟩
      have h3 : W ≤ |W * ((pa.2 i - pb.2 i : ℤ) : ℝ)| := by
        rw [abs_mul, abs_of_pos hW_pos]; nlinarith
      have hcoord : 4 ≤ |((pts pa.1 - pts pb.1) + latVec d W (pa.2 - pb.2)).ofLp i| := by
        rw [h1]
        have htri := abs_sub_abs_le_abs_sub (W * ((pa.2 i - pb.2 i : ℤ) : ℝ)) (-((pts pa.1).ofLp i - (pts pb.1).ofLp i))
        rw [sub_neg_eq_add, abs_neg] at htri; linarith
      exact (min_le_right _ _).trans (hcoord.trans (abs_coord_le_norm _ i))
  exact (mul_le_mul_of_nonneg_left hnorm_ge (by norm_num)).trans (hT_lo _)

/-- Exact expectation of any box-integrable test function `f` summed over `shiftPts v_sh ∩ boxSet d z_D W`. -/
theorem shiftPts_expectation_sum_eq {d M : ℕ} (pts : Fin M → Ed d) (z_B z_D : Ed d) {W : ℝ} (hW : 0 < W)
    (T : Ed d ≃L[ℝ] Ed d) (hdet : LinearMap.det T.toLinearMap = 1)
    (hTinv : ‖T.symm.toContinuousLinearMap‖ ≤ 2)
    {f : Ed d → ℝ} (hf : IntegrableOn f (boxSet d z_D W) volume) :
    IntegrableOn (fun v_sh : Ed d => ∑ a : Fin (shiftIndexCard d pts z_B W),
        if shiftPts d pts z_B z_D W T v_sh a ∈ boxSet d z_D W
        then f (shiftPts d pts z_B z_D W T v_sh a) else 0) (boxSet d 0 W) volume ∧
    ∫ v_sh in boxSet d 0 W, (∑ a : Fin (shiftIndexCard d pts z_B W),
        if shiftPts d pts z_B z_D W T v_sh a ∈ boxSet d z_D W
        then f (shiftPts d pts z_B z_D W T v_sh a) else 0) ∂volume =
      ((shiftTrimSet d pts z_B W).card : ℝ) * ∫ x in boxSet d z_D W, f x ∂volume := by
  let I_tr := shiftTrimSet d pts z_B W
  let Λ := latFinset d (5 * d)
  let e := (I_tr ×ˢ Λ).equivFin.symm
  have hrew : ∀ v_sh : Ed d,
      (∑ a : Fin (shiftIndexCard d pts z_B W),
        if shiftPts d pts z_B z_D W T v_sh a ∈ boxSet d z_D W
        then f (shiftPts d pts z_B z_D W T v_sh a) else 0) =
      ∑ p ∈ I_tr, ∑ ℓ ∈ Λ,
        if z_D + T (pts p - z_B + latVec d W ℓ + v_sh) ∈ boxSet d z_D W
        then f (z_D + T (pts p - z_B + latVec d W ℓ + v_sh)) else 0 := fun v_sh => by
    rw [← Finset.sum_product']
    have h1 : (∑ a : Fin (shiftIndexCard d pts z_B W),
          if shiftPts d pts z_B z_D W T v_sh a ∈ boxSet d z_D W
          then f (shiftPts d pts z_B z_D W T v_sh a) else 0) =
        ∑ a : {x // x ∈ I_tr ×ˢ Λ},
          if z_D + T (pts a.1.1 - z_B + latVec d W a.1.2 + v_sh) ∈ boxSet d z_D W
          then f (z_D + T (pts a.1.1 - z_B + latVec d W a.1.2 + v_sh)) else 0 :=
      Fintype.sum_equiv e _ _ (fun _ => rfl)
    rw [h1, Finset.univ_eq_attach]
    exact Finset.sum_attach (I_tr ×ˢ Λ) fun x =>
      if z_D + T (pts x.1 - z_B + latVec d W x.2 + v_sh) ∈ boxSet d z_D W
      then f (z_D + T (pts x.1 - z_B + latVec d W x.2 + v_sh)) else 0
  simp_rw [hrew]
  have hterm_int : ∀ p ∈ I_tr, ∀ ℓ ∈ Λ,
      IntegrableOn (fun v_sh : Ed d =>
        if z_D + T (pts p - z_B + latVec d W ℓ + v_sh) ∈ boxSet d z_D W
        then f (z_D + T (pts p - z_B + latVec d W ℓ + v_sh)) else 0) (boxSet d 0 W) volume := by
    intro p _ ℓ _
    have hind_int : Integrable (Set.indicator (boxSet d z_D W) f) volume :=
      (integrable_indicator_iff (measurableSet_boxSet d z_D W)).mpr hf
    have heq_fn : (fun v_sh : Ed d =>
        if z_D + T (pts p - z_B + latVec d W ℓ + v_sh) ∈ boxSet d z_D W
        then f (z_D + T (pts p - z_B + latVec d W ℓ + v_sh)) else 0) =
        fun v_sh => (Set.indicator (boxSet d z_D W) f)
          (T (v_sh + (pts p - z_B + latVec d W ℓ + T.symm z_D))) := by
      funext v_sh
      have harg : T (v_sh + (pts p - z_B + latVec d W ℓ + T.symm z_D)) =
          z_D + T (pts p - z_B + latVec d W ℓ + v_sh) := by
        rw [T.map_add, T.map_add (pts p - z_B + latVec d W ℓ) (T.symm z_D), T.apply_symm_apply,
          T.map_add (pts p - z_B + latVec d W ℓ) v_sh]
        ext i; simp only [WithLp.ofLp_add, Pi.add_apply]; ring
      rw [harg, Set.indicator]
    rw [heq_fn]
    have hcomp1 : Integrable (fun u : Ed d => (Set.indicator (boxSet d z_D W) f) (T u)) volume :=
      integrable_comp_det_one T hdet hind_int
    exact (hcomp1.comp_add_right (pts p - z_B + latVec d W ℓ + T.symm z_D)).integrableOn
  have hsum_int_p : ∀ p ∈ I_tr, IntegrableOn (fun v_sh : Ed d => ∑ ℓ ∈ Λ,
      if z_D + T (pts p - z_B + latVec d W ℓ + v_sh) ∈ boxSet d z_D W
      then f (z_D + T (pts p - z_B + latVec d W ℓ + v_sh)) else 0) (boxSet d 0 W) volume :=
    fun p hp => integrable_finsetSum Λ fun ℓ hℓ => hterm_int p hp ℓ hℓ
  refine ⟨integrable_finsetSum I_tr hsum_int_p, ?_⟩
  rw [integral_finsetSum I_tr hsum_int_p]
  have hp_eq : ∀ p ∈ I_tr,
      ∫ v_sh in boxSet d 0 W, (∑ ℓ ∈ Λ,
        if z_D + T (pts p - z_B + latVec d W ℓ + v_sh) ∈ boxSet d z_D W
        then f (z_D + T (pts p - z_B + latVec d W ℓ + v_sh)) else 0) ∂volume =
      ∫ x in boxSet d z_D W, f x ∂volume := fun p hp => by
    have hp_box : pts p ∈ boxSet d z_B W := trimBox_subset_boxSet d z_B W (mem_shiftTrimSet.mp hp)
    have hp0_norm : ‖pts p - z_B‖ ≤ (d : ℝ) * W := by
      refine norm_le_of_coord_le hW.le fun i => ?_
      have hi := hp_box i
      rw [PiLp.sub_apply, abs_le]; exact ⟨by linarith, by linarith⟩
    have hK : (d : ℝ) + 3 * (d : ℝ) ≤ ((5 * d : ℕ) : ℝ) := by push_cast; linarith
    exact integral_sum_lattice_box_eq hW (Nat.cast_nonneg d) T hdet hTinv z_D (pts p - z_B) hp0_norm hK hf
  rw [Finset.sum_congr rfl hp_eq, Finset.sum_const, nsmul_eq_mul]

private lemma shortK_full_integral_data {d : ℕ} (hd : 2 ≤ d)
    {C_sg C_int0 L : ℝ} (hC_sg_pos : 0 < C_sg) (hL_pos : 0 < L)
    (hC_sg : ∀ L' : ℝ, 0 < L' → ∀ r : ℝ, 0 < r →
      shortK ((d : ℝ) - 1) L' r ≤ C_sg * r ^ (-((d : ℝ) - 1)) * Real.exp (-(r ^ 2) / (2 * L' ^ 2)))
    (hh_int : Integrable (fun v : Ed d => ‖v‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖v‖ ^ 2) / (2 * L ^ 2))) volume)
    (hh_le : ∫ v : Ed d, ‖v‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖v‖ ^ 2) / (2 * L ^ 2)) ∂volume ≤ C_int0 * L) :
    let c_sh : ℝ := ∫ v : Ed d, shortK ((d : ℝ) - 1) L ‖v‖ ∂volume
    c_sh ≤ C_sg * C_int0 * L ∧
    (∀ (E_lin : Ed d ≃L[ℝ] Ed d), LinearMap.det E_lin.toLinearMap = 1 → ∀ x : Ed d,
      Integrable (fun y : Ed d => shortK ((d : ℝ) - 1) L ‖E_lin (x - y)‖) volume ∧
      ∫ y : Ed d, shortK ((d : ℝ) - 1) L ‖E_lin (x - y)‖ ∂volume = c_sh) := by
  intro c_sh
  have : NeZero d := ⟨by omega⟩
  have hs_pos : 0 < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hsh_int : Integrable (fun v : Ed d => shortK ((d : ℝ) - 1) L ‖v‖) volume := by
    have hdom := hh_int.const_mul C_sg
    refine hdom.mono' ((measurable_shortK hs_pos hL_pos).comp continuous_norm.measurable).aestronglyMeasurable ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : Ed d))] with v hv
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    rw [Real.norm_eq_abs, abs_of_nonneg (shortK_nonneg hs_pos hL_pos _)]
    simpa [mul_assoc] using hC_sg L hL_pos ‖v‖ hv_pos
  have hc_sh_le : c_sh ≤ C_sg * C_int0 * L := by
    have hle : ∀ᵐ v : Ed d ∂volume, shortK ((d : ℝ) - 1) L ‖v‖ ≤
        C_sg * (‖v‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖v‖ ^ 2) / (2 * L ^ 2))) := by
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : Ed d))] with v hv
      simpa [mul_assoc] using hC_sg L hL_pos ‖v‖ (norm_pos_iff.mpr hv)
    calc c_sh ≤ ∫ v : Ed d, C_sg * (‖v‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖v‖ ^ 2) / (2 * L ^ 2))) ∂volume :=
          integral_mono_ae hsh_int (hh_int.const_mul C_sg) hle
      _ = C_sg * ∫ v : Ed d, ‖v‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖v‖ ^ 2) / (2 * L ^ 2)) ∂volume :=
          integral_const_mul _ _
      _ ≤ C_sg * (C_int0 * L) := mul_le_mul_of_nonneg_left hh_le hC_sg_pos.le
      _ = C_sg * C_int0 * L := by ring
  refine ⟨hc_sh_le, fun E_lin hdetE x => ?_⟩
  have hi1 : Integrable (fun v : Ed d => shortK ((d : ℝ) - 1) L ‖E_lin v‖) volume :=
    integrable_comp_det_one E_lin hdetE (f := fun v : Ed d => shortK ((d : ℝ) - 1) L ‖v‖) hsh_int
  refine ⟨hi1.comp_sub_left x, ?_⟩
  rw [integral_sub_left_eq_self (fun v : Ed d => shortK ((d : ℝ) - 1) L ‖E_lin v‖) volume x]
  simpa [zero_add] using integral_comp_affine_det_one E_lin hdetE 0
    (fun u : Ed d => shortK ((d : ℝ) - 1) L ‖u‖)

private lemma shiftPts_pairD_integrable {d M : ℕ}
    (pts : Fin M → Ed d) (z_B z_D : Ed d) {W L : ℝ} (hW_pos : 0 < W)
    (A_D T : Ed d ≃L[ℝ] Ed d) :
    IntegrableOn (fun v_sh : Ed d =>
      ∑ a : Fin (shiftIndexCard d pts z_B W), ∑ b : Fin (shiftIndexCard d pts z_B W),
        if shiftPts d pts z_B z_D W T v_sh a ∈ boxSet d z_D W ∧
           shiftPts d pts z_B z_D W T v_sh b ∈ boxSet d z_D W ∧ a ≠ b
        then shortK ((d : ℝ) - 1) L ‖A_D (shiftPts d pts z_B z_D W T v_sh a - shiftPts d pts z_B z_D W T v_sh b)‖ else 0)
      (boxSet d 0 W) volume := by
  let D := boxSet d z_D W
  let A_B : Ed d →L[ℝ] Ed d := A_D.toContinuousLinearMap.comp T.toContinuousLinearMap
  let I_tr := shiftTrimSet d pts z_B W
  let Λ := latFinset d (5 * d)
  have hDm : MeasurableSet D := measurableSet_boxSet d z_D W
  have hQ0_fin : volume (boxSet d 0 W) < ⊤ := by
    rw [volume_boxSet_ennreal d 0 hW_pos.le]; exact ENNReal.ofReal_lt_top
  refine integrable_finsetSum Finset.univ fun a _ => integrable_finsetSum Finset.univ fun b _ => ?_
  let e := (I_tr ×ˢ Λ).equivFin.symm
  let c_ab : ℝ := if a ≠ b then
    shortK ((d : ℝ) - 1) L ‖A_B ((pts (e a).1.1 - pts (e b).1.1) + latVec d W ((e a).1.2 - (e b).1.2))‖ else 0
  have hconst : ∀ v_sh : Ed d,
      (if shiftPts d pts z_B z_D W T v_sh a ∈ D ∧ shiftPts d pts z_B z_D W T v_sh b ∈ D ∧ a ≠ b
       then shortK ((d : ℝ) - 1) L ‖A_D (shiftPts d pts z_B z_D W T v_sh a - shiftPts d pts z_B z_D W T v_sh b)‖ else 0) =
      Set.indicator {v_sh : Ed d | shiftPts d pts z_B z_D W T v_sh a ∈ D ∧ shiftPts d pts z_B z_D W T v_sh b ∈ D}
        (fun _ => c_ab) v_sh := fun v_sh => by
    have hdiff : A_D (shiftPts d pts z_B z_D W T v_sh a - shiftPts d pts z_B z_D W T v_sh b) =
        A_B ((pts (e a).1.1 - pts (e b).1.1) + latVec d W ((e a).1.2 - (e b).1.2)) := by
      change A_D (shiftPts d pts z_B z_D W T v_sh a - shiftPts d pts z_B z_D W T v_sh b) =
        A_D (T ((pts (e a).1.1 - pts (e b).1.1) + latVec d W ((e a).1.2 - (e b).1.2)))
      congr 1; dsimp only [shiftPts, e, I_tr, Λ]
      rw [add_sub_add_left_eq_sub, ← map_sub]; congr 1; rw [latVec_sub]
      ext i; simp only [WithLp.ofLp_add, WithLp.ofLp_sub, Pi.add_apply, Pi.sub_apply]; ring
    by_cases hmem : shiftPts d pts z_B z_D W T v_sh a ∈ D ∧ shiftPts d pts z_B z_D W T v_sh b ∈ D
    · rw [Set.indicator_of_mem (show v_sh ∈ _ from hmem)]
      dsimp only [c_ab]
      simp only [hmem.1, hmem.2, true_and, hdiff]
    · rw [Set.indicator_of_notMem (show v_sh ∉ _ from hmem)]
      have hnot : ¬(shiftPts d pts z_B z_D W T v_sh a ∈ D ∧ shiftPts d pts z_B z_D W T v_sh b ∈ D ∧ a ≠ b) :=
        fun h => hmem ⟨h.1, h.2.1⟩
      simp only [hnot, ↓reduceIte]
  change IntegrableOn (fun v_sh : Ed d =>
      if shiftPts d pts z_B z_D W T v_sh a ∈ D ∧ shiftPts d pts z_B z_D W T v_sh b ∈ D ∧ a ≠ b
      then shortK ((d : ℝ) - 1) L ‖A_D (shiftPts d pts z_B z_D W T v_sh a - shiftPts d pts z_B z_D W T v_sh b)‖ else 0)
    (boxSet d 0 W) volume
  simp_rw [hconst]
  have hcont_a : Continuous (fun v_sh : Ed d => shiftPts d pts z_B z_D W T v_sh a) :=
    continuous_const.add (T.continuous.comp (continuous_const.add continuous_id))
  have hcont_b : Continuous (fun v_sh : Ed d => shiftPts d pts z_B z_D W T v_sh b) :=
    continuous_const.add (T.continuous.comp (continuous_const.add continuous_id))
  have hS_m : MeasurableSet {v_sh : Ed d | shiftPts d pts z_B z_D W T v_sh a ∈ D ∧ shiftPts d pts z_B z_D W T v_sh b ∈ D} :=
    (hcont_a.measurable hDm).inter (hcont_b.measurable hDm)
  exact (integrableOn_const hQ0_fin.ne).indicator hS_m

private lemma shiftPts_pairD_pointwise_le {d M : ℕ} (hd : 2 ≤ d)
    (pts : Fin M → Ed d) (z_B z_D : Ed d) {W L : ℝ} (hL_pos : 0 < L)
    (A_D T : Ed d ≃L[ℝ] Ed d) (v_sh : Ed d) :
    (∑ a : Fin (shiftIndexCard d pts z_B W), ∑ b : Fin (shiftIndexCard d pts z_B W),
      if shiftPts d pts z_B z_D W T v_sh a ∈ boxSet d z_D W ∧
         shiftPts d pts z_B z_D W T v_sh b ∈ boxSet d z_D W ∧ a ≠ b
      then shortK ((d : ℝ) - 1) L ‖A_D (shiftPts d pts z_B z_D W T v_sh a - shiftPts d pts z_B z_D W T v_sh b)‖ else 0) ≤
    ∑ p ∈ shiftTrimSet d pts z_B W, (∑ ℓ ∈ latFinset d (5 * d),
      if z_D + T (pts p - z_B + latVec d W ℓ + v_sh) ∈ boxSet d z_D W then (1 : ℝ) else 0) *
      ((∑ q ∈ (shiftTrimSet d pts z_B W).erase p,
          shortK ((d : ℝ) - 1) L ‖(A_D.toContinuousLinearMap.comp T.toContinuousLinearMap) (pts p - pts q)‖) +
        (∑ q ∈ shiftTrimSet d pts z_B W, ∑ Δℓ ∈ (latFinset d (10 * d)).erase 0,
          shortK ((d : ℝ) - 1) L ‖(A_D.toContinuousLinearMap.comp T.toContinuousLinearMap) ((pts p - pts q) + latVec d W Δℓ)‖)) := by
  have hs_pos : 0 < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  let D := boxSet d z_D W
  let A_B : Ed d →L[ℝ] Ed d := A_D.toContinuousLinearMap.comp T.toContinuousLinearMap
  let I_tr := shiftTrimSet d pts z_B W
  let Λ := latFinset d (5 * d)
  let Λ0 := (latFinset d (10 * d)).erase 0
  let w_p : Fin M → ℝ := fun p =>
    (∑ q ∈ I_tr.erase p, shortK ((d : ℝ) - 1) L ‖A_B (pts p - pts q)‖) +
      (∑ q ∈ I_tr, ∑ Δℓ ∈ Λ0, shortK ((d : ℝ) - 1) L ‖A_B ((pts p - pts q) + latVec d W Δℓ)‖)
  let e : Fin (shiftIndexCard d pts z_B W) ≃ {x // x ∈ I_tr ×ˢ Λ} := (I_tr ×ˢ Λ).equivFin.symm
  have hrew : (∑ a : Fin (shiftIndexCard d pts z_B W), ∑ b : Fin (shiftIndexCard d pts z_B W),
        if shiftPts d pts z_B z_D W T v_sh a ∈ D ∧ shiftPts d pts z_B z_D W T v_sh b ∈ D ∧ a ≠ b
        then shortK ((d : ℝ) - 1) L ‖A_D (shiftPts d pts z_B z_D W T v_sh a - shiftPts d pts z_B z_D W T v_sh b)‖ else 0) =
      ∑ a ∈ I_tr ×ˢ Λ, ∑ b ∈ I_tr ×ˢ Λ,
        if z_D + T (pts a.1 - z_B + latVec d W a.2 + v_sh) ∈ D ∧
           z_D + T (pts b.1 - z_B + latVec d W b.2 + v_sh) ∈ D ∧ a ≠ b
        then shortK ((d : ℝ) - 1) L ‖A_B ((pts a.1 - pts b.1) + latVec d W (a.2 - b.2))‖ else 0 := by
    have h1 : (∑ a : Fin (shiftIndexCard d pts z_B W), ∑ b : Fin (shiftIndexCard d pts z_B W),
          if shiftPts d pts z_B z_D W T v_sh a ∈ D ∧ shiftPts d pts z_B z_D W T v_sh b ∈ D ∧ a ≠ b
          then shortK ((d : ℝ) - 1) L ‖A_D (shiftPts d pts z_B z_D W T v_sh a - shiftPts d pts z_B z_D W T v_sh b)‖ else 0) =
        ∑ a : {x // x ∈ I_tr ×ˢ Λ}, ∑ b : Fin (shiftIndexCard d pts z_B W),
          if shiftPts d pts z_B z_D W T v_sh (e.symm a) ∈ D ∧ shiftPts d pts z_B z_D W T v_sh b ∈ D ∧ e.symm a ≠ b
          then shortK ((d : ℝ) - 1) L ‖A_D (shiftPts d pts z_B z_D W T v_sh (e.symm a) - shiftPts d pts z_B z_D W T v_sh b)‖ else 0 :=
      Fintype.sum_equiv e _ _ (fun idx => by rw [Equiv.symm_apply_apply])
    rw [h1]
    have hinner : ∀ a : {x // x ∈ I_tr ×ˢ Λ},
        (∑ idx : Fin (shiftIndexCard d pts z_B W),
          if shiftPts d pts z_B z_D W T v_sh (e.symm a) ∈ D ∧ shiftPts d pts z_B z_D W T v_sh idx ∈ D ∧ e.symm a ≠ idx
          then shortK ((d : ℝ) - 1) L ‖A_D (shiftPts d pts z_B z_D W T v_sh (e.symm a) - shiftPts d pts z_B z_D W T v_sh idx)‖ else 0) =
        ∑ b ∈ I_tr ×ˢ Λ,
          if z_D + T (pts a.1.1 - z_B + latVec d W a.1.2 + v_sh) ∈ D ∧
             z_D + T (pts b.1 - z_B + latVec d W b.2 + v_sh) ∈ D ∧ a.1 ≠ b
          then shortK ((d : ℝ) - 1) L ‖A_B ((pts a.1.1 - pts b.1) + latVec d W (a.1.2 - b.2))‖ else 0 := fun a => by
      have h2 : (∑ idx : Fin (shiftIndexCard d pts z_B W),
            if shiftPts d pts z_B z_D W T v_sh (e.symm a) ∈ D ∧ shiftPts d pts z_B z_D W T v_sh idx ∈ D ∧ e.symm a ≠ idx
            then shortK ((d : ℝ) - 1) L ‖A_D (shiftPts d pts z_B z_D W T v_sh (e.symm a) - shiftPts d pts z_B z_D W T v_sh idx)‖ else 0) =
          ∑ b : {x // x ∈ I_tr ×ˢ Λ},
            if z_D + T (pts a.1.1 - z_B + latVec d W a.1.2 + v_sh) ∈ D ∧
               z_D + T (pts b.1.1 - z_B + latVec d W b.1.2 + v_sh) ∈ D ∧ a.1 ≠ b.1
            then shortK ((d : ℝ) - 1) L ‖A_B ((pts a.1.1 - pts b.1.1) + latVec d W (a.1.2 - b.1.2))‖ else 0 := by
        refine Fintype.sum_equiv e _ _ fun idx => ?_
        have hne_iff : (e.symm a ≠ idx) ↔ (a.1 ≠ (e idx).1) := by
          constructor
          · intro h h'; exact h (e.injective (by rw [Equiv.apply_symm_apply]; exact Subtype.ext h'))
          · intro h h'; exact h (by rw [← h', Equiv.apply_symm_apply])
        have ha_pt : shiftPts d pts z_B z_D W T v_sh (e.symm a) =
            z_D + T (pts a.1.1 - z_B + latVec d W a.1.2 + v_sh) := by
          change z_D + T (pts (e (e.symm a)).1.1 - z_B + latVec d W (e (e.symm a)).1.2 + v_sh) = _
          rw [Equiv.apply_symm_apply]
        have hb_pt : shiftPts d pts z_B z_D W T v_sh idx =
            z_D + T (pts (e idx).1.1 - z_B + latVec d W (e idx).1.2 + v_sh) := rfl
        have hdiff : A_D (shiftPts d pts z_B z_D W T v_sh (e.symm a) - shiftPts d pts z_B z_D W T v_sh idx) =
            A_B ((pts a.1.1 - pts (e idx).1.1) + latVec d W (a.1.2 - (e idx).1.2)) := by
          rw [ha_pt, hb_pt]
          change A_D _ = A_D (T ((pts a.1.1 - pts (e idx).1.1) + latVec d W (a.1.2 - (e idx).1.2)))
          congr 1; rw [add_sub_add_left_eq_sub, ← map_sub]; congr 1; rw [latVec_sub]
          ext i; simp only [WithLp.ofLp_add, WithLp.ofLp_sub, Pi.add_apply, Pi.sub_apply]; ring
        rw [hdiff, ha_pt, hb_pt]
        simp only [hne_iff]
      rw [h2, Finset.univ_eq_attach]
      exact Finset.sum_attach (I_tr ×ˢ Λ) fun b =>
        if z_D + T (pts a.1.1 - z_B + latVec d W a.1.2 + v_sh) ∈ D ∧
           z_D + T (pts b.1 - z_B + latVec d W b.2 + v_sh) ∈ D ∧ a.1 ≠ b
        then shortK ((d : ℝ) - 1) L ‖A_B ((pts a.1.1 - pts b.1) + latVec d W (a.1.2 - b.2))‖ else 0
    simp_rw [hinner]
    rw [Finset.univ_eq_attach]
    exact Finset.sum_attach (I_tr ×ˢ Λ) fun a => ∑ b ∈ I_tr ×ˢ Λ,
      if z_D + T (pts a.1 - z_B + latVec d W a.2 + v_sh) ∈ D ∧
         z_D + T (pts b.1 - z_B + latVec d W b.2 + v_sh) ∈ D ∧ a ≠ b
      then shortK ((d : ℝ) - 1) L ‖A_B ((pts a.1 - pts b.1) + latVec d W (a.2 - b.2))‖ else 0
  change (∑ a : Fin (shiftIndexCard d pts z_B W), ∑ b : Fin (shiftIndexCard d pts z_B W),
      if shiftPts d pts z_B z_D W T v_sh a ∈ D ∧ shiftPts d pts z_B z_D W T v_sh b ∈ D ∧ a ≠ b
      then shortK ((d : ℝ) - 1) L ‖A_D (shiftPts d pts z_B z_D W T v_sh a - shiftPts d pts z_B z_D W T v_sh b)‖ else 0) ≤
    ∑ p ∈ I_tr, (∑ ℓ ∈ Λ, if z_D + T (pts p - z_B + latVec d W ℓ + v_sh) ∈ D then (1 : ℝ) else 0) * w_p p
  rw [hrew, Finset.sum_product]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun ℓ hℓ => ?_
  by_cases hmem : z_D + T (pts p - z_B + latVec d W ℓ + v_sh) ∈ D
  · simp only [hmem, ↓reduceIte, one_mul, true_and]
    rw [Finset.sum_product]
    have hdrop : ∑ q ∈ I_tr, ∑ ℓ' ∈ Λ,
        (if z_D + T (pts q - z_B + latVec d W ℓ' + v_sh) ∈ D ∧ (p, ℓ) ≠ (q, ℓ')
         then shortK ((d : ℝ) - 1) L ‖A_B ((pts p - pts q) + latVec d W (ℓ - ℓ'))‖ else 0) ≤
        ∑ q ∈ I_tr, ∑ ℓ' ∈ Λ,
        (if (p, ℓ) ≠ (q, ℓ')
         then shortK ((d : ℝ) - 1) L ‖A_B ((pts p - pts q) + latVec d W (ℓ - ℓ'))‖ else 0) :=
      Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun ℓ' _ => by
        by_cases hq : z_D + T (pts q - z_B + latVec d W ℓ' + v_sh) ∈ D
        · simp only [hq, true_and, le_rfl]
        · simp only [hq, false_and, ↓reduceIte]
          split_ifs
          · exact shortK_nonneg hs_pos hL_pos _
          · exact le_rfl
    refine hdrop.trans ?_
    have hsplit_q : ∀ q ∈ I_tr,
        (∑ ℓ' ∈ Λ, if (p, ℓ) ≠ (q, ℓ')
          then shortK ((d : ℝ) - 1) L ‖A_B ((pts p - pts q) + latVec d W (ℓ - ℓ'))‖ else 0) ≤
        (if q ≠ p then shortK ((d : ℝ) - 1) L ‖A_B (pts p - pts q)‖ else 0) +
        (∑ Δℓ ∈ Λ0, shortK ((d : ℝ) - 1) L ‖A_B ((pts p - pts q) + latVec d W Δℓ)‖) := fun q _ => by
      rw [← Finset.add_sum_erase _ _ hℓ]
      refine add_le_add ?_ ?_
      · by_cases hqp : q = p
        · subst hqp; simp
        · have hne : (p, ℓ) ≠ (q, ℓ) := fun h => hqp (congrArg Prod.fst h).symm
          simp [hne, hqp, latVec_zero]
      · have hsub : (Λ.erase ℓ).image (fun ℓ' => ℓ - ℓ') ⊆ Λ0 := by
          intro Δ hΔ; rcases Finset.mem_image.mp hΔ with ⟨ℓ', hℓ', rfl⟩
          have hℓ'm := Finset.mem_erase.mp hℓ'
          refine Finset.mem_erase.mpr ⟨sub_ne_zero.mpr (Ne.symm hℓ'm.1), ?_⟩
          rw [mem_latFinset_iff]; intro i
          have h1 := mem_latFinset_iff.mp hℓ i
          have h2 := mem_latFinset_iff.mp hℓ'm.2 i
          simp only [Pi.sub_apply]; omega
        have hinj : Set.InjOn (fun ℓ' => ℓ - ℓ') (Λ.erase ℓ : Set (Fin d → ℤ)) :=
          fun a _ b _ h => sub_right_inj.mp h
        calc ∑ ℓ' ∈ Λ.erase ℓ, (if (p, ℓ) ≠ (q, ℓ')
              then shortK ((d : ℝ) - 1) L ‖A_B ((pts p - pts q) + latVec d W (ℓ - ℓ'))‖ else 0)
            = ∑ ℓ' ∈ Λ.erase ℓ, shortK ((d : ℝ) - 1) L ‖A_B ((pts p - pts q) + latVec d W (ℓ - ℓ'))‖ := by
              refine Finset.sum_congr rfl fun ℓ' hℓ' => ?_
              have hne : (p, ℓ) ≠ (q, ℓ') := fun h => (Finset.mem_erase.mp hℓ').1 (congrArg Prod.snd h).symm
              simp [hne]
          _ = ∑ Δℓ ∈ (Λ.erase ℓ).image (fun ℓ' => ℓ - ℓ'),
                shortK ((d : ℝ) - 1) L ‖A_B ((pts p - pts q) + latVec d W Δℓ)‖ :=
              (Finset.sum_image (f := fun Δℓ => shortK ((d : ℝ) - 1) L ‖A_B ((pts p - pts q) + latVec d W Δℓ)‖) hinj).symm
          _ ≤ ∑ Δℓ ∈ Λ0, shortK ((d : ℝ) - 1) L ‖A_B ((pts p - pts q) + latVec d W Δℓ)‖ :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => shortK_nonneg hs_pos hL_pos _
    calc ∑ q ∈ I_tr, ∑ ℓ' ∈ Λ, (if (p, ℓ) ≠ (q, ℓ')
            then shortK ((d : ℝ) - 1) L ‖A_B ((pts p - pts q) + latVec d W (ℓ - ℓ'))‖ else 0)
        ≤ ∑ q ∈ I_tr, ((if q ≠ p then shortK ((d : ℝ) - 1) L ‖A_B (pts p - pts q)‖ else 0) +
            ∑ Δℓ ∈ Λ0, shortK ((d : ℝ) - 1) L ‖A_B ((pts p - pts q) + latVec d W Δℓ)‖) :=
          Finset.sum_le_sum hsplit_q
      _ = (∑ q ∈ I_tr, if q ≠ p then shortK ((d : ℝ) - 1) L ‖A_B (pts p - pts q)‖ else 0) +
            ∑ q ∈ I_tr, ∑ Δℓ ∈ Λ0, shortK ((d : ℝ) - 1) L ‖A_B ((pts p - pts q) + latVec d W Δℓ)‖ :=
          Finset.sum_add_distrib
      _ = w_p p := by
          dsimp only [w_p]; congr 1
          rw [← Finset.sum_filter]
          congr 1; ext q; simp [Finset.mem_erase, and_comm]
  · simp only [hmem, ↓reduceIte, false_and, zero_mul, Finset.sum_const_zero, le_rfl]

private lemma integrableOn_box_ind_sum {d : ℕ} (T : Ed d ≃L[ℝ] Ed d) (z_D c : Ed d)
    {W : ℝ} (hW_pos : 0 < W) (Λ : Finset (Fin d → ℤ)) :
    IntegrableOn (fun v_sh : Ed d =>
      ∑ ℓ ∈ Λ, if z_D + T (c + latVec d W ℓ + v_sh) ∈ boxSet d z_D W then (1 : ℝ) else 0)
      (boxSet d 0 W) volume := by
  have hDm : MeasurableSet (boxSet d z_D W) := measurableSet_boxSet d z_D W
  have hQ0m : MeasurableSet (boxSet d 0 W) := measurableSet_boxSet d 0 W
  have hQ0_fin : volume (boxSet d 0 W) < ⊤ := by
    rw [volume_boxSet_ennreal d 0 hW_pos.le]; exact ENNReal.ofReal_lt_top
  refine integrable_finsetSum Λ fun ℓ _ => ?_
  have hcont : Continuous (fun v_sh : Ed d => z_D + T (c + latVec d W ℓ + v_sh)) :=
    continuous_const.add (T.continuous.comp (continuous_const.add continuous_id))
  have hS : MeasurableSet {v_sh : Ed d | z_D + T (c + latVec d W ℓ + v_sh) ∈ boxSet d z_D W} :=
    hcont.measurable hDm
  exact ((integrableOn_const (C := (1 : ℝ)) hQ0_fin.ne).indicator hS).congr_fun
    (fun v_sh _ => by
      by_cases hm : z_D + T (c + latVec d W ℓ + v_sh) ∈ boxSet d z_D W <;>
        simp only [Set.indicator, Set.mem_ofPred_eq, hm, ↓reduceIte]) hQ0m

private lemma shiftPts_pairD_expectation_le {d M : ℕ} (hd : 2 ≤ d)
    (pts : Fin M → Ed d) (z_B z_D : Ed d) {W L : ℝ} (hW_pos : 0 < W) (hL_pos : 0 < L)
    (A_D T : Ed d ≃L[ℝ] Ed d) (hdetT : LinearMap.det T.toLinearMap = 1)
    (hTinv : ‖T.symm.toContinuousLinearMap‖ ≤ 2) :
    W ^ (-(d : ℝ)) * ∫ v_sh in boxSet d 0 W,
      (∑ a : Fin (shiftIndexCard d pts z_B W), ∑ b : Fin (shiftIndexCard d pts z_B W),
        if shiftPts d pts z_B z_D W T v_sh a ∈ boxSet d z_D W ∧
           shiftPts d pts z_B z_D W T v_sh b ∈ boxSet d z_D W ∧ a ≠ b
        then shortK ((d : ℝ) - 1) L ‖A_D (shiftPts d pts z_B z_D W T v_sh a - shiftPts d pts z_B z_D W T v_sh b)‖ else 0) ∂volume ≤
    ∑ p ∈ shiftTrimSet d pts z_B W,
      ((∑ q ∈ (shiftTrimSet d pts z_B W).erase p,
          shortK ((d : ℝ) - 1) L ‖(A_D.toContinuousLinearMap.comp T.toContinuousLinearMap) (pts p - pts q)‖) +
        (∑ q ∈ shiftTrimSet d pts z_B W, ∑ Δℓ ∈ (latFinset d (10 * d)).erase 0,
          shortK ((d : ℝ) - 1) L ‖(A_D.toContinuousLinearMap.comp T.toContinuousLinearMap) ((pts p - pts q) + latVec d W Δℓ)‖)) := by
  let D := boxSet d z_D W
  let A_B : Ed d →L[ℝ] Ed d := A_D.toContinuousLinearMap.comp T.toContinuousLinearMap
  let I_tr := shiftTrimSet d pts z_B W
  let Λ := latFinset d (5 * d)
  let Λ0 := (latFinset d (10 * d)).erase 0
  let M_Z := shiftIndexCard d pts z_B W
  let pairD : Ed d → ℝ := fun v_sh =>
    ∑ a : Fin M_Z, ∑ b : Fin M_Z,
      if shiftPts d pts z_B z_D W T v_sh a ∈ D ∧ shiftPts d pts z_B z_D W T v_sh b ∈ D ∧ a ≠ b
      then shortK ((d : ℝ) - 1) L ‖A_D (shiftPts d pts z_B z_D W T v_sh a - shiftPts d pts z_B z_D W T v_sh b)‖ else 0
  let w_p : Fin M → ℝ := fun p =>
    (∑ q ∈ I_tr.erase p, shortK ((d : ℝ) - 1) L ‖A_B (pts p - pts q)‖) +
      (∑ q ∈ I_tr, ∑ Δℓ ∈ Λ0, shortK ((d : ℝ) - 1) L ‖A_B ((pts p - pts q) + latVec d W Δℓ)‖)
  have hpair_int : IntegrableOn pairD (boxSet d 0 W) volume :=
    shiftPts_pairD_integrable pts z_B z_D hW_pos A_D T
  have h1_int_D : IntegrableOn (fun _ : Ed d => (1 : ℝ)) D volume :=
    integrableOn_const (by rw [volume_boxSet_ennreal d z_D hW_pos.le]; exact ENNReal.ofReal_ne_top)
  have hrhs_int_p : ∀ p ∈ I_tr, IntegrableOn (fun v_sh : Ed d =>
      (∑ ℓ ∈ Λ, if z_D + T (pts p - z_B + latVec d W ℓ + v_sh) ∈ D then (1 : ℝ) else 0) * w_p p)
      (boxSet d 0 W) volume := fun p _ =>
    (integrableOn_box_ind_sum T z_D (pts p - z_B) hW_pos Λ).mul_const (w_p p)
  have hpt_le : ∀ v_sh : Ed d, pairD v_sh ≤
      ∑ p ∈ I_tr, (∑ ℓ ∈ Λ, if z_D + T (pts p - z_B + latVec d W ℓ + v_sh) ∈ D then (1 : ℝ) else 0) * w_p p :=
    fun v_sh => shiftPts_pairD_pointwise_le hd pts z_B z_D hL_pos A_D T v_sh
  have hint_le : ∫ v_sh in boxSet d 0 W, pairD v_sh ∂volume ≤
      ∫ v_sh in boxSet d 0 W, (∑ p ∈ I_tr, (∑ ℓ ∈ Λ,
        if z_D + T (pts p - z_B + latVec d W ℓ + v_sh) ∈ D then (1 : ℝ) else 0) * w_p p) ∂volume :=
    integral_mono hpair_int (integrable_finsetSum I_tr hrhs_int_p) hpt_le
  rw [integral_finsetSum I_tr hrhs_int_p] at hint_le
  have hterm : ∀ p ∈ I_tr,
      ∫ v_sh in boxSet d 0 W, (∑ ℓ ∈ Λ, if z_D + T (pts p - z_B + latVec d W ℓ + v_sh) ∈ D then (1 : ℝ) else 0) * w_p p ∂volume =
        W ^ d * w_p p := fun p hp => by
    rw [integral_mul_const]
    have hp_box : pts p ∈ boxSet d z_B W := trimBox_subset_boxSet d z_B W (mem_shiftTrimSet.mp hp)
    have hp0_norm : ‖pts p - z_B‖ ≤ (d : ℝ) * W := norm_le_of_coord_le hW_pos.le fun i => by
      have hi := hp_box i; rw [PiLp.sub_apply, abs_le]; exact ⟨by linarith, by linarith⟩
    have hK : (d : ℝ) + 3 * (d : ℝ) ≤ ((5 * d : ℕ) : ℝ) := by push_cast; linarith
    rw [integral_sum_lattice_box_eq hW_pos (Nat.cast_nonneg d) T hdetT hTinv z_D (pts p - z_B) hp0_norm hK h1_int_D,
      setIntegral_const, smul_eq_mul, mul_one, Measure.real, volume_boxSet_ennreal d z_D hW_pos.le,
      ENNReal.toReal_ofReal (pow_nonneg hW_pos.le d)]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum] at hint_le
  have hW_inv : W ^ (-(d : ℝ)) * W ^ d = 1 := by
    rw [Real.rpow_neg hW_pos.le, Real.rpow_natCast, inv_mul_cancel₀ (pow_pos hW_pos d).ne']
  calc W ^ (-(d : ℝ)) * ∫ v_sh in boxSet d 0 W, pairD v_sh ∂volume
      ≤ W ^ (-(d : ℝ)) * (W ^ d * ∑ p ∈ I_tr, w_p p) :=
        mul_le_mul_of_nonneg_left hint_le (Real.rpow_nonneg hW_pos.le _)
    _ = (W ^ (-(d : ℝ)) * W ^ d) * ∑ p ∈ I_tr, w_p p := by ring
    _ = ∑ p ∈ I_tr, w_p p := by rw [hW_inv, one_mul]

private lemma box_bg_compl_data {d : ℕ} (hd : 2 ≤ d)
    (z0 : Ed d) {W L c_sh C_bc : ℝ} (hW_pos : 0 < W) (hL_pos : 0 < L)
    (E_lin : Ed d ≃L[ℝ] Ed d) (hE_cl : ‖E_lin.toContinuousLinearMap - ContinuousLinearMap.id ℝ (Ed d)‖ ≤ 1 / 4)
    (hfull : ∀ x : Ed d,
      Integrable (fun y : Ed d => shortK ((d : ℝ) - 1) L ‖E_lin (x - y)‖) volume ∧
      ∫ y : Ed d, shortK ((d : ℝ) - 1) L ‖E_lin (x - y)‖ ∂volume = c_sh)
    (hbc : (∫ x in boxSet d z0 W, ∫ y : Ed d, shortK ((d : ℝ) - 1) L ‖E_lin.toContinuousLinearMap (x - y)‖ ∂volume) -
      (∫ x in boxSet d z0 W, ∫ y in boxSet d z0 W, shortK ((d : ℝ) - 1) L ‖E_lin.toContinuousLinearMap (x - y)‖ ∂volume) ≤
      C_bc * W ^ (d - 1) * L ^ 2) :
    let S := boxSet d z0 W
    IntegrableOn (fun x : Ed d => ∫ y in S, shortK ((d : ℝ) - 1) L ‖E_lin (x - y)‖ ∂volume) S volume ∧
    ((∫ x in S, ∫ y in S, shortK ((d : ℝ) - 1) L ‖E_lin (x - y)‖ ∂volume) +
      (∫ x in S, ∫ y in Sᶜ, shortK ((d : ℝ) - 1) L ‖E_lin (x - y)‖ ∂volume) = W ^ d * c_sh) ∧
    (∫ x in S, ∫ y in Sᶜ, shortK ((d : ℝ) - 1) L ‖E_lin (x - y)‖ ∂volume ≤ C_bc * W ^ (d - 1) * L ^ 2) ∧
    (0 ≤ ∫ x in S, ∫ y in Sᶜ, shortK ((d : ℝ) - 1) L ‖E_lin (x - y)‖ ∂volume) := by
  have _ := hE_cl
  have hs_pos : 0 < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  let S := boxSet d z0 W
  have hSm : MeasurableSet S := measurableSet_boxSet d z0 W
  have hS_fin : volume S < ⊤ := by rw [volume_boxSet_ennreal d z0 hW_pos.le]; exact ENNReal.ofReal_lt_top
  have hset_le : ∀ x : Ed d, ∫ y in S, shortK ((d : ℝ) - 1) L ‖E_lin (x - y)‖ ∂volume ≤ c_sh := fun x => by
    rw [← (hfull x).2]
    exact setIntegral_le_integral (hfull x).1 (Eventually.of_forall fun _ => shortK_nonneg hs_pos hL_pos _)
  have hsplit : ∀ x : Ed d,
      (∫ y in S, shortK ((d : ℝ) - 1) L ‖E_lin (x - y)‖ ∂volume) +
        (∫ y in Sᶜ, shortK ((d : ℝ) - 1) L ‖E_lin (x - y)‖ ∂volume) = c_sh := fun x => by
    rw [integral_add_compl hSm (hfull x).1, (hfull x).2]
  have hF_int : IntegrableOn (fun x : Ed d => ∫ y in S, shortK ((d : ℝ) - 1) L ‖E_lin (x - y)‖ ∂volume) S volume := by
    have hjoint : Measurable (fun p : Ed d × Ed d => shortK ((d : ℝ) - 1) L ‖E_lin (p.1 - p.2)‖) :=
      (measurable_shortK hs_pos hL_pos).comp (E_lin.continuous.comp (continuous_fst.sub continuous_snd)).norm.measurable
    have hm : AEStronglyMeasurable (fun x : Ed d => ∫ y in S, shortK ((d : ℝ) - 1) L ‖E_lin (x - y)‖ ∂volume)
        (volume.restrict S) :=
      (hjoint.stronglyMeasurable.integral_prod_right' (ν := volume.restrict S)).aestronglyMeasurable
    refine IntegrableOn.of_bound hS_fin hm c_sh ?_
    filter_upwards [ae_restrict_mem hSm] with x _
    rw [Real.norm_eq_abs, abs_of_nonneg (setIntegral_nonneg hSm fun _ _ => shortK_nonneg hs_pos hL_pos _)]
    exact hset_le x
  have hcomp_int : IntegrableOn (fun x : Ed d => ∫ y in Sᶜ, shortK ((d : ℝ) - 1) L ‖E_lin (x - y)‖ ∂volume) S volume := by
    have heq : (fun x : Ed d => ∫ y in Sᶜ, shortK ((d : ℝ) - 1) L ‖E_lin (x - y)‖ ∂volume) =
        fun x => c_sh - ∫ y in S, shortK ((d : ℝ) - 1) L ‖E_lin (x - y)‖ ∂volume := by
      funext x; linarith [hsplit x]
    rw [heq]; exact (integrableOn_const hS_fin.ne).sub hF_int
  have hbg_eq : (∫ x in S, ∫ y in S, shortK ((d : ℝ) - 1) L ‖E_lin (x - y)‖ ∂volume) +
      (∫ x in S, ∫ y in Sᶜ, shortK ((d : ℝ) - 1) L ‖E_lin (x - y)‖ ∂volume) = W ^ d * c_sh := by
    rw [← integral_add hF_int hcomp_int, setIntegral_congr_fun hSm fun x _ => hsplit x,
      setIntegral_const, smul_eq_mul, Measure.real, volume_boxSet_ennreal d z0 hW_pos.le,
      ENNReal.toReal_ofReal (pow_nonneg hW_pos.le d)]
  have hfull_int : ∫ x in S, ∫ y : Ed d, shortK ((d : ℝ) - 1) L ‖E_lin (x - y)‖ ∂volume = W ^ d * c_sh := by
    rw [setIntegral_congr_fun hSm fun x _ => (hfull x).2,
      setIntegral_const, smul_eq_mul, Measure.real, volume_boxSet_ennreal d z0 hW_pos.le,
      ENNReal.toReal_ofReal (pow_nonneg hW_pos.le d)]
  have hcomp_le : ∫ x in S, ∫ y in Sᶜ, shortK ((d : ℝ) - 1) L ‖E_lin (x - y)‖ ∂volume ≤ C_bc * W ^ (d - 1) * L ^ 2 := by
    have hbc' : (∫ x in S, ∫ y : Ed d, shortK ((d : ℝ) - 1) L ‖E_lin (x - y)‖ ∂volume) -
        (∫ x in S, ∫ y in S, shortK ((d : ℝ) - 1) L ‖E_lin (x - y)‖ ∂volume) ≤ C_bc * W ^ (d - 1) * L ^ 2 := hbc
    linarith only [hbc', hfull_int, hbg_eq]
  have hcomp_nn : 0 ≤ ∫ x in S, ∫ y in Sᶜ, shortK ((d : ℝ) - 1) L ‖E_lin (x - y)‖ ∂volume :=
    setIntegral_nonneg hSm fun _ _ => setIntegral_nonneg hSm.compl fun _ _ => shortK_nonneg hs_pos hL_pos _
  exact ⟨hF_int, hbg_eq, hcomp_le, hcomp_nn⟩

private lemma shiftPts_H_box_decomp {d M : ℕ}
    (pts : Fin M → Ed d) (z_B z_D : Ed d) {W L ρ : ℝ} (hW_pos : 0 < W)
    (T A_D : Ed d ≃L[ℝ] Ed d) (hdetT : LinearMap.det T.toLinearMap = 1)
    (hTinv : ‖T.symm.toContinuousLinearMap‖ ≤ 2)
    (hF_D_int : IntegrableOn (fun x : Ed d =>
      ∫ y in boxSet d z_D W, shortK ((d : ℝ) - 1) L ‖A_D (x - y)‖ ∂volume) (boxSet d z_D W) volume) :
    let D := boxSet d z_D W
    let M_Z := shiftIndexCard d pts z_B W
    let pairD : Ed d → ℝ := fun v_sh =>
      ∑ a : Fin M_Z, ∑ b : Fin M_Z,
        if shiftPts d pts z_B z_D W T v_sh a ∈ D ∧ shiftPts d pts z_B z_D W T v_sh b ∈ D ∧ a ≠ b
        then shortK ((d : ℝ) - 1) L ‖A_D (shiftPts d pts z_B z_D W T v_sh a - shiftPts d pts z_B z_D W T v_sh b)‖ else 0
    let bgD : ℝ := ∫ x in D, ∫ y in D, shortK ((d : ℝ) - 1) L ‖A_D (x - y)‖ ∂volume
    IntegrableOn (fun v_sh : Ed d =>
      H_box d L A_D.toContinuousLinearMap M_Z (shiftPts d pts z_B z_D W T v_sh) ρ D) (boxSet d 0 W) volume ∧
    W ^ (-(d : ℝ)) * ∫ v_sh in boxSet d 0 W,
      H_box d L A_D.toContinuousLinearMap M_Z (shiftPts d pts z_B z_D W T v_sh) ρ D ∂volume =
      W ^ (-(d : ℝ)) * ∫ v_sh in boxSet d 0 W, pairD v_sh ∂volume -
        2 * ρ * (((shiftTrimSet d pts z_B W).card : ℝ) * W ^ (-(d : ℝ))) * bgD + ρ ^ 2 * bgD := by
  intro D M_Z pairD bgD
  have hDm : MeasurableSet D := measurableSet_boxSet d z_D W
  have hQ0_fin : volume (boxSet d 0 W) < ⊤ := by
    rw [volume_boxSet_ennreal d 0 hW_pos.le]; exact ENNReal.ofReal_lt_top
  let crossD : Ed d → ℝ := fun v_sh =>
    ∑ a : Fin M_Z,
      if shiftPts d pts z_B z_D W T v_sh a ∈ D
      then ∫ y in D, shortK ((d : ℝ) - 1) L ‖A_D (shiftPts d pts z_B z_D W T v_sh a - y)‖ ∂volume else 0
  have hH_Z_eq : ∀ v_sh : Ed d,
      H_box d L A_D.toContinuousLinearMap M_Z (shiftPts d pts z_B z_D W T v_sh) ρ D =
        pairD v_sh - 2 * ρ * crossD v_sh + ρ ^ 2 * bgD := fun v_sh => by
    unfold H_box bivSignedOffDiag
    have hpair : (∑ a ∈ Finset.univ.filter (fun a : Fin M_Z => shiftPts d pts z_B z_D W T v_sh a ∈ D),
        ∑ b ∈ Finset.univ.filter (fun b : Fin M_Z => shiftPts d pts z_B z_D W T v_sh b ∈ D),
          if a = b then 0 else shortK ((d : ℝ) - 1) L ‖A_D (shiftPts d pts z_B z_D W T v_sh a - shiftPts d pts z_B z_D W T v_sh b)‖) =
        pairD v_sh := by
      dsimp only [pairD]
      simp_rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : shiftPts d pts z_B z_D W T v_sh a ∈ D
      · simp only [ha, ↓reduceIte, true_and]
        refine Finset.sum_congr rfl fun b _ => ?_
        by_cases hb : shiftPts d pts z_B z_D W T v_sh b ∈ D
        · by_cases hab : a = b <;> simp [hb, hab]
        · simp [hb]
      · simp [ha]
    have hcross1 : (∑ a ∈ Finset.univ.filter (fun a : Fin M_Z => shiftPts d pts z_B z_D W T v_sh a ∈ D),
        ∫ y in D, shortK ((d : ℝ) - 1) L ‖A_D (shiftPts d pts z_B z_D W T v_sh a - y)‖ ∂volume) = crossD v_sh := by
      dsimp only [crossD]; rw [Finset.sum_filter]
    have hcross2 : (∑ b ∈ Finset.univ.filter (fun b : Fin M_Z => shiftPts d pts z_B z_D W T v_sh b ∈ D),
        ∫ x in D, shortK ((d : ℝ) - 1) L ‖A_D (x - shiftPts d pts z_B z_D W T v_sh b)‖ ∂volume) = crossD v_sh := by
      rw [← hcross1]
      refine Finset.sum_congr rfl fun b _ => setIntegral_congr_fun hDm fun x _ => ?_
      rw [show A_D (x - shiftPts d pts z_B z_D W T v_sh b) = -(A_D (shiftPts d pts z_B z_D W T v_sh b - x)) by
        rw [← map_neg, neg_sub], norm_neg]
    change (∑ a ∈ Finset.univ.filter (fun a : Fin M_Z => shiftPts d pts z_B z_D W T v_sh a ∈ D),
        ∑ b ∈ Finset.univ.filter (fun b : Fin M_Z => shiftPts d pts z_B z_D W T v_sh b ∈ D),
          if a = b then 0 else shortK ((d : ℝ) - 1) L ‖A_D (shiftPts d pts z_B z_D W T v_sh a - shiftPts d pts z_B z_D W T v_sh b)‖) -
      ρ * (∑ a ∈ Finset.univ.filter (fun a : Fin M_Z => shiftPts d pts z_B z_D W T v_sh a ∈ D),
        ∫ y in D, shortK ((d : ℝ) - 1) L ‖A_D (shiftPts d pts z_B z_D W T v_sh a - y)‖ ∂volume) -
      ρ * (∑ b ∈ Finset.univ.filter (fun b : Fin M_Z => shiftPts d pts z_B z_D W T v_sh b ∈ D),
        ∫ x in D, shortK ((d : ℝ) - 1) L ‖A_D (x - shiftPts d pts z_B z_D W T v_sh b)‖ ∂volume) +
      ρ ^ 2 * bgD = pairD v_sh - 2 * ρ * crossD v_sh + ρ ^ 2 * bgD
    rw [hpair, hcross1, hcross2]; ring
  have hpair_int : IntegrableOn pairD (boxSet d 0 W) volume :=
    shiftPts_pairD_integrable pts z_B z_D hW_pos A_D T
  obtain ⟨hcross_int, hcross_exp⟩ := shiftPts_expectation_sum_eq pts z_B z_D hW_pos T hdetT hTinv hF_D_int
  have hH_Z_int : IntegrableOn (fun v_sh : Ed d =>
      H_box d L A_D.toContinuousLinearMap M_Z (shiftPts d pts z_B z_D W T v_sh) ρ D) (boxSet d 0 W) volume := by
    simp_rw [hH_Z_eq]
    exact (hpair_int.sub (hcross_int.const_mul (2 * ρ))).add (integrableOn_const hQ0_fin.ne)
  refine ⟨hH_Z_int, ?_⟩
  have hvol_Q0 : W ^ (-(d : ℝ)) * ∫ _ω in boxSet d 0 W, (ρ ^ 2 * bgD) ∂volume = ρ ^ 2 * bgD := by
    rw [setIntegral_const, smul_eq_mul, Measure.real, volume_boxSet_ennreal d 0 hW_pos.le,
      ENNReal.toReal_ofReal (pow_nonneg hW_pos.le d)]
    have hW_inv : W ^ (-(d : ℝ)) * W ^ d = 1 := by
      rw [Real.rpow_neg hW_pos.le, Real.rpow_natCast, inv_mul_cancel₀ (pow_pos hW_pos d).ne']
    calc W ^ (-(d : ℝ)) * (W ^ d * (ρ ^ 2 * bgD)) = (W ^ (-(d : ℝ)) * W ^ d) * (ρ ^ 2 * bgD) := by ring
      _ = ρ ^ 2 * bgD := by rw [hW_inv, one_mul]
  simp_rw [hH_Z_eq]
  have hadd1 := integral_add (μ := volume.restrict (boxSet d 0 W))
    (f := fun v_sh => pairD v_sh - 2 * ρ * crossD v_sh) (g := fun _ => ρ ^ 2 * bgD)
    (hpair_int.sub (hcross_int.const_mul (2 * ρ))) (integrableOn_const hQ0_fin.ne)
  have hsub1 := integral_sub (μ := volume.restrict (boxSet d 0 W))
    (f := pairD) (g := fun v_sh => 2 * ρ * crossD v_sh) hpair_int (hcross_int.const_mul (2 * ρ))
  rw [hadd1, hsub1, integral_const_mul, hcross_exp]
  have hbg_c := hvol_Q0
  dsimp only [bgD] at hbg_c ⊢
  rw [mul_add, mul_sub, hbg_c]; ring

private lemma shiftPts_card_margin_bounds {d M : ℕ} (hd : 2 ≤ d)
    {c_sep : ℝ} (hc_sep : 0 < c_sep) (pts : Fin M → Ed d)
    (hsep : ∀ p q : Fin M, p ≠ q → c_sep ≤ ‖pts p - pts q‖) (z_B : Ed d) {W : ℝ} (hW4 : 4 ≤ W) :
    let I_tr := shiftTrimSet d pts z_B W
    let I_B := Finset.univ.filter (fun p : Fin M => pts p ∈ boxSet d z_B W)
    I_tr ⊆ I_B ∧
    (I_tr.card : ℝ) * W ^ (-(d : ℝ)) ≤ ((2 * (d : ℝ) + c_sep) / c_sep) ^ d ∧
    (I_B.card : ℝ) - (I_tr.card : ℝ) ≤
      (2 * (d : ℝ) * ((2 * (d : ℝ) * (1 + c_sep)) / c_sep) ^ d * (2 + c_sep)) * W ^ (d - 1) := by
  intro I_tr I_B
  have hW_pos : 0 < W := by linarith
  have hW1 : 1 ≤ W := by linarith
  have hItr_sub : I_tr ⊆ I_B := fun p hp =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ p, trimBox_subset_boxSet d z_B W (mem_shiftTrimSet.mp hp)⟩
  refine ⟨hItr_sub, ?_, ?_⟩
  · have hsub : I_tr ⊆ Finset.univ.filter (fun p : Fin M => ‖pts p - boxCenter d z_B W‖ ≤ (d : ℝ) * W) := fun p hp => by
      have hpB : pts p ∈ boxSet d z_B W := (Finset.mem_filter.mp (hItr_sub hp)).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ p, by
        simpa [Metric.mem_closedBall, dist_eq_norm] using boxSet_subset_closedBall d z_B hW_pos.le hpB⟩
    have hc1 : (I_tr.card : ℝ) ≤ ((2 * ((d : ℝ) * W) + c_sep) / c_sep) ^ d :=
      (by exact_mod_cast Finset.card_le_card hsub : (I_tr.card : ℝ) ≤ _).trans
        (separated_ball_card_le hc_sep hsep (boxCenter d z_B W) (r := (d : ℝ) * W) (by positivity))
    have hc2 : (2 * ((d : ℝ) * W) + c_sep) / c_sep ≤ ((2 * (d : ℝ) + c_sep) / c_sep) * W := by
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hc_sep]; nlinarith
    have hc3 : (I_tr.card : ℝ) ≤ ((2 * (d : ℝ) + c_sep) / c_sep) ^ d * W ^ d := by
      calc (I_tr.card : ℝ) ≤ (((2 * (d : ℝ) + c_sep) / c_sep) * W) ^ d :=
            hc1.trans (pow_le_pow_left₀ (by positivity) hc2 d)
        _ = ((2 * (d : ℝ) + c_sep) / c_sep) ^ d * W ^ d := mul_pow _ _ _
    have hW_inv : W ^ d * W ^ (-(d : ℝ)) = 1 := by
      rw [Real.rpow_neg hW_pos.le, Real.rpow_natCast, mul_inv_cancel₀ (pow_pos hW_pos d).ne']
    calc (I_tr.card : ℝ) * W ^ (-(d : ℝ)) ≤ (((2 * (d : ℝ) + c_sep) / c_sep) ^ d * W ^ d) * W ^ (-(d : ℝ)) :=
          mul_le_mul_of_nonneg_right hc3 (Real.rpow_nonneg hW_pos.le _)
      _ = ((2 * (d : ℝ) + c_sep) / c_sep) ^ d * (W ^ d * W ^ (-(d : ℝ))) := by ring
      _ = ((2 * (d : ℝ) + c_sep) / c_sep) ^ d := by rw [hW_inv, mul_one]
  · have hdiff : (I_B.card : ℝ) - (I_tr.card : ℝ) = ((I_B \ I_tr).card : ℝ) := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hItr_sub, Nat.cast_sub (Finset.card_le_card hItr_sub)]
    rw [hdiff]
    have hcard_eq : (I_B \ I_tr).card =
        (let _ := Classical.decPred (fun p : Fin M => pts p ∈ boxSet d z_B W ∧ pts p ∉ trimBox d z_B W)
         Finset.univ.filter (fun p : Fin M => pts p ∈ boxSet d z_B W ∧ pts p ∉ trimBox d z_B W)).card := by
      congr 1; ext p
      simp only [I_B, I_tr, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, mem_shiftTrimSet]
    rw [hcard_eq]
    exact trimBox_margin_card_bound (by omega) hc_sep hsep z_B hW4

private lemma shiftPts_H_box_final_alg
    {pD pB bgD bgB compD compB c_sh ρ nTr nTrW nB Wd H_B errXC errM errCross errB errTot : ℝ}
    (hcompD_nn : 0 ≤ compD)
    (hp : pD ≤ pB + errXC)
    (hbgD : bgD = Wd * c_sh - compD)
    (hbgB : bgB = Wd * c_sh - compB)
    (hcross : nTrW * (Wd * c_sh) = nTr * c_sh)
    (hmarg : 2 * ρ * (nB - nTr) * c_sh ≤ errM)
    (hbcC : 2 * ρ * nTrW * compD ≤ errCross)
    (hbcB : ρ ^ 2 * compB ≤ errB)
    (hTot : errTot = errXC + errM + errCross + errB)
    (hHB : pB - 2 * ρ * nB * c_sh + ρ ^ 2 * bgB ≤ H_B) :
    pD - 2 * ρ * nTrW * bgD + ρ ^ 2 * bgD ≤ H_B + errTot := by
  have h1 : 2 * ρ * nTrW * (Wd * c_sh - compD) = 2 * ρ * nTr * c_sh - 2 * ρ * nTrW * compD := by
    rw [mul_sub, mul_assoc (2 * ρ), hcross]; ring
  have hrho_nn : 0 ≤ ρ ^ 2 * compD := mul_nonneg (sq_nonneg ρ) hcompD_nn
  rw [hbgD, h1]
  rw [hbgB] at hHB
  linarith

/-- Fundamental Section 13 expectation bound for the flat short-range box energy `H_box` of the
shifted periodic competitor `Z(v_sh)`:
`W^(-d) ∫_{[0, W)^d} H_D(Z(v_sh); A_D) dω ≤ H_B(pts; A_D ∘ T) + C * W^(d - 1) * L^2`. -/
theorem shiftPts_H_box_expectation (d : ℕ) (hd : 2 ≤ d) {c_sep ρ : ℝ} (hc_sep : 0 < c_sep) (hρ : 0 < ρ) :
    ∃ C_sh > 0, ∀ (M : ℕ) (pts : Fin M → Ed d),
      (∀ p q : Fin M, p ≠ q → c_sep ≤ ‖pts p - pts q‖) →
      ∀ (z_B z_D : Ed d) {W L : ℝ} (T A_D : Ed d ≃L[ℝ] Ed d),
        4 ≤ W → 1 ≤ L → L ≤ W →
        LinearMap.det T.toLinearMap = 1 →
        LinearMap.det A_D.toLinearMap = 1 →
        ‖T.toContinuousLinearMap - ContinuousLinearMap.id ℝ (Ed d)‖ ≤ 1 / 4 →
        ‖A_D.toContinuousLinearMap - ContinuousLinearMap.id ℝ (Ed d)‖ ≤ 1 / 4 →
        ‖A_D.toContinuousLinearMap.comp T.toContinuousLinearMap - ContinuousLinearMap.id ℝ (Ed d)‖ ≤ 1 / 4 →
        IntegrableOn (fun v_sh : Ed d =>
          H_box d L A_D.toContinuousLinearMap (shiftIndexCard d pts z_B W)
            (shiftPts d pts z_B z_D W T v_sh) ρ (boxSet d z_D W)) (boxSet d 0 W) volume ∧
        W ^ (-(d : ℝ)) * ∫ v_sh in boxSet d 0 W,
            H_box d L A_D.toContinuousLinearMap (shiftIndexCard d pts z_B W)
              (shiftPts d pts z_B z_D W T v_sh) ρ (boxSet d z_D W) ∂volume ≤
          H_box d L (A_D.toContinuousLinearMap.comp T.toContinuousLinearMap) M pts ρ (boxSet d z_B W) +
            C_sh * W ^ (d - 1) * L ^ 2 := by
  have : NeZero d := ⟨by omega⟩
  have hs_pos : 0 < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  obtain ⟨C_sg, hC_sg_pos, hC_sg⟩ := shortK_gauss_bound ((d : ℝ) - 1) hs_pos
  obtain ⟨C_int0, hC_int0_pos, hC_int0⟩ := integrable_and_integral_rpow_neg_gauss d hd (by norm_num : (0 : ℝ) < 2)
  obtain ⟨C_bc, hC_bc_pos, hC_bc⟩ := box_complement_shortK_integral_bound d hd
  obtain ⟨C_xc, hC_xc_pos, hC_xc⟩ := trimBox_cross_cell_shortK_bound d hd hc_sep
  let C_dens : ℝ := ((2 * (d : ℝ) + c_sep) / c_sep) ^ d
  let C_marg : ℝ := 2 * (d : ℝ) * ((2 * (d : ℝ) * (1 + c_sep)) / c_sep) ^ d * (2 + c_sep)
  let C_sh : ℝ := C_xc + 2 * ρ * C_dens * C_bc + ρ ^ 2 * C_bc + 2 * ρ * C_marg * (C_sg * C_int0)
  refine ⟨C_sh, by positivity, fun M pts hsep z_B z_D {W L} T A_D hW4 hL1 hLW hdetT hdetAD hT_cl hAD_cl hAB_cl => ?_⟩
  have hW_pos : 0 < W := by linarith
  have hL_pos : 0 < L := by linarith
  set A_B : Ed d →L[ℝ] Ed d := A_D.toContinuousLinearMap.comp T.toContinuousLinearMap
  let A_Beq : Ed d ≃L[ℝ] Ed d := T.trans A_D
  have hdetAB : LinearMap.det A_Beq.toLinearMap = 1 := by
    change LinearMap.det (A_D.toLinearMap.comp T.toLinearMap) = 1
    rw [LinearMap.det_comp, hdetAD, hdetT, mul_one]
  have hT_lo : ∀ v : Ed d, (1 / 2 : ℝ) * ‖v‖ ≤ ‖T v‖ := fun v => by
    have hd1 : ‖T v - v‖ ≤ (1 / 4 : ℝ) * ‖v‖ := by
      have := (T.toContinuousLinearMap - ContinuousLinearMap.id ℝ (Ed d)).le_opNorm v
      simpa using this.trans (mul_le_mul_of_nonneg_right hT_cl (norm_nonneg v))
    have htri : ‖v‖ - ‖T v‖ ≤ ‖T v - v‖ := by simpa [norm_sub_rev] using norm_sub_norm_le v (T v)
    linarith [norm_nonneg v]
  have hTinv : ‖T.symm.toContinuousLinearMap‖ ≤ 2 :=
    ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => by
      have h1 := hT_lo (T.symm v); rw [T.apply_symm_apply] at h1
      change ‖T.symm v‖ ≤ 2 * ‖v‖; linarith only [h1]
  set D := boxSet d z_D W
  set B := boxSet d z_B W
  obtain ⟨hh_int, hh_le⟩ := hC_int0 hL_pos
  set c_sh : ℝ := ∫ v : Ed d, shortK ((d : ℝ) - 1) L ‖v‖ ∂volume
  obtain ⟨hc_sh_le, hfull_eq⟩ := shortK_full_integral_data hd hC_sg_pos hL_pos hC_sg hh_int hh_le
  have hset_le_csh : ∀ (E_lin : Ed d ≃L[ℝ] Ed d), LinearMap.det E_lin.toLinearMap = 1 →
      ∀ (S : Set (Ed d)) (x : Ed d), ∫ y in S, shortK ((d : ℝ) - 1) L ‖E_lin (x - y)‖ ∂volume ≤ c_sh :=
    fun E_lin hdetE S x => by
      dsimp only [c_sh]
      rw [← (hfull_eq E_lin hdetE x).2]
      exact setIntegral_le_integral (hfull_eq E_lin hdetE x).1
        (Eventually.of_forall fun _ => shortK_nonneg hs_pos hL_pos _)
  obtain ⟨hF_D_int, hbg_D_eq, hcomp_D_le, hcomp_D_nn⟩ :=
    box_bg_compl_data hd z_D hW_pos hL_pos A_D hAD_cl (hfull_eq A_D hdetAD)
      (hC_bc z_D A_D.toContinuousLinearMap hW_pos hL_pos hAD_cl)
  obtain ⟨_, hbg_B_eq, hcomp_B_le, _⟩ :=
    box_bg_compl_data hd z_B hW_pos hL_pos A_Beq hAB_cl (hfull_eq A_Beq hdetAB)
      (hC_bc z_B A_B hW_pos hL_pos hAB_cl)
  obtain ⟨hH_Z_int, hExp_eq⟩ := shiftPts_H_box_decomp pts z_B z_D hW_pos T A_D hdetT hTinv hF_D_int
  refine ⟨hH_Z_int, ?_⟩
  let M_Z := shiftIndexCard d pts z_B W
  let pairD : Ed d → ℝ := fun v_sh =>
    ∑ a : Fin M_Z, ∑ b : Fin M_Z,
      if shiftPts d pts z_B z_D W T v_sh a ∈ D ∧ shiftPts d pts z_B z_D W T v_sh b ∈ D ∧ a ≠ b
      then shortK ((d : ℝ) - 1) L ‖A_D (shiftPts d pts z_B z_D W T v_sh a - shiftPts d pts z_B z_D W T v_sh b)‖ else 0
  let bgD : ℝ := ∫ x in D, ∫ y in D, shortK ((d : ℝ) - 1) L ‖A_D (x - y)‖ ∂volume
  let I_tr := shiftTrimSet d pts z_B W
  let Λ0 := (latFinset d (10 * d)).erase 0
  let w_p : Fin M → ℝ := fun p =>
    (∑ q ∈ I_tr.erase p, shortK ((d : ℝ) - 1) L ‖A_B (pts p - pts q)‖) +
      (∑ q ∈ I_tr, ∑ Δℓ ∈ Λ0, shortK ((d : ℝ) - 1) L ‖A_B ((pts p - pts q) + latVec d W Δℓ)‖)
  have hpair_exp : W ^ (-(d : ℝ)) * ∫ v_sh in boxSet d 0 W, pairD v_sh ∂volume ≤ ∑ p ∈ I_tr, w_p p :=
    shiftPts_pairD_expectation_le hd pts z_B z_D hW_pos hL_pos A_D T hdetT hTinv
  let I_B := Finset.univ.filter (fun p : Fin M => pts p ∈ B)
  obtain ⟨hItr_sub, hNtr_dens, hmarg⟩ := shiftPts_card_margin_bounds hd hc_sep pts hsep z_B hW4
  let pairB : ℝ := ∑ p ∈ I_B, ∑ q ∈ I_B, if p = q then 0 else shortK ((d : ℝ) - 1) L ‖A_B (pts p - pts q)‖
  have hsum_w_le : ∑ p ∈ I_tr, w_p p ≤ pairB + C_xc * W ^ (d - 1) * L ^ 2 := by
    dsimp only [w_p]
    rw [Finset.sum_add_distrib]
    refine add_le_add ?_ ?_
    · have h1 : ∑ p ∈ I_tr, ∑ q ∈ I_tr.erase p, shortK ((d : ℝ) - 1) L ‖A_B (pts p - pts q)‖ =
          ∑ p ∈ I_tr, ∑ q ∈ I_tr, if p = q then 0 else shortK ((d : ℝ) - 1) L ‖A_B (pts p - pts q)‖ := by
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [← Finset.add_sum_erase _ _ hp]
        simp only [↓reduceIte, zero_add]
        refine Finset.sum_congr rfl fun q hq => by
          have hne : p ≠ q := (Finset.mem_erase.mp hq).1.symm
          simp only [hne, ↓reduceIte]
      rw [h1]
      exact (Finset.sum_le_sum_of_subset_of_nonneg hItr_sub fun _ _ _ =>
        Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact le_rfl; exact shortK_nonneg hs_pos hL_pos _]).trans
        (Finset.sum_le_sum fun p _ => Finset.sum_le_sum_of_subset_of_nonneg hItr_sub fun _ _ _ => by
          split_ifs <;> [exact le_rfl; exact shortK_nonneg hs_pos hL_pos _])
    · have hItr_eq : I_tr = Finset.univ.filter (fun p : Fin M => pts p ∈ trimBox d z_B W) := by
        ext p; simp only [I_tr, mem_shiftTrimSet, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hItr_eq]
      exact hC_xc M pts hsep z_B (10 * d) A_B hW4 hL1 hAB_cl
  let bgB : ℝ := ∫ x in B, ∫ y in B, shortK ((d : ℝ) - 1) L ‖A_Beq (x - y)‖ ∂volume
  have hH_B_ge : pairB - 2 * ρ * (I_B.card : ℝ) * c_sh + ρ ^ 2 * bgB ≤
      H_box d L A_B M pts ρ B := by
    unfold H_box bivSignedOffDiag
    have h1 : ∀ p ∈ I_B, ∫ y in B, shortK ((d : ℝ) - 1) L ‖A_B (pts p - y)‖ ∂volume ≤ c_sh :=
      fun p _ => hset_le_csh A_Beq hdetAB B (pts p)
    have h2 : ∀ q ∈ I_B, ∫ x in B, shortK ((d : ℝ) - 1) L ‖A_B (x - pts q)‖ ∂volume ≤ c_sh := fun q _ => by
      have heq : (fun x : Ed d => shortK ((d : ℝ) - 1) L ‖A_B (x - pts q)‖) =
          fun x => shortK ((d : ℝ) - 1) L ‖A_Beq (pts q - x)‖ := by
        funext x; rw [show A_B (x - pts q) = -(A_Beq (pts q - x)) by rw [← map_neg, neg_sub]; rfl, norm_neg]
      rw [heq]; exact hset_le_csh A_Beq hdetAB B (pts q)
    have hs1 : ∑ p ∈ I_B, ∫ y in B, shortK ((d : ℝ) - 1) L ‖A_B (pts p - y)‖ ∂volume ≤ (I_B.card : ℝ) * c_sh := by
      simpa using Finset.sum_le_sum h1
    have hs2 : ∑ q ∈ I_B, ∫ x in B, shortK ((d : ℝ) - 1) L ‖A_B (x - pts q)‖ ∂volume ≤ (I_B.card : ℝ) * c_sh := by
      simpa using Finset.sum_le_sum h2
    change pairB - 2 * ρ * (I_B.card : ℝ) * c_sh + ρ ^ 2 * bgB ≤
      pairB - ρ * (∑ p ∈ I_B, ∫ y in B, shortK ((d : ℝ) - 1) L ‖A_B (pts p - y)‖ ∂volume) -
        ρ * (∑ q ∈ I_B, ∫ x in B, shortK ((d : ℝ) - 1) L ‖A_B (x - pts q)‖ ∂volume) + ρ ^ 2 * bgB
    nlinarith [hρ]
  have hbgD_eq' : bgD = W ^ d * c_sh - ∫ x in D, ∫ y in Dᶜ, shortK ((d : ℝ) - 1) L ‖A_D (x - y)‖ ∂volume := by
    linarith only [hbg_D_eq]
  have hbgB_eq' : bgB = W ^ d * c_sh - ∫ x in B, ∫ y in Bᶜ, shortK ((d : ℝ) - 1) L ‖A_Beq (x - y)‖ ∂volume := by
    linarith only [hbg_B_eq]
  have hW_inv_d : W ^ (-(d : ℝ)) * W ^ d = 1 := by
    rw [Real.rpow_neg hW_pos.le, Real.rpow_natCast, inv_mul_cancel₀ (pow_pos hW_pos d).ne']
  have hcross_alg : ((I_tr.card : ℝ) * W ^ (-(d : ℝ))) * (W ^ d * c_sh) = (I_tr.card : ℝ) * c_sh := by
    calc ((I_tr.card : ℝ) * W ^ (-(d : ℝ))) * (W ^ d * c_sh)
        = (I_tr.card : ℝ) * (W ^ (-(d : ℝ)) * W ^ d) * c_sh := by ring
      _ = (I_tr.card : ℝ) * c_sh := by rw [hW_inv_d, mul_one]
  have hL_le_Lsq : L ≤ L ^ 2 := by nlinarith
  have hmarg_term : 2 * ρ * ((I_B.card : ℝ) - (I_tr.card : ℝ)) * c_sh ≤
      2 * ρ * C_marg * (C_sg * C_int0) * W ^ (d - 1) * L ^ 2 := by
    have hdiff_nn : 0 ≤ (I_B.card : ℝ) - (I_tr.card : ℝ) := by
      have : I_tr.card ≤ I_B.card := Finset.card_le_card hItr_sub
      have : (I_tr.card : ℝ) ≤ (I_B.card : ℝ) := by exact_mod_cast this
      linarith
    have hc_nn : 0 ≤ c_sh := integral_nonneg fun _ => shortK_nonneg hs_pos hL_pos _
    calc 2 * ρ * ((I_B.card : ℝ) - (I_tr.card : ℝ)) * c_sh
        ≤ 2 * ρ * (C_marg * W ^ (d - 1)) * (C_sg * C_int0 * L) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hmarg (by positivity)) hc_sh_le hc_nn (by positivity)
      _ = 2 * ρ * C_marg * (C_sg * C_int0) * W ^ (d - 1) * L := by ring
      _ ≤ 2 * ρ * C_marg * (C_sg * C_int0) * W ^ (d - 1) * L ^ 2 :=
          mul_le_mul_of_nonneg_left hL_le_Lsq (by positivity)
  have hbc_cross_term : 2 * ρ * ((I_tr.card : ℝ) * W ^ (-(d : ℝ))) *
      (∫ x in D, ∫ y in Dᶜ, shortK ((d : ℝ) - 1) L ‖A_D (x - y)‖ ∂volume) ≤
      2 * ρ * C_dens * C_bc * W ^ (d - 1) * L ^ 2 := by
    calc 2 * ρ * ((I_tr.card : ℝ) * W ^ (-(d : ℝ))) *
          (∫ x in D, ∫ y in Dᶜ, shortK ((d : ℝ) - 1) L ‖A_D (x - y)‖ ∂volume)
        ≤ 2 * ρ * C_dens * (C_bc * W ^ (d - 1) * L ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hNtr_dens (by positivity)) hcomp_D_le hcomp_D_nn (by positivity)
      _ = 2 * ρ * C_dens * C_bc * W ^ (d - 1) * L ^ 2 := by ring
  rw [hExp_eq]
  have hCsh_eq : C_sh * W ^ (d - 1) * L ^ 2 =
      C_xc * W ^ (d - 1) * L ^ 2 +
        2 * ρ * C_marg * (C_sg * C_int0) * W ^ (d - 1) * L ^ 2 +
        2 * ρ * C_dens * C_bc * W ^ (d - 1) * L ^ 2 +
        ρ ^ 2 * (C_bc * W ^ (d - 1) * L ^ 2) := by dsimp only [C_sh]; ring
  have hbcB_term : ρ ^ 2 * (∫ x in B, ∫ y in Bᶜ, shortK ((d : ℝ) - 1) L ‖A_Beq (x - y)‖ ∂volume) ≤
      ρ ^ 2 * (C_bc * W ^ (d - 1) * L ^ 2) := mul_le_mul_of_nonneg_left hcomp_B_le (sq_nonneg ρ)
  exact shiftPts_H_box_final_alg hcomp_D_nn (hpair_exp.trans hsum_w_le) hbgD_eq' hbgB_eq'
    hcross_alg hmarg_term hbc_cross_term hbcB_term hCsh_eq hH_B_ge

end Conjectures.EdgePublic.GeoNewtonianCapEndpoint.CompetitorShiftExp

