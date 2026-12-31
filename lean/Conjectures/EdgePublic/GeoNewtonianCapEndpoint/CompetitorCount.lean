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
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.CompetitorShiftExp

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
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.CompetitorShiftExp

namespace Conjectures.EdgePublic.GeoNewtonianCapEndpoint.CompetitorCount

/-! ### Section 1: Pullback of Target Box Faces to a `4 * d`-Face `PolyRegion` Inside Source Box `B` -/

/-- Unit outward normals for the `4 * d`-face polytope
`P_ℓ = {u ∈ boxSet d z_B W | z_D + T (u - z_B + latVec W ℓ + v_sh) ∈ boxSet d z_D W}`. -/
def pullbackFaceNormals (d : ℕ) (T : Ed d ≃L[ℝ] Ed d) (l : Fin (4 * d)) : Ed d :=
  if h : l.1 < 2 * d then
    boxNormals d ⟨l.1, h⟩
  else
    let k : Fin (2 * d) := ⟨l.1 - 2 * d, by omega⟩
    let w : Ed d := ContinuousLinearMap.adjoint T.toContinuousLinearMap (boxNormals d k)
    ‖w‖⁻¹ • w

/-- Face offsets for `P_ℓ`. -/
def pullbackFaceOffsets (d : ℕ) (T : Ed d ≃L[ℝ] Ed d) (z_B z_D v_sh : Ed d) (W : ℝ)
    (ℓ : Fin d → ℤ) (l : Fin (4 * d)) : ℝ :=
  if h : l.1 < 2 * d then
    boxOffsets d z_B W ⟨l.1, h⟩
  else
    let k : Fin (2 * d) := ⟨l.1 - 2 * d, by omega⟩
    let w : Ed d := ContinuousLinearMap.adjoint T.toContinuousLinearMap (boxNormals d k)
    let s : Ed d := z_D + T (-z_B + latVec d W ℓ + v_sh)
    ‖w‖⁻¹ * (boxOffsets d z_D W k - inner ℝ (boxNormals d k) s)

/-- Face closedness flags for `P_ℓ`. -/
def pullbackFaceClosed (d : ℕ) (l : Fin (4 * d)) : Bool :=
  if h : l.1 < 2 * d then boxClosed d ⟨l.1, h⟩ else boxClosed d ⟨l.1 - 2 * d, by omega⟩

lemma norm_adjoint_boxNormal_pos {d : ℕ} (T : Ed d ≃L[ℝ] Ed d)
    (hTinv : ‖T.symm.toContinuousLinearMap‖ ≤ 2) (k : Fin (2 * d)) :
    0 < ‖ContinuousLinearMap.adjoint T.toContinuousLinearMap (boxNormals d k)‖ := by
  let n := boxNormals d k
  let w := ContinuousLinearMap.adjoint T.toContinuousLinearMap n
  have hn : ‖n‖ = 1 := norm_boxNormals d k
  have h1 : (1 : ℝ) = inner ℝ w (T.symm n) := by
    have hsq : inner ℝ n n = 1 := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
    have hT : T.toContinuousLinearMap (T.symm n) = n := T.apply_symm_apply n
    calc (1 : ℝ) = inner ℝ n n := hsq.symm
      _ = inner ℝ n (T.toContinuousLinearMap (T.symm n)) := by rw [hT]
      _ = inner ℝ w (T.symm n) := (ContinuousLinearMap.adjoint_inner_left T.toContinuousLinearMap (T.symm n) n).symm
  have hcs : inner ℝ w (T.symm n) ≤ ‖w‖ * ‖T.symm n‖ := real_inner_le_norm w (T.symm n)
  have hTs : ‖T.symm n‖ ≤ 2 := by
    have hle := T.symm.toContinuousLinearMap.le_opNorm n
    rw [hn, mul_one] at hle; exact hle.trans hTinv
  have h2 : (1 : ℝ) ≤ 2 * ‖w‖ := by
    calc (1 : ℝ) ≤ ‖w‖ * ‖T.symm n‖ := h1 ▸ hcs
      _ ≤ ‖w‖ * 2 := mul_le_mul_of_nonneg_left hTs (norm_nonneg w)
      _ = 2 * ‖w‖ := mul_comm _ _
  linarith

lemma norm_pullbackFaceNormals {d : ℕ} (T : Ed d ≃L[ℝ] Ed d)
    (hTinv : ‖T.symm.toContinuousLinearMap‖ ≤ 2) (l : Fin (4 * d)) :
    ‖pullbackFaceNormals d T l‖ = 1 := by
  unfold pullbackFaceNormals
  split_ifs with h
  · exact norm_boxNormals d ⟨l.1, h⟩
  · have hpos := norm_adjoint_boxNormal_pos T hTinv ⟨l.1 - 2 * d, by omega⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']

/-- Exact equality between the pulled-back cell `B ∩ Φ_ℓ⁻¹(D)` and the `4 * d`-face `PolyRegion`. -/
lemma pullback_cell_eq_polyRegion {d : ℕ} (T : Ed d ≃L[ℝ] Ed d)
    (hTinv : ‖T.symm.toContinuousLinearMap‖ ≤ 2)
    (z_B z_D v_sh : Ed d) (W : ℝ) (ℓ : Fin d → ℤ) :
    {u : Ed d | u ∈ boxSet d z_B W ∧ z_D + T (u - z_B + latVec d W ℓ + v_sh) ∈ boxSet d z_D W} =
      PolyRegion d (4 * d) (pullbackFaceNormals d T)
        (pullbackFaceOffsets d T z_B z_D v_sh W ℓ) (pullbackFaceClosed d) := by
  ext u
  rw [Set.mem_ofPred_eq, boxSet_eq_polyRegion d z_B W, boxSet_eq_polyRegion d z_D W]
  simp only [PolyRegion, Set.mem_ofPred_eq]
  have hshift : ∀ k : Fin (2 * d),
      let w := ContinuousLinearMap.adjoint T.toContinuousLinearMap (boxNormals d k)
      let s := z_D + T (-z_B + latVec d W ℓ + v_sh)
      inner ℝ (boxNormals d k) (z_D + T (u - z_B + latVec d W ℓ + v_sh)) =
        inner ℝ w u + inner ℝ (boxNormals d k) s := fun k => by
    have hvec : z_D + T (u - z_B + latVec d W ℓ + v_sh) =
        T.toContinuousLinearMap u + (z_D + T (-z_B + latVec d W ℓ + v_sh)) := by
      have harg : u - z_B + latVec d W ℓ + v_sh = u + (-z_B + latVec d W ℓ + v_sh) := by abel
      rw [harg, map_add]; change z_D + (T.toContinuousLinearMap u + T (-z_B + latVec d W ℓ + v_sh)) = _; abel
    rw [hvec, inner_add_right, ← ContinuousLinearMap.adjoint_inner_left]
  constructor
  · rintro ⟨hB, hD⟩ l
    by_cases h : l.1 < 2 * d
    · simp only [pullbackFaceNormals, pullbackFaceOffsets, pullbackFaceClosed, h, ↓reduceDIte]
      exact hB ⟨l.1, h⟩
    · simp only [pullbackFaceNormals, pullbackFaceOffsets, pullbackFaceClosed, h, ↓reduceDIte]
      let k : Fin (2 * d) := ⟨l.1 - 2 * d, by omega⟩
      let w := ContinuousLinearMap.adjoint T.toContinuousLinearMap (boxNormals d k)
      let s := z_D + T (-z_B + latVec d W ℓ + v_sh)
      have hw_pos : 0 < ‖w‖ := norm_adjoint_boxNormal_pos T hTinv k
      have hk := hD k
      rw [hshift k] at hk
      change if boxClosed d k = true then inner ℝ (‖w‖⁻¹ • w) u ≤ ‖w‖⁻¹ * (boxOffsets d z_D W k - inner ℝ (boxNormals d k) s)
        else inner ℝ (‖w‖⁻¹ • w) u < ‖w‖⁻¹ * (boxOffsets d z_D W k - inner ℝ (boxNormals d k) s)
      rw [real_inner_smul_left]
      cases hc : boxClosed d k
      · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hk ⊢
        exact mul_lt_mul_of_pos_left (by linarith) (inv_pos.mpr hw_pos)
      · simp only [hc, ↓reduceIte] at hk ⊢
        exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hw_pos.le)
  · intro hP
    refine ⟨fun k => ?_, fun k => ?_⟩
    · have hl := hP ⟨k.1, by omega⟩
      unfold pullbackFaceNormals pullbackFaceOffsets pullbackFaceClosed at hl
      simpa [k.2] using hl
    · have hl := hP ⟨2 * d + k.1, by omega⟩
      unfold pullbackFaceNormals pullbackFaceOffsets pullbackFaceClosed at hl
      have hnot : ¬ (2 * d + k.1 < 2 * d) := by omega
      have hsub : 2 * d + k.1 - 2 * d = k.1 := by omega
      simp only [hnot, ↓reduceDIte, hsub] at hl
      let w := ContinuousLinearMap.adjoint T.toContinuousLinearMap (boxNormals d k)
      let s := z_D + T (-z_B + latVec d W ℓ + v_sh)
      have hw_pos : 0 < ‖w‖ := norm_adjoint_boxNormal_pos T hTinv k
      rw [real_inner_smul_left] at hl
      rw [hshift k]
      cases hc : boxClosed d k
      · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hl ⊢
        have hlt := lt_of_mul_lt_mul_left hl (inv_nonneg.mpr hw_pos.le)
        linarith
      · simp only [hc, ↓reduceIte] at hl ⊢
        have hle := le_of_mul_le_mul_left hl (inv_pos.mpr hw_pos)
        linarith

/-! ### Section 2: Exact Decomposition and Pointwise Truncated Count Bound for `shiftPts v_sh` -/

/-- Exact decomposition of `eucSigned` on `boxSet d z_D W` for `shiftPts v_sh` into a finite lattice sum
of pulled-back `PolyRegion` counts on `boxSet d z_B W`, minus the margin `B \ trimBox`. -/
lemma shiftPts_eucSigned_decomp {d M : ℕ} (pts : Fin M → Ed d) (z_B z_D : Ed d)
    {W ρ : ℝ} (hW : 0 < W) (T : Ed d ≃L[ℝ] Ed d)
    (hdet : LinearMap.det T.toLinearMap = 1) (hTinv : ‖T.symm.toContinuousLinearMap‖ ≤ 2)
    {v_sh : Ed d} (hω : v_sh ∈ boxSet d 0 W) {f : Ed d → ℝ}
    (hf : IntegrableOn f (boxSet d z_D W) volume) :
    let _ := Classical.decPred (fun p : Fin M => p = p)
    let Λ := latFinset d (5 * d)
    let Φ : (Fin d → ℤ) → Ed d → Ed d := fun ℓ u => z_D + T (u - z_B + latVec d W ℓ + v_sh)
    let P : (Fin d → ℤ) → Set (Ed d) := fun ℓ =>
      {u : Ed d | u ∈ boxSet d z_B W ∧ Φ ℓ u ∈ boxSet d z_D W}
    eucSigned d (shiftIndexCard d pts z_B W) (shiftPts d pts z_B z_D W T v_sh) ρ (boxSet d z_D W) f =
      (∑ ℓ ∈ Λ, eucSigned d M pts ρ (P ℓ) (fun u => f (Φ ℓ u))) -
      (∑ ℓ ∈ Λ,
        letI := Classical.decPred (fun p : Fin M => pts p ∈ P ℓ ∧ pts p ∉ trimBox d z_B W)
        ∑ p ∈ Finset.univ.filter (fun p : Fin M => pts p ∈ P ℓ ∧ pts p ∉ trimBox d z_B W),
          f (Φ ℓ (pts p))) := by
  classical
  let Λ := latFinset d (5 * d)
  let Φ : (Fin d → ℤ) → Ed d → Ed d := fun ℓ u => z_D + T (u - z_B + latVec d W ℓ + v_sh)
  let P : (Fin d → ℤ) → Set (Ed d) := fun ℓ =>
    {u : Ed d | u ∈ boxSet d z_B W ∧ Φ ℓ u ∈ boxSet d z_D W}
  let D := boxSet d z_D W
  let B := boxSet d z_B W
  have hDm : MeasurableSet D := measurableSet_boxSet d z_D W
  have hBm : MeasurableSet B := measurableSet_boxSet d z_B W
  -- Step 1: Partition `D = ⋃_{ℓ ∈ Λ} (Φ ℓ '' P ℓ)` into pairwise disjoint measurable pieces!
  let piece : (Fin d → ℤ) → Set (Ed d) := fun ℓ => Φ ℓ '' P ℓ
  have hΦ_inj : ∀ ℓ, Function.Injective (Φ ℓ) := fun ℓ u₁ u₂ h => by
    have h1 : T (u₁ - z_B + latVec d W ℓ + v_sh) = T (u₂ - z_B + latVec d W ℓ + v_sh) := add_left_cancel h
    have h2 : u₁ - z_B + latVec d W ℓ + v_sh = u₂ - z_B + latVec d W ℓ + v_sh := T.injective h1
    have h3 : u₁ - z_B = u₂ - z_B := add_right_cancel (add_right_cancel h2)
    exact sub_left_inj.mp h3
  have hpiece_eq : ∀ ℓ, piece ℓ = {x : Ed d | x ∈ D ∧ z_B + (T.symm (x - z_D) - latVec d W ℓ - v_sh) ∈ B} := fun ℓ => by
    ext x; simp only [piece, mem_image, Set.mem_ofPred_eq, P]
    constructor
    · rintro ⟨u, ⟨huB, huD⟩, rfl⟩
      refine ⟨huD, ?_⟩
      have h1 : T.symm (Φ ℓ u - z_D) = u - z_B + latVec d W ℓ + v_sh := by
        dsimp [Φ]; rw [add_sub_cancel_left, T.symm_apply_apply]
      rw [h1, show z_B + (u - z_B + latVec d W ℓ + v_sh - latVec d W ℓ - v_sh) = u by abel]
      exact huB
    · rintro ⟨hxD, huB⟩
      refine ⟨z_B + (T.symm (x - z_D) - latVec d W ℓ - v_sh), ⟨huB, ?_⟩, ?_⟩
      · have harg : z_B + (T.symm (x - z_D) - latVec d W ℓ - v_sh) - z_B + latVec d W ℓ + v_sh = T.symm (x - z_D) := by abel
        dsimp [Φ]; rw [harg, T.apply_symm_apply, add_sub_cancel]; exact hxD
      · have harg : z_B + (T.symm (x - z_D) - latVec d W ℓ - v_sh) - z_B + latVec d W ℓ + v_sh = T.symm (x - z_D) := by abel
        dsimp [Φ]; rw [harg, T.apply_symm_apply, add_sub_cancel]
  have hpiece_meas : ∀ ℓ, MeasurableSet (piece ℓ) := fun ℓ => by
    rw [hpiece_eq ℓ]
    have hcont : Continuous (fun x : Ed d => z_B + (T.symm (x - z_D) - latVec d W ℓ - v_sh)) :=
      continuous_const.add (((T.symm.continuous.comp (continuous_id.sub continuous_const)).sub continuous_const).sub continuous_const)
    exact hDm.inter (hcont.measurable hBm)
  have hpiece_disj : (Λ : Set (Fin d → ℤ)).PairwiseDisjoint piece := fun ℓ₁ _ ℓ₂ _ hne =>
    Set.disjoint_left.mpr fun x h1 h2 => by
      rcases h1 with ⟨u₁, ⟨hu₁B, _⟩, rfl⟩
      rcases h2 with ⟨u₂, ⟨hu₂B, _⟩, hEq⟩
      have hv₁ : u₁ - z_B ∈ boxSet d 0 W := fun i => by
        have := hu₁B i; simp only [PiLp.sub_apply, PiLp.zero_apply, zero_add]; exact ⟨by linarith, by linarith⟩
      have hv₂ : u₂ - z_B ∈ boxSet d 0 W := fun i => by
        have := hu₂B i; simp only [PiLp.sub_apply, PiLp.zero_apply, zero_add]; exact ⟨by linarith, by linarith⟩
      have hT : u₁ - z_B + latVec d W ℓ₁ + v_sh = u₂ - z_B + latVec d W ℓ₂ + v_sh := T.injective (add_left_cancel hEq.symm)
      have hsum : latVec d W ℓ₁ + (u₁ - z_B) = latVec d W ℓ₂ + (u₂ - z_B) := by
        have := add_right_cancel hT; abel_nf at this ⊢; exact this
      obtain ⟨p, _, huniq⟩ := lattice_tile_unique hW (latVec d W ℓ₁ + (u₁ - z_B))
      have h1' : (ℓ₁, u₁ - z_B) = p := huniq (ℓ₁, u₁ - z_B) ⟨hv₁, rfl⟩
      have h2' : (ℓ₂, u₂ - z_B) = p := huniq (ℓ₂, u₂ - z_B) ⟨hv₂, hsum⟩
      exact hne (congrArg Prod.fst (h1'.trans h2'.symm))
  have hD_cov : D = ⋃ ℓ ∈ Λ, piece ℓ := by
    ext x; simp only [mem_iUnion, exists_prop]
    constructor
    · intro hxD
      let y := T.symm (x - z_D) - v_sh
      obtain ⟨⟨ℓ, v⟩, ⟨hv0, hy_eq⟩, _⟩ := lattice_tile_unique hW y
      let u := z_B + v
      have huB : u ∈ B := fun i => by
        have hi := hv0 i; simp only [PiLp.zero_apply, zero_add] at hi
        simp only [u, PiLp.add_apply]; exact ⟨by linarith, by linarith⟩
      have hΦu : Φ ℓ u = x := by
        dsimp only [Φ, u]
        have harg : z_B + v - z_B + latVec d W ℓ + v_sh = T.symm (x - z_D) := by
          have : latVec d W ℓ + v = T.symm (x - z_D) - v_sh := hy_eq.symm
          have h1 : v + latVec d W ℓ = T.symm (x - z_D) - v_sh := by rw [add_comm]; exact this
          calc z_B + v - z_B + latVec d W ℓ + v_sh = (v + latVec d W ℓ) + v_sh := by abel
            _ = (T.symm (x - z_D) - v_sh) + v_sh := by rw [h1]
            _ = T.symm (x - z_D) := sub_add_cancel _ _
        rw [harg, T.apply_symm_apply, add_sub_cancel]
      have hv_norm : ‖v‖ ≤ (d : ℝ) * W := norm_le_of_coord_le hW.le fun i => by
        have hi := hv0 i; simp only [PiLp.zero_apply, zero_add] at hi
        rw [abs_le]; exact ⟨by linarith, by linarith⟩
      have hℓ_mem : ℓ ∈ Λ := by
        have hmem_D : z_D + T (v + latVec d W ℓ + v_sh) ∈ boxSet d z_D W := by
          have heq : z_D + T (v + latVec d W ℓ + v_sh) = Φ ℓ u := by dsimp [Φ, u]; congr 2; abel
          rw [heq, hΦu]; exact hxD
        exact lat_mem_of_mem_box hW (Nat.cast_nonneg d) T hTinv hv_norm hω hmem_D (by push_cast; linarith)
      exact ⟨ℓ, hℓ_mem, u, ⟨huB, hΦu.symm ▸ hxD⟩, hΦu⟩
    · rintro ⟨ℓ, _, u, ⟨_, huD⟩, rfl⟩; exact huD
  -- Step 2: Integral decomposition `∫_D f = ∑_{ℓ ∈ Λ} ∫_{P ℓ} (f ∘ Φ ℓ)` via `det T = 1`!
  have hint_piece : ∀ ℓ ∈ Λ, IntegrableOn f (piece ℓ) volume := fun ℓ hℓ =>
    hf.mono_set (by change piece ℓ ⊆ D; rw [hD_cov]; exact subset_biUnion_of_mem hℓ)
  have hint_eq : ∫ x in D, f x ∂volume = ∑ ℓ ∈ Λ, ∫ u in P ℓ, f (Φ ℓ u) ∂volume := by
    have h1 : ∫ x in D, f x ∂volume = ∑ ℓ ∈ Λ, ∫ x in piece ℓ, f x ∂volume := by
      conv_lhs => rw [hD_cov]
      exact integral_biUnion_finset Λ (fun ℓ _ => hpiece_meas ℓ) hpiece_disj hint_piece
    rw [h1]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    let s_ℓ : Ed d := z_D + T (-z_B + latVec d W ℓ + v_sh)
    have hΦ_aff : ∀ u, Φ ℓ u = s_ℓ + T u := fun u => by
      dsimp only [Φ, s_ℓ]
      have harg : u - z_B + latVec d W ℓ + v_sh = (-z_B + latVec d W ℓ + v_sh) + u := by abel
      rw [harg, map_add]; abel
    have hpre : (fun u => s_ℓ + T u) ⁻¹' (piece ℓ) = P ℓ := by
      ext u; simp only [mem_preimage, piece, mem_image, ← hΦ_aff]
      exact ⟨fun ⟨v, hv, hEq⟩ => (hΦ_inj ℓ hEq) ▸ hv, fun hu => ⟨u, hu, rfl⟩⟩
    have hind_eq : ∫ u in P ℓ, f (Φ ℓ u) ∂volume =
        ∫ u : Ed d, (Set.indicator (piece ℓ) f) (s_ℓ + T u) ∂volume := by
      rw [← integral_indicator (by rw [← hpre]; exact ((continuous_const.add T.continuous).measurable (hpiece_meas ℓ)))]
      congr 1; funext u
      by_cases hu : u ∈ P ℓ
      · have hmem : s_ℓ + T u ∈ piece ℓ := by rw [← hpre] at hu; exact hu
        rw [Set.indicator_of_mem hu, Set.indicator_of_mem hmem, hΦ_aff]
      · have hnot : s_ℓ + T u ∉ piece ℓ := by rw [← hpre] at hu; exact hu
        rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hnot]
    rw [hind_eq, integral_comp_affine_det_one T hdet s_ℓ (Set.indicator (piece ℓ) f),
      integral_indicator (hpiece_meas ℓ)]
  -- Step 3: Discrete sum decomposition!
  let I_tr := shiftTrimSet d pts z_B W
  let e : Fin (shiftIndexCard d pts z_B W) ≃ {x // x ∈ I_tr ×ˢ Λ} := (I_tr ×ˢ Λ).equivFin.symm
  have hdisc_eq :
      (∑ idx ∈ Finset.univ.filter (fun idx : Fin (shiftIndexCard d pts z_B W) =>
          shiftPts d pts z_B z_D W T v_sh idx ∈ D), f (shiftPts d pts z_B z_D W T v_sh idx)) =
      (∑ ℓ ∈ Λ, ∑ p ∈ Finset.univ.filter (fun p : Fin M => pts p ∈ P ℓ), f (Φ ℓ (pts p))) -
      (∑ ℓ ∈ Λ, ∑ p ∈ Finset.univ.filter (fun p : Fin M => pts p ∈ P ℓ ∧ pts p ∉ trimBox d z_B W),
        f (Φ ℓ (pts p))) := by
    rw [Finset.sum_filter]
    have hrew1 : (∑ idx : Fin (shiftIndexCard d pts z_B W),
        if shiftPts d pts z_B z_D W T v_sh idx ∈ D then f (shiftPts d pts z_B z_D W T v_sh idx) else 0) =
        ∑ ℓ ∈ Λ, ∑ p ∈ I_tr, if Φ ℓ (pts p) ∈ D then f (Φ ℓ (pts p)) else 0 := by
      rw [Finset.sum_comm, ← Finset.sum_product' (s := I_tr) (t := Λ)
        (f := fun p ℓ => if Φ ℓ (pts p) ∈ D then f (Φ ℓ (pts p)) else 0)]
      have h1 := Fintype.sum_equiv e.symm
        (fun a : {x // x ∈ I_tr ×ˢ Λ} => if Φ a.1.2 (pts a.1.1) ∈ D then f (Φ a.1.2 (pts a.1.1)) else 0)
        (fun idx : Fin (shiftIndexCard d pts z_B W) =>
          if shiftPts d pts z_B z_D W T v_sh idx ∈ D then f (shiftPts d pts z_B z_D W T v_sh idx) else 0)
        (fun a => by
          have ha : shiftPts d pts z_B z_D W T v_sh (e.symm a) = Φ a.1.2 (pts a.1.1) := by
            change Φ (e (e.symm a)).1.2 (pts (e (e.symm a)).1.1) = _; rw [Equiv.apply_symm_apply]
          rw [ha])
      rw [← h1, Finset.univ_eq_attach]
      exact Finset.sum_attach (I_tr ×ˢ Λ) fun x => if Φ x.2 (pts x.1) ∈ D then f (Φ x.2 (pts x.1)) else 0
    rw [hrew1, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    have hpart : Finset.univ.filter (fun p : Fin M => pts p ∈ P ℓ) =
        (I_tr.filter (fun p : Fin M => Φ ℓ (pts p) ∈ D)) ∪
          (Finset.univ.filter (fun p : Fin M => pts p ∈ P ℓ ∧ pts p ∉ trimBox d z_B W)) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and, I_tr, shiftTrimSet, P, Set.mem_ofPred_eq]
      constructor
      · intro ⟨hpB, hpD⟩
        by_cases htr : pts p ∈ trimBox d z_B W
        · exact Or.inl ⟨htr, hpD⟩
        · exact Or.inr ⟨⟨hpB, hpD⟩, htr⟩
      · rintro (⟨htr, hpD⟩ | ⟨⟨hpB, hpD⟩, _⟩)
        · exact ⟨trimBox_subset_boxSet d z_B W htr, hpD⟩
        · exact ⟨hpB, hpD⟩
    have hdisj_p : Disjoint (I_tr.filter (fun p : Fin M => Φ ℓ (pts p) ∈ D))
        (Finset.univ.filter (fun p : Fin M => pts p ∈ P ℓ ∧ pts p ∉ trimBox d z_B W)) :=
      Finset.disjoint_left.mpr fun p h1 h2 => by
        have htr : pts p ∈ trimBox d z_B W := by
          have := (Finset.mem_filter.mp h1).1
          unfold I_tr shiftTrimSet at this; exact (Finset.mem_filter.mp this).2
        exact (Finset.mem_filter.mp h2).2.2 htr
    rw [hpart, Finset.sum_union hdisj_p, add_sub_cancel_right, Finset.sum_filter]
  -- Combine discrete and integral parts!
  unfold eucSigned
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hdisc_eq, hint_eq]; ring

/-- Margin point-count bound inside `closedBall u0 (2 * t) ∩ (B \ trimBox d z_B W)`:
at most `C * t^(d - 1)` separated points for `t ≥ 1`. -/
lemma margin_ball_card_le {d M : ℕ} (hd : 1 ≤ d) {c_sep : ℝ} (hc_sep : 0 < c_sep)
    {pts : Fin M → Ed d} (hsep : ∀ p q : Fin M, p ≠ q → c_sep ≤ ‖pts p - pts q‖)
    (z_B u0 : Ed d) {W t : ℝ} (ht1 : 1 ≤ t) :
    let _ := Classical.decPred (fun p : Fin M =>
      pts p ∈ boxSet d z_B W ∧ pts p ∉ trimBox d z_B W ∧ ‖pts p - u0‖ ≤ 2 * t)
    ((Finset.univ.filter (fun p : Fin M =>
        pts p ∈ boxSet d z_B W ∧ pts p ∉ trimBox d z_B W ∧ ‖pts p - u0‖ ≤ 2 * t)).card : ℝ) ≤
      (2 * (d : ℝ) * ((2 * (d : ℝ) * (1 + c_sep)) / c_sep) ^ d * (2 + c_sep) * (5 : ℝ) ^ (d - 1)) *
        t ^ (d - 1) := by
  classical
  have ht_pos : 0 < t := by linarith
  let z_sub : Ed d := u0 - WithLp.toLp 2 (fun _ : Fin d => 2 * t)
  have hball_sub : ∀ x : Ed d, ‖x - u0‖ ≤ 2 * t → x ∈ boxSet d z_sub (5 * t) := fun x hx i => by
    have hci : |x.ofLp i - u0.ofLp i| ≤ 2 * t := by
      have := abs_coord_le_norm (x - u0) i; rw [PiLp.sub_apply] at this; exact this.trans hx
    rw [abs_le] at hci
    have hz : z_sub.ofLp i = u0.ofLp i - 2 * t := by simp [z_sub]
    rw [hz]; exact ⟨by linarith, by linarith⟩
  let F := Finset.univ.filter (fun p : Fin M =>
    pts p ∈ boxSet d z_B W ∧ pts p ∉ trimBox d z_B W ∧ ‖pts p - u0‖ ≤ 2 * t)
  let S_lo : Fin d → Finset (Fin M) := fun i =>
    Finset.univ.filter (fun p : Fin M => pts p ∈ boxSet d z_sub (5 * t) ∧
      z_B.ofLp i ≤ (pts p).ofLp i ∧ (pts p).ofLp i ≤ z_B.ofLp i + 2)
  let S_hi : Fin d → Finset (Fin M) := fun i =>
    Finset.univ.filter (fun p : Fin M => pts p ∈ boxSet d z_sub (5 * t) ∧
      z_B.ofLp i + W - 2 ≤ (pts p).ofLp i ∧ (pts p).ofLp i ≤ z_B.ofLp i + W)
  have hcov : F ⊆ (Finset.univ.biUnion S_lo) ∪ (Finset.univ.biUnion S_hi) := by
    intro p hp
    have hp' := (Finset.mem_filter.mp hp).2
    have hsub_m : pts p ∈ boxSet d z_sub (5 * t) := hball_sub (pts p) hp'.2.2
    have hnot : pts p ∉ trimBox d z_B W := hp'.2.1
    simp only [trimBox, Set.mem_ofPred_eq, not_forall, not_and_or, not_le, not_lt] at hnot
    obtain ⟨i, hi⟩ := hnot
    have hbox := hp'.1 i
    rcases hi with hlt | hge
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
        Finset.mem_filter.mpr ⟨Finset.mem_univ p, hsub_m, hbox.1, hlt.le⟩⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
        Finset.mem_filter.mpr ⟨Finset.mem_univ p, hsub_m, hge, hbox.2.le⟩⟩)
  have hcard_le : (F.card : ℝ) ≤ (∑ i : Fin d, ((S_lo i).card : ℝ)) + (∑ i : Fin d, ((S_hi i).card : ℝ)) := by
    have h1 : F.card ≤ (Finset.univ.biUnion S_lo).card + (Finset.univ.biUnion S_hi).card :=
      (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
    exact_mod_cast h1.trans (Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le)
  have hlo : ∀ i : Fin d, ((S_lo i).card : ℝ) ≤
      ((2 * (d : ℝ) * (1 + c_sep)) / c_sep) ^ d * (2 + c_sep) * (5 * t) ^ (d - 1) := fun i => by
    have h := separated_slab_card_le hd hc_sep hsep z_sub i (by linarith : 1 ≤ 5 * t)
      (a := z_B.ofLp i) (b := z_B.ofLp i + 2) (by norm_num)
    simpa [S_lo] using h
  have hhi : ∀ i : Fin d, ((S_hi i).card : ℝ) ≤
      ((2 * (d : ℝ) * (1 + c_sep)) / c_sep) ^ d * (2 + c_sep) * (5 * t) ^ (d - 1) := fun i => by
    have h := separated_slab_card_le hd hc_sep hsep z_sub i (by linarith : 1 ≤ 5 * t)
      (a := z_B.ofLp i + W - 2) (b := z_B.ofLp i + W) (by norm_num)
    simpa [S_hi, sub_sub_cancel_left] using h
  have hcard_F : ((@Finset.filter _ (fun p : Fin M =>
      pts p ∈ boxSet d z_B W ∧ pts p ∉ trimBox d z_B W ∧ ‖pts p - u0‖ ≤ 2 * t)
      (Classical.decPred _) Finset.univ).card : ℝ) = (F.card : ℝ) := by
    congr 1; congr 1; ext p; simp [F]
  change ((@Finset.filter _ (fun p : Fin M =>
      pts p ∈ boxSet d z_B W ∧ pts p ∉ trimBox d z_B W ∧ ‖pts p - u0‖ ≤ 2 * t)
      (Classical.decPred _) Finset.univ).card : ℝ) ≤ _
  rw [hcard_F]
  calc (F.card : ℝ)
      ≤ (∑ i : Fin d, ((S_lo i).card : ℝ)) + (∑ i : Fin d, ((S_hi i).card : ℝ)) := hcard_le
    _ ≤ (∑ _i : Fin d, ((2 * (d : ℝ) * (1 + c_sep)) / c_sep) ^ d * (2 + c_sep) * (5 * t) ^ (d - 1)) +
          (∑ _i : Fin d, ((2 * (d : ℝ) * (1 + c_sep)) / c_sep) ^ d * (2 + c_sep) * (5 * t) ^ (d - 1)) :=
        by exact add_le_add (Finset.sum_le_sum fun i _ => hlo i) (Finset.sum_le_sum fun i _ => hhi i)
    _ = (2 * (d : ℝ) * ((2 * (d : ℝ) * (1 + c_sep)) / c_sep) ^ d * (2 + c_sep) * (5 : ℝ) ^ (d - 1)) *
          t ^ (d - 1) := by simp [mul_pow]; ring

private lemma norm_iteratedFDeriv_comp_affine_le {d : ℕ} {ψ : Ed d → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (A : Ed d →L[ℝ] Ed d) (b : Ed d) {k : ℕ} (hk : k ≤ 2) (u : Ed d) :
    ‖iteratedFDeriv ℝ k (fun u' : Ed d => ψ (A u' + b)) u‖ ≤
      ‖iteratedFDeriv ℝ k ψ (A u + b)‖ * ‖A‖ ^ k := by
  have hfn : (fun u' : Ed d => ψ (A u' + b)) = (fun w => ψ (w + b)) ∘ A := rfl
  have hshift : ContDiff ℝ 2 (fun w : Ed d => ψ (w + b)) := hψ.comp (contDiff_id.add contDiff_const)
  rw [hfn, A.iteratedFDeriv_comp_right hshift u (by exact_mod_cast hk)]
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m => ?_
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply, iteratedFDeriv_comp_add_right]
  have hprod : ∀ s : Finset (Fin k), ∏ i ∈ s, ‖A (m i)‖ ≤ ∏ i ∈ s, (‖A‖ * ‖m i‖) := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi]
      exact mul_le_mul (A.le_opNorm (m i)) ih (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
  calc ‖iteratedFDeriv ℝ k ψ (A u + b) (fun i => A (m i))‖
      ≤ ‖iteratedFDeriv ℝ k ψ (A u + b)‖ * ∏ i : Fin k, ‖A (m i)‖ := ContinuousMultilinearMap.le_opNorm _ _
    _ ≤ ‖iteratedFDeriv ℝ k ψ (A u + b)‖ * ∏ i : Fin k, (‖A‖ * ‖m i‖) :=
        mul_le_mul_of_nonneg_left (hprod Finset.univ) (norm_nonneg _)
    _ = ‖iteratedFDeriv ℝ k ψ (A u + b)‖ * ‖A‖ ^ k * ∏ i : Fin k, ‖m i‖ := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]; ring

/-- Pointwise truncated smooth count bound for `shiftPts v_sh` on `boxSet d z_D W` for EVERY `v_sh ∈ [0, W)^d`! -/
theorem shiftPts_trunc_count_bound (d : ℕ) (hd : 2 ≤ d)
    {c_sep ρ C12 : ℝ} (hc_sep : 0 < c_sep) (hρ : 0 < ρ) (hC12 : 0 < C12) :
    ∃ C_Zc > 0, ∀ (M : ℕ) (pts : Fin M → Ed d),
      (∀ p q : Fin M, p ≠ q → c_sep ≤ ‖pts p - pts q‖) →
      ∀ (R_dom R_max : ℝ), 1 ≤ R_max →
      CoarseCountHyp d M pts ρ R_dom R_max C12 →
      ∀ (z_B z_D : Ed d) {W : ℝ} (T : Ed d ≃L[ℝ] Ed d),
        4 ≤ W → 2 * ((d : ℝ) * W) ≤ R_max →
        ‖boxCenter d z_B W‖ + 12 * ((d : ℝ) * W) ≤ R_dom →
        LinearMap.det T.toLinearMap = 1 →
        ‖T.toContinuousLinearMap - ContinuousLinearMap.id ℝ (Ed d)‖ ≤ 1 / 4 →
        ∀ {v_sh : Ed d}, v_sh ∈ boxSet d 0 W →
        ∀ (z0 : Ed d) (t B_ψ : ℝ),
          1 ≤ t → t ≤ (d : ℝ) * W → 0 ≤ B_ψ →
          ∀ (ψ : Ed d → ℝ),
            ContDiff ℝ 2 ψ →
            (∀ x, t < ‖x - z0‖ → ψ x = 0) →
            (∀ k ≤ 2, ∀ x, ‖iteratedFDeriv ℝ k ψ x‖ ≤ B_ψ * t ^ (-(k : ℤ))) →
            |eucSigned d (shiftIndexCard d pts z_B W) (shiftPts d pts z_B z_D W T v_sh)
                ρ (boxSet d z_D W) ψ| ≤
              C_Zc * B_ψ * t ^ (d - 1) * Real.log (2 * t) := by
  obtain ⟨C13, hC13_pos, hC13⟩ := truncated_count_bound d hd (4 * d) hc_sep hρ hC12
  let C_lat : ℝ := ((10 * d + 1 : ℕ) : ℝ) ^ d
  let C_mb : ℝ := 2 * (d : ℝ) * ((2 * (d : ℝ) * (1 + c_sep)) / c_sep) ^ d * (2 + c_sep) * (5 : ℝ) ^ (d - 1)
  let C_Zc : ℝ := C_lat * (C13 * 16 * (2 : ℝ) ^ (d - 1) * 2 + C_mb / Real.log 2)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨C_Zc, by positivity, fun M pts hsep R_dom R_max hR_max hC z_B z_D {W} T hW4 h2dW hdom hdet hT_cl {v_sh} hω z0 t B_ψ ht1 htdW hBψ ψ hψ_cd hψ_supp hψ_bd => ?_⟩
  classical
  have hW_pos : 0 < W := by linarith
  have ht_pos : 0 < t := by linarith
  have hT_lo : ∀ v : Ed d, (1 / 2 : ℝ) * ‖v‖ ≤ ‖T v‖ := fun v => by
    have hd1 : ‖T v - v‖ ≤ (1 / 4 : ℝ) * ‖v‖ := by
      have := (T.toContinuousLinearMap - ContinuousLinearMap.id ℝ (Ed d)).le_opNorm v
      simpa using this.trans (mul_le_mul_of_nonneg_right hT_cl (norm_nonneg v))
    have htri : ‖v‖ - ‖T v‖ ≤ ‖T v - v‖ := by simpa [norm_sub_rev] using norm_sub_norm_le v (T v)
    linarith [norm_nonneg v]
  have hT_hi : ‖T.toContinuousLinearMap‖ ≤ 2 :=
    ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => by
      have hd1 : ‖T v - v‖ ≤ (1 / 4 : ℝ) * ‖v‖ := by
        have := (T.toContinuousLinearMap - ContinuousLinearMap.id ℝ (Ed d)).le_opNorm v
        simpa using this.trans (mul_le_mul_of_nonneg_right hT_cl (norm_nonneg v))
      have htri := norm_add_le (T v - v) v; rw [sub_add_cancel] at htri
      change ‖T v‖ ≤ 2 * ‖v‖; linarith [norm_nonneg v]
  have hTinv : ‖T.symm.toContinuousLinearMap‖ ≤ 2 :=
    ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => by
      have h1 := hT_lo (T.symm v); rw [T.apply_symm_apply] at h1
      change ‖T.symm v‖ ≤ 2 * ‖v‖; linarith only [h1]
  have hψ_int : IntegrableOn ψ (boxSet d z_D W) volume :=
    (continuous_integrable_of_ball_supp hψ_cd.continuous z0 t hψ_supp).integrableOn
  have hdecomp := shiftPts_eucSigned_decomp (ρ := ρ) pts z_B z_D hW_pos T hdet hTinv hω hψ_int
  let Λ := latFinset d (5 * d)
  let Φ : (Fin d → ℤ) → Ed d → Ed d := fun ℓ u => z_D + T (u - z_B + latVec d W ℓ + v_sh)
  let P : (Fin d → ℤ) → Set (Ed d) := fun ℓ =>
    {u : Ed d | u ∈ boxSet d z_B W ∧ Φ ℓ u ∈ boxSet d z_D W}
  have hcard_Λ : (Λ.card : ℝ) = C_lat := by
    have h1 := card_latFinset d (5 * d)
    have h2 : 2 * (5 * d) + 1 = 10 * d + 1 := by omega
    rw [h2] at h1; dsimp only [Λ, C_lat]; rw [h1]; push_cast; rfl
  have hlog2t_ge : Real.log 2 ≤ Real.log (2 * t) := Real.log_le_log (by norm_num) (by linarith)
  have hlog4t_le : Real.log (2 * (2 * t)) ≤ 2 * Real.log (2 * t) := by
    rw [show 2 * (2 * t) = 2 * (2 * t) by rfl, Real.log_mul (by norm_num) (by positivity)]
    linarith
  -- Bound each `ℓ ∈ Λ` term (both `eucSigned` on `P ℓ` AND margin sum)!
  have hterm_euc : ∀ ℓ ∈ Λ,
      |eucSigned d M pts ρ (P ℓ) (fun u => ψ (Φ ℓ u))| ≤
        (C13 * 16 * (2 : ℝ) ^ (d - 1) * 2) * B_ψ * t ^ (d - 1) * Real.log (2 * t) := fun ℓ _ => by
    let u0_ℓ : Ed d := z_B - latVec d W ℓ - v_sh + T.symm (z0 - z_D)
    have hΦ_u0 : Φ ℓ u0_ℓ = z0 := by
      dsimp only [Φ, u0_ℓ]
      have harg : z_B - latVec d W ℓ - v_sh + T.symm (z0 - z_D) - z_B + latVec d W ℓ + v_sh = T.symm (z0 - z_D) := by abel
      rw [harg, T.apply_symm_apply, add_sub_cancel]
    have hsupp_ℓ : ∀ u : Ed d, 2 * t < ‖u - u0_ℓ‖ → ψ (Φ ℓ u) = 0 := fun u hu => by
      have hdiff : Φ ℓ u - z0 = T (u - u0_ℓ) := by
        rw [← hΦ_u0]; dsimp only [Φ]; rw [add_sub_add_left_eq_sub, ← map_sub]; congr 1; abel
      refine hψ_supp (Φ ℓ u) ?_
      rw [hdiff]; linarith [hT_lo (u - u0_ℓ)]
    by_cases hnear : ‖u0_ℓ - boxCenter d z_B W‖ ≤ (d : ℝ) * W + 2 * t
    · have hdom_ℓ : ‖u0_ℓ‖ + 4 * (2 * t) ≤ R_dom := by
        have htri := norm_add_le (u0_ℓ - boxCenter d z_B W) (boxCenter d z_B W)
        rw [sub_add_cancel] at htri; linarith
      have hP_eq := pullback_cell_eq_polyRegion T hTinv z_B z_D v_sh W ℓ
      have hψℓ_cd : ContDiff ℝ 2 (fun u => ψ (Φ ℓ u)) := by
        have hΦ_aff : (fun u => Φ ℓ u) = fun u => T.toContinuousLinearMap u + (z_D + T (-z_B + latVec d W ℓ + v_sh)) := by
          funext u; dsimp only [Φ]; rw [show u - z_B + latVec d W ℓ + v_sh = u + (-z_B + latVec d W ℓ + v_sh) by abel, map_add]
          change _ = T u + _; abel
        have hcomp : (fun u => ψ (Φ ℓ u)) = ψ ∘ (fun u => Φ ℓ u) := rfl
        rw [hcomp, hΦ_aff]; exact hψ_cd.comp (T.toContinuousLinearMap.contDiff.add contDiff_const)
      have hψℓ_bd : ∀ k ≤ 2, ∀ u : Ed d,
          ‖iteratedFDeriv ℝ k (fun u' => ψ (Φ ℓ u')) u‖ ≤ (16 * B_ψ) * (2 * t) ^ (-(k : ℤ)) := fun k hk u => by
        have hΦ_aff : (fun u' => ψ (Φ ℓ u')) =
            fun u' => ψ (T.toContinuousLinearMap u' + (z_D + T (-z_B + latVec d W ℓ + v_sh))) := by
          funext u'; dsimp only [Φ]; congr 1
          rw [show u' - z_B + latVec d W ℓ + v_sh = u' + (-z_B + latVec d W ℓ + v_sh) by abel, map_add]
          change z_D + (T u' + T _) = T u' + (z_D + T _); abel
        rw [hΦ_aff]
        refine (norm_iteratedFDeriv_comp_affine_le hψ_cd T.toContinuousLinearMap _ hk u).trans ?_
        have hTk : ‖T.toContinuousLinearMap‖ ^ k ≤ 4 :=
          (pow_le_pow_left₀ (norm_nonneg _) hT_hi k).trans ((pow_le_pow_right₀ (by norm_num) hk).trans (by norm_num))
        have h2tk : t ^ (-(k : ℤ)) ≤ 4 * (2 * t) ^ (-(k : ℤ)) := by
          rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, mul_pow, mul_inv]
          have h2k : (2 : ℝ) ^ k ≤ 4 := (pow_le_pow_right₀ (by norm_num) hk).trans (by norm_num)
          have hinv : (2 : ℝ) ^ k * ((2 : ℝ) ^ k)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
          calc (t ^ k)⁻¹ = (2 : ℝ) ^ k * ((2 : ℝ) ^ k)⁻¹ * (t ^ k)⁻¹ := by rw [hinv, one_mul]
            _ ≤ 4 * ((2 : ℝ) ^ k)⁻¹ * (t ^ k)⁻¹ :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2k (by positivity)) (by positivity)
            _ = 4 * (((2 : ℝ) ^ k)⁻¹ * (t ^ k)⁻¹) := by ring
        calc ‖iteratedFDeriv ℝ k ψ _‖ * ‖T.toContinuousLinearMap‖ ^ k
            ≤ (B_ψ * t ^ (-(k : ℤ))) * 4 :=
              mul_le_mul (hψ_bd k hk _) hTk (pow_nonneg (norm_nonneg _) k) (mul_nonneg hBψ (zpow_nonneg ht_pos.le _))
          _ ≤ (B_ψ * (4 * (2 * t) ^ (-(k : ℤ)))) * 4 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2tk hBψ) (by norm_num)
          _ = (16 * B_ψ) * (2 * t) ^ (-(k : ℤ)) := by ring
      rw [show P ℓ = PolyRegion d (4 * d) (pullbackFaceNormals d T)
          (pullbackFaceOffsets d T z_B z_D v_sh W ℓ) (pullbackFaceClosed d) from hP_eq]
      have hb := hC13 M pts hsep R_dom R_max hR_max hC (pullbackFaceNormals d T)
        (norm_pullbackFaceNormals T hTinv) (pullbackFaceOffsets d T z_B z_D v_sh W ℓ)
        (pullbackFaceClosed d) u0_ℓ (2 * t) (16 * B_ψ) (by linarith) (by linarith) hdom_ℓ
        (by positivity) (fun u => ψ (Φ ℓ u)) hψℓ_cd hsupp_ℓ hψℓ_bd
      calc |eucSigned d M pts ρ _ (fun u => ψ (Φ ℓ u))|
          ≤ C13 * (16 * B_ψ) * (2 * t) ^ (d - 1) * Real.log (2 * (2 * t)) := hb
        _ ≤ C13 * (16 * B_ψ) * ((2 : ℝ) ^ (d - 1) * t ^ (d - 1)) * (2 * Real.log (2 * t)) := by
            rw [mul_pow]
            exact mul_le_mul_of_nonneg_left hlog4t_le (by positivity)
        _ = (C13 * 16 * (2 : ℝ) ^ (d - 1) * 2) * B_ψ * t ^ (d - 1) * Real.log (2 * t) := by ring
    · push Not at hnear
      have hzero : ∀ u ∈ P ℓ, ψ (Φ ℓ u) = 0 := fun u hu => by
        refine hsupp_ℓ u ?_
        have huB : ‖u - boxCenter d z_B W‖ ≤ (d : ℝ) * W := by
          simpa [Metric.mem_closedBall, dist_eq_norm] using boxSet_subset_closedBall d z_B hW_pos.le hu.1
        have htri : ‖u0_ℓ - boxCenter d z_B W‖ ≤ ‖u - u0_ℓ‖ + ‖u - boxCenter d z_B W‖ := by
          rw [norm_sub_rev u u0_ℓ]
          simpa [sub_add_sub_cancel] using norm_add_le (u0_ℓ - u) (u - boxCenter d z_B W)
        linarith
      have hPm : MeasurableSet (P ℓ) := by
        change MeasurableSet {u : Ed d | u ∈ boxSet d z_B W ∧ z_D + T (u - z_B + latVec d W ℓ + v_sh) ∈ boxSet d z_D W}
        rw [pullback_cell_eq_polyRegion T hTinv]; exact measurableSet_polyRegion d (4 * d) _ _ _
      rw [eucSigned_congr hPm hzero, eucSigned_zero, abs_zero]
      have hlog_nn : 0 ≤ Real.log (2 * t) := Real.log_nonneg (by linarith)
      exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hBψ) (pow_nonneg ht_pos.le _)) hlog_nn
  have hterm_marg : ∀ ℓ ∈ Λ,
      |∑ p ∈ Finset.univ.filter (fun p : Fin M => pts p ∈ P ℓ ∧ pts p ∉ trimBox d z_B W),
          ψ (Φ ℓ (pts p))| ≤
        (C_mb / Real.log 2) * B_ψ * t ^ (d - 1) * Real.log (2 * t) := fun ℓ _ => by
    let u0_ℓ : Ed d := z_B - latVec d W ℓ - v_sh + T.symm (z0 - z_D)
    have hΦ_u0 : Φ ℓ u0_ℓ = z0 := by
      dsimp only [Φ, u0_ℓ]
      have harg : z_B - latVec d W ℓ - v_sh + T.symm (z0 - z_D) - z_B + latVec d W ℓ + v_sh = T.symm (z0 - z_D) := by abel
      rw [harg, T.apply_symm_apply, add_sub_cancel]
    have hψ_sup : ∀ x : Ed d, |ψ x| ≤ B_ψ := fun x => by
      have h0 := hψ_bd 0 (by omega) x
      simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using h0
    let F_all := Finset.univ.filter (fun p : Fin M => pts p ∈ P ℓ ∧ pts p ∉ trimBox d z_B W)
    let F_nz := Finset.univ.filter (fun p : Fin M =>
      pts p ∈ boxSet d z_B W ∧ pts p ∉ trimBox d z_B W ∧ ‖pts p - u0_ℓ‖ ≤ 2 * t)
    have hsum_abs : |∑ p ∈ F_all, ψ (Φ ℓ (pts p))| ≤ ∑ p ∈ F_nz, B_ψ := by
      calc |∑ p ∈ F_all, ψ (Φ ℓ (pts p))|
          ≤ ∑ p ∈ F_all, |ψ (Φ ℓ (pts p))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ p ∈ F_all, (if p ∈ F_nz then B_ψ else 0) := Finset.sum_le_sum fun p hp => by
            by_cases hnz : p ∈ F_nz
            · simp only [hnz, ↓reduceIte]; exact hψ_sup _
            · simp only [hnz, ↓reduceIte]
              have hp' := (Finset.mem_filter.mp hp).2
              have hgt : 2 * t < ‖pts p - u0_ℓ‖ := by
                by_contra hle; push Not at hle
                exact hnz (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp'.1.1, hp'.2, hle⟩)
              have hdiff : Φ ℓ (pts p) - z0 = T (pts p - u0_ℓ) := by
                rw [← hΦ_u0]; dsimp only [Φ]; rw [add_sub_add_left_eq_sub, ← map_sub]; congr 1; abel
              have h0 : ψ (Φ ℓ (pts p)) = 0 := hψ_supp _ (by rw [hdiff]; linarith [hT_lo (pts p - u0_ℓ)])
              rw [h0, abs_zero]
        _ = ∑ p ∈ F_all.filter (fun p => p ∈ F_nz), B_ψ := by rw [← Finset.sum_filter]
        _ ≤ ∑ p ∈ F_nz, B_ψ := Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => (Finset.mem_filter.mp hp).2) (fun _ _ _ => hBψ)
    have hcard : (F_nz.card : ℝ) ≤ C_mb * t ^ (d - 1) := by
      have hEq : F_nz.card = (@Finset.filter _ (fun p : Fin M =>
          pts p ∈ boxSet d z_B W ∧ pts p ∉ trimBox d z_B W ∧ ‖pts p - u0_ℓ‖ ≤ 2 * t)
          (Classical.decPred _) Finset.univ).card := by
        congr 1; ext p; simp [F_nz]
      rw [hEq]; exact margin_ball_card_le (by omega) hc_sep hsep z_B u0_ℓ ht1
    have h1_le_log : 1 ≤ Real.log (2 * t) / Real.log 2 := (one_le_div hlog2_pos).mpr hlog2t_ge
    calc |∑ p ∈ F_all, ψ (Φ ℓ (pts p))|
        ≤ (F_nz.card : ℝ) * B_ψ := by simpa using hsum_abs
      _ ≤ (C_mb * t ^ (d - 1)) * B_ψ := mul_le_mul_of_nonneg_right hcard hBψ
      _ ≤ ((C_mb * t ^ (d - 1)) * B_ψ) * (Real.log (2 * t) / Real.log 2) :=
          le_mul_of_one_le_right (by positivity) h1_le_log
      _ = (C_mb / Real.log 2) * B_ψ * t ^ (d - 1) * Real.log (2 * t) := by ring
  -- Sum over `ℓ ∈ Λ`!
  have h1 := abs_sub_le
    (∑ ℓ ∈ Λ, eucSigned d M pts ρ (P ℓ) (fun u => ψ (Φ ℓ u)))
    0
    (∑ ℓ ∈ Λ, ∑ p ∈ Finset.univ.filter (fun p : Fin M => pts p ∈ P ℓ ∧ pts p ∉ trimBox d z_B W), ψ (Φ ℓ (pts p)))
  rw [sub_zero, zero_sub, abs_neg] at h1
  have hs1 : |∑ ℓ ∈ Λ, eucSigned d M pts ρ (P ℓ) (fun u => ψ (Φ ℓ u))| ≤
      C_lat * ((C13 * 16 * (2 : ℝ) ^ (d - 1) * 2) * B_ψ * t ^ (d - 1) * Real.log (2 * t)) := by
    calc |∑ ℓ ∈ Λ, eucSigned d M pts ρ (P ℓ) (fun u => ψ (Φ ℓ u))|
        ≤ ∑ ℓ ∈ Λ, |eucSigned d M pts ρ (P ℓ) (fun u => ψ (Φ ℓ u))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ℓ ∈ Λ, ((C13 * 16 * (2 : ℝ) ^ (d - 1) * 2) * B_ψ * t ^ (d - 1) * Real.log (2 * t)) :=
          Finset.sum_le_sum hterm_euc
      _ = (Λ.card : ℝ) * _ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = C_lat * _ := by rw [hcard_Λ]
  have hs2 : |∑ ℓ ∈ Λ, ∑ p ∈ Finset.univ.filter (fun p : Fin M => pts p ∈ P ℓ ∧ pts p ∉ trimBox d z_B W),
      ψ (Φ ℓ (pts p))| ≤
      C_lat * ((C_mb / Real.log 2) * B_ψ * t ^ (d - 1) * Real.log (2 * t)) := by
    calc |∑ ℓ ∈ Λ, ∑ p ∈ Finset.univ.filter (fun p : Fin M => pts p ∈ P ℓ ∧ pts p ∉ trimBox d z_B W), ψ (Φ ℓ (pts p))|
        ≤ ∑ ℓ ∈ Λ, |∑ p ∈ Finset.univ.filter (fun p : Fin M => pts p ∈ P ℓ ∧ pts p ∉ trimBox d z_B W), ψ (Φ ℓ (pts p))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ℓ ∈ Λ, ((C_mb / Real.log 2) * B_ψ * t ^ (d - 1) * Real.log (2 * t)) :=
          Finset.sum_le_sum hterm_marg
      _ = (Λ.card : ℝ) * _ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = C_lat * _ := by rw [hcard_Λ]
  calc |eucSigned d (shiftIndexCard d pts z_B W) (shiftPts d pts z_B z_D W T v_sh) ρ (boxSet d z_D W) ψ|
      = |(∑ ℓ ∈ Λ, eucSigned d M pts ρ (P ℓ) (fun u => ψ (Φ ℓ u))) -
          (∑ ℓ ∈ Λ, ∑ p ∈ Finset.univ.filter (fun p : Fin M => pts p ∈ P ℓ ∧ pts p ∉ trimBox d z_B W),
            ψ (Φ ℓ (pts p)))| := by
        rw [hdecomp]; congr 1; congr 1
        refine Finset.sum_congr rfl fun ℓ _ => Finset.sum_congr (by ext p; simp [P, Φ]) fun _ _ => rfl
    _ ≤ C_lat * ((C13 * 16 * (2 : ℝ) ^ (d - 1) * 2) * B_ψ * t ^ (d - 1) * Real.log (2 * t)) +
          C_lat * ((C_mb / Real.log 2) * B_ψ * t ^ (d - 1) * Real.log (2 * t)) := by
        linarith
    _ = C_Zc * B_ψ * t ^ (d - 1) * Real.log (2 * t) := by dsimp [C_Zc]; ring

/-- Pointwise box cardinality discrepancy bound for `shiftPts v_sh` on `boxSet d z_D W` for EVERY `v_sh ∈ [0, W)^d`:
`|#(shiftPts v_sh ∩ D) - ρ * W^d| ≤ C * W^(d - 1) * log (2 * W)`. -/
theorem shiftPts_card_bound (d : ℕ) (hd : 2 ≤ d)
    {c_sep ρ C12 : ℝ} (hc_sep : 0 < c_sep) (hρ : 0 < ρ) (hC12 : 0 < C12) :
    ∃ C_Zcard > 0, ∀ (M : ℕ) (pts : Fin M → Ed d),
      (∀ p q : Fin M, p ≠ q → c_sep ≤ ‖pts p - pts q‖) →
      ∀ (R_dom R_max : ℝ), 1 ≤ R_max →
      CoarseCountHyp d M pts ρ R_dom R_max C12 →
      ∀ (z_B z_D : Ed d) {W : ℝ} (T : Ed d ≃L[ℝ] Ed d),
        4 ≤ W → (d : ℝ) * W ≤ R_max →
        ‖boxCenter d z_B W‖ + 6 * ((d : ℝ) * W) ≤ R_dom →
        LinearMap.det T.toLinearMap = 1 →
        ‖T.toContinuousLinearMap - ContinuousLinearMap.id ℝ (Ed d)‖ ≤ 1 / 4 →
        ∀ {v_sh : Ed d}, v_sh ∈ boxSet d 0 W →
        |eucSigned d (shiftIndexCard d pts z_B W) (shiftPts d pts z_B z_D W T v_sh)
            ρ (boxSet d z_D W) (fun _ => 1)| ≤
          C_Zcard * W ^ (d - 1) * Real.log (2 * W) := by
  obtain ⟨C13', hC13'_pos, hC13'⟩ := polyRegion_count_bound d hd (4 * d) hc_sep hρ hC12
  let C_lat : ℝ := ((10 * d + 1 : ℕ) : ℝ) ^ d
  let K_log : ℝ := 1 + Real.log (d : ℝ) / Real.log 2
  let C_marg : ℝ := 2 * (d : ℝ) * ((2 * (d : ℝ) * (1 + c_sep)) / c_sep) ^ d * (2 + c_sep)
  let C_Zcard : ℝ := C_lat * (C13' * (d : ℝ) ^ (d - 1) * K_log + C_marg / Real.log 2)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd_ge2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hKlog_pos : 0 < K_log := by
    have : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by linarith)
    dsimp [K_log]; positivity
  refine ⟨C_Zcard, by positivity, fun M pts hsep R_dom R_max hR_max hC z_B z_D {W} T hW4 hdW_R hdom hdet hT_cl {v_sh} hω => ?_⟩
  classical
  have hW_pos : 0 < W := by linarith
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
  have h1_int : IntegrableOn (fun _ : Ed d => (1 : ℝ)) (boxSet d z_D W) volume :=
    integrableOn_const (by rw [volume_boxSet_ennreal d z_D hW_pos.le]; exact ENNReal.ofReal_ne_top)
  have hdecomp := shiftPts_eucSigned_decomp (ρ := ρ) pts z_B z_D hW_pos T hdet hTinv hω h1_int
  let Λ := latFinset d (5 * d)
  let Φ : (Fin d → ℤ) → Ed d → Ed d := fun ℓ u => z_D + T (u - z_B + latVec d W ℓ + v_sh)
  let P : (Fin d → ℤ) → Set (Ed d) := fun ℓ =>
    {u : Ed d | u ∈ boxSet d z_B W ∧ Φ ℓ u ∈ boxSet d z_D W}
  have hcard_Λ : (Λ.card : ℝ) = C_lat := by
    have h1 := card_latFinset d (5 * d)
    have h2 : 2 * (5 * d) + 1 = 10 * d + 1 := by omega
    rw [h2] at h1; dsimp only [Λ, C_lat]; rw [h1]; push_cast; rfl
  have hlog2W_ge : Real.log 2 ≤ Real.log (2 * W) := Real.log_le_log (by norm_num) (by linarith)
  have hlog_dW : Real.log (2 * ((d : ℝ) * W)) ≤ K_log * Real.log (2 * W) := by
    rw [show 2 * ((d : ℝ) * W) = (d : ℝ) * (2 * W) by ring, Real.log_mul hd_pos.ne' (by positivity)]
    have hterm : Real.log (d : ℝ) ≤ (Real.log (d : ℝ) / Real.log 2) * Real.log (2 * W) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
      exact mul_le_mul_of_nonneg_left hlog2W_ge (Real.log_nonneg (by linarith))
    dsimp [K_log]; linarith
  have hterm_euc : ∀ ℓ ∈ Λ,
      |eucSigned d M pts ρ (P ℓ) (fun _ => 1)| ≤
        (C13' * (d : ℝ) ^ (d - 1) * K_log) * W ^ (d - 1) * Real.log (2 * W) := fun ℓ _ => by
    have hP_eq := pullback_cell_eq_polyRegion T hTinv z_B z_D v_sh W ℓ
    have hsub : PolyRegion d (4 * d) (pullbackFaceNormals d T)
        (pullbackFaceOffsets d T z_B z_D v_sh W ℓ) (pullbackFaceClosed d) ⊆
        Metric.closedBall (boxCenter d z_B W) ((d : ℝ) * W) := fun u hu => by
      rw [← hP_eq] at hu; exact boxSet_subset_closedBall d z_B hW_pos.le hu.1
    rw [show P ℓ = PolyRegion d (4 * d) (pullbackFaceNormals d T)
        (pullbackFaceOffsets d T z_B z_D v_sh W ℓ) (pullbackFaceClosed d) from hP_eq]
    have hb := hC13' M pts hsep R_dom R_max hR_max hC (pullbackFaceNormals d T)
      (norm_pullbackFaceNormals T hTinv) (pullbackFaceOffsets d T z_B z_D v_sh W ℓ)
      (pullbackFaceClosed d) (boxCenter d z_B W) ((d : ℝ) * W) (by nlinarith) hdW_R hdom hsub
    calc |eucSigned d M pts ρ _ (fun _ => 1)|
        ≤ C13' * ((d : ℝ) * W) ^ (d - 1) * Real.log (2 * ((d : ℝ) * W)) := hb
      _ ≤ C13' * ((d : ℝ) ^ (d - 1) * W ^ (d - 1)) * (K_log * Real.log (2 * W)) := by
          rw [mul_pow]; exact mul_le_mul_of_nonneg_left hlog_dW (by positivity)
      _ = (C13' * (d : ℝ) ^ (d - 1) * K_log) * W ^ (d - 1) * Real.log (2 * W) := by ring
  have hterm_marg : ∀ ℓ ∈ Λ,
      |∑ _p ∈ Finset.univ.filter (fun p : Fin M => pts p ∈ P ℓ ∧ pts p ∉ trimBox d z_B W), (1 : ℝ)| ≤
        (C_marg / Real.log 2) * W ^ (d - 1) * Real.log (2 * W) := fun ℓ _ => by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, abs_of_nonneg (Nat.cast_nonneg _)]
    have hsub : Finset.univ.filter (fun p : Fin M => pts p ∈ P ℓ ∧ pts p ∉ trimBox d z_B W) ⊆
        Finset.univ.filter (fun p : Fin M => pts p ∈ boxSet d z_B W ∧ pts p ∉ trimBox d z_B W) :=
      fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ p, (Finset.mem_filter.mp hp).2.1.1, (Finset.mem_filter.mp hp).2.2⟩
    have hc1 : ((Finset.univ.filter (fun p : Fin M => pts p ∈ P ℓ ∧ pts p ∉ trimBox d z_B W)).card : ℝ) ≤
        ((@Finset.filter _ (fun p : Fin M => pts p ∈ boxSet d z_B W ∧ pts p ∉ trimBox d z_B W)
          (Classical.decPred _) Finset.univ).card : ℝ) := by
      have hEq : (Finset.univ.filter (fun p : Fin M => pts p ∈ boxSet d z_B W ∧ pts p ∉ trimBox d z_B W)).card =
          (@Finset.filter _ (fun p : Fin M => pts p ∈ boxSet d z_B W ∧ pts p ∉ trimBox d z_B W)
            (Classical.decPred _) Finset.univ).card := by
        congr 1; ext p; simp
      rw [← hEq]; exact_mod_cast Finset.card_le_card hsub
    have hc2 := trimBox_margin_card_bound (by omega) hc_sep hsep z_B hW4
    have h1_le_log : 1 ≤ Real.log (2 * W) / Real.log 2 := (one_le_div hlog2_pos).mpr hlog2W_ge
    calc ((Finset.univ.filter (fun p : Fin M => pts p ∈ P ℓ ∧ pts p ∉ trimBox d z_B W)).card : ℝ)
        ≤ C_marg * W ^ (d - 1) := hc1.trans hc2
      _ ≤ (C_marg * W ^ (d - 1)) * (Real.log (2 * W) / Real.log 2) :=
          le_mul_of_one_le_right (by positivity) h1_le_log
      _ = (C_marg / Real.log 2) * W ^ (d - 1) * Real.log (2 * W) := by ring
  have h1 := abs_sub_le
    (∑ ℓ ∈ Λ, eucSigned d M pts ρ (P ℓ) (fun _ => 1))
    0
    (∑ ℓ ∈ Λ, ∑ _p ∈ Finset.univ.filter (fun p : Fin M => pts p ∈ P ℓ ∧ pts p ∉ trimBox d z_B W), (1 : ℝ))
  rw [sub_zero, zero_sub, abs_neg] at h1
  have hs1 : |∑ ℓ ∈ Λ, eucSigned d M pts ρ (P ℓ) (fun _ => 1)| ≤
      C_lat * ((C13' * (d : ℝ) ^ (d - 1) * K_log) * W ^ (d - 1) * Real.log (2 * W)) := by
    calc |∑ ℓ ∈ Λ, eucSigned d M pts ρ (P ℓ) (fun _ => 1)|
        ≤ ∑ ℓ ∈ Λ, |eucSigned d M pts ρ (P ℓ) (fun _ => 1)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ℓ ∈ Λ, ((C13' * (d : ℝ) ^ (d - 1) * K_log) * W ^ (d - 1) * Real.log (2 * W)) :=
          Finset.sum_le_sum hterm_euc
      _ = C_lat * _ := by simp [hcard_Λ]
  have hs2 : |∑ ℓ ∈ Λ, ∑ _p ∈ Finset.univ.filter (fun p : Fin M => pts p ∈ P ℓ ∧ pts p ∉ trimBox d z_B W), (1 : ℝ)| ≤
      C_lat * ((C_marg / Real.log 2) * W ^ (d - 1) * Real.log (2 * W)) := by
    calc |∑ ℓ ∈ Λ, ∑ _p ∈ Finset.univ.filter (fun p : Fin M => pts p ∈ P ℓ ∧ pts p ∉ trimBox d z_B W), (1 : ℝ)|
        ≤ ∑ ℓ ∈ Λ, |∑ _p ∈ Finset.univ.filter (fun p : Fin M => pts p ∈ P ℓ ∧ pts p ∉ trimBox d z_B W), (1 : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ℓ ∈ Λ, ((C_marg / Real.log 2) * W ^ (d - 1) * Real.log (2 * W)) :=
          Finset.sum_le_sum hterm_marg
      _ = C_lat * _ := by simp [hcard_Λ]
  calc |eucSigned d (shiftIndexCard d pts z_B W) (shiftPts d pts z_B z_D W T v_sh) ρ (boxSet d z_D W) (fun _ => 1)|
      = |(∑ ℓ ∈ Λ, eucSigned d M pts ρ (P ℓ) (fun _ => 1)) -
          (∑ ℓ ∈ Λ, ∑ _p ∈ Finset.univ.filter (fun p : Fin M => pts p ∈ P ℓ ∧ pts p ∉ trimBox d z_B W), (1 : ℝ))| := by
        rw [hdecomp]; congr 1; congr 1
        refine Finset.sum_congr rfl fun ℓ _ => Finset.sum_congr (by ext p; simp [P, Φ]) fun _ _ => rfl
    _ ≤ C_lat * ((C13' * (d : ℝ) ^ (d - 1) * K_log) * W ^ (d - 1) * Real.log (2 * W)) +
          C_lat * ((C_marg / Real.log 2) * W ^ (d - 1) * Real.log (2 * W)) := by
        linarith
    _ = C_Zcard * W ^ (d - 1) * Real.log (2 * W) := by dsimp [C_Zcard]; ring

/-! ### Section 3: Count-Based Bivariate Gaussian Bound and Eq. (15) Short-Kernel Truncation for `Z(v_sh)` -/

private lemma poly_mul_exp_neg_sq_le {c_g : ℝ} (hc_g : 0 < c_g) (k : ℕ) :
    ∃ C_ep > 0, ∀ u : ℝ, 0 ≤ u → u ^ k * Real.exp (-(u ^ 2) / c_g) ≤ C_ep := by
  refine ⟨1 + c_g ^ k * (Nat.factorial k : ℝ), by positivity, fun u hu => ?_⟩
  have hx : 0 ≤ u ^ 2 / c_g := div_nonneg (sq_nonneg u) hc_g.le
  have hexp_pos : 0 < Real.exp (u ^ 2 / c_g) := Real.exp_pos _
  have hexp_le1 : Real.exp (-(u ^ 2) / c_g) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg u)) hc_g.le)
  have hpow_le : u ^ k ≤ 1 + u ^ (2 * k) := by
    rcases le_or_gt u 1 with hu1 | hu1
    · linarith [pow_le_one₀ hu hu1 (n := k), pow_nonneg hu (2 * k)]
    · have hk : u ^ k ≤ u ^ (2 * k) := pow_le_pow_right₀ hu1.le (by omega)
      linarith
  have hfact : (u ^ 2 / c_g) ^ k / (Nat.factorial k : ℝ) ≤ Real.exp (u ^ 2 / c_g) :=
    Real.pow_div_factorial_le_exp (u ^ 2 / c_g) hx k
  have h2k : u ^ (2 * k) * Real.exp (-(u ^ 2) / c_g) ≤ c_g ^ k * (Nat.factorial k : ℝ) := by
    rw [neg_div, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ hexp_pos]
    have hmul : (u ^ 2 / c_g) ^ k ≤ (Nat.factorial k : ℝ) * Real.exp (u ^ 2 / c_g) := by
      rwa [div_le_iff₀ (by positivity : (0 : ℝ) < (Nat.factorial k : ℝ)), mul_comm] at hfact
    have h2 : u ^ (2 * k) = (u ^ 2 / c_g) ^ k * c_g ^ k := by
      rw [div_pow, pow_mul, div_mul_cancel₀ _ (pow_pos hc_g k).ne']
    rw [h2]
    calc (u ^ 2 / c_g) ^ k * c_g ^ k
        ≤ ((Nat.factorial k : ℝ) * Real.exp (u ^ 2 / c_g)) * c_g ^ k :=
          mul_le_mul_of_nonneg_right hmul (pow_nonneg hc_g.le k)
      _ = c_g ^ k * (Nat.factorial k : ℝ) * Real.exp (u ^ 2 / c_g) := by ring
  calc u ^ k * Real.exp (-(u ^ 2) / c_g)
      ≤ (1 + u ^ (2 * k)) * Real.exp (-(u ^ 2) / c_g) :=
        mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le
    _ = Real.exp (-(u ^ 2) / c_g) + u ^ (2 * k) * Real.exp (-(u ^ 2) / c_g) := by ring
    _ ≤ 1 + c_g ^ k * (Nat.factorial k : ℝ) := add_le_add hexp_le1 h2k

/-- General count-based Gaussian-decay bivariate bound on ANY measurable `S ⊆ closedBall zc W`
satisfying a local smooth count bound with constant `C_cnt`. -/
theorem biv_decay_kernel_bound_of_count (d : ℕ) (hd : 2 ≤ d)
    {c_sep C_cnt c_g : ℝ} (hc_sep : 0 < c_sep) (hC_cnt : 0 < C_cnt) (hc_g : 0 < c_g) :
    ∃ C_dec > 0, ∀ (M : ℕ) (pts : Fin M → Ed d),
      (∀ p q : Fin M, p ≠ q → c_sep ≤ ‖pts p - pts q‖) →
      ∀ (ρ : ℝ) (S : Set (Ed d)), MeasurableSet S →
      ∀ (zc : Ed d) (T W M_g : ℝ),
        1 ≤ T → 1 ≤ W → 0 ≤ M_g →
      S ⊆ Metric.closedBall zc W →
      (∀ (z0 : Ed d) (t B : ℝ), 1 ≤ t → t ≤ W → ‖z0 - zc‖ ≤ W + t → 0 ≤ B →
        ∀ (ψ : Ed d → ℝ), ContDiff ℝ 2 ψ →
          (∀ x, t < ‖x - z0‖ → ψ x = 0) →
          (∀ k ≤ 2, ∀ x, ‖iteratedFDeriv ℝ k ψ x‖ ≤ B * t ^ (-(k : ℤ))) →
          |eucSigned d M pts ρ S ψ| ≤ C_cnt * B * t ^ (d - 1) * Real.log (2 * t)) →
      ∀ (g : Ed d → Ed d → ℝ),
        ContDiff ℝ 4 (Function.uncurry g) →
        (∀ k ≤ 4, ∀ x y,
          ‖iteratedFDeriv ℝ k (Function.uncurry g) (x, y)‖ ≤
            M_g * T ^ (-(k : ℤ)) * Real.exp (-(‖x - y‖ ^ 2) / (c_g * T ^ 2))) →
        |bivSignedOffDiag d M pts ρ S g| ≤
          C_dec * (M_g * W ^ d * T ^ (d - 2) * (Real.log (2 * T)) ^ 2 + M_g * W ^ d) := by
  obtain ⟨C_biv, hC_biv_pos, hC_biv⟩ := bivSignedOffDiag_bound_of_count d hd hc_sep
  obtain ⟨C_cut, hC_cut_pos, hC_cut⟩ := radCutEd_iteratedFDeriv_bound d
  obtain ⟨C_ep, hC_ep_pos, hC_ep⟩ := poly_mul_exp_neg_sq_le hc_g (d + 8)
  let C14 : ℝ := C_biv * max 1 (C_cnt ^ 2)
  let C_dec : ℝ := C14 * (1 + 512 * C_cut * (1 + 16 * C_ep))
  have hC14_pos : 0 < C14 := mul_pos hC_biv_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  refine ⟨C_dec, by positivity, fun M pts hsep ρ S hSm zc T W M_g hT1 hW1 hMg hS_sub hcount g hg_cd hg_bd => ?_⟩
  have hT_pos : 0 < T := by linarith
  have hW_pos : 0 < W := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2T_ge : Real.log 2 ≤ Real.log (2 * T) := Real.log_le_log (by norm_num) (by linarith)
  have hlog2T_pos : 0 < Real.log (2 * T) := lt_of_lt_of_le hlog2_pos hlog2T_ge
  -- Helper wrappers for small-scale (`t ≤ W`) and large-scale (`W ≤ t`) bounds via `bivSignedOffDiag_bound_of_count`
  have hsmall : ∀ (t M_h : ℝ), 1 ≤ t → t ≤ W → 0 ≤ M_h →
      ∀ (h : Ed d → Ed d → ℝ), ContDiff ℝ 4 (Function.uncurry h) →
        (∀ x y, 4 * t < ‖x - y‖ → h x y = 0) →
        (∀ i ≤ 2, ∀ j ≤ 2, ∀ x y,
          ‖iteratedFDeriv ℝ i (fun x' => iteratedFDeriv ℝ j (h x') y) x‖ ≤ M_h * t ^ (-(i : ℤ) - (j : ℤ))) →
        |bivSignedOffDiag d M pts ρ S h| ≤
          C14 * (M_h * W ^ d * t ^ (d - 2) * (Real.log (2 * t)) ^ 2 + M_h * W ^ d) := fun t M_h ht1 htW hMh h hh_cd hh_supp hh_bd => by
    have ht_pos : 0 < t := by linarith
    have hlog_nn : 0 ≤ Real.log (2 * t) := Real.log_nonneg (by linarith)
    have hsupp' : ∀ x ∈ S, ∀ y ∈ S, (W < ‖x - zc‖ ∨ W < ‖y - zc‖ ∨ 4 * t < ‖x - y‖) → h x y = 0 := by
      intro x hx y hy hcase
      rcases hcase with hxW | hyW | hxy
      · exact False.elim (not_lt_of_ge (by simpa [Metric.mem_closedBall, dist_eq_norm] using hS_sub hx) hxW)
      · exact False.elim (not_lt_of_ge (by simpa [Metric.mem_closedBall, dist_eq_norm] using hS_sub hy) hyW)
      · exact hh_supp x y hxy
    have hb := hC_biv M pts hsep ρ S hSm zc t W M_h (C_cnt * Real.log (2 * t)) ht1 htW hMh (by positivity)
      (fun z0 B hz0 hB ψ hψ1 hψ2 hψ3 => by
        have h1 := hcount z0 t B ht1 htW hz0 hB ψ hψ1 hψ2 hψ3
        exact h1.trans_eq (by ring))
      h hh_cd hsupp' hh_bd
    have halg : (W / t) ^ d * M_h * t ^ (2 * d - 2) * (C_cnt * Real.log (2 * t)) ^ 2 + M_h * W ^ d =
        C_cnt ^ 2 * (M_h * W ^ d * t ^ (d - 2) * (Real.log (2 * t)) ^ 2) + M_h * W ^ d := by
      rw [div_pow, mul_pow, show 2 * d - 2 = d + (d - 2) by omega, pow_add]; field_simp [ht_pos.ne']
    rw [halg] at hb
    refine hb.trans ?_
    have h1 : C_cnt ^ 2 * (M_h * W ^ d * t ^ (d - 2) * (Real.log (2 * t)) ^ 2) + M_h * W ^ d ≤
        max 1 (C_cnt ^ 2) * (M_h * W ^ d * t ^ (d - 2) * (Real.log (2 * t)) ^ 2 + M_h * W ^ d) := by
      have ha : C_cnt ^ 2 ≤ max 1 (C_cnt ^ 2) := le_max_right _ _
      have hb1 : 1 ≤ max 1 (C_cnt ^ 2) := le_max_left _ _
      nlinarith [show 0 ≤ M_h * W ^ d * t ^ (d - 2) * (Real.log (2 * t)) ^ 2 by positivity,
        show 0 ≤ M_h * W ^ d by positivity]
    calc C_biv * _ ≤ C_biv * (max 1 (C_cnt ^ 2) * _) := mul_le_mul_of_nonneg_left h1 hC_biv_pos.le
      _ = C14 * _ := by dsimp [C14]; ring
  have hlarge : ∀ (t M_h : ℝ), W ≤ t → 0 ≤ M_h →
      ∀ (h : Ed d → Ed d → ℝ), ContDiff ℝ 4 (Function.uncurry h) →
        (∀ i ≤ 2, ∀ j ≤ 2, ∀ x y,
          ‖iteratedFDeriv ℝ i (fun x' => iteratedFDeriv ℝ j (h x') y) x‖ ≤ M_h * t ^ (-(i : ℤ) - (j : ℤ))) →
        |bivSignedOffDiag d M pts ρ S h| ≤
          C14 * (M_h * W ^ (2 * d - 2) * (Real.log (2 * W)) ^ 2 + M_h * W ^ d) := fun t M_h hWt hMh h hh_cd hh_bd => by
    have hlog_nn : 0 ≤ Real.log (2 * W) := Real.log_nonneg (by linarith)
    have hsupp' : ∀ x ∈ S, ∀ y ∈ S, (W < ‖x - zc‖ ∨ W < ‖y - zc‖ ∨ 4 * W < ‖x - y‖) → h x y = 0 := by
      intro x hx y hy hcase
      have hx' : ‖x - zc‖ ≤ W := by simpa [Metric.mem_closedBall, dist_eq_norm] using hS_sub hx
      have hy' : ‖y - zc‖ ≤ W := by simpa [Metric.mem_closedBall, dist_eq_norm] using hS_sub hy
      rcases hcase with hxW | hyW | hxy
      · exact False.elim (not_lt_of_ge hx' hxW)
      · exact False.elim (not_lt_of_ge hy' hyW)
      · have htri : ‖x - y‖ ≤ ‖x - zc‖ + ‖y - zc‖ := by
          rw [show x - y = (x - zc) - (y - zc) by abel]; exact norm_sub_le _ _
        linarith
    have hh_bdW : ∀ i ≤ 2, ∀ j ≤ 2, ∀ x y,
        ‖iteratedFDeriv ℝ i (fun x' => iteratedFDeriv ℝ j (h x') y) x‖ ≤ M_h * W ^ (-(i : ℤ) - (j : ℤ)) := fun i hi j hj x y => by
      refine (hh_bd i hi j hj x y).trans (mul_le_mul_of_nonneg_left ?_ hMh)
      have heq : -(i : ℤ) - (j : ℤ) = -((i + j : ℕ) : ℤ) := by push_cast; ring
      rw [heq, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
      exact inv_anti₀ (pow_pos hW_pos _) (pow_le_pow_left₀ hW_pos.le hWt _)
    have hb := hC_biv M pts hsep ρ S hSm zc W W M_h (C_cnt * Real.log (2 * W)) hW1 le_rfl hMh (by positivity)
      (fun z0 B hz0 hB ψ hψ1 hψ2 hψ3 => (hcount z0 W B hW1 le_rfl hz0 hB ψ hψ1 hψ2 hψ3).trans_eq (by ring))
      h hh_cd hsupp' hh_bdW
    rw [div_self hW_pos.ne', one_pow, one_mul, mul_pow] at hb
    refine hb.trans ?_
    have h1 : M_h * W ^ (2 * d - 2) * (C_cnt ^ 2 * (Real.log (2 * W)) ^ 2) + M_h * W ^ d ≤
        max 1 (C_cnt ^ 2) * (M_h * W ^ (2 * d - 2) * (Real.log (2 * W)) ^ 2 + M_h * W ^ d) := by
      have ha : C_cnt ^ 2 ≤ max 1 (C_cnt ^ 2) := le_max_right _ _
      have hb1 : 1 ≤ max 1 (C_cnt ^ 2) := le_max_left _ _
      nlinarith [show 0 ≤ M_h * W ^ (2 * d - 2) * (Real.log (2 * W)) ^ 2 by positivity,
        show 0 ≤ M_h * W ^ d by positivity]
    calc C_biv * _ ≤ C_biv * (max 1 (C_cnt ^ 2) * _) := mul_le_mul_of_nonneg_left h1 hC_biv_pos.le
      _ = C14 * _ := by dsimp [C14]; ring
  rcases le_or_gt W T with hWT | hTW
  · have hmix : ∀ i ≤ 2, ∀ j ≤ 2, ∀ x y,
        ‖iteratedFDeriv ℝ i (fun x' => iteratedFDeriv ℝ j (g x') y) x‖ ≤ M_g * T ^ (-(i : ℤ) - (j : ℤ)) :=
      fun i hi j hj x y => (norm_mixed_le_norm_uncurry hg_cd hi hj x y).trans (by
        have h1 := hg_bd (i + j) (by omega) x y
        have hexp : Real.exp (-(‖x - y‖ ^ 2) / (c_g * T ^ 2)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
        have hpow : T ^ (-((i + j : ℕ) : ℤ)) = T ^ (-(i : ℤ) - (j : ℤ)) := by congr 1; push_cast; ring
        rw [hpow] at h1
        exact h1.trans ((mul_le_mul_of_nonneg_left hexp (by positivity)).trans (mul_one _).le))
    have hbd := hlarge T M_g hWT hMg g hg_cd hmix
    have hW_pow : W ^ (2 * d - 2) ≤ W ^ d * T ^ (d - 2) := by
      rw [show 2 * d - 2 = d + (d - 2) by omega, pow_add]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hW_pos.le hWT (d - 2)) (pow_nonneg hW_pos.le d)
    have hlog_sq : (Real.log (2 * W)) ^ 2 ≤ (Real.log (2 * T)) ^ 2 :=
      sq_le_sq' (by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * W)]) (Real.log_le_log (by linarith) (by linarith))
    have hC_le : C14 ≤ C_dec := by
      dsimp [C_dec]; exact le_mul_of_one_le_right hC14_pos.le (by linarith [show 0 ≤ 512 * C_cut * (1 + 16 * C_ep) by positivity])
    have hmain : M_g * W ^ (2 * d - 2) * (Real.log (2 * W)) ^ 2 + M_g * W ^ d ≤
        M_g * W ^ d * T ^ (d - 2) * (Real.log (2 * T)) ^ 2 + M_g * W ^ d := by
      have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hW_pow hMg) hlog_sq (sq_nonneg _) (by positivity)
      linarith
    exact hbd.trans (mul_le_mul hC_le hmain (by positivity) (by positivity))
  · -- Case 2: `T < W`, dyadic annulus partition using `radCut_core_mixed_bound` & `radCut_annulus_mixed_bound`!
    let K_max : ℕ := Nat.clog 2 (Nat.ceil (2 * W / T) + 1) + 1
    have hK_cov : 2 * W ≤ (2 : ℝ) ^ K_max * T := by
      have h1 : ((Nat.ceil (2 * W / T) + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 (Nat.ceil (2 * W / T) + 1) := by
        exact_mod_cast Nat.le_pow_clog (by norm_num) _
      have hceil : 2 * W / T ≤ (Nat.ceil (2 * W / T) : ℝ) := Nat.le_ceil _
      have hpow : (2 : ℝ) ^ Nat.clog 2 (Nat.ceil (2 * W / T) + 1) ≤ (2 : ℝ) ^ K_max :=
        pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)
      push_cast at h1; exact (div_le_iff₀ hT_pos).mp (by linarith)
    let g0 : Ed d → Ed d → ℝ := fun x y => g x y * radCutEd (2 * T) (x - y)
    let gm : ℕ → Ed d → Ed d → ℝ := fun m x y =>
      g x y * (radCutEd ((2 : ℝ) ^ (m + 2) * T) (x - y) - radCutEd ((2 : ℝ) ^ (m + 1) * T) (x - y))
    have hcore := radCut_core_mixed_bound hC_cut_pos hc_g hT_pos hMg hC_cut hg_cd hg_bd
    have hann := fun m => radCut_annulus_mixed_bound hC_cut_pos hc_g hT_pos hMg hC_cut hg_cd hg_bd m
    have hsum_eq : ∀ x ∈ S, ∀ y ∈ S, g x y = g0 x y + ∑ m ∈ Finset.range K_max, gm m x y := fun x hx y hy => by
      have htele : (radCutEd (2 * T) (x - y) +
          ∑ m ∈ Finset.range K_max,
            (radCutEd ((2 : ℝ) ^ (m + 2) * T) (x - y) - radCutEd ((2 : ℝ) ^ (m + 1) * T) (x - y))) =
          radCutEd ((2 : ℝ) ^ (K_max + 1) * T) (x - y) := by
        have h := Finset.sum_range_sub (fun m => radCutEd ((2 : ℝ) ^ (m + 1) * T) (x - y)) K_max
        have h0 : (2 : ℝ) ^ (0 + 1) * T = 2 * T := by ring
        rw [h, h0]; ring
      have hxy : ‖x - y‖ ≤ (2 : ℝ) ^ (K_max + 1) * T := by
        have hx' : ‖x - zc‖ ≤ W := by simpa [Metric.mem_closedBall, dist_eq_norm] using hS_sub hx
        have hy' : ‖y - zc‖ ≤ W := by simpa [Metric.mem_closedBall, dist_eq_norm] using hS_sub hy
        have htri : ‖x - y‖ ≤ ‖x - zc‖ + ‖y - zc‖ := by
          rw [show x - y = (x - zc) - (y - zc) by abel]; exact norm_sub_le _ _
        have hpow : (2 : ℝ) ^ K_max * T ≤ (2 : ℝ) ^ (K_max + 1) * T :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.le_succ K_max)) hT_pos.le
        linarith
      dsimp only [g0, gm]
      rw [← Finset.mul_sum, ← mul_add, htele, radCutEd_eq_one (by positivity) hxy, mul_one]
    have hcont_int : ∀ (f : Ed d → Ed d → ℝ), Continuous (Function.uncurry f) →
        (∀ x ∈ S, IntegrableOn (f x) S volume) ∧
        (∀ y ∈ S, IntegrableOn (fun x => f x y) S volume) ∧
        IntegrableOn (fun x => ∫ y in S, f x y) S volume := fun f hf => by
      have hfin : volume S < ⊤ :=
        lt_of_le_of_lt (measure_mono hS_sub)
          (lt_of_le_of_lt (volume_closedBall_ed_le d zc hW_pos.le) ENNReal.ofReal_lt_top)
      obtain ⟨B0, hB0⟩ := ((isCompact_closedBall zc W).prod (isCompact_closedBall zc W)).exists_bound_of_continuousOn hf.continuousOn
      have hy_i : ∀ x ∈ S, IntegrableOn (f x) S volume := fun x hx =>
        IntegrableOn.of_bound hfin (hf.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
          (max B0 0) (by filter_upwards [ae_restrict_mem hSm] with y hy
                         exact (hB0 (x, y) ⟨hS_sub hx, hS_sub hy⟩).trans (le_max_left _ _))
      have hx_i : ∀ y ∈ S, IntegrableOn (fun x => f x y) S volume := fun y hy =>
        IntegrableOn.of_bound hfin (hf.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
          (max B0 0) (by filter_upwards [ae_restrict_mem hSm] with x hx
                         exact (hB0 (x, y) ⟨hS_sub hx, hS_sub hy⟩).trans (le_max_left _ _))
      have hprod_i : IntegrableOn (Function.uncurry f) (S ×ˢ S) (volume.prod volume) :=
        IntegrableOn.of_bound (by rw [Measure.prod_prod]; exact ENNReal.mul_lt_top hfin hfin)
          hf.aestronglyMeasurable (max B0 0)
          (by filter_upwards [ae_restrict_mem (hSm.prod hSm)] with p hp
              exact (hB0 p ⟨hS_sub hp.1, hS_sub hp.2⟩).trans (le_max_left _ _))
      have hd_i : IntegrableOn (fun x => ∫ y in S, f x y) S volume := by
        rw [IntegrableOn, ← Measure.prod_restrict] at hprod_i; exact hprod_i.integral_prod_left
      exact ⟨hy_i, hx_i, hd_i⟩
    have hinj : ∀ p q : Fin M, pts p ∈ S → pts q ∈ S → p ≠ q → pts p ≠ pts q := fun p q _ _ hpq h => by
      have h1 := hsep p q hpq; rw [h, sub_self, norm_zero] at h1; linarith
    have hbiv_split : bivSignedOffDiag d M pts ρ S g =
        bivSignedOffDiag d M pts ρ S g0 + ∑ m ∈ Finset.range K_max, bivSignedOffDiag d M pts ρ S (gm m) := by
      have hc0 := hcont_int g0 hcore.1.continuous
      have hcm := fun m => hcont_int (gm m) (hann m).1.continuous
      have hsum_c := hcont_int (fun x y => ∑ m ∈ Finset.range K_max, gm m x y)
        (continuous_finset_sum_aux (fun m => (hann m).1.continuous) (Finset.range K_max))
      rw [bivSignedOffDiag_congr (by omega) hSm (fun x hx y hy _ => hsum_eq x hx y hy) hinj,
        bivSignedOffDiag_add hc0.1 hsum_c.1 hc0.2.1 hsum_c.2.1 hc0.2.2 hsum_c.2.2 hSm,
        bivSignedOffDiag_finset_sum (Finset.range K_max) gm hSm
          (fun m _ => (hcm m).1) (fun m _ => (hcm m).2.1) (fun m _ => (hcm m).2.2)]
    have hg0_bd : |bivSignedOffDiag d M pts ρ S g0| ≤
        C14 * (256 * C_cut) * (M_g * W ^ d * T ^ (d - 2) * (Real.log (2 * T)) ^ 2 + M_g * W ^ d) := by
      have hb0 := hsmall T (256 * C_cut * M_g) hT1 hTW.le (by positivity) g0 hcore.1 hcore.2.1 hcore.2.2
      exact hb0.trans_eq (by ring)
    have hgm_bd : ∀ m : ℕ, |bivSignedOffDiag d M pts ρ S (gm m)| ≤
        C14 * (512 * C_cut * C_ep * (2 : ℝ) ^ (-(m : ℤ))) *
          (M_g * W ^ d * T ^ (d - 2) * (Real.log (2 * T)) ^ 2 + M_g * W ^ d) := fun m => by
      let tm : ℝ := (2 : ℝ) ^ (m + 1) * T
      let αm : ℝ := Real.exp (-((2 : ℝ) ^ (m + 1)) ^ 2 / c_g)
      let Mg_m : ℝ := 512 * C_cut * M_g * ((2 : ℝ) ^ (m + 1)) ^ 4 * αm
      have htm_pos : 0 < tm := by positivity
      have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ (m + 1) := by positivity
      have h2m_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := one_le_pow₀ (by norm_num)
      have htm1 : 1 ≤ tm := by nlinarith
      have hraw : |bivSignedOffDiag d M pts ρ S (gm m)| ≤
          C14 * (Mg_m * W ^ d * tm ^ (d - 2) * (Real.log (2 * tm)) ^ 2 + Mg_m * W ^ d) := by
        rcases le_or_gt tm W with htmW | hWtm
        · exact hsmall tm Mg_m htm1 htmW (by positivity) (gm m) (hann m).1
            (fun x y hxy => (hann m).2.1 x y (Or.inr hxy)) (hann m).2.2
        · have hb := hlarge tm Mg_m hWtm.le (by positivity) (gm m) (hann m).1 (hann m).2.2
          have hW_pow : W ^ (2 * d - 2) ≤ W ^ d * tm ^ (d - 2) := by
            rw [show 2 * d - 2 = d + (d - 2) by omega, pow_add]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hW_pos.le hWtm.le (d - 2)) (pow_nonneg hW_pos.le d)
          have hlog_sq : (Real.log (2 * W)) ^ 2 ≤ (Real.log (2 * tm)) ^ 2 :=
            sq_le_sq' (by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * W),
              Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * tm)]) (Real.log_le_log (by linarith) (by linarith))
          have hmain : Mg_m * W ^ (2 * d - 2) * (Real.log (2 * W)) ^ 2 + Mg_m * W ^ d ≤
              Mg_m * W ^ d * tm ^ (d - 2) * (Real.log (2 * tm)) ^ 2 + Mg_m * W ^ d := by
            have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hW_pow (by positivity : 0 ≤ Mg_m)) hlog_sq
              (sq_nonneg _) (by positivity)
            linarith
          exact hb.trans (mul_le_mul_of_nonneg_left hmain hC14_pos.le)
      have hlog_m : Real.log (2 * tm) ≤ (2 : ℝ) ^ (m + 1) * Real.log (2 * T) := by
        have h1 : Real.log (2 * tm) = Real.log ((2 : ℝ) ^ (m + 1)) + Real.log (2 * T) := by
          dsimp [tm]; rw [show 2 * ((2 : ℝ) ^ (m + 1) * T) = (2 : ℝ) ^ (m + 1) * (2 * T) by ring,
            Real.log_mul h2m_pos.ne' (by linarith)]
        have h2 : Real.log ((2 : ℝ) ^ (m + 1)) = ((m + 1 : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 (m + 1)
        have hm_nat_all : ∀ n : ℕ, n + 2 ≤ 2 ^ (n + 1) := by
          intro n
          induction n with
          | zero => norm_num
          | succ k ih =>
            have h1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
            calc (k + 1) + 2 = (k + 2) + 1 := by omega
              _ ≤ 2 ^ (k + 1) + 2 ^ (k + 1) := Nat.add_le_add ih h1
              _ = 2 ^ (k + 2) := by rw [pow_succ 2 (k + 1)]; omega
        have hm_nat : m + 2 ≤ 2 ^ (m + 1) := hm_nat_all m
        have hm_le : ((m + 1 : ℕ) : ℝ) + 1 ≤ (2 : ℝ) ^ (m + 1) := by
          have : ((m + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by exact_mod_cast hm_nat
          push_cast at this ⊢; linarith
        have hlog_step : ((m + 1 : ℕ) : ℝ) * Real.log 2 + Real.log (2 * T) ≤
            (((m + 1 : ℕ) : ℝ) + 1) * Real.log (2 * T) := by
          nlinarith [mul_le_mul_of_nonneg_left hlog2T_ge (Nat.cast_nonneg (m + 1))]
        rw [h1, h2]; exact hlog_step.trans (mul_le_mul_of_nonneg_right hm_le hlog2T_pos.le)
      have habsorb : ((2 : ℝ) ^ (m + 1)) ^ (d + 7) * αm ≤ C_ep * (2 : ℝ) ^ (-(m : ℤ)) := by
        have h1 := hC_ep ((2 : ℝ) ^ (m + 1)) h2m_pos.le
        rw [show ((2 : ℝ) ^ (m + 1)) ^ (d + 8) = ((2 : ℝ) ^ (m + 1)) ^ (d + 7) * (2 : ℝ) ^ (m + 1) by rw [pow_succ]] at h1
        have h2m_inv : ((2 : ℝ) ^ (m + 1))⁻¹ ≤ (2 : ℝ) ^ (-(m : ℤ)) := by
          rw [zpow_neg, zpow_natCast]
          exact inv_anti₀ (pow_pos (by norm_num) m) (pow_le_pow_right₀ (by norm_num) (Nat.le_succ m))
        calc ((2 : ℝ) ^ (m + 1)) ^ (d + 7) * αm
            = (((2 : ℝ) ^ (m + 1)) ^ (d + 7) * (2 : ℝ) ^ (m + 1) * αm) * ((2 : ℝ) ^ (m + 1))⁻¹ := by
                field_simp [h2m_pos.ne']
          _ ≤ C_ep * (2 : ℝ) ^ (-(m : ℤ)) := mul_le_mul h1 h2m_inv (by positivity) hC_ep_pos.le
      have hterm1 : Mg_m * W ^ d * tm ^ (d - 2) * (Real.log (2 * tm)) ^ 2 ≤
          (512 * C_cut * C_ep * (2 : ℝ) ^ (-(m : ℤ))) * (M_g * W ^ d * T ^ (d - 2) * (Real.log (2 * T)) ^ 2) := by
        have hlog_sq : (Real.log (2 * tm)) ^ 2 ≤ ((2 : ℝ) ^ (m + 1)) ^ 2 * (Real.log (2 * T)) ^ 2 := by
          rw [← mul_pow]; exact sq_le_sq' (by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * tm)]) hlog_m
        have hpow_le : ((2 : ℝ) ^ (m + 1)) ^ 4 * ((2 : ℝ) ^ (m + 1)) ^ (d - 2) * ((2 : ℝ) ^ (m + 1)) ^ 2 ≤
            ((2 : ℝ) ^ (m + 1)) ^ (d + 7) := by
          rw [← pow_add, ← pow_add]; exact pow_le_pow_right₀ h2m_ge1 (by omega)
        calc Mg_m * W ^ d * tm ^ (d - 2) * (Real.log (2 * tm)) ^ 2
            ≤ (512 * C_cut * M_g * ((2 : ℝ) ^ (m + 1)) ^ 4 * αm) * W ^ d *
                (((2 : ℝ) ^ (m + 1)) ^ (d - 2) * T ^ (d - 2)) *
                (((2 : ℝ) ^ (m + 1)) ^ 2 * (Real.log (2 * T)) ^ 2) := by
              rw [show tm ^ (d - 2) = ((2 : ℝ) ^ (m + 1)) ^ (d - 2) * T ^ (d - 2) from mul_pow _ _ _]
              exact mul_le_mul_of_nonneg_left hlog_sq (by positivity)
          _ = 512 * C_cut * (((2 : ℝ) ^ (m + 1)) ^ 4 * ((2 : ℝ) ^ (m + 1)) ^ (d - 2) *
                ((2 : ℝ) ^ (m + 1)) ^ 2 * αm) * (M_g * W ^ d * T ^ (d - 2) * (Real.log (2 * T)) ^ 2) := by ring
          _ ≤ 512 * C_cut * (((2 : ℝ) ^ (m + 1)) ^ (d + 7) * αm) *
                (M_g * W ^ d * T ^ (d - 2) * (Real.log (2 * T)) ^ 2) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le) (by positivity)) (by positivity)
          _ ≤ 512 * C_cut * (C_ep * (2 : ℝ) ^ (-(m : ℤ))) *
                (M_g * W ^ d * T ^ (d - 2) * (Real.log (2 * T)) ^ 2) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left habsorb (by positivity)) (by positivity)
          _ = (512 * C_cut * C_ep * (2 : ℝ) ^ (-(m : ℤ))) *
                (M_g * W ^ d * T ^ (d - 2) * (Real.log (2 * T)) ^ 2) := by ring
      have hterm2 : Mg_m * W ^ d ≤ (512 * C_cut * C_ep * (2 : ℝ) ^ (-(m : ℤ))) * (M_g * W ^ d) := by
        have hpow_le : ((2 : ℝ) ^ (m + 1)) ^ 4 ≤ ((2 : ℝ) ^ (m + 1)) ^ (d + 7) :=
          pow_le_pow_right₀ h2m_ge1 (by omega)
        calc Mg_m * W ^ d
            = 512 * C_cut * (((2 : ℝ) ^ (m + 1)) ^ 4 * αm) * (M_g * W ^ d) := by dsimp [Mg_m]; ring
          _ ≤ 512 * C_cut * (((2 : ℝ) ^ (m + 1)) ^ (d + 7) * αm) * (M_g * W ^ d) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le) (by positivity)) (by positivity)
          _ ≤ 512 * C_cut * (C_ep * (2 : ℝ) ^ (-(m : ℤ))) * (M_g * W ^ d) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left habsorb (by positivity)) (by positivity)
          _ = (512 * C_cut * C_ep * (2 : ℝ) ^ (-(m : ℤ))) * (M_g * W ^ d) := by ring
      refine hraw.trans ?_
      have hadd := add_le_add hterm1 hterm2
      calc C14 * (Mg_m * W ^ d * tm ^ (d - 2) * (Real.log (2 * tm)) ^ 2 + Mg_m * W ^ d)
          ≤ C14 * ((512 * C_cut * C_ep * (2 : ℝ) ^ (-(m : ℤ))) *
              (M_g * W ^ d * T ^ (d - 2) * (Real.log (2 * T)) ^ 2) +
              (512 * C_cut * C_ep * (2 : ℝ) ^ (-(m : ℤ))) * (M_g * W ^ d)) :=
            mul_le_mul_of_nonneg_left hadd hC14_pos.le
        _ = C14 * (512 * C_cut * C_ep * (2 : ℝ) ^ (-(m : ℤ))) *
              (M_g * W ^ d * T ^ (d - 2) * (Real.log (2 * T)) ^ 2 + M_g * W ^ d) := by ring
    have hgeom : ∑ m ∈ Finset.range K_max, (2 : ℝ) ^ (-(m : ℤ)) ≤ 2 := by
      have hrew : ∀ m : ℕ, (2 : ℝ) ^ (-(m : ℤ)) = ((1 / 2 : ℝ)) ^ m := fun m => by
        rw [zpow_neg, zpow_natCast, one_div, inv_pow]
      simp_rw [hrew]; rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
      have hdiv : ((1 / 2 : ℝ) ^ K_max - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2 : ℝ) ^ K_max) := by ring
      rw [hdiv]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) K_max]
    have hsum_gm : |∑ m ∈ Finset.range K_max, bivSignedOffDiag d M pts ρ S (gm m)| ≤
        C14 * (1024 * C_cut * C_ep) *
          (M_g * W ^ d * T ^ (d - 2) * (Real.log (2 * T)) ^ 2 + M_g * W ^ d) := by
      calc |∑ m ∈ Finset.range K_max, bivSignedOffDiag d M pts ρ S (gm m)|
          ≤ ∑ m ∈ Finset.range K_max, |bivSignedOffDiag d M pts ρ S (gm m)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ m ∈ Finset.range K_max,
              C14 * (512 * C_cut * C_ep * (2 : ℝ) ^ (-(m : ℤ))) *
                (M_g * W ^ d * T ^ (d - 2) * (Real.log (2 * T)) ^ 2 + M_g * W ^ d) :=
            Finset.sum_le_sum fun m _ => hgm_bd m
        _ = (∑ m ∈ Finset.range K_max, (2 : ℝ) ^ (-(m : ℤ))) *
              (C14 * (512 * C_cut * C_ep) *
                (M_g * W ^ d * T ^ (d - 2) * (Real.log (2 * T)) ^ 2 + M_g * W ^ d)) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ => by ring
        _ ≤ 2 * (C14 * (512 * C_cut * C_ep) *
              (M_g * W ^ d * T ^ (d - 2) * (Real.log (2 * T)) ^ 2 + M_g * W ^ d)) :=
            mul_le_mul_of_nonneg_right hgeom (by positivity)
        _ = C14 * (1024 * C_cut * C_ep) *
              (M_g * W ^ d * T ^ (d - 2) * (Real.log (2 * T)) ^ 2 + M_g * W ^ d) := by ring
    rw [hbiv_split]
    have htri := abs_add_le (bivSignedOffDiag d M pts ρ S g0)
      (∑ m ∈ Finset.range K_max, bivSignedOffDiag d M pts ρ S (gm m))
    have hC_le : C14 * (256 * C_cut + 1024 * C_cut * C_ep) ≤ C_dec := by
      dsimp [C_dec]; refine mul_le_mul_of_nonneg_left ?_ hC14_pos.le; nlinarith [hC_cut_pos, hC_ep_pos]
    calc |bivSignedOffDiag d M pts ρ S g0 + ∑ m ∈ Finset.range K_max, bivSignedOffDiag d M pts ρ S (gm m)|
        ≤ C14 * (256 * C_cut + 1024 * C_cut * C_ep) *
            (M_g * W ^ d * T ^ (d - 2) * (Real.log (2 * T)) ^ 2 + M_g * W ^ d) := by linarith
      _ ≤ C_dec * (M_g * W ^ d * T ^ (d - 2) * (Real.log (2 * T)) ^ 2 + M_g * W ^ d) :=
          mul_le_mul_of_nonneg_right hC_le (by positivity)

private lemma short_kernel_truncation_tail_term {d M : ℕ} (hd : 2 ≤ d)
    {c_sep C_cnt C_biv C_amp_tl : ℝ} (_hc_sep : 0 < c_sep) (hC_cnt : 0 < C_cnt)
    (hC_biv_pos : 0 < C_biv) (hC_amp_tl_pos : 0 < C_amp_tl)
    (pts : Fin M → Ed d) (hsep : ∀ p q : Fin M, p ≠ q → c_sep ≤ ‖pts p - pts q‖)
    (hC_biv : ∀ (M : ℕ) (pts : Fin M → Ed d),
      (∀ p q : Fin M, p ≠ q → c_sep ≤ ‖pts p - pts q‖) →
      ∀ (ρ : ℝ) (S : Set (Ed d)), MeasurableSet S →
      ∀ (zc : Ed d) (t W M_h K_c : ℝ),
        1 ≤ t → t ≤ W → 0 ≤ M_h → 0 ≤ K_c →
      (∀ (z0 : Ed d) (B : ℝ), ‖z0 - zc‖ ≤ W + t → 0 ≤ B →
        ∀ (ψ : Ed d → ℝ), ContDiff ℝ 2 ψ →
          (∀ x, t < ‖x - z0‖ → ψ x = 0) →
          (∀ k ≤ 2, ∀ x, ‖iteratedFDeriv ℝ k ψ x‖ ≤ B * t ^ (-(k : ℤ))) →
          |eucSigned d M pts ρ S ψ| ≤ K_c * B * t ^ (d - 1)) →
      ∀ (h : Ed d → Ed d → ℝ),
        ContDiff ℝ 4 (Function.uncurry h) →
        (∀ x ∈ S, ∀ y ∈ S, (W < ‖x - zc‖ ∨ W < ‖y - zc‖ ∨ 4 * t < ‖x - y‖) → h x y = 0) →
        (∀ i ≤ 2, ∀ j ≤ 2, ∀ x y,
          ‖iteratedFDeriv ℝ i (fun x' => iteratedFDeriv ℝ j (h x') y) x‖ ≤ M_h * t ^ (-(i : ℤ) - (j : ℤ))) →
        |bivSignedOffDiag d M pts ρ S h| ≤
          C_biv * ((W / t) ^ d * M_h * t ^ (2 * d - 2) * K_c ^ 2 + M_h * W ^ d))
    (ρ : ℝ) (z0 : Ed d) {W L : ℝ} (hL1 : 1 ≤ L) (hLW : L ≤ W)
    (hcount : ∀ (zc0 : Ed d) (t B : ℝ), 1 ≤ t → t ≤ (d : ℝ) * W →
      ‖zc0 - boxCenter d z0 W‖ ≤ (d : ℝ) * W + t → 0 ≤ B →
      ∀ (ψ : Ed d → ℝ), ContDiff ℝ 2 ψ →
        (∀ x, t < ‖x - zc0‖ → ψ x = 0) →
        (∀ k ≤ 2, ∀ x, ‖iteratedFDeriv ℝ k ψ x‖ ≤ B * t ^ (-(k : ℤ))) →
        |eucSigned d M pts ρ (boxSet d z0 W) ψ| ≤ C_cnt * B * t ^ (d - 1) * Real.log (2 * t))
    (tlKer : Ed d → Ed d → ℝ)
    (htl_cd : ContDiff ℝ 4 (Function.uncurry tlKer))
    (htl_mix : ∀ i ≤ 2, ∀ j ≤ 2, ∀ x y : Ed d,
      ‖iteratedFDeriv ℝ i (fun x' => iteratedFDeriv ℝ j (tlKer x') y) x‖ ≤
        (C_amp_tl * ((d : ℝ) * W) ^ (-((d : ℝ) - 1))) * ((d : ℝ) * W) ^ (-(i : ℤ) - (j : ℤ))) :
    let K_log : ℝ := 1 + Real.log (d : ℝ) / Real.log 2
    let C14l : ℝ := C_biv * max 1 (C_cnt ^ 2)
    |bivSignedOffDiag d M pts ρ (boxSet d z0 W) tlKer| ≤
      C14l * C_amp_tl * (d : ℝ) ^ (d - 1) * (K_log ^ 2 + 1 / (Real.log 2) ^ 2) *
        W ^ d * L⁻¹ * (Real.log (2 * W)) ^ 2 := by
  intro K_log C14l
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd_ge2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hW_pos : 0 < W := by linarith
  have hL_pos : 0 < L := by linarith
  have hdW_pos : 0 < (d : ℝ) * W := mul_pos hd_pos hW_pos
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2W_ge : Real.log 2 ≤ Real.log (2 * W) := Real.log_le_log (by norm_num) (by linarith)
  have hlog_dW : Real.log (2 * ((d : ℝ) * W)) ≤ K_log * Real.log (2 * W) := by
    rw [show 2 * ((d : ℝ) * W) = (d : ℝ) * (2 * W) by ring, Real.log_mul hd_pos.ne' (by positivity)]
    have hterm : Real.log (d : ℝ) ≤ (Real.log (d : ℝ) / Real.log 2) * Real.log (2 * W) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
      exact mul_le_mul_of_nonneg_left hlog2W_ge (Real.log_nonneg (by linarith))
    dsimp [K_log]; linarith
  have h1_le_log_sq : 1 ≤ (1 / (Real.log 2) ^ 2) * (Real.log (2 * W)) ^ 2 := by
    rw [one_div_mul_eq_div, one_le_div (sq_pos_of_pos hlog2_pos)]
    exact sq_le_sq' (by linarith) hlog2W_ge
  have hC14l_pos : 0 < C14l := mul_pos hC_biv_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  let D := boxSet d z0 W
  let zc := boxCenter d z0 W
  have hDm : MeasurableSet D := measurableSet_boxSet d z0 W
  have hD_sub : D ⊆ Metric.closedBall zc ((d : ℝ) * W) := boxSet_subset_closedBall d z0 hW_pos.le
  have hsupp_tl : ∀ x ∈ D, ∀ y ∈ D,
      ((d : ℝ) * W < ‖x - zc‖ ∨ (d : ℝ) * W < ‖y - zc‖ ∨ 4 * ((d : ℝ) * W) < ‖x - y‖) → tlKer x y = 0 := by
    intro x hx y hy hcase
    have hx' : ‖x - zc‖ ≤ (d : ℝ) * W := by simpa [Metric.mem_closedBall, dist_eq_norm] using hD_sub hx
    have hy' : ‖y - zc‖ ≤ (d : ℝ) * W := by simpa [Metric.mem_closedBall, dist_eq_norm] using hD_sub hy
    rcases hcase with h1 | h2 | h3
    · exact False.elim (not_lt_of_ge hx' h1)
    · exact False.elim (not_lt_of_ge hy' h2)
    · have htri : ‖x - y‖ ≤ ‖x - zc‖ + ‖y - zc‖ := by
        rw [show x - y = (x - zc) - (y - zc) by abel]; exact norm_sub_le _ _
      linarith
  have hb_raw := hC_biv M pts hsep ρ D hDm zc ((d : ℝ) * W) ((d : ℝ) * W)
    (C_amp_tl * ((d : ℝ) * W) ^ (-((d : ℝ) - 1))) (C_cnt * Real.log (2 * ((d : ℝ) * W)))
    (by nlinarith) le_rfl (by positivity) (mul_nonneg hC_cnt.le (Real.log_nonneg (by nlinarith)))
    (fun zc0 B hz0 hB ψ0 h1 h2 h3 => (hcount zc0 ((d : ℝ) * W) B (by nlinarith) le_rfl hz0 hB ψ0 h1 h2 h3).trans_eq (by ring))
    tlKer htl_cd hsupp_tl htl_mix
  rw [div_self hdW_pos.ne', one_pow, one_mul, mul_pow C_cnt (Real.log (2 * ((d : ℝ) * W))) 2] at hb_raw
  have hbiv : |bivSignedOffDiag d M pts ρ D tlKer| ≤
      C14l * (C_amp_tl * ((d : ℝ) * W) ^ (-((d : ℝ) - 1)) * ((d : ℝ) * W) ^ (2 * d - 2) *
          (Real.log (2 * ((d : ℝ) * W))) ^ 2 +
        C_amp_tl * ((d : ℝ) * W) ^ (-((d : ℝ) - 1)) * ((d : ℝ) * W) ^ d) := by
    refine hb_raw.trans ?_
    have h1 : C_amp_tl * ((d : ℝ) * W) ^ (-((d : ℝ) - 1)) * ((d : ℝ) * W) ^ (2 * d - 2) *
          (C_cnt ^ 2 * (Real.log (2 * ((d : ℝ) * W))) ^ 2) +
        C_amp_tl * ((d : ℝ) * W) ^ (-((d : ℝ) - 1)) * ((d : ℝ) * W) ^ d ≤
        max 1 (C_cnt ^ 2) *
          (C_amp_tl * ((d : ℝ) * W) ^ (-((d : ℝ) - 1)) * ((d : ℝ) * W) ^ (2 * d - 2) *
            (Real.log (2 * ((d : ℝ) * W))) ^ 2 +
          C_amp_tl * ((d : ℝ) * W) ^ (-((d : ℝ) - 1)) * ((d : ℝ) * W) ^ d) := by
      have ha : C_cnt ^ 2 ≤ max 1 (C_cnt ^ 2) := le_max_right _ _
      have hb1 : 1 ≤ max 1 (C_cnt ^ 2) := le_max_left _ _
      nlinarith [show 0 ≤ C_amp_tl * ((d : ℝ) * W) ^ (-((d : ℝ) - 1)) * ((d : ℝ) * W) ^ (2 * d - 2) *
          (Real.log (2 * ((d : ℝ) * W))) ^ 2 by positivity,
        show 0 ≤ C_amp_tl * ((d : ℝ) * W) ^ (-((d : ℝ) - 1)) * ((d : ℝ) * W) ^ d by positivity]
    exact (mul_le_mul_of_nonneg_left h1 hC_biv_pos.le).trans_eq (by dsimp [C14l]; ring)
  have hpow_alg1 : ((d : ℝ) * W) ^ (-((d : ℝ) - 1)) * ((d : ℝ) * W) ^ (2 * d - 2) = ((d : ℝ) * W) ^ (d - 1) := by
    rw [Real.rpow_neg hdW_pos.le, show ((d : ℝ) - 1) = ((d - 1 : ℕ) : ℝ) by
      rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one], Real.rpow_natCast,
      show 2 * d - 2 = (d - 1) + (d - 1) by omega, pow_add]
    field_simp [(pow_pos hdW_pos (d - 1)).ne']
  have hpow_alg2 : ((d : ℝ) * W) ^ (-((d : ℝ) - 1)) * ((d : ℝ) * W) ^ d = (d : ℝ) * W := by
    have hd_pow : ((d : ℝ) * W) ^ d = ((d : ℝ) * W) ^ (d - 1) * ((d : ℝ) * W) := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d)]
    rw [Real.rpow_neg hdW_pos.le, show ((d : ℝ) - 1) = ((d - 1 : ℕ) : ℝ) by
      rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one], Real.rpow_natCast, hd_pow]
    field_simp [(pow_pos hdW_pos (d - 1)).ne']
  have hW_rel : W ^ (d - 1) ≤ W ^ d * L⁻¹ := by
    have hWd : W ^ d = W ^ (d - 1) * W := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d)]
    rw [hWd, mul_assoc]
    exact le_mul_of_one_le_right (pow_nonneg hW_pos.le _) (by rw [← div_eq_mul_inv, one_le_div hL_pos]; exact hLW)
  have hdW_le_pow : (d : ℝ) * W ≤ ((d : ℝ) * W) ^ (d - 1) := le_self_pow₀ (by nlinarith) (by omega)
  have hlog_sq : (Real.log (2 * ((d : ℝ) * W))) ^ 2 ≤ K_log ^ 2 * (Real.log (2 * W)) ^ 2 := by
    rw [← mul_pow]; exact sq_le_sq' (by linarith [Real.log_nonneg (by nlinarith : (1 : ℝ) ≤ 2 * ((d : ℝ) * W))]) hlog_dW
  have hnn1 : 0 ≤ ((d : ℝ) * W) ^ (d - 1) := pow_nonneg hdW_pos.le (d - 1)
  have hnn2 : 0 ≤ C14l * C_amp_tl * (d : ℝ) ^ (d - 1) * (K_log ^ 2 + 1 / (Real.log 2) ^ 2) :=
    mul_nonneg (mul_nonneg (mul_nonneg hC14l_pos.le hC_amp_tl_pos.le) (pow_nonneg hd_pos.le (d - 1)))
      (add_nonneg (sq_nonneg _) (div_nonneg zero_le_one (sq_nonneg _)))
  calc |bivSignedOffDiag d M pts ρ D tlKer|
      ≤ C14l * C_amp_tl * ((((d : ℝ) * W) ^ (-((d : ℝ) - 1)) * ((d : ℝ) * W) ^ (2 * d - 2)) *
          (Real.log (2 * ((d : ℝ) * W))) ^ 2 + (((d : ℝ) * W) ^ (-((d : ℝ) - 1)) * ((d : ℝ) * W) ^ d)) := by
        exact hbiv.trans_eq (by ring)
    _ = C14l * C_amp_tl * (((d : ℝ) * W) ^ (d - 1) * (Real.log (2 * ((d : ℝ) * W))) ^ 2 + (d : ℝ) * W) := by
        rw [hpow_alg1, hpow_alg2]
    _ ≤ C14l * C_amp_tl * (((d : ℝ) * W) ^ (d - 1) * (K_log ^ 2 * (Real.log (2 * W)) ^ 2) +
          ((d : ℝ) * W) ^ (d - 1) * ((1 / (Real.log 2) ^ 2) * (Real.log (2 * W)) ^ 2)) :=
        mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hlog_sq hnn1)
          (hdW_le_pow.trans (le_mul_of_one_le_right hnn1 h1_le_log_sq))) (mul_nonneg hC14l_pos.le hC_amp_tl_pos.le)
    _ = C14l * C_amp_tl * (d : ℝ) ^ (d - 1) * (K_log ^ 2 + 1 / (Real.log 2) ^ 2) * W ^ (d - 1) * (Real.log (2 * W)) ^ 2 := by
        rw [mul_pow]; ring
    _ ≤ C14l * C_amp_tl * (d : ℝ) ^ (d - 1) * (K_log ^ 2 + 1 / (Real.log 2) ^ 2) * (W ^ d * L⁻¹) * (Real.log (2 * W)) ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW_rel hnn2) (sq_nonneg _)
    _ = C14l * C_amp_tl * (d : ℝ) ^ (d - 1) * (K_log ^ 2 + 1 / (Real.log 2) ^ 2) * W ^ d * L⁻¹ * (Real.log (2 * W)) ^ 2 := by ring

/-- **Eq. (15) for ANY separated configuration with a local smooth count bound on `boxSet d z0 W`**
(used directly for the shifted competitor `Z(v_sh)` in Section 13!). -/
theorem short_kernel_truncation_of_count (d : ℕ) (hd : 2 ≤ d)
    {c_sep C_cnt : ℝ} (hc_sep : 0 < c_sep) (hC_cnt : 0 < C_cnt) :
    ∃ C15' > 0, ∀ (U : E d ≃ₗᵢ[ℝ] E d) {R : ℝ}, 1 ≤ R →
      ∀ (M : ℕ) (pts : Fin M → Ed d),
        (∀ p q : Fin M, p ≠ q → c_sep ≤ ‖pts p - pts q‖) →
        ∀ (ρ : ℝ) (z0 : Ed d) {W L : ℝ},
          1 ≤ L → L ≤ W →
          ‖boxCenter d z0 W‖ + 4 * ((d : ℝ) * W) ≤ R / 4 →
          (∀ (zc0 : Ed d) (t B : ℝ), 1 ≤ t → t ≤ (d : ℝ) * W →
            ‖zc0 - boxCenter d z0 W‖ ≤ (d : ℝ) * W + t → 0 ≤ B →
            ∀ (ψ : Ed d → ℝ), ContDiff ℝ 2 ψ →
              (∀ x, t < ‖x - zc0‖ → ψ x = 0) →
              (∀ k ≤ 2, ∀ x, ‖iteratedFDeriv ℝ k ψ x‖ ≤ B * t ^ (-(k : ℤ))) →
              |eucSigned d M pts ρ (boxSet d z0 W) ψ| ≤ C_cnt * B * t ^ (d - 1) * Real.log (2 * t)) →
          |E_box_chord d hd U R M pts ρ (boxSet d z0 W) -
            E_box_short_chord d hd U R L M pts ρ (boxSet d z0 W)| ≤
            C15' * W ^ d * L⁻¹ * (Real.log (2 * W)) ^ 2 := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd_ge2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨C_dec, hC_dec_pos, hC_dec⟩ := biv_decay_kernel_bound_of_count d hd hc_sep hC_cnt (by norm_num : (0 : ℝ) < 32)
  obtain ⟨C_biv, hC_biv_pos, hC_biv⟩ := bivSignedOffDiag_bound_of_count d hd hc_sep
  obtain ⟨C_amp_sh, hC_amp_sh_pos, hC_amp_sh⟩ := short_kernel_shell_deriv_bound d hd
  obtain ⟨C_amp_tl, hC_amp_tl_pos, hC_amp_tl⟩ := short_kernel_tail_mix_bound d hd
  let C14l : ℝ := C_biv * max 1 (C_cnt ^ 2)
  have hC14l_pos : 0 < C14l := mul_pos hC_biv_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  let K_log : ℝ := 1 + Real.log (d : ℝ) / Real.log 2
  let C_box_log : ℝ := (d : ℝ) ^ d * (K_log ^ 2 + 1 / (Real.log 2) ^ 2)
  let C15' : ℝ := 2 * C_dec * C_amp_sh * C_box_log +
    C14l * C_amp_tl * (d : ℝ) ^ (d - 1) * (K_log ^ 2 + 1 / (Real.log 2) ^ 2)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hKlog_pos : 0 < K_log := by
    have : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by linarith)
    dsimp [K_log]; positivity
  refine ⟨C15', by positivity, fun U {R} hR1 M pts hsep ρ z0 {W L} hL1 hLW hbox_R hcount => ?_⟩
  have hR_pos : 0 < R := by linarith
  have hW_pos : 0 < W := by linarith
  have hL_pos : 0 < L := by linarith
  have hW1 : 1 ≤ W := by linarith
  set zc := boxCenter d z0 W
  set D := boxSet d z0 W
  have hDm : MeasurableSet D := measurableSet_boxSet d z0 W
  have hD_sub : D ⊆ Metric.closedBall zc ((d : ℝ) * W) := boxSet_subset_closedBall d z0 hW_pos.le
  have hlog_dW : Real.log (2 * ((d : ℝ) * W)) ≤ K_log * Real.log (2 * W) := by
    have hlog2W_ge : Real.log 2 ≤ Real.log (2 * W) := Real.log_le_log (by norm_num) (by linarith)
    rw [show 2 * ((d : ℝ) * W) = (d : ℝ) * (2 * W) by ring, Real.log_mul hd_pos.ne' (by linarith)]
    have hterm : Real.log (d : ℝ) ≤ (Real.log (d : ℝ) / Real.log 2) * Real.log (2 * W) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
      exact mul_le_mul_of_nonneg_left hlog2W_ge (Real.log_nonneg (by linarith))
    dsimp [K_log]; linarith
  have h1_le_log_sq : 1 ≤ (1 / (Real.log 2) ^ 2) * (Real.log (2 * W)) ^ 2 := by
    have hge : Real.log 2 ≤ Real.log (2 * W) := Real.log_le_log (by norm_num) (by linarith)
    have hsq : (Real.log 2) ^ 2 ≤ (Real.log (2 * W)) ^ 2 := sq_le_sq' (by linarith) hge
    rw [one_div, inv_mul_eq_div, one_le_div (sq_pos_of_pos hlog2_pos)]; exact hsq
  let J_max : ℕ := Nat.clog 2 (Nat.ceil ((d : ℝ) * W / L))
  have hJ_ge : (d : ℝ) * W ≤ (2 : ℝ) ^ J_max * L := by
    have h1 : (Nat.ceil ((d : ℝ) * W / L) : ℝ) ≤ (2 : ℝ) ^ J_max := by
      exact_mod_cast Nat.le_pow_clog (by norm_num) (Nat.ceil ((d : ℝ) * W / L))
    have h2 : (d : ℝ) * W / L ≤ (Nat.ceil ((d : ℝ) * W / L) : ℝ) := Nat.le_ceil _
    exact (div_le_iff₀ hL_pos).mp (h2.trans h1)
  have hJ_lt : ∀ j < J_max, (2 : ℝ) ^ j * L ≤ (d : ℝ) * W := fun j hj => by
    have hpos : 0 < J_max := by omega
    have hceil_lt : (Nat.ceil ((d : ℝ) * W / L) : ℝ) < (d : ℝ) * W / L + 1 := Nat.ceil_lt_add_one (by positivity)
    have hnat_le : 2 ^ j ≤ Nat.ceil ((d : ℝ) * W / L) - 1 := by
      have hle : 2 ^ j ≤ 2 ^ (J_max - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hlt : 2 ^ (J_max - 1) < Nat.ceil ((d : ℝ) * W / L) := by
        have hgt1 : 1 < Nat.ceil ((d : ℝ) * W / L) := by
          have : (1 : ℝ) < (d : ℝ) * W / L := by rw [one_lt_div hL_pos]; nlinarith [hd_ge2]
          exact Nat.lt_ceil.mpr (show ((1 : ℕ) : ℝ) < (d : ℝ) * W / L by simpa using this)
        exact Nat.pow_pred_clog_lt_self 2 hgt1
      omega
    have hlt_real : ((2 : ℝ) ^ j) ≤ (d : ℝ) * W / L := by
      have h1r : ((2 ^ j : ℕ) : ℝ) ≤ ((Nat.ceil ((d : ℝ) * W / L) - 1 : ℕ) : ℝ) := by exact_mod_cast hnat_le
      have hge1 : 1 ≤ Nat.ceil ((d : ℝ) * W / L) := by
        have : (0 : ℝ) < (d : ℝ) * W / L := by positivity
        exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr this).ne'
      rw [Nat.cast_sub hge1, Nat.cast_one] at h1r; push_cast at h1r; linarith
    exact (le_div_iff₀ hL_pos).mp hlt_real
  let ψ : Ed d → Ed d → ℝ := fun x y => radCutEd ((d : ℝ) * W) (x - zc) * radCutEd ((d : ℝ) * W) (y - zc)
  have hψ_cont : Continuous (Function.uncurry ψ) :=
    (((radCutEd_contDiff ((d : ℝ) * W)).continuous.comp (continuous_fst.sub continuous_const)).mul
      ((radCutEd_contDiff ((d : ℝ) * W)).continuous.comp (continuous_snd.sub continuous_const)))
  have hψ_one : ∀ x ∈ D, ∀ y ∈ D, ψ x y = 1 := fun x hx y hy => by
    have hx' : ‖x - zc‖ ≤ (d : ℝ) * W := by simpa [Metric.mem_closedBall, dist_eq_norm] using hD_sub hx
    have hy' : ‖y - zc‖ ≤ (d : ℝ) * W := by simpa [Metric.mem_closedBall, dist_eq_norm] using hD_sub hy
    dsimp [ψ]; rw [radCutEd_eq_one (by positivity) hx', radCutEd_eq_one (by positivity) hy', mul_one]
  let shKer : ℕ → Ed d → Ed d → ℝ := fun j x y =>
    shellKVec (d + 1) ((d : ℝ) - 1) ((2 * ((2 : ℝ) ^ j * L)) ^ (-2 : ℝ)) (((2 : ℝ) ^ j * L) ^ (-2 : ℝ))
      (eaMicroSmooth d hd U R x - eaMicroSmooth d hd U R y) * ψ x y
  let tlKer : Ed d → Ed d → ℝ := fun x y =>
    tailKVec (d + 1) ((d : ℝ) - 1) ((2 : ℝ) ^ J_max * L)
      (eaMicroSmooth d hd U R x - eaMicroSmooth d hd U R y) * ψ x y
  have hdiff_eq := short_kernel_box_decomp d hd U hR_pos M pts hc_sep hsep ρ z0 hW_pos hL_pos hbox_R J_max ψ hψ_one hψ_cont
  have hsh_bd : ∀ j ∈ Finset.range J_max,
      |bivSignedOffDiag d M pts ρ D (shKer j)| ≤
        C_dec * C_amp_sh * C_box_log * W ^ d * ((2 : ℝ) ^ j * L)⁻¹ * (Real.log (2 * W)) ^ 2 := fun j hj => by
    let Tj : ℝ := (2 : ℝ) ^ j * L
    have hTj_pos : 0 < Tj := by positivity
    have hTj1 : 1 ≤ Tj := by have : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num); nlinarith
    have hTj_dW : Tj ≤ (d : ℝ) * W := hJ_lt j (Finset.mem_range.mp hj)
    obtain ⟨hsh_cd_j, hsh_deriv⟩ := hC_amp_sh U hR1 zc hTj1 hTj_dW hbox_R
    have hbiv := hC_dec M pts hsep ρ D hDm zc Tj ((d : ℝ) * W) (C_amp_sh * Tj ^ (-((d : ℝ) - 1)))
      hTj1 (by nlinarith) (by positivity) hD_sub hcount (shKer j) hsh_cd_j hsh_deriv
    have hT_pow1 : Tj ^ (-((d : ℝ) - 1)) * Tj ^ (d - 2) = Tj⁻¹ := by
      rw [Real.rpow_neg hTj_pos.le, show ((d : ℝ) - 1) = ((d - 1 : ℕ) : ℝ) by
        rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one], Real.rpow_natCast,
        show d - 1 = (d - 2) + 1 by omega, pow_succ]
      field_simp [hTj_pos.ne']
    have hT_pow2 : Tj ^ (-((d : ℝ) - 1)) ≤ Tj⁻¹ := by
      rw [Real.rpow_neg hTj_pos.le, show ((d : ℝ) - 1) = ((d - 1 : ℕ) : ℝ) by
        rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one], Real.rpow_natCast]
      exact inv_anti₀ hTj_pos (le_self_pow₀ hTj1 (by omega))
    have hlog_Tj : (Real.log (2 * Tj)) ^ 2 ≤ K_log ^ 2 * (Real.log (2 * W)) ^ 2 := by
      have h1 : Real.log (2 * Tj) ≤ Real.log (2 * ((d : ℝ) * W)) := Real.log_le_log (by positivity) (by linarith)
      rw [← mul_pow]; exact sq_le_sq' (by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * Tj)]) (h1.trans hlog_dW)
    calc |bivSignedOffDiag d M pts ρ D (shKer j)|
        ≤ C_dec * ((C_amp_sh * Tj ^ (-((d : ℝ) - 1))) * ((d : ℝ) * W) ^ d * Tj ^ (d - 2) * (Real.log (2 * Tj)) ^ 2 +
            (C_amp_sh * Tj ^ (-((d : ℝ) - 1))) * ((d : ℝ) * W) ^ d) := hbiv
      _ = C_dec * C_amp_sh * (d : ℝ) ^ d * W ^ d *
            ((Tj ^ (-((d : ℝ) - 1)) * Tj ^ (d - 2)) * (Real.log (2 * Tj)) ^ 2 + Tj ^ (-((d : ℝ) - 1))) := by
          rw [mul_pow]; ring
      _ ≤ C_dec * C_amp_sh * (d : ℝ) ^ d * W ^ d *
            (Tj⁻¹ * (K_log ^ 2 * (Real.log (2 * W)) ^ 2) + Tj⁻¹ * ((1 / (Real.log 2) ^ 2) * (Real.log (2 * W)) ^ 2)) := by
          rw [hT_pow1]
          exact mul_le_mul_of_nonneg_left (add_le_add
            (mul_le_mul_of_nonneg_left hlog_Tj (inv_nonneg.mpr hTj_pos.le))
            (hT_pow2.trans (le_mul_of_one_le_right (inv_nonneg.mpr hTj_pos.le) h1_le_log_sq))) (by positivity)
      _ = C_dec * C_amp_sh * C_box_log * W ^ d * Tj⁻¹ * (Real.log (2 * W)) ^ 2 := by dsimp [C_box_log]; ring
  have htl_bd : |bivSignedOffDiag d M pts ρ D tlKer| ≤
      C14l * C_amp_tl * (d : ℝ) ^ (d - 1) * (K_log ^ 2 + 1 / (Real.log 2) ^ 2) *
        W ^ d * L⁻¹ * (Real.log (2 * W)) ^ 2 := by
    obtain ⟨htl_cd, htl_mix⟩ := hC_amp_tl U hR1 zc (by nlinarith) hJ_ge hbox_R
    exact short_kernel_truncation_tail_term hd hc_sep hC_cnt hC_biv_pos hC_amp_tl_pos
      pts hsep hC_biv ρ z0 hL1 hLW hcount tlKer htl_cd htl_mix
  have hgeom : ∑ j ∈ Finset.range J_max, ((2 : ℝ) ^ j * L)⁻¹ ≤ 2 * L⁻¹ := by
    have hrew : ∀ j : ℕ, ((2 : ℝ) ^ j * L)⁻¹ = L⁻¹ * ((1 / 2 : ℝ) ^ j) := fun j => by rw [mul_inv, one_div, inv_pow, mul_comm]
    simp_rw [hrew, ← Finset.mul_sum]
    rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
    have hdiv : ((1 / 2 : ℝ) ^ J_max - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2 : ℝ) ^ J_max) := by ring
    rw [hdiv]
    have hle : 2 * (1 - (1 / 2 : ℝ) ^ J_max) ≤ 2 := by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) J_max]
    calc L⁻¹ * (2 * (1 - (1 / 2 : ℝ) ^ J_max)) ≤ L⁻¹ * 2 := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hL_pos.le)
      _ = 2 * L⁻¹ := mul_comm _ _
  have hsum_sh : |∑ j ∈ Finset.range J_max, bivSignedOffDiag d M pts ρ D (shKer j)| ≤
      2 * C_dec * C_amp_sh * C_box_log * W ^ d * L⁻¹ * (Real.log (2 * W)) ^ 2 := by
    have hCbox_nn : 0 ≤ C_box_log :=
      mul_nonneg (pow_nonneg hd_pos.le d) (add_nonneg (sq_nonneg _) (div_nonneg zero_le_one (sq_nonneg _)))
    calc |∑ j ∈ Finset.range J_max, bivSignedOffDiag d M pts ρ D (shKer j)|
        ≤ ∑ j ∈ Finset.range J_max, |bivSignedOffDiag d M pts ρ D (shKer j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range J_max, C_dec * C_amp_sh * C_box_log * W ^ d * ((2 : ℝ) ^ j * L)⁻¹ * (Real.log (2 * W)) ^ 2 :=
          Finset.sum_le_sum hsh_bd
      _ = (C_dec * C_amp_sh * C_box_log * W ^ d * (Real.log (2 * W)) ^ 2) * ∑ j ∈ Finset.range J_max, ((2 : ℝ) ^ j * L)⁻¹ := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      _ ≤ (C_dec * C_amp_sh * C_box_log * W ^ d * (Real.log (2 * W)) ^ 2) * (2 * L⁻¹) :=
          mul_le_mul_of_nonneg_left hgeom
            (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC_dec_pos.le hC_amp_sh_pos.le) hCbox_nn)
              (pow_nonneg hW_pos.le d)) (sq_nonneg _))
      _ = 2 * C_dec * C_amp_sh * C_box_log * W ^ d * L⁻¹ * (Real.log (2 * W)) ^ 2 := by ring
  rw [hdiff_eq]
  have htri := abs_add_le (∑ j ∈ Finset.range J_max, bivSignedOffDiag d M pts ρ D (shKer j))
    (bivSignedOffDiag d M pts ρ D tlKer)
  calc |∑ j ∈ Finset.range J_max, bivSignedOffDiag d M pts ρ D (shKer j) + bivSignedOffDiag d M pts ρ D tlKer|
      ≤ 2 * C_dec * C_amp_sh * C_box_log * W ^ d * L⁻¹ * (Real.log (2 * W)) ^ 2 +
          C14l * C_amp_tl * (d : ℝ) ^ (d - 1) * (K_log ^ 2 + 1 / (Real.log 2) ^ 2) * W ^ d * L⁻¹ * (Real.log (2 * W)) ^ 2 := by
        linarith
    _ = C15' * W ^ d * L⁻¹ * (Real.log (2 * W)) ^ 2 := by dsimp [C15']; ring

end Conjectures.EdgePublic.GeoNewtonianCapEndpoint.CompetitorCount
