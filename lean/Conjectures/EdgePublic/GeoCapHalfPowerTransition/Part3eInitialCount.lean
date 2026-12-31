import Mathlib
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1aSphereArea
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1bStereoAndDiv
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part2aMinimizerAndEquidist
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part3aFracOp
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part3aRieszInv
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part3bStereoInvAndMeasure
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part3dSepAndInitialCount

open MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace NNReal ENNReal
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1aSphereArea
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1bStereoAndDiv
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part2aMinimizerAndEquidist
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part3bStereoInvAndMeasure
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part3dSepAndInitialCount

namespace Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part3eInitialCount

/-! ### 1. Global C-infinity Partition of Unity on the Unit Sphere -/

/-- Smooth ambient partition of unity on `S d` subordinate to caps of chordal radius `r₀ ≤ 1/4`. -/
theorem sphere_partition_of_unity {d : ℕ} (hd : 2 ≤ d) {r₀ : ℝ}
    (hr₀_pos : 0 < r₀) (hr₀_le : r₀ ≤ 1 / 4) (m : ℕ) :
    ∃ (P : Finset (S d)) (η : S d → Amb d → ℝ) (C_pou : ℝ),
      0 < C_pou ∧
      (∀ p ∈ P, ContDiff ℝ (⊤ : ℕ∞) (η p)) ∧
      (∀ p ∈ P, ∀ x : Amb d, 0 ≤ η p x ∧ η p x ≤ 1) ∧
      (∀ p ∈ P, ∀ x : Amb d, r₀ ≤ ‖x - (p : Amb d)‖ → η p x = 0) ∧
      (∀ y : S d, ∑ p ∈ P, η p (y : Amb d) = 1) ∧
      (∀ p ∈ P, ∀ j ≤ m, ∀ x : Amb d, ‖x‖ ≤ 2 → ‖iteratedFDeriv ℝ j (η p) x‖ ≤ C_pou) := by
  obtain ⟨P, _, _, hP_cov⟩ :=
    exists_maximal_net hd (Set.univ : Set (S d)) (by positivity : 0 < r₀ / 2) (by linarith)
  let b : S d → Amb d → ℝ := fun p x =>
    Real.smoothTransition ((r₀ ^ 2 - ‖x - (p : Amb d)‖ ^ 2) / (3 * r₀ ^ 2 / 4))
  have hb_cd : ∀ p : S d, ContDiff ℝ (⊤ : ℕ∞) (b p) := fun p => by
    have hnormsq : ContDiff ℝ (⊤ : ℕ∞) (fun x : Amb d => ‖x - (p : Amb d)‖ ^ 2) := by
      have : (fun x : Amb d => ‖x - (p : Amb d)‖ ^ 2) = fun x => ⟪x - (p : Amb d), x - (p : Amb d)⟫ := by
        ext x; exact (real_inner_self_eq_norm_sq _).symm
      rw [this]
      exact (contDiff_id.sub contDiff_const).inner ℝ (contDiff_id.sub contDiff_const)
    exact Real.smoothTransition.contDiff.comp ((contDiff_const.sub hnormsq).div_const _)
  have hb_nn : ∀ p x, 0 ≤ b p x := fun p x => Real.smoothTransition.nonneg _
  have hb_zero : ∀ (p : S d) (x : Amb d), r₀ ≤ ‖x - (p : Amb d)‖ → b p x = 0 := fun p x hx => by
    dsimp only [b]
    refine Real.smoothTransition.zero_of_nonpos ?_
    have hsq : r₀ ^ 2 ≤ ‖x - (p : Amb d)‖ ^ 2 := pow_le_pow_left₀ hr₀_pos.le hx 2
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  have hb_one : ∀ (p : S d) (x : Amb d), ‖x - (p : Amb d)‖ ≤ r₀ / 2 → b p x = 1 := fun p x hx => by
    dsimp only [b]
    refine Real.smoothTransition.one_of_one_le ?_
    have hsq : ‖x - (p : Amb d)‖ ^ 2 ≤ (r₀ / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx 2
    rw [one_le_div (by positivity)]
    nlinarith
  let D : Amb d → ℝ := fun x => (∑ p ∈ P, b p x) + (1 - ‖x‖ ^ 2) ^ 2
  have hD_cd : ContDiff ℝ (⊤ : ℕ∞) D := by
    have hsum : ContDiff ℝ (⊤ : ℕ∞) (fun x : Amb d => ∑ p ∈ P, b p x) :=
      ContDiff.sum fun p _ => hb_cd p
    have hnsq : ContDiff ℝ (⊤ : ℕ∞) (fun x : Amb d => ‖x‖ ^ 2) := by
      have : (fun x : Amb d => ‖x‖ ^ 2) = fun x => ⟪x, x⟫ := by
        ext x; exact (real_inner_self_eq_norm_sq _).symm
      rw [this]; exact contDiff_id.inner ℝ contDiff_id
    exact hsum.add ((contDiff_const.sub hnsq).pow 2)
  have hD_pos : ∀ x : Amb d, 0 < D x := fun x => by
    by_cases hnx : ‖x‖ = 1
    · let y : S d := ⟨x, by simp [hnx]⟩
      obtain ⟨p, hp, hdist⟩ := hP_cov y (Set.mem_univ y)
      have hb1 : b p x = 1 := hb_one p x (by simpa [y, Subtype.dist_eq, dist_eq_norm] using hdist.le)
      have hge1 : 1 ≤ ∑ q ∈ P, b q x := by
        rw [← hb1]; exact Finset.single_le_sum (fun q _ => hb_nn q x) hp
      have hsq_nn : 0 ≤ (1 - ‖x‖ ^ 2) ^ 2 := sq_nonneg _
      dsimp only [D]; linarith
    · have hne : 1 - ‖x‖ ^ 2 ≠ 0 := by
        intro heq
        have hsq : ‖x‖ ^ 2 = 1 := by linarith
        have h1 : ‖x‖ = 1 := by nlinarith [norm_nonneg x]
        exact hnx h1
      have hpos : 0 < (1 - ‖x‖ ^ 2) ^ 2 := sq_pos_of_ne_zero hne
      have hsum_nn : 0 ≤ ∑ q ∈ P, b q x := Finset.sum_nonneg fun q _ => hb_nn q x
      dsimp only [D]; linarith
  let η : S d → Amb d → ℝ := fun p x => b p x / D x
  have hη_cd : ∀ p ∈ P, ContDiff ℝ (⊤ : ℕ∞) (η p) := fun p _ =>
    (hb_cd p).div hD_cd fun x => (hD_pos x).ne'
  -- Uniform C^m bound over the compact ball ‖x‖ ≤ 2 and finite set P
  have hbd_each : ∀ p : S d, ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ x : Amb d, ‖x‖ ≤ 2 → ‖iteratedFDeriv ℝ j (η p) x‖ ≤ C := fun p j => by
    have hcd_p : ContDiff ℝ (⊤ : ℕ∞) (η p) := (hb_cd p).div hD_cd fun x => (hD_pos x).ne'
    have hcont : Continuous (fun x : Amb d => ‖iteratedFDeriv ℝ j (η p) x‖) :=
      (hcd_p.continuous_iteratedFDeriv (by simp)).norm
    obtain ⟨x₀, _, hx₀⟩ := (isCompact_closedBall (0 : Amb d) 2).exists_isMaxOn
      ⟨0, Metric.mem_closedBall_self (by norm_num)⟩ hcont.continuousOn
    refine ⟨‖iteratedFDeriv ℝ j (η p) x₀‖, norm_nonneg _, fun x hx => hx₀ ?_⟩
    simpa [Metric.mem_closedBall, dist_zero_right] using hx
  choose C_pj hC_pj_nn hC_pj using hbd_each
  let C_pou : ℝ := 1 + ∑ p ∈ P, ∑ j ∈ Finset.range (m + 1), C_pj p j
  have hCpou_pos : 0 < C_pou := by
    have hnn : 0 ≤ ∑ p ∈ P, ∑ j ∈ Finset.range (m + 1), C_pj p j :=
      Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun j _ => hC_pj_nn p j
    dsimp only [C_pou]; linarith
  refine ⟨P, η, C_pou, hCpou_pos, hη_cd, ?_, ?_, ?_, ?_⟩
  · intro p hp x
    refine ⟨div_nonneg (hb_nn p x) (hD_pos x).le, ?_⟩
    rw [div_le_one (hD_pos x)]
    have h1 : b p x ≤ ∑ q ∈ P, b q x := Finset.single_le_sum (fun q _ => hb_nn q x) hp
    dsimp only [D]; linarith [sq_nonneg (1 - ‖x‖ ^ 2)]
  · intro p _ x hx
    simp only [η, hb_zero p x hx, zero_div]
  · intro y
    have hy1 : ‖(y : Amb d)‖ = 1 := by simp
    have hDy : D (y : Amb d) = ∑ p ∈ P, b p (y : Amb d) := by
      dsimp only [D]; rw [hy1]; ring
    have hDy_ne : D (y : Amb d) ≠ 0 := (hD_pos (y : Amb d)).ne'
    simp only [η, ← Finset.sum_div, ← hDy]
    exact div_self hDy_ne
  · intro p hp j hj x hx
    have h1 : ‖iteratedFDeriv ℝ j (η p) x‖ ≤ C_pj p j := hC_pj p j x hx
    have h2 : C_pj p j ≤ ∑ i ∈ Finset.range (m + 1), C_pj p i :=
      Finset.single_le_sum (fun i _ => hC_pj_nn p i) (Finset.mem_range.mpr (by omega))
    have h3 : (∑ i ∈ Finset.range (m + 1), C_pj p i) ≤
        ∑ q ∈ P, ∑ i ∈ Finset.range (m + 1), C_pj q i :=
      Finset.single_le_sum (fun q _ => Finset.sum_nonneg fun i _ => hC_pj_nn q i) hp
    dsimp only [C_pou]; linarith

/-! ### 2. Stereographic Pullback Derivative Bounds and Support -/

/-- Derivative scaling of `v ↦ ψ (r • v)` for `r > 0`. -/
lemma norm_iteratedFDeriv_comp_smul_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {ψ : E → ℝ} (hψ : ContDiff ℝ (k : ℕ) ψ) {r : ℝ} (hr : 0 < r)
    {j : ℕ} (hj : j ≤ k) (v : E) :
    ‖iteratedFDeriv ℝ j (fun w : E => ψ (r • w)) v‖ ≤
      r ^ j * ‖iteratedFDeriv ℝ j ψ (r • v)‖ := by
  let L : E →L[ℝ] E := r • ContinuousLinearMap.id ℝ E
  have heq : (fun w : E => ψ (r • w)) = ψ ∘ L := by
    ext w; simp [L]
  rw [heq]
  have h1 := L.iteratedFDeriv_comp_right (f := ψ) (x := v) (hψ.of_le (by exact_mod_cast hj)) le_rfl
  rw [h1]
  have hcomp := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
    (iteratedFDeriv ℝ j ψ (L v)) (fun _ : Fin j => L)
  have hL_le : ‖L‖ ≤ r := by
    refine ContinuousLinearMap.opNorm_le_bound L hr.le fun w => ?_
    simp [L, norm_smul, abs_of_pos hr]
  have hprod : (∏ _ : Fin j, ‖L‖) ≤ r ^ j := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_pow_left₀ (norm_nonneg L) hL_le j
  calc ‖(iteratedFDeriv ℝ j ψ (L v)).compContinuousLinearMap fun _ => L‖
      ≤ ‖iteratedFDeriv ℝ j ψ (L v)‖ * ∏ _ : Fin j, ‖L‖ := hcomp
    _ ≤ ‖iteratedFDeriv ℝ j ψ (L v)‖ * r ^ j :=
        mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
    _ = r ^ j * ‖iteratedFDeriv ℝ j ψ (r • v)‖ := by simp [L, mul_comm]

/-- Stereographic pullback `φ(u) = (stereoWeight h u)^(-s) * ψ(stereo z U h u)` satisfies
compact support in `closedBall 0 (2 * T)` and scaled `C^k` derivative bounds `O(B * T^(-j))`. -/
theorem stereo_pullback_iteratedFDeriv_bounds {d : ℕ} (hd : 2 ≤ d) (s : ℝ) (k : ℕ) :
    ∃ C_pb : ℝ, 0 < C_pb ∧
      ∀ (z : S d) (U : Ed d →ₗᵢ[ℝ] Amb d), (∀ u, ⟪U u, (z : Amb d)⟫ = 0) →
        ∀ {h T B : ℝ}, 0 < h → 1 ≤ T → T * h ≤ 1 / 4 → 0 ≤ B →
        ∀ {ψ : Amb d → ℝ}, ContDiff ℝ (k : ℕ) ψ →
          (∀ y : S d, T * h < ‖(y : Amb d) - (z : Amb d)‖ → ψ (y : Amb d) = 0) →
          (∀ j ≤ k, ∀ x : Amb d, ‖x‖ ≤ 2 →
            ‖iteratedFDeriv ℝ j ψ x‖ ≤ B * (T * h) ^ (-(j : ℝ))) →
          let φ : Ed d → ℝ := fun u => (stereoWeight h u) ^ (-s) * ψ (stereo z U h u)
          ContDiff ℝ (k : ℕ) φ ∧
          tsupport φ ⊆ Metric.closedBall (0 : Ed d) (2 * T) ∧
          HasCompactSupport φ ∧
          (∀ j ≤ k, ∀ u : Ed d, ‖iteratedFDeriv ℝ j φ u‖ ≤ C_pb * B * T ^ (-(j : ℝ))) := by
  let _ := hd
  obtain ⟨C_st, hCst_pos, hst_der⟩ := stereo_iteratedFDeriv_bounds (d := d) k
  -- Smooth profile G(v) = (1 + ‖v‖^2 / 4)^(-s / 2) on Ed d, uniformly C^k on closedBall 0 1
  let G : Ed d → ℝ := fun v => (1 + ‖v‖ ^ 2 / 4) ^ (-s / 2)
  have hG_cd : ContDiff ℝ (⊤ : ℕ∞) G := by
    have hnsq : ContDiff ℝ (⊤ : ℕ∞) (fun v : Ed d => ‖v‖ ^ 2) := by
      have : (fun v : Ed d => ‖v‖ ^ 2) = fun v => ⟪v, v⟫ := by
        ext v; exact (real_inner_self_eq_norm_sq _).symm
      rw [this]; exact contDiff_id.inner ℝ contDiff_id
    have hbase : ContDiff ℝ (⊤ : ℕ∞) (fun v : Ed d => 1 + ‖v‖ ^ 2 / 4) :=
      contDiff_const.add (hnsq.div_const 4)
    exact hbase.rpow_const_of_ne fun v => (by positivity : (0 : ℝ) < 1 + ‖v‖ ^ 2 / 4).ne'
  have hG_bd_each : ∀ j : ℕ, ∃ Cj : ℝ, 0 ≤ Cj ∧
      ∀ v : Ed d, ‖v‖ ≤ 1 → ‖iteratedFDeriv ℝ j G v‖ ≤ Cj := fun j => by
    have hcont : Continuous (fun v : Ed d => ‖iteratedFDeriv ℝ j G v‖) :=
      (hG_cd.continuous_iteratedFDeriv (by simp)).norm
    obtain ⟨v₀, _, hv₀⟩ := (isCompact_closedBall (0 : Ed d) 1).exists_isMaxOn
      ⟨0, Metric.mem_closedBall_self zero_le_one⟩ hcont.continuousOn
    refine ⟨‖iteratedFDeriv ℝ j G v₀‖, norm_nonneg _, fun v hv => hv₀ ?_⟩
    simpa [Metric.mem_closedBall, dist_zero_right] using hv
  choose C_G hCG_nn hCG using hG_bd_each
  let M_G : ℝ := 1 + ∑ j ∈ Finset.range (k + 1), C_G j
  have hMG_pos : 0 < M_G := by
    have : 0 ≤ ∑ j ∈ Finset.range (k + 1), C_G j := Finset.sum_nonneg fun j _ => hCG_nn j
    dsimp only [M_G]; linarith
  let M_st : ℝ := max C_st 1
  have hMst_ge1 : 1 ≤ M_st := le_max_right _ _
  let C_pb : ℝ := (2 : ℝ) ^ k * ((k.factorial : ℝ) * M_G) * ((k.factorial : ℝ) * M_st ^ k)
  refine ⟨C_pb, by positivity, fun z U hU h T B hh hT hTh hB ψ hψ_cd hψ_supp hψ_der => ?_⟩
  dsimp only
  let φ : Ed d → ℝ := fun u => (stereoWeight h u) ^ (-s) * ψ (stereo z U h u)
  have hwt_eq_G : (fun u : Ed d => (stereoWeight h u) ^ (-s)) = fun u => G (h • u) := by
    ext u
    dsimp only [G, stereoWeight]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh, mul_pow, Real.sqrt_eq_rpow,
      ← Real.rpow_mul (by positivity)]
    congr 1; ring
  have hwt_cd : ContDiff ℝ (⊤ : ℕ∞) (fun u : Ed d => (stereoWeight h u) ^ (-s)) := by
    rw [hwt_eq_G]; exact hG_cd.comp (contDiff_id.const_smul h)
  have hφ_cd : ContDiff ℝ (k : ℕ) φ :=
    (hwt_cd.of_le (by simp)).mul (hψ_cd.comp ((stereo_contDiff z U h).of_le (by simp)))
  -- Support containment: ‖u‖ > 2 * T ⇒ ‖stereo z U h u - z‖ > T * h ⇒ ψ(stereo u) = 0
  have hφ_zero_out : ∀ u : Ed d, 2 * T < ‖u‖ → φ u = 0 := fun u hu => by
    have hdist : T * h < ‖stereo z U h u - (z : Amb d)‖ := by
      rw [← lt_div_iff₀ hh, stereo_dist_center z U hU hh u]
      have hbw_pos : 0 < stereoWeight h u := stereoWeight_pos h u
      rw [lt_div_iff₀ hbw_pos]
      have hsq : (T * stereoWeight h u) ^ 2 < ‖u‖ ^ 2 := by
        rw [mul_pow, stereoWeight_sq]
        have hT2 : (2 * T) ^ 2 < ‖u‖ ^ 2 := pow_lt_pow_left₀ hu (by positivity) (by norm_num)
        have hTh2 : T ^ 2 * h ^ 2 ≤ 1 / 16 := by
          have hsq' : (T * h) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hTh 2
          nlinarith
        have h1 : T ^ 2 * (1 + h ^ 2 * ‖u‖ ^ 2 / 4) = T ^ 2 + (T ^ 2 * h ^ 2 / 4) * ‖u‖ ^ 2 := by ring
        rw [h1]
        have h2 : (T ^ 2 * h ^ 2 / 4) * ‖u‖ ^ 2 ≤ (1 / 64) * ‖u‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
        nlinarith [sq_nonneg T]
      nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ T) hbw_pos.le, norm_nonneg u]
    have hψ0 : ψ (stereo z U h u) = 0 :=
      hψ_supp (stereoS z U hU h u) hdist
    simp only [φ, hψ0, mul_zero]
  have htsupp : tsupport φ ⊆ Metric.closedBall (0 : Ed d) (2 * T) :=
    closure_minimal (fun u hu => by
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra hgt; push Not at hgt
      exact hu (hφ_zero_out u hgt)) isClosed_closedBall
  have hcsupp : HasCompactSupport φ :=
    (isCompact_closedBall (0 : Ed d) (2 * T)).of_isClosed_subset isClosed_closure htsupp
  refine ⟨hφ_cd, htsupp, hcsupp, fun j hj u => ?_⟩
  by_cases hu_out : 2 * T < ‖u‖
  · have hopen : IsOpen {v : Ed d | 2 * T < ‖v‖} := isOpen_lt continuous_const continuous_norm
    have hev : φ =ᶠ[𝓝 u] fun _ => (0 : ℝ) := by
      filter_upwards [hopen.mem_nhds hu_out] with v hv
      exact hφ_zero_out v hv
    rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds]
    cases j with
    | zero => rw [norm_iteratedFDeriv_zero, norm_zero]; positivity
    | succ j' =>
      rw [congr_fun (iteratedFDeriv_const_of_ne (𝕜 := ℝ) (E := Ed d) (Nat.succ_ne_zero j') (0 : ℝ)) u,
        Pi.zero_apply, norm_zero]
      positivity
  · push Not at hu_out
    have hhu_le : h * ‖u‖ ≤ 1 / 2 := by nlinarith
    -- Step A: Derivative bound on w(u) = G(h • u)
    have hw_der : ∀ i ≤ j, ‖iteratedFDeriv ℝ i (fun v : Ed d => (stereoWeight h v) ^ (-s)) u‖ ≤
        ((k.factorial : ℝ) * M_G) * T ^ (-(i : ℝ)) := fun i hi => by
      rw [hwt_eq_G]
      have h1 := norm_iteratedFDeriv_comp_smul_le (hG_cd.of_le (by simp)) hh (show i ≤ k by omega) u
      have hhu1 : ‖h • u‖ ≤ 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh]; linarith
      have hG_i : ‖iteratedFDeriv ℝ i G (h • u)‖ ≤ M_G := by
        have ha : ‖iteratedFDeriv ℝ i G (h • u)‖ ≤ C_G i := hCG i (h • u) hhu1
        have hb : C_G i ≤ ∑ r ∈ Finset.range (k + 1), C_G r :=
          Finset.single_le_sum (fun r _ => hCG_nn r) (Finset.mem_range.mpr (by omega))
        dsimp only [M_G]; linarith
      have hh_le_Tinv : h ≤ T⁻¹ := by
        rw [inv_eq_one_div, le_div_iff₀ (by linarith : (0 : ℝ) < T)]
        linarith
      have hh_pow : h ^ i ≤ T ^ (-(i : ℝ)) := by
        rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← inv_pow]
        exact pow_le_pow_left₀ hh.le hh_le_Tinv i
      have hfac1 : (1 : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
      calc ‖iteratedFDeriv ℝ i (fun v => G (h • v)) u‖
          ≤ h ^ i * ‖iteratedFDeriv ℝ i G (h • u)‖ := h1
        _ ≤ T ^ (-(i : ℝ)) * M_G := mul_le_mul hh_pow hG_i (norm_nonneg _) (by positivity)
        _ = 1 * M_G * T ^ (-(i : ℝ)) := by ring
        _ ≤ (k.factorial : ℝ) * M_G * T ^ (-(i : ℝ)) := by gcongr
    -- Step B: Derivative bound on ψ ∘ stereo z U h via rescaling r = T * h
    let r : ℝ := T * h
    have hr_pos : 0 < r := by positivity
    let g : Amb d → ℝ := fun v => ψ (r • v)
    let f : Ed d → Amb d := fun v => r⁻¹ • stereo z U h v
    have hcomp_eq : (fun v : Ed d => ψ (stereo z U h v)) = g ∘ f := by
      ext v; dsimp only [g, f, Function.comp_apply]
      rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
    have hg_cd : ContDiff ℝ (k : ℕ) g := hψ_cd.comp (contDiff_id.const_smul r)
    have hf_cd : ContDiff ℝ (k : ℕ) f :=
      ((stereo_contDiff z U h).of_le (by simp)).const_smul r⁻¹
    have hψst_der : ∀ i ≤ j, ‖iteratedFDeriv ℝ i (fun v : Ed d => ψ (stereo z U h v)) u‖ ≤
        ((k.factorial : ℝ) * M_st ^ k) * B * T ^ (-(i : ℝ)) := fun i hi => by
      rw [hcomp_eq]
      have hg_bd : ∀ a ≤ i, ‖iteratedFDeriv ℝ a g (f u)‖ ≤ B := fun a ha => by
        have h1 := norm_iteratedFDeriv_comp_smul_le hψ_cd hr_pos (show a ≤ k by omega) (f u)
        have hrfu : r • f u = stereo z U h u := by
          dsimp only [f]; rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
        rw [hrfu] at h1
        have hnorm_st : ‖stereo z U h u‖ ≤ 2 := by
          rw [stereo_norm z U hU h u]; norm_num
        have h2 := hψ_der a (by omega) (stereo z U h u) hnorm_st
        calc ‖iteratedFDeriv ℝ a g (f u)‖
            ≤ r ^ a * (B * r ^ (-(a : ℝ))) :=
              h1.trans (mul_le_mul_of_nonneg_left h2 (pow_nonneg hr_pos.le a))
          _ = B * (r ^ (a : ℝ) * r ^ (-(a : ℝ))) := by rw [Real.rpow_natCast]; ring
          _ = B := by rw [← Real.rpow_add hr_pos, add_neg_cancel, Real.rpow_zero, mul_one]
      have hf_bd : ∀ a, 1 ≤ a → a ≤ i → ‖iteratedFDeriv ℝ a f u‖ ≤ (M_st * T⁻¹) ^ a := fun a ha1 hai => by
        have hf_eq : iteratedFDeriv ℝ a f u = r⁻¹ • iteratedFDeriv ℝ a (stereo z U h) u := by
          dsimp only [f]
          exact iteratedFDeriv_const_smul_apply' (((stereo_contDiff z U h).contDiffAt).of_le (by simp))
        rw [hf_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos)]
        have hst_a := hst_der z U h u a hh (by linarith) ha1 (by omega)
        have hh_le_Tinv : h ≤ T⁻¹ := by
          rw [inv_eq_one_div, le_div_iff₀ (by linarith : (0 : ℝ) < T)]
          linarith
        have hpow_split : r⁻¹ * h ^ a = T⁻¹ * h ^ (a - 1) := by
          dsimp only [r]
          have ha_eq : h ^ a = h * h ^ (a - 1) := by
            conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_succ, mul_comm]
          rw [ha_eq, mul_inv]
          field_simp [hh.ne']
        have hpow_le : T⁻¹ * h ^ (a - 1) ≤ (T⁻¹) ^ a := by
          have h1 : h ^ (a - 1) ≤ (T⁻¹) ^ (a - 1) := pow_le_pow_left₀ hh.le hh_le_Tinv (a - 1)
          calc T⁻¹ * h ^ (a - 1) ≤ T⁻¹ * (T⁻¹) ^ (a - 1) := mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = (T⁻¹) ^ a := by conv_rhs => rw [show a = (a - 1) + 1 by omega, pow_succ, mul_comm]
        have hM_pow : C_st ≤ M_st ^ a := by
          have h1 : C_st ≤ M_st := le_max_left _ _
          have h2 : M_st ≤ M_st ^ a := by
            calc M_st = M_st ^ 1 := (pow_one M_st).symm
              _ ≤ M_st ^ a := pow_le_pow_right₀ hMst_ge1 ha1
          linarith
        rw [mul_pow]
        calc r⁻¹ * ‖iteratedFDeriv ℝ a (stereo z U h) u‖
            ≤ r⁻¹ * (C_st * h ^ a) := mul_le_mul_of_nonneg_left hst_a (by positivity)
          _ = C_st * (r⁻¹ * h ^ a) := by ring
          _ = C_st * (T⁻¹ * h ^ (a - 1)) := by rw [hpow_split]
          _ ≤ M_st ^ a * (T⁻¹) ^ a := mul_le_mul hM_pow hpow_le (by positivity) (by positivity)
      have hcomp := norm_iteratedFDeriv_comp_le hg_cd hf_cd (by exact_mod_cast (show i ≤ k by omega)) u
        hg_bd hf_bd
      have hifac : (i.factorial : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_le (by omega)
      have hM_i : M_st ^ i ≤ M_st ^ k := pow_le_pow_right₀ hMst_ge1 (by omega)
      have hTi : (T⁻¹) ^ i = T ^ (-(i : ℝ)) := by
        rw [Real.rpow_neg (by positivity), Real.rpow_natCast, inv_pow]
      rw [mul_pow, hTi] at hcomp
      calc ‖iteratedFDeriv ℝ i (g ∘ f) u‖
          ≤ (i.factorial : ℝ) * B * (M_st ^ i * T ^ (-(i : ℝ))) := hcomp
        _ = ((i.factorial : ℝ) * M_st ^ i) * B * T ^ (-(i : ℝ)) := by ring
        _ ≤ ((k.factorial : ℝ) * M_st ^ k) * B * T ^ (-(i : ℝ)) := by gcongr
    -- Step C: Combine by Leibniz rule
    have hmul := norm_iteratedFDeriv_mul_le (hwt_cd.of_le (by simp))
      (hψ_cd.comp ((stereo_contDiff z U h).of_le (by simp))) u (by exact_mod_cast hj)
    have hsum_choose : ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) = (2 : ℝ) ^ j := by
      exact_mod_cast Nat.sum_range_choose j
    have h2j_le : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hj
    calc ‖iteratedFDeriv ℝ j φ u‖
        ≤ ∑ i ∈ Finset.range (j + 1),
            (j.choose i : ℝ) *
              ‖iteratedFDeriv ℝ i (fun v : Ed d => (stereoWeight h v) ^ (-s)) u‖ *
              ‖iteratedFDeriv ℝ (j - i) (fun v : Ed d => ψ (stereo z U h v)) u‖ := hmul
      _ ≤ ∑ i ∈ Finset.range (j + 1),
            (j.choose i : ℝ) *
              (((k.factorial : ℝ) * M_G) * T ^ (-(i : ℝ))) *
              (((k.factorial : ℝ) * M_st ^ k) * B * T ^ (-((j - i : ℕ) : ℝ))) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have h1 := hw_der i hij
          have h2 := hψst_der (j - i) (Nat.sub_le j i)
          have h3 : (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun v => (stereoWeight h v) ^ (-s)) u‖ ≤
              (j.choose i : ℝ) * (((k.factorial : ℝ) * M_G) * T ^ (-(i : ℝ))) :=
            mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
          exact mul_le_mul h3 h2 (norm_nonneg _) (by positivity)
      _ = ∑ i ∈ Finset.range (j + 1),
            (j.choose i : ℝ) * (((k.factorial : ℝ) * M_G) * ((k.factorial : ℝ) * M_st ^ k) * B * T ^ (-(j : ℝ))) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hTprod : T ^ (-(i : ℝ)) * T ^ (-((j - i : ℕ) : ℝ)) = T ^ (-(j : ℝ)) := by
            rw [← Real.rpow_add (by positivity)]
            congr 1; rw [Nat.cast_sub hij]; ring
          calc (j.choose i : ℝ) * ((k.factorial : ℝ) * M_G * T ^ (-(i : ℝ))) *
                ((k.factorial : ℝ) * M_st ^ k * B * T ^ (-((j - i : ℕ) : ℝ)))
              = (j.choose i : ℝ) * ((k.factorial : ℝ) * M_G * ((k.factorial : ℝ) * M_st ^ k) * B *
                  (T ^ (-(i : ℝ)) * T ^ (-((j - i : ℕ) : ℝ)))) := by ring
            _ = _ := by rw [hTprod]
      _ = (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) *
            (((k.factorial : ℝ) * M_G) * ((k.factorial : ℝ) * M_st ^ k) * B * T ^ (-(j : ℝ))) := by
          rw [← Finset.sum_mul]
      _ = (2 : ℝ) ^ j * (((k.factorial : ℝ) * M_G) * ((k.factorial : ℝ) * M_st ^ k) * B * T ^ (-(j : ℝ))) := by
          rw [hsum_choose]
      _ ≤ (2 : ℝ) ^ k * (((k.factorial : ℝ) * M_G) * ((k.factorial : ℝ) * M_st ^ k) * B * T ^ (-(j : ℝ))) := by
          gcongr
      _ = C_pb * B * T ^ (-(j : ℝ)) := by dsimp only [C_pb]; ring

/-! ### 3. Ambient Stereographic Fractional-Laplacian Inversion Identity -/

/-- Exact inversion identity pairing the discrepancy of a localized ambient test `ψ`
against `F0` via the stereographic fractional Laplacian (§11, §S10). -/
theorem stereo_fracOp_inv_of_amb {d : ℕ} (hd : 2 ≤ d) {s : ℝ}
    (hs_gt : (d : ℝ) - 1 < s) (hsd : s < (d : ℝ))
    {N : ℕ} (hN : 2 ≤ N) (x : Fin N → S d) (z : S d)
    {T : ℝ} (hT : 1 ≤ T) (hTh : T * h0 d N ≤ 1 / 4)
    {ψ : Amb d → ℝ} (hψ_cd : ContDiff ℝ 1 ψ)
    (hψ_supp : ∀ y : S d, T * h0 d N < ‖(y : Amb d) - (z : Amb d)‖ → ψ (y : Amb d) = 0) :
    let α : ℝ := (d : ℝ) - s
    let U := tangentFrame z
    let h := h0 d N
    let φ : Ed d → ℝ := fun u => (stereoWeight h u) ^ (-s) * ψ (stereo z U h u)
    Integrable (fun u : Ed d =>
      (stereoWeight h u) ^ (-s) * F0 s x (stereoS z U (tangentFrame_ortho z) h u) *
        Part3aFracOp.fracOp d α φ u) volume ∧
    (∑ i : Fin N, ψ (x i : Amb d)) - (N : ℝ) * ∫ y : S d, ψ (y : Amb d) ∂(sigma d) =
      (Part3aRieszInv.invConst d α)⁻¹ *
        ∫ u : Ed d, (stereoWeight h u) ^ (-s) * F0 s x (stereoS z U (tangentFrame_ortho z) h u) *
          Part3aFracOp.fracOp d α φ u := by
  intro α U h φ
  have hh : 0 < h := h0_pos (by omega)
  have hU := tangentFrame_ortho z
  have hs0 : 0 < s := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hα0 : 0 < α := by dsimp [α]; linarith
  have hα1 : α < 1 := by dsimp [α]; linarith
  have hinv_pos : 0 < Part3aRieszInv.invConst d α := Part3aRieszInv.invConst_pos hd hα0 hα1
  have hA_pos : 0 < sphereArea d := sphereArea_pos d
  have hI_pos : 0 < uniformPotential d s := uniformPotential_pos hd hsd
  -- Compact support and C^1 regularity of φ
  have hwt_cd : ContDiff ℝ (⊤ : ℕ∞) (fun u : Ed d => (stereoWeight h u) ^ (-s)) := by
    have hnsq : ContDiff ℝ (⊤ : ℕ∞) (fun u : Ed d => ‖u‖ ^ 2) := by
      have : (fun u : Ed d => ‖u‖ ^ 2) = fun u => ⟪u, u⟫ := by
        ext u; exact (real_inner_self_eq_norm_sq _).symm
      rw [this]; exact contDiff_id.inner ℝ contDiff_id
    have hbase : ContDiff ℝ (⊤ : ℕ∞) (fun u : Ed d => 1 + h ^ 2 * ‖u‖ ^ 2 / 4) :=
      contDiff_const.add ((contDiff_const.mul hnsq).div_const 4)
    have heq : (fun u : Ed d => (stereoWeight h u) ^ (-s)) =
        fun u => (1 + h ^ 2 * ‖u‖ ^ 2 / 4) ^ (-s / 2) := by
      ext u; unfold stereoWeight; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]; congr 1; ring
    rw [heq]; exact hbase.rpow_const_of_ne fun u => (by positivity : (0 : ℝ) < 1 + h ^ 2 * ‖u‖ ^ 2 / 4).ne'
  have hφ_c1 : ContDiff ℝ 1 φ :=
    (hwt_cd.of_le (by simp)).mul (hψ_cd.comp ((stereo_contDiff z U h).of_le (by simp)))
  have hφ_zero_out : ∀ u : Ed d, 2 * T < ‖u‖ → φ u = 0 := fun u hu => by
    have hdist : T * h < ‖stereo z U h u - (z : Amb d)‖ := by
      rw [← lt_div_iff₀ hh, stereo_dist_center z U hU hh u, lt_div_iff₀ (stereoWeight_pos h u)]
      have hsq : (T * stereoWeight h u) ^ 2 < ‖u‖ ^ 2 := by
        rw [mul_pow, stereoWeight_sq]
        have hT2 : (2 * T) ^ 2 < ‖u‖ ^ 2 := pow_lt_pow_left₀ hu (by positivity) (by norm_num)
        have hTh2 : T ^ 2 * h ^ 2 ≤ 1 / 16 := by
          have hsq' : (T * h) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hTh 2
          nlinarith
        have h1 : T ^ 2 * (1 + h ^ 2 * ‖u‖ ^ 2 / 4) = T ^ 2 + (T ^ 2 * h ^ 2 / 4) * ‖u‖ ^ 2 := by ring
        rw [h1]
        have h2 : (T ^ 2 * h ^ 2 / 4) * ‖u‖ ^ 2 ≤ (1 / 64) * ‖u‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
        nlinarith [sq_nonneg T]
      nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ T) (stereoWeight_pos h u).le, norm_nonneg u]
    have hψ0 : ψ (stereo z U h u) = 0 := hψ_supp (stereoS z U hU h u) hdist
    simp only [φ, hψ0, mul_zero]
  have hφ_supp : HasCompactSupport φ :=
    (isCompact_closedBall (0 : Ed d) (2 * T)).of_isClosed_subset isClosed_closure
      (closure_minimal (fun u hu => by
        rw [Metric.mem_closedBall, dist_zero_right]
        by_contra hgt; push Not at hgt; exact hu (hφ_zero_out u hgt)) isClosed_closedBall)
  -- Apply exact pairing theorem with K = 1, a = N * I, h = h0 d N
  have hpair := stereo_fracOp_pairing_exact hd hs_gt hsd x z U hU hh zero_lt_one
    ((N : ℝ) * uniformPotential d s) hφ_c1 hφ_supp
  have hF0_eq : ∀ u : Ed d,
      h ^ s * (totalPot s x (stereoS z U hU h u) - (N : ℝ) * uniformPotential d s) / 1 =
      F0 s x (stereoS z U hU h u) := fun u => by unfold F0; simp [h]
  simp_rw [hF0_eq] at hpair
  refine ⟨hpair.1, ?_⟩
  -- Simplify the RHS of hpair.2 to invConst * (∑ ψ(x i) - N * ∫ ψ dσ)
  have hsum_eq : (1 : ℝ)⁻¹ * ∑ i : Fin N,
      (if (x i : Amb d) = -(z : Amb d) then (0 : ℝ)
       else (stereoWeight h (stereoInv z U h (x i : Amb d))) ^ s *
         φ (stereoInv z U h (x i : Amb d))) = ∑ i : Fin N, ψ (x i : Amb d) := by
    rw [inv_one, one_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hanti : (x i : Amb d) = -(z : Amb d)
    · simp only [hanti, ↓reduceIte]
      have hdist2 : T * h < ‖(x i : Amb d) - (z : Amb d)‖ := by
        rw [hanti, show -(z : Amb d) - (z : Amb d) = (-2 : ℝ) • (z : Amb d) by module,
          norm_smul, Real.norm_eq_abs, show |(-2 : ℝ)| = 2 by norm_num,
          show ‖(z : Amb d)‖ = 1 by simp, mul_one]
        linarith
      rw [← hanti]
      exact (hψ_supp (x i) hdist2).symm
    · simp only [hanti, ↓reduceIte]
      dsimp only [φ]
      have hinv : stereo z U h (stereoInv z U h (x i : Amb d)) = (x i : Amb d) :=
        stereo_stereoInv z U hU hh hanti
      rw [hinv, ← mul_assoc, ← Real.rpow_add (stereoWeight_pos h _), add_neg_cancel,
        Real.rpow_zero, one_mul]
  have hint_eq : ((N : ℝ) * uniformPotential d s * h ^ d / (1 * uniformPotential d s * sphereArea d)) *
      ∫ w : Ed d, (stereoWeight h w) ^ (s - 2 * (d : ℝ)) * φ w =
      (N : ℝ) * ∫ y : S d, ψ (y : Amb d) ∂(sigma d) := by
    have hhd : h ^ d = (N : ℝ)⁻¹ := h0_pow_d (by omega) (by omega)
    have hcoeff : (N : ℝ) * uniformPotential d s * h ^ d / (1 * uniformPotential d s * sphereArea d) =
        (sphereArea d)⁻¹ := by
      rw [hhd]
      have hN_ne : (N : ℝ) ≠ 0 := by positivity
      field_simp [hI_pos.ne', hA_pos.ne', hN_ne]
    rw [hcoeff]
    have hfun_eq : (fun w : Ed d => (stereoWeight h w) ^ (s - 2 * (d : ℝ)) * φ w) =
        fun w => ψ (stereoS z U hU h w : Amb d) * (stereoWeight h w) ^ (-2 * (d : ℝ)) := by
      ext w; dsimp only [φ, stereoS]
      rw [← mul_assoc, ← Real.rpow_add (stereoWeight_pos h w),
        show s - 2 * (d : ℝ) + -s = -2 * (d : ℝ) by ring, mul_comm]
    rw [hfun_eq]
    have hψ_cont : Continuous (fun y : S d => ψ (y : Amb d)) :=
      hψ_cd.continuous.comp continuous_subtype_val
    have hcov := (stereo_change_of_var_integral hd z U hU hh hψ_cont.measurable
      (hψ_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).2
    have hhd_neg : h ^ (-(d : ℝ)) = (N : ℝ) := by
      rw [Real.rpow_neg hh.le, Real.rpow_natCast, hhd, inv_inv]
    rw [← hcov, hhd_neg, integral_sigma, smul_eq_mul]; ring
  rw [hsum_eq, hint_eq] at hpair
  have heq := congr_arg ((Part3aRieszInv.invConst d α)⁻¹ * ·) hpair.2
  rw [← mul_assoc, inv_mul_cancel₀ hinv_pos.ne', one_mul] at heq
  exact heq.symm

/-! ### 4. Initial Smooth Count Bound (§11 Eq. (1)) -/

/-- Local case (`T * h0 ≤ 1/4`) of the initial smooth count bound (§11 Eq. (1)):
`|∑ ψ(x_i) - N ∫ ψ dσ| ≤ C * B * T^s`. -/
lemma initial_smooth_count_local {d : ℕ} (hd : 2 ≤ d) {s : ℝ}
    (hs_gt : (d : ℝ) - 1 < s) (hsd : s < (d : ℝ)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (N : ℕ), 2 ≤ N → ∀ (x : Fin N → S d), IsMinimizer d s N x →
        ∀ (z : S d) {T B : ℝ}, 1 ≤ T → T * h0 d N ≤ 1 / 4 → 0 ≤ B →
          ∀ {ψ : Amb d → ℝ}, ContDiff ℝ 2 ψ →
            (∀ y : S d, T * h0 d N < ‖(y : Amb d) - (z : Amb d)‖ → ψ (y : Amb d) = 0) →
            (∀ j ≤ 2, ∀ v : Amb d, ‖v‖ ≤ 2 →
              ‖iteratedFDeriv ℝ j ψ v‖ ≤ B * (T * h0 d N) ^ (-(j : ℝ))) →
            |(∑ i : Fin N, ψ (x i : Amb d)) - (N : ℝ) * ∫ y : S d, ψ (y : Amb d) ∂(sigma d)| ≤
              C * B * T ^ s := by
  let α : ℝ := (d : ℝ) - s
  have hs0 : 0 < s := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hα0 : 0 < α := by dsimp [α]; linarith
  have hα1 : α < 1 := by dsimp [α]; linarith
  have hinv_pos : 0 < Part3aRieszInv.invConst d α := Part3aRieszInv.invConst_pos hd hα0 hα1
  obtain ⟨C_pb, hCpb, hpb_der⟩ := stereo_pullback_iteratedFDeriv_bounds hd s 2
  obtain ⟨C_fop, hCfop, hfop_bd⟩ := Part3aFracOp.fracOp_bound_and_decay hd hα0 hα1 1
  obtain ⟨_, C_loc, C_tail, _, hCloc, hCtail, hF0_bds⟩ := F0_anchor_local_and_tail_bounds hd hs_gt hsd
  obtain ⟨C_pack, hCpack, hpack⟩ := packing_card_le_ball hd
  let C_near : ℝ := C_fop * C_pb * (2 : ℝ) ^ (2 * d) * C_pack * (4 : ℝ) ^ d * C_loc
  let C_far : ℝ := C_fop * (2 : ℝ) ^ d * C_pb * C_tail
  refine ⟨(Part3aRieszInv.invConst d α)⁻¹ * (C_near + C_far), by positivity, ?_⟩
  intro N hN x hmin z T B hT hTh hB ψ hψ_cd hψ_supp hψ_der
  set U := tangentFrame z
  have hU := tangentFrame_ortho z
  set h := h0 d N
  have hh : 0 < h := h0_pos (by omega)
  let φ : Ed d → ℝ := fun u => (stereoWeight h u) ^ (-s) * ψ (stereo z U h u)
  -- Inversion identity
  have hinv := stereo_fracOp_inv_of_amb hd hs_gt hsd hN x z hT hTh (hψ_cd.of_le (by norm_num)) hψ_supp
  -- Pullback bounds + fracOp bounds (R₀ = 2, k = 1)
  have hpb := hpb_der z U hU hh hT hTh hB hψ_cd hψ_supp hψ_der
  have hfop := hfop_bd T (C_pb * B) 2 0 φ (by positivity) (by positivity) (by norm_num)
    hpb.1 (by simpa using hpb.2.1) hpb.2.2.2
  have hfop_sup : ∀ u : Ed d, |Part3aFracOp.fracOp d α φ u| ≤ C_fop * (C_pb * B) * T ^ (-α) := fun u => by
    have h0 := hfop.2.1 0 (by omega) u
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h0
    simpa using h0
  have hfop_dec : ∀ u : Ed d, 4 * T ≤ ‖u‖ →
      |Part3aFracOp.fracOp d α φ u| ≤
        C_fop * (2 : ℝ) ^ d * (C_pb * B) * T ^ (d : ℝ) * ‖u‖ ^ (-((d : ℝ) + α)) := fun u hu => by
    have h0 := hfop.2.2 0 (by omega) u (by rw [sub_zero]; linarith)
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, sub_zero] at h0
    simpa using h0
  -- Split the integral over Ed d into B_{4T} = closedBall 0 (4 * T) and its complement
  let B4 : Set (Ed d) := Metric.closedBall (0 : Ed d) (4 * T)
  have hB4_m : MeasurableSet B4 := isClosed_closedBall.measurableSet
  have hint_full : Integrable (fun u : Ed d =>
      (stereoWeight h u) ^ (-s) * F0 s x (stereoS z U hU h u) * Part3aFracOp.fracOp d α φ u) volume :=
    hinv.1
  have hsplit : ∫ u : Ed d, (stereoWeight h u) ^ (-s) * F0 s x (stereoS z U hU h u) *
        Part3aFracOp.fracOp d α φ u =
      (∫ u in B4, (stereoWeight h u) ^ (-s) * F0 s x (stereoS z U hU h u) *
        Part3aFracOp.fracOp d α φ u) +
      (∫ u in B4ᶜ, (stereoWeight h u) ^ (-s) * F0 s x (stereoS z U hU h u) *
        Part3aFracOp.fracOp d α φ u) := by
    rw [← setIntegral_union disjoint_compl_right hB4_m.compl hint_full.integrableOn hint_full.integrableOn,
      union_compl_self, setIntegral_univ]
  have hF0_int := (F0_integrable_and_mean_zero hd hs0 hsd x).1
  have hT_pos : 0 < T := by linarith
  have hF0_bds_N := hF0_bds N hN x hmin
  -- Helper: pull back |F0| * b^(-2d) via stereo_change_of_var_integral
  have hF0_meas : Measurable (fun y : S d => |F0 s x y|) := by
    unfold F0 totalPot
    exact (measurable_const.mul ((Finset.measurable_sum _ fun i _ =>
      ((continuous_subtype_val.sub continuous_const).norm.measurable.pow_const (-s))).sub
      measurable_const)).abs
  have hpull_abs : Integrable (fun u : Ed d =>
      |F0 s x (stereoS z U hU h u)| * (stereoWeight h u) ^ (-2 * (d : ℝ))) volume :=
    (stereo_change_of_var_integral hd z U hU hh hF0_meas hF0_int.abs).1
  -- Part 1: Near integral on B4 = closedBall 0 (4 * T)
  have hnear_bound : |∫ u in B4, (stereoWeight h u) ^ (-s) * F0 s x (stereoS z U hU h u) *
        Part3aFracOp.fracOp d α φ u| ≤ C_near * B * T ^ s := by
    -- On B4, ‖u‖ ≤ 4 * T, so h * ‖u‖ ≤ 1, stereoWeight h u ≤ √(5/4) ≤ 2, hence 1 ≤ 2^(2d) * b(u)^(-2d),
    -- and stereo(u) ∈ cap4 = {‖y - z‖ ≤ 4 * T * h}.
    let cap4 : Set (S d) := {y : S d | ‖(y : Amb d) - (z : Amb d)‖ ≤ 4 * T * h}
    have hcap4_m : MeasurableSet cap4 :=
      measurableSet_le (continuous_subtype_val.sub continuous_const).norm.measurable measurable_const
    have hB4_maps : ∀ u ∈ B4, stereoS z U hU h u ∈ cap4 := fun u hu => by
      have hu_le : ‖u‖ ≤ 4 * T := by simpa [B4, Metric.mem_closedBall, dist_zero_right] using hu
      have hbw_ge1 : 1 ≤ stereoWeight h u := by
        unfold stereoWeight
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt (1 + h ^ 2 * ‖u‖ ^ 2 / 4) := Real.sqrt_le_sqrt (by linarith [show 0 ≤ h ^ 2 * ‖u‖ ^ 2 / 4 by positivity])
      show ‖stereo z U h u - (z : Amb d)‖ ≤ 4 * T * h
      have h1 : ‖stereo z U h u - (z : Amb d)‖ / h ≤ ‖u‖ := by
        rw [stereo_dist_center z U hU hh u]
        exact div_le_self (norm_nonneg u) hbw_ge1
      have h2 : ‖stereo z U h u - (z : Amb d)‖ ≤ ‖u‖ * h := (div_le_iff₀ hh).mp h1
      calc ‖stereo z U h u - (z : Amb d)‖ ≤ ‖u‖ * h := h2
        _ ≤ (4 * T) * h := mul_le_mul_of_nonneg_right hu_le hh.le
        _ = 4 * T * h := by ring
    have hwt_B4 : ∀ u ∈ B4, (stereoWeight h u) ^ (-s) ≤ (2 : ℝ) ^ (2 * d) * (stereoWeight h u) ^ (-2 * (d : ℝ)) := by
      intro u hu
      have hu_le : ‖u‖ ≤ 4 * T := by simpa [B4, Metric.mem_closedBall, dist_zero_right] using hu
      have hbw_ge1 : 1 ≤ stereoWeight h u := by
        unfold stereoWeight
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt (1 + h ^ 2 * ‖u‖ ^ 2 / 4) := Real.sqrt_le_sqrt (by linarith [show 0 ≤ h ^ 2 * ‖u‖ ^ 2 / 4 by positivity])
      have hbw_le2 : stereoWeight h u ≤ 2 := by
        have hhu1 : h * ‖u‖ ≤ 1 := by nlinarith
        have hsq : 1 + h ^ 2 * ‖u‖ ^ 2 / 4 ≤ 4 := by
          have : h ^ 2 * ‖u‖ ^ 2 ≤ 1 := by nlinarith [mul_nonneg hh.le (norm_nonneg u)]
          linarith
        unfold stereoWeight
        calc Real.sqrt (1 + h ^ 2 * ‖u‖ ^ 2 / 4) ≤ Real.sqrt 4 := Real.sqrt_le_sqrt hsq
          _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hb_s : (stereoWeight h u) ^ (-s) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hbw_ge1 (by linarith)
      have hb_2d : (2 : ℝ) ^ (-2 * (d : ℝ)) ≤ (stereoWeight h u) ^ (-2 * (d : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (stereoWeight_pos h u) hbw_le2 (by linarith [Nat.cast_nonneg (α := ℝ) d])
      have hmul2 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * d) * (stereoWeight h u) ^ (-2 * (d : ℝ)) := by
        have h1 : (2 : ℝ) ^ (2 * d) * (2 : ℝ) ^ (-2 * (d : ℝ)) = 1 := by
          rw [← Real.rpow_natCast (2 : ℝ) (2 * d), ← Real.rpow_add (by norm_num)]
          push_cast; rw [show 2 * (d : ℝ) + -2 * (d : ℝ) = 0 by ring, Real.rpow_zero]
        calc (1 : ℝ) = (2 : ℝ) ^ (2 * d) * (2 : ℝ) ^ (-2 * (d : ℝ)) := h1.symm
          _ ≤ (2 : ℝ) ^ (2 * d) * (stereoWeight h u) ^ (-2 * (d : ℝ)) :=
              mul_le_mul_of_nonneg_left hb_2d (by positivity)
      linarith
    -- Cover cap4 by a maximal h-net of cardinality ≤ C_pack * (4 * T)^d
    have hcap4_int : h ^ (-(d : ℝ)) * ∫ y in cap4, |F0 s x y| ∂(surfMeasure d) ≤
        C_pack * (4 : ℝ) ^ d * C_loc * T ^ (d : ℝ) := by
      have hTh' : T * h ≤ 1 / 4 := hTh
      have hh_le : h ≤ 1 / 4 := by nlinarith
      obtain ⟨P, hP_sub, hP_sep, hP_cov⟩ := exists_maximal_net hd cap4 hh (by linarith)
      have hP_card : (P.card : ℝ) ≤ C_pack * (4 * T) ^ d := by
        have h1 := hpack z h (4 * T * h) P hh (by linarith) (by nlinarith) hP_sub hP_sep
        rwa [mul_div_cancel_right₀ _ hh.ne'] at h1
      have hcov : cap4 ⊆ ⋃ p ∈ P, {y : S d | ‖(y : Amb d) - (p : Amb d)‖ ≤ h} := by
        intro y hy
        obtain ⟨p, hp, hd'⟩ := hP_cov y hy
        exact Set.mem_biUnion hp (by simpa [Subtype.dist_eq, dist_eq_norm] using hd'.le)
      have hsum_le : ∫ y in cap4, |F0 s x y| ∂(surfMeasure d) ≤
          ∑ p ∈ P, ∫ y in {y : S d | ‖(y : Amb d) - (p : Amb d)‖ ≤ h}, |F0 s x y| ∂(surfMeasure d) := by
        have h1 := setIntegral_mono_set hF0_int.abs.integrableOn
          (ae_of_all _ fun _ => abs_nonneg _) (Filter.Eventually.of_forall hcov)
        refine h1.trans ?_
        clear h1 hcov hP_sub hP_sep hP_cov hP_card
        induction P using Finset.induction_on with
        | empty => simp
        | insert a Q ha ih =>
          rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
          let Sa : Set (S d) := {y : S d | ‖(y : Amb d) - (a : Amb d)‖ ≤ h}
          let SQ : Set (S d) := ⋃ p ∈ Q, {y : S d | ‖(y : Amb d) - (p : Amb d)‖ ≤ h}
          have hSa_m : MeasurableSet Sa :=
            measurableSet_le (continuous_subtype_val.sub continuous_const).norm.measurable measurable_const
          have hSQ_m : MeasurableSet SQ := Finset.measurableSet_biUnion Q fun p _ =>
            measurableSet_le (continuous_subtype_val.sub continuous_const).norm.measurable measurable_const
          have huni : Sa ∪ SQ = Sa ∪ (SQ \ Sa) := by ext y; simp
          rw [huni, setIntegral_union disjoint_sdiff_self_right (hSQ_m.diff hSa_m)
              hF0_int.abs.integrableOn hF0_int.abs.integrableOn]
          have hle := setIntegral_mono_set (s := SQ \ Sa) (t := SQ)
            hF0_int.abs.integrableOn (ae_of_all _ fun _ => abs_nonneg _)
            (Filter.Eventually.of_forall Set.sdiff_subset)
          linarith
      calc h ^ (-(d : ℝ)) * ∫ y in cap4, |F0 s x y| ∂(surfMeasure d)
          ≤ h ^ (-(d : ℝ)) * ∑ p ∈ P, ∫ y in {y : S d | ‖(y : Amb d) - (p : Amb d)‖ ≤ h},
              |F0 s x y| ∂(surfMeasure d) :=
            mul_le_mul_of_nonneg_left hsum_le (Real.rpow_nonneg hh.le _)
        _ = ∑ p ∈ P, h ^ (-(d : ℝ)) * ∫ y in {y : S d | ‖(y : Amb d) - (p : Amb d)‖ ≤ h},
              |F0 s x y| ∂(surfMeasure d) := Finset.mul_sum _ _ _
        _ ≤ ∑ _p ∈ P, C_loc := Finset.sum_le_sum fun p _ => hF0_bds_N.2.1 p
        _ = (P.card : ℝ) * C_loc := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (C_pack * (4 * T) ^ d) * C_loc := by gcongr
        _ = C_pack * (4 : ℝ) ^ d * C_loc * T ^ (d : ℝ) := by rw [mul_pow, Real.rpow_natCast]; ring
    have hcov_pair := stereo_change_of_var_integral hd z U hU hh
      (hF0_meas.indicator hcap4_m) (hF0_int.abs.integrableOn.integrable_indicator hcap4_m)
    have hcov_cap4 : ∫ u : Ed d, (cap4.indicator (fun y : S d => |F0 s x y|) (stereoS z U hU h u)) *
          (stereoWeight h u) ^ (-2 * (d : ℝ)) =
        h ^ (-(d : ℝ)) * ∫ y in cap4, |F0 s x y| ∂(surfMeasure d) := by
      rw [← hcov_pair.2, integral_indicator hcap4_m]
    have hind_int : Integrable (fun u : Ed d =>
        cap4.indicator (fun y : S d => |F0 s x y|) (stereoS z U hU h u) *
          (stereoWeight h u) ^ (-2 * (d : ℝ))) volume := hcov_pair.1
    have hnear_dom : ∫ u in B4, ‖(stereoWeight h u) ^ (-s) * F0 s x (stereoS z U hU h u) *
          Part3aFracOp.fracOp d α φ u‖ ≤
        (C_fop * (C_pb * B) * T ^ (-α) * (2 : ℝ) ^ (2 * d)) *
          ∫ u : Ed d, cap4.indicator (fun y : S d => |F0 s x y|) (stereoS z U hU h u) *
            (stereoWeight h u) ^ (-2 * (d : ℝ)) := by
      have h1 : ∫ u in B4, ‖(stereoWeight h u) ^ (-s) * F0 s x (stereoS z U hU h u) *
            Part3aFracOp.fracOp d α φ u‖ ≤
          ∫ u in B4, (C_fop * (C_pb * B) * T ^ (-α) * (2 : ℝ) ^ (2 * d)) *
            (cap4.indicator (fun y : S d => |F0 s x y|) (stereoS z U hU h u) *
              (stereoWeight h u) ^ (-2 * (d : ℝ))) := by
        refine setIntegral_mono_on hint_full.norm.integrableOn
          (hind_int.const_mul _).integrableOn hB4_m fun u hu => ?_
        rw [Set.indicator_of_mem (hB4_maps u hu), Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_nonneg (Real.rpow_nonneg (stereoWeight_pos h u).le _)]
        have h1a := hwt_B4 u hu
        have h1b := hfop_sup u
        calc (stereoWeight h u) ^ (-s) * |F0 s x (stereoS z U hU h u)| *
              |Part3aFracOp.fracOp d α φ u|
            ≤ ((2 : ℝ) ^ (2 * d) * (stereoWeight h u) ^ (-2 * (d : ℝ))) *
              |F0 s x (stereoS z U hU h u)| * (C_fop * (C_pb * B) * T ^ (-α)) :=
              mul_le_mul (mul_le_mul_of_nonneg_right h1a (abs_nonneg _)) h1b (abs_nonneg _)
                (mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (stereoWeight_pos h u).le _)) (abs_nonneg _))
          _ = C_fop * (C_pb * B) * T ^ (-α) * (2 : ℝ) ^ (2 * d) *
              (|F0 s x (stereoS z U hU h u)| * (stereoWeight h u) ^ (-2 * (d : ℝ))) := by ring
      refine h1.trans ?_
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left
        (setIntegral_le_integral hind_int (ae_of_all _ fun u =>
          mul_nonneg (Set.indicator_nonneg (fun _ _ => abs_nonneg _) _)
            (Real.rpow_nonneg (stereoWeight_pos h u).le _))) (by positivity)
    have hT_pow : T ^ (-α) * T ^ (d : ℝ) = T ^ s := by
      rw [← Real.rpow_add hT_pos]; congr 1; dsimp [α]; ring
    calc |∫ u in B4, (stereoWeight h u) ^ (-s) * F0 s x (stereoS z U hU h u) *
            Part3aFracOp.fracOp d α φ u|
        ≤ ∫ u in B4, ‖(stereoWeight h u) ^ (-s) * F0 s x (stereoS z U hU h u) *
            Part3aFracOp.fracOp d α φ u‖ := by
          rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
      _ ≤ (C_fop * (C_pb * B) * T ^ (-α) * (2 : ℝ) ^ (2 * d)) *
            (h ^ (-(d : ℝ)) * ∫ y in cap4, |F0 s x y| ∂(surfMeasure d)) := by
          rw [← hcov_cap4]; exact hnear_dom
      _ ≤ (C_fop * (C_pb * B) * T ^ (-α) * (2 : ℝ) ^ (2 * d)) *
            (C_pack * (4 : ℝ) ^ d * C_loc * T ^ (d : ℝ)) := by gcongr
      _ = C_near * B * (T ^ (-α) * T ^ (d : ℝ)) := by dsimp only [C_near]; ring
      _ = C_near * B * T ^ s := by rw [hT_pow]
  -- Part 2: Far integral on B4ᶜ = {‖u‖ > 4 * T} via EXACT conformal cancellation!
  have hfar_bound : |∫ u in B4ᶜ, (stereoWeight h u) ^ (-s) * F0 s x (stereoS z U hU h u) *
        Part3aFracOp.fracOp d α φ u| ≤ C_far * B * T ^ s := by
    let tail2 : Set (S d) := {y : S d | (2 * T) * h ≤ ‖(y : Amb d) - (z : Amb d)‖}
    have htail2_m : MeasurableSet tail2 :=
      measurableSet_le measurable_const (continuous_subtype_val.sub continuous_const).norm.measurable
    have hB4c_maps : ∀ u ∈ B4ᶜ, stereoS z U hU h u ∈ tail2 := fun u hu => by
      have hu_gt : 4 * T < ‖u‖ := by simpa [B4, Metric.mem_closedBall, dist_zero_right] using hu
      show (2 * T) * h ≤ ‖stereo z U h u - (z : Amb d)‖
      rw [← le_div_iff₀ hh, stereo_dist_center z U hU hh u, le_div_iff₀ (stereoWeight_pos h u)]
      have hsq : (2 * T * stereoWeight h u) ^ 2 ≤ ‖u‖ ^ 2 := by
        rw [mul_pow, stereoWeight_sq]
        have hT2 : (4 * T) ^ 2 ≤ ‖u‖ ^ 2 := pow_le_pow_left₀ (by positivity) hu_gt.le 2
        have hTh' : T * h ≤ 1 / 4 := hTh
        have hTh2 : (2 * T) ^ 2 * h ^ 2 ≤ 1 / 4 := by
          have hsq' : (2 * T * h) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
          nlinarith
        have h1 : (2 * T) ^ 2 * (1 + h ^ 2 * ‖u‖ ^ 2 / 4) =
            (2 * T) ^ 2 + ((2 * T) ^ 2 * h ^ 2 / 4) * ‖u‖ ^ 2 := by ring
        rw [h1]
        have h2 : ((2 * T) ^ 2 * h ^ 2 / 4) * ‖u‖ ^ 2 ≤ (1 / 16) * ‖u‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
        nlinarith [sq_nonneg T]
      nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * T) (stereoWeight_pos h u).le, norm_nonneg u]
    -- Exact conformal identity: b(u)^(-s) * ‖u‖^(-d - α) = (‖stereo u - z‖ / h)^(-d - α) * b(u)^(-2d)
    have hconf_id : ∀ u : Ed d, u ≠ 0 →
        (stereoWeight h u) ^ (-s) * ‖u‖ ^ (-((d : ℝ) + α)) =
        (‖stereo z U h u - (z : Amb d)‖ / h) ^ (-(d : ℝ) - α) * (stereoWeight h u) ^ (-2 * (d : ℝ)) := by
      intro u _
      rw [stereo_dist_center z U hU hh u,
        Real.div_rpow (norm_nonneg u) (stereoWeight_pos h u).le,
        show -(d : ℝ) - α = -((d : ℝ) + α) by ring,
        div_eq_mul_inv, ← Real.rpow_neg (stereoWeight_pos h u).le, neg_neg,
        mul_assoc, ← Real.rpow_add (stereoWeight_pos h u),
        show (d : ℝ) + α + -2 * (d : ℝ) = -s by dsimp [α]; ring, mul_comm]
    -- Pull back the spherical tail integral via stereo_change_of_var_integral
    have htail_bd := hF0_bds_N.2.2 z (show 2 ≤ 2 * T by linarith)
    let g_tail : S d → ℝ := tail2.indicator fun y =>
      (‖(y : Amb d) - (z : Amb d)‖ / h) ^ (-(d : ℝ) - α) * |F0 s x y|
    have hg_meas : Measurable g_tail :=
      ((((continuous_subtype_val.sub continuous_const).norm.measurable.div_const h).pow_const _).mul
        hF0_meas).indicator htail2_m
    have hg_tail_int : Integrable g_tail (surfMeasure d) :=
      htail_bd.1.integrable_indicator htail2_m
    have hcov_tail_pair := stereo_change_of_var_integral hd z U hU hh hg_meas hg_tail_int
    have hcov_tail : ∫ u : Ed d, g_tail (stereoS z U hU h u) * (stereoWeight h u) ^ (-2 * (d : ℝ)) =
        h ^ (-(d : ℝ)) * ∫ y in tail2,
          (‖(y : Amb d) - (z : Amb d)‖ / h) ^ (-(d : ℝ) - α) * |F0 s x y| ∂(surfMeasure d) := by
      rw [← hcov_tail_pair.2, integral_indicator htail2_m]
    have hpull_tail_int : Integrable (fun u : Ed d =>
        g_tail (stereoS z U hU h u) * (stereoWeight h u) ^ (-2 * (d : ℝ))) volume := hcov_tail_pair.1
    have hfar_dom : ∫ u in B4ᶜ, ‖(stereoWeight h u) ^ (-s) * F0 s x (stereoS z U hU h u) *
          Part3aFracOp.fracOp d α φ u‖ ≤
        (C_fop * (2 : ℝ) ^ d * (C_pb * B) * T ^ (d : ℝ)) *
          ∫ u : Ed d, g_tail (stereoS z U hU h u) * (stereoWeight h u) ^ (-2 * (d : ℝ)) := by
      have h1 : ∫ u in B4ᶜ, ‖(stereoWeight h u) ^ (-s) * F0 s x (stereoS z U hU h u) *
            Part3aFracOp.fracOp d α φ u‖ ≤
          ∫ u in B4ᶜ, (C_fop * (2 : ℝ) ^ d * (C_pb * B) * T ^ (d : ℝ)) *
            (g_tail (stereoS z U hU h u) * (stereoWeight h u) ^ (-2 * (d : ℝ))) := by
        refine setIntegral_mono_on hint_full.norm.integrableOn
          (hpull_tail_int.const_mul _).integrableOn hB4_m.compl fun u hu => ?_
        have hu_gt : 4 * T < ‖u‖ := by simpa [B4, Metric.mem_closedBall, dist_zero_right] using hu
        have hu_ne : u ≠ 0 := norm_pos_iff.mp (by linarith)
        rw [Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_nonneg (Real.rpow_nonneg (stereoWeight_pos h u).le _)]
        have hdec := hfop_dec u hu_gt.le
        have hmem := hB4c_maps u hu
        simp only [g_tail, Set.indicator_of_mem hmem]
        calc (stereoWeight h u) ^ (-s) * |F0 s x (stereoS z U hU h u)| *
              |Part3aFracOp.fracOp d α φ u|
            ≤ (stereoWeight h u) ^ (-s) * |F0 s x (stereoS z U hU h u)| *
              (C_fop * (2 : ℝ) ^ d * (C_pb * B) * T ^ (d : ℝ) * ‖u‖ ^ (-((d : ℝ) + α))) :=
              mul_le_mul_of_nonneg_left hdec
                (mul_nonneg (Real.rpow_nonneg (stereoWeight_pos h u).le _) (abs_nonneg _))
          _ = (C_fop * (2 : ℝ) ^ d * (C_pb * B) * T ^ (d : ℝ)) *
              (((stereoWeight h u) ^ (-s) * ‖u‖ ^ (-((d : ℝ) + α))) * |F0 s x (stereoS z U hU h u)|) := by ring
          _ = (C_fop * (2 : ℝ) ^ d * (C_pb * B) * T ^ (d : ℝ)) *
              ((‖stereo z U h u - (z : Amb d)‖ / h) ^ (-(d : ℝ) - α) * |F0 s x (stereoS z U hU h u)| *
                (stereoWeight h u) ^ (-2 * (d : ℝ))) := by rw [hconf_id u hu_ne]; ring
      refine h1.trans ?_
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left
        (setIntegral_le_integral hpull_tail_int (ae_of_all _ fun u =>
          mul_nonneg (Set.indicator_nonneg (fun _ _ =>
            mul_nonneg (Real.rpow_nonneg (div_nonneg (norm_nonneg _) hh.le) _) (abs_nonneg _)) _)
            (Real.rpow_nonneg (stereoWeight_pos h u).le _))) (by positivity)
    have h2T_le : (2 * T) ^ (-α) ≤ T ^ (-α) :=
      Real.rpow_le_rpow_of_nonpos hT_pos (by linarith) (by linarith)
    have hT_pow : T ^ (d : ℝ) * T ^ (-α) = T ^ s := by
      rw [← Real.rpow_add hT_pos]; congr 1; dsimp [α]; ring
    calc |∫ u in B4ᶜ, (stereoWeight h u) ^ (-s) * F0 s x (stereoS z U hU h u) *
            Part3aFracOp.fracOp d α φ u|
        ≤ ∫ u in B4ᶜ, ‖(stereoWeight h u) ^ (-s) * F0 s x (stereoS z U hU h u) *
            Part3aFracOp.fracOp d α φ u‖ := by
          rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
      _ ≤ (C_fop * (2 : ℝ) ^ d * (C_pb * B) * T ^ (d : ℝ)) *
            (h ^ (-(d : ℝ)) * ∫ y in tail2,
              (‖(y : Amb d) - (z : Amb d)‖ / h) ^ (-(d : ℝ) - α) * |F0 s x y| ∂(surfMeasure d)) := by
          rw [← hcov_tail]; exact hfar_dom
      _ ≤ (C_fop * (2 : ℝ) ^ d * (C_pb * B) * T ^ (d : ℝ)) * (C_tail * (2 * T) ^ (-α)) :=
          mul_le_mul_of_nonneg_left htail_bd.2 (by positivity)
      _ ≤ (C_fop * (2 : ℝ) ^ d * (C_pb * B) * T ^ (d : ℝ)) * (C_tail * T ^ (-α)) := by gcongr
      _ = C_far * B * (T ^ (d : ℝ) * T ^ (-α)) := by dsimp only [C_far]; ring
      _ = C_far * B * T ^ s := by rw [hT_pow]
  -- Combine near and far bounds via hinv.2
  rw [hinv.2, abs_mul, abs_of_pos (inv_pos.mpr hinv_pos), hsplit]
  calc (Part3aRieszInv.invConst d α)⁻¹ *
        |(∫ u in B4, (stereoWeight h u) ^ (-s) * F0 s x (stereoS z U hU h u) *
            Part3aFracOp.fracOp d α φ u) +
          (∫ u in B4ᶜ, (stereoWeight h u) ^ (-s) * F0 s x (stereoS z U hU h u) *
            Part3aFracOp.fracOp d α φ u)|
      ≤ (Part3aRieszInv.invConst d α)⁻¹ *
          (|∫ u in B4, (stereoWeight h u) ^ (-s) * F0 s x (stereoS z U hU h u) *
              Part3aFracOp.fracOp d α φ u| +
            |∫ u in B4ᶜ, (stereoWeight h u) ^ (-s) * F0 s x (stereoS z U hU h u) *
              Part3aFracOp.fracOp d α φ u|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)
    _ ≤ (Part3aRieszInv.invConst d α)⁻¹ * (C_near * B * T ^ s + C_far * B * T ^ s) :=
        mul_le_mul_of_nonneg_left (add_le_add hnear_bound hfar_bound) (by positivity)
    _ = (Part3aRieszInv.invConst d α)⁻¹ * (C_near + C_far) * B * T ^ s := by ring

/-- Global initial smooth count bound (§11 Eq. (1)) valid for ALL `T ≥ 1` (using a fixed
partition of unity on `S d` when `T * h0 > 1/4`). -/
theorem initial_smooth_count {d : ℕ} (hd : 2 ≤ d) {s : ℝ}
    (hs_gt : (d : ℝ) - 1 < s) (hsd : s < (d : ℝ)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (N : ℕ), 2 ≤ N → ∀ (x : Fin N → S d), IsMinimizer d s N x →
        ∀ (z : S d) {T B : ℝ}, 1 ≤ T → 0 ≤ B →
          ∀ {ψ : Amb d → ℝ}, ContDiff ℝ 2 ψ →
            (∀ y : S d, T * h0 d N < ‖(y : Amb d) - (z : Amb d)‖ → ψ (y : Amb d) = 0) →
            (∀ j ≤ 2, ∀ v : Amb d, ‖v‖ ≤ 2 →
              ‖iteratedFDeriv ℝ j ψ v‖ ≤ B * (T * h0 d N) ^ (-(j : ℝ))) →
            |(∑ i : Fin N, ψ (x i : Amb d)) - (N : ℝ) * ∫ y : S d, ψ (y : Amb d) ∂(sigma d)| ≤
              C * B * T ^ s := by
  have hs0 : 0 < s := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  obtain ⟨C_loc, hCloc, hloc⟩ := initial_smooth_count_local hd hs_gt hsd
  obtain ⟨P, η, C_pou, hCpou, hη_cd, _, hη_supp, hη_sum, hη_der⟩ :=
    sphere_partition_of_unity hd (r₀ := 1 / 8) (by norm_num) (by norm_num) 2
  let C_glob : ℝ := (P.card : ℝ) * C_loc * (4 * 16 * C_pou) + 2 * (8 : ℝ) ^ d + C_loc
  refine ⟨C_glob, by positivity, fun N hN x hmin z T B hT hB ψ hψ_cd hψ_supp hψ_der => ?_⟩
  set h := h0 d N
  have hh : 0 < h := h0_pos (by omega)
  by_cases hsmall : T * h ≤ 1 / 4
  · exact (hloc N hN x hmin z hT hsmall hB hψ_cd hψ_supp hψ_der).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by dsimp [C_glob]; linarith [show 0 ≤ (P.card : ℝ) * C_loc * (4 * 16 * C_pou) + 2 * (8 : ℝ) ^ d by positivity])
        hB) (by positivity))
  · push Not at hsmall
    by_cases hN_tiny : 1 / 8 < h
    · -- Then N = h^(-d) < 8^d, so crude bound |∑ ψ - N ∫ ψ| ≤ 2 * N * B ≤ 2 * 8^d * B * T^s
      have hN_le : (N : ℝ) ≤ (8 : ℝ) ^ d := by
        have hhd : h ^ d = (N : ℝ)⁻¹ := h0_pow_d (by omega) (by omega)
        have h1 : (1 / 8 : ℝ) ^ d < (N : ℝ)⁻¹ := by
          rw [← hhd]; exact pow_lt_pow_left₀ hN_tiny (by norm_num) (by omega)
        rw [one_div, inv_pow, inv_lt_inv₀ (by positivity) (by positivity)] at h1
        exact h1.le
      have hψ_bd : ∀ y : S d, |ψ (y : Amb d)| ≤ B := fun y => by
        have h0 := hψ_der 0 (by omega) (y : Amb d) (by simp)
        rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h0
        simpa using h0
      have hsum_le : |∑ i : Fin N, ψ (x i : Amb d)| ≤ (N : ℝ) * B := by
        calc |∑ i : Fin N, ψ (x i : Amb d)|
            ≤ ∑ i : Fin N, |ψ (x i : Amb d)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : Fin N, B := Finset.sum_le_sum fun i _ => hψ_bd (x i)
          _ = (N : ℝ) * B := by simp
      have hint_le : |∫ y : S d, ψ (y : Amb d) ∂(sigma d)| ≤ B := by
        have hcont : Continuous (fun y : S d => ψ (y : Amb d)) :=
          hψ_cd.continuous.comp continuous_subtype_val
        calc |∫ y : S d, ψ (y : Amb d) ∂(sigma d)|
            ≤ ∫ y : S d, |ψ (y : Amb d)| ∂(sigma d) := by
              rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
          _ ≤ ∫ _y : S d, B ∂(sigma d) :=
              integral_mono (hcont.abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
                (integrable_const B) hψ_bd
          _ = B := by rw [integral_const, smul_eq_mul, measureReal_def, measure_univ]; simp
      have hTs_ge1 : 1 ≤ T ^ s := Real.one_le_rpow hT hs0.le
      calc |(∑ i : Fin N, ψ (x i : Amb d)) - (N : ℝ) * ∫ y : S d, ψ (y : Amb d) ∂(sigma d)|
          ≤ |∑ i : Fin N, ψ (x i : Amb d)| + (N : ℝ) * |∫ y : S d, ψ (y : Amb d) ∂(sigma d)| := by
            have hNabs : |(N : ℝ)| = (N : ℝ) := abs_of_nonneg (Nat.cast_nonneg N)
            have := abs_sub (∑ i : Fin N, ψ (x i : Amb d)) ((N : ℝ) * ∫ y : S d, ψ (y : Amb d) ∂(sigma d))
            rwa [abs_mul, hNabs] at this
        _ ≤ (N : ℝ) * B + (N : ℝ) * B := add_le_add hsum_le (mul_le_mul_of_nonneg_left hint_le (Nat.cast_nonneg N))
        _ = 2 * (N : ℝ) * B := by ring
        _ ≤ 2 * (8 : ℝ) ^ d * B := by gcongr
        _ = (2 * (8 : ℝ) ^ d * B) * 1 := (mul_one _).symm
        _ ≤ (2 * (8 : ℝ) ^ d * B) * T ^ s := mul_le_mul_of_nonneg_left hTs_ge1 (by positivity)
        _ ≤ C_glob * B * T ^ s := by
            have hle : 2 * (8 : ℝ) ^ d ≤ C_glob := by
              dsimp [C_glob]; linarith [show 0 ≤ (P.card : ℝ) * C_loc * (4 * 16 * C_pou) + C_loc by positivity]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle hB) (by positivity)
    · -- Main large-scale case: h ≤ 1/8 and T * h > 1/4, so T_loc := 1/(8*h) satisfies 1 ≤ T_loc < T
      push Not at hN_tiny
      set T_loc : ℝ := (1 / 8) / h
      have hTloc_ge1 : 1 ≤ T_loc := by
        dsimp [T_loc]; rw [one_le_div hh]; exact hN_tiny
      have hTloc_h : T_loc * h = 1 / 8 := by
        dsimp [T_loc]; field_simp [hh.ne']
      have hTloc_le_T : T_loc ≤ T := by
        have : T_loc * h ≤ T * h := by linarith
        exact le_of_mul_le_mul_right this hh
      -- Split ψ = ∑_{p ∈ P} (η p * ψ) on S d
      have hdecomp_sum : (∑ i : Fin N, ψ (x i : Amb d)) =
          ∑ p ∈ P, ∑ i : Fin N, (η p (x i : Amb d) * ψ (x i : Amb d)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_mul, hη_sum (x i), one_mul]
      have hdecomp_int : ∫ y : S d, ψ (y : Amb d) ∂(sigma d) =
          ∑ p ∈ P, ∫ y : S d, (η p (y : Amb d) * ψ (y : Amb d)) ∂(sigma d) := by
        have hint_p : ∀ p ∈ P, Integrable (fun y : S d => η p (y : Amb d) * ψ (y : Amb d)) (sigma d) :=
          fun p hp => (((hη_cd p hp).continuous.mul hψ_cd.continuous).comp continuous_subtype_val).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        rw [← integral_finsetSum P hint_p]
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        dsimp only
        rw [← Finset.sum_mul, hη_sum y, one_mul]
      have hpiece : ∀ p ∈ P,
          |(∑ i : Fin N, η p (x i : Amb d) * ψ (x i : Amb d)) -
            (N : ℝ) * ∫ y : S d, η p (y : Amb d) * ψ (y : Amb d) ∂(sigma d)| ≤
          C_loc * (4 * 16 * C_pou * B) * T ^ s := fun p hp => by
        have hcd_p : ContDiff ℝ 2 (fun v : Amb d => η p v * ψ v) :=
          ((hη_cd p hp).of_le (by simp)).mul hψ_cd
        have hsupp_p : ∀ y : S d, T_loc * h < ‖(y : Amb d) - (p : Amb d)‖ →
            η p (y : Amb d) * ψ (y : Amb d) = 0 := fun y hy => by
          rw [hTloc_h] at hy
          rw [hη_supp p hp (y : Amb d) hy.le, zero_mul]
        have hder_p : ∀ j ≤ 2, ∀ v : Amb d, ‖v‖ ≤ 2 →
            ‖iteratedFDeriv ℝ j (fun w : Amb d => η p w * ψ w) v‖ ≤
              (4 * 16 * C_pou * B) * (T_loc * h) ^ (-(j : ℝ)) := fun j hj v hv => by
          have hleib := norm_iteratedFDeriv_mul_le ((hη_cd p hp).of_le (by simp)) hψ_cd v (by exact_mod_cast hj)
          have hTloc_inv_ge1 : 1 ≤ (T_loc * h) ^ (-(j : ℝ)) := by
            rw [hTloc_h, Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num)]
            exact Real.one_le_rpow (by norm_num) (Nat.cast_nonneg j)
          have hsum_c : ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) = (2 : ℝ) ^ j := by
            exact_mod_cast Nat.sum_range_choose j
          have h2j : (2 : ℝ) ^ j ≤ 4 := by
            have : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ 2 := pow_le_pow_right₀ (by norm_num) hj
            norm_num at this; exact this
          calc ‖iteratedFDeriv ℝ j (fun w => η p w * ψ w) v‖
              ≤ ∑ i ∈ Finset.range (j + 1),
                  (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i (η p) v‖ * ‖iteratedFDeriv ℝ (j - i) ψ v‖ := hleib
            _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * C_pou * (B * 16) := by
                refine Finset.sum_le_sum fun i hi => ?_
                have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
                have h1 : ‖iteratedFDeriv ℝ i (η p) v‖ ≤ C_pou := hη_der p hp i (by omega) v hv
                have h2 : ‖iteratedFDeriv ℝ (j - i) ψ v‖ ≤ B * 16 := by
                  have ha := hψ_der (j - i) (by omega) v hv
                  have hTh_pow : (T * h) ^ (-((j - i : ℕ) : ℝ)) ≤ 16 := by
                    have hb : (T * h) ^ (-((j - i : ℕ) : ℝ)) ≤ (1 / 4 : ℝ) ^ (-((j - i : ℕ) : ℝ)) :=
                      Real.rpow_le_rpow_of_nonpos (by norm_num) hsmall.le (by linarith [Nat.cast_nonneg (α := ℝ) (j - i)])
                    have hc : (1 / 4 : ℝ) ^ (-((j - i : ℕ) : ℝ)) = (4 : ℝ) ^ (j - i) := by
                      rw [Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num), Real.rpow_natCast]
                      norm_num
                    have hd' : (4 : ℝ) ^ (j - i) ≤ (4 : ℝ) ^ 2 := pow_le_pow_right₀ (by norm_num) (by omega)
                    norm_num at hd'; linarith
                  exact ha.trans (mul_le_mul_of_nonneg_left hTh_pow hB)
                have h3 : (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i (η p) v‖ ≤ (j.choose i : ℝ) * C_pou :=
                  mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
                exact mul_le_mul h3 h2 (norm_nonneg _) (by positivity)
            _ = (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) * (16 * C_pou * B) := by
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
            _ = (2 : ℝ) ^ j * (16 * C_pou * B) := by rw [hsum_c]
            _ ≤ 4 * (16 * C_pou * B) := mul_le_mul_of_nonneg_right h2j (by positivity)
            _ = (4 * 16 * C_pou * B) * 1 := by ring
            _ ≤ (4 * 16 * C_pou * B) * (T_loc * h) ^ (-(j : ℝ)) :=
                mul_le_mul_of_nonneg_left hTloc_inv_ge1 (by positivity)
        have hloc_p := hloc N hN x hmin p hTloc_ge1 (by linarith) (by positivity) hcd_p hsupp_p hder_p
        have hpow_le : T_loc ^ s ≤ T ^ s := Real.rpow_le_rpow (by positivity) hTloc_le_T hs0.le
        exact hloc_p.trans (mul_le_mul_of_nonneg_left hpow_le (by positivity))
      rw [hdecomp_sum, hdecomp_int, Finset.mul_sum, ← Finset.sum_sub_distrib]
      calc |∑ p ∈ P, ((∑ i : Fin N, η p (x i : Amb d) * ψ (x i : Amb d)) -
              (N : ℝ) * ∫ y : S d, η p (y : Amb d) * ψ (y : Amb d) ∂(sigma d))|
          ≤ ∑ p ∈ P, |(∑ i : Fin N, η p (x i : Amb d) * ψ (x i : Amb d)) -
              (N : ℝ) * ∫ y : S d, η p (y : Amb d) * ψ (y : Amb d) ∂(sigma d)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _p ∈ P, C_loc * (4 * 16 * C_pou * B) * T ^ s := Finset.sum_le_sum hpiece
        _ = (P.card : ℝ) * C_loc * (4 * 16 * C_pou) * B * T ^ s := by rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ C_glob * B * T ^ s := by
            have : (P.card : ℝ) * C_loc * (4 * 16 * C_pou) ≤ C_glob := by
              dsimp [C_glob]; linarith [show 0 ≤ 2 * (8 : ℝ) ^ d + C_loc by positivity]
            gcongr

end Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part3eInitialCount
